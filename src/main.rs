#![forbid(unsafe_code)]
use serde::Deserialize;
use serde_json::Value;
use std::{collections::BTreeMap, env, fs, process::Command};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Trace {
    model: String,
    steps: Vec<Step>,
}
#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Step {
    Name(String),
    Observed {
        event: String,
        #[serde(default)]
        after: BTreeMap<String, Value>,
    },
}

macro_rules! spec {
    ($name:literal) => {
        (
            include_str!(concat!("../tla/", $name, ".tla")),
            include_str!(concat!("../tla/", $name, ".cfg")),
        )
    };
}
fn model(name: &str) -> Result<(&'static str, &'static str), String> {
    match name {
        "SingleSendRecovery" => Ok(spec!("SingleSendRecovery")),
        "InboxCircuitBreaker" => Ok(spec!("InboxCircuitBreaker")),
        "DailyRiskOrderGate" => Ok(spec!("DailyRiskOrderGate")),
        "AtomicHookSwap" => Ok(spec!("AtomicHookSwap")),
        "SignedTrustOverlay" => Ok(spec!("SignedTrustOverlay")),
        "LazyStdinSignalBridge" => Ok(spec!("LazyStdinSignalBridge")),
        "PinnedDescriptorPackage" => Ok(spec!("PinnedDescriptorPackage")),
        _ => Err("unknown model".into()),
    }
}

fn literal(v: &Value) -> Result<String, String> {
    let natural = |n: &Value| n.as_u64().is_some_and(|x| x <= i32::MAX as u64);
    match v {
        Value::Bool(b) => Ok(b.to_string().to_uppercase()),
        Value::Number(_) if natural(v) => Ok(v.to_string()),
        Value::String(s) if s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') => {
            Ok(v.to_string())
        }
        Value::Array(a) if a.iter().all(natural) => Ok(format!(
            "{{{}}}",
            a.iter().map(Value::to_string).collect::<Vec<_>>().join(",")
        )),
        _ => Err("expected boolean, natural, identifier string or set of naturals".into()),
    }
}
fn line<'a>(src: &'a str, prefix: &str) -> Result<&'a str, String> {
    src.lines()
        .find_map(|s| s.strip_prefix(prefix))
        .ok_or_else(|| format!("missing {prefix}"))
}
fn replay(t: &Trace, src: &str) -> Result<String, String> {
    if t.steps.is_empty() {
        return Err("empty trace".into());
    }
    let actions = line(src, "Next == ")?;
    let fields = line(src, "VARIABLES ")?;
    let mut out = format!(
        "---- MODULE Replay ----\nEXTENDS {}\nVARIABLE pc\nStart == Init /\\ pc = 0\nAdvance ==\n",
        t.model
    );
    for (i, step) in t.steps.iter().enumerate() {
        let event = match step {
            Step::Name(e) | Step::Observed { event: e, .. } => e,
        };
        if !actions.split(r" \/ ").any(|a| a == event) {
            return Err(format!("invalid event at step {}", i + 1));
        }
        out.push_str(&format!(r"  \/ pc = {i} /\ {event} /\ pc' = {}", i + 1));
        if let Step::Observed { after, .. } = step {
            for (k, v) in after {
                if !fields.split(',').any(|f| f.trim() == k) {
                    return Err("invalid observation".into());
                }
                out.push_str(&format!(r" /\ {k}' = {}", literal(v)?));
            }
        }
        out.push('\n');
    }
    // Only the final state can stutter. A rejected event creates a TLC deadlock.
    out.push_str(&format!(
        "  \\/ pc = {} /\\ UNCHANGED <<vars,pc>>\n====\n",
        t.steps.len()
    ));
    Ok(out)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let path = args
        .next()
        .ok_or("usage: trace-to-tla TRACE.json [--emit]")?;
    let trace: Trace = serde_json::from_slice(&fs::read(path)?)?;
    let (src, cfg) = model(&trace.model)?;
    let module = replay(&trace, src)?;
    match args.next().as_deref() {
        Some("--emit") if args.next().is_none() => {
            print!("{module}");
            return Ok(());
        }
        None => (),
        _ => return Err("usage: trace-to-tla TRACE.json [--emit]".into()),
    }
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join(format!("{}.tla", trace.model)), src)?;
    fs::write(dir.path().join("Replay.tla"), module)?;
    let constants = cfg
        .lines()
        .filter(|row| row.starts_with("CONSTANT "))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(
        dir.path().join("Replay.cfg"),
        format!(
            "INIT Start\nNEXT Advance\n{constants}\nINVARIANT {}\nCHECK_DEADLOCK TRUE\n",
            line(cfg, "INVARIANT ")?
        ),
    )?;
    let result = Command::new(env::var_os("TLC").unwrap_or_else(|| "tlc".into()))
        .args(["-noGenerateSpecTE", "-workers", "1", "Replay"])
        .current_dir(dir.path())
        .output()?;
    let report = String::from_utf8_lossy(&result.stdout);
    if !result.status.success() || !report.contains("No error has been found") {
        eprintln!("{report}{}", String::from_utf8_lossy(&result.stderr));
        return Err("trace rejected or checker failed".into());
    }
    println!("{}: {} steps conform", trace.model, trace.steps.len());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn overlay_replay_checks_the_pin_after_update() {
        let mut t: Trace =
            serde_json::from_str(include_str!("../traces/SignedTrustOverlay.json")).unwrap();
        let (src, _) = model(&t.model).unwrap();
        let module = replay(&t, src).unwrap();
        assert!(module.lines().any(|line| line.contains("AutoUpdate")
            && line.contains("pin' = 0")
            && line.contains("staged' = 1")));
        t.steps
            .push(Step::Name("PublishOverlayWithStalePin".into()));
        assert!(replay(&t, src).is_err());
    }

    #[test]
    fn only_model_identifiers() {
        let mut t: Trace =
            serde_json::from_str(include_str!("../traces/SingleSendRecovery.json")).unwrap();
        let (src, _) = model(&t.model).unwrap();
        assert!(replay(&t, src).unwrap().contains("delivered' = 1"));
        t.steps.push(Step::Name("TRUE".into()));
        assert!(replay(&t, src).is_err());
        assert!(literal(&Value::String("x\" \\/ TRUE".into())).is_err());
    }
}
