<div align="center">

# agent-formal-specs

<img src="docs/hero.ko.png" alt="agent-formal-specs는 장애 처리 TLA+ 모델 일곱 개를 Lean 4 안전성 증명과 짝지어, 심어 둔 변이가 잡히는지 확인합니다" width="820"/>

[![license](https://img.shields.io/badge/license-MIT-blue)](LICENSE)
[![TLA+](https://img.shields.io/badge/TLA%2B-7_models-4c9aff)](tla)
[![Lean 4](https://img.shields.io/badge/Lean_4-38_theorems-4c9aff)](lean)

[English](README.md) · [繁體中文](README.zh-TW.md) · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · **한국어**

</div>

## agent-formal-specs란?

에이전트 도구의 장애 처리를 다루는 작은 모델 일곱 개를 모았습니다. 모델은 둘이 한 쌍입니다. TLC 설정이 딸린 실행 가능한 TLA+ 상태 기계와, 그에 대응하는 안전성을 보이는 Lean 4 증명입니다. 스크립트 하나로 전부 검사한 다음, 각 모델을 일부러 망가뜨려 검사기가 정말 알아차리는지 확인합니다.

증명은 특정한 추상화만 다룹니다. 두 언어 사이의 동등성을 기계적으로 증명했다고 주장하지 않습니다.

## 빠른 시작

Lean 4(Std 포함), Java에서 동작하는 TLC, Rust 2024, Bash가 필요합니다. TLC는 `PATH`에서 `tlc`라는 이름으로 실행할 수 있어야 합니다. 트레이스 바이너리는 빌드할 때 모델을 내장하므로, 모델을 고친 뒤에는 다시 빌드하세요.

```sh
cargo build --locked
cargo test --locked
export PATH="$PWD/target/debug:$PATH"
./verify.sh
```

모두 성립하면 `verify.sh`는 마지막에 다음 줄을 출력합니다.

```text
7 models, 7 proofs, 15 mutants, 7 conforming and 7 rejected traces
```

## 일곱 가지 모델

| 모델 | TLC 검사 범위 | Lean 결과 |
|---|---|---|
| `SingleSendRecovery` | 두 번의 시도, 요청 또는 확인 응답의 유실, 펜스로 보호되는 부정 증거 | 전달은 많아야 한 번, 성공하면 정확히 한 번, 전달 후에는 재시도 없음 |
| `InboxCircuitBreaker` | 순서가 있는 파일 다섯 개, 최대 두 개짜리 배치, 수신 확인이나 부재 증명이 나올 때까지 정지 | 보존, 배치 크기, 검증된 개수의 단조성, 정지 상태에서는 디스패치하지 않음 |
| `DailyRiskOrderGate` | 한도 다섯 단위, 크기 셋, 부분 체결, 취소, 일자 전환 | 일반 자연수에 대한 예약·체결 회계, 페일 클로즈드 방식의 접수 |
| `AtomicHookSwap` | 클라이언트 다섯 개, 저장해 둔 원본 이미지, 봉인된 저널, 설치와 복구 도중의 크래시 | 도달 가능한 변경 뒤에도 임의의 바이트 이미지를 정확히 복원 |
| `SignedTrustOverlay` | 바이너리 리비전 세 개, 서명 도중의 업데이트, 서명 변조, 엄격하거나 선택적인 요청 | 검증된 디스패치에는 현재 리비전의 증거가 필요하고, 업데이트 뒤에는 오래된 초안을 게시할 수 없으며, 엄격한 요청은 폴백할 수 없음 |
| `LazyStdinSignalBridge` | 빈 입력, 자식 프로세스 하나, 외부 시그널 하나, 상태 1·42·255로 빠르게 종료 | 빈 입력이면 자식을 띄우지 않음. 쓰기가 끝났든 파이프가 끊겼든 래퍼는 자식을 회수하고 종료 상태를 그대로 보존 |
| `PinnedDescriptorPackage` | 실행 파일 두 개, 바뀌는 디렉터리 항목, 배타적 출력 파일 생성 | 복사는 검증한 inode를 읽고, 쓰기와 권한 설정은 새로 만든 같은 출력 핸들을 거침 |

모델마다 명세는 `tla/<Model>.tla`와 `tla/<Model>.cfg`에, 증명은 `lean/<Model>.lean`에, 예시 트레이스는 `traces/<Model>.json`에 있습니다.

### TLC가 검사하는 속성

| 모델 | 이름 붙은 속성 |
|---|---|
| `SingleSendRecovery` | `SingleDelivery`, `NoBlindRetry`, `ExactSuccess`, `Bounded`, 그리고 시제 속성 `Settles` |
| `InboxCircuitBreaker` | `Conservation`, `Exclusive`, `BatchLimit`, `Ordered`, `Circuit`, `NoDuplicate` |
| `DailyRiskOrderGate` | `Exposure`, `Accounting`, `OrderState`, 그리고 액션 속성 `FailClosed` |
| `AtomicHookSwap` | `Durability`, `NoTornWrite`, `Installed`, `Restored`, 그리고 시제 속성 `Recovery` |
| `SignedTrustOverlay` | `NoUnverifiedLaneSatisfaction`, `MidResignUpdateFailsClosed`, `NoDowngradeToUnproven` |
| `LazyStdinSignalBridge` | `TypeOK`, `ZeroSpawnOnEmptyEOF`, `HandlerInstalled`, `NoOrphanedChildOnWrapperExit`, `ReapedBeforeReturn`, `PollReady`, `FastFailExitCodePreserved` |
| `PinnedDescriptorPackage` | `TypeOK`, `NoFifoBlockAndNoSymlinkFollowAtOpen`, `DescriptorPolicy`, `PackagedInodeEqualsValidatedInode`, `ExclusiveOutputPreventsSymlinkClobber` |

## 모델의 가정

- **복구.** 복구 모델은 일치하는 수신 확인을 신뢰할 수 있고, 부재가 확인된 뒤에 지연된 작업이 실행되지 않도록 막는 펜스가 있다고 가정합니다. 증거가 없으면 결과가 모호한 제출은 기다려야 합니다. 결국 정리된다는 속성은 약한 공정성을 가정합니다.
- **메일박스.** 메일박스 모델은 파일 시스템의 claim을 파일 ID의 원자적 이동으로 추상화합니다.
- **주문.** 주문 모델은 추상 단위를 사용하며, 이미 접수된 체결이 입력이 낡은 뒤에 도착하는 것을 허용합니다.
- **훅.** 훅 모델은 단일 슬롯 쓰기가 원자적이라고 가정합니다. 활성 속성은 크래시가 언젠가 멈춘다고 가정합니다.
- **신뢰 오버레이.** `SignedTrustOverlay`에서 승인은 오리진에 속합니다. 성공한 프로브와 서명된 오버레이는 변하지 않는 하나의 바이너리 리비전에 속합니다. 업데이트는 프로브와 활성 핀을 지우지만 진행 중인 초안은 그대로 둡니다. 게시할 때는 새 바이너리가 프로브를 통과했더라도 자신의 핀을 실행 중인 리비전과 비교합니다. 검증되지 않은 디스패치는 새 요청만 선택할 수 있습니다. 모델은 프로브와 서명 검사를 신뢰할 수 있는 입력으로 취급합니다. Lean 증명은 업데이트 횟수에 제한을 두지 않습니다.
- **시그널 브리지.** 시그널 브리지는 자식을 띄우기 전에 먼저 입력을 읽습니다. 트레이스는 버퍼링된 쓰기를 마친 다음, 자식의 빠른 실패와 늦게 도착한 행업을 관측합니다. 쓰기 도중에 실패하면 폴링하기 전에 파이프 끊김이 먼저 있어야 합니다. 래퍼는 종료 시그널을 보내기 전에 종료 상태를 얻을 수 있는지 확인합니다.
- **패키징.** 패키징 트레이스는 파일 하나를 열어 검증한 다음, 그 경로를 다른 파일로 바꿉니다. 출력 이름이 생성 뒤에 끊어진 링크로 바뀌더라도 복사와 권한 설정은 원래 핸들을 사용합니다. 모델은 디렉터리 항목이 바뀌는 것을 허용하지만 inode 내용은 고정입니다.

## `verify.sh`가 하는 일

하네스는 출력한 임시 디렉터리(`Evidence <dir>`)에 증거를 남깁니다. 모델마다 다음을 수행합니다.

1. 기준 모델에 TLC를 실행하고(`tlc -workers 1 -noGenerateSpecTE`) `No error has been found`가 나와야 합니다.
2. Lean 파일에 `sorry`, `admit`, `axiom`, `unsafe`가 있으면 거부한 뒤 `lean -DwarningAsError=true`를 실행합니다.
3. 격리된 사본에서 TLA+ 모델을 망가뜨립니다. 이 변이는 지정한 불변식을 위반해야 합니다.
4. 격리된 사본에서 Lean 증명을 망가뜨립니다. 이 변이는 증명에 실패해야 합니다.
5. 적합한 트레이스를 재생하며, 끝까지 완료되어야 합니다.
6. 잘못된 이벤트 순서를 재생하며, TLC 교착 상태에 도달해야 합니다.

검사기가 없거나 구문 분석 오류가 나면 하네스는 실패합니다. 모델 일곱 개와 증명 파일 일곱 개(정리 38개)에 대해 하네스는 변이 15개(TLA+ 여덟 개, Lean 일곱 개)를 잡아내고, 적합한 트레이스 일곱 개와 거부되는 트레이스 일곱 개를 검사합니다. 여덟 번째 TLA+ 변이는 `InboxCircuitBreaker`의 순서가 어긋난 배치이며, `Ordered`를 위반해야 합니다.

## 트레이스 재생

```sh
trace-to-tla traces/SingleSendRecovery.json
trace-to-tla traces/SignedTrustOverlay.json
trace-to-tla traces/LazyStdinSignalBridge.json
trace-to-tla traces/PinnedDescriptorPackage.json
trace-to-tla traces/AtomicHookSwap.json --emit
```

사용법은 `trace-to-tla TRACE.json [--emit]`입니다. 재생에 성공하면 `<Model>: <n> steps conform`이 출력됩니다.

트레이스에는 모델과, 비어 있지 않은 액션 배열을 지정합니다.

```json
{"model":"SingleSendRecovery","steps":["Submit","LostAck",{"event":"Receipt","after":{"delivered":1}}]}
```

- 액션 이름은 모델의 `Next`에 있는 이름을 사용합니다.
- 선택 사항인 `after` 객체는 액션 이후의 상태 필드를 제한합니다. 값은 불리언, 자연수, 식별자 문자열, 또는 배열로 표현한 자연수 집합입니다. 관측하지 않은 필드는 모델을 따릅니다.
- 선언된 필드와 액션만 사용할 수 있습니다.
- 생성되는 `Replay` 모듈은 원래 액션을 사용해 프로그램 카운터를 전진시킵니다. 막힌 액션이나 일관되지 않은 관측이 있으면 더 나아가지 못합니다. 마지막 위치에서만 스터터링할 수 있습니다.
- 재생은 유한한 접두부와 안전성 불변식만 검사합니다. 시제 속성은 전체 모델 검사에서 실행됩니다.
- `--emit`을 붙이면 TLC를 실행하지 않고 모듈만 확인할 수 있습니다.
- 단독으로 재생할 때는 필요하면 `TLC`에 실행 파일의 절대 경로를 지정하세요.

## 저장소 구성

| 경로 | 내용 |
|---|---|
| `tla/` | TLA+ 모듈 일곱 개와 각각의 TLC 설정 |
| `lean/` | Lean 4 증명 파일 일곱 개, 정리 38개 |
| `traces/` | 모델마다 하나씩 있는 적합한 JSON 트레이스 |
| `src/main.rs` | 트레이스 재생 도구 `trace-to-tla`(`#![forbid(unsafe_code)]`) |
| `verify.sh` | 하네스 전체: 기준 모델, 변이, 재생 |

## 라이선스

[MIT](LICENSE).
