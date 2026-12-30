<div align="center">

# agent-formal-specs

<img src="docs/hero.zh-CN.png" alt="agent-formal-specs 把七个失效处理的 TLA+ 模型配上 Lean 4 安全性证明，并确认刻意植入的变异体都会被抓到" width="820"/>

[![license](https://img.shields.io/badge/license-MIT-blue)](LICENSE)
[![TLA+](https://img.shields.io/badge/TLA%2B-7_models-4c9aff)](tla)
[![Lean 4](https://img.shields.io/badge/Lean_4-38_theorems-4c9aff)](lean)

[English](README.md) · [繁體中文](README.zh-TW.md) · **简体中文** · [日本語](README.ja.md) · [한국어](README.ko.md)

</div>

## agent-formal-specs 是什么？

这里收录七个小型模型，描述智能体工具在出错时该怎么处理。每个模型都是一组搭配：一份可运行的 TLA+ 状态机加上 TLC 配置文件，以及一份 Lean 4 证明，证明对应的安全性质。只要一个脚本就能把全部检查一遍，接着再故意把每个模型弄坏，确认检查工具真的会发现。

这些证明只涵盖特定的抽象层次，并不主张两种语言之间有经过机械化证明的等价关系。

## 快速上手

需要准备 Lean 4（含 Std）、运行在 Java 上的 TLC、Rust 2024 与 Bash。请让 TLC 能在 `PATH` 上以 `tlc` 这个名字调用。轨迹工具在构建时就把模型内嵌进可执行文件，所以改过模型之后要重新构建。

```sh
cargo build --locked
cargo test --locked
export PATH="$PWD/target/debug:$PATH"
./verify.sh
```

全部通过时，`verify.sh` 最后会打印这一行：

```text
7 models, 7 proofs, 15 mutants, 7 conforming and 7 rejected traces
```

## 七个模型

| 模型 | TLC 检查范围 | Lean 证明结果 |
|---|---|---|
| `SingleSendRecovery` | 两次尝试、请求遗失或确认遗失、有隔离保护的否定证据 | 最多送达一次、成功时恰好一次、送达之后不再重试 |
| `InboxCircuitBreaker` | 五个有顺序的文件、每批最多两个、在收到回执或证明不存在之前维持停机 | 守恒、批次大小、已验证数量单调不减，停机状态下不派送 |
| `DailyRiskOrderGate` | 上限五个单位、委托量三、部分成交、取消与换日 | 适用于一般自然数的保留量与成交量账务，准入采用故障关闭 |
| `AtomicHookSwap` | 五个客户端、保存的原始映像、封存的日志、安装与恢复途中崩溃 | 在可达的变更之后，任意字节映像都能原样还原 |
| `SignedTrustOverlay` | 三个二进制版本、签署途中更新、签名遭篡改，以及严格或可选的请求 | 通过验证的派送必须有当前版本的证据；更新之后，过期草稿无法发布；严格请求不能退回未验证路径 |
| `LazyStdinSignalBridge` | 空输入、一个子进程、一个外部信号，以及以状态 1、42 或 255 快速结束 | 空输入不会生成子进程。不论写入完成或遇到管道中断，包装程序都会回收子进程并保留它的退出状态 |
| `PinnedDescriptorPackage` | 两个可执行文件、会变动的目录项，以及独占创建输出文件 | 复制时读的是已验证的 inode，写入与设置权限都通过同一个新建的输出句柄 |

每个模型的规格放在 `tla/<Model>.tla` 与 `tla/<Model>.cfg`，证明放在 `lean/<Model>.lean`，示例轨迹放在 `traces/<Model>.json`。

### TLC 检查的性质

| 模型 | 命名性质 |
|---|---|
| `SingleSendRecovery` | `SingleDelivery`、`NoBlindRetry`、`ExactSuccess`、`Bounded`，以及时序性质 `Settles` |
| `InboxCircuitBreaker` | `Conservation`、`Exclusive`、`BatchLimit`、`Ordered`、`Circuit`、`NoDuplicate` |
| `DailyRiskOrderGate` | `Exposure`、`Accounting`、`OrderState`，以及动作性质 `FailClosed` |
| `AtomicHookSwap` | `Durability`、`NoTornWrite`、`Installed`、`Restored`，以及时序性质 `Recovery` |
| `SignedTrustOverlay` | `NoUnverifiedLaneSatisfaction`、`MidResignUpdateFailsClosed`、`NoDowngradeToUnproven` |
| `LazyStdinSignalBridge` | `TypeOK`、`ZeroSpawnOnEmptyEOF`、`HandlerInstalled`、`NoOrphanedChildOnWrapperExit`、`ReapedBeforeReturn`、`PollReady`、`FastFailExitCodePreserved` |
| `PinnedDescriptorPackage` | `TypeOK`、`NoFifoBlockAndNoSymlinkFollowAtOpen`、`DescriptorPolicy`、`PackagedInodeEqualsValidatedInode`、`ExclusiveOutputPreventsSymlinkClobber` |

## 模型的假设

- **恢复。** 恢复模型假设相符的回执可以信任，而且有一道隔离机制（fence），能在“确认不存在”之后阻止延迟的操作再被运行。没有证据时，结果不明的发送必须等待。最终会收敛的性质则假设弱公平性。
- **信箱。** 信箱模型把文件系统上的认领抽象成文件 ID 的原子移动。
- **委托单。** 委托单模型使用抽象单位，并允许已经准入的成交在输入过期之后才到达。
- **Hook。** Hook 模型假设单一槽位的写入是原子的；活性则假设崩溃终究会停止。
- **信任覆盖层。** 在 `SignedTrustOverlay` 里，批准属于来源（origin）。成功的探测与已签署的覆盖层都属于同一个不可变的二进制版本。更新会清掉探测结果与当前的版本固定（pin），但进行中的草稿保持不变。发布时会拿自己的 pin 与运行中的版本比对，即使新的二进制文件已通过探测也一样。只有新的请求才能选择未验证的派送。模型把探测与签名检查视为可信任的输入。Lean 的证明允许任意多次更新。
- **信号桥接。** 信号桥接会先读取、再生成子进程。它的轨迹先完成一次缓冲写入，接着观察到子进程快速失败与晚到的挂断信号。如果失败发生在写入途中，则必须先出现管道中断才会进入轮询。包装程序在发出终止信号之前，会先检查是否已经有退出状态可取。
- **封装。** 封装轨迹先打开一个文件、验证它，然后把它的路径换成另一个文件。即使输出文件名在创建之后被悬空链接取代，复制与设置权限仍使用原本的句柄。模型允许目录项变动，但 inode 内容保持不变。

## `verify.sh` 做了什么

验证脚本会把证据保留在它打印的临时目录里（`Evidence <dir>`）。对每个模型，它会：

1. 对原始模型运行 TLC（`tlc -workers 1 -noGenerateSpecTE`），而且必须出现 `No error has been found`。
2. 只要 Lean 文件里出现 `sorry`、`admit`、`axiom` 或 `unsafe` 就拒绝，接着运行 `lean -DwarningAsError=true`。
3. 在隔离的副本里破坏 TLA+ 模型。这个变异体必须违反指定的不变量。
4. 在隔离的副本里破坏 Lean 证明。这个变异体必须让证明失败。
5. 重放相符的轨迹，而且必须跑完。
6. 重放一段不合法的事件序列，而且必须走到 TLC 的死锁（deadlock）。

缺少检查工具或出现解析错误，整个验证就算失败。七个模型加上七份证明文件（共 38 条定理），验证脚本一共抓到 15 个变异体（TLA+ 八个、Lean 七个），并检查七条相符与七条被拒的轨迹。第八个 TLA+ 变异体是 `InboxCircuitBreaker` 里顺序错乱的批次，它必须违反 `Ordered`。

## 重放轨迹

```sh
trace-to-tla traces/SingleSendRecovery.json
trace-to-tla traces/SignedTrustOverlay.json
trace-to-tla traces/LazyStdinSignalBridge.json
trace-to-tla traces/PinnedDescriptorPackage.json
trace-to-tla traces/AtomicHookSwap.json --emit
```

用法是 `trace-to-tla TRACE.json [--emit]`。重放成功时会打印 `<Model>: <n> steps conform`。

一份轨迹要指定模型，以及一个非空的动作数组。

```json
{"model":"SingleSendRecovery","steps":["Submit","LostAck",{"event":"Receipt","after":{"delivered":1}}]}
```

- 动作名称请使用模型 `Next` 里的名称。
- 可选的 `after` 对象可以限制动作之后的状态字段，值可以是布尔值、自然数、标识符字符串，或以数组表示的自然数集合。没有观测到的字段则依模型推进。
- 只能使用模型声明过的字段与动作。
- 生成出来的 `Replay` 模块沿用原本的动作来推进程序计数器。被拦下的动作或不一致的观测会让它无法前进。只有最后一个位置可以原地停留（stutter）。
- 重放只检查有限前缀与安全性不变量；时序性质要在完整的模型检查里才会运行。
- 加上 `--emit` 可以只查看生成的模块，不运行 TLC。
- 如果要单独重放，可以把 `TLC` 设成可执行文件的绝对路径。

## 仓库结构

| 路径 | 内容 |
|---|---|
| `tla/` | 七个 TLA+ 模块与各自的 TLC 配置文件 |
| `lean/` | 七份 Lean 4 证明文件，共 38 条定理 |
| `traces/` | 每个模型各一条相符的 JSON 轨迹 |
| `src/main.rs` | 轨迹重放工具 `trace-to-tla`（`#![forbid(unsafe_code)]`） |
| `verify.sh` | 完整的验证流程：原始模型、变异体与重放 |

## 许可证

[MIT](LICENSE)。
