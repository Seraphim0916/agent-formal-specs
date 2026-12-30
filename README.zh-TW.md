<div align="center">

# agent-formal-specs

<img src="docs/hero.zh-TW.png" alt="agent-formal-specs 把七個失效處理的 TLA+ 模型配上 Lean 4 安全性證明，並確認刻意植入的變異體都會被抓到" width="820"/>

[![license](https://img.shields.io/badge/license-MIT-blue)](LICENSE)
[![TLA+](https://img.shields.io/badge/TLA%2B-7_models-4c9aff)](tla)
[![Lean 4](https://img.shields.io/badge/Lean_4-38_theorems-4c9aff)](lean)

[English](README.md) · **繁體中文** · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · [한국어](README.ko.md)

</div>

## agent-formal-specs 是什麼？

這裡收錄七個小型模型，描述代理工具在出錯時該怎麼處理。每個模型都是一組搭配：一份可執行的 TLA+ 狀態機加上 TLC 設定檔，以及一份 Lean 4 證明，證明對應的安全性質。只要一支腳本就能把全部檢查一遍，接著再故意把每個模型弄壞，確認檢查工具真的會發現。

這些證明只涵蓋特定的抽象層次，並不主張兩種語言之間有經過機械化證明的等價關係。

## 快速上手

需要準備 Lean 4（含 Std）、執行在 Java 上的 TLC、Rust 2024 與 Bash。請讓 TLC 能在 `PATH` 上以 `tlc` 這個名字呼叫。軌跡工具在建置時就把模型內嵌進執行檔，所以改過模型之後要重新建置。

```sh
cargo build --locked
cargo test --locked
export PATH="$PWD/target/debug:$PATH"
./verify.sh
```

全部通過時，`verify.sh` 最後會印出這一行：

```text
7 models, 7 proofs, 15 mutants, 7 conforming and 7 rejected traces
```

## 七個模型

| 模型 | TLC 檢查範圍 | Lean 證明結果 |
|---|---|---|
| `SingleSendRecovery` | 兩次嘗試、請求遺失或確認遺失、有隔離保護的否定證據 | 最多送達一次、成功時恰好一次、送達之後不再重試 |
| `InboxCircuitBreaker` | 五個有順序的檔案、每批最多兩個、在收到回條或證明不存在之前維持停機 | 守恆、批次大小、已驗證數量單調不減，停機狀態下不派送 |
| `DailyRiskOrderGate` | 上限五個單位、委託量三、部分成交、取消與換日 | 適用於一般自然數的保留量與成交量帳務，准入採失敗關閉 |
| `AtomicHookSwap` | 五個用戶端、保存的原始映像、封存的日誌、安裝與復原途中當機 | 在可達的變更之後，任意位元組映像都能原樣還原 |
| `SignedTrustOverlay` | 三個二進位版本、簽署途中更新、簽章遭竄改，以及嚴格或可選的請求 | 通過驗證的派送必須有目前版本的證據；更新之後，過期草稿無法發布；嚴格請求不能退回未驗證路徑 |
| `LazyStdinSignalBridge` | 空輸入、一個子行程、一個外部訊號，以及以狀態 1、42 或 255 快速結束 | 空輸入不會產生子行程。不論寫入完成或遇到管線中斷，包裝程式都會回收子行程並保留它的結束狀態 |
| `PinnedDescriptorPackage` | 兩個可執行檔、會變動的目錄項目，以及獨占建立輸出檔 | 複製時讀的是已驗證的 inode，寫入與設定權限都透過同一個新建的輸出控制代碼 |

每個模型的規格放在 `tla/<Model>.tla` 與 `tla/<Model>.cfg`，證明放在 `lean/<Model>.lean`，範例軌跡放在 `traces/<Model>.json`。

### TLC 檢查的性質

| 模型 | 具名性質 |
|---|---|
| `SingleSendRecovery` | `SingleDelivery`、`NoBlindRetry`、`ExactSuccess`、`Bounded`，以及時序性質 `Settles` |
| `InboxCircuitBreaker` | `Conservation`、`Exclusive`、`BatchLimit`、`Ordered`、`Circuit`、`NoDuplicate` |
| `DailyRiskOrderGate` | `Exposure`、`Accounting`、`OrderState`，以及動作性質 `FailClosed` |
| `AtomicHookSwap` | `Durability`、`NoTornWrite`、`Installed`、`Restored`，以及時序性質 `Recovery` |
| `SignedTrustOverlay` | `NoUnverifiedLaneSatisfaction`、`MidResignUpdateFailsClosed`、`NoDowngradeToUnproven` |
| `LazyStdinSignalBridge` | `TypeOK`、`ZeroSpawnOnEmptyEOF`、`HandlerInstalled`、`NoOrphanedChildOnWrapperExit`、`ReapedBeforeReturn`、`PollReady`、`FastFailExitCodePreserved` |
| `PinnedDescriptorPackage` | `TypeOK`、`NoFifoBlockAndNoSymlinkFollowAtOpen`、`DescriptorPolicy`、`PackagedInodeEqualsValidatedInode`、`ExclusiveOutputPreventsSymlinkClobber` |

## 模型的假設

- **復原。** 復原模型假設相符的回條可以信任，而且有一道隔離機制（fence），能在「確認不存在」之後阻止延遲的操作再被執行。沒有證據時，結果不明的送出必須等待。最終會收斂的性質則假設弱公平性。
- **信箱。** 信箱模型把檔案系統上的認領抽象成檔案 ID 的原子搬移。
- **委託單。** 委託單模型使用抽象單位，並允許已經准入的成交在輸入過期之後才到達。
- **Hook。** Hook 模型假設單一槽位的寫入是原子的；活性則假設當機終究會停止。
- **信任覆蓋層。** 在 `SignedTrustOverlay` 裡，核准屬於來源（origin）。成功的探測與已簽署的覆蓋層都屬於同一個不可變的二進位版本。更新會清掉探測結果與目前的釘選，但進行中的草稿保持不變。發布時會拿自己的釘選與執行中的版本比對，即使新的二進位檔已通過探測也一樣。只有新的請求才能選擇未驗證的派送。模型把探測與簽章檢查視為可信任的輸入。Lean 的證明允許任意多次更新。
- **訊號橋接。** 訊號橋接會先讀取、再產生子行程。它的軌跡先完成一次緩衝寫入，接著觀察到子行程快速失敗與晚到的掛斷訊號。如果失敗發生在寫入途中，則必須先出現管線中斷才會進入輪詢。包裝程式在送出終止訊號之前，會先檢查是否已經有結束狀態可取。
- **封裝。** 封裝軌跡先開啟一個檔案、驗證它，然後把它的路徑換成另一個檔案。即使輸出檔名在建立之後被懸空連結取代，複製與設定權限仍使用原本的控制代碼。模型允許目錄項目變動，但 inode 內容保持不變。

## `verify.sh` 做了什麼

驗證腳本會把證據保留在它印出的暫存目錄裡（`Evidence <dir>`）。對每個模型，它會：

1. 對原始模型執行 TLC（`tlc -workers 1 -noGenerateSpecTE`），而且必須出現 `No error has been found`。
2. 只要 Lean 檔案裡出現 `sorry`、`admit`、`axiom` 或 `unsafe` 就拒絕，接著執行 `lean -DwarningAsError=true`。
3. 在隔離的副本裡破壞 TLA+ 模型。這個變異體必須違反指定的不變量。
4. 在隔離的副本裡破壞 Lean 證明。這個變異體必須讓證明失敗。
5. 重播相符的軌跡，而且必須跑完。
6. 重播一段不合法的事件序列，而且必須走到 TLC 的死結（deadlock）。

缺少檢查工具或出現剖析錯誤，整個驗證就算失敗。七個模型加上七份證明檔（共 38 條定理），驗證腳本一共抓到 15 個變異體（TLA+ 八個、Lean 七個），並檢查七條相符與七條被拒的軌跡。第八個 TLA+ 變異體是 `InboxCircuitBreaker` 裡順序錯亂的批次，它必須違反 `Ordered`。

## 重播軌跡

```sh
trace-to-tla traces/SingleSendRecovery.json
trace-to-tla traces/SignedTrustOverlay.json
trace-to-tla traces/LazyStdinSignalBridge.json
trace-to-tla traces/PinnedDescriptorPackage.json
trace-to-tla traces/AtomicHookSwap.json --emit
```

用法是 `trace-to-tla TRACE.json [--emit]`。重播成功時會印出 `<Model>: <n> steps conform`。

一份軌跡要指定模型，以及一個非空的動作陣列。

```json
{"model":"SingleSendRecovery","steps":["Submit","LostAck",{"event":"Receipt","after":{"delivered":1}}]}
```

- 動作名稱請使用模型 `Next` 裡的名稱。
- 選用的 `after` 物件可以限制動作之後的狀態欄位，值可以是布林值、自然數、識別字字串，或以陣列表示的自然數集合。沒有觀測到的欄位則依模型推進。
- 只能使用模型宣告過的欄位與動作。
- 產生出來的 `Replay` 模組沿用原本的動作來推進程式計數器。被擋下的動作或不一致的觀測會讓它無法前進。只有最後一個位置可以原地停留（stutter）。
- 重播只檢查有限前綴與安全性不變量；時序性質要在完整的模型檢查裡才會執行。
- 加上 `--emit` 可以只檢視產生的模組，不執行 TLC。
- 如果要單獨重播，可以把 `TLC` 設成執行檔的絕對路徑。

## 儲存庫結構

| 路徑 | 內容 |
|---|---|
| `tla/` | 七個 TLA+ 模組與各自的 TLC 設定檔 |
| `lean/` | 七份 Lean 4 證明檔，共 38 條定理 |
| `traces/` | 每個模型各一條相符的 JSON 軌跡 |
| `src/main.rs` | 軌跡重播工具 `trace-to-tla`（`#![forbid(unsafe_code)]`） |
| `verify.sh` | 完整的驗證流程：原始模型、變異體與重播 |

## 授權

[MIT](LICENSE)。
