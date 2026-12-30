<div align="center">

# agent-formal-specs

<img src="docs/hero.ja.png" alt="agent-formal-specs は障害処理の TLA+ モデル 7 つを Lean 4 の安全性証明と組にし、仕込んだミュータントが検出されることを確かめる" width="820"/>

[![license](https://img.shields.io/badge/license-MIT-blue)](LICENSE)
[![TLA+](https://img.shields.io/badge/TLA%2B-7_models-4c9aff)](tla)
[![Lean 4](https://img.shields.io/badge/Lean_4-38_theorems-4c9aff)](lean)

[English](README.md) · [繁體中文](README.zh-TW.md) · [简体中文](README.zh-CN.md) · **日本語** · [한국어](README.ko.md)

</div>

## agent-formal-specs とは

エージェント向けツールの障害処理を扱う、小さなモデルが 7 つ入っています。各モデルは 2 つで 1 組です。TLC の設定を添えた実行可能な TLA+ 状態機械と、対応する安全性を示す Lean 4 の証明です。スクリプト 1 本ですべてを検査し、そのあとで各モデルをわざと壊して、検査器がきちんと気づくことを確かめます。

証明が対象とするのは特定の抽象化です。2 つの言語のあいだの等価性を機械的に証明したとは主張していません。

## クイックスタート

Lean 4（Std 付き）、Java 上で動く TLC、Rust 2024、Bash が必要です。TLC は `PATH` 上で `tlc` として呼び出せるようにしてください。トレース用のバイナリはビルド時にモデルを埋め込むため、モデルを編集したら再ビルドします。

```sh
cargo build --locked
cargo test --locked
export PATH="$PWD/target/debug:$PATH"
./verify.sh
```

すべて成立すると、`verify.sh` は最後に次の行を表示します。

```text
7 models, 7 proofs, 15 mutants, 7 conforming and 7 rejected traces
```

## 7 つのモデル

| モデル | TLC の検査範囲 | Lean の結果 |
|---|---|---|
| `SingleSendRecovery` | 2 回の試行、リクエストまたは確認応答の消失、フェンス付きの否定的証拠 | 配信は高々 1 回、成功時はちょうど 1 回、配信後は再試行しない |
| `InboxCircuitBreaker` | 順序付きの 5 ファイル、最大 2 件のバッチ、受領証または不在の証明が得られるまで停止 | 保存則、バッチサイズ、検証済み件数の単調性、停止中はディスパッチしない |
| `DailyRiskOrderGate` | 上限 5 単位、サイズ 3、部分約定、取消、日付の切り替え | 一般の自然数に対する予約と約定の会計、フェイルクローズな受付 |
| `AtomicHookSwap` | 5 つのクライアント、保存した元イメージ、封印されたジャーナル、インストール中と復旧中のクラッシュ | 到達可能な変更のあとで、任意のバイト列イメージを正確に復元 |
| `SignedTrustOverlay` | 3 つのバイナリリビジョン、署名中の更新、署名の改ざん、厳格または任意のリクエスト | 検証済みディスパッチには現行の証拠が必要。更新後は古いドラフトを公開できない。厳格なリクエストはフォールバックできない |
| `LazyStdinSignalBridge` | 空の入力、子プロセス 1 つ、外部シグナル 1 つ、ステータス 1・42・255 での即時終了 | 空の入力では子プロセスを起動しない。書き込みが完了しても、パイプが壊れても、ラッパーは子プロセスを回収し、その終了ステータスを保つ |
| `PinnedDescriptorPackage` | 実行可能ファイル 2 つ、変化するディレクトリエントリ、排他的な出力ファイル作成 | コピーは検証済みの inode を読み、書き込みと権限設定は同じ新しい出力ハンドルを通す |

各モデルの仕様は `tla/<Model>.tla` と `tla/<Model>.cfg`、証明は `lean/<Model>.lean`、サンプルのトレースは `traces/<Model>.json` にあります。

### TLC が検査する性質

| モデル | 名前付きの性質 |
|---|---|
| `SingleSendRecovery` | `SingleDelivery`、`NoBlindRetry`、`ExactSuccess`、`Bounded`、および時相性質 `Settles` |
| `InboxCircuitBreaker` | `Conservation`、`Exclusive`、`BatchLimit`、`Ordered`、`Circuit`、`NoDuplicate` |
| `DailyRiskOrderGate` | `Exposure`、`Accounting`、`OrderState`、およびアクション性質 `FailClosed` |
| `AtomicHookSwap` | `Durability`、`NoTornWrite`、`Installed`、`Restored`、および時相性質 `Recovery` |
| `SignedTrustOverlay` | `NoUnverifiedLaneSatisfaction`、`MidResignUpdateFailsClosed`、`NoDowngradeToUnproven` |
| `LazyStdinSignalBridge` | `TypeOK`、`ZeroSpawnOnEmptyEOF`、`HandlerInstalled`、`NoOrphanedChildOnWrapperExit`、`ReapedBeforeReturn`、`PollReady`、`FastFailExitCodePreserved` |
| `PinnedDescriptorPackage` | `TypeOK`、`NoFifoBlockAndNoSymlinkFollowAtOpen`、`DescriptorPolicy`、`PackagedInodeEqualsValidatedInode`、`ExclusiveOutputPreventsSymlinkClobber` |

## モデルの前提

- **リカバリ。** リカバリのモデルは、一致する受領証が信頼できること、そして不在が証明されたあとに遅延した操作が実行されるのを防ぐフェンスがあることを前提とします。証拠がなければ、結果の曖昧な送信は待たなければなりません。最終的に決着する性質は弱公平性を仮定します。
- **メールボックス。** メールボックスのモデルは、ファイルシステム上の claim をファイル ID のアトミックな移動として抽象化します。
- **注文。** 注文のモデルは抽象的な単位を使い、すでに受け付けた約定が、入力が古くなったあとに届くことを許します。
- **フック。** フックのモデルは、単一スロットへの書き込みがアトミックであることを仮定します。活性については、クラッシュがいずれ止まることを仮定します。
- **信頼オーバーレイ。** `SignedTrustOverlay` では、承認はオリジンに属します。成功したプローブと署名済みオーバーレイは、1 つの不変なバイナリリビジョンに属します。更新するとプローブと有効なピンは消えますが、作成途中のドラフトはそのまま残ります。公開時には、新しいバイナリがプローブに合格していても、自分のピンを実行中のリビジョンと比較します。未検証のディスパッチを選べるのは新しいリクエストだけです。モデルはプローブと署名検査を信頼できる入力として扱います。Lean の証明は任意の回数の更新を許します。
- **シグナルブリッジ。** シグナルブリッジは、子プロセスを起動する前に入力を読みます。そのトレースは、バッファされた書き込みを完了したあと、子プロセスの即時失敗と遅れて届くハングアップを観測します。書き込み中に失敗した場合は、ポーリングの前にパイプの破損が必要です。ラッパーは終了シグナルを送る前に、終了ステータスが取得できるかを確認します。
- **パッケージング。** パッケージングのトレースは、ファイルを 1 つ開いて検証し、そのあとパスを別のファイルに差し替えます。出力名が作成後に宙ぶらりんのリンクへ置き換えられても、コピーと権限設定は元のハンドルを使います。モデルはディレクトリエントリの変化を許しますが、inode の内容は固定です。

## `verify.sh` が行うこと

ハーネスは、表示した一時ディレクトリ（`Evidence <dir>`）に証拠を残します。モデルごとに次を行います。

1. ベースラインに対して TLC を実行し（`tlc -workers 1 -noGenerateSpecTE`）、`No error has been found` を要求します。
2. Lean ファイルに `sorry`、`admit`、`axiom`、`unsafe` があれば拒否し、そのうえで `lean -DwarningAsError=true` を実行します。
3. 隔離したコピーの TLA+ モデルを壊します。このミュータントは、指定した不変条件に違反しなければなりません。
4. 隔離したコピーの Lean 証明を壊します。このミュータントは、証明に失敗しなければなりません。
5. 適合するトレースをリプレイし、最後まで完了することを確認します。
6. 不正なイベント列をリプレイし、TLC のデッドロックに到達することを確認します。

検査器が見つからない場合や構文解析エラーがあった場合、ハーネスは失敗します。7 つのモデルと 7 つの証明ファイル（38 定理）に対して、ハーネスは 15 個のミュータント（TLA+ が 8、Lean が 7）を検出し、適合するトレース 7 本と拒否されるトレース 7 本を検査します。8 個目の TLA+ ミュータントは `InboxCircuitBreaker` の順序が乱れたバッチで、`Ordered` に違反しなければなりません。

## トレースをリプレイする

```sh
trace-to-tla traces/SingleSendRecovery.json
trace-to-tla traces/SignedTrustOverlay.json
trace-to-tla traces/LazyStdinSignalBridge.json
trace-to-tla traces/PinnedDescriptorPackage.json
trace-to-tla traces/AtomicHookSwap.json --emit
```

使い方は `trace-to-tla TRACE.json [--emit]` です。リプレイに成功すると `<Model>: <n> steps conform` と表示されます。

トレースには、モデルと、空でないアクションの配列を指定します。

```json
{"model":"SingleSendRecovery","steps":["Submit","LostAck",{"event":"Receipt","after":{"delivered":1}}]}
```

- アクション名は、モデルの `Next` にある名前を使います。
- 省略可能な `after` オブジェクトは、アクション後の状態フィールドを制約します。値は真偽値、自然数、識別子の文字列、または配列で表した自然数の集合です。観測していないフィールドはモデルに従います。
- 使えるのは、宣言済みのフィールドとアクションだけです。
- 生成される `Replay` モジュールは、元のアクションを使ってプログラムカウンタを進めます。ブロックされたアクションや矛盾した観測があると、先へ進めません。スタッタリングできるのは最後の位置だけです。
- リプレイが検査するのは有限のプレフィックスと安全性の不変条件です。時相性質は完全なモデル検査で実行されます。
- `--emit` を付けると、TLC を実行せずにモジュールだけを確認できます。
- 単独でリプレイする場合は、必要に応じて `TLC` に実行ファイルの絶対パスを設定してください。

## リポジトリの構成

| パス | 内容 |
|---|---|
| `tla/` | 7 つの TLA+ モジュールと、それぞれの TLC 設定 |
| `lean/` | 7 つの Lean 4 証明ファイル、38 定理 |
| `traces/` | モデルごとに 1 本の適合する JSON トレース |
| `src/main.rs` | トレースをリプレイする `trace-to-tla`（`#![forbid(unsafe_code)]`） |
| `verify.sh` | ハーネス全体：ベースライン、ミュータント、リプレイ |

## ライセンス

[MIT](LICENSE)。
