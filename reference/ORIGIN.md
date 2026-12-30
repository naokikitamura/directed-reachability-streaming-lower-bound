# 対象と由来

- [Prove2Me の問題](https://prove2.me/theorems/497f44ce-e0b0-5318-b231-1e1e68325eeb)　TCS500 #285、TCS-6556、登録名 `TCS500.Atlas.TCS6556`。原文を `statement.txt` に収録した。未証明の問題用スタブは省略している。
- [TCS500 原版の該当箇所](https://github.com/vaclavrozhon/TCS500/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Streams.lean#L58)　Václav Rozhoň による形式化。原版のプロジェクトは別の Lean 版を使うので、本セットでは Prove2Me 版に統一した。
- [Formalpedia の固定スナップショット](https://github.com/prove2me/formalpedia/tree/919d330fa98a790175cff0dde487f3b2602b875f/envs/0df444a)　公開定義と問題の出典。公開データのライセンスと書き出し時の情報は `LICENSE-Formalpedia.txt` と `MANIFEST.json` にある。v7 の私稿・検算データは別資料で、これらの公開データのライセンスを私稿に適用するものではない。
- [環境の説明](https://github.com/prove2me/prove2me_workspace/blob/main/references/lean-setup.md) と [将来の提出形式](https://github.com/prove2me/prove2me_workspace/blob/main/references/prove.md)。本ファイルはローカル開発時の由来を記録したものである。外部提出・承認の状況は公開版の README.md を参照。

## 定義の照合

依存順は [Foundations](https://prove2.me/theorems/59d04fc9-8a36-5937-a660-4117fc7edd1d) → [Automata](https://prove2.me/theorems/ec7fdfaa-8149-541f-bc54-133354cc6675) → [Network](https://prove2.me/theorems/2f551d7c-b9a2-52de-b220-b0d1290ceee0) → [Streams](https://prove2.me/theorems/5e8f0344-0b51-52c9-aeb1-9e35d0805a84)。Network は Streams の依存先である。

書き出し専用のモジュール階層 `hex_XX.hex_YY.` が付いた import を Prove2Me の通常のパスに戻した。各ファイル冒頭に変更についてのコメントを付け、出典と著者を残した。Foundations には取り除く階層がない。最初の import 以降を UTF-8、LF、末尾改行 1 個で比較すると、4 本とも Prove2Me 掲載本文の SHA-256 と一致した。

`hashes.json` には原本の URL と SHA-256、同梱版のファイル全体の SHA-256、掲載本文の URL と SHA-256 を収録した。`fixed.sha256` は受け渡し時の版違い・破損を検出するための記録である。
