# Prove2Meの提出手順
状態：Leanによる直接提出ファイルの再確認とNanodaによる独立検証（21,960宣言、エラーなし）成功。外部受理は未取得。
公式URL https://prove2.me/theorems/497f44ce-e0b0-5318-b231-1e1e68325eeb
公式ガイド https://github.com/prove2me/prove2me_workspace/blob/main/references/prove.md

1. アカウントから公式APIのアクセストークンを本人が取得。公開提出の意味と利用規定を確認。トークンは他人やAIに共有しない。
2. このフォルダに solution.lean と explanation.md があること、対象IDとproof_type=disproveであることを確認。最終承認後にのみBash（WindowsはWSL等）で次の操作。
```bash
read -rs -p "Prove2Me access token: " TOKEN; echo
curl --fail-with-body -X POST https://prove2.me/api/v1/verify \
  -H "Authorization: Bearer $TOKEN" \
  -F "theorem_id=497f44ce-e0b0-5318-b231-1e1e68325eeb" \
  -F "proof_type=disprove" \
  -F "file=@solution.lean" \
  -F "explanation=<explanation.md"
```
3. 返却された submission_id を控え、実際のIDを入力して判定を確認。
```bash
read -r -p "Submission ID: " SID
curl --fail-with-body "https://prove2.me/api/v1/verify?submission_id=$SID" \
  -H "Authorization: Bearer $TOKEN"
unset TOKEN
```
4. ACCEPTEDなら実際のID、判定、時刻、リンクを保存。PENDINGは待機。SKETCH_ACCEPTEDを直接証明受理と呼ばない。CE/WA/SORRY/FAILED/ERRORは未受理。長大な直接コードでタイムアウトする場合は公式手順で分解するか管理者に相談。認定前は必ずsolution candidateとして報告する。
