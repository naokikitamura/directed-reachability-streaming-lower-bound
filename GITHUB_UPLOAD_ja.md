# #285 GitHub v1.0.0 公開手順

対象リポジトリ
https://github.com/naokikitamura/directed-reachability-streaming-lower-bound

このZIPはリポジトリのルートに置くファイル一式です。展開して README.md、Reach285/、Definitions/、lakefile.lean が同じ階層にあることを確認します。既にある証明の内容は変更していません。Releaseドラフトが既にある場合はそのまま利用できます。

1. GitHubでリポジトリを開き、main ブランチの既存ファイルを確認します。
2. 旧公開用ZIPをアップロード済みなら、更新された README.md、CITATION.cff、LICENSE-NOTE.md、NOTICE、.gitignore、.gitattributes、docs/、paper/、verification/、submissions/、RELEASE_NOTES.md、GITHUB_UPLOAD_ja.md、SHA256SUMS.txt を主に更新します。旧版に存在しないファイルも追加します。GitHubのWebアップロードでは一度に最大100ファイル、1ファイル25 MBの制約に注意し、必要に応じて複数回に分けます。Webアップロード規定: https://docs.github.com/en/repositories/working-with-files/managing-files/adding-a-file-to-a-repository 。ファイルの階層を保持し、ZIPそのものをリポジトリ内に置くだけで済ませないでください。
3. GitHubのmainを最新版へ更新した後、別途この完全ZIPをReleaseの添付ファイルとして置けます。Releaseのタグは v1.0.0、Targetは更新済みmainを指定します。まだ未公開であることを想定した版です。既にv1.0.0を公開していた場合は既存のタグを動かさず、v1.0.1等として新規公開してください。
4. RELEASE_NOTES.md のタイトルと本文をRelease画面へ貼り付けます。
5. 研究成果がAI主導であり、人間による詳細な精査未完了という記述と、公開する論文のライセンスを本人が確認します。リポジトリのVisibilityをPublicにして、公開を決定した時点でPublish releaseを押します。
6. ログアウト状態でもREADME・論文・Leanコード・Releaseの添付ZIPが閲覧できることを確認します。公開日時・commit SHA・Release URL・ZIPのSHA-256を保存します。
7. submissions/ にHexagon、Prove2Me、TCS500の情報と提出用草稿があります。実際のRelease等のURLや判定は取得してから差し替えます。本文に含まれる未取得のIDを推測しないでください。

この資料作成時に外部公開や投稿は実行していません。リポジトリの現状やドラフトは本人が確認してください。
