# Lean 4 学習ノート

Lean 4.36.0 と Mathlib 4.36.0 を使います。VS Code でこのフォルダー全体を開いてください。

ZFC の課題で使う日本語の記法は、[日本語入力の対応表](ZFC/README.md#日本語入力の対応表) を参照してください。

## 最初の 5 分

1. [Study/Basics.lean](Study/Basics.lean) を開き、`#eval double 21` にカーソルを置く
2. 右側の Lean Infoview に `42` が出たら、`21` を `30` に変えて結果を確認する
3. [Study/Proofs.lean](Study/Proofs.lean) を開き、`square_add` の `by` の直後にカーソルを置く
4. `⊢` の右側に証明する等式が表示されたら、`ring` の末尾にカーソルを移して残りの目標がなくなることを確認する

Infoview が見えないときは `Ctrl+Shift+P` でコマンドパレットを開き、`Toggle InfoView` を検索して実行します。

## PowerShell から試す

新しい PowerShell で次のコマンドを実行します。

```powershell
Set-Location D:\work_space\Lean
lake env lean Study/Basics.lean
lake env lean Study/Proofs.lean
lake build
lake exe study
```

- `lake env lean` は指定したファイルを検査し、`#eval` や `#check` の結果を表示する
- `lake build` は [Study.lean](Study.lean) から読み込む練習ファイルと [Main.lean](Main.lean) をビルドする
- `lake exe study` は `main` を実行し、初期状態では「21 の 2 倍は 42 です。」と表示する

## 練習ファイルを増やす

`Study/Practice.lean` を作成して、次の例を試せます。

```lean
import Study.Basics

#eval double (double 5)
example : double 5 = 10 := by
  rfl
```

毎回のビルドでも検査したい場合は、`Study.lean` に `import Study.Practice` を追加します。

## 困ったとき

- `lake` が見つからない場合は、VS Code やターミナルを完全に終了して開き直す
- 別の PC で再構築する場合は、Git と Elan の導入後にこのフォルダーで `lake exe cache get`、`lake build` の順で実行する
- Lean のバージョンは `lean-toolchain`、依存ライブラリのリビジョンは `lake-manifest.json` に記録される
