-- #eval の行にカーソルを置くと、右側の Infoview で結果を確認できます。
#eval 2 + 3 * 4

-- Nat は 0 以上の整数を表す型です。
def double (n : Nat) : Nat := n + n

#check double
#eval double 21
#eval [1, 2, 3].map double

-- rfl は両辺が定義を展開して同じになることを確認します。
example (n : Nat) : double n = n + n := by
  rfl

-- 練習：double を参考に triple を定義して、triple 7 を評価してみましょう。

def triple (n : Nat) : Nat := n + n + n

example (n : Nat) : triple n = n + n + n := rfl

#eval triple 7
