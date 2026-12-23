-- 課題 1　集合論の式を Lean のデータとして表そう。
-- 詳しい条件と手元での確認方法は ZFC/README.md を参照してください。

set_option autoImplicit false

namespace ZFC

-- 1a　変数を n 個まで使える式を表す型 Formula n を定義する。
inductive Formula : Nat → Type where
  | belongs {n: Nat} : Fin n → Fin n → Formula n
  | equal {n: Nat} : Fin n → Fin n → Formula n
  | bottom {n: Nat} : Formula n
  | imp {n: Nat} : Formula n → Formula n → Formula n
  | quant_univ {n: Nat} : Formula (n + 1) → Formula n

open Formula
infix:50 " 属 " => belongs
infix:50 " 等 " => equal
infixr:25 " ならば " => imp
prefix:15 "全" => quant_univ

notation "偽" => bottom

-- 1b　「x ∈ y」と「x = y」を書き、その型を #check で調べる。
#check (0 属 1 : Formula 2)
#check (0 等 1 : Formula 2)

-- 1c　「∀ x, ∀ y, x ∈ y → x = y」を閉じた式として書く。
private def a : Formula 0 := 全 全 1 属 0 ならば 1 等 0

-- 1d　上の式の x ∈ y だけを y ∈ x に変え、#print で見比べる。
private def a' : Formula 0 := 全 全 0 属 1 ならば 1 等 0
#print a
#print a'

-- 1e　本体を先に Formula 2 型の定義として保存する。その定義を全称量化で一度だけ包むと Formula 1、二度包むと Formula 0 になることを #check で確認する
private def body : Formula 2 := 0 属 1
#check 全 body
#check 全 全 body


end ZFC
