import ZFC.Ch01Syntax

set_option autoImplicit false

namespace ZFC
open Formula

-- 課題 2　既存の構文を組み合わせて略記を定義する（ZFC/README.md 参照）。
-- 2a　否定
def not' {n : Nat} (f : Formula n) : Formula n := f ならば 偽
prefix:40 "否" => not'

-- 2b　連言と選言
def conj {n : Nat} (a b : Formula n) : Formula n := 否(a ならば 否b)
infixr:35 " かつ " => conj
def disj {n : Nat} (a b : Formula n) : Formula n := 否a ならば b
infixr:30 " または " => disj

-- 2c　同値
def equiv {n : Nat} (a b : Formula n) : Formula n := (a ならば b) かつ (b ならば a)
infix:20 " 同 " => equiv

-- 2d　存在量化
def quant_exist {n : Nat} (a : Formula (n + 1)) : Formula n := 否(全 否a)
prefix:15 "在" => quant_exist

-- 2e　「∀ x, ∃ y, x ∈ y」と「∃ y, ∀ x, x ∈ y」を作り、比較する。
private def b : Formula 0 := 全在1属0
private def b' : Formula 0 := 在 全 0 属 1
#print b
#print b'
#reduce b'

end ZFC
