import ZFC.Ch05Quantifiers

set_option autoImplicit false

namespace ZFC
open Formula
open scoped ZFC.Japanese

-- 課題 6　外延性と空集合。公理と到達目標は ZFC/README.md を参照。

-- 6a　「x は空である」を表す式と、外延性公理・空集合公理を定義する。

-- 6a-1. ∀ z, ¬(z ∈ x)
def E {n : Nat} (x : Fin n) : Formula n := 全 否(0 属 x.succ)

namespace Japanese

scoped notation "空" => E

end Japanese

-- 6a-2. ∀ x, ∀ y, (∀ z, (z ∈ x ↔ z ∈ y)) → x = y
def «外延性の公理» {n : Nat} : Formula n := 全全 (全 0属2 同 0属1) ならば 1等0

-- 6a-3. ∃ x, E(x)
def «空集合の公理» {n : Nat} : Formula n := 在 空 0

-- 6b　空集合の存在を仮定から取り出し、外延性公理の具体例を導く。

-- 6b-1. 空集合公理だけを仮定し、空集合が存在することを導く
example : Deduction 0 ([«空集合の公理»]導在 空 (0 : Fin 1)) := by
  apply «恒等公理»

-- 6b-2. 外の変数を番号順に [y, x] とし、外延性公理から (∀ z, (z ∈ x ↔ z ∈ y)) → x = y を導く
example : Deduction 2 ([«外延性の公理»]導(全 0属2 同 0属1)ならば 1等0) := by
  -- [y,x] (∀ z, (z ∈ x ↔ z ∈ y)) → x = y
  apply 全称除去 0 ((全 0属3 同 0属1) ならば 2等0)
  -- (b:=y) [b,y,x] (∀ z, (z ∈ x ↔ z ∈ b)) → x = b
  apply 全称除去 1 (全 (全 0属2 同 0属1) ならば 1等0)
  -- (a:=x) [a,y,x] ∀ b, (∀ z, (z ∈ a ↔ z ∈ b)) → a = b
  apply «恒等公理»

#eval subst 0 ((全 0属3 同 0属1) ならば 2等0 : Formula 3)
#eval subst 1 (全 (全 0属2 同 0属1) ならば 1等0 : Formula 3)

-- 6c　空の二つの集合について、任意の要素が両方に属するか両方に属さないことを示す。

-- 6c-1. Γ ⊢₂ ∀ z, (z ∈ x → z ∈ y)　外の変数の並びは [y, x]、仮定 Γ は [E(y), E(x), X₂]
example : Deduction 2 ([空 0, 空 1, «外延性の公理»] 導 全(0属2ならば0属1)) := by
  -- {y,x} [∀b,¬(b∈y), ∀a,¬(a∈x), X] ⊢ ∀z,z∈x→z∈y
  apply 全称導入
  apply 含意導入
  -- {z,y,x} [z∈x, ∀b,¬(b∈y), ∀a,¬(a∈x), X] ⊢ z∈y
  apply 二重否定
  apply 含意導入
  -- {z,y,x} [¬(z∈y), z∈x, ∀b,¬(b∈y), ∀a,¬(a∈x), X] ⊢ ⊥
  apply 含意除去 (0 属 2)
  . -- {z,y,x} [¬(z∈y), z∈x, ∀b,¬(b∈y), ∀a,¬(a∈x), X] ⊢ ¬(z∈x)
    apply 全称除去 0 (否 0 属 3)
    -- {z,y,x} [¬(z∈y), z∈x, ∀b,¬(b∈y), ∀a,¬(a∈x), X] ⊢ ∀a,¬(a∈x)
    仮定探索
  . -- {z,y,x} [¬(z∈y), z∈x, ∀b,¬(b∈y), ∀a,¬(a∈x), X] ⊢ z∈x
    仮定探索

-- 6c-2. Γ ⊢₂ ∀ z, (z ∈ x ↔ z ∈ y)　外の変数の並びは [y, x]、仮定 Γ は [E(y), E(x), X₂]
theorem t6c2 {n : Nat} (G : List (Formula n))
: Deduction (n + 2) ((空 0 :: 空 1 :: «外延性の公理» :: List.map shift (List.map shift G)) 導 全(0属2同0属1)) := by
  -- {y,x} [∀b,¬(b∈y), ∀a,¬(a∈x)] ⊢ ∀z,¬((z∈x→z∈y)→¬(z∈y→z∈x))
  -- {y,x} [∀¬Y, ∀¬X] ⊢ ∀¬((X→Y)→¬(Y→X))
  apply 全称導入
  apply 含意導入
  -- {z,y,x} [(X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ ⊥
  apply 含意除去 (0 属 1 ならば 0 属 2)
  . -- {z,y,x} [(X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ (Y→X)→⊥
    apply 含意除去 (0 属 2 ならば 0 属 1)
    . -- {z,y,x} [(X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ (X→Y)→(Y→X)→⊥
      仮定探索
    . -- {z,y,x} [(X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ X→Y
      apply 含意導入
      -- {z,y,x} [X, (X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ Y
      apply 二重否定
      apply 含意導入
      -- {z,y,x} [¬Y, X, (X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ ⊥
      apply 含意除去 (0 属 2)
      . -- {z,y,x} [¬Y, X, (X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ X→⊥
        -- {z,y,x} [..., ∀a,¬(a∈x)] ⊢ ¬(z∈x)
        apply 全称除去 0 (否(0 属 3))
        仮定探索
      . -- {z,y,x} [¬Y, X, (X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ X
        仮定探索
  . -- {z,y,x} [(X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ Y→X
    apply 含意導入
    -- {z,y,x} [Y, (X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ X
    apply 二重否定
    apply 含意導入
    -- {z,y,x} [¬X, Y, (X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ ⊥
    apply 含意除去 (0 属 1)
    . -- {z,y,x} [¬X, Y, (X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ Y→⊥
      -- {z,y,x} [..., ∀a,¬(a∈y), ∀¬X] ⊢ ¬(z∈y)
      apply 全称除去 0 (否(0 属 2))
      仮定探索
    . -- {z,y,x} [¬X, Y, (X→Y)→¬(Y→X), ∀¬Y, ∀¬X] ⊢ Y
      仮定探索

-- 6d　外延性だけを仮定し、空集合の一意性を導く。

-- 6d. [X] ⊢₀ ∀ x, ∀ y, E(x) → (E(y) → x = y)
theorem «空集合の一意性» {n : Nat} (G : List (Formula n))
: Deduction n ((«外延性の公理»::G)導全全(空 1 ならば(空 0 ならば 1 等 0))) := by
  apply 全称導入
  apply 全称導入
  apply 含意導入
  apply 含意導入
  -- {y,x} [空 y, 空 x, 全a全b (全c c属a 同 c属b) ならば a等b] ⊢ x等y
  apply 含意除去 (全 0属2 同 0属1)
  . -- {y,x} [空 y, 空 x, 全a全b (全c c属a 同 c属b) → a等b] ⊢ (全c c属x 同 c属y) → x等y
    apply 全称除去 0 ((全 0属3 同 0属1)ならば 2等0)
    -- {y,x} [ ... ] ⊢ 全b (全c c属x 同 c属b) → x等b
    apply 全称除去 1 (全(全 0属2 同 0属1)ならば 1等0)
    -- {y,x} [ ... ] ⊢ 全a全b (全c c属a 同 c属b) → a等b
    仮定探索
  . -- {y,x} [空 y, 空 x, 全a全b (全c c属a 同 c属b) → a等b] ⊢ 全c c属x 同 c属y
    apply t6c2

end ZFC
