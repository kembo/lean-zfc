import ZFC.Ch04Propositional

set_option autoImplicit false

namespace ZFC
open Formula
open scoped ZFC.Japanese

-- 課題 5　量化と等号。規則と確認方法は ZFC/README.md を参照。
-- 5a〜5c の規則は Ch04Deduction.lean の既存の inductive 宣言に追加する。
-- このファイルには、追加した規則を使う証明を書く。

-- 5b　全称量化の導入と除去を、仮定のある例で確認する。

-- 5b-1. [z ∈ z] ⊢₁ ∀ x, z ∈ z（左は 0 ∈' 0、右は ∀' 1 ∈' 1）
example : Deduction 1 ([0 属 0] 導 全 1属1) := by
  apply 全称導入
  exact «恒等公理» 2 (1 属 1)

-- 5b-2. [∀ x, x ∈ z] ⊢₁ z ∈ z（左は ∀' 0 ∈' 1、右は 0 ∈' 0）
example : Deduction 1 ([全0属1]導0属0) := by
  apply 全称除去 0 (0属1)
  exact «恒等公理» 1 (全0属1)

-- 5c　すべての集合が自分自身と等しいことを導く。

-- 5c-1. x=x
theorem «等号の反射律» {n : Nat} (G : List (Formula n))
: Deduction n (G 導 全 0 等 0) := by
  apply 全称導入
  exact 等号反射 0 (List.map shift G)

-- 5d　等号の対称性を導き、最後に自由変数をすべて束縛する。

-- 5d-1. x = y ⊢ y = x
theorem symm_eq : Deduction 2 ([1 等 0] 導 0 等 1) := by
  apply 代入 1 (0 等 2)
  . apply 仮定規則
    exact List.Mem.head []
  . exact 等号反射 1 [1 等 0]

-- 5d-2. ⊢ ∀x y, x = y → y = x
example : Deduction 0 ([] 導 全 全 1 等 0 ならば 0 等 1) := by
  apply 全称導入
  apply 全称導入
  apply 含意導入
  exact symm_eq

theorem «等号の対称律» {n : Nat} (x y : Fin n) (G : List (Formula n))
: Deduction n (G 導 x 等 y ならば y 等 x) := by
  apply 全称除去 y (x.succ 等 0 ならば 0 等 x.succ) G
  apply 全称除去 x (全 (1 等 0 ならば 0 等 1)) G
  apply 全称導入
  apply 全称導入
  apply 含意導入
  apply 代入 1 (0 等 2)
  . apply 仮定規則
    apply List.Mem.head
  . apply 等号反射

-- 在についての補題

theorem «存在導入» {n : Nat}
  (t : Fin n)
  (P : Formula (n + 1))
  (G : List (Formula n))
  (h : Deduction n (G 導 subst t P))
: Deduction n (G 導 在 P) := by
  -- G ⊢ ∃P
  apply 含意除去 (subst t P) -- P⟨t⟩
  . apply 含意導入
    apply 含意導入
    -- ∀¬P :: P⟨t⟩ :: G ⊢ ⊥
    apply 含意除去 (subst t P)
    . -- ∀¬P :: P⟨t⟩ :: G ⊢ ¬(P⟨t⟩)
      have g : (subst t P ならば 偽) = (subst t (P ならば 偽)) := by rfl
      rw [g]
      -- ∀¬P :: P⟨t⟩ :: G ⊢ (¬P)⟨t⟩
      apply 全称除去
      仮定探索
    . 仮定探索
  . exact h

theorem «存在除去» {n : Nat}
  (P : Formula (n + 1))
  (Q : Formula n)
  (G : List (Formula n))
  (h1 : Deduction n (G 導 在P))
  (h2 : Deduction (n + 1) (P :: G.map shift 導 shift Q))
: Deduction n (G 導 Q) := by
  apply 含意除去 (在P)
  . -- G ⊢ (∃P)→Q
    apply 含意導入
    apply 二重否定
    apply 含意導入
    apply 含意除去 (全否P)
    . 仮定探索
    . -- ¬Q :: ¬∀¬P :: G ⊢ ∀¬P
      apply 全称導入
      apply 含意導入
      apply 含意除去 (shift Q)
      . 仮定探索
      . 弱化 h2
  . exact h1

-- ∃¬P=>¬(∀P)
theorem «全称否定» {n : Nat}
  (P : Formula (n + 1))
  (G : List (Formula n))
  (h : Deduction n (G 導 在否P))
: Deduction n (G 導 否(全P)) := by
  -- ⊢ ¬(∀P)
  apply 含意導入
  -- ∀P ⊢ ⊥
  apply 含意除去 (在否P)
  . -- ∀P ⊢ ¬(∃¬P)
    apply «二重否定導入»
    -- ∀P ⊢ ∀¬¬P
    apply 全称導入
    -- {x} (∀P)' ⊢ ¬¬P⟨x⟩
    apply «二重否定導入»
    -- {x} (∀P)' ⊢ P⟨x⟩
    rw [← subst_expand_shift P]
    apply 全称除去
    rw [subst_expand_shift P]
    仮定探索
  . 弱化 h

end ZFC
