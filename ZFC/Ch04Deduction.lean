import ZFC.Ch03Substitution

set_option autoImplicit false

namespace ZFC
open Formula

-- 課題 4　自然演繹の規則と到達目標は ZFC/README.md を参照。

-- 4a　仮定のリストと、導出可能性を表す帰納的な述語を定義する。
-- 5a. 数の数を変えられるようにする

inductive Sequent : Nat → Type where
  | ent { n : Nat } : List (Formula n) → Formula n → Sequent n

infix:10 " 導 " => Sequent.ent

inductive Deduction : (n : Nat) → Sequent n → Prop where
  | assumption {n : Nat} (A : Formula n) (G : List (Formula n))
    : A ∈ G → Deduction n (G 導 A)
  | imp_intro {n : Nat} (A : Formula n) (B : Formula n) (G : List (Formula n))
    : Deduction n (A :: G 導 B) → Deduction n (G 導 A ならば B)
  | imp_elim {n : Nat} (A : Formula n) (B : Formula n) (G : List (Formula n))
    : Deduction n (G 導 A ならば B) → Deduction n (G 導 A) → Deduction n (G 導 B)
  | double_neg {n : Nat} (A : Formula n) (G : List (Formula n))
    : Deduction n (G 導 否 否 A) → Deduction n (G 導 A)
  -- 5b. 全称量化の規則
  | univ_intro {n : Nat} (P : Formula (n + 1)) (G : List (Formula n))
    : Deduction (n + 1) ((G.map shift) 導 P) → Deduction n (G 導 全 P)
  | univ_elim {n : Nat} (t : Fin n) (P : Formula (n + 1)) (G : List (Formula n))
    : Deduction n (G 導 全 P) → Deduction n (G 導 subst t P)
  -- 5c. 等号の規則
  | reflective {n : Nat} (s : Fin n) (G : List (Formula n))
    : Deduction n (G 導 s 等 s)
  | rewrite {n : Nat} (s : Fin n) (P : Formula (n + 1)) (t : Fin n) (G : List (Formula n))
    : Deduction n (G 導 s 等 t) → Deduction n (G 導 subst s P)
      → Deduction n (G 導 subst t P)

-- 日本語で推論規則を使うときは open scoped ZFC.Japanese で有効にする。
namespace Japanese

scoped notation "仮定規則" => Deduction.assumption
scoped notation "含意導入" => Deduction.imp_intro
scoped notation "含意除去" => Deduction.imp_elim
scoped notation "二重否定" => Deduction.double_neg
scoped notation "全称導入" => Deduction.univ_intro
scoped notation "全称除去" => Deduction.univ_elim
scoped notation "等号反射" => Deduction.reflective
scoped notation "代入" => Deduction.rewrite

-- 漢字のタクティク名を一つの記号として登録するため、括弧で囲む。
scoped macro ("仮定探索") : tactic =>
  `(tactic| (
    apply Deduction.assumption
    repeat first | apply List.Mem.head | apply List.Mem.tail
  ))

end Japanese

open Japanese

-- 仮定リストを拡張しても導出可能性は保たれる。
theorem «一般弱化» {n : Nat}
    {S : Sequent n}
    (h : Deduction n S)
    : ∀ Δ : List (Formula n),
      S.1 ⊆ Δ → Deduction n (Δ 導 S.2) := by
  induction h with
  | @assumption m A G a =>
    intro Δ h
    specialize h a
    apply 仮定規則
    exact h
  | @imp_intro m A B G h ih =>
    intro Δ g
    apply 含意導入
    apply ih (A::Δ)
    intro z
    by_cases hz : z=A
    . rw [hz]
      simp
    . simp [hz]
      apply g
  | @imp_elim m A B G h1 h2 ih1 ih2 =>
    intro Δ hg
    apply 含意除去 A
    . apply (ih1 Δ hg)
    . apply (ih2 Δ hg)
  | @double_neg m A G h ih =>
    intro Δ hg
    apply 二重否定
    apply (ih Δ hg)
  | @univ_intro m P G h ih =>
    intro Δ hg
    apply 全称導入
    have hg' := List.map_subset shift hg
    apply (ih (List.map shift Δ) hg')
  | @univ_elim m t P G h ih =>
    intro Δ hg
    apply 全称除去
    apply (ih Δ hg)
  | @reflective m s G =>
    intro Δ hg
    apply 等号反射
  | @rewrite m s P t G h1 h2 ih1 ih2 =>
    intro D hg
    apply 代入 s
    . apply (ih1 D hg)
    . apply (ih2 D hg)

namespace Japanese

-- 共通の先頭を残し、追加された仮定を右側から取り除いて包含関係を示す。
scoped macro ("弱化") h:term : tactic =>
  `(tactic| focus
    apply «一般弱化» $h
    repeat first
      | exact List.Subset.refl _
      | apply List.cons_subset_cons
      | apply List.subset_cons_of_subset
    done
  )

end Japanese
end ZFC
