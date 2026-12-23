module

public import Mathlib.Tactic.Ring

public import Mathlib.Data.Nat.ModEq

public section

-- 足し算の交換法則の型を確認します。
-- #check Nat.add_comm

-- rw は既知の等式を使って、目標の式を書き換えます。
example (a b : Nat) : a + b + 1 = b + a + 1 := by
  rw [Nat.add_comm a b]

-- by の直後にカーソルを置き、証明すべき式を確認してください。
-- ring は多項式の両辺を整理して等式を証明します。
theorem square_add (a b : Nat) : (a + b)^2 = a^2 + 2*a*b + b^2 := by
  ring

-- 練習：上の定理をコピーし、名前を変えて (a + b)^3 の展開を証明してみましょう。

def h (n : Nat) : Prop := ∃(a b : Nat), 3*a + 5*b = n

example : ∃(n : Nat), ¬(h n) ∧ (∀(m : Nat), m>n → h m) := by
  simp [h]
  have h1 : ∀(k : Nat), (∃(a b : Nat), 3*a+5*(b+1)=k) → (h (k+1)) := by
    intro k h1
    obtain ⟨a, b, f⟩ := h1
    use (a+2), b
    rw [← f]
    ring
  have h2 : ∀(k : Nat), (∃(a b : Nat), 3*(a+3)+5*b=k) → (h (k+1)) := by
    intro k h2
    obtain ⟨a, b, f⟩ := h2
    use a, b+2
    rw [← f]
    ring
  simp [h] at *
  change ∀ (k a b : ℕ), 3 * a + 5 * (b + 1) = k → ∃ a' b', 3 * a' + 5 * b' = k + 1 at h1
  change ∀ (k a b : ℕ), 3 * (a + 3) + 5 * b = k → ∃ a' b', 3 * a' + 5 * b' = k + 1 at h2
  use 7
  constructor
  intro a b
  by_cases hb : 1 ≤ b
  by_cases ha : 1 ≤ a
  have g : 3*a + 5*b > 7 := by
    induction a, ha using Nat.le_induction with
    | base =>
      induction b, hb using Nat.le_induction with
      | base => simp
      | succ j hj p => omega
    | succ i hi p => omega
  omega
  have ha : a=0 := by omega
  simp [ha]
  omega
  have hb : b=0 := by omega
  simp [hb]
  omega
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => use 1, 1
  | succ k hk p =>
    obtain ⟨a, b, p⟩ := p
    by_cases g : 3 ≤ a ∨ 1 ≤ b
    obtain g|g := g
    have hx : ∃(x:ℕ), x+3=a := by
      use a-3
      omega
    obtain ⟨x, hx⟩ := hx
    rw [← hx] at p
    apply h2 k x b p
    have hx : ∃(x:Nat), x+1=b := by
      use b-1
      omega
    obtain ⟨x, hx⟩ := hx
    rw [← hx] at p
    apply h1 k a x p
    simp at g
    obtain ⟨ga, gb⟩ := g
    simp at hk
    have nhk : k < 8 := by omega
    omega

--set_option trace.Meta.synthInstance true

example : ∀ a b, Nat.Coprime a b ∧ 2 ≤ a ∧ 2 ≤ b → (¬∃(x y : ℕ), a*x + b*y = a*b - a - b) ∧ ∀(m : ℕ), m > a*b - a - b → ∃ x y, a*x + b*y = m := by
  intro a b hab
  constructor
  . push Not
    intro x y h
    have h1 : a*(x+1) + b*(y+1) = a*b := by
      rw [← Nat.sub_add_eq] at h
      symm at h
      apply (Nat.eq_add_of_sub_eq (add_le_mul hab.2.1 hab.2.2)) at h
      rw [h]
      ring
    have h2 : ∀(x y : ℕ), a*x + b*y = a*b → x=0 ∨ y=0 := by
      intro x' y' h2
      by_cases hx : x' = 0
      . exact Or.inl hx
      . right
        have hx : 1 ≤ x' := by omega
        have hy : y' < a := by
          have hax : 0 < a*x' := Nat.mul_pos (by omega) (by omega)
          apply Nat.lt_of_mul_lt_mul_left
          rw [Nat.mul_comm b a]
          omega
        have h2 : a ∣ y' := by
          apply Nat.Coprime.dvd_of_dvd_mul_left hab.1
          apply (Nat.dvd_add_left (dvd_mul_right a x')).mp
          use b
          omega
        obtain ⟨n, h2⟩ := h2
        simp [h2] at hy
        have hy : n = 0 := by
          nth_rw 2 [← mul_one a] at hy
          have ha : 0 < a := by omega
          apply (Nat.mul_lt_mul_left ha).mp at hy
          omega
        simp [h2, hy]
    specialize h2 (x+1) (y+1) h1
    omega
  . intro m h
    have h1 : ∃(x y : ℕ), (1 ≤ x ∧ x < b) ∧ (1 ≤ y ∧ y < a) ∧ a*x - b*y = 1 := by
      have h : b ≠ 0 := by omega
      have h1 := Nat.exists_mul_mod_eq_of_coprime 1 hab.1 h
      obtain ⟨x, ⟨hx, h1⟩⟩ := h1
      have h : b ≠ 1 := by omega
      simp [Nat.one_mod_eq_one.mpr h, Nat.mod_def] at h1
      let c := a*x/b
      use x, c
      refine ⟨⟨?_, by assumption⟩, ⟨?_, ?_⟩, ?_⟩
      . have h : x ≠ 0 := by
          have h : a*x % b = 1 := by
            simp [Nat.mod_def]
            exact h1
          intro hx'
          simp [hx'] at h
        omega
      . have h : c≠0 := by
          intro h
          simp [c, h] at h1
          omega
        grind_linarith
      . apply Nat.lt_of_sub_eq_succ at h1
        have ha : 0<a := by omega
        rw [← Nat.mul_lt_mul_left ha] at hx
        apply lt_trans h1 at hx
        have h : 0<b := by omega
        rw [mul_comm a b, Nat.mul_lt_mul_left h] at hx
        omega
      . simp [c]
        assumption
    obtain ⟨x, y, hx, hy, hxy⟩ := h1
    have hxy' : b*y ≤ a*x := by omega
    have hax := Nat.mul_le_mul_left a (Nat.le_of_lt hx.2)
    induction m, h using Nat.le_induction with
    | base =>
      use x-1, (a-y-1)
      have hb : 0<b := by omega
      simp [Nat.mul_sub, ← Nat.sub_add_eq (b*a), ← Nat.mul_succ]
      rw [← Nat.add_sub_assoc (Nat.mul_le_mul_left b hy.2)]
      simp
      ring_nf
      rw [← Nat.add_sub_assoc (Nat.le_mul_of_pos_right a hx.1)]
      rw [Nat.add_comm b]
      simp [Nat.sub_sub, ← Nat.add_sub_assoc (Nat.add_le_mul hab.2.1 hab.2.2)]
      simp [add_comm a, Nat.sub_add_eq]
      congr
      rw [Nat.one_add, ← Nat.add_one]
      rw [Nat.add_sub_assoc hxy']
      simp
      assumption
    | succ k hk h =>
      obtain ⟨x', y', hxyk⟩ := h
      by_cases h : b-x ≤ x' ∨ y ≤ y'
      . obtain h | h := h
        . use (x'-(b-x)), (y'+(a-y))
          rw [Nat.mul_sub, Nat.mul_add, ← Nat.add_assoc]
          rw [← Nat.sub_add_comm (Nat.mul_le_mul_left a h)]
          simp [Nat.mul_sub]
          rw [Nat.sub_sub_right (a*x'+b*y') hax]
          rw [← Nat.add_sub_assoc (Nat.mul_le_mul_left b (Nat.le_of_lt hy.2))]
          rw [Nat.mul_comm b a]
          have h : a*b ≤ a * x' + b * y' + a * x := by
            rw [Nat.add_right_comm]
            apply Nat.le_add_right_of_le
            rw [← Nat.mul_add]
            apply Nat.mul_le_mul_left a (Nat.le_add_of_sub_le h)
          rw [Nat.sub_add_cancel h, hxyk]
          rw [Nat.add_sub_assoc hxy', hxy]
        . use (x'+x), (y'-y)
          rw [Nat.mul_add, Nat.mul_sub]
          rw [← Nat.add_sub_assoc (Nat.mul_le_mul_left b h)]
          rw [Nat.add_assoc, Nat.add_comm (a*x), ← Nat.add_assoc, hxyk]
          rw [Nat.add_sub_assoc hxy', hxy]
      . push Not at h
        let h := And.intro (Nat.mul_le_mul_left a h.1) (Nat.mul_le_mul_left b h.2)
        let h := Nat.add_le_add h.1 h.2
        simp [Nat.mul_add, Nat.mul_sub] at h
        rw [Nat.add_add_add_comm, hxyk] at h
        rw [← Nat.sub_add_comm hax] at h
        rw [← Nat.sub_sub_right (a*b) hxy', hxy] at h
        omega

inductive PerfectTree : Nat → Type where
  | leaf : Nat → PerfectTree 0
  | branch {n: Nat} : PerfectTree n → PerfectTree n → PerfectTree (n + 1)

open PerfectTree

def t0 : PerfectTree 0 := leaf 1
--def ng : PerfectTree 1 := PerfectTree.leaf 1
def t1 : PerfectTree 1 := branch (leaf 1) (leaf 2)
def t2 : PerfectTree 2 := branch t1 (branch (leaf 3) (leaf 4))
--def ng : PerfectTree 2 := branch t1 t0

#check PerfectTree
