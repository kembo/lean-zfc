import ZFC.Ch04Deduction

set_option autoImplicit false

namespace ZFC
open Formula
open scoped ZFC.Japanese

-- 4b　仮定から式を取り出し、仮定なしで A → A を導く。

-- 4b-1. [A] ⊢ A
theorem «恒等公理» (n : Nat) (A : Formula n) : Deduction n ([A] 導 A) := by
  apply 仮定規則
  exact List.Mem.head []

-- 4b-2. [] ⊢ A → A
theorem «含意の反射律» (n : Nat) (A : Formula n) (G : List (Formula n))
: Deduction n (G 導 A ならば A) := by
  apply 含意導入
  apply 仮定規則
  exact List.Mem.head G

-- 4b-3. [] ⊢ A → (B → A)
example (n : Nat) (A : Formula n) (B : Formula n) (G : List (Formula n))
: Deduction n (G 導 A ならば (B ならば A)) := by
  apply 含意導入
  apply 含意導入
  apply 仮定規則
  apply List.Mem.tail B
  apply List.Mem.head G

-- 4c　含意の導入と除去を組み合わせる。

-- 4c-1. [A → B, A] ⊢ B
theorem «前件肯定» (n : Nat) (A : Formula n) (B : Formula n) : Deduction n ([(A ならば B), A] 導 B) := by
  apply 含意除去 A
  . apply 仮定規則
    exact List.Mem.head [A]
  . apply 仮定規則
    apply List.Mem.tail
    exact List.Mem.head []

-- 4c-2. [] ⊢ (A → B) → (A → B)
example (n : Nat) (A : Formula n) (B : Formula n) : Deduction n ([] 導 (A ならば B) ならば (A ならば B)) := by
  apply 含意導入
  apply 含意導入
  apply 含意除去 A
  . apply 仮定規則
    apply List.Mem.tail
    exact List.Mem.head []
  . apply 仮定規則
    exact List.Mem.head [A ならば B]

-- 4d　二重否定の除去を使い、矛盾から任意の式を導く。

-- 4d-1. [] ⊢ ⊥ → A
theorem «爆発律» (n : Nat) (A : Formula n) (G : List (Formula n))
: Deduction n (G 導 偽 ならば A) := by
  apply 含意導入
  apply 二重否定
  apply 含意導入
  apply 仮定規則
  apply List.Mem.tail
  exact List.Mem.head G

-- 対偶

-- (A→B)=>(¬B→¬A)
theorem «対偶» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 (AならばB)))
: Deduction n (G 導 否Bならば否A) := by
  -- [] ⊢ ¬B→¬A
  apply 含意導入
  apply 含意導入
  -- [A,¬B] ⊢ ⊥
  apply 含意除去 B
  . 仮定探索
  -- [A,¬B] ⊢ B
  apply 含意除去 A
  . 弱化 h
  . 仮定探索

-- (¬B→¬A)=>(A→B)
theorem «対偶'» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 (否Bならば否A)))
: Deduction n (G 導 AならばB) := by
  -- [] ⊢ A→B
  apply 含意導入
  apply 二重否定
  apply 含意導入
  -- [¬B,A] ⊢ ⊥
  apply 含意除去 A
  . -- [¬B,A] ⊢ ¬A
    apply 含意除去 (否B)
    . 弱化 h
    . 仮定探索
  . 仮定探索

-- A=>¬¬A
theorem «二重否定導入» {n : Nat}
  (A : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 A))
: Deduction n (G 導 否否A) := by
  apply 含意除去 A
  apply 含意導入
  apply 含意導入
  apply 含意除去 A
  <;> 仮定探索
  exact h

-- 選言

-- A=>A∨B
theorem «選言導入左» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 A))
: Deduction n (G 導 AまたはB) := by
  apply 含意除去 A
  -- [] ⊢ A→(¬A)→B
  apply 含意導入
  apply 含意導入
  apply 二重否定
  apply 含意導入
  -- [¬B,¬A,A] ⊢ ⊥
  apply 含意除去 A
  <;> 仮定探索
  exact h
-- A=>B∨A
theorem «選言導入右» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 A))
: Deduction n (G 導 BまたはA) := by
  apply 含意除去 A
  -- [] ⊢ A→(¬B)→A
  apply 含意導入
  apply 含意導入
  仮定探索
  exact h
-- (A→C)=>(B→C)=>(A∨B)→C
theorem «選言除去» {n : Nat}
  (A B C : Formula n)
  (G : List (Formula n))
  (h1 : Deduction n (G 導 AならばC))
  (h2 : Deduction n (G 導 BならばC))
: Deduction n (G 導 (AまたはB)ならばC) := by
  apply 含意除去 (BならばC)
  apply 含意除去 (AならばC)
  -- [] ⊢ (A→C)→(B→C)→(A∨B)→C
  apply 含意導入
  apply 含意導入
  apply 含意導入
  -- [A∨B,B→C,A→C] ⊢ C
  apply 二重否定
  apply 含意導入
  -- [¬C,¬A→B,B→C,A→C] ⊢ ⊥
  apply 含意除去 C
  . 仮定探索
  -- [¬C,¬A→B,B→C,A→C] ⊢ C
  apply 含意除去 B
  . 仮定探索
  -- [¬C,¬A→B,B→C,A→C] ⊢ B
  apply 含意除去 (否A)
  . 仮定探索
  -- [¬C,¬A→B,B→C,A→C] ⊢ ¬A
  apply 含意導入
  -- [A,¬C,¬A→B,B→C,A→C] ⊢ ⊥
  apply 含意除去 C
  . 仮定探索
  apply 含意除去 A
  <;> 仮定探索
  exact h1
  exact h2
-- A↔(A∨A)
theorem «選言の冪等性» {n : Nat} (A : Formula n) (G : List (Formula n))
: Deduction n (G 導 A同(AまたはA)) := by
  apply 含意導入
  -- [(A→A∨A)→¬(A∨A→A)] ⊢ ⊥
  apply 含意除去 (AまたはAならばA)
  . apply 含意除去 (AならばAまたはA)
    . 仮定探索
    . -- [(A→A∨A)→¬(A∨A→A)] ⊢ A→A∨A
      apply 含意導入
      apply «選言導入右»
      仮定探索
  . -- [(A→A∨A)→¬(A∨A→A)] ⊢ A∨A→A
    apply «選言除去»
    <;> apply 含意導入
    <;> 仮定探索
-- ¬(A∨B)=>¬A∧¬B
theorem «選言の否定» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 否(AまたはB)))
: Deduction n (G 導 否Aかつ否B) := by
  apply 含意除去 (否(AまたはB))
  apply 含意導入
  apply 含意導入
  -- [¬A→¬¬B,¬(¬A→B)] ⊢ ⊥
  apply 含意除去 (否AならばB)
  . 仮定探索
  . apply 含意導入
    apply 二重否定
    apply 含意除去 (否A)
    <;> 仮定探索
  . exact h
-- ¬A∧¬B=>¬(A∨B)
theorem «選言の否定'» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 否Aかつ否B))
: Deduction n (G 導 否(AまたはB)) := by
  apply 含意除去 (否Aかつ否B)
  apply 含意導入
  apply 含意導入
  -- [¬A→B,¬(¬A→¬¬B)] ⊢ ⊥
  apply 含意除去 (否Aならば否否B)
  . 仮定探索
  . apply 含意導入
    apply «二重否定導入»
    apply 含意除去 (否A)
    <;> 仮定探索
  . exact h

-- 連言

-- A=>B=>A∧B
theorem «連言導入» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (ha : Deduction n (G 導 A))
  (hb : Deduction n (G 導 B))
: Deduction n (G 導 AかつB) := by
  apply 含意除去 B
  apply 含意除去 A
  -- A→B→¬(A→¬B)
  apply 含意導入
  apply 含意導入
  apply 含意導入
  -- [A→¬B,B,A] ⊢ ⊥
  apply 含意除去 B
  . apply 含意除去 A
    <;> 仮定探索
  . 仮定探索
  exact ha
  exact hb
-- A∧B=>A
theorem «連言除去左» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 (AかつB)))
: Deduction n (G 導 A) := by
  apply 含意除去 (AかつB)
  apply 含意導入
  apply 二重否定
  apply 含意導入
  apply 含意除去 (Aならば否B)
  . 仮定探索
  . apply 含意導入
    apply 含意導入
    apply 含意除去 A
    <;> 仮定探索
  exact h
-- A∧B=>B
theorem «連言除去右» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 (AかつB)))
: Deduction n (G 導 B) := by
  apply 含意除去 (AかつB)
  apply 含意導入
  apply 二重否定
  apply 含意導入
  apply 含意除去 (Aならば否B)
  . 仮定探索
  . apply 含意導入
    仮定探索
  exact h
-- A∧B=>B∧A
theorem «連言の対称律» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 (AかつB)))
: Deduction n (G 導 (BかつA)) := by
  apply 含意除去 (AかつB)
  -- [] ⊢ ¬(A→¬B)→¬(B→¬A)
  apply «対偶»
  -- [] ⊢ (B→¬A)→A→¬B
  apply 含意導入
  apply 含意導入
  apply 含意導入
  -- [B,A,B→¬A] ⊢ ⊥
  apply 含意除去 A
  . apply 含意除去 B
    <;> 仮定探索
  . 仮定探索
  exact h
-- ¬(A∧B)=>¬A∨¬B
theorem «連言の否定» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 否(AかつB)))
: Deduction n (G 導 否Aまたは否B) := by
  apply 含意除去 (否(AかつB))
  apply 含意導入
  apply 含意導入
  apply 含意導入
  -- [B,¬¬A,¬¬(A→¬B)] ⊢ ⊥
  apply 含意除去 B
  . apply 含意除去 A
    . apply 二重否定
      仮定探索
    . apply 二重否定
      仮定探索
  . 仮定探索
  exact h
-- ¬A∨¬B=>¬(A∧B)
theorem «連言の否定'» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 否Aまたは否B))
: Deduction n (G 導 否(AかつB)) := by
  apply 含意除去 (否Aまたは否B)
  apply 含意導入
  apply «二重否定導入»
  apply 含意導入
  -- [A,¬¬A→¬B] ⊢ ¬B
  apply 含意除去 (否否A)
  . 仮定探索
  . apply «二重否定導入»
    仮定探索
  exact h

-- 含意と同値

-- (A→B)=>(B→C)=>(A→C)
theorem «含意の推移律» {n : Nat}
  (A B C : Formula n)
  (G : List (Formula n))
  (h1 : Deduction n (G 導 AならばB))
  (h2 : Deduction n (G 導 BならばC))
: Deduction n (G 導 AならばC) := by
  apply 含意導入
  apply 含意除去 B
  . 弱化 h2
  . apply 含意除去 A
    . 弱化 h1
    . 仮定探索
-- (A↔B)=>(B↔C)=>(A↔C)
theorem «同値の推移律» {n : Nat}
  (A B C : Formula n)
  (G : List (Formula n))
  (h1 : Deduction n (G 導 A同B))
  (h2 : Deduction n (G 導 B同C))
: Deduction n (G 導 A同C) := by
  apply 含意除去 (B同C)
  apply 含意除去 (A同B)
  apply 含意導入
  apply 含意導入
  -- [¬((B→C)→¬(C→B)), ... ] ⊢ A↔C
  apply 含意導入
  -- [(A→C)→¬(C→A), ... ] ⊢ ⊥
  apply 含意除去 ((AならばB)ならば否(BならばA))
  . 仮定探索
  -- [ ... ] ⊢ (A→B)→¬(B→A)
  apply 含意導入
  apply 含意導入
  -- [B→A,A→B, ... ] ⊢ ⊥
  apply 含意除去 ((BならばC)ならば否(CならばB))
  . 仮定探索
  -- [B→A,A→B, ... ] ⊢ (B→C)→¬(C→B)
  apply 含意導入
  apply 含意導入
  -- [C→B,B→C,B→A,A→B, ... ] ⊢ ⊥
  apply 含意除去 (CならばA)
  . apply 含意除去 (AならばC)
    . 仮定探索
    . -- [C→B,B→C,B→A,A→B, ... ] ⊢ ⊥ A→C
      apply 含意導入
      apply 含意除去 B
      . 仮定探索
      apply 含意除去 A
      <;> 仮定探索
  . -- [C→B,B→C,B→A,A→B, ... ] ⊢ ⊥ C→A
    apply 含意導入
    apply 含意除去 B
    . 仮定探索
    apply 含意除去 C
    <;> 仮定探索
  exact h1
  exact h2

-- (A↔B)=>(B↔A)
theorem «同値の対称律» {n : Nat}
  (A B : Formula n)
  (G : List (Formula n))
  (h : Deduction n (G 導 A同B))
: Deduction n (G 導 B同A) := by
  apply «連言の対称律»
  exact h

end ZFC
