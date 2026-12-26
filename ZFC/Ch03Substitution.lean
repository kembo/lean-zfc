import ZFC.Ch02Connectives

set_option autoImplicit false

namespace ZFC
open Formula

-- 課題 3　変数の付け替えと代入。仕様と確認例は ZFC/README.md を参照。

-- 3a　量化子の内側で使えるように、変数番号の写像を拡張する。

#check Fin.cases
#check Fin.succ

def expand {m n : Nat} (r : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1)
  := λ x ↦ x.cases 0 (λ i ↦ (r i).succ)

private def c (x : Fin 2) : Fin 2 := x + 1

#eval expand c 0
#eval expand c 1
#eval expand c 2

-- 3b　式の自由変数を一斉に付け替える。

def rename {m n : Nat} (r : Fin n → Fin m) (f : Formula n) : Formula m
  := match f with
    | belongs a b => belongs (r a) (r b)
    | equal a b => equal (r a) (r b)
    | bottom => bottom
    | imp a b => imp (rename r a) (rename r b)
    | quant_univ a => quant_univ (rename (expand r) a)

#eval rename c (0 属 1 : Formula 2)
#eval rename c (全 1 属 0 : Formula 2)
#eval rename c (全 在 2 属 1 : Formula 2)

-- 3c　新しい変数の場所を先頭に空ける。

def shift {n : Nat} (f : Formula n) : Formula (n + 1)
  := rename (Fin.succ) f

#eval shift (全 1 属 0 : Formula 1)

-- 3d　量化子の本体に、外側の変数を代入する。
def subst {n : Nat} (t : Fin n) (f : Formula (n + 1)) : Formula n
  := rename (λ(x : Fin (n + 1)) ↦ x.cases t id) f

#eval subst 1 (0 属 1 : Formula 3)
#eval subst 1 (全 1 属 0 : Formula 3)

-- 3e　量化子が入れ子になった式で、変数の参照先を確認する。

private def d : Formula 2 := 在 1 属 0

#eval subst 0 d
#check subst 0 d
#reduce subst 0 d
#reduce (在 1 属 0 : Formula 1)

-- その他追加の式変形用関数

/-- 全称量化された式の本体に変数を代入した式を返す
    全称量化された式でない場合そのまま返す-/
def instantiate {n : Nat} (t : Fin n) (f : Formula n) : Formula n
  := match f with
    | quant_univ a => subst t a
    | _ => f

/-- 含意の前件(左側)を返す　含意以外の式はそのまま返す -/
def imp_left {n : Nat} (f : Formula n) : Formula n
  := match f with
    | imp a _ => a
    | _ => f
/-- 含意の後件(右側)を返す　含意以外の式はそのまま返す -/
def imp_right {n : Nat} (f : Formula n) : Formula n
  := match f with
    | imp _ b => b
    | _ => f

/-- 選言の左側を返す -/
-- A∨B=(A→⊥)→B に基づいて imp_left / imp_right を適用
def or_left {n : Nat} : Formula n → Formula n := imp_left ∘ imp_left
/-- 選言の右側を返す -/
def or_right {n : Nat} : Formula n → Formula n := imp_right

/-- 連言の左側を返す -/
-- A∧B=(A→(B→⊥))→⊥ に基づいて imp_left / imp_right を適用
def and_left {n : Nat} : Formula n → Formula n := imp_left ∘ imp_left
/-- 連言の右側を返す -/
def and_right {n : Nat} : Formula n → Formula n := imp_left ∘ imp_right ∘ imp_left

/-- 同値の左側を返す -/
-- A↔B=(A→B)∧(B→A)
def equiv_left {n : Nat} : Formula n → Formula n := imp_left ∘ and_left
/-- 同値の右側を返す -/
def equiv_right {n : Nat} : Formula n → Formula n := imp_right ∘ and_left

theorem rename_inverse {n m : Nat}
  (f : Fin n → Fin m)
  (g : Fin m → Fin n)
  (h : ∀ i, g (f i) = i)
  (P : Formula n)
: rename g (rename f P) = P := by
  match P with
  | belongs a b =>
    let h1 : (rename g (rename f (a 属 b))) = ((g (f a)) 属 (g (f b))) := by rfl
    simp [h1, h]
  | equal a b =>
    let h1 : (rename g (rename f (a 等 b))) = ((g (f a)) 等 (g (f b))) := by rfl
    simp [h1, h]
  | bottom => rfl
  | imp a b =>
    let h1 : (rename g (rename f (a ならば b))) = ((rename g (rename f a)) ならば (rename g (rename f b))) := by rfl
    simp [h1]
    constructor
    <;> apply rename_inverse f g h
  | quant_univ a =>
    let h1 : (rename g (rename f (全a))) = (全(rename (expand g) (rename (expand f) a))) := by rfl
    let h2 : ∀j, (expand g) ((expand f) j) = j := by
      intro j
      cases j using Fin.cases with
      | zero => rfl
      | succ i =>
        let h2 : (expand g) ((expand f) i.succ) = (g (f i)).succ := by rfl
        simp [h2, h i]
    simp [h1]
    apply rename_inverse (expand f) (expand g) h2

/-- 変数 0 を固定して残りの変数番号を 1 つずつ増やした式に `subst 0` を適用すると、元の式に戻る。 -/
theorem subst_expand_shift {n : Nat} (P : Formula (n + 1))
: subst 0 (rename (expand Fin.succ) P) = P := by
  apply rename_inverse
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ i => rfl

end ZFC
