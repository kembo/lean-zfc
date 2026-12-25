import ZFC.Ch06EmptySet

set_option autoImplicit false

namespace ZFC
open Formula
open scoped ZFC.Japanese

-- 課題 7　単集合、二項和、後者。各式の仕様は ZFC/README.md を参照。

-- 7a　対の関係と対の公理を定義し、同じ集合を二度指定してみる。

-- 7a-1. Pair と P を定義し、P を Formula 0 として使えることを確認する

-- 7a-1-1. Pair := ∀ z, (z ∈ p ↔ (z = x ∨ z = y))
def Pair {n : Nat} (x y p : Fin n) : Formula n
:= 全(0 属 p.succ 同 (0 等 x.succ または 0 等 y.succ))

namespace Japanese
scoped notation "対" => Pair
end Japanese

-- 7a-1-2. 対の公理 P := ∀ x, ∀ y, ∃ p, Pair(x, y, p)
def «対の公理» {n : Nat} : Formula n := 全全在(対 2 1 0)
#check «対の公理» (n := 0)

-- 7a-2. 外の変数を [x] として、[P] ⊢₁ ∃ p, Pair(x, x, p) を導く
theorem t7a2 : Deduction 1 ([«対の公理»]導 在(対 1 1 0)) := by
  -- {x} ∃p,(Pair x x p)
  apply 全称除去 0 (在(対 2 1 0))
  -- {x} ∀b∃p,(Pair x b p)
  apply 全称除去 0 (全在(対 2 1 0))
  -- {x} ∀a∀b∃p,(Pair a b p)
  仮定探索

-- 7b　単集合の存在を導く。

-- 7b-1. Single(x, p) = ∀ z, (z ∈ p ↔ z = x)
def Single {n : Nat} (x p : Fin n) : Formula n := 全(0属p.succ 同 0等x.succ)

-- 7b-2. [P] ⊢₀ ∀ x, ∃ p, Single(x, p)
theorem t7b2 : Deduction 0 ([«対の公理»]導全在(Single 1 0)) := by
  -- [P] ⊢ ∀x∃p,∀z, (z∈p ↔ z=x)
  apply 全称導入
  -- {x} [P] ⊢ ∃p∀z(z∈p ↔ z=x)
  apply 含意除去 (在(対 1 1 0))
  . -- {x} [P] ⊢ (∃p∀z(z∈p↔(z=x∨z=x)))→(∃p∀z(z∈p↔z=x))
    apply 含意導入
    apply 含意導入
    -- {x} [∀p(¬∀z(z∈p↔z=x)),¬∀p(¬∀z(z∈p↔(z=x∨z=x)))] ⊢ ⊥
    apply 含意除去 (全否(全(0属1 同 (0等2または0等2))))
    . 仮定探索
    -- {x} [∀p(¬∀z(z∈p↔z=x)),¬∀p(¬∀z(z∈p↔(z=x∨z=x)))] ⊢ ∀p(¬∀z(z∈p↔(z=x∨z=x)))
    apply 全称導入
    -- {a,x} [∀p(¬∀z(z∈p↔z=x)),¬∀p(¬∀z(z∈p↔(z=x∨z=x)))] ⊢ ¬∀z(z∈a↔(z=x∨z=x))
    apply 含意導入
    -- {a,x} [∀z(z∈a↔(z=x∨z=x)),∀p(¬∀z(z∈p↔z=x)),...] ⊢ ⊥
    apply 含意除去 (全 0 属 1 同 0 等 2)
    . -- {a,x} [∀z(z∈a↔(z=x∨z=x)),∀p(¬∀z(z∈p↔z=x)),...] ⊢ ¬∀z(z∈a↔z=x)
      apply 全称除去 0 (否(全 0 属 1 同 0 等 3))
      -- {a,x} [∀z(z∈a↔(z=x∨z=x)),∀p(¬∀z(z∈p↔z=x)),...] ⊢ ∀p(¬∀z(z∈p↔z=x))
      仮定探索
    . -- {a,x} [∀z(z∈a↔(z=x∨z=x)),∀p(¬∀z(z∈p↔z=x)),...] ⊢ ∀z(z∈a↔z=x)
      apply 全称導入
      -- {b,a,x} [∀z(z∈a↔(z=x∨z=x)),∀p(¬∀z(z∈p↔z=x)),...] ⊢ b∈a↔b=x
      apply 二重否定
      apply 含意導入
      -- {b,a,x} [¬(b∈a↔b=x),∀z(z∈a↔(z=x∨z=x)),...] ⊢ ⊥
      apply 含意除去 (0 属 1 同 0 等 2 または 0 等 2)
      . -- {b,a,x} [¬(b∈a↔b=x),∀z(z∈a↔(z=x∨z=x)),...] ⊢ ¬(b∈a↔(b=x∨b=x))
        apply 含意除去 (否(0 属 1 同 0 等 2))
        . -- {b,a,x} [¬(b∈a↔b=x),...] ⊢ ¬(b∈a↔b=x)→¬(b∈a↔(b=x∨b=x))
          apply «対偶»
          apply 含意導入
          -- {b,a,x} [b∈a↔(b=x∨b=x),¬(b∈a↔b=x),...] ⊢ b∈a↔b=x
          apply «同値の推移律»
          . 仮定探索
          . apply «同値の対称律»
            apply «選言の冪等性»
        . -- {b,a,x} [¬(b∈a↔b=x),...] ⊢ ¬(b∈a↔b=x)
          仮定探索
      . -- {b,a,x} [¬(b∈a↔b=x),∀z(z∈a↔(z=x∨z=x)),...] ⊢ b∈a↔(b=x∨b=x)
        apply 全称除去 0 (0 属 2 同 0 等 3 または 0 等 3)
        仮定探索
  . exact t7a2

-- 7c　和集合の公理を定義し、二項和の存在を導く。

-- 7c-0-1. Union(p,u) = ∀z,(z∈u↔∃w,(w∈p∧z∈w))
-- p のいずれかの要素 w に含まれるような要素 z を u はすべて含んでいる
def Union {n : Nat} (p u : Fin n) : Formula n
:= 全(0属u.succ 同 (在 0属p.succ.succ かつ 1属0))

-- 7c-0-2. 和集合の公理 U = ∀p,∃u,Union(p,u)
def «和集合の公理» {n : Nat}: Formula n := (全在 Union 1 0)

-- 7c-0-3. BinaryUnion(x,y,u) = ∀z,(z∈u↔(z∈x∨z∈y))
-- x か y のどちらかに含まれるような要素を u はすべて含んでいる
def BinaryUnion {n : Nat} (x y u : Fin n) : Formula n
:= 全(0属u.succ 同 (0属x.succまたは0属y.succ))

namespace Japanese
scoped notation "和集合" => Union
scoped notation "二項和" => BinaryUnion
end Japanese

-- 7c-1. Pair(x, y, p) と Union(p, u) から BinaryUnion(x, y, u) を導く
theorem t7c1 : Deduction 4 ([対 3 2 1, 和集合 1 0] 導 二項和 3 2 0) := by
  -- {u,p,y,x} [Pair x y p, Union p u] ⊢ BinaryUnion x y u
  -- {u,p,y,x} [∀w(w∈p↔(w=x∨w=y)),∀z(z∈u↔∃w(w∈p∧z∈w))] ⊢ ∀z(z∈u↔(z∈x∨z∈y))
  let p : Formula 4 := 対 3 2 1
  -- ∀w(w∈p↔(w=x∨w=y))
  let u : Formula 4 := 和集合 1 0
  -- ∀z(z∈u↔∃w(w∈p∧z∈w))
  -- {a} a∈u↔∃w(w∈p∧a∈w)
  -- {a} A↔W
  let b : Formula 4 := 二項和 3 2 0
  -- ∀z(z∈u↔(z∈x∨z∈y))
  -- {a} a∈u↔(a∈x∨a∈y)
  -- {a} A↔(X∨Y)
  apply 全称導入
  -- {a,u,p,y,x} [P,U] ⊢ B⟨a⟩
  let ba : Formula 5 := instantiate 0 (shift b) -- Au↔(Ax∨Ay)
  apply 二重否定
  apply 含意導入
  -- {a,u,p,y,x} [¬B⟨a⟩,P,U] ⊢ ⊥
  let ua : Formula 5 := instantiate 0 (shift u) -- Au↔∃w(Wp∧Aw)
  --have : u' = (0属1 同 (在0属3かつ1属0)) := rfl
  apply 含意除去 ua
  . -- {a,u,p,y,x} [¬B⟨a⟩,P,U] ⊢ ¬(U⟨a⟩)
    apply 含意除去 (否 ba) -- ¬(Au↔(Ax∨Ay))
    . -- {a,u,p,y,x} [¬B⟨a⟩,P,U] ⊢ ¬(B⟨a⟩)→¬(U⟨a⟩)
      apply «対偶»
      -- {a,u,p,y,x} [¬B⟨a⟩,P,U] ⊢ U⟨a⟩→B⟨a⟩
      apply 含意導入
      -- {a,u,p,y,x} [U⟨a⟩,¬B⟨a⟩,P,U] ⊢ B⟨a⟩
      -- {a,u,p,y,x} [A↔W,¬(A↔(X∨Y)),P,U] ⊢ A↔(X∨Y)
      let ua' : Formula 5 := equiv_right ua -- ∃w(Wp∧Aw)
      let ba' : Formula 5 := equiv_right ba -- X∨Y
      --have : (ua' 同 ba') = ((在0属3かつ1属0)同(0属4または0属3)) := rfl
      apply «同値の推移律»
      . 仮定探索
      . -- {a,u,p,y,x} [A↔W,¬(A↔(X∨Y)),P,U] ⊢ W↔(X∨Y)
        -- {a,u,p,y,x} [U⟨a⟩,¬B⟨a⟩,∀w(w∈p↔(w=x∨w=y)),U] ⊢ (∃w(w∈p∧a∈w))↔(a∈x∨a∈y)
        apply «連言導入»
        . -- {a,u,p,y,x} [U⟨a⟩,¬B⟨a⟩,∀w(w∈p↔(w=x∨w=y)),U] ⊢ (∃w(w∈p∧a∈w))→(a∈x∨a∈y)
          -- {a,u,p,y,x} [U⟨a⟩,¬B⟨a⟩,∀w(w∈p↔(w=x∨w=y)),U] ⊢ ¬(a∈x∨a∈y)→¬(∃w(w∈p∧a∈w))
          -- {a,u,p,y,x} [¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ¬(¬∀w¬(w∈p∧a∈w))
          -- {a,u,p,y,x} [¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ∀w¬(w∈p∧a∈w)
          -- {v,a,u,p,y,x} [¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ¬(v∈p∧a∈v)
          -- {v,a,u,p,y,x} [v∈p∧a∈v,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ⊥
          . -- {v,a,u,p,y,x} [v∈p∧a∈v,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ¬∀w(w∈p↔(w=x∨w=y))
            -- {v,a,u,p,y,x} [v∈p∧a∈v,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ∃w¬(w∈p↔(w=x∨w=y))
            -- {v,a,u,p,y,x} [v∈p∧a∈v,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ¬(v∈p↔(v=x∨v=y))
            -- {v,a,u,p,y,x} [v∈p↔(v=x∨v=y),v∈p∧a∈v,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ⊥
            . -- {v,a,u,p,y,x} [v∈p↔(v=x∨v=y),v∈p∧a∈v,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ¬v∈p
              -- {v,a,u,p,y,x} [v∈p,v∈p↔(v=x∨v=y),v∈p∧a∈v,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ⊥
              -- {v,a,u,p,y,x} [a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ⊥
              . -- {v,a,u,p,y,x} [a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ¬(v=x∨v=y)
                -- {v,a,u,p,y,x} [a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ¬(v=x)∧¬(v=y)
                . -- {v,a,u,p,y,x} [a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ¬(v=x)
                  -- {v,a,u,p,y,x} [v=x,a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ⊥
                  . -- {v,a,u,p,y,x} [v=x,a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ a∈x∨a∈y
                    -- {v,a,u,p,y,x} [v=x,a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ a∈x
                    -- {v,a,u,p,y,x} [v=x,a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ a∈v
                . -- {v,a,u,p,y,x} [a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ ¬(v=y) => 以下略
              . -- {v,a,u,p,y,x} [a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ v=x∨v=y
                -- {v,a,u,p,y,x} [a∈v,v∈p,v∈p↔(v=x∨v=y),...,¬(a∈x∨a∈y),U⟨a⟩,¬B⟨a⟩,P,U] ⊢ (v∈p)→(v=x∨v=y)
        . -- {a,u,p,y,x} [U⟨a⟩,¬B⟨a⟩,∀w(w∈p↔(w=x∨w=y)),U] ⊢ (a∈x∨a∈y)→(∃w(w∈p∧a∈w))
        -- {a,u,p,y,x} [¬(W↔(X∨Y)),A↔W,¬(A↔(X∨Y)),P,U] ⊢ ⊥
    . -- {a,u,p,y,x} [¬B⟨a⟩,P,U] ⊢ ¬(B⟨a⟩)
      仮定探索
  . -- {a,u,p,y,x} [¬B⟨a⟩,P,U] ⊢ U⟨a⟩
    apply 全称除去 0 (0属2 同 (在0属4かつ1属0))
    -- {a,u,p,y,x} [¬B⟨a⟩,P,U] ⊢ U
    仮定探索


-- 7c-2. [P, U] ⊢₀ ∀ x, ∀ y, ∃ u, BinaryUnion(x, y, u) を導く

-- 7d　後者が存在することを導く。

-- 7e　外延性から後者の一意性を導く。

end ZFC
