module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentEvaluation
import Mathlib.Tactic.Ring

/-!
# Cutting an arithmetic formula at an occurrence

These cuts are the two cases of the simultaneous construction in Brent (1973,
Theorem 2.1). A context is an actual path of sibling expressions around a marked
occurrence. Its number of leaves includes the hole itself, and its two formal
polynomials record the result of plugging an arbitrary value into the hole.
No uniqueness of a variable name or of its occurrences is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent

abbrev Poly (K : Type*) [CommRing K] := MvPolynomial ℕ K

/-- Grow a hole outward by the indicated sibling of the original expression.
Argument order can be forgotten because the coefficient ring is commutative. -/
inductive AffineContext (K : Type*) [CommRing K] : ℕ → Poly K → Poly K → Prop
  | hole : AffineContext K 1 1 0
  | add {c a b e n f} : AffineContext K c a b → Expression K e n f →
      AffineContext K (c + n) a (b + f)
  | mul {c a b e n f} : AffineContext K c a b → Expression K e n f →
      AffineContext K (c + n) (a * f) (b * f)

variable {K : Type*} [CommRing K] {n m h : ℕ} {f g : Poly K} {e : Expr}

theorem Expression.leaves_pos (s : Expression K e n f) : 0 < n := by
  induction s <;> omega

theorem AffineContext.leaves_pos {a b : Poly K} (s : AffineContext K n a b) : 0 < n := by
  induction s <;> omega

/-- A cut at a genuine binary node. Both children have fewer than `threshold`
leaves; together they reach it. The original semantics is the value of the
parent in the outer context. -/
structure ValueCut (K : Type*) [CommRing K] (n : ℕ) (f : Poly K) (threshold : ℕ) where
  left : Expr
  right : Expr
  leftSize : ℕ
  rightSize : ℕ
  outside : ℕ
  leftValue : Poly K
  rightValue : Poly K
  slope : Poly K
  bias : Poly K
  gate : GateOp
  allowed : gate ≠ .sub
  leftTree : Expression K left leftSize leftValue
  rightTree : Expression K right rightSize rightValue
  outer : AffineContext K outside slope bias
  smallLeft : leftSize < threshold
  smallRight : rightSize < threshold
  reaches : threshold ≤ leftSize + rightSize
  leafCount : n + 1 = outside + leftSize + rightSize
  value : f = slope * gate.applyPoly leftValue rightValue + bias

private noncomputable def ValueCut.adjoinAdd (s : ValueCut K n f h) (side : Expression K e m g) :
    ValueCut K (n + m) (f + g) h :=
  { s with
    outside := s.outside + m
    bias := s.bias + g
    outer := s.outer.add side
    leafCount := by have := s.leafCount; omega
    value := (congrArg (fun z => z + g) s.value).trans (by ring) }

private noncomputable def ValueCut.adjoinMul (s : ValueCut K n f h) (side : Expression K e m g) :
    ValueCut K (n + m) (f * g) h :=
  { s with
    outside := s.outside + m
    slope := s.slope * g
    bias := s.bias * g
    outer := s.outer.mul side
    leafCount := by have := s.leafCount; omega
    value := (congrArg (fun z => z * g) s.value).trans (by ring) }

private noncomputable def ValueCut.root {l r : Expr} {x y : Poly K} {i j : ℕ} (op : GateOp)
    (ho : op ≠ .sub) (hl : Expression K l i x) (hr : Expression K r j y)
    (hi : i < h) (hj : j < h) (hs : h ≤ i + j) :
    ValueCut K (i + j) (op.applyPoly x y) h where
  left := l
  right := r
  leftSize := i
  rightSize := j
  outside := 1
  leftValue := x
  rightValue := y
  slope := 1
  bias := 0
  gate := op
  allowed := ho
  leftTree := hl
  rightTree := hr
  outer := .hole
  smallLeft := hi
  smallRight := hj
  reaches := hs
  leafCount := by omega
  value := by simp

/-- The heavier-subtree split works for every threshold between 2 and the
number of leaves; it supplies the original siblings and a genuine affine context. -/
theorem Expression.valueCut (tree : Expression K e n f) (threshold : ℕ)
    (hlo : 1 < threshold) (henough : threshold ≤ n) :
    Nonempty (ValueCut K n f threshold) := by
  induction tree with
  | atom => omega
  | @add a b i j x y l r ihl ihr =>
    by_cases hl : threshold ≤ i
    · obtain ⟨z⟩ := ihl hl
      exact ⟨z.adjoinAdd r⟩
    by_cases hr : threshold ≤ j
    · obtain ⟨z⟩ := ihr hr
      simpa only [Nat.add_comm j i, add_comm y x] using (⟨z.adjoinAdd l⟩ :
        Nonempty (ValueCut K (j + i) (y + x) threshold))
    exact ⟨ValueCut.root .add (by decide) l r (by omega) (by omega) henough⟩
  | @mul a b i j x y l r ihl ihr =>
    by_cases hl : threshold ≤ i
    · obtain ⟨z⟩ := ihl hl
      exact ⟨z.adjoinMul r⟩
    by_cases hr : threshold ≤ j
    · obtain ⟨z⟩ := ihr hr
      simpa only [Nat.add_comm j i, mul_comm y x] using (⟨z.adjoinMul l⟩ :
        Nonempty (ValueCut K (j + i) (y * x) threshold))
    exact ⟨ValueCut.root .mul (by decide) l r (by omega) (by omega) henough⟩

/-- Slope after combining a marked inner context with one undistinguished sibling. -/
noncomputable def combineSlope (op : GateOp) (a x : Poly K) : Poly K :=
  match op with
  | .mul => a * x
  | _ => a

/-- A cut on the marked path. With inner map `i z+j`, sibling `r` and
outer map `k z+l`, the full map is `k*((i z+j) op r)+l`. Separating
these three actual programs avoids counting a shared sibling twice. -/
structure AffineCut (K : Type*) [CommRing K] (n : ℕ) (a b : Poly K) (threshold : ℕ) where
  innerSize : ℕ
  sideSize : ℕ
  outside : ℕ
  sideExpr : Expr
  sideValue : Poly K
  innerSlope : Poly K
  innerBias : Poly K
  outerSlope : Poly K
  outerBias : Poly K
  gate : GateOp
  allowed : gate ≠ .sub
  inner : AffineContext K innerSize innerSlope innerBias
  sibling : Expression K sideExpr sideSize sideValue
  outer : AffineContext K outside outerSlope outerBias
  smallInner : innerSize < threshold
  reaches : threshold ≤ innerSize + sideSize
  leafCount : n + 1 = outside + innerSize + sideSize
  slope : a = outerSlope * combineSlope gate innerSlope sideValue
  bias : b = outerSlope * gate.applyPoly innerBias sideValue + outerBias

variable {a b : Poly K}

private noncomputable def AffineCut.adjoinAdd (s : AffineCut K n a b h)
    (side : Expression K e m g) : AffineCut K (n + m) a (b + g) h :=
  { s with
    outside := s.outside + m
    outerBias := s.outerBias + g
    outer := s.outer.add side
    leafCount := by have := s.leafCount; omega
    bias := (congrArg (fun z => z + g) s.bias).trans (by ring) }

private noncomputable def AffineCut.adjoinMul (s : AffineCut K n a b h)
    (side : Expression K e m g) : AffineCut K (n + m) (a * g) (b * g) h :=
  { s with
    outside := s.outside + m
    outerSlope := s.outerSlope * g
    outerBias := s.outerBias * g
    outer := s.outer.mul side
    leafCount := by have := s.leafCount; omega
    slope := (congrArg (fun z => z * g) s.slope).trans (by ring)
    bias := (congrArg (fun z => z * g) s.bias).trans (by ring) }

private noncomputable def AffineCut.root (op : GateOp) (ho : op ≠ .sub)
    (inner : AffineContext K n a b) (side : Expression K e m f)
    (hi : n < h) (hs : h ≤ n + m) :
    AffineCut K (n + m) (combineSlope op a f) (op.applyPoly b f) h where
  innerSize := n
  sideSize := m
  outside := 1
  sideExpr := e
  sideValue := f
  innerSlope := a
  innerBias := b
  outerSlope := 1
  outerBias := 0
  gate := op
  allowed := ho
  inner := inner
  sibling := side
  outer := .hole
  smallInner := hi
  reaches := hs
  leafCount := by omega
  slope := by simp
  bias := by simp

/-- On every designated root-to-leaf path, cut the first node large enough.
The three pieces carry both formal affine identities, including the *same*
sibling in slope and bias for the multiplication case. -/
theorem AffineContext.pathCut (ctx : AffineContext K n a b) (threshold : ℕ)
    (hlo : 1 < threshold) (henough : threshold ≤ n) :
    Nonempty (AffineCut K n a b threshold) := by
  induction ctx with
  | hole => omega
  | @add c a b e m g inner side ih =>
    by_cases hs : threshold ≤ c
    · obtain ⟨cut⟩ := ih hs
      exact ⟨cut.adjoinAdd side⟩
    exact ⟨AffineCut.root .add (by decide) inner side (by omega) henough⟩
  | @mul c a b e m g inner side ih =>
    by_cases hs : threshold ≤ c
    · obtain ⟨cut⟩ := ih hs
      exact ⟨cut.adjoinMul side⟩
    exact ⟨AffineCut.root .mul (by decide) inner side (by omega) henough⟩

end TruthMines.Core.Complexity.DivisionFree.Brent
