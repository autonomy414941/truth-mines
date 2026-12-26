module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Statements for Equivalence of Holroyd–Liggett's Two Critical Coloring Problems

Defines stationary one-dependent proper 4-colorings (`OneDependent`) and two-dependent
proper 3-colorings (`TwoDependent`) of `ℤ`, together with the explicit mutually inverse
cylinder-law maps `contract` and `expand` and the five headline claims establishing their
bijection and the equivalence of uniqueness (`Claim.contract_law`, `Claim.expand_law`,
`Claim.contract_expand`, `Claim.expand_contract`, and `Claim.uniqueness_iff`).
-/

@[expose] public section

namespace TruthMines.Results.FourColor

abbrev Color := Fin 4
abbrev Tri := Fin 3

/-- Cylinder laws of stationary one-dependent proper four-colorings of `ℤ`. -/
structure OneDependent (p : List Color → ℝ) : Prop where
  empty : p [] = 1
  nonneg (w) : 0 ≤ p w
  proper (u v) (i) : p (u ++ i :: i :: v) = 0
  gap (u v) : ∑ i : Color, p (u ++ i :: v) = p u * p v

/-- The two-site gap equation needs separate one-step marginal consistency
on each side. -/
structure TwoDependent (q : List Tri → ℝ) : Prop where
  empty : q [] = 1
  nonneg (w) : 0 ≤ q w
  proper (u v) (i) : q (u ++ i :: i :: v) = 0
  left (v) : ∑ i : Tri, q (i :: v) = q v
  right (u) : ∑ i : Tri, q (u ++ [i]) = q u
  gap (u v) : ∑ i : Tri, ∑ j : Tri, q (u ++ i :: j :: v) = q u * q v

noncomputable section

def liftWord (w : List Tri) : List Color := w.map Fin.succ

/-- An explicit map of cylinder laws using only two probabilities per word. -/
def contract (p : List Color → ℝ) (w : List Tri) : ℝ :=
  2 ^ (w.length + 1) * (p (liftWord w) - 2 * p (0 :: liftWord w))

/-- Each matching pairs `0` with `i + 1`, and pairs the two remaining vertices.
Use the four-cycle complementary to that matching. -/
def allowed (a b : Color) (i : Tri) : ℕ :=
  if a ≠ b ∧ decide (a = 0 ∨ a = i.succ) ≠ decide (b = 0 ∨ b = i.succ) then 1 else 0

/-- Sum over input words compatible with the specified four-color path,
multiplying by `1 / 2` for each step. -/
def pathWeight : Color → List Color → (List Tri → ℝ) → ℝ
  | _, [], f => f []
  | a, b :: w, f => (∑ i : Tri, (allowed a b i : ℝ) *
      pathWeight b w (fun v => f (i :: v))) / 2

/-- The four-color law obtained by starting the walk uniformly. -/
def expand (q : List Tri → ℝ) : List Color → ℝ
  | [] => 1
  | a :: w => pathWeight a w q / 4

/-! ## Claims -/

def Claim.contract_law : Prop :=
  ∀ {p : List Color → ℝ}, OneDependent p → TwoDependent (contract p)

def Claim.expand_law : Prop :=
  ∀ {q : List Tri → ℝ}, TwoDependent q → OneDependent (expand q)

def Claim.contract_expand : Prop :=
  ∀ {q : List Tri → ℝ}, TwoDependent q → contract (expand q) = q

def Claim.expand_contract : Prop :=
  ∀ {p : List Color → ℝ}, OneDependent p → expand (contract p) = p

/-- The two uniqueness questions in Holroyd–Liggett open problem (i) are equivalent. -/
def Claim.uniqueness_iff : Prop :=
  (∀ p r, OneDependent p → OneDependent r → p = r) ↔
  (∀ q s, TwoDependent q → TwoDependent s → q = s)

end
end TruthMines.Results.FourColor
