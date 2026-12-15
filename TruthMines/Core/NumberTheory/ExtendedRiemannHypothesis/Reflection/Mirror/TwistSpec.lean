-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include the definitions from Mirror.FitUnfoldPages.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Basic

/-!
# The twist price laws

Interface between the algebraic analysis of the twist (§ "The price of a
permutation") and the geometric unfolding argument.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open TruthMines.Core.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K : Type} [Field K]

/-- Twist price laws not involving the wire witness.

`p` is the starting price and `t` the twist price on the two pages. As for
`p`, prices are in bits and set to zero at zero. `t` is monotone and
subadditive; a nonzero one-page factor contributes exactly its `p` price
when the other factor is nonzero. -/
structure CoreLaws (p : Price K Plane) {S : Finset Plane} (t : Obj K (Pages S) → ℝ) : Prop where
  zero : t 0 = 0
  one : t 1 = 0
  res {x y} : Obj.Res x y → t y ≤ t x
  mul_le (x y) : t (x * y) ≤ t x + t y
  mul_page1 {x y} : x ≠ 0 → y ≠ 0 → t (x * Obj.map (page1 S) y) = t x + p y
  mul_page2 {x y} : x ≠ 0 → y ≠ 0 → t (x * Obj.map (page2 S) y) = t x + p y

/-- Additionally, the wire between the two copies of (0,1) achieves the
price of the length-two path via the origin. -/
structure Laws (p : Price K Plane) {S : Finset Plane} (t : Obj K (Pages S) → ℝ)
    : Prop extends CoreLaws p t where
  wire (D : Type) [Finite D] [Nonempty D] :
    t (Raw.edge K (page1 S tip) (page2 S tip) D).obj = 2 * bits D

open TruthMines.Core.NumberTheory.Transcendence.TensorRate Filter Topology

variable {A : Type}

/-- Diagonal sites: old label at `a` (on page 1), also at `b` (on page 2). -/
def double (a : A → Plane) (b : Plane) (S : Finset Plane) : Option A → Pages S :=
  (Option.elim · (page2 S b) (page1 S ∘ a))

/-- Mirror tensor: copies of the original word at `a`, of its permutation at `b`,
and of the permutation itself at `S`. -/
abbrev mirrorRaw (K : Type) [Field K] [Finite A]
    (a : A → Plane) (b : Plane) (S : Finset Plane) (D : Type) [Finite D] (n : ℕ) :
    Raw K Plane :=
  stamp (Layout.shared (Option.elim · b a) (Fin n → D))
    (fun (π : Equiv.Perm (Fin n)) x =>
      if ∀ i, x none ∘ π = x (some i) then (1 : K) else 0)
    (Subtype.val : S → Plane)

/-- Output of the twist construction needed for the mirror bound: existence of a
twist price satisfying the laws, and the diagonal special case of its limit formula. -/
def Statement : Prop :=
  ∀ {K : Type} [Field K] [Finite K] {S : Finset Plane}, Controls S →
    ∀ (p : Price K Plane), p.d = dist →
      ∃ t : Obj K (Pages S) → ℝ, Laws p t ∧
        ∀ {A : Type} [Finite A] [Nonempty A] (a : A → Plane) (b : Plane), b ∉ S →
          ∀ (D : Type) [Finite D] [Nonempty D],
            Tendsto (fun n => (p (mirrorRaw K a b S D n).obj -
              wid p S * bits (Equiv.Perm (Fin n))) / n) atTop
              (𝓝 (t (Raw.label K (double a b S) D).obj))

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

/-!
# Fitting for the two pages

Interface for the second application of the fitting argument: unfold the two pages
so that the two tips achieve maximal possible distance. See the ERH manuscript
section on the unfolding.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Given the twist price laws, unfold the two pages as follows (over finite fields
or, more generally, fields which are not number fields). A price on the two-page
space induces the given single-page price on each page; its distance between the
two tips is 2. Additionally, on a chosen nonzero tensor, this fitted price is at
most the twist price. -/
def UnfoldPages : Prop :=
  ∀ {K : Type} [Field K], (¬ NumberField K) →
  ∀ {S : Finset Plane}, Controls S →
    ∀ p : Price K Plane, p.d = dist →
      ∀ {t : Obj K (Pages S) → ℝ}, Twist.Laws p t →
        ∀ u : Obj K (Pages S), u ≠ 0 →
          ∃ q : Price K (Pages S),
            q.pull (page1 S) = p ∧ q.pull (page2 S) = p ∧
            q.d (page1 S tip) (page2 S tip) = 2 ∧ q u ≤ t u

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
