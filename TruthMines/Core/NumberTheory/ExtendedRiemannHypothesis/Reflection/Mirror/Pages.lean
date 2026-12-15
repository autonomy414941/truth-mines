-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the capacity and point extension statements with the page definitions.
module

public import TruthMines.Core.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

/-!
# Shared sites of two pages of the plane

Definitions for ERH manuscript, Chapter on reflection by a controlled permutation
(`t:mirror`). Two abstract copies of the plane called *pages* are identified along a finite
set of *controls* in the closed lower half-plane; the mirror argument forces distance 2
between the two copies of `tip`.

Internally to the mirror proof we use `TruthMines.Core.NumberTheory.Transcendence`'s `TensorPrice.Price`, in *bits* rather than
the manuscript's *nats*. Thus a wire binary diagonal has price equal to the distance.
-/

@[expose] public section

noncomputable section

open TruthMines.Core.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Sites of the two pages glued along `S`. -/
abbrev Pages (S : Finset Plane) := Plane ⊕ {x : Plane // x ∉ S}

/-- First page inclusion. -/
def page1 (S : Finset Plane) (x : Plane) : Pages S := .inl x

/-- Second page inclusion. -/
def page2 (S : Finset Plane) (x : Plane) : Pages S :=
  if h : x ∈ S then .inl x else .inr ⟨x, h⟩

/-- Common retraction, folding the two pages onto one. -/
def foldPages {S : Finset Plane} : Pages S → Plane := Sum.elim id Subtype.val

variable {S : Finset Plane} {x : Plane}

lemma page_eq (hx : x ∈ S) : page1 S x = page2 S x := by simp [page1, page2, hx]

lemma page2_of_notMem (hx : x ∉ S) : page2 S x = .inr ⟨x, hx⟩ := by simp [page2, hx]

@[simp] lemma fold_page1 : foldPages (page1 S x) = x := rfl

@[simp] lemma fold_page2 : foldPages (page2 S x) = x := by
  unfold page2; split <;> rfl

/-- Site whose two copies are to separate maximally. -/
def tip : Plane := !₂[0,1]

@[simp] lemma tip_zero : tip 0 = 0 := by simp [tip]

@[simp] lemma tip_one : tip 1 = 1 := by simp [tip]

@[simp] lemma norm_tip : ‖tip‖ = 1 := by
  simp [tip, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- Geometric assumptions on the controls for the first stage of the mirror argument
(achieving distance 2 at `tip`). -/
structure Controls (S : Finset Plane) : Prop where
  origin : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  nontrivial : (S : Set Plane).Nontrivial

lemma Controls.tip_notMem (h : Controls S) : tip ∉ S := by
  intro ht; have := h.lower _ ht; norm_num at this

/-- Width of a finite set of sites. -/
def wid {K X : Type} [Field K] (p : Price K X) (A : Finset X) :=
  p.width (fun i : A => i.val)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-!
# Controlled vectors

Statement of the lower bound needed from ERH manuscript Lemma `t:capacity`, working
(in bits) on the spectral price on one page.
-/

@[expose] public section

noncomputable section

open TruthMines.Core.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable {K : Type} [Field K]

/-- Control label `c` copied to all sites of `S`, and the vector `v c` at `tip`. -/
def controlled (S : Finset Plane) {m d : Type} [Fintype m] [Finite d]
    (v : m → d → K) : Obj K Plane :=
  (Raw.of ((Layout.shared (Subtype.val : S → Plane) m).prod (Layout.atom tip d))
    (fun z => ∑ c, if z.1 = (fun _ => c) then v c z.2 else 0)).obj

/-- Over controls in the lower half-plane, a controlled-vector tensor can approach the
cost of copying the control label plus transmitting the vector from zero to `tip`. This
holds for arbitrarily large vector dimension. -/
def ControlledVectors : Prop :=
  ∀ {K : Type} [Field K], ¬ NumberField K →
  ∀ {S : Finset Plane}, Controls S →
  ∀ p : Price K Plane, p.d = dist →
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
  ∃ (m d : Type) (_ : Fintype m) (_ : Fintype d)
    (_ : Nonempty m) (_ : Nonempty d) (_ : N ≤ Fintype.card d) (v : m → d → K),
    controlled S v ≠ 0 ∧ wid p S * bits m + (1 - ε) * bits d ≤ p (controlled S v)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

/-!
# Adding a point: fitting the spectral constraints

Interface for the first application of the fitting argument (ERH manuscript Lemma
`t:capacity`). Sites of type `Option Plane` are interpreted so that `some` embeds the
original plane, and `none` is the new point.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Extend price `p` on the plane by a point whose distance to `tip` is at most `M`, and
whose addition to the controls `S` does not increase their width.

It suffices that the upper bounds obtained by multiplying the corresponding constraints
(the `M` bound for a binary wire, `wid p S` bound for a binary shared label, old-site
prices) pay for any individual old-site tensor they can produce by ordinary restriction.

Over finite fields or, more generally, fields which are not number fields (we will need
an ordinary-restriction comparison consequence of pointwise price comparisons; cf. the
`TensorPrice` conventions for `Price`). -/
def AddPoint : Prop :=
  ∀ {K : Type} [Field K], (¬ NumberField K) →
  ∀ {S : Finset Plane}, Controls S →
    ∀ p : Price K Plane, p.d = dist →
      ∀ M : ℝ,
        (∀ x y : Obj K Plane, x ≠ 0 → y ≠ 0 → ∀ a b : ℕ,
          (Obj.map some y *
            (Raw.label K (Option.map (Subtype.val : S → Plane)) (Fin 2)).obj ^ a *
            (Raw.edge K none (some tip) (Fin 2)).obj ^ b).Res (Obj.map some x) →
          p x ≤ p y + a * wid p S + b * M) →
        ∃ q : Price K (Option Plane),
          q.pull some = p ∧
          wid q (insert none (S.image some)) ≤ wid p S ∧
          q.d none (some tip) ≤ M

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
