-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- Cost.FocusAct, Cost.FocusDefs, Cost.Bonus, Cost.FocusSpec.
module

public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Layout
public import TruthMines.Core.NumberTheory.ABC.Cost.MarkedTensor
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import TruthMines.Core.NumberTheory.ABC.Cost.UpperDefs

/-!
# Activating one factor (ABC, Section 12)

The wire product and decoder operation on the tested factor in
the activation argument, as an abstract linear transformation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ABC.Cost

variable {X H B V K : Type} [Fintype H] [Fintype V] [CommSemiring K]

/-- Two-site test on one factor.

The input has layout on `X` and an extra row `H` at site T. The
output adds packet indices `B` at A and T. Tensor with a wire
`V` between A and T and apply local kernels. The kernel `f` is
to be local in the A-index; `g` in the T-index (it consumes
the probe row and returns a row). All other indices untouched.

In application `g` incorporates the decoder, postcomposed with
the distinguished probe to keep the row-index format unchanged.
-/
def act (f : X × H → B → V → K) (g : X × H → B → V → H → K)
    (Z : X × H → K) : (X × H) × B × B → K :=
  fun y => ∑ w, ∑ h, g y.1 y.2.2 w h * (f y.1 y.2.1 w * Z (y.1.1, h))

end TruthMines.Core.NumberTheory.ABC.Cost
end
end

/-!
# Matching tensor

The marked tensor with its position label copied to sites A and T. It
corresponds to the ideal output Y* in Section 12.2 of the ABC paper.
Here the one-factor decoder is postcomposed with the distinguished probe,
so a match ideally reproduces the marked tensor. Also we keep the packet
wire tensor factor separate, so this matching tensor does not depend
on the residue characteristic.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ABC.Cost

open TruthMines.Core.NumberTheory.Transcendence.Tensor

variable {S X R : Type}

/-- Marked tensor indices and two more position indices (at A and T). -/
abbrev FocusIdx (m : ℕ) (X : Type) :=
  (Fin m × (Fin m → X)) × Fin m × Fin m

def focal (L : Layout S X) (M A T : S) (m : ℕ) : Layout S (FocusIdx m X) :=
  (wave L M m).prod (Layout.wire A T _)

def focus [CommMonoidWithZero R] (m : ℕ) (U C : X → R)
    (y : FocusIdx m X) : R :=
  if y.2.1 = y.1.1 ∧ y.2.2 = y.1.1 then markedTensor m U C y.1 else 0

lemma focus_map [CommMonoidWithZero R] {R' : Type} [CommMonoidWithZero R']
    {F : Type*} [FunLike F R R'] [MonoidWithZeroHomClass F R R']
    (f : F) (m : ℕ) (U C : X → R) :
    f ∘ focus m U C = focus m (f ∘ U) (f ∘ C) := by
  funext y
  rw [Function.comp_apply, focus, focus]
  split
  · exact congrFun (markedTensor_map ..) _
  · exact map_zero _

lemma FocusIdx.wire_supp {A T : S} {s : Set S} (hA : A ∈ s) (hT : T ∈ s) :
    (Layout.wire A T X).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hA))
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hT)))

lemma focal_supp {L : Layout S X} {M A T : S} (m : ℕ) {s : Set S}
    (hL : L.supp ⊆ s) (hM : M ∈ s) (hA : A ∈ s) (hT : T ∈ s) :
    (focal L M A T m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    (wave_supp _ hL hM) (FocusIdx.wire_supp hA hT))

end TruthMines.Core.NumberTheory.ABC.Cost
end
end

/-!
# Interface: partial direct sum bonus

Used for copying the position label (ABC §10, §12.2).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ABC.Cost

open TruthMines.Core.NumberTheory.Transcendence.Tensor TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

/-- For tensors supported on sites `s`, directness already at `cs` guarantees
a lower price bound using the width of `cs`. (Weak form: bonus over
a common lower bound on block prices.) -/
def Bonus (s cs : Finset Plane) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {I X : Type} [Fintype I] [Nonempty I] [Finite X]
    {L : Layout Plane X} {t : I → X → K} {b : ℝ},
    L.supp ⊆ s → IsBlock cs L t →
    (∀ i, (b : WithBot ℝ) ≤ p.val L (t i)) →
    ((b + Flat.width cs * Real.log (Fintype.card I) : ℝ) : WithBot ℝ) ≤ p.val L (∑ i, t i)

end TruthMines.Core.NumberTheory.ABC.Cost
end

/-!
# Testing the distinguished position: statement

This is the input/output specification for Section 12.2 of the ABC
paper. No choices of numerical parameters are needed here. Use
`Activation` on a layout with the final leg (the probe row) at T,
an old tensor U and a distinguished tensor C of the same shape.
Both tensors are over the ring of integers, so have a cold price
over the number field and support reduction.

Inputs:
* cold-price lower bound on C, cold price of U, and cold marked tensor
  upper bounds;
* one-sided residue-price rules with recovery on `focus m U C`
  (marked tensor with distinguished label copied to A,T), and size and
  width budgets as in `UpperPrice.Recovers`;
* a test (`HasTest`) on the residue tensors with bounded error cost;
* partial direct sum bonus on sites A,M,T.

Conclusion:
An inequality comparing a lower bound for the ideal cost
(position matched) to upper bounds for the actual test and for
the errors, after cancelling the copies of U in m−1 positions.

Proof in `ABC.Cost.FocusResult`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ABC.Cost

open TruthMines.Core.NumberTheory.Transcendence.Tensor TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis NumberField

/-- There are local kernels for an activation whose errors, compared
to ideal outputs (zero on U; on C, a copy of C with a packet wire),
are cheap. B is the packet index set, V the index set of the wire
used by `act`. Here H is the set of probe row indices. -/
def HasTest {k : Type} [Field k] {X H : Type} [Finite X] [Fintype H]
    (R : UpperPrice k) (A T : Plane) (B V : Type) [Finite B] [Fintype V]
    (L : Layout Plane (X × H)) (U C : X × H → k) (err : ℝ) : Prop :=
  ∃ (f : X × H → B → V → k) (g : X × H → B → V → H → k),
    L.At A f ∧ L.At T g ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g U) err ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g C - tmul C (wire B k)) err

/-- Activation inequality. In `_hMarked`, `fee` is a fixed overhead.
In `_hTest`, `err` is the price upper bound on each of two errors.
For lower bounds the old tensor has price `u` and the distinguished
tensor has price at least `c`. -/
def Activation : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
    {A M T : Plane} {s : Finset Plane}
    {m : ℕ} {L : Layout Plane (X × H)}
    {U C : X × H → 𝓞 K}
    {P : ColdPrice K} {R : UpperPrice k} {red : 𝓞 K →+* k}
    {u c fee err widthBudget : ℝ} {sizeBudget : ℕ}
    (_hm : 2 ≤ m)
    (_hA : A ∈ s) (_hM : M ∈ s) (_hT : T ∈ s)
    (_hBonus : Bonus s {A, M, T})
    (_hShape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (_hL : L.supp ⊆ s)
    (_hU : P.val L (algebraMap _ K ∘ U) = ↑u)
    (_hC : (↑c : WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
    (_hFee : 0 ≤ fee)
    (_hMarked : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * u + fee))
    (_hRec : R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
    (_hw : Flat.width s ≤ widthBudget)
    (_hn : Nat.card (FocusIdx m (X × H)) * Nat.card B ^ 2 ≤ sizeBudget)
    (_hTest : HasTest R A T B V L (red ∘ U) (red ∘ C) err),
    c + Flat.width {A, M, T} * Real.log m + dist A T * Real.log (Nat.card B) ≤
      fee + max
        (u + dist A T * Real.log m + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log m + Real.log 2)) +
      2 * Flat.width s * Real.log 2 + 1

end TruthMines.Core.NumberTheory.ABC.Cost
