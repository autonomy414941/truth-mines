-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- LocalLoss, UniformBound.
module

public import TruthMines.Core.NumberTheory.ABC.HeightBounds
public import Mathlib.Computability.Partrec
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.RamificationMean
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.RadicalProperties

/-!
# Local terms for the linear forms estimate

With the absolute value convention extending the usual absolute values
of ℚ (so local contributions need local-degree weights).
-/

public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms
open TruthMines.Core.NumberTheory.Transcendence.Arith TruthMines.Core.NumberTheory.Transcendence.Arith.Gauge
open Fintype (card)

variable {K α γ : Type} [Field K] [NumberField K]

/-- Local term λ. Nonnegative for a finite tuple with nonzero entries. -/
@[expose] def lam (a : γ → K) (v : Place K) (i : γ) : ℝ :=
  Real.log (v.abvMax a) - Real.log (v.abv (a i))

section
variable [Finite γ]

lemma hasMean_lam (a : γ → K) (i : γ) :
    HasMean (fun v => lam a v i) (projectiveHeight a) := by
  simpa only [sub_zero, lam, abv_place] using
    (TruthMines.Core.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range a)).sub (hasMean_log (a i))

lemma lam_nonneg {a : γ → K} (ha : ∀ i, a i ≠ 0) (v : Place K) (i : γ) :
    0 ≤ lam a v i :=
  sub_nonneg.mpr <| Real.log_le_log (v.abv.pos (ha i)) (v.le_abvMax (Set.finite_range a) i)

open Filter in
lemma light_lam (a : γ → K) (sel : Place K → γ) :
    Light (fun v => lam a v (sel v)) :=
  light_iff_eventually.mpr <|
    (eventually_all.mpr fun i => (hasMean_lam a i).light.eventually).mono fun v h => h (sel v)

lemma light_sum_lam [Fintype α] (a : γ → K) (sel : Place K → α → γ) :
    Light (fun v => ∑ i, lam a v (sel v i)) :=
  light_sum (f := fun i v => lam a v (sel v i)) fun i _ =>
    light_lam a (fun v => sel v i)

end

lemma hasMean_sum_lam [Fintype γ] (a : γ → K) :
    HasMean (fun v => ∑ i, lam a v i) (card γ * projectiveHeight a) := by
  simpa using hasMean_sum (s := Finset.univ) (fun i _ => hasMean_lam a i)

lemma mean_sum_lam_le [Fintype γ] [Fintype α] {a : γ → K} (ha : ∀ i, a i ≠ 0)
    (sel : Place K → α → γ) :
    mean (fun v => ∑ i, lam a v (sel v i)) ≤
      card α * card γ * projectiveHeight a := by
  rw [mul_assoc]
  apply (light_sum_lam a sel).hasMean.le ((hasMean_sum_lam a).const_mul _)
  intro v
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => Finset.single_le_sum
    (f := lam a v) (fun i _ => lam_nonneg ha v i) (Finset.mem_univ _)

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms
end
end

/-!
# Linear forms bound with effective degree control (interface)

A version of the paper's thm:forms with the following conventions.

* It's enough to handle unimodular frames over ℤ as basis changes, and
  we allow a list of just some bases.
* View a "basis" as an arbitrary tuple indexing entries in a finite tuple
  of form-values. They are not required actually independent or even
  nonrepeating; the change of basis data and pointwise relations are
  the only hypotheses connecting them.
* Rather than the field cost involving generators, already use the simpler
  (larger) one involving the degree and discriminant.
* State for arbitrary local selection function (in particular can
  select the maximizing basis at each place).
* "Effective" here refers just to an upper bound for the degree, and
  is expressed for an integer parameter `E` which scales as 1/ε.
  No control on the height of the equation or on the constant in the
  Diophantine bound.

`α` indexes coordinates in a basis, `β` indexes bases,
`γ` indexes form-values.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms
open TruthMines.Core.NumberTheory.Transcendence.Arith MvPolynomial
open Fintype (card)

/-- Coefficient of projective height in the linear forms bound. -/
def factor (α γ : Type) [Fintype α] [Fintype γ] (E : ℕ) : ℝ :=
  card α + 100 * (card α : ℝ) ^ 2 * card γ / E

/-- Linear forms bound interface. `idx` gives the list of indices of the
entries in each basis. `M` is to take basis coordinates *to* reference
basis coordinates. `deg` is the function giving the degree of the
exceptional polynomial from the number of coordinates in a basis,
number of bases, and parameter `E`. -/
def UniformFormsBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type)
    [Fintype α] [DecidableEq α] [Nontrivial α]
    [Fintype β] [DecidableEq β] [Nontrivial β],
  let d := deg (card α) (card β)
  Computable d ∧
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (idx : β → α → γ) (base : β) (M : β → (Matrix α α ℤ)ˣ)
    (E : ℕ), 10 * card α ≤ E →
  ∃ P : MvPolynomial α ℚ, P ≠ 0 ∧ P.IsHomogeneous (d E) ∧
  ∀ u : ℝ, 0 < u → ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
    aeval (a ∘ idx base) P ≠ 0 →
    (∀ i, a i ≠ 0) →
    (∀ b, ((M b).val.map (Int.castRingHom K)).mulVec (a ∘ idx b) = a ∘ idx base) →
    ∀ sel : Place K → β,
      Gauge.mean (fun v => ∑ i, lam a v (idx (sel v) i)) ≤
        factor α γ E * projectiveHeight a + radical a + C * cost u K

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms
