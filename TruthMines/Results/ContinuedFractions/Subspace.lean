module

public import TruthMines.Results.ContinuedFractions.Window
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Integer
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodSubspace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# An exact relation from exponentially small products of real forms

This is the Archimedean case of the curve-period subspace theorem.
The point and the forms need not be positive. The point can range
over all integer vectors of exponential height along the sampling.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter Matrix Core.NumberTheory.Transcendence CurvePeriods
open TruthMines.Core.Combinatorics.Words (Sampling along along_le)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (atScale atScale_smul atScale_eq escapes)

attribute [local instance] Core.NumberTheory.Arith.primes_fact

variable [Sampling] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem subspace_relation (hd : 2 ≤ Fintype.card ι) (A : Matrix ι ι ℝ) (ha : A.det ≠ 0)
    (hp : ∀ i j, A i j ∈ PeriodReal) (p : ℕ → ι → ℤ)
    {B C : ℝ} (hB : 0 < B) (hh : ∀ᶠ n in along, ‖p n‖ ≤ scale B n)
    (hs : ∀ᶠ n in along,
      (∏ i, ‖A.mulVec (fun j => (p n j : ℝ)) i‖) ≤ C * scale (-1) n) :
    ∃ c : ι → ℚ, (∃ i, c i ≠ 0) ∧ ∀ᶠ n in along, (∑ i, c i * (p n i : ℚ)) = 0 := by
  let v (i : ι) (n : ℕ) := (p n i : ℚ)
  suffices hh : ¬ LinearIndependent ℚ (atScale ∘ v) by
    obtain ⟨c, hc, hne⟩ := Fintype.not_linearIndependent_iff.mp hh
    refine ⟨c, hne, ?_⟩
    have hg : atScale (∑ i, c i • v i) = 0 := by simpa [atScale_smul] using hc
    filter_upwards [(atScale_eq (y := (0 : ℕ → ℚ))).mp (hg.trans (map_zero _).symm)] with n hn
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.zero_apply] using hn
  intro hi
  let ε := (2*B)⁻¹
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨S,hS,h⟩ := RPInteger.assemblyStep IntegerTheorem.assembled ∅ ι hd A (fun _ => 1)
    (linearIndependent_rows_of_det_ne_zero ha) (fun i => isEmptyElim i)
    hp (fun i => isEmptyElim i) ε he
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have he₁ := (eventually_all_finset S).mpr fun W hW => escapes hi W (hS W hW)
  obtain ⟨n,hsn,hhn,hc,hne,hw⟩ := (hs.and (hh.and
    (((absorb (by norm_num : (-1 : ℝ) < -1/2) C).filter_mono along_le).and
    ((escapes hi ⊥ bot_ne_top).and he₁)))).exists
  have hn : p n ≠ 0 := fun h => hne (by simp [v,h]; rfl)
  have hb : (∏ i, ‖A.mulVec (fun j => (p n j : ℝ)) i‖) ≤ ‖p n‖ ^ (-ε) := by
    refine (hsn.trans hc).trans (le_trans ?_ (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hn)
      hhn (neg_nonpos.mpr he.le)))
    unfold scale ε
    rw [← Real.exp_mul]
    apply le_of_eq
    congr 1
    field_simp
  obtain ⟨W, hW, hm⟩ := h (p n) hn (by simpa using hb)
  exact hw W hW hm

end TruthMines.ContinuedFractions
