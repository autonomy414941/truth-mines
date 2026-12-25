module

public import TruthMines.Results.UnitLengths.Statement
import TruthMines.Results.UnitLengths.Infinite
import TruthMines.Results.UnitLengths.Vanishing
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Proofs for Prime-Degree Number Field Recognition by One Log-Unit Length
-/

noncomputable section

namespace TruthMines.Results.UnitLengths

open Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Envelope
open scoped Classical

private lemma log_distance {F : Type} [Field F] [NumberField F] (u v : (𝓞 F)ˣ) :
    dist (logVector u) (logVector v) ^ 2 = lengthSq (u / v) := by
  have he : unitVal (u / v) = unitVal u / unitVal v := by
    apply (eq_div_iff (unitVal_ne v)).mpr
    change unitVal (u / v * v) = _
    rw [div_mul_cancel]
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, lengthSq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (Real.log ‖σ (unitVal u)‖ - Real.log ‖σ (unitVal v)‖) ^ 2 = _
  rw [he, map_div₀, norm_div, Real.log_div
    (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (unitVal_ne u)))
    (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (unitVal_ne v)))]

private lemma nonzero_length {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (hp : (Module.finrank ℚ F).Prime) :
    ∃ u : (𝓞 F)ˣ, lengthSq u ≠ 0 := by
  have hr : 0 < NumberField.Units.rank F := by
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, ← IsTotallyReal.finrank]
    have := hp.one_lt
    omega
  let i : Fin (NumberField.Units.rank F) := ⟨0, hr⟩
  let u := NumberField.Units.fundSystem F i
  refine ⟨u, fun h => ?_⟩
  have hz (σ : F →+* ℂ) : Real.log ‖σ (unitVal u)‖ = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      h σ (Finset.mem_univ _))
  have he : NumberField.Units.logEmbedding F (Additive.ofMul u) = 0 := by
    funext w
    have hw := hz w.val.embedding
    rw [InfinitePlace.norm_embedding_eq] at hw
    change InfinitePlace.mult w.val * Real.log (w.val (unitVal u)) = 0
    rw [hw, mul_zero]
  apply (NumberField.Units.basisUnitLattice F).ne_zero i
  exact Subtype.ext ((NumberField.Units.logEmbedding_fundSystem F i).symm.trans he)

public theorem single_length : Claim.single_length :=
  fun hF hL u v hn he => single_length_proof hF hL u v hn he

public theorem isometry : Claim.isometry := by
  intro F L _ _ _ _ _ hp hq e he
  obtain ⟨u, hu⟩ := nonzero_length hp
  let x : logLattice F := ⟨logVector u, u, rfl⟩
  let y : logLattice F := ⟨logVector 1, 1, rfl⟩
  obtain ⟨v, hv⟩ := (e x).property
  obtain ⟨w, hw⟩ := (e y).property
  refine single_length_proof hp hq u (v / w) hu ?_
  have hd := congrArg (fun r : ℝ => r ^ 2) (he.dist_eq x y)
  rw [Subtype.dist_eq, Subtype.dist_eq, ← hv, ← hw, log_distance] at hd
  change _ = dist (logVector u) (logVector 1) ^ 2 at hd
  rwa [log_distance, div_one, eq_comm] at hd

public theorem local_nonzero : Claim.local_nonzero :=
  fun hF u hu hs => local_nonzero_proof hF u hu hs

public theorem single_local_length : Claim.single_local_length := by
  intro F L _ _ _ _ hF hL p _ u v hn he
  have : Fact (Module.finrank ℚ F).Prime := ⟨hF⟩
  obtain ⟨E, hE, hN, h₁, h₂⟩ := common F L ℂ_[p]
  refine recognize h₁ h₂ rfl hL (Subtype.val : decomp E → E ≃ₐ[ℚ] E)
    (localVector h₁ u) (localVector h₂ v)
    (localVector_sum h₁ u) (localVector_sum h₂ v)
    (localVector_fixed h₁ u) (localVector_fixed h₂ v)
    ?_ free_padic (localVector_mem h₁ u) (localVector_mem h₂ v) ?_ ?_
  · intro _ _ f g
    choose r hr using fun i : decomp E => conjugate_log (i.val * g)
    exact ⟨∑ i, f.comp (r i), localVector_move h₁ g r hr u f, localVector_move h₂ g r hr v f⟩
  · rw [localVector_squares, localVector_squares, he]
  · rw [localVector_squares]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      ((map_ne_zero _).mpr hn)

public theorem local_recognition : Claim.local_recognition :=
  fun hF hL p _ u v hu hs he =>
    single_local_length hF hL p u v (local_nonzero hF u hu hs) he

end TruthMines.Results.UnitLengths
