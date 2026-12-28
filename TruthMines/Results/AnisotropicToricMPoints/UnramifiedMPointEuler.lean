module

public import TruthMines.Results.AnisotropicToricMPoints.AnisotropicTorusAdeles
public import TruthMines.Results.AnisotropicToricMPoints.Statement
public import TruthMines.Results.AnisotropicToricMPoints.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Prod
import TruthMines.Results.AnisotropicToricMPoints.ArchimedeanFanTransform
import TruthMines.Results.NormFormCampanaManin.SphericalGrossenchar

/-!
# Unramified `𝓜`-Point Euler Products, Mackey Cocharacter Transfers, and Leading Positivity

This module establishes the finite-place Euler factorization, Mackey cocharacter transfer to
spherical Hecke `L`-functions `SphericalGrossenchar.L`, meromorphic continuation past `Re(s) = 1`,
vertical-strip polynomial growth, and strict critical positivity at `s = 1` for the quasi-Campana
`𝓜`-point height zeta function on a `K`-anisotropic torus `T` compactified by a smooth complete
log-nef toric variety `X_Σ`.
-/

open Filter Finset Function MeasureTheory NumberField Set
open scoped Classical BigOperators Topology ENNReal
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.AnisotropicToricMPoints

section CocharRayBijectionAndOrbits

/-! ## 1. Cocharacter–Ray-Multiplicity Bijection and Weight-`1` Orbit Decomposition -/

private def cocharOfRayVec {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (n : R → ℕ) : M →+ ℤ :=
  ∑ i : R, (n i : ℤ) • fan.rayGen i

private lemma cocharOfRayVec_apply {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (n : R → ℕ) (μ : M) :
    cocharOfRayVec fan n μ = ∑ i : R, (n i : ℤ) * fan.rayGen i μ := by
  unfold cocharOfRayVec
  rw [AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma cocharOfRayVec_zero {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    cocharOfRayVec fan 0 = 0 := by
  ext μ
  rw [cocharOfRayVec_apply]
  simp

private lemma cocharOfRayVec_galois {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (n : R → ℕ) (σ : Gal(E/K)) (μ : M) :
    cocharOfRayVec fan n (ρ σ μ) =
      cocharOfRayVec fan (fun j => n (fan.rayAct σ j)) μ := by
  rw [cocharOfRayVec_apply, cocharOfRayVec_apply]
  refine (Fintype.sum_equiv (fan.rayAct σ).symm
    (fun i => (n i : ℤ) * fan.rayGen i (ρ σ μ))
    (fun j => (n (fan.rayAct σ j) : ℤ) * fan.rayGen j μ) ?_)
  intro i
  have h1 : fan.rayAct σ ((fan.rayAct σ).symm i) = i := (fan.rayAct σ).apply_symm_apply i
  rw [h1]
  congr 1
  have h2 := fan.rayGen_equivariant σ ((fan.rayAct σ).symm i) μ
  rwa [h1] at h2

private lemma cocharOfRayVec_dualChar_of_supp {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {n : R → ℕ} {τ : Finset R} (hτ : τ ∈ fan.maxCones)
    (hsupp : ∀ i : R, n i ≠ 0 → i ∈ τ) {j : R} (hj : j ∈ τ) :
    cocharOfRayVec fan n (fan.dualChar τ hτ j) = (n j : ℤ) := by
  rw [cocharOfRayVec_apply]
  have hsub : (∑ i : R, (n i : ℤ) * fan.rayGen i (fan.dualChar τ hτ j)) =
      ∑ i ∈ τ, (n i : ℤ) * fan.rayGen i (fan.dualChar τ hτ j) := by
    refine (Finset.sum_subset (Finset.subset_univ τ) fun i _ hi_not => ?_).symm
    have hni : n i = 0 := by
      by_contra hne
      exact hi_not (hsupp i hne)
    simp [hni]
  rw [hsub]
  have hpair : ∀ i ∈ τ,
      (n i : ℤ) * fan.rayGen i (fan.dualChar τ hτ j) = if j = i then (n i : ℤ) else 0 := by
    intro i hi
    rw [fan.smooth_dual_pairing hτ hj hi]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hpair]
  simp [hj]

private lemma cocharRayMult_cocharOfRayVec {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {n : R → ℕ} (hn : IsFanSupported fan n) :
    cocharRayMult fan (cocharOfRayVec fan n) = n := by
  obtain ⟨τ, hτ, hsupp⟩ := hn
  have hnn : ∀ j ∈ τ, 0 ≤ cocharOfRayVec fan n (fan.dualChar τ hτ j) := by
    intro j hj
    rw [cocharOfRayVec_dualChar_of_supp fan hτ hsupp hj]
    exact Nat.cast_nonneg (n j)
  ext i
  have hmult := congrFun (cocharRayMult_eq_of_mem_cone fan (cocharOfRayVec fan n) hτ hnn) i
  rw [hmult]
  by_cases hi : i ∈ τ
  · rw [ite_eq_left hi, cocharOfRayVec_dualChar_of_supp fan hτ hsupp hi, Int.toNat_natCast]
  · rw [ite_eq_right hi]
    symm
    by_contra hne
    exact hi (hsupp i hne)

private lemma isFanSupported_and_recover_cochar {K E M R : Type*}
    [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (ψ : M →+ ℤ) :
    IsFanSupported fan (cocharRayMult fan ψ) ∧
      cocharOfRayVec fan (cocharRayMult fan ψ) = ψ ∧
      fanLogAnticanonical fan m ((Int.castAddHom ℝ).comp ψ) =
        ∑ i : R, ((cocharRayMult fan ψ i : ℝ) / (m i : ℝ)) := by
  let ψR : M →+ ℝ := (Int.castAddHom ℝ).comp ψ
  obtain ⟨τ, hτ, hτ_nn⟩ := fan.fan_complete ψR
  have hψ_nn : ∀ i ∈ τ, 0 ≤ ψ (fan.dualChar τ hτ i) := by
    intro i hi
    have h1 : (0 : ℝ) ≤ (ψ (fan.dualChar τ hτ i) : ℝ) := hτ_nn i hi
    exact_mod_cast h1
  have hmult : ∀ i : R,
      cocharRayMult fan ψ i = if i ∈ τ then (ψ (fan.dualChar τ hτ i)).toNat else 0 :=
    congrFun (cocharRayMult_eq_of_mem_cone fan ψ hτ hψ_nn)
  refine ⟨⟨τ, hτ, fun i hi => ?_⟩, ?_, ?_⟩
  · by_contra hnot
    rw [hmult i, ite_eq_right hnot] at hi
    exact hi rfl
  · ext μ
    rw [cocharOfRayVec_apply]
    have hsub : (∑ i : R, (cocharRayMult fan ψ i : ℤ) * fan.rayGen i μ) =
        ∑ i ∈ τ, ψ (fan.dualChar τ hτ i) * fan.rayGen i μ := by
      rw [← Finset.sum_subset (Finset.subset_univ τ)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [hmult i, ite_eq_left hi, Int.toNat_of_nonneg (hψ_nn i hi)]
      · intro i _ hi_not
        rw [hmult i, ite_eq_right hi_not]
        simp
    rw [hsub]
    conv_rhs => rw [fan.smooth_span hτ μ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  · rw [fanLogAnticanonical_eq_of_mem_cone fan m ψR hτ hτ_nn]
    have hsub : (∑ i : R, ((cocharRayMult fan ψ i : ℝ) / (m i : ℝ))) =
        ∑ i ∈ τ, ((cocharRayMult fan ψ i : ℝ) / (m i : ℝ)) := by
      refine (Finset.sum_subset (Finset.subset_univ τ) fun i _ hi_not => ?_).symm
      rw [hmult i, ite_eq_right hi_not]
      simp
    rw [hsub]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hmult i, ite_eq_left hi]
    have hcast : ((ψ (fan.dualChar τ hτ i)).toNat : ℝ) = (ψ (fan.dualChar τ hτ i) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hψ_nn i hi)
    rw [hcast]
    change (1 / (m i : ℝ)) * (ψ (fan.dualChar τ hτ i) : ℝ) =
      (ψ (fan.dualChar τ hτ i) : ℝ) / (m i : ℝ)
    ring

private def IsDvInvariantFanVec {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : FinPlace K) (n : R → ℕ) : Prop :=
  IsFanSupported fan n ∧
    ∀ σ : Gal(E/K), σ • chosenFinAbove K E v = chosenFinAbove K E v →
      ∀ i : R, n (fan.rayAct σ⁻¹ i) = n i

private def discFiberEquivRayVec {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : FinPlace K) :
    ↥(DiscToricFiber fan v) ≃ {n : R → ℕ // IsDvInvariantFanVec fan v n} where
  toFun c :=
    ⟨cocharRayMult fan (cocharIntOfCone fan c.1),
      ⟨(isFanSupported_and_recover_cochar fan (fun _ => 1) (cocharIntOfCone fan c.1)).1,
        fun σ hσ i => by
          have h1 := congrFun (cocharRayMult_galois fan σ (cocharIntOfCone fan c.1)) i
          have hψ_eq :
              ({ toFun := fun μ => cocharIntOfCone fan c.1 (ρ σ⁻¹ μ)
                 map_zero' := by simp
                 map_add' := fun a b => by simp } : M →+ ℤ) =
              cocharIntOfCone fan c.1 := by
            ext μ
            change cocharIntOfCone fan c.1 (ρ σ⁻¹ μ) = cocharIntOfCone fan c.1 μ
            have hσ_inv : σ⁻¹ • chosenFinAbove K E v = chosenFinAbove K E v := by
              calc
                σ⁻¹ • chosenFinAbove K E v = σ⁻¹ • (σ • chosenFinAbove K E v) := by rw [hσ]
                _ = chosenFinAbove K E v := inv_smul_smul σ _
            exact c.2 σ⁻¹ hσ_inv μ
          rw [hψ_eq] at h1
          exact h1.symm⟩⟩
  invFun n :=
    ⟨coneOfCocharInt fan (cocharOfRayVec fan n.1), fun σ hσ μ => by
      rw [cocharIntOfCone_coneOfCocharInt, cocharOfRayVec_galois]
      have hfn : (fun j => n.1 (fan.rayAct σ j)) = n.1 := by
        funext j
        have hσ_inv : σ⁻¹ • chosenFinAbove K E v = chosenFinAbove K E v := by
          calc
            σ⁻¹ • chosenFinAbove K E v = σ⁻¹ • (σ • chosenFinAbove K E v) := by rw [hσ]
            _ = chosenFinAbove K E v := inv_smul_smul σ _
        have h2 := n.2.2 σ⁻¹ hσ_inv j
        simpa [inv_inv] using h2
      rw [hfn]⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only
    rw [(isFanSupported_and_recover_cochar fan (fun _ => 1) (cocharIntOfCone fan c.1)).2.1,
      coneOfCocharInt_cocharIntOfCone]
  right_inv n := by
    apply Subtype.ext
    dsimp only
    rw [cocharIntOfCone_coneOfCocharInt, cocharRayMult_cocharOfRayVec fan n.2.1]

private lemma discFiberEquivRayVec_zero {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : FinPlace K) :
    (discFiberEquivRayVec fan v 0).1 = 0 := by
  have h1 : cocharIntOfCone fan (0 : ↥(DiscToricFiber fan v)).1 = cocharOfRayVec fan 0 := by
    rw [cocharOfRayVec_zero]
    exact cocharIntOfCone_zero fan
  change cocharRayMult fan (cocharIntOfCone fan (0 : ↥(DiscToricFiber fan v)).1) = 0
  rw [h1]
  obtain ⟨τ₀, hτ₀⟩ := fan.nonempty_maxCones
  exact cocharRayMult_cocharOfRayVec fan ⟨τ₀, hτ₀, fun _ h => (h rfl).elim⟩

private lemma finLocalLogHeight_eq_rayVec {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (v : FinPlace K)
    (c : ↥(DiscToricFiber fan v)) :
    finLocalLogHeight fan m v c =
      (1 / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ)) *
        Real.log (v.asIdeal.absNorm : ℝ) *
        ∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ)) := by
  unfold finLocalLogHeight
  congr 1
  rw [← cast_cocharIntOfCone fan c.1]
  exact (isFanSupported_and_recover_cochar fan m (cocharIntOfCone fan c.1)).2.2

private def IsWeightOneRayVec {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ))
    (n : R → ℕ) : Prop :=
  n ∈ M_mult ∧ IsFanSupported fan n ∧ ∑ i : R, (n i : ℚ) / (m i : ℚ) = 1

private def weightOneVecs {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ)) :
    Finset (R → ℕ) :=
  (Fintype.piFinset fun i : R => Finset.Iic (m i)).filter (IsWeightOneRayVec fan m M_mult)

private lemma mem_weightOneVecs_iff {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (M_mult : Set (R → ℕ)) (n : R → ℕ) :
    n ∈ weightOneVecs fan m M_mult ↔ IsWeightOneRayVec fan m M_mult n := by
  unfold weightOneVecs
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Iic]
  have hmi_pos : (0 : ℚ) < (m i : ℚ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hm_pos i))
  have hle1 : (n i : ℚ) / (m i : ℚ) ≤ 1 := by
    rw [← h.2.2]
    exact Finset.single_le_sum (f := fun j : R => (n j : ℚ) / (m j : ℚ))
      (fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i)
  have hni_le : (n i : ℚ) ≤ (m i : ℚ) := by
    rwa [div_le_iff₀ hmi_pos, one_mul] at hle1
  exact_mod_cast hni_le

private lemma isWeightOneRayVec_galois {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    (σ : Gal(E/K)) {n : R → ℕ} (hn : IsWeightOneRayVec fan m M_mult n) :
    IsWeightOneRayVec fan m M_mult (fun i => n (fan.rayAct σ⁻¹ i)) := by
  refine ⟨hM.galois_invariant σ hn.1, ?_, ?_⟩
  · obtain ⟨τ, hτ, hsupp⟩ := hn.2.1
    refine ⟨τ.map (fan.rayAct σ).toEmbedding, fan.maxCones_equivariant σ hτ, fun i hi => ?_⟩
    rw [Finset.mem_map]
    refine ⟨fan.rayAct σ⁻¹ i, hsupp _ hi, ?_⟩
    change fan.rayAct σ (fan.rayAct σ⁻¹ i) = i
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  · have hsum : (∑ i : R, (n (fan.rayAct σ⁻¹ i) : ℚ) / (m i : ℚ)) =
        ∑ j : R, (n j : ℚ) / (m j : ℚ) := by
      refine Fintype.sum_equiv (fan.rayAct σ⁻¹)
        (fun i => (n (fan.rayAct σ⁻¹ i) : ℚ) / (m i : ℚ))
        (fun j => (n j : ℚ) / (m j : ℚ)) fun i => ?_
      rw [← hm_gal σ⁻¹ i]
    rw [hsum, hn.2.2]

private lemma singleRayVec_isWeightOne {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult) (i : R) :
    IsWeightOneRayVec fan m M_mult (singleRayVec i (m i)) := by
  refine ⟨hM.single_ray_mem i, ?_, ?_⟩
  · obtain ⟨τ, hτ, hiτ⟩ := fan.ray_in_maxCone i
    refine ⟨τ, hτ, fun j hj => ?_⟩
    unfold singleRayVec at hj
    by_cases hji : j = i
    · rwa [hji]
    · simp [hji] at hj
  · rw [Finset.sum_eq_single i]
    · unfold singleRayVec
      simp only [↓reduceIte]
      have hmi_ne : (m i : ℚ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hm_pos i)).ne'
      exact div_self hmi_ne
    · intro j _ hji
      unfold singleRayVec
      simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma singleRayVec_galois {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (σ : Gal(E/K)) (i : R) :
    (fun j => singleRayVec i (m i) (fan.rayAct σ⁻¹ j)) =
      singleRayVec (fan.rayAct σ i) (m (fan.rayAct σ i)) := by
  funext j
  unfold singleRayVec
  rw [hm_gal σ i]
  have hiff : fan.rayAct σ⁻¹ j = i ↔ j = fan.rayAct σ i := by
    constructor
    · intro h
      rw [← h]
      change j = (fan.rayAct σ * fan.rayAct σ⁻¹) j
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    · intro h
      rw [h]
      change (fan.rayAct σ⁻¹ * fan.rayAct σ) i = i
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
  by_cases h : j = fan.rayAct σ i
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]

@[instance_reducible]
private def weightOneMulAction {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult) :
    MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) where
  smul σ x :=
    ⟨fun i => x.1 (fan.rayAct σ⁻¹ i),
      (mem_weightOneVecs_iff fan hm_pos M_mult _).mpr
        (isWeightOneRayVec_galois fan hm_gal hM σ
          ((mem_weightOneVecs_iff fan hm_pos M_mult x.1).mp x.2))⟩
  one_smul x := by
    apply Subtype.ext
    funext i
    change x.1 (fan.rayAct (1 : Gal(E/K))⁻¹ i) = x.1 i
    rw [inv_one, map_one]
    rfl
  mul_smul σ₁ σ₂ x := by
    apply Subtype.ext
    funext i
    change x.1 (fan.rayAct (σ₁ * σ₂)⁻¹ i) = x.1 (fan.rayAct σ₂⁻¹ (fan.rayAct σ₁⁻¹ i))
    rw [mul_inv_rev, map_mul]
    rfl

private def WeightOneOrbit {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult) : Type _ :=
  letI : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
    weightOneMulAction fan hm_pos hm_gal hM
  Quotient (MulAction.orbitRel Gal(E/K) ↥(weightOneVecs fan m M_mult))

private instance instFintypeWeightOneOrbit {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    [Fintype Gal(E/K)]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult) :
    Fintype (WeightOneOrbit fan hm_pos hm_gal hM) := by
  letI : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
    weightOneMulAction fan hm_pos hm_gal hM
  unfold WeightOneOrbit
  have hfin : Finite (Quotient (MulAction.orbitRel Gal(E/K) ↥(weightOneVecs fan m M_mult))) :=
    Finite.of_surjective _ Quotient.mk_surjective
  exact Fintype.ofFinite _

private lemma card_weightOneOrbit {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    [Fintype Gal(E/K)]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult) :
    Fintype.card (WeightOneOrbit fan hm_pos hm_gal hM) =
      rayOrbitCount fan + criticalMultiRayOrbitCount fan m M_mult := by
  let actR : MulAction Gal(E/K) R := fanRayMulAction fan
  let actVec : MulAction Gal(E/K) (R → ℕ) := rayVecMulAction fan
  let actW : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
    weightOneMulAction fan hm_pos hm_gal hM
  let sR : Setoid R := @MulAction.orbitRel Gal(E/K) R _ actR
  let sVec : Setoid (R → ℕ) := @MulAction.orbitRel Gal(E/K) (R → ℕ) _ actVec
  let sW : Setoid ↥(weightOneVecs fan m M_mult) := @MulAction.orbitRel Gal(E/K) _ _ actW
  let RayOrb := Quotient sR
  let CritSet : Set (Quotient sVec) :=
    (@Quotient.mk (R → ℕ) sVec) '' {n : R → ℕ | IsCriticalMultiRayVec fan m M_mult n}
  have hfinRay : Finite RayOrb := Finite.of_surjective _ Quotient.mk_surjective
  have hfinCrit : Finite ↥CritSet := by
    let critFin : Finset (R → ℕ) :=
      (weightOneVecs fan m M_mult).filter fun n => ∀ i : R, n ≠ singleRayVec i (m i)
    have hsub : {n : R → ℕ | IsCriticalMultiRayVec fan m M_mult n} ⊆ (critFin : Set (R → ℕ)) := by
      intro n hn
      dsimp only [critFin]
      rw [Finset.mem_coe, Finset.mem_filter, mem_weightOneVecs_iff fan hm_pos M_mult]
      exact ⟨⟨hn.1, hn.2.1, hn.2.2.1⟩, hn.2.2.2⟩
    exact ((critFin.finite_toSet.subset hsub).image _).to_subtype
  let toSum : RayOrb ⊕ ↥CritSet → WeightOneOrbit fan hm_pos hm_gal hM :=
    Sum.elim
      (fun q => Quotient.liftOn' q
        (fun i => @Quotient.mk _ sW
          ⟨singleRayVec i (m i),
            (mem_weightOneVecs_iff fan hm_pos M_mult _).mpr
              (singleRayVec_isWeightOne fan hm_pos hM i)⟩)
        (fun i₁ i₂ hrel => by
          obtain ⟨σ, rfl⟩ : ∃ σ : Gal(E/K), fan.rayAct σ i₂ = i₁ := hrel
          apply Quotient.sound
          change ∃ τ : Gal(E/K),
            (⟨fun j => singleRayVec i₂ (m i₂) (fan.rayAct τ⁻¹ j), _⟩ :
              ↥(weightOneVecs fan m M_mult)) = ⟨singleRayVec (fan.rayAct σ i₂) (m (fan.rayAct σ i₂)), _⟩
          refine ⟨σ, Subtype.ext ?_⟩
          exact singleRayVec_galois fan hm_gal σ i₂))
      (fun c => by
        let n₀ : R → ℕ := Classical.choose c.2
        have hn₀ : IsCriticalMultiRayVec fan m M_mult n₀ ∧ (@Quotient.mk (R → ℕ) sVec n₀) = c.1 :=
          Classical.choose_spec c.2
        exact @Quotient.mk _ sW
          ⟨n₀, (mem_weightOneVecs_iff fan hm_pos M_mult n₀).mpr ⟨hn₀.1.1, hn₀.1.2.1, hn₀.1.2.2.1⟩⟩)
  have hbij : Function.Bijective toSum := by
    refine ⟨?_, ?_⟩
    · rintro (q₁ | c₁) (q₂ | c₂) heq
      · obtain ⟨i₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨i₂, rfl⟩ := Quotient.exists_rep q₂
        dsimp only [toSum, Sum.elim_inl] at heq
        obtain ⟨σ, hσ⟩ : ∃ σ : Gal(E/K),
            (⟨fun j => singleRayVec i₂ (m i₂) (fan.rayAct σ⁻¹ j), _⟩ :
              ↥(weightOneVecs fan m M_mult)) = ⟨singleRayVec i₁ (m i₁), _⟩ :=
          Quotient.exact heq
        have hval : (fun j => singleRayVec i₂ (m i₂) (fan.rayAct σ⁻¹ j)) =
            singleRayVec i₁ (m i₁) := congrArg Subtype.val hσ
        rw [singleRayVec_galois fan hm_gal σ i₂] at hval
        have heval := congrFun hval i₁
        unfold singleRayVec at heval
        simp only [↓reduceIte] at heval
        have hmi₁_ne : m i₁ ≠ 0 := (lt_of_lt_of_le zero_lt_one (hm_pos i₁)).ne'
        have hi_eq : i₁ = fan.rayAct σ i₂ := by
          by_contra hne
          rw [ite_eq_right hne] at heval
          exact hmi₁_ne heval.symm
        congr 1
        apply Quotient.sound
        exact ⟨σ, hi_eq.symm⟩
      · obtain ⟨i₁, rfl⟩ := Quotient.exists_rep q₁
        dsimp only [toSum, Sum.elim_inl, Sum.elim_inr] at heq
        have hn₂ := Classical.choose_spec c₂.2
        obtain ⟨σ, hσ⟩ : ∃ σ : Gal(E/K),
            (⟨fun j => (Classical.choose c₂.2) (fan.rayAct σ⁻¹ j), _⟩ :
              ↥(weightOneVecs fan m M_mult)) = ⟨singleRayVec i₁ (m i₁), _⟩ :=
          Quotient.exact heq
        have hval : (fun j => (Classical.choose c₂.2) (fan.rayAct σ⁻¹ j)) =
            singleRayVec i₁ (m i₁) := congrArg Subtype.val hσ
        have hval2 : Classical.choose c₂.2 =
            fun k => singleRayVec i₁ (m i₁) (fan.rayAct σ k) := by
          funext k
          have hk := congrFun hval (fan.rayAct σ k)
          have hact : fan.rayAct σ⁻¹ (fan.rayAct σ k) = k := by
            change (fan.rayAct σ⁻¹ * fan.rayAct σ) k = k
            rw [← map_mul, inv_mul_cancel, map_one]; rfl
          rwa [hact] at hk
        have hval3 : (fun k => singleRayVec i₁ (m i₁) (fan.rayAct σ⁻¹⁻¹ k)) =
            singleRayVec (fan.rayAct σ⁻¹ i₁) (m (fan.rayAct σ⁻¹ i₁)) :=
          singleRayVec_galois fan hm_gal σ⁻¹ i₁
        rw [inv_inv] at hval3
        exact (hn₂.1.2.2.2 (fan.rayAct σ⁻¹ i₁) (hval2.trans hval3)).elim
      · obtain ⟨i₂, rfl⟩ := Quotient.exists_rep q₂
        dsimp only [toSum, Sum.elim_inl, Sum.elim_inr] at heq
        have hn₁ := Classical.choose_spec c₁.2
        obtain ⟨σ, hσ⟩ : ∃ σ : Gal(E/K),
            (⟨fun j => (Classical.choose c₁.2) (fan.rayAct σ⁻¹ j), _⟩ :
              ↥(weightOneVecs fan m M_mult)) = ⟨singleRayVec i₂ (m i₂), _⟩ :=
          Quotient.exact heq.symm
        have hval : (fun j => (Classical.choose c₁.2) (fan.rayAct σ⁻¹ j)) =
            singleRayVec i₂ (m i₂) := congrArg Subtype.val hσ
        have hval2 : Classical.choose c₁.2 =
            fun k => singleRayVec i₂ (m i₂) (fan.rayAct σ k) := by
          funext k
          have hk := congrFun hval (fan.rayAct σ k)
          have hact : fan.rayAct σ⁻¹ (fan.rayAct σ k) = k := by
            change (fan.rayAct σ⁻¹ * fan.rayAct σ) k = k
            rw [← map_mul, inv_mul_cancel, map_one]; rfl
          rwa [hact] at hk
        have hval3 : (fun k => singleRayVec i₂ (m i₂) (fan.rayAct σ⁻¹⁻¹ k)) =
            singleRayVec (fan.rayAct σ⁻¹ i₂) (m (fan.rayAct σ⁻¹ i₂)) :=
          singleRayVec_galois fan hm_gal σ⁻¹ i₂
        rw [inv_inv] at hval3
        exact (hn₁.1.2.2.2 (fan.rayAct σ⁻¹ i₂) (hval2.trans hval3)).elim
      · dsimp only [toSum, Sum.elim_inr] at heq
        have hn₁ := Classical.choose_spec c₁.2
        have hn₂ := Classical.choose_spec c₂.2
        obtain ⟨σ, hσ⟩ : ∃ σ : Gal(E/K),
            (⟨fun j => (Classical.choose c₂.2) (fan.rayAct σ⁻¹ j), _⟩ :
              ↥(weightOneVecs fan m M_mult)) = ⟨Classical.choose c₁.2, _⟩ :=
          Quotient.exact heq
        have hval : (fun j => (Classical.choose c₂.2) (fan.rayAct σ⁻¹ j)) =
            Classical.choose c₁.2 := congrArg Subtype.val hσ
        congr 1
        apply Subtype.ext
        rw [← hn₁.2, ← hn₂.2]
        apply Quotient.sound
        exact ⟨σ, hval⟩
    · intro w
      obtain ⟨⟨n, hn⟩, rfl⟩ := Quotient.exists_rep w
      have hw1 := (mem_weightOneVecs_iff fan hm_pos M_mult n).mp hn
      by_cases hsing : ∃ i : R, n = singleRayVec i (m i)
      · obtain ⟨i, rfl⟩ := hsing
        exact ⟨Sum.inl (@Quotient.mk R sR i), rfl⟩
      · push Not at hsing
        have hcrit : IsCriticalMultiRayVec fan m M_mult n := ⟨hw1.1, hw1.2.1, hw1.2.2, hsing⟩
        let q_n := @Quotient.mk (R → ℕ) sVec n
        have hmem_c : q_n ∈ CritSet := ⟨n, hcrit, rfl⟩
        refine ⟨Sum.inr ⟨q_n, hmem_c⟩, ?_⟩
        dsimp only [toSum, Sum.elim_inr]
        have hspec := Classical.choose_spec hmem_c
        obtain ⟨σ, hσ⟩ : ∃ σ : Gal(E/K),
            (fun j => n (fan.rayAct σ⁻¹ j)) = Classical.choose hmem_c :=
          Quotient.exact hspec.2
        apply Quotient.sound
        exact ⟨σ, Subtype.ext hσ⟩
  have hcard_eq : Nat.card (RayOrb ⊕ ↥CritSet) =
      Fintype.card (WeightOneOrbit fan hm_pos hm_gal hM) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective toSum hbij)
  rw [← hcard_eq, Nat.card_sum]
  rfl

private lemma one_le_rayOrbitCount_add_crit {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    [Nonempty R] [Fintype Gal(E/K)]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ)) :
    1 ≤ rayOrbitCount fan + criticalMultiRayOrbitCount fan m M_mult := by
  let sR : Setoid R := @MulAction.orbitRel Gal(E/K) R _ (fanRayMulAction fan)
  have : Finite (Quotient sR) := Finite.of_surjective _ Quotient.mk_surjective
  have : Nonempty (Quotient sR) := ⟨@Quotient.mk R sR (Classical.arbitrary R)⟩
  have hpos : 0 < rayOrbitCount fan := by
    unfold rayOrbitCount
    exact @Nat.card_pos (Quotient sR) _ _
  omega

end CocharRayBijectionAndOrbits

section MackeyCocharacterTransfer

/-! ## 2. Mackey Cocharacter Transfer to `SphericalGrossenchar` -/

open TruthMines.Results.NormFormCampanaManin

private def orbitRep {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) :
    ↥(weightOneVecs fan m M_mult) :=
  Quotient.out O

private def orbitVec {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) : R → ℕ :=
  (orbitRep O).1

private def orbitCochar {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) : M →+ ℤ :=
  cocharOfRayVec fan (orbitVec O)

private def orbitStabSub {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) : Subgroup Gal(E/K) :=
  letI : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
    weightOneMulAction fan hm_pos hm_gal hM
  MulAction.stabilizer Gal(E/K) (orbitRep O)

private lemma mem_orbitStabSub_iff {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (h : Gal(E/K)) :
    h ∈ orbitStabSub O ↔ ∀ i : R, orbitVec O (fan.rayAct h⁻¹ i) = orbitVec O i := by
  constructor
  · intro hh i
    exact congrFun (congrArg Subtype.val hh) i
  · intro hh
    apply Subtype.ext
    funext i
    exact hh i

private lemma orbitCochar_stab {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) {h : Gal(E/K)} (hh : h ∈ orbitStabSub O) (μ : M) :
    orbitCochar O (ρ h μ) = orbitCochar O μ := by
  unfold orbitCochar
  rw [cocharOfRayVec_galois]
  have hh_inv : h⁻¹ ∈ orbitStabSub O := (orbitStabSub O).inv_mem hh
  have hfn : (fun j => orbitVec O (fan.rayAct h j)) = orbitVec O := by
    funext j
    have h1 := (mem_orbitStabSub_iff O h⁻¹).mp hh_inv j
    simpa [inv_inv] using h1
  rw [hfn]

private abbrev orbitFixedField {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) : IntermediateField K E :=
  IntermediateField.fixedField (orbitStabSub O)

private lemma ringHom_comp_orbitFixedField {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) {h : Gal(E/K)} (hh : h ∈ orbitStabSub O) :
    (h : E →+* E).comp (algebraMap (orbitFixedField O) E) =
      algebraMap (orbitFixedField O) E := by
  ext x
  exact x.2 ⟨h, hh⟩

private lemma smul_map_orbitFixedField {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) {h : Gal(E/K)} (hh : h ∈ orbitStabSub O)
    (α : Idele (orbitFixedField O)) :
    h • Idele.map (algebraMap (orbitFixedField O) E) α =
      Idele.map (algebraMap (orbitFixedField O) E) α := by
  rw [Idele.smul_def, ← MonoidHom.comp_apply, ← Idele.map_comp,
    ringHom_comp_orbitFixedField O hh]

private def orbitCosetExp {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM)
    (q : Gal(E/K) ⧸ orbitStabSub O) : M →+ ℤ where
  toFun μ :=
    Quotient.liftOn' q (fun r => orbitCochar O (ρ r⁻¹ μ)) fun a b hab => by
      have hmem : a⁻¹ * b ∈ orbitStabSub O := QuotientGroup.leftRel_apply.mp hab
      have hrel : ρ a⁻¹ μ = ρ (a⁻¹ * b) (ρ b⁻¹ μ) := by
        have hgrp : (a⁻¹ * b) * b⁻¹ = a⁻¹ := by group
        change ρ a⁻¹ μ = (ρ (a⁻¹ * b) * ρ b⁻¹) μ
        rw [← map_mul, hgrp]
      rw [hrel, orbitCochar_stab O hmem]
  map_zero' := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    change orbitCochar O (ρ r⁻¹ 0) = 0
    simp
  map_add' μ₁ μ₂ := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    change orbitCochar O (ρ r⁻¹ (μ₁ + μ₂)) =
      orbitCochar O (ρ r⁻¹ μ₁) + orbitCochar O (ρ r⁻¹ μ₂)
    simp

private lemma orbitCosetExp_mk {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (r : Gal(E/K)) (μ : M) :
    orbitCosetExp O (r : Gal(E/K) ⧸ orbitStabSub O) μ = orbitCochar O (ρ r⁻¹ μ) :=
  rfl

private lemma orbitCosetExp_smul {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM)
    (σ : Gal(E/K)) (q : Gal(E/K) ⧸ orbitStabSub O) (μ : M) :
    orbitCosetExp O (σ • q) (ρ σ μ) = orbitCosetExp O q μ := by
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  change orbitCosetExp O ((σ * r : Gal(E/K)) : Gal(E/K) ⧸ orbitStabSub O) (ρ σ μ) =
    orbitCosetExp O (r : Gal(E/K) ⧸ orbitStabSub O) μ
  rw [orbitCosetExp_mk, orbitCosetExp_mk]
  have hrel : ρ (σ * r)⁻¹ (ρ σ μ) = ρ r⁻¹ μ := by
    change (ρ (σ * r)⁻¹ * ρ σ) μ = ρ r⁻¹ μ
    rw [← map_mul]
    have hgrp : (σ * r)⁻¹ * σ = r⁻¹ := by group
    rw [hgrp]
  rw [hrel]

private def orbitCosetIdele {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM)
    (q : Gal(E/K) ⧸ orbitStabSub O) (μ : M) :
    Idele (orbitFixedField O) →* Idele E where
  toFun α :=
    Quotient.liftOn' q
      (fun r => (r • Idele.map (algebraMap (orbitFixedField O) E) α) ^ (orbitCosetExp O q μ))
      fun a b hab => by
        have hmem : a⁻¹ * b ∈ orbitStabSub O := QuotientGroup.leftRel_apply.mp hab
        have hb : b = a * (a⁻¹ * b) := by group
        have hsmul :
            b • Idele.map (algebraMap (orbitFixedField O) E) α =
              a • Idele.map (algebraMap (orbitFixedField O) E) α := by
          conv_lhs => rw [hb, mul_smul, smul_map_orbitFixedField O hmem]
        rw [hsmul]
  map_one' := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    change (r • Idele.map (algebraMap (orbitFixedField O) E) 1) ^ (orbitCosetExp O _ μ) = 1
    simp
  map_mul' α β := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    change (r • Idele.map (algebraMap (orbitFixedField O) E) (α * β)) ^ (orbitCosetExp O _ μ) =
      ((r • Idele.map _ α) ^ (orbitCosetExp O _ μ)) *
        ((r • Idele.map _ β) ^ (orbitCosetExp O _ μ))
    rw [map_mul, MulDistribMulAction.smul_mul, mul_zpow]

private lemma orbitCosetIdele_mk {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (r : Gal(E/K)) (μ : M)
    (α : Idele (orbitFixedField O)) :
    orbitCosetIdele O (r : Gal(E/K) ⧸ orbitStabSub O) μ α =
      (r • Idele.map (algebraMap (orbitFixedField O) E) α) ^ (orbitCochar O (ρ r⁻¹ μ)) :=
  rfl

private lemma continuous_orbitCosetIdele {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM)
    (q : Gal(E/K) ⧸ orbitStabSub O) (μ : M) :
    Continuous (orbitCosetIdele O q μ) := by
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  have heq : (orbitCosetIdele O (r : Gal(E/K) ⧸ orbitStabSub O) μ :
      Idele (orbitFixedField O) → Idele E) =
      fun α => (r • Idele.map (algebraMap (orbitFixedField O) E) α) ^
        (orbitCochar O (ρ r⁻¹ μ)) := rfl
  rw [heq]
  exact ((continuous_const_smul r).comp (Idele.continuous_map _)).zpow _

private def orbitCharIdele {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (μ : M) :
    Idele (orbitFixedField O) →* Idele E where
  toFun α := ∏ q : Gal(E/K) ⧸ orbitStabSub O, orbitCosetIdele O q μ α
  map_one' := Finset.prod_eq_one fun q _ => map_one (orbitCosetIdele O q μ)
  map_mul' α β := by simp only [map_mul, Finset.prod_mul_distrib]

private lemma orbitCharIdele_add {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (μ₁ μ₂ : M) (α : Idele (orbitFixedField O)) :
    orbitCharIdele O (μ₁ + μ₂) α = orbitCharIdele O μ₁ α * orbitCharIdele O μ₂ α := by
  unfold orbitCharIdele
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  rw [orbitCosetIdele_mk, orbitCosetIdele_mk, orbitCosetIdele_mk,
    map_add, map_add, zpow_add]

private lemma orbitCharIdele_zsmul {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (k : ℤ) (μ : M) (α : Idele (orbitFixedField O)) :
    orbitCharIdele O (k • μ) α = (orbitCharIdele O μ α) ^ k := by
  unfold orbitCharIdele
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  have hzpow : ∀ (t : Finset (Gal(E/K) ⧸ orbitStabSub O))
      (f : Gal(E/K) ⧸ orbitStabSub O → Idele E),
      (∏ q ∈ t, f q) ^ k = ∏ q ∈ t, (f q) ^ k := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, mul_zpow, Finset.prod_insert ha, ih]
  rw [hzpow]
  refine Finset.prod_congr rfl fun q _ => ?_
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [orbitCosetIdele_mk, map_zsmul, zsmul_eq_mul, Int.cast_id]
  rw [mul_comm k _, zpow_mul]

private lemma orbitCharIdele_galois {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (σ : Gal(E/K)) (μ : M)
    (α : Idele (orbitFixedField O)) :
    orbitCharIdele O (ρ σ μ) α = σ • orbitCharIdele O μ α := by
  unfold orbitCharIdele
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [show σ • (∏ q : Gal(E/K) ⧸ orbitStabSub O, orbitCosetIdele O q μ α) =
      ∏ q : Gal(E/K) ⧸ orbitStabSub O, σ • orbitCosetIdele O q μ α from
      map_prod (MulDistribMulAction.toMonoidHom (Idele E) σ) _ _]
  refine (Fintype.prod_equiv (MulAction.toPerm σ)
    (fun q => σ • orbitCosetIdele O q μ α)
    (fun q' => orbitCosetIdele O q' (ρ σ μ) α) fun q => ?_).symm
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  change σ • orbitCosetIdele O (r : Gal(E/K) ⧸ orbitStabSub O) μ α =
    orbitCosetIdele O ((σ * r : Gal(E/K)) : Gal(E/K) ⧸ orbitStabSub O) (ρ σ μ) α
  have hsmul_zpow : ∀ (y : Idele E) (n : ℤ), σ • (y ^ n) = (σ • y) ^ n :=
    map_zpow (MulDistribMulAction.toMonoidHom (Idele E) σ)
  rw [orbitCosetIdele_mk, orbitCosetIdele_mk, hsmul_zpow, mul_smul]
  have hrel : orbitCochar O (ρ (σ * r)⁻¹ (ρ σ μ)) = orbitCochar O (ρ r⁻¹ μ) := by
    have h1 := orbitCosetExp_smul O σ (r : Gal(E/K) ⧸ orbitStabSub O) μ
    exact h1
  rw [hrel]

private lemma adelicCharEval_orbitCharIdele {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (α : Idele (orbitFixedField O)) (μ : M) :
    adelicCharEval fan
      (fun j : ↥(baseCone fan) =>
        orbitCharIdele O (fan.dualChar (baseCone fan) (baseCone_mem fan) j.1) α) μ =
      orbitCharIdele O μ α := by
  have hhom : ∀ s : Finset R, ∀ f : R → M,
      orbitCharIdele O (∑ j ∈ s, f j) α = ∏ j ∈ s, orbitCharIdele O (f j) α := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      unfold orbitCharIdele
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Finset.sum_empty, Finset.prod_empty]
      refine Finset.prod_eq_one fun q _ => ?_
      obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
      rw [orbitCosetIdele_mk]
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, orbitCharIdele_add, Finset.prod_insert ha, ih]
  conv_rhs => rw [fan.smooth_span (baseCone_mem fan) μ]
  rw [hhom, ← Finset.prod_coe_sort (baseCone fan)]
  unfold adelicCharEval
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [orbitCharIdele_zsmul]

private def orbitToAdelic {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) :
    Idele (orbitFixedField O) →* AdelicTorusNormOne fan where
  toFun α :=
    let u_raw : ↥(baseCone fan) → Idele E :=
      fun j => orbitCharIdele O (fan.dualChar (baseCone fan) (baseCone_mem fan) j.1) α
    have heq_gal : ∀ (σ : Gal(E/K)) (μ : M),
        adelicCharEval fan u_raw (ρ σ μ) = σ • adelicCharEval fan u_raw μ := by
      intro σ μ
      rw [adelicCharEval_orbitCharIdele, adelicCharEval_orbitCharIdele]
      exact orbitCharIdele_galois O σ μ α
    ⟨fun j =>
      ⟨u_raw j, by
        have h1 := mem_ideleNormOne_of_adelicEquivariant h_aniso fan u_raw heq_gal
          (fan.dualChar (baseCone fan) (baseCone_mem fan) j.1)
        rwa [adelicCharEval_dualChar] at h1⟩,
      (mem_adelicTorusNormOne_iff fan _).mpr heq_gal⟩
  map_one' := by
    apply Subtype.ext; funext j; apply Subtype.ext
    exact map_one (orbitCharIdele O _)
  map_mul' α β := by
    apply Subtype.ext; funext j; apply Subtype.ext
    exact map_mul (orbitCharIdele O _) α β

private lemma continuous_orbitToAdelic {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) :
    Continuous (orbitToAdelic h_aniso O) := by
  refine Continuous.subtype_mk (continuous_pi fun j => Continuous.subtype_mk ?_ _) _
  exact continuous_finsetProd _ fun q _ => continuous_orbitCosetIdele O q _

private def orbitToSpherical {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) :
    Idele (orbitFixedField O) →* Multiplicative (SphericalToricGroup fan) :=
  (adelicToSpherical fan).comp (orbitToAdelic h_aniso O)

private lemma orbitToAdelic_diag {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (x : (orbitFixedField O)ˣ) :
    ∃ t : TorusPoint K E M ρ,
      orbitToAdelic h_aniso O (Idele.diag x) = torusToAdelic fan (Multiplicative.ofAdd t) := by
  let i_O := algebraMap (orbitFixedField O) E
  let xE : Eˣ := Units.map i_O.toMonoidHom x
  let cosetUnit (q : Gal(E/K) ⧸ orbitStabSub O) (μ : M) : Eˣ :=
    Quotient.liftOn' q
      (fun r => (r • xE) ^ (orbitCosetExp O q μ))
      fun a b hab => by
        have hmem : a⁻¹ * b ∈ orbitStabSub O := QuotientGroup.leftRel_apply.mp hab
        have hb : b = a * (a⁻¹ * b) := by group
        have heq_u : b • xE = a • xE := by
          apply Units.ext
          change b (i_O (x : orbitFixedField O)) = a (i_O (x : orbitFixedField O))
          have hfix : (a⁻¹ * b) (i_O (x : orbitFixedField O)) = i_O (x : orbitFixedField O) :=
            RingHom.congr_fun (ringHom_comp_orbitFixedField O hmem) (x : orbitFixedField O)
          calc
            b (i_O (x : orbitFixedField O)) = (a * (a⁻¹ * b)) (i_O (x : orbitFixedField O)) := by
              rw [← hb]
            _ = a ((a⁻¹ * b) (i_O (x : orbitFixedField O))) := rfl
            _ = a (i_O (x : orbitFixedField O)) := by rw [hfix]
        rw [heq_u]
  have hdiag_coset : ∀ (q : Gal(E/K) ⧸ orbitStabSub O) (μ : M),
      orbitCosetIdele O q μ (Idele.diag x) = Idele.diag (cosetUnit q μ) := by
    intro q μ
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    change _ = Idele.diag ((r • xE) ^ (orbitCochar O (ρ r⁻¹ μ)))
    rw [orbitCosetIdele_mk, Idele.map_diag, Idele.smul_diag, ← map_zpow]
  let tHom : M →+ Additive Eˣ :=
    { toFun := fun μ => Additive.ofMul (∏ q : Gal(E/K) ⧸ orbitStabSub O, cosetUnit q μ)
      map_zero' := by
        change Additive.ofMul (∏ q : Gal(E/K) ⧸ orbitStabSub O, cosetUnit q 0) = 0
        have h1 : (∏ q : Gal(E/K) ⧸ orbitStabSub O, cosetUnit q 0) = 1 := by
          refine Finset.prod_eq_one fun q _ => ?_
          obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
          change (r • xE) ^ (orbitCochar O (ρ r⁻¹ 0)) = 1
          simp
        rw [h1, ofMul_one]
      map_add' := fun μ₁ μ₂ => by
        change Additive.ofMul (∏ q, cosetUnit q (μ₁ + μ₂)) =
          Additive.ofMul (∏ q, cosetUnit q μ₁) + Additive.ofMul (∏ q, cosetUnit q μ₂)
        rw [← ofMul_mul, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun q _ => ?_
        obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
        change (r • xE) ^ (orbitCochar O (ρ r⁻¹ (μ₁ + μ₂))) =
          ((r • xE) ^ (orbitCochar O (ρ r⁻¹ μ₁))) * ((r • xE) ^ (orbitCochar O (ρ r⁻¹ μ₂)))
        rw [map_add, map_add, zpow_add] }
  have hdiag_char : ∀ μ : M,
      orbitCharIdele O μ (Idele.diag x) = Idele.diag (Additive.toMul (tHom μ)) := by
    intro μ
    unfold orbitCharIdele
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, tHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      toMul_ofMul]
    rw [map_prod]
    exact Finset.prod_congr rfl fun q _ => hdiag_coset q μ
  let t : TorusPoint K E M ρ :=
    { toHom := tHom
      galois_equivariant := fun σ μ => by
        have h1 := orbitCharIdele_galois O σ μ (Idele.diag x)
        rw [hdiag_char (ρ σ μ), hdiag_char μ, Idele.smul_diag] at h1
        have h2 : diagNormOne E (Additive.toMul (tHom (ρ σ μ))) =
            diagNormOne E (σ • Additive.toMul (tHom μ)) := Subtype.ext h1
        exact congrArg Units.val (diagNormOne_injective E h2) }
  refine ⟨t, ?_⟩
  apply Subtype.ext; funext j; apply Subtype.ext
  exact hdiag_char (fan.dualChar (baseCone fan) (baseCone_mem fan) j.1)

private lemma orbitToSpherical_diag_mem_lattice {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (x : (orbitFixedField O)ˣ) :
    Multiplicative.toAdd (orbitToSpherical h_aniso O (Idele.diag x)) ∈ sphericalLattice fan := by
  obtain ⟨t, ht⟩ := orbitToAdelic_diag h_aniso O x
  refine ⟨t, ?_⟩
  unfold torusToSpherical orbitToSpherical
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, MonoidHom.comp_apply]
  rw [ht]

private def expOneInfUnit {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F) :
    (Place.inf w).Completionˣ :=
  Units.mk0 (algebraMap ℝ (Place.inf w).Completion (Real.exp 1))
    ((map_ne_zero _).mpr (Real.exp_pos 1).ne')

private lemma norm_expOneInfUnit {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F) :
    ‖((expOneInfUnit w : (Place.inf w).Completionˣ) : (Place.inf w).Completion)‖ = Real.exp 1 := by
  unfold expOneInfUnit
  exact (norm_algebraMap' _ _).trans (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)])

private def orbitUnitArchVec {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (w : InfinitePlace (orbitFixedField O)) :
    ArchToricSpace fan :=
  adelicToArch fan (orbitToAdelic h_aniso O (Idele.single (.inf w) (expOneInfUnit w)))

private lemma orbitToSpherical_single_inf {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (w : InfinitePlace (orbitFixedField O))
    (z : (Place.inf w).Completionˣ) :
    Multiplicative.toAdd (orbitToSpherical h_aniso O (Idele.single (.inf w) z)) =
      (Real.log ‖(z : (Place.inf w).Completion)‖ • orbitUnitArchVec h_aniso O w, 0) := by
  let F_O := orbitFixedField O
  let i_O := algebraMap F_O E
  apply Prod.ext
  · funext v
    apply Subtype.ext
    funext i
    let w_v := chosenInfAbove K E v
    let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
    change -((Place.inf v).deg : ℝ) *
        Real.log ‖(orbitCharIdele O μ_i (Idele.single (.inf w) z) (.inf w_v) :
          (Place.inf w_v).Completion)‖ =
      Real.log ‖(z : (Place.inf w).Completion)‖ *
        (-((Place.inf v).deg : ℝ) *
          Real.log ‖(orbitCharIdele O μ_i (Idele.single (.inf w) (expOneInfUnit w)) (.inf w_v) :
            (Place.inf w_v).Completion)‖)
    have hlog_char : ∀ y : (Place.inf w).Completionˣ,
        Real.log ‖(orbitCharIdele O μ_i (Idele.single (.inf w) y) (.inf w_v) :
          (Place.inf w_v).Completion)‖ =
        ∑ q : Gal(E/K) ⧸ orbitStabSub O,
          Real.log ‖(orbitCosetIdele O q μ_i (Idele.single (.inf w) y) (.inf w_v) :
            (Place.inf w_v).Completion)‖ := by
      intro y
      unfold orbitCharIdele
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Idele.prod_apply, Units.coe_prod, norm_prod,
        Real.log_prod fun q _ =>
          norm_ne_zero_iff.mpr ((orbitCosetIdele O q μ_i (Idele.single (.inf w) y)) (.inf w_v)).ne_zero]
    rw [hlog_char z, hlog_char (expOneInfUnit w), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    have hcos_norm : ∀ y : (Place.inf w).Completionˣ,
        Real.log ‖(orbitCosetIdele O (r : Gal(E/K) ⧸ orbitStabSub O) μ_i
          (Idele.single (.inf w) y) (.inf w_v) : (Place.inf w_v).Completion)‖ =
        (orbitCochar O (ρ r⁻¹ μ_i) : ℝ) *
          if ((Place.inf w_v).comap (r : E →+* E)).comap i_O = Place.inf w then
            Real.log ‖(y : (Place.inf w).Completion)‖
          else 0 := by
      intro y
      rw [orbitCosetIdele_mk, Idele.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, Real.log_zpow]
      congr 1
      rw [Idele.smul_def, Idele.map_apply, Idele.map_apply]
      by_cases hp : ((Place.inf w_v).comap (r : E →+* E)).comap i_O = Place.inf w
      · rw [ite_eq_left hp, Place.norm_mapUnits, Place.norm_mapUnits, hp, Idele.single_same]
      · rw [ite_eq_right hp, Idele.single_ne hp, map_one, map_one, Units.val_one, norm_one,
          Real.log_one]
    rw [hcos_norm z, hcos_norm (expOneInfUnit w), norm_expOneInfUnit, Real.log_exp]
    split_ifs <;> ring
  · refine DFinsupp.ext fun v => ?_
    change (adelicToDisc fan (orbitToAdelic h_aniso O (Idele.single (.inf w) z))) v =
      (0 : DiscToricSpace fan) v
    rw [adelicToDisc_apply, DFinsupp.zero_apply]
    apply Subtype.ext; funext i
    let w_v := chosenFinAbove K E v
    let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
    change w_v.ord (orbitCharIdele O μ_i (Idele.single (.inf w) z) (.fin w_v)) = 0
    unfold orbitCharIdele
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Idele.prod_apply]
    change (w_v.ordHom (∏ q : Gal(E/K) ⧸ orbitStabSub O,
      orbitCosetIdele O q μ_i (Idele.single (.inf w) z) (.fin w_v))).toAdd = 0
    rw [map_prod]
    change ∑ q : Gal(E/K) ⧸ orbitStabSub O,
      w_v.ord (orbitCosetIdele O q μ_i (Idele.single (.inf w) z) (.fin w_v)) = 0
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    have hord_zpow : ∀ (x : (Place.fin w_v).Completionˣ) (k : ℤ),
        w_v.ord (x ^ k) = k * w_v.ord x := by
      intro x k
      rw [w_v.ord_eq_iff, Units.val_zpow_eq_zpow_val, norm_zpow, w_v.norm_eq, ← zpow_mul]
      congr 1; ring
    rw [orbitCosetIdele_mk, Idele.zpow_apply, hord_zpow, Idele.smul_def, Idele.map_apply,
      Idele.map_apply]
    have hne : ((Place.fin w_v).comap (r : E →+* E)).comap i_O ≠ Place.inf w := by
      intro heq
      have hfin : (((Place.fin w_v).comap (r : E →+* E)).comap i_O).IsInf := by
        rw [heq]; exact Place.isInf_inf w
      rw [Place.isInf_comap, Place.isInf_comap] at hfin
      exact Place.not_isInf_fin w_v hfin
    rw [Idele.single_ne hne, map_one, map_one, FinPlace.ord_one, mul_zero]

private lemma sum_orbitUnitArchVec_eq_zero {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) :
    ∑ w : InfinitePlace (orbitFixedField O), orbitUnitArchVec h_aniso O w = 0 := by
  let F_O := orbitFixedField O
  let i_O := algebraMap F_O E
  let α_all : Idele F_O :=
    ∏ w : InfinitePlace F_O, Idele.single (.inf w) (expOneInfUnit w)
  have hhom_sum : ∀ s : Finset (InfinitePlace F_O),
      (∑ w ∈ s, orbitUnitArchVec h_aniso O w) =
        adelicToArch fan (orbitToAdelic h_aniso O
          (∏ w ∈ s, Idele.single (.inf w) (expOneInfUnit w))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [adelicToArch_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, map_mul, adelicToArch_mul, ih]
      rfl
  rw [hhom_sum]
  funext v; apply Subtype.ext; funext i
  let w_v := chosenInfAbove K E v
  let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
  change -((Place.inf v).deg : ℝ) *
      Real.log ‖(orbitCharIdele O μ_i α_all (.inf w_v) : (Place.inf w_v).Completion)‖ = 0
  have hnorm_map : ∀ r : Gal(E/K),
      ‖((r • Idele.map i_O α_all) (.inf w_v) : (Place.inf w_v).Completion)‖ = Real.exp 1 := by
    intro r
    dsimp only [α_all]
    rw [map_prod,
      show r • (∏ w : InfinitePlace F_O, Idele.map i_O (Idele.single (.inf w) (expOneInfUnit w))) =
        ∏ w : InfinitePlace F_O, r • Idele.map i_O (Idele.single (.inf w) (expOneInfUnit w)) from
        map_prod (MulDistribMulAction.toMonoidHom (Idele E) r) _ _,
      Idele.prod_apply, Units.coe_prod, norm_prod]
    let w₀ : InfinitePlace F_O := (r⁻¹ • w_v).comap i_O
    rw [Finset.prod_eq_single w₀]
    · rw [Idele.smul_def, Idele.map_apply, Place.norm_mapUnits, Idele.map_apply, Place.norm_mapUnits]
      have hp : ((Place.inf w_v).comap (r : E →+* E)).comap i_O = Place.inf w₀ := by
        dsimp only [w₀]
        have h1 : (Place.inf w_v).comap (r : E →+* E) = Place.inf (r⁻¹ • w_v) := by
          have h2 := Place.comap_smul_self r (Place.inf (r⁻¹ • w_v))
          rw [← Place.smul_inf, smul_inv_smul] at h2
          rw [← Place.smul_inf]; exact h2
        rw [h1, Place.comap_inf]
      rw [hp, Idele.single_same, norm_expOneInfUnit]
    · intro w _ hw_ne
      rw [Idele.smul_def, Idele.map_apply, Place.norm_mapUnits, Idele.map_apply, Place.norm_mapUnits]
      have hp : ((Place.inf w_v).comap (r : E →+* E)).comap i_O ≠ Place.inf w := by
        intro heq
        have h1 : (Place.inf w_v).comap (r : E →+* E) = Place.inf (r⁻¹ • w_v) := by
          have h2 := Place.comap_smul_self r (Place.inf (r⁻¹ • w_v))
          rw [← Place.smul_inf, smul_inv_smul] at h2
          rw [← Place.smul_inf]; exact h2
        rw [h1, Place.comap_inf] at heq
        exact hw_ne (Place.inf.inj heq).symm
      rw [Idele.single_ne hp, Units.val_one, norm_one]
    · intro h; exact (h (Finset.mem_univ w₀)).elim
  unfold orbitCharIdele
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Idele.prod_apply, Units.coe_prod, norm_prod,
    Real.log_prod fun q _ =>
      norm_ne_zero_iff.mpr ((orbitCosetIdele O q μ_i α_all) (.inf w_v)).ne_zero]
  have hsum_coset :
      (∑ q : Gal(E/K) ⧸ orbitStabSub O,
        Real.log ‖(orbitCosetIdele O q μ_i α_all (.inf w_v) : (Place.inf w_v).Completion)‖) =
      ((∑ q : Gal(E/K) ⧸ orbitStabSub O, orbitCosetExp O q μ_i : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    rw [orbitCosetIdele_mk, orbitCosetExp_mk, Idele.zpow_apply, Units.val_zpow_eq_zpow_val,
      norm_zpow, Real.log_zpow, hnorm_map r, Real.log_exp, mul_one]
  rw [hsum_coset]
  have hsum_zero : (∑ q : Gal(E/K) ⧸ orbitStabSub O, orbitCosetExp O q μ_i) = 0 := by
    let H := orbitStabSub O
    have hcard_pos : 0 < Fintype.card H := Fintype.card_pos
    have hmul : (Fintype.card H : ℤ) *
        (∑ q : Gal(E/K) ⧸ H, orbitCosetExp O q μ_i) =
        ∑ r : Gal(E/K), orbitCochar O (ρ r⁻¹ μ_i) := by
      let fib : (Σ q : Gal(E/K) ⧸ H, {r : Gal(E/K) // (r : Gal(E/K) ⧸ H) = q}) ≃ Gal(E/K) :=
        { toFun := fun p => p.2.1
          invFun := fun r => ⟨(r : Gal(E/K) ⧸ H), ⟨r, rfl⟩⟩
          left_inv := fun ⟨_, ⟨_, hr⟩⟩ => by subst hr; rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv fib
        (fun p => orbitCochar O (ρ p.2.1⁻¹ μ_i))
        (fun r => orbitCochar O (ρ r⁻¹ μ_i)) (fun _ => rfl)]
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hterm : ∀ r : {r : Gal(E/K) // (r : Gal(E/K) ⧸ H) = q},
          orbitCochar O (ρ r.1⁻¹ μ_i) = orbitCosetExp O q μ_i := by
        rintro ⟨r, rfl⟩
        rfl
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      obtain ⟨r₀, rfl⟩ := QuotientGroup.mk_surjective q
      let eH : H ≃ {r : Gal(E/K) // (r : Gal(E/K) ⧸ H) = (r₀ : Gal(E/K) ⧸ H)} :=
        { toFun := fun h => ⟨r₀ * h.1, QuotientGroup.eq.mpr (by
            have : (r₀ * h.1)⁻¹ * r₀ = h.1⁻¹ := by group
            rw [this]; exact H.inv_mem h.2)⟩
          invFun := fun r => ⟨r₀⁻¹ * r.1, by
            have hq := QuotientGroup.eq.mp r.2
            have : r₀⁻¹ * r.1 = (r.1⁻¹ * r₀)⁻¹ := by group
            rw [this]; exact H.inv_mem hq⟩
          left_inv := fun h => Subtype.ext (by group)
          right_inv := fun r => Subtype.ext (by dsimp only; group) }
      exact_mod_cast Fintype.card_congr eH
    have hrhs0 : (∑ r : Gal(E/K), orbitCochar O (ρ r⁻¹ μ_i)) = 0 := by
      rw [← map_sum]
      have hinv_sum : (∑ r : Gal(E/K), ρ r⁻¹ μ_i) = ∑ g : Gal(E/K), ρ g μ_i :=
        Fintype.sum_equiv (Equiv.inv (Gal(E/K))) _ _ fun _ => rfl
      rw [hinv_sum, sum_galois_char_eq_zero h_aniso μ_i, map_zero]
    rw [hrhs0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hcard_pos.ne')
  rw [hsum_zero, Int.cast_zero, mul_zero]

private def orbitPullbackChar {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (χ : SphericalToricChar fan) :
    SphericalGrossenchar (orbitFixedField O) where
  toHom := (AddChar.toMonoidHom (sphericalAddChar (-χ))).comp (orbitToSpherical h_aniso O)
  continuous_toHom :=
    (continuous_sphericalAddChar (-χ)).comp
      ((continuous_adelicToSpherical fan).comp (continuous_orbitToAdelic h_aniso O))
  norm_eq_one α := norm_sphericalAddChar (-χ) _
  map_diag x :=
    sphericalAddChar_lattice (-χ) ⟨_, orbitToSpherical_diag_mem_lattice h_aniso O x⟩
  archFreq w :=
    -(2 * Real.pi / ((Place.inf w).deg : ℝ)) * χ.lin (orbitUnitArchVec h_aniso O w)
  sum_deg_archFreq := by
    have h1 :
        (∑ w : InfinitePlace (orbitFixedField O),
          ((Place.inf w).deg : ℝ) *
            (-(2 * Real.pi / ((Place.inf w).deg : ℝ)) *
              χ.lin (orbitUnitArchVec h_aniso O w))) =
        -(2 * Real.pi) *
          ∑ w : InfinitePlace (orbitFixedField O), χ.lin (orbitUnitArchVec h_aniso O w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hd_ne : ((Place.inf w).deg : ℝ) ≠ 0 := by exact_mod_cast (Place.inf w).deg_pos.ne'
      field_simp [hd_ne]
    rw [h1, ← map_sum, sum_orbitUnitArchVec_eq_zero h_aniso O, map_zero, mul_zero]
  apply_single_inf w z := by
    change sphericalAddChar (-χ)
      (Multiplicative.toAdd (orbitToSpherical h_aniso O (Idele.single (.inf w) z))) = _
    rw [orbitToSpherical_single_inf]
    have hχ : sphericalAddChar (-χ)
        (Real.log ‖(z : (Place.inf w).Completion)‖ • orbitUnitArchVec h_aniso O w, 0) =
        Complex.exp (-2 * Real.pi * Complex.I *
          (Real.log ‖(z : (Place.inf w).Completion)‖ : ℂ) *
          (χ.lin (orbitUnitArchVec h_aniso O w) : ℂ)) := by
      change (AddCircle.toCircle
        (((-χ).lin (Real.log ‖(z : (Place.inf w).Completion)‖ •
          orbitUnitArchVec h_aniso O w) : AddCircle (1 : ℝ)) + (-χ).discHom 0) : ℂ) = _
      rw [map_zero, add_zero, SphericalToricChar.neg_lin, LinearMap.neg_apply, map_smul,
        smul_eq_mul, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
      congr 1
      push_cast
      ring
    rw [hχ]
    have hmc_pos : 0 < (Place.inf w).moduleCharacter z := (Place.inf w).moduleCharacter_pos z
    have hmc_ne : ((Place.inf w).moduleCharacter z : ℂ) ≠ 0 := by exact_mod_cast hmc_pos.ne'
    have hlog_mc : Real.log ((Place.inf w).moduleCharacter z) =
        ((Place.inf w).deg : ℝ) * Real.log ‖(z : (Place.inf w).Completion)‖ := by
      rw [Place.moduleCharacter_def, Real.log_pow]
    rw [Complex.cpow_def_of_ne_zero hmc_ne, ← Complex.ofReal_log hmc_pos.le, hlog_mc]
    congr 1
    have hd_ne : (((Place.inf w).deg : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Place.inf w).deg_pos.ne'
    push_cast
    field_simp [hd_ne]

private lemma exists_archNorm_orbitPullbackChar_le {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) :
    ∃ C_O : ℝ, 0 ≤ C_O ∧
      ∀ χ : SphericalToricChar fan,
        (orbitPullbackChar h_aniso O χ).archNorm ≤ C_O * archLinNorm fan χ.lin := by
  let F_O := orbitFixedField O
  choose C_w hCw_nn hCw_bd using fun w : InfinitePlace F_O =>
    abs_apply_le_archLinNorm fan (orbitUnitArchVec h_aniso O w)
  let C_O : ℝ := 2 * Real.pi * ∑ w : InfinitePlace F_O, C_w w
  refine ⟨C_O, mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hCw_nn w), fun χ => ?_⟩
  unfold SphericalGrossenchar.archNorm
  refine Finset.sup'_le _ _ fun w _ => ?_
  change |-(2 * Real.pi / ((Place.inf w).deg : ℝ)) * χ.lin (orbitUnitArchVec h_aniso O w)| ≤ _
  have hd_ge1 : (1 : ℝ) ≤ ((Place.inf w).deg : ℝ) := by exact_mod_cast (Place.inf w).deg_pos
  have h2pi_div : 2 * Real.pi / ((Place.inf w).deg : ℝ) ≤ 2 * Real.pi :=
    div_le_self (by positivity) hd_ge1
  rw [abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) (by linarith))]
  have h1 : (2 * Real.pi / ((Place.inf w).deg : ℝ)) * |χ.lin (orbitUnitArchVec h_aniso O w)| ≤
      (2 * Real.pi) * (C_w w * archLinNorm fan χ.lin) :=
    mul_le_mul h2pi_div (hCw_bd w χ.lin) (abs_nonneg _) (by positivity)
  have hcw_le : C_w w ≤ ∑ w' : InfinitePlace F_O, C_w w' :=
    Finset.single_le_sum (fun w' _ => hCw_nn w') (Finset.mem_univ w)
  calc
    (2 * Real.pi / ((Place.inf w).deg : ℝ)) * |χ.lin (orbitUnitArchVec h_aniso O w)|
      ≤ (2 * Real.pi) * (C_w w * archLinNorm fan χ.lin) := h1
    _ ≤ (2 * Real.pi) * ((∑ w' : InfinitePlace F_O, C_w w') * archLinNorm fan χ.lin) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcw_le (archLinNorm_nonneg fan χ.lin))
          (by positivity)
    _ = C_O * archLinNorm fan χ.lin := by dsimp only [C_O]; ring

private def orbitUniformKer {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) :
    Subgroup (Idele (orbitFixedField O)) :=
  (orbitToSpherical h_aniso O).ker

private lemma orbitToSpherical_single_fin_arch_zero {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM)
    (u : FinPlace (orbitFixedField O)) (x : (Place.fin u).Completionˣ) :
    adelicToArch fan (orbitToAdelic h_aniso O (Idele.single (.fin u) x)) = 0 := by
  let F_O := orbitFixedField O
  let i_O := algebraMap F_O E
  funext v; apply Subtype.ext; funext i
  let w_v := chosenInfAbove K E v
  let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
  change -((Place.inf v).deg : ℝ) *
      Real.log ‖(orbitCharIdele O μ_i (Idele.single (.fin u) x) (.inf w_v) :
        (Place.inf w_v).Completion)‖ = 0
  unfold orbitCharIdele
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Idele.prod_apply, Units.coe_prod, norm_prod,
    Real.log_prod fun q _ =>
      norm_ne_zero_iff.mpr ((orbitCosetIdele O q μ_i (Idele.single (.fin u) x)) (.inf w_v)).ne_zero]
  have h0 : (∑ q : Gal(E/K) ⧸ orbitStabSub O,
      Real.log ‖(orbitCosetIdele O q μ_i (Idele.single (.fin u) x) (.inf w_v) :
        (Place.inf w_v).Completion)‖) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    rw [orbitCosetIdele_mk, Idele.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, Real.log_zpow,
      Idele.smul_def, Idele.map_apply, Idele.map_apply]
    have hne : ((Place.inf w_v).comap (r : E →+* E)).comap i_O ≠ Place.fin u := by
      intro heq
      have hinf : (((Place.inf w_v).comap (r : E →+* E)).comap i_O).IsInf := by
        rw [Place.isInf_comap, Place.isInf_comap]; exact Place.isInf_inf w_v
      rw [heq] at hinf
      exact Place.not_isInf_fin u hinf
    rw [Idele.single_ne hne, map_one, map_one, Units.val_one, norm_one, Real.log_one, mul_zero]
  rw [h0, mul_zero]

private lemma isOpen_comap_orbitUniformKer {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (u : FinPlace (orbitFixedField O)) :
    IsOpen (((orbitUniformKer h_aniso O).comap (Idele.single (.fin u))) :
      Set (Place.fin u).Completionˣ) := by
  have heq : (((orbitUniformKer h_aniso O).comap (Idele.single (.fin u))) :
      Set (Place.fin u).Completionˣ) =
      (fun x : (Place.fin u).Completionˣ =>
        adelicToDisc fan (orbitToAdelic h_aniso O (Idele.single (.fin u) x))) ⁻¹'
      ({0} : Set (DiscToricSpace fan)) := by
    ext x
    change orbitToSpherical h_aniso O (Idele.single (.fin u) x) = 1 ↔
      adelicToDisc fan (orbitToAdelic h_aniso O (Idele.single (.fin u) x)) = 0
    have h1 : orbitToSpherical h_aniso O (Idele.single (.fin u) x) =
        Multiplicative.ofAdd
          (adelicToArch fan (orbitToAdelic h_aniso O (Idele.single (.fin u) x)),
           adelicToDisc fan (orbitToAdelic h_aniso O (Idele.single (.fin u) x))) := rfl
    rw [h1, orbitToSpherical_single_fin_arch_zero]
    change Multiplicative.ofAdd ((0 : ArchToricSpace fan),
      adelicToDisc fan (orbitToAdelic h_aniso O (Idele.single (.fin u) x))) =
      Multiplicative.ofAdd (0 : SphericalToricGroup fan) ↔ _
    rw [Equiv.apply_eq_iff_eq, Prod.mk_eq_zero]
    simp
  rw [heq]
  exact (isOpen_discrete ({0} : Set (DiscToricSpace fan))).preimage
    ((continuous_adelicToDisc fan).comp
      ((continuous_orbitToAdelic h_aniso O).comp (Idele.continuous_single (.fin u))))

private lemma subgroup_le_comap_orbitUniformKer {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (u : FinPlace (orbitFixedField O)) :
    (Place.fin u).subgroup ≤
      (orbitUniformKer h_aniso O).comap (Idele.single (.fin u)) := by
  let F_O := orbitFixedField O
  let i_O := algebraMap F_O E
  intro x hx
  have hx_norm : ‖(x : (Place.fin u).Completion)‖ = 1 :=
    ((Place.fin u).mem_subgroup x).mp hx (Place.not_isInf_fin u)
  change orbitToSpherical h_aniso O (Idele.single (.fin u) x) =
    Multiplicative.ofAdd (0 : SphericalToricGroup fan)
  have h1 : orbitToSpherical h_aniso O (Idele.single (.fin u) x) =
      Multiplicative.ofAdd
        (adelicToArch fan (orbitToAdelic h_aniso O (Idele.single (.fin u) x)),
         adelicToDisc fan (orbitToAdelic h_aniso O (Idele.single (.fin u) x))) := rfl
  rw [h1, orbitToSpherical_single_fin_arch_zero, Equiv.apply_eq_iff_eq, Prod.mk_eq_zero]
  refine ⟨rfl, DFinsupp.ext fun v => ?_⟩
  rw [adelicToDisc_apply, DFinsupp.zero_apply]
  apply Subtype.ext; funext i
  let w_v := chosenFinAbove K E v
  let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
  change w_v.ord (orbitCharIdele O μ_i (Idele.single (.fin u) x) (.fin w_v)) = 0
  unfold orbitCharIdele
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Idele.prod_apply]
  change (w_v.ordHom (∏ q : Gal(E/K) ⧸ orbitStabSub O,
    orbitCosetIdele O q μ_i (Idele.single (.fin u) x) (.fin w_v))).toAdd = 0
  rw [map_prod]
  change ∑ q : Gal(E/K) ⧸ orbitStabSub O,
    w_v.ord (orbitCosetIdele O q μ_i (Idele.single (.fin u) x) (.fin w_v)) = 0
  refine Finset.sum_eq_zero fun q _ => ?_
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  have hord_zpow : ∀ (z : (Place.fin w_v).Completionˣ) (k : ℤ),
      w_v.ord (z ^ k) = k * w_v.ord z := by
    intro z k
    rw [w_v.ord_eq_iff, Units.val_zpow_eq_zpow_val, norm_zpow, w_v.norm_eq, ← zpow_mul]
    congr 1; ring
  rw [orbitCosetIdele_mk, Idele.zpow_apply, hord_zpow]
  have hnorm_unit :
      ‖((r • Idele.map i_O (Idele.single (.fin u) x)) (.fin w_v) :
        (Place.fin w_v).Completion)‖ = 1 := by
    rw [Idele.smul_def, Idele.map_apply, Place.norm_mapUnits, Idele.map_apply, Place.norm_mapUnits]
    by_cases hp : ((Place.fin w_v).comap (r : E →+* E)).comap i_O = Place.fin u
    · rw [hp, Idele.single_same]; exact hx_norm
    · rw [Idele.single_ne hp, Units.val_one, norm_one]
  have hord0 : w_v.ord ((r • Idele.map i_O (Idele.single (.fin u) x)) (.fin w_v)) = 0 := by
    rw [w_v.ord_eq_iff, hnorm_unit]
    simp
  rw [hord0, mul_zero]

private lemma orbitUniformKer_le_ker {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (χ : SphericalToricChar fan) :
    orbitUniformKer h_aniso O ≤ (orbitPullbackChar h_aniso O χ).toHom.ker := by
  intro α hα
  change sphericalAddChar (-χ) (Multiplicative.toAdd (orbitToSpherical h_aniso O α)) = 1
  have h1 : orbitToSpherical h_aniso O α = 1 := hα
  rw [h1, toAdd_one, (sphericalAddChar (-χ)).map_zero_eq_one]

private lemma unramified_orbitPullbackChar {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (χ : SphericalToricChar fan)
    (u : FinPlace (orbitFixedField O)) :
    (orbitPullbackChar h_aniso O χ).Unramified u :=
  SphericalGrossenchar.unramified_of_subgroup_le_ker
    (orbitUniformKer_le_ker h_aniso O χ)
    (subgroup_le_comap_orbitUniformKer h_aniso O u)


private lemma place_comap_gal_eq {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (g : Gal(E/K)) (p : Place E) :
    p.comap (g : E →+* E) = g⁻¹ • p := by
  have h := Place.comap_smul_self g (g⁻¹ • p)
  rwa [smul_inv_smul] at h

private lemma finPlace_comap_gal_eq {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (g : Gal(E/K)) (z : FinPlace E) :
    z.comap (g : E →+* E) = g⁻¹ • z := by
  have h := FinPlace.comap_smul_self g (g⁻¹ • z)
  rwa [smul_inv_smul] at h

private lemma restrictScalars_smul_place_eq {K E : Type*} [Field K] [Field E]
    [NumberField E] [Algebra K E] {F : IntermediateField K E}
    (σ : Gal(E/F)) (p : Place E) :
    (σ.restrictScalars K) • p = σ • p :=
  Place.ext fun _ => by
    rw [Place.abv_smul, Place.abv_smul]
    rfl

private def avgRayArchFiber {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) (k : R) :
    ↥(ArchToricFiber fan v) :=
  let w_v := chosenInfAbove K E v
  let D_v := MulAction.stabilizer Gal(E/K) (Place.inf w_v)
  ⟨fun i =>
      ∑ d : D_v,
        (fan.rayGen (fan.rayAct d.1 k)
          (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) : ℝ),
    fun σ hσ μ => by
      have hval : ∀ ν : M,
          cocharRealOfCone fan
            (fun i => ∑ d : D_v,
              (fan.rayGen (fan.rayAct d.1 k)
                (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) : ℝ)) ν =
          ∑ d : D_v, (fan.rayGen (fan.rayAct d.1 k) ν : ℝ) := by
        intro ν
        unfold cocharRealOfCone
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hsp := fan.smooth_span (baseCone_mem fan) ν
        have h1 : fan.rayGen (fan.rayAct d.1 k) ν =
            ∑ i : ↥(baseCone fan),
              (fan.rayGen i.1 ν) *
                fan.rayGen (fan.rayAct d.1 k)
                  (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) := by
          conv_lhs => rw [hsp]
          rw [map_sum, ← Finset.sum_coe_sort (baseCone fan)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
        rw [h1]
        push_cast
        rfl
      rw [hval (ρ σ μ), hval μ]
      let d_σ : D_v := ⟨σ⁻¹, by
        rw [MulAction.mem_stabilizer_iff]
        calc
          σ⁻¹ • Place.inf w_v = σ⁻¹ • (σ • Place.inf w_v) := by rw [hσ]
          _ = Place.inf w_v := inv_smul_smul σ _⟩
      refine Fintype.sum_equiv (Equiv.mulLeft d_σ)
        (fun d : D_v => (fan.rayGen (fan.rayAct d.1 k) (ρ σ μ) : ℝ))
        (fun d' : D_v => (fan.rayGen (fan.rayAct d'.1 k) μ : ℝ)) fun d => ?_
      change (fan.rayGen (fan.rayAct d.1 k) (ρ σ μ) : ℝ) =
        (fan.rayGen (fan.rayAct (σ⁻¹ * d.1) k) μ : ℝ)
      congr 1
      rw [map_mul, Equiv.Perm.mul_apply]
      have heq := fan.rayGen_equivariant σ (fan.rayAct σ⁻¹ (fan.rayAct d.1 k)) μ
      have hact : fan.rayAct σ (fan.rayAct σ⁻¹ (fan.rayAct d.1 k)) = fan.rayAct d.1 k := by
        change (fan.rayAct σ * fan.rayAct σ⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rwa [hact] at heq⟩

private def singleArchSpace {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K)
    (y : ↥(ArchToricFiber fan v)) : ArchToricSpace fan :=
  fun v' => if h : v' = v then h ▸ y else 0

private lemma archSpace_eq_sum_avgRay {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (x : ArchToricSpace fan) :
    x = ∑ v : InfinitePlace K,
      ∑ k : ↥(baseCone fan),
        ((x v).1 k /
          (Fintype.card (MulAction.stabilizer Gal(E/K)
            (Place.inf (chosenInfAbove K E v))) : ℝ)) •
          singleArchSpace fan v (avgRayArchFiber fan v k.1) := by
  funext v₀; apply Subtype.ext; funext j₀
  have hsum_apply :
      (∑ v : InfinitePlace K,
        ∑ k : ↥(baseCone fan),
          ((x v).1 k /
            (Fintype.card (MulAction.stabilizer Gal(E/K)
              (Place.inf (chosenInfAbove K E v))) : ℝ)) •
            singleArchSpace fan v (avgRayArchFiber fan v k.1)) v₀ =
      ∑ k : ↥(baseCone fan),
        ((x v₀).1 k /
          (Fintype.card (MulAction.stabilizer Gal(E/K)
            (Place.inf (chosenInfAbove K E v₀))) : ℝ)) •
          avgRayArchFiber fan v₀ k.1 := by
    have h1 : ∀ (s : Finset (InfinitePlace K)) (f : InfinitePlace K → ArchToricSpace fan),
        (∑ v ∈ s, f v) v₀ = ∑ v ∈ s, f v v₀ := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]
    have h2 : ∀ (t : Finset ↥(baseCone fan)) (g : ↥(baseCone fan) → ArchToricSpace fan),
        (∑ k ∈ t, g k) v₀ = ∑ k ∈ t, g k v₀ := by
      intro t g
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]
    rw [h1, Finset.sum_eq_single v₀]
    · rw [h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply]
      simp [singleArchSpace]
    · intro v _ hne
      rw [h2]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.smul_apply]
      simp [singleArchSpace, hne.symm]
    · intro h; exact (h (Finset.mem_univ v₀)).elim
  rw [hsum_apply]
  let w_v := chosenInfAbove K E v₀
  let D_v := MulAction.stabilizer Gal(E/K) (Place.inf w_v)
  have hcard_pos : (0 : ℝ) < (Fintype.card D_v : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsub_sum : ∀ (t : Finset ↥(baseCone fan))
      (g : ↥(baseCone fan) → ↥(ArchToricFiber fan v₀)),
      ((∑ k ∈ t, g k).1 j₀) = ∑ k ∈ t, (g k).1 j₀ := by
    intro t g
    induction t using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Pi.add_apply, ih]
  rw [hsub_sum]
  change (x v₀).1 j₀ =
    ∑ k : ↥(baseCone fan),
      ((x v₀).1 k / (Fintype.card D_v : ℝ)) *
        ∑ d : D_v,
          (fan.rayGen (fan.rayAct d.1 k.1)
            (fan.dualChar (baseCone fan) (baseCone_mem fan) j₀.1) : ℝ)
  have hswap :
      (∑ k : ↥(baseCone fan),
        ((x v₀).1 k / (Fintype.card D_v : ℝ)) *
          ∑ d : D_v,
            (fan.rayGen (fan.rayAct d.1 k.1)
              (fan.dualChar (baseCone fan) (baseCone_mem fan) j₀.1) : ℝ)) =
      (1 / (Fintype.card D_v : ℝ)) *
        ∑ d : D_v,
          ∑ k : ↥(baseCone fan),
            (x v₀).1 k *
              (fan.rayGen (fan.rayAct d.1 k.1)
                (fan.dualChar (baseCone fan) (baseCone_mem fan) j₀.1) : ℝ) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hswap]
  let μ_j := fan.dualChar (baseCone fan) (baseCone_mem fan) j₀.1
  have hd_term : ∀ d : D_v,
      (∑ k : ↥(baseCone fan),
        (x v₀).1 k * (fan.rayGen (fan.rayAct d.1 k.1) μ_j : ℝ)) = (x v₀).1 j₀ := by
    intro d
    have hd_inv : d.1⁻¹ • Place.inf w_v = Place.inf w_v := by
      calc
        d.1⁻¹ • Place.inf w_v = d.1⁻¹ • (d.1 • Place.inf w_v) := by rw [d.2]
        _ = Place.inf w_v := inv_smul_smul d.1 _
    have hinv_eq := (x v₀).2 d.1⁻¹ hd_inv μ_j
    have hlhs :
        (∑ k : ↥(baseCone fan),
          (x v₀).1 k * (fan.rayGen (fan.rayAct d.1 k.1) μ_j : ℝ)) =
        cocharRealOfCone fan (x v₀).1 (ρ d.1⁻¹ μ_j) := by
      unfold cocharRealOfCone
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq := fan.rayGen_equivariant d.1⁻¹ (fan.rayAct d.1 k.1) μ_j
      have hact : fan.rayAct d.1⁻¹ (fan.rayAct d.1 k.1) = k.1 := by
        change (fan.rayAct d.1⁻¹ * fan.rayAct d.1) k.1 = k.1
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hact] at heq
      rw [heq, mul_comm]
    rw [hlhs, hinv_eq]
    unfold cocharRealOfCone
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, μ_j]
    rw [Finset.sum_eq_single j₀]
    · rw [fan.smooth_dual_pairing (baseCone_mem fan) j₀.2 j₀.2, ite_eq_left rfl, Int.cast_one, one_mul]
    · intro k _ hne
      have hne_val : j₀.1 ≠ k.1 := fun h => hne (Subtype.ext h).symm
      rw [fan.smooth_dual_pairing (baseCone_mem fan) j₀.2 k.2, ite_eq_right hne_val,
        Int.cast_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  rw [Finset.sum_congr rfl fun d _ => hd_term d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_pos.ne']

private lemma lin_eq_zero_of_all_orbitPullbackChar_eq_one
    {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    {χ : SphericalToricChar fan}
    (hall : ∀ O : WeightOneOrbit fan hm_pos hm_gal hM, orbitPullbackChar h_aniso O χ = 1) :
    χ.lin = 0 := by
  have hunit0 : ∀ (O : WeightOneOrbit fan hm_pos hm_gal hM)
      (w : InfinitePlace (orbitFixedField O)),
      χ.lin (orbitUnitArchVec h_aniso O w) = 0 := by
    intro O w
    have h1 : (orbitPullbackChar h_aniso O χ).archFreq w =
        (1 : SphericalGrossenchar (orbitFixedField O)).archFreq w := by
      rw [hall O]
    have h0 : (1 : SphericalGrossenchar (orbitFixedField O)).archFreq w = 0 := rfl
    rw [h0] at h1
    change -(2 * Real.pi / ((Place.inf w).deg : ℝ)) * χ.lin (orbitUnitArchVec h_aniso O w) = 0 at h1
    have hd_pos : (0 : ℝ) < ((Place.inf w).deg : ℝ) := by exact_mod_cast (Place.inf w).deg_pos
    have hne : -(2 * Real.pi / ((Place.inf w).deg : ℝ)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (by positivity) hd_pos.ne')
    exact (mul_eq_zero.mp h1).resolve_left hne
  have havg0 : ∀ (v : InfinitePlace K) (k : R),
      χ.lin (singleArchSpace fan v (avgRayArchFiber fan v k)) = 0 := by
    intro v k
    let actW : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
      weightOneMulAction fan hm_pos hm_gal hM
    let sW : Setoid ↥(weightOneVecs fan m M_mult) := @MulAction.orbitRel Gal(E/K) _ _ actW
    let n_k : ↥(weightOneVecs fan m M_mult) :=
      ⟨singleRayVec k (m k),
        (mem_weightOneVecs_iff fan hm_pos M_mult _).mpr (singleRayVec_isWeightOne fan hm_pos hM k)⟩
    let O : WeightOneOrbit fan hm_pos hm_gal hM := @Quotient.mk _ sW n_k
    have hout : @Quotient.mk _ sW (orbitRep O) = O := Quotient.out_eq O
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Gal(E/K),
        (⟨fun j => orbitVec O (fan.rayAct σ₀⁻¹ j), _⟩ :
          ↥(weightOneVecs fan m M_mult)) = n_k :=
      Quotient.exact hout.symm
    have hvec_σ₀ : (fun j => orbitVec O (fan.rayAct σ₀⁻¹ j)) = singleRayVec k (m k) :=
      congrArg Subtype.val hσ₀
    let F_O := orbitFixedField O
    let i_O := algebraMap F_O E
    let H := orbitStabSub O
    let w_v := chosenInfAbove K E v
    let D_v := MulAction.stabilizer Gal(E/K) (Place.inf w_v)
    let w₀ : InfinitePlace F_O := (σ₀⁻¹ • w_v).comap i_O
    let S_ker : Finset D_v :=
      Finset.univ.filter fun d : D_v =>
        ((d.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H) = (σ₀ : Gal(E/K) ⧸ H)
    have h1_mem_ker : (1 : D_v) ∈ S_ker := by
      simp [S_ker]
    have hker_pos : (0 : ℝ) < (S_ker.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, h1_mem_ker⟩)
    have hrel_vec :
        (S_ker.card : ℝ) • orbitUnitArchVec h_aniso O w₀ =
          (-(((Place.inf v).deg : ℝ) * (m k : ℝ))) •
            singleArchSpace fan v (avgRayArchFiber fan v k) := by
      funext v'; apply Subtype.ext; funext i
      let w_v' := chosenInfAbove K E v'
      let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
      rw [Pi.smul_apply, Pi.smul_apply, SetLike.val_smul, SetLike.val_smul,
        Pi.smul_apply, Pi.smul_apply]
      by_cases hv' : v' = v
      · subst hv'
        simp only [singleArchSpace, ↓reduceDIte]
        change (S_ker.card : ℝ) *
            (-((Place.inf v').deg : ℝ) *
              Real.log ‖(orbitCharIdele O μ_i
                (Idele.single (.inf w₀) (expOneInfUnit w₀)) (.inf w_v) :
                (Place.inf w_v).Completion)‖) =
          (-(((Place.inf v').deg : ℝ) * (m k : ℝ))) *
            ∑ d : D_v, (fan.rayGen (fan.rayAct d.1 k) μ_i : ℝ)
        unfold orbitCharIdele
        dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
        rw [Idele.prod_apply, Units.coe_prod, norm_prod,
          Real.log_prod fun q _ =>
            norm_ne_zero_iff.mpr
              ((orbitCosetIdele O q μ_i (Idele.single (.inf w₀) (expOneInfUnit w₀)))
                (.inf w_v)).ne_zero]
        let hitSet : Finset (Gal(E/K) ⧸ H) :=
          Finset.univ.image fun d : D_v => ((d.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H)
        have hcoset_val : ∀ q : Gal(E/K) ⧸ H,
            Real.log ‖(orbitCosetIdele O q μ_i
              (Idele.single (.inf w₀) (expOneInfUnit w₀)) (.inf w_v) :
              (Place.inf w_v).Completion)‖ =
            if q ∈ hitSet then (orbitCosetExp O q μ_i : ℝ) else 0 := by
          intro q
          obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
          rw [orbitCosetIdele_mk, orbitCosetExp_mk, Idele.zpow_apply, Units.val_zpow_eq_zpow_val,
            norm_zpow, Real.log_zpow, Idele.smul_def, Idele.map_apply, Place.norm_mapUnits,
            Idele.map_apply, Place.norm_mapUnits]
          have hiff : ((Place.inf w_v).comap (r : E →+* E)).comap i_O = Place.inf w₀ ↔
              (r : Gal(E/K) ⧸ H) ∈ hitSet := by
            constructor
            · intro hp
              have h1 : (Place.inf (r⁻¹ • w_v)).comap i_O =
                  (Place.inf (σ₀⁻¹ • w_v)).comap i_O := by
                have ha : (Place.inf w_v).comap (r : E →+* E) = Place.inf (r⁻¹ • w_v) := by
                  rw [place_comap_gal_eq, Place.smul_inf]
                rw [← ha, hp]
                dsimp only [w₀]
                rw [Place.comap_inf]
              obtain ⟨τ, hτ⟩ := Place.exists_smul (K := F_O) (L := E) h1
              have hfix : F_O.fixingSubgroup = H :=
                IntermediateField.fixingSubgroup_fixedField H
              let h : Gal(E/K) := τ.restrictScalars K
              have hh : h ∈ H := by rw [← hfix]; intro x; exact τ.commutes x
              have hsmul : h • Place.inf (r⁻¹ • w_v) = Place.inf (σ₀⁻¹ • w_v) := by
                have hp2 := restrictScalars_smul_place_eq (K := K) τ
                  (Place.inf (r⁻¹ • w_v))
                rwa [hτ] at hp2
              have hd_mem : r * h⁻¹ * σ₀⁻¹ ∈ D_v := by
                rw [MulAction.mem_stabilizer_iff]
                calc
                  (r * h⁻¹ * σ₀⁻¹) • Place.inf w_v
                    = r • (h⁻¹ • (Place.inf (σ₀⁻¹ • w_v))) := by
                        rw [← Place.smul_inf, mul_assoc, mul_smul, mul_smul]
                  _ = r • (Place.inf (r⁻¹ • w_v)) := by
                        rw [← hsmul, inv_smul_smul]
                  _ = Place.inf w_v := by
                        rw [← Place.smul_inf, smul_inv_smul]
              refine Finset.mem_image.mpr ⟨⟨r * h⁻¹ * σ₀⁻¹, hd_mem⟩, Finset.mem_univ _, ?_⟩
              have hgrp : (r * h⁻¹ * σ₀⁻¹) * σ₀ = r * h⁻¹ := by group
              dsimp only
              rw [hgrp]
              apply QuotientGroup.eq.mpr
              have : (r * h⁻¹)⁻¹ * r = h := by group
              rw [this]; exact hh
            · intro hmem
              obtain ⟨d, _, hd_eq⟩ := Finset.mem_image.mp hmem
              have hrel := QuotientGroup.eq.mp hd_eq
              let h : Gal(E/K) := (d.1 * σ₀)⁻¹ * r
              have hh : h ∈ H := hrel
              have hr_eq : r = d.1 * σ₀ * h := by dsimp only [h]; group
              have hcomp : (h : E →+* E).comp i_O = i_O :=
                ringHom_comp_orbitFixedField O hh
              rw [place_comap_gal_eq, hr_eq]
              have hinv_r : (d.1 * σ₀ * h)⁻¹ • Place.inf w_v =
                  h⁻¹ • (Place.inf (σ₀⁻¹ • w_v)) := by
                have hgrp : (d.1 * σ₀ * h)⁻¹ = h⁻¹ * σ₀⁻¹ * d.1⁻¹ := by group
                have hd_inv : d.1⁻¹ • Place.inf w_v = Place.inf w_v := by
                  calc
                    d.1⁻¹ • Place.inf w_v = d.1⁻¹ • (d.1 • Place.inf w_v) := by rw [d.2]
                    _ = Place.inf w_v := inv_smul_smul d.1 _
                rw [hgrp, mul_assoc, mul_smul, mul_smul, hd_inv, Place.smul_inf]
              rw [hinv_r, ← place_comap_gal_eq h, ← Place.comap_comp, hcomp]
              dsimp only [w₀]
              rw [Place.comap_inf]
          by_cases hmem : (r : Gal(E/K) ⧸ H) ∈ hitSet
          · rw [ite_eq_left hmem, hiff.mpr hmem, Idele.single_same, norm_expOneInfUnit,
              Real.log_exp, mul_one]
          · rw [ite_eq_right hmem, Idele.single_ne (mt hiff.mp hmem), Units.val_one, norm_one,
              Real.log_one, mul_zero]
        simp_rw [hcoset_val]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hfib_sum :
            (∑ d : D_v, (orbitCosetExp O ((d.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H) μ_i : ℝ)) =
              (S_ker.card : ℝ) * ∑ q ∈ hitSet, (orbitCosetExp O q μ_i : ℝ) := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun d : D_v => ((d.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H))
            (fun d _ =>
              Finset.mem_image_of_mem
                (fun d' : D_v => ((d'.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H))
                (Finset.mem_univ d))]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          obtain ⟨d₀, _, rfl⟩ := Finset.mem_image.mp hq
          have hconst : ∀ d ∈ Finset.univ.filter
              (fun d : D_v => ((d.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H) =
                ((d₀.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H)),
              (orbitCosetExp O ((d.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H) μ_i : ℝ) =
              (orbitCosetExp O ((d₀.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H) μ_i : ℝ) := by
            intro d hd
            rw [(Finset.mem_filter.mp hd).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard_fib :
              (Finset.univ.filter (fun d : D_v =>
                ((d.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H) =
                  ((d₀.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H))).card = S_ker.card := by
            refine Finset.card_bij (fun d _ => d₀⁻¹ * d) (fun d hd => ?_)
              (fun a _ b _ h => mul_left_cancel h) (fun s hs => ⟨d₀ * s, ?_, inv_mul_cancel_left d₀ s⟩)
            · have heq := (Finset.mem_filter.mp hd).2
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              apply QuotientGroup.eq.mpr
              have hrel := QuotientGroup.eq.mp heq
              have hgrp : ((d₀⁻¹ * d).1 * σ₀)⁻¹ * σ₀ = (d.1 * σ₀)⁻¹ * (d₀.1 * σ₀) := by
                change (d₀.1⁻¹ * d.1 * σ₀)⁻¹ * σ₀ = _
                group
              rw [hgrp]; exact hrel
            · have heq := (Finset.mem_filter.mp hs).2
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              apply QuotientGroup.eq.mpr
              have hrel := QuotientGroup.eq.mp heq
              have hgrp : ((d₀ * s).1 * σ₀)⁻¹ * (d₀.1 * σ₀) = (s.1 * σ₀)⁻¹ * σ₀ := by
                change (d₀.1 * s.1 * σ₀)⁻¹ * (d₀.1 * σ₀) = _
                group
              rw [hgrp]; exact hrel
          exact_mod_cast hcard_fib
        have hd_eval : ∀ d : D_v,
            (orbitCosetExp O ((d.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H) μ_i : ℝ) =
              (m k : ℝ) * (fan.rayGen (fan.rayAct d.1 k) μ_i : ℝ) := by
          intro d
          rw [orbitCosetExp_mk]
          unfold orbitCochar
          rw [cocharOfRayVec_galois]
          have hfn : (fun j => orbitVec O (fan.rayAct (d.1 * σ₀)⁻¹ j)) =
              singleRayVec (fan.rayAct d.1 k) (m k) := by
            funext j
            rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
            have h1 := congrFun hvec_σ₀ (fan.rayAct d.1⁻¹ j)
            rw [h1]
            have h2 := congrFun (singleRayVec_galois fan hm_gal d.1 k) j
            rwa [hm_gal d.1 k] at h2
          rw [hfn, cocharOfRayVec_apply, Finset.sum_eq_single (fan.rayAct d.1 k)]
          · unfold singleRayVec; simp
          · intro j _ hne; unfold singleRayVec; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hsum_d :
            (∑ d : D_v, (orbitCosetExp O ((d.1 * σ₀ : Gal(E/K)) : Gal(E/K) ⧸ H) μ_i : ℝ)) =
              (m k : ℝ) * ∑ d : D_v, (fan.rayGen (fan.rayAct d.1 k) μ_i : ℝ) := by
          simp_rw [hd_eval, ← Finset.mul_sum]
        nlinarith
      · simp only [singleArchSpace, hv', ↓reduceDIte, Submodule.coe_zero, Pi.zero_apply,
          smul_eq_mul, mul_zero]
        change (S_ker.card : ℝ) *
            (-((Place.inf v').deg : ℝ) *
              Real.log ‖(orbitCharIdele O μ_i
                (Idele.single (.inf w₀) (expOneInfUnit w₀)) (.inf w_v') :
                (Place.inf w_v').Completion)‖) = 0
        unfold orbitCharIdele
        dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
        rw [Idele.prod_apply, Units.coe_prod, norm_prod,
          Real.log_prod fun q _ =>
            norm_ne_zero_iff.mpr
              ((orbitCosetIdele O q μ_i (Idele.single (.inf w₀) (expOneInfUnit w₀)))
                (.inf w_v')).ne_zero]
        have h0 : (∑ q : Gal(E/K) ⧸ H,
            Real.log ‖(orbitCosetIdele O q μ_i
              (Idele.single (.inf w₀) (expOneInfUnit w₀)) (.inf w_v') :
              (Place.inf w_v').Completion)‖) = 0 := by
          refine Finset.sum_eq_zero fun q _ => ?_
          obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
          rw [orbitCosetIdele_mk, Idele.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow,
            Real.log_zpow, Idele.smul_def, Idele.map_apply, Place.norm_mapUnits,
            Idele.map_apply, Place.norm_mapUnits]
          have hne : ((Place.inf w_v').comap (r : E →+* E)).comap i_O ≠ Place.inf w₀ := by
            intro heq
            have h1 := congrArg (Place.comap (algebraMap K F_O)) heq
            have hcomp : i_O.comp (algebraMap K F_O) = algebraMap K E :=
              (IsScalarTower.algebraMap_eq K F_O E).symm
            rw [← Place.comap_comp, hcomp, place_comap_gal_eq, Place.comap_smul,
              Place.comap_inf, chosenInfAbove_comap] at h1
            have hw0_inf : Place.inf w₀ = (Place.inf (σ₀⁻¹ • w_v)).comap i_O := by
              dsimp only [w₀]; rw [Place.comap_inf]
            rw [hw0_inf, ← Place.comap_comp, hcomp, ← Place.smul_inf,
              Place.comap_smul, Place.comap_inf, chosenInfAbove_comap] at h1
            exact hv' (Place.inf.inj h1)
          rw [Idele.single_ne hne, Units.val_one, norm_one, Real.log_one, mul_zero]
        rw [h0, mul_zero, mul_zero]
    have hlin_rel := congrArg χ.lin hrel_vec
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hunit0 O w₀, mul_zero] at hlin_rel
    have hdeg_pos : (0 : ℝ) < ((Place.inf v).deg : ℝ) := by exact_mod_cast (Place.inf v).deg_pos
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (hm_pos k))
    have hc_ne : -(((Place.inf v).deg : ℝ) * (m k : ℝ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hdeg_pos.ne' hmk_pos.ne')
    exact (mul_eq_zero.mp hlin_rel.symm).resolve_left hc_ne
  refine LinearMap.ext fun x => ?_
  conv_lhs => rw [archSpace_eq_sum_avgRay fan x]
  rw [map_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, smul_eq_mul, havg0 v k.1, mul_zero]

private lemma hunr_of_not_mem_S {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {S : Set (Place K)}
    (hS_bad : toricBadPlaces K E ⊆ S) {v : FinPlace K} (hv : Place.fin v ∉ S) :
    ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1 := by
  intro w
  by_contra hne
  apply hv
  apply hS_bad
  refine Or.inr ⟨w.1, ?_, hne⟩
  rw [Place.comap_fin, w.2]

private lemma relE_orbitFixedField_eq_one {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) {v : FinPlace K}
    (hunr : ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1)
    (w : FinPlace.Above (algebraMap K E) v) :
    (w.1.comap (algebraMap (orbitFixedField O) E)).relE (algebraMap K (orbitFixedField O)) = 1 ∧
      w.1.relE (algebraMap (orbitFixedField O) E) = 1 := by
  let F := orbitFixedField O
  have hcomp : (algebraMap F E).comp (algebraMap K F) = algebraMap K E :=
    (IsScalarTower.algebraMap_eq K F E).symm
  have hprod := FinPlace.relE_comp (algebraMap K F) (algebraMap F E) w.1
  rw [hcomp, hunr w] at hprod
  exact ⟨Nat.eq_one_of_mul_eq_one_right hprod.symm, Nat.eq_one_of_mul_eq_one_left hprod.symm⟩

private lemma relF_orbitFixedField_eq_one_iff {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) {v : FinPlace K}
    (hunr : ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1)
    (w : FinPlace.Above (algebraMap K E) v) :
    (w.1.comap (algebraMap (orbitFixedField O) E)).relF (algebraMap K (orbitFixedField O)) = 1 ↔
      MulAction.stabilizer Gal(E/K) (Place.fin w.1) ≤ orbitStabSub O := by
  let F := orbitFixedField O
  let H := orbitStabSub O
  obtain ⟨_, he2⟩ := relE_orbitFixedField_eq_one O hunr w
  let wE : FinPlace E := w.1
  have hfix : F.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
  let e : F.fixingSubgroup ≃* Gal(E/F) := IntermediateField.fixingSubgroupEquiv F
  let f_stab : ↥(H ⊓ MulAction.stabilizer Gal(E/K) (Place.fin wE)) ≃
      ↥(MulAction.stabilizer Gal(E/F) (Place.fin wE)) :=
    { toFun := fun g =>
        ⟨e ⟨g.1, hfix.symm ▸ g.2.1⟩, by
          change (e ⟨g.1, hfix.symm ▸ g.2.1⟩) • Place.fin wE = Place.fin wE
          have hrs : (e ⟨g.1, hfix.symm ▸ g.2.1⟩).restrictScalars K = g.1 := rfl
          rw [← restrictScalars_smul_place_eq (F := F), hrs]
          exact g.2.2⟩
      invFun := fun σ =>
        ⟨σ.1.restrictScalars K,
          ⟨hfix ▸ (e.symm σ.1).2, by
            change (σ.1.restrictScalars K) • Place.fin wE = Place.fin wE
            rw [restrictScalars_smul_place_eq]
            exact σ.2⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (AlgEquiv.restrictScalars_injective K rfl) }
  have hcard_G : Nat.card (MulAction.stabilizer Gal(E/K) (Place.fin wE)) =
      wE.relF (algebraMap K E) := by
    rw [Place.card_stabilizer K (Place.fin wE), FinPlace.relDeg_fin, hunr w, one_mul]
  have hcard_H : Nat.card ↥(H ⊓ MulAction.stabilizer Gal(E/K) (Place.fin wE)) =
      wE.relF (algebraMap F E) := by
    rw [Nat.card_congr f_stab, Place.card_stabilizer F (Place.fin wE),
      FinPlace.relDeg_fin, he2, one_mul]
  have hf_mul : wE.relF (algebraMap K E) =
      (wE.comap (algebraMap F E)).relF (algebraMap K F) * wE.relF (algebraMap F E) := by
    have h := FinPlace.relF_comp (algebraMap K F) (algebraMap F E) wE
    rwa [← IsScalarTower.algebraMap_eq K F E] at h
  have hf_pos : 0 < wE.relF (algebraMap F E) := FinPlace.relF_pos (algebraMap F E) wE
  constructor
  · intro hf1
    change (wE.comap (algebraMap F E)).relF _ = 1 at hf1
    rw [hf1, one_mul] at hf_mul
    have heq_card : Nat.card ↥(H ⊓ MulAction.stabilizer Gal(E/K) (Place.fin wE)) =
        Nat.card (MulAction.stabilizer Gal(E/K) (Place.fin wE)) := by
      rw [hcard_H, hcard_G, hf_mul]
    exact inf_eq_right.mp (Subgroup.eq_of_le_of_card_ge inf_le_right heq_card.ge)
  · intro hle
    rw [inf_of_le_right hle] at hcard_H
    have heq : wE.relF (algebraMap K E) = 1 * wE.relF (algebraMap F E) := by
      rw [one_mul, ← hcard_G, ← hcard_H]
    exact Nat.eq_of_mul_eq_mul_right hf_pos (hf_mul.symm.trans heq)

private lemma stabilizer_inv_smul_le_orbitStabSub {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (w₀ : FinPlace E) (y : Gal(E/K)) :
    let D := MulAction.stabilizer Gal(E/K) (Place.fin w₀)
    MulAction.stabilizer Gal(E/K) (Place.fin (y⁻¹ • w₀)) ≤ orbitStabSub O ↔
      ∀ d : D, (d : Gal(E/K)) • (y : Gal(E/K) ⧸ orbitStabSub O) =
        (y : Gal(E/K) ⧸ orbitStabSub O) := by
  intro D
  let H := orbitStabSub O
  constructor
  · intro hle d
    apply QuotientGroup.eq.mpr
    have hmem : y⁻¹ * (d : Gal(E/K)) * y ∈ MulAction.stabilizer Gal(E/K) (Place.fin (y⁻¹ • w₀)) := by
      rw [MulAction.mem_stabilizer_iff, ← Place.smul_fin, mul_smul, mul_smul, smul_inv_smul, d.2]
    have hin := hle hmem
    change ((d.1 * y)⁻¹ * y) ∈ H
    have : (d.1 * y)⁻¹ * y = (y⁻¹ * d.1 * y)⁻¹ := by group
    rw [this]; exact H.inv_mem hin
  · intro hfix g hg
    rw [MulAction.mem_stabilizer_iff, ← Place.smul_fin] at hg
    have hd : y * g * y⁻¹ ∈ D := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hg, smul_inv_smul]
    have hq := QuotientGroup.eq.mp (hfix ⟨y * g * y⁻¹, hd⟩)
    change (((y * g * y⁻¹) * y)⁻¹ * y) ∈ H at hq
    have : (((y * g * y⁻¹) * y)⁻¹ * y) = g⁻¹ := by group
    rw [this] at hq
    exact H.inv_mem hq

private def orbitFixedCosetEquivDegOne {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) {v : FinPlace K}
    (hunr : ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1) :
    let w_v := chosenFinAbove K E v
    {q : Gal(E/K) ⧸ orbitStabSub O //
      ∀ d : MulAction.stabilizer Gal(E/K) (Place.fin w_v), (d : Gal(E/K)) • q = q} ≃
    {u : FinPlace.Above (algebraMap K (orbitFixedField O)) v //
      u.1.relF (algebraMap K (orbitFixedField O)) = 1} := by
  let F := orbitFixedField O
  let H := orbitStabSub O
  let w_v := chosenFinAbove K E v
  let wT : FinPlace.Above (algebraMap K E) v := ⟨w_v, chosenFinAbove_comap K E v⟩
  let D := MulAction.stabilizer Gal(E/K) (Place.fin w_v)
  have hwell : ∀ a b : Gal(E/K), QuotientGroup.leftRel H a b →
      (a⁻¹ • w_v).comap (algebraMap F E) = (b⁻¹ • w_v).comap (algebraMap F E) := by
    intro a b hab
    have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    let h : Gal(E/K) := b⁻¹ * a
    have hh : h ∈ H := by
      dsimp only [h]
      have : b⁻¹ * a = (a⁻¹ * b)⁻¹ := by group
      rw [this]; exact H.inv_mem hmem
    have hcomp : (h : E →+* E).comp (algebraMap F E) = algebraMap F E :=
      ringHom_comp_orbitFixedField O hh
    conv_rhs => rw [← hcomp]
    rw [FinPlace.comap_comp, finPlace_comap_gal_eq]
    have hsmul : h⁻¹ • (b⁻¹ • w_v) = a⁻¹ • w_v := by
      dsimp only [h]; rw [← mul_smul]
      have : (b⁻¹ * a)⁻¹ * b⁻¹ = a⁻¹ := by group
      rw [this]
    rw [hsmul]
  let toPlace (q : Gal(E/K) ⧸ H) : FinPlace F :=
    Quotient.liftOn' q (fun y => (y⁻¹ • w_v).comap (algebraMap F E)) hwell
  have htoPlace_over : ∀ q : Gal(E/K) ⧸ H, (toPlace q).comap (algebraMap K F) = v := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    change ((y⁻¹ • w_v).comap (algebraMap F E)).comap (algebraMap K F) = v
    rw [← FinPlace.comap_comp, ← IsScalarTower.algebraMap_eq K F E,
      FinPlace.comap_smul, chosenFinAbove_comap]
  have htoPlace_relF : ∀ q : {q : Gal(E/K) ⧸ H // ∀ d : D, (d : Gal(E/K)) • q = q},
      (toPlace q.1).relF (algebraMap K F) = 1 := by
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    change ((y⁻¹ • w_v).comap (algebraMap F E)).relF (algebraMap K F) = 1
    let wy : FinPlace.Above (algebraMap K E) v :=
      ⟨y⁻¹ • w_v, (FinPlace.comap_smul y⁻¹ w_v).trans (chosenFinAbove_comap K E v)⟩
    rw [relF_orbitFixedField_eq_one_iff O hunr wy]
    exact (stabilizer_inv_smul_le_orbitStabSub O w_v y).mpr hq
  refine Equiv.ofBijective
    (fun q => ⟨⟨toPlace q.1, htoPlace_over q.1⟩, htoPlace_relF q⟩) ⟨?_, ?_⟩
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
    apply Subtype.ext
    obtain ⟨y₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨y₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hcomap : (y₁⁻¹ • w_v).comap (algebraMap F E) = (y₂⁻¹ • w_v).comap (algebraMap F E) := by
      simpa [toPlace] using congrArg (fun x => x.1.1) heq
    obtain ⟨σ, hσ⟩ := FinPlace.exists_smul (K := F) (L := E) hcomap
    have hfix : F.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
    let h : Gal(E/K) := σ.restrictScalars K
    have hh : h ∈ H := by rw [← hfix]; intro x; exact σ.commutes x
    have hsmul : h • (y₁⁻¹ • w_v) = y₂⁻¹ • w_v := by
      have hp := restrictScalars_smul_place_eq (K := K) σ (Place.fin (y₁⁻¹ • w_v))
      rw [Place.smul_fin, Place.smul_fin, hσ] at hp
      exact Place.fin.inj hp
    have hd_mem : y₂ * h * y₁⁻¹ ∈ D := by
      rw [MulAction.mem_stabilizer_iff, Place.smul_fin]
      apply congrArg Place.fin
      calc
        (y₂ * h * y₁⁻¹) • w_v = y₂ • (h • (y₁⁻¹ • w_v)) := by rw [mul_assoc, mul_smul, mul_smul]
        _ = y₂ • (y₂⁻¹ • w_v) := by rw [hsmul]
        _ = w_v := smul_inv_smul y₂ w_v
    have hq₁_app := hq₁ ⟨y₂ * h * y₁⁻¹, hd_mem⟩
    have hmul_q : ((y₂ * h * y₁⁻¹ : Gal(E/K)) • (y₁ : Gal(E/K) ⧸ H)) = (y₂ : Gal(E/K) ⧸ H) := by
      change (((y₂ * h * y₁⁻¹) * y₁ : Gal(E/K)) : Gal(E/K) ⧸ H) = (y₂ : Gal(E/K) ⧸ H)
      have hgrp : (y₂ * h * y₁⁻¹) * y₁ = y₂ * h := by group
      rw [hgrp]; apply QuotientGroup.eq.mpr
      have : (y₂ * h)⁻¹ * y₂ = h⁻¹ := by group
      rw [this]; exact H.inv_mem hh
    exact hq₁_app.symm.trans hmul_q
  · rintro ⟨⟨u, hu_over⟩, hu_relF⟩
    obtain ⟨w_u, hw_u⟩ := FinPlace.comap_surjective (algebraMap F E) u
    have hw_over : w_u.comap (algebraMap K E) = v := by
      have hcomp : algebraMap K E = (algebraMap F E).comp (algebraMap K F) :=
        IsScalarTower.algebraMap_eq K F E
      have h1 := FinPlace.comap_comp (algebraMap K F) (algebraMap F E) w_u
      rw [← hcomp] at h1
      rw [h1, hw_u, hu_over]
    obtain ⟨g, hg⟩ := FinPlace.exists_smul (K := K) (L := E)
      (hw_over.trans (chosenFinAbove_comap K E v).symm)
    let y : Gal(E/K) := g
    have hy_eq : y⁻¹ • w_v = w_u := by dsimp only [w_v]; rw [← hg, inv_smul_smul]
    let wy : FinPlace.Above (algebraMap K E) v := ⟨w_u, hw_over⟩
    have hstab_le : MulAction.stabilizer Gal(E/K) (Place.fin (y⁻¹ • w_v)) ≤ H := by
      rw [hy_eq]
      exact (relF_orbitFixedField_eq_one_iff O hunr wy).mp (by rwa [hw_u])
    have hq_fix := (stabilizer_inv_smul_le_orbitStabSub O w_v y).mp hstab_le
    refine ⟨⟨(y : Gal(E/K) ⧸ H), hq_fix⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change (y⁻¹ • w_v).comap (algebraMap F E) = u
    rw [hy_eq, hw_u]

private def orbitCosetVec {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (q : Gal(E/K) ⧸ orbitStabSub O) :
    ↥(weightOneVecs fan m M_mult) :=
  letI : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
    weightOneMulAction fan hm_pos hm_gal hM
  Quotient.liftOn' q (fun y => y • orbitRep O) fun a b hab => by
    have hmem : a⁻¹ * b ∈ orbitStabSub O := QuotientGroup.leftRel_apply.mp hab
    have hfix : (a⁻¹ * b) • orbitRep O = orbitRep O := hmem
    have hgrp : a * (a⁻¹ * b) = b := by group
    calc
      a • orbitRep O = a • ((a⁻¹ * b) • orbitRep O) := by rw [hfix]
      _ = (a * (a⁻¹ * b)) • orbitRep O := (mul_smul a (a⁻¹ * b) _).symm
      _ = b • orbitRep O := by rw [hgrp]

private lemma orbitCosetVec_mk {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (y : Gal(E/K)) :
    (orbitCosetVec O (y : Gal(E/K) ⧸ orbitStabSub O)).1 =
      fun i => orbitVec O (fan.rayAct y⁻¹ i) :=
  rfl

private def orbitFixedCosetEquivDvFiber {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (v : FinPlace K) :
    let w_v := chosenFinAbove K E v
    let actW : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
      weightOneMulAction fan hm_pos hm_gal hM
    let sW : Setoid ↥(weightOneVecs fan m M_mult) := @MulAction.orbitRel Gal(E/K) _ _ actW
    {q : Gal(E/K) ⧸ orbitStabSub O //
      ∀ d : MulAction.stabilizer Gal(E/K) (Place.fin w_v), (d : Gal(E/K)) • q = q} ≃
    {c : ↥(DiscToricFiber fan v) //
      ∃ hw1 : (discFiberEquivRayVec fan v c).1 ∈ weightOneVecs fan m M_mult,
        @Quotient.mk _ sW ⟨(discFiberEquivRayVec fan v c).1, hw1⟩ = O} := by
  let w_v := chosenFinAbove K E v
  let D_v := MulAction.stabilizer Gal(E/K) (Place.fin w_v)
  let H := orbitStabSub O
  let actW : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
    weightOneMulAction fan hm_pos hm_gal hM
  let sW : Setoid ↥(weightOneVecs fan m M_mult) := @MulAction.orbitRel Gal(E/K) _ _ actW
  have hdv_of_fix : ∀ q : {q : Gal(E/K) ⧸ H // ∀ d : D_v, (d : Gal(E/K)) • q = q},
      IsDvInvariantFanVec fan v (orbitCosetVec O q.1).1 := by
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hw1 := (mem_weightOneVecs_iff fan hm_pos M_mult _).mp (orbitCosetVec O (y : Gal(E/K) ⧸ H)).2
    refine ⟨hw1.2.1, fun σ hσ i => ?_⟩
    have hd : σ ∈ D_v := by
      rw [MulAction.mem_stabilizer_iff, Place.smul_fin, hσ]
    have hq_σ := hq ⟨σ, hd⟩
    have hvec_eq := congrArg (fun q' => (orbitCosetVec O q').1 i) hq_σ
    change orbitVec O (fan.rayAct (σ * y)⁻¹ i) = orbitVec O (fan.rayAct y⁻¹ i) at hvec_eq
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply] at hvec_eq
    exact hvec_eq
  let toFiber (q : {q : Gal(E/K) ⧸ H // ∀ d : D_v, (d : Gal(E/K)) • q = q}) :
      ↥(DiscToricFiber fan v) :=
    (discFiberEquivRayVec fan v).symm ⟨(orbitCosetVec O q.1).1, hdv_of_fix q⟩
  have htoFiber_mem : ∀ q : {q : Gal(E/K) ⧸ H // ∀ d : D_v, (d : Gal(E/K)) • q = q},
      ∃ hw1 : (discFiberEquivRayVec fan v (toFiber q)).1 ∈ weightOneVecs fan m M_mult,
        @Quotient.mk _ sW ⟨(discFiberEquivRayVec fan v (toFiber q)).1, hw1⟩ = O := by
    intro q
    have happly : (discFiberEquivRayVec fan v (toFiber q)).1 = (orbitCosetVec O q.1).1 :=
      congrArg Subtype.val ((discFiberEquivRayVec fan v).apply_symm_apply _)
    refine ⟨happly ▸ (orbitCosetVec O q.1).2, ?_⟩
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    have hsub : (⟨(discFiberEquivRayVec fan v (toFiber q)).1, happly ▸ (orbitCosetVec O q.1).2⟩ :
        ↥(weightOneVecs fan m M_mult)) = orbitCosetVec O q.1 :=
      Subtype.ext happly
    rw [hsub, ← hy]
    have hout : @Quotient.mk _ sW (orbitRep O) = O := Quotient.out_eq O
    refine Eq.trans ?_ hout
    apply Quotient.sound
    exact ⟨y, rfl⟩
  refine Equiv.ofBijective (fun q => ⟨toFiber q, htoFiber_mem q⟩) ⟨?_, ?_⟩
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
    apply Subtype.ext
    obtain ⟨y₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨y₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hc_eq : toFiber ⟨(y₁ : Gal(E/K) ⧸ H), hq₁⟩ = toFiber ⟨(y₂ : Gal(E/K) ⧸ H), hq₂⟩ :=
      congrArg Subtype.val heq
    have hv_eq := congrArg (fun c => (discFiberEquivRayVec fan v c).1) hc_eq
    dsimp only [toFiber] at hv_eq
    rw [(discFiberEquivRayVec fan v).apply_symm_apply,
      (discFiberEquivRayVec fan v).apply_symm_apply] at hv_eq
    change (fun i => orbitVec O (fan.rayAct y₁⁻¹ i)) =
      fun i => orbitVec O (fan.rayAct y₂⁻¹ i) at hv_eq
    apply QuotientGroup.eq.mpr
    rw [mem_orbitStabSub_iff]
    intro i
    have hi := congrFun hv_eq (fan.rayAct y₁ i)
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
    have hact : fan.rayAct y₁⁻¹ (fan.rayAct y₁ i) = i := by
      change (fan.rayAct y₁⁻¹ * fan.rayAct y₁) i = i
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hact] at hi
    exact hi.symm
  · rintro ⟨c, hw1, horb⟩
    have hout : @Quotient.mk _ sW (orbitRep O) = O := Quotient.out_eq O
    obtain ⟨y, hy⟩ : ∃ y : Gal(E/K),
        (⟨fun i => orbitVec O (fan.rayAct y⁻¹ i), _⟩ :
          ↥(weightOneVecs fan m M_mult)) = ⟨(discFiberEquivRayVec fan v c).1, hw1⟩ :=
      Quotient.exact (horb.trans hout.symm)
    have hy_vec : (fun i => orbitVec O (fan.rayAct y⁻¹ i)) = (discFiberEquivRayVec fan v c).1 :=
      congrArg Subtype.val hy
    have hq_fix : ∀ d : D_v, (d : Gal(E/K)) • (y : Gal(E/K) ⧸ H) = (y : Gal(E/K) ⧸ H) := by
      intro d
      have hd_w : d.1 • w_v = w_v := Place.fin.inj (Place.smul_fin d.1 w_v ▸ d.2)
      have hd_inv_w : d.1⁻¹ • w_v = w_v := by
        calc
          d.1⁻¹ • w_v = d.1⁻¹ • (d.1 • w_v) := by rw [hd_w]
          _ = w_v := inv_smul_smul d.1 w_v
      have hdv := (discFiberEquivRayVec fan v c).2.2 d.1⁻¹ hd_inv_w
      apply QuotientGroup.eq.mpr
      rw [mem_orbitStabSub_iff]
      intro i
      have hi := hdv (fan.rayAct y i)
      rw [inv_inv, ← hy_vec] at hi
      dsimp only at hi
      change orbitVec O (fan.rayAct ((d.1 * y)⁻¹ * y)⁻¹ i) = orbitVec O i
      have hgrp : ((d.1 * y)⁻¹ * y)⁻¹ = y⁻¹ * d.1 * y := by group
      rw [hgrp, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hact : fan.rayAct y⁻¹ (fan.rayAct y i) = i := by
        change (fan.rayAct y⁻¹ * fan.rayAct y) i = i
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rwa [hact] at hi
    refine ⟨⟨(y : Gal(E/K) ⧸ H), hq_fix⟩, ?_⟩
    apply Subtype.ext
    dsimp only [toFiber]
    have hsub_eq : (⟨(orbitCosetVec O (y : Gal(E/K) ⧸ H)).1, hdv_of_fix ⟨(y : Gal(E/K) ⧸ H), hq_fix⟩⟩ :
        {n : R → ℕ // IsDvInvariantFanVec fan v n}) = discFiberEquivRayVec fan v c :=
      Subtype.ext hy_vec
    rw [hsub_eq, (discFiberEquivRayVec fan v).symm_apply_apply]

private lemma orbitPullbackChar_euler_degOne {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) {v : FinPlace K}
    (hunr : ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1)
    (χ : SphericalToricChar fan)
    (q : {q : Gal(E/K) ⧸ orbitStabSub O //
      ∀ d : MulAction.stabilizer Gal(E/K) (Place.fin (chosenFinAbove K E v)),
        (d : Gal(E/K)) • q = q}) :
    let u := (orbitFixedCosetEquivDegOne O hunr q).1.1
    let c_q := (orbitFixedCosetEquivDvFiber O v q).1
    (orbitPullbackChar h_aniso O χ).euler u =
      sphericalAddChar (-χ) (0, DFinsupp.single v c_q) := by
  intro u c_q
  let F := orbitFixedField O
  let i_O := algebraMap F E
  let H := orbitStabSub O
  let w_v := chosenFinAbove K E v
  let D_v := MulAction.stabilizer Gal(E/K) (Place.fin w_v)
  have hunr_u := unramified_orbitPullbackChar h_aniso O χ u
  rw [SphericalGrossenchar.euler, ite_eq_left hunr_u]
  change sphericalAddChar (-χ)
    (Multiplicative.toAdd
      (orbitToSpherical h_aniso O (Idele.single (.fin u) u.uniformizer))) = _
  congr 1
  have h1 : Multiplicative.toAdd
      (orbitToSpherical h_aniso O (Idele.single (.fin u) u.uniformizer)) =
      (adelicToArch fan (orbitToAdelic h_aniso O (Idele.single (.fin u) u.uniformizer)),
       adelicToDisc fan (orbitToAdelic h_aniso O (Idele.single (.fin u) u.uniformizer))) := rfl
  rw [h1, orbitToSpherical_single_fin_arch_zero]
  congr 1
  have hu_over : u.comap (algebraMap K F) = v := (orbitFixedCosetEquivDegOne O hunr q).1.2
  obtain ⟨y, hy_q⟩ := QuotientGroup.mk_surjective q.1
  have hu_def : u = (y⁻¹ • w_v).comap i_O := by
    have hq_eq : q = ⟨(y : Gal(E/K) ⧸ H), hy_q ▸ q.2⟩ := Subtype.ext hy_q.symm
    change ((orbitFixedCosetEquivDegOne O hunr q).1.1) = _
    rw [hq_eq]; rfl
  refine DFinsupp.ext fun v' => ?_
  rw [adelicToDisc_apply]
  have hord_zpow : ∀ (wE : FinPlace E) (z : (Place.fin wE).Completionˣ) (k : ℤ),
      wE.ord (z ^ k) = k * wE.ord z := by
    intro wE z k
    rw [wE.ord_eq_iff, Units.val_zpow_eq_zpow_val, norm_zpow, wE.norm_eq, ← zpow_mul]
    congr 1; ring
  by_cases hvv' : v' = v
  · subst hvv'
    rw [DFinsupp.single_eq_same]
    apply Subtype.ext; funext i
    let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
    change w_v.ord (orbitCharIdele O μ_i (Idele.single (.fin u) u.uniformizer) (.fin w_v)) = c_q.1 i
    unfold orbitCharIdele
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Idele.prod_apply]
    change (w_v.ordHom (∏ q' : Gal(E/K) ⧸ H,
      orbitCosetIdele O q' μ_i (Idele.single (.fin u) u.uniformizer) (.fin w_v))).toAdd = _
    rw [map_prod]
    change ∑ q' : Gal(E/K) ⧸ H,
      w_v.ord (orbitCosetIdele O q' μ_i (Idele.single (.fin u) u.uniformizer) (.fin w_v)) = _
    rw [Finset.sum_eq_single q.1]
    · rw [← hy_q, orbitCosetIdele_mk, Idele.zpow_apply, hord_zpow]
      have hplace_y : (Place.fin w_v).comap (y : E →+* E) = Place.fin (y⁻¹ • w_v) := by
        apply congrArg Place.fin; exact finPlace_comap_gal_eq y w_v
      have hplace_u : (Place.fin (y⁻¹ • w_v)).comap i_O = Place.fin u :=
        congrArg Place.fin hu_def.symm
      have hrelE_y : w_v.relE (y : E →+* E) = 1 :=
        FinPlace.relE_equiv y.toRingEquiv w_v
      let wy : FinPlace.Above (algebraMap K E) v' :=
        ⟨y⁻¹ • w_v, (FinPlace.comap_smul y⁻¹ w_v).trans (chosenFinAbove_comap K E v')⟩
      rw [Idele.smul_def, Idele.map_apply_of hplace_y, FinPlace.ord_mapUnits hplace_y,
        hrelE_y, Nat.cast_one, one_mul,
        Idele.map_apply_of hplace_u, FinPlace.ord_mapUnits hplace_u,
        (relE_orbitFixedField_eq_one O hunr wy).2, Nat.cast_one, one_mul,
        Idele.single_same, FinPlace.ord_uniformizer, mul_one]
      have hcq_val : (discFiberEquivRayVec fan v' c_q).1 =
          (orbitCosetVec O (y : Gal(E/K) ⧸ H)).1 := by
        have hcq_def : (discFiberEquivRayVec fan v' c_q).1 = (orbitCosetVec O q.1).1 := by
          dsimp only [c_q, orbitFixedCosetEquivDvFiber, Equiv.ofBijective_apply]
          exact congrArg Subtype.val ((discFiberEquivRayVec fan v').apply_symm_apply _)
        rw [hcq_def, ← hy_q]
      have hcq_symm : c_q =
          (discFiberEquivRayVec fan v').symm (discFiberEquivRayVec fan v' c_q) :=
        ((discFiberEquivRayVec fan v').symm_apply_apply c_q).symm
      have hcq_i : c_q.1 i =
          coneOfCocharInt fan
            (cocharOfRayVec fan (orbitCosetVec O (y : Gal(E/K) ⧸ H)).1) i := by
        conv_lhs => rw [hcq_symm]
        change coneOfCocharInt fan (cocharOfRayVec fan (discFiberEquivRayVec fan v' c_q).1) i = _
        rw [hcq_val]
      rw [hcq_i]
      unfold orbitCochar coneOfCocharInt
      rw [cocharOfRayVec_galois, orbitCosetVec_mk]
    · intro q' _ hq'
      obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q'
      rw [orbitCosetIdele_mk, Idele.zpow_apply, hord_zpow, Idele.smul_def, Idele.map_apply,
        Idele.map_apply]
      have hne : ((Place.fin w_v).comap (r : E →+* E)).comap i_O ≠ Place.fin u := by
        intro heq
        have hcomap_u : (r⁻¹ • w_v).comap i_O = (y⁻¹ • w_v).comap i_O := by
          have h1 : (w_v.comap (r : E →+* E)).comap i_O = u := Place.fin.inj heq
          rw [finPlace_comap_gal_eq] at h1
          exact h1.trans hu_def
        obtain ⟨σ, hσ⟩ := FinPlace.exists_smul (K := F) (L := E) hcomap_u
        have hfix : F.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
        let h : Gal(E/K) := σ.restrictScalars K
        have hh : h ∈ H := by rw [← hfix]; intro x; exact σ.commutes x
        have hsmul : h • (r⁻¹ • w_v) = y⁻¹ • w_v := by
          have hp := restrictScalars_smul_place_eq (K := K) σ
            (Place.fin (r⁻¹ • w_v))
          rw [Place.smul_fin, Place.smul_fin, hσ] at hp
          exact Place.fin.inj hp
        have hd_mem : y * h * r⁻¹ ∈ D_v := by
          rw [MulAction.mem_stabilizer_iff, Place.smul_fin]
          apply congrArg Place.fin
          calc
            (y * h * r⁻¹) • w_v = y • (h • (r⁻¹ • w_v)) := by rw [mul_assoc, mul_smul, mul_smul]
            _ = y • (y⁻¹ • w_v) := by rw [hsmul]
            _ = w_v := smul_inv_smul y w_v
        have hq_fix_y : ((y * h * r⁻¹ : Gal(E/K)) • (y : Gal(E/K) ⧸ H)) = (y : Gal(E/K) ⧸ H) := by
          have := q.2 ⟨y * h * r⁻¹, hd_mem⟩
          rwa [← hy_q] at this
        have hrel := QuotientGroup.eq.mp hq_fix_y
        change (((y * h * r⁻¹) * y)⁻¹ * y) ∈ H at hrel
        have h_in_H : r⁻¹ * y ∈ H := by
          have heq_grp : (((y * h * r⁻¹) * y)⁻¹ * y) = y⁻¹ * r * h⁻¹ := by group
          rw [heq_grp] at hrel
          have h1 := H.mul_mem hrel hh
          have heq2 : (y⁻¹ * r * h⁻¹) * h = (r⁻¹ * y)⁻¹ := by group
          rw [heq2] at h1
          exact H.inv_mem h1
        exact hq' (hy_q ▸ QuotientGroup.eq.mpr h_in_H)
      rw [Idele.single_ne hne, map_one, map_one, FinPlace.ord_one, mul_zero]
    · intro h; exact (h (Finset.mem_univ q.1)).elim
  · rw [DFinsupp.single_eq_of_ne hvv']
    apply Subtype.ext; funext i
    let w_v' := chosenFinAbove K E v'
    let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
    change w_v'.ord (orbitCharIdele O μ_i (Idele.single (.fin u) u.uniformizer) (.fin w_v')) = 0
    unfold orbitCharIdele
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Idele.prod_apply]
    change (w_v'.ordHom (∏ q' : Gal(E/K) ⧸ H,
      orbitCosetIdele O q' μ_i (Idele.single (.fin u) u.uniformizer) (.fin w_v'))).toAdd = 0
    rw [map_prod]
    change ∑ q' : Gal(E/K) ⧸ H,
      w_v'.ord (orbitCosetIdele O q' μ_i (Idele.single (.fin u) u.uniformizer) (.fin w_v')) = 0
    refine Finset.sum_eq_zero fun q' _ => ?_
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q'
    rw [orbitCosetIdele_mk, Idele.zpow_apply, hord_zpow, Idele.smul_def, Idele.map_apply,
      Idele.map_apply]
    have hne : ((Place.fin w_v').comap (r : E →+* E)).comap i_O ≠ Place.fin u := by
      intro heq
      have hcomap_u : (w_v'.comap (r : E →+* E)).comap i_O = u := Place.fin.inj heq
      have hv_eq : w_v'.comap (algebraMap K E) = v := by
        rw [finPlace_comap_gal_eq] at hcomap_u
        have h1 := congrArg (FinPlace.comap (algebraMap K F)) hcomap_u
        rw [← FinPlace.comap_comp, ← IsScalarTower.algebraMap_eq K F E,
          FinPlace.comap_smul, hu_over] at h1
        exact h1
      rw [chosenFinAbove_comap] at hv_eq
      exact hvv' hv_eq
    rw [Idele.single_ne hne, map_one, map_one, FinPlace.ord_one, mul_zero]

end MackeyCocharacterTransfer

section FinitePlaceEulerRegularization

/-! ## 3. Finite-Place Euler Factorization, Good-Place Cancellation, and `globalRegEuler` -/

open TruthMines.Results.NormFormCampanaManin

private lemma one_lt_absNorm_finPlace_real {F : Type*} [Field F] [NumberField F]
    (w : FinPlace F) : (1 : ℝ) < (w.asIdeal.absNorm : ℝ) := by
  have h1 : 1 < w.asIdeal.absNorm := by
    rw [w.absNorm_eq]
    exact one_lt_pow₀ w.resPrime.property.one_lt w.f_pos.ne'
  exact_mod_cast h1

private lemma two_le_absNorm_finPlace_real {F : Type*} [Field F] [NumberField F]
    (w : FinPlace F) : (2 : ℝ) ≤ (w.asIdeal.absNorm : ℝ) := by
  have h1 : 1 < w.asIdeal.absNorm := by
    rw [w.absNorm_eq]
    exact one_lt_pow₀ w.resPrime.property.one_lt w.f_pos.ne'
  have h2 : 2 ≤ w.asIdeal.absNorm := h1
  exact_mod_cast h2

private def maxWeight {R : Type*} [Fintype R] [Nonempty R] (m : R → ℕ) : ℕ :=
  (Finset.univ.image m).max' (Finset.univ_nonempty.image m)

private lemma le_maxWeight {R : Type*} [Fintype R] [Nonempty R] (m : R → ℕ) (i : R) :
    m i ≤ maxWeight m :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem m (Finset.mem_univ i))

private lemma one_le_maxWeight {R : Type*} [Fintype R] [Nonempty R]
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) : 1 ≤ maxWeight m :=
  (hm_pos (Classical.arbitrary R)).trans (le_maxWeight m _)

private def prodWeight {R : Type*} [Fintype R] (m : R → ℕ) : ℕ :=
  ∏ i : R, m i

private lemma one_le_prodWeight {R : Type*} [Fintype R]
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) : 1 ≤ prodWeight m := by
  unfold prodWeight
  have h : (∏ _i : R, (1 : ℕ)) ≤ ∏ i : R, m i := by
    gcongr with i _
    exact hm_pos i
  simpa using h

private lemma sum_rayWeight_lower_l1 {R : Type*} [Fintype R] [Nonempty R]
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) (n : R → ℕ) :
    ((∑ i : R, n i : ℕ) : ℝ) / (maxWeight m : ℝ) ≤
      ∑ i : R, (n i : ℝ) / (m i : ℝ) := by
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmi_pos : (0 : ℝ) < (m i : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (hm_pos i))
  have hmi_le : (m i : ℝ) ≤ (maxWeight m : ℝ) := by exact_mod_cast le_maxWeight m i
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmi_pos hmi_le

private lemma higherWeight_gap {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {n : R → ℕ} (hn_M : n ∈ M_mult) (hn_fan : IsFanSupported fan n) (hn_ne0 : n ≠ 0)
    (hn_not_w1 : n ∉ weightOneVecs fan m M_mult) :
    1 + 1 / (prodWeight m : ℝ) ≤ ∑ i : R, (n i : ℝ) / (m i : ℝ) := by
  have hge1_q : (1 : ℚ) ≤ ∑ i : R, (n i : ℚ) / (m i : ℚ) := hM.weight_ge_one hn_M hn_ne0
  have hne1_q : (∑ i : R, (n i : ℚ) / (m i : ℚ)) ≠ 1 := by
    intro heq1
    exact hn_not_w1 ((mem_weightOneVecs_iff fan hm_pos M_mult n).mpr ⟨hn_M, hn_fan, heq1⟩)
  have hgt1_q : (1 : ℚ) < ∑ i : R, (n i : ℚ) / (m i : ℚ) :=
    lt_of_le_of_ne hge1_q hne1_q.symm
  let P : ℕ := prodWeight m
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one (one_le_prodWeight hm_pos)
  have hdvd : ∀ i : R, m i ∣ P := fun i =>
    Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  let K_i (i : R) : ℕ := P / m i
  have hmul_i : ∀ i : R, m i * K_i i = P := fun i => Nat.mul_div_cancel' (hdvd i)
  have hsum_P_q : (P : ℚ) * (∑ i : R, (n i : ℚ) / (m i : ℚ)) =
      ((∑ i : R, n i * K_i i : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmi_ne : (m i : ℚ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (hm_pos i)).ne'
    have hPi : (P : ℚ) = (m i : ℚ) * (K_i i : ℚ) := by exact_mod_cast (hmul_i i).symm
    rw [hPi]
    push_cast
    field_simp [hmi_ne]
  have hP_lt_q : (P : ℚ) < ((∑ i : R, n i * K_i i : ℕ) : ℚ) := by
    calc
      (P : ℚ) = (P : ℚ) * 1 := (mul_one _).symm
      _ < (P : ℚ) * (∑ i : R, (n i : ℚ) / (m i : ℚ)) :=
        mul_lt_mul_of_pos_left hgt1_q (by exact_mod_cast hP_pos)
      _ = ((∑ i : R, n i * K_i i : ℕ) : ℚ) := hsum_P_q
  have hP_lt_nat : P < ∑ i : R, n i * K_i i := by exact_mod_cast hP_lt_q
  have hP_le_nat : P + 1 ≤ ∑ i : R, n i * K_i i := hP_lt_nat
  have hsum_P_r : (P : ℝ) * (∑ i : R, (n i : ℝ) / (m i : ℝ)) =
      ((∑ i : R, n i * K_i i : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmi_ne : (m i : ℝ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (hm_pos i)).ne'
    have hPi : (P : ℝ) = (m i : ℝ) * (K_i i : ℝ) := by exact_mod_cast (hmul_i i).symm
    rw [hPi]
    push_cast
    field_simp [hmi_ne]
  have hP_pos_r : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hle_r : ((P + 1 : ℕ) : ℝ) ≤ (P : ℝ) * (∑ i : R, (n i : ℝ) / (m i : ℝ)) := by
    rw [hsum_P_r]
    exact_mod_cast hP_le_nat
  rw [Nat.cast_add, Nat.cast_one] at hle_r
  have hdiv := (div_le_iff₀ hP_pos_r).mpr
    (by linarith : (P : ℝ) + 1 ≤ (∑ i : R, (n i : ℝ) / (m i : ℝ)) * (P : ℝ))
  calc
    1 + 1 / (P : ℝ) = ((P : ℝ) + 1) / (P : ℝ) := by field_simp [hP_pos_r.ne']
    _ ≤ ∑ i : R, (n i : ℝ) / (m i : ℝ) := hdiv

private lemma sum_geometric_aux {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, r ^ k) ≤ (1 - r)⁻¹ :=
  (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq ▸
    (hasSum_geometric_of_lt_one hr0 hr1).summable.sum_le_tsum (Finset.range N)
      (fun _ _ => pow_nonneg hr0 _)

private lemma finset_cone_geom_sum_le {R : Type*} [Fintype R] [DecidableEq R]
    (τ : Finset R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (F : Finset {n : R → ℕ // ∀ i : R, n i ≠ 0 → i ∈ τ}) :
    (∑ x ∈ F, r ^ (∑ i : R, x.1 i)) ≤ ((1 - r)⁻¹) ^ τ.card := by
  let N : ℕ := F.sup (fun x => ∑ i : R, x.1 i) + 1
  let box : Finset (↥τ → ℕ) := Fintype.piFinset fun _ : ↥τ => Finset.range N
  let toBox (x : {n : R → ℕ // ∀ i : R, n i ≠ 0 → i ∈ τ}) : ↥τ → ℕ :=
    fun i => x.1 i.1
  have htoBox_inj : Function.Injective toBox := by
    intro a b h
    apply Subtype.ext; funext i
    by_cases hi : i ∈ τ
    · exact congrFun h ⟨i, hi⟩
    · have ha0 : a.1 i = 0 := by by_contra hne; exact hi (a.2 i hne)
      have hb0 : b.1 i = 0 := by by_contra hne; exact hi (b.2 i hne)
      rw [ha0, hb0]
  have hmaps : ∀ x ∈ F, toBox x ∈ box := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have h1 : x.1 i.1 ≤ ∑ j : R, x.1 j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.1)
    have h2 : (∑ j : R, x.1 j) ≤ F.sup (fun y => ∑ j : R, y.1 j) :=
      Finset.le_sup (f := fun y : {n : R → ℕ // ∀ j : R, n j ≠ 0 → j ∈ τ} => ∑ j : R, y.1 j) hx
    dsimp only [toBox, N]
    omega
  have hsum_eq : ∀ x : {n : R → ℕ // ∀ i : R, n i ≠ 0 → i ∈ τ},
      r ^ (∑ i : R, x.1 i) = ∏ i : ↥τ, r ^ (toBox x i) := by
    intro x
    rw [Finset.prod_pow_eq_pow_sum]
    refine congrArg (fun n : ℕ => r ^ n) ?_
    have hsub : (∑ i : R, x.1 i) = ∑ i ∈ τ, x.1 i := by
      refine (Finset.sum_subset (Finset.subset_univ τ) fun i _ hi_not => ?_).symm
      by_contra hne; exact hi_not (x.2 i hne)
    rw [hsub]
    exact (Finset.sum_coe_sort τ (fun i => x.1 i)).symm
  calc
    (∑ x ∈ F, r ^ (∑ i : R, x.1 i))
      = ∑ x ∈ F, ∏ i : ↥τ, r ^ (toBox x i) :=
        Finset.sum_congr rfl fun x _ => hsum_eq x
    _ = ∑ f ∈ F.image toBox, ∏ i : ↥τ, r ^ (f i) :=
        (Finset.sum_image (f := fun f : ↥τ → ℕ => ∏ i : ↥τ, r ^ (f i))
          fun a _ b _ h => htoBox_inj h).symm
    _ ≤ ∑ f ∈ box, ∏ i : ↥τ, r ^ (f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg hr0 _)
    _ = ∏ _i : ↥τ, ∑ k ∈ Finset.range N, r ^ k := by
        dsimp only [box]
        rw [← Finset.prod_univ_sum]
    _ ≤ ∏ _i : ↥τ, (1 - r)⁻¹ := by
        gcongr with _ _
        exact sum_geometric_aux hr0 hr1 _
    _ = ((1 - r)⁻¹) ^ τ.card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private lemma summable_discFiber_geom {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : FinPlace K) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let B_cone : ℝ := ∑ τ ∈ fan.maxCones, ((1 - r)⁻¹) ^ τ.card
    Summable (fun c : ↥(DiscToricFiber fan v) =>
      r ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i)) ∧
    (∑' c : ↥(DiscToricFiber fan v),
      r ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i)) ≤ B_cone := by
  intro B_cone
  have hfin_le : ∀ F : Finset ↥(DiscToricFiber fan v),
      (∑ c ∈ F, r ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i)) ≤ B_cone := by
    intro F
    have hcover : ∀ c ∈ F,
        r ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i) ≤
          ∑ τ ∈ fan.maxCones,
            if ∀ i : R, (discFiberEquivRayVec fan v c).1 i ≠ 0 → i ∈ τ then
              r ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i)
            else 0 := by
      intro c _
      obtain ⟨τ₀, hτ₀, hsupp₀⟩ := (discFiberEquivRayVec fan v c).2.1
      let g_τ (τ : Finset R) : ℝ :=
        if ∀ i : R, (discFiberEquivRayVec fan v c).1 i ≠ 0 → i ∈ τ then
          r ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i)
        else 0
      have hg_τ₀ : g_τ τ₀ = r ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i) :=
        ite_eq_left hsupp₀
      conv_lhs => rw [← hg_τ₀]
      change g_τ τ₀ ≤ ∑ τ ∈ fan.maxCones, g_τ τ
      exact Finset.single_le_sum (f := g_τ)
        (fun τ _ => by dsimp only [g_τ]; split_ifs; exacts [pow_nonneg hr0 _, le_rfl])
        hτ₀
    refine (Finset.sum_le_sum hcover).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← Finset.sum_filter]
    let F_τ := F.filter fun c => ∀ i : R, (discFiberEquivRayVec fan v c).1 i ≠ 0 → i ∈ τ
    let emb (c : ↥F_τ) : {n : R → ℕ // ∀ i : R, n i ≠ 0 → i ∈ τ} :=
      ⟨(discFiberEquivRayVec fan v c.1).1, (Finset.mem_filter.mp c.2).2⟩
    have hemb_inj : Function.Injective emb := by
      intro a b h
      have hval : (discFiberEquivRayVec fan v a.1).1 = (discFiberEquivRayVec fan v b.1).1 :=
        congrArg (fun z : {n : R → ℕ // ∀ i : R, n i ≠ 0 → i ∈ τ} => z.1) h
      have h1 : discFiberEquivRayVec fan v a.1 = discFiberEquivRayVec fan v b.1 :=
        Subtype.ext hval
      exact Subtype.ext ((discFiberEquivRayVec fan v).injective h1)
    have hrew : (∑ c ∈ F_τ, r ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i)) =
        ∑ x ∈ Finset.univ.image emb, r ^ (∑ i : R, x.1 i) := by
      rw [Finset.sum_image
        (f := fun x : {n : R → ℕ // ∀ i : R, n i ≠ 0 → i ∈ τ} => r ^ (∑ i : R, x.1 i))
        (fun a _ b _ h => hemb_inj h), ← Finset.sum_coe_sort F_τ]
    rw [hrew]
    exact finset_cone_geom_sum_le τ hr0 hr1 _
  have hsum := summable_of_sum_le (fun _ => pow_nonneg hr0 _) hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

private def localMIndicator {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (M_mult : Set (R → ℕ)) (S : Set (Place K))
    (v : FinPlace K) (c : ↥(DiscToricFiber fan v)) : ℝ :=
  if Place.fin v ∉ S then
    if (discFiberEquivRayVec fan v c).1 ∈ M_mult then 1 else 0
  else 1

private lemma localMIndicator_zero {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    (S : Set (Place K)) (v : FinPlace K) :
    localMIndicator fan M_mult S v 0 = 1 := by
  unfold localMIndicator
  rw [discFiberEquivRayVec_zero]
  simp [hM.zero_mem]

private lemma localMIndicator_bounds {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (M_mult : Set (R → ℕ)) (S : Set (Place K))
    (v : FinPlace K) (c : ↥(DiscToricFiber fan v)) :
    0 ≤ localMIndicator fan M_mult S v c ∧ localMIndicator fan M_mult S v c ≤ 1 := by
  unfold localMIndicator
  split_ifs <;> norm_num

private lemma sphericalMIndicator_eq_prod {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    (S : Set (Place K)) (x : ArchToricSpace fan) (d : DiscToricSpace fan) :
    sphericalMIndicator fan M_mult S (x, d) =
      ∏ v ∈ d.support, localMIndicator fan M_mult S v (d v) := by
  unfold sphericalMIndicator
  by_cases hall : ∀ v : FinPlace K, Place.fin v ∉ S →
      cocharRayMult fan (cocharIntOfCone fan (d v).1) ∈ M_mult
  · rw [ite_eq_left hall]
    symm
    refine Finset.prod_eq_one fun v _ => ?_
    unfold localMIndicator
    by_cases hv : Place.fin v ∉ S
    · rw [ite_eq_left hv]
      have hm_v : (discFiberEquivRayVec fan v (d v)).1 ∈ M_mult := hall v hv
      exact ite_eq_left hm_v
    · exact ite_eq_right hv
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨v₀, hv₀_not_S, hv₀_not_M⟩ := hall
    have hv₀_supp : v₀ ∈ d.support := by
      rw [DFinsupp.mem_support_iff]
      intro hd0
      rw [hd0] at hv₀_not_M
      have h0 : cocharRayMult fan (cocharIntOfCone fan (0 : ↥(DiscToricFiber fan v₀)).1) = 0 :=
        discFiberEquivRayVec_zero fan v₀
      rw [h0] at hv₀_not_M
      exact hv₀_not_M hM.zero_mem
    symm
    refine Finset.prod_eq_zero hv₀_supp ?_
    unfold localMIndicator
    have hv₀_not_M' : (discFiberEquivRayVec fan v₀ (d v₀)).1 ∉ M_mult := hv₀_not_M
    rw [ite_eq_left hv₀_not_S, ite_eq_right hv₀_not_M']

private def localDiscTerm {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ))
    (S : Set (Place K)) (v : FinPlace K) (s : ℂ) (χ : SphericalToricChar fan)
    (c : ↥(DiscToricFiber fan v)) : ℂ :=
  (localMIndicator fan M_mult S v c : ℂ) *
    ((Real.exp (finLocalLogHeight fan m v c) : ℝ) : ℂ) ^ (-s) *
    sphericalAddChar (-χ) (0, DFinsupp.single v c)

private lemma localDiscTerm_zero {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    (S : Set (Place K)) (v : FinPlace K) (s : ℂ) (χ : SphericalToricChar fan) :
    localDiscTerm fan m M_mult S v s χ 0 = 1 := by
  unfold localDiscTerm
  rw [localMIndicator_zero fan hM, finLocalLogHeight_zero, Real.exp_zero, DFinsupp.single_zero,
    Complex.ofReal_one, one_mul, Complex.one_cpow, one_mul]
  exact (sphericalAddChar (-χ)).map_zero_eq_one

private lemma norm_localDiscTerm_eq {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ))
    (S : Set (Place K)) (v : FinPlace K) (s : ℂ) (χ : SphericalToricChar fan)
    (c : ↥(DiscToricFiber fan v)) :
    ‖localDiscTerm fan m M_mult S v s χ c‖ =
      localMIndicator fan M_mult S v c *
        (v.asIdeal.absNorm : ℝ) ^
          (-(s.re / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ)) *
            ∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ))) := by
  unfold localDiscTerm
  have hM_bd := localMIndicator_bounds fan M_mult S v c
  have hexp_pos : 0 < Real.exp (finLocalLogHeight fan m v c) := Real.exp_pos _
  have hqv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) :=
    zero_lt_one.trans (one_lt_absNorm_finPlace_real v)
  rw [norm_mul, norm_mul, norm_sphericalAddChar, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hM_bd.1,
    Complex.norm_cpow_eq_rpow_re_of_pos hexp_pos, Complex.neg_re]
  congr 1
  rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp, finLocalLogHeight_eq_rayVec,
    Real.rpow_def_of_pos hqv_pos]
  congr 1
  ring

private lemma localDiscTerm_majorant {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (M_mult : Set (R → ℕ)) (S : Set (Place K)) (v : FinPlace K)
    {σ_0 : ℝ} (hσ0 : 0 < σ_0) {s : ℂ} (hs : σ_0 ≤ s.re) (χ : SphericalToricChar fan)
    (c : ↥(DiscToricFiber fan v)) :
    let r_0 : ℝ :=
      (2 : ℝ) ^ (-(σ_0 / ((Module.finrank K E : ℝ) * (maxWeight m : ℝ))))
    0 ≤ r_0 ∧ r_0 < 1 ∧
      ‖localDiscTerm fan m M_mult S v s χ c‖ ≤
        r_0 ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i) := by
  intro r_0
  have hd_pos : (0 : ℝ) < (Module.finrank K E : ℝ) := by exact_mod_cast Module.finrank_pos
  have hmax_pos : (0 : ℝ) < (maxWeight m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (one_le_maxWeight hm_pos))
  have hexp_pos : 0 < σ_0 / ((Module.finrank K E : ℝ) * (maxWeight m : ℝ)) :=
    div_pos hσ0 (mul_pos hd_pos hmax_pos)
  have hr0_nn : 0 ≤ r_0 := Real.rpow_nonneg (by norm_num) _
  have hr0_lt1 : r_0 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨hr0_nn, hr0_lt1, ?_⟩
  rw [norm_localDiscTerm_eq]
  have hM_bd := localMIndicator_bounds fan M_mult S v c
  have hqv_ge2 := two_le_absNorm_finPlace_real v
  have hqv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
  have he_le : ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ) ≤ (Module.finrank K E : ℝ) := by
    have h1 : (chosenFinAbove K E v).relE (algebraMap K E) ≤ Module.finrank K E := by
      let w_ab : Place.Above (algebraMap K E) (.fin v) :=
        ⟨.fin (chosenFinAbove K E v),
          by rw [Place.comap_fin, chosenFinAbove_comap]⟩
      have hdeg_le : w_ab.1.relDeg (algebraMap K E) ≤ Module.finrank K E := by
        rw [← Place.sum_relDeg K E (.fin v)]
        exact Finset.single_le_sum (f := fun w : Place.Above (algebraMap K E) (.fin v) =>
          w.1.relDeg (algebraMap K E)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w_ab)
      have hdeg_eq : w_ab.1.relDeg (algebraMap K E) =
          (chosenFinAbove K E v).relE (algebraMap K E) *
            (chosenFinAbove K E v).relF (algebraMap K E) :=
        FinPlace.relDeg_fin (algebraMap K E) (chosenFinAbove K E v)
      rw [hdeg_eq] at hdeg_le
      exact (Nat.le_mul_of_pos_right _ ((chosenFinAbove K E v).relF_pos (algebraMap K E))).trans
        hdeg_le
    exact_mod_cast h1
  have he_pos : (0 : ℝ) < ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ) :=
    Nat.cast_pos.mpr ((chosenFinAbove K E v).relE_pos (algebraMap K E))
  have hw_ge := sum_rayWeight_lower_l1 hm_pos (discFiberEquivRayVec fan v c).1
  have hw_nn : 0 ≤ ∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ)) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hexp_ge :
      (σ_0 / ((Module.finrank K E : ℝ) * (maxWeight m : ℝ))) *
        ((∑ i : R, (discFiberEquivRayVec fan v c).1 i : ℕ) : ℝ) ≤
      (s.re / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ)) *
        ∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ)) := by
    have h1 : σ_0 / (Module.finrank K E : ℝ) ≤
        s.re / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ) :=
      (div_le_div_of_nonneg_left hσ0.le he_pos he_le).trans
        (div_le_div_of_nonneg_right hs he_pos.le)
    calc
      (σ_0 / ((Module.finrank K E : ℝ) * (maxWeight m : ℝ))) *
          ((∑ i : R, (discFiberEquivRayVec fan v c).1 i : ℕ) : ℝ)
        = (σ_0 / (Module.finrank K E : ℝ)) *
            (((∑ i : R, (discFiberEquivRayVec fan v c).1 i : ℕ) : ℝ) / (maxWeight m : ℝ)) := by
          ring
      _ ≤ (s.re / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ)) *
            ∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ)) :=
          mul_le_mul h1 hw_ge (div_nonneg (Nat.cast_nonneg _) hmax_pos.le)
            (div_nonneg (hσ0.le.trans hs) he_pos.le)
  have hrpow_le :
      (v.asIdeal.absNorm : ℝ) ^
        (-(s.re / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ)) *
          ∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ))) ≤
      r_0 ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i) := by
    have hqv_to_2 :
        (v.asIdeal.absNorm : ℝ) ^
          (-(s.re / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ)) *
            ∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ))) ≤
        (2 : ℝ) ^
          (-(s.re / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ)) *
            ∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ))) := by
      have hneg_nn : 0 ≤ (s.re / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ)) *
          ∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ)) :=
        mul_nonneg (div_nonneg (hσ0.le.trans hs) he_pos.le) hw_nn
      rw [neg_mul, Real.rpow_neg hqv_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hqv_ge2 hneg_nn)
    refine hqv_to_2.trans ?_
    dsimp only [r_0]
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hqv_pos.le _) hM_bd.2).trans hrpow_le

private def localDiscFactor {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ))
    (S : Set (Place K)) (v : FinPlace K) (s : ℂ) (χ : SphericalToricChar fan) : ℂ :=
  ∑' c : ↥(DiscToricFiber fan v), localDiscTerm fan m M_mult S v s χ c

private lemma differentiableOn_and_norm_localDiscFactor {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (M_mult : Set (R → ℕ)) (S : Set (Place K)) (v : FinPlace K) (χ : SphericalToricChar fan) :
    DifferentiableOn ℂ (fun s => localDiscFactor fan m M_mult S v s χ) {s : ℂ | 0 < s.re} ∧
      ∀ {σ_0 : ℝ}, 0 < σ_0 →
        let r_0 : ℝ :=
          (2 : ℝ) ^ (-(σ_0 / ((Module.finrank K E : ℝ) * (maxWeight m : ℝ))))
        let B_loc : ℝ := (∑ τ ∈ fan.maxCones, ((1 - r_0)⁻¹) ^ τ.card) + 1
        0 < B_loc ∧
          ∀ {s : ℂ}, σ_0 ≤ s.re →
            Summable (fun c : ↥(DiscToricFiber fan v) =>
              ‖localDiscTerm fan m M_mult S v s χ c‖) ∧
            ‖localDiscFactor fan m M_mult S v s χ‖ ≤ B_loc := by
  have hbound : ∀ {σ_0 : ℝ}, 0 < σ_0 →
      let r_0 : ℝ :=
        (2 : ℝ) ^ (-(σ_0 / ((Module.finrank K E : ℝ) * (maxWeight m : ℝ))))
      let B_loc : ℝ := (∑ τ ∈ fan.maxCones, ((1 - r_0)⁻¹) ^ τ.card) + 1
      0 < B_loc ∧
        ∀ {s : ℂ}, σ_0 ≤ s.re →
          Summable (fun c : ↥(DiscToricFiber fan v) =>
            ‖localDiscTerm fan m M_mult S v s χ c‖) ∧
          ‖localDiscFactor fan m M_mult S v s χ‖ ≤ B_loc := by
    intro σ_0 hσ0 r_0 B_loc
    have hr0_spec := localDiscTerm_majorant fan hm_pos M_mult S v hσ0
      (s := (σ_0 : ℂ)) (by simp) χ 0
    obtain ⟨hsum_g, htsum_g⟩ := summable_discFiber_geom fan v hr0_spec.1 hr0_spec.2.1
    have hBloc_pos : 0 < B_loc := by
      have : 0 ≤ ∑ τ ∈ fan.maxCones, ((1 - r_0)⁻¹) ^ τ.card :=
        Finset.sum_nonneg fun τ _ => pow_nonneg (inv_nonneg.mpr (by linarith [hr0_spec.2.1])) _
      dsimp only [B_loc]; linarith
    refine ⟨hBloc_pos, fun {s} hs => ?_⟩
    have hsum_term : Summable (fun c : ↥(DiscToricFiber fan v) =>
        ‖localDiscTerm fan m M_mult S v s χ c‖) :=
      hsum_g.of_nonneg_of_le (fun _ => norm_nonneg _) fun c =>
        (localDiscTerm_majorant fan hm_pos M_mult S v hσ0 hs χ c).2.2
    refine ⟨hsum_term, ?_⟩
    unfold localDiscFactor
    calc
      ‖∑' c : ↥(DiscToricFiber fan v), localDiscTerm fan m M_mult S v s χ c‖
        ≤ ∑' c : ↥(DiscToricFiber fan v), ‖localDiscTerm fan m M_mult S v s χ c‖ :=
          norm_tsum_le_tsum_norm hsum_term
      _ ≤ ∑' c : ↥(DiscToricFiber fan v), r_0 ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i) :=
          hsum_term.tsum_le_tsum
            (fun c => (localDiscTerm_majorant fan hm_pos M_mult S v hσ0 hs χ c).2.2) hsum_g
      _ ≤ B_loc := by dsimp only [B_loc]; linarith
  refine ⟨?_, hbound⟩
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  let σ_0 : ℝ := s₀.re / 2
  have hσ0_pos : 0 < σ_0 := half_pos hs₀_pos
  let U_0 : Set ℂ := {s : ℂ | σ_0 < s.re}
  have hU0_open : IsOpen U_0 := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_in : s₀ ∈ U_0 := by change s₀.re / 2 < s₀.re; linarith
  let r_0 : ℝ := (2 : ℝ) ^ (-(σ_0 / ((Module.finrank K E : ℝ) * (maxWeight m : ℝ))))
  have hr0_spec := localDiscTerm_majorant fan hm_pos M_mult S v hσ0_pos
    (s := (σ_0 : ℂ)) (by simp) χ 0
  obtain ⟨hsum_g, _⟩ := summable_discFiber_geom fan v hr0_spec.1 hr0_spec.2.1
  have hloc_unif : TendstoLocallyUniformlyOn
      (fun (F : Finset ↥(DiscToricFiber fan v)) (s : ℂ) =>
        ∑ c ∈ F, localDiscTerm fan m M_mult S v s χ c)
      (fun s : ℂ => localDiscFactor fan m M_mult S v s χ) atTop U_0 := by
    unfold localDiscFactor
    exact tendstoUniformlyOn_tsum hsum_g
      (fun c s hs => (localDiscTerm_majorant fan hm_pos M_mult S v hσ0_pos (le_of_lt hs) χ c).2.2)
      |>.tendstoLocallyUniformlyOn
  have hdiff_U0 : DifferentiableOn ℂ (fun s => localDiscFactor fan m M_mult S v s χ) U_0 := by
    refine hloc_unif.differentiableOn (Eventually.of_forall fun F => ?_) hU0_open
    intro s _
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.fun_sum fun c _ => ?_)
    unfold localDiscTerm
    have hexp_ne : ((Real.exp (finLocalLogHeight fan m v c) : ℝ) : ℂ) ≠ 0 :=
      by exact_mod_cast (Real.exp_pos _).ne'
    have hfn : (fun z : ℂ =>
        (localMIndicator fan M_mult S v c : ℂ) *
          ((Real.exp (finLocalLogHeight fan m v c) : ℝ) : ℂ) ^ (-z) *
          sphericalAddChar (-χ) (0, DFinsupp.single v c)) =
        fun z : ℂ =>
          ((localMIndicator fan M_mult S v c : ℂ) *
            sphericalAddChar (-χ) (0, DFinsupp.single v c)) *
            Complex.exp ((-z) * Complex.log ((Real.exp (finLocalLogHeight fan m v c) : ℝ) : ℂ)) := by
      funext z
      rw [Complex.cpow_def_of_ne_zero hexp_ne]
      ring_nf
    rw [hfn]
    exact (((differentiableAt_id.neg).mul_const _).cexp).const_mul _
  exact (hdiff_U0.differentiableAt (hU0_open.mem_nhds hs₀_in)).differentiableWithinAt

private def localOrbitDen {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (v : FinPlace K) (s : ℂ)
    (χ : SphericalToricChar fan) : ℂ :=
  ∏ u : FinPlace.Above (algebraMap K (orbitFixedField O)) v,
    (orbitPullbackChar h_aniso O χ).eulerDen u.1 s

private def localAllDen {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    (v : FinPlace K) (s : ℂ) (χ : SphericalToricChar fan) : ℂ :=
  ∏ O : WeightOneOrbit fan hm_pos hm_gal hM, localOrbitDen h_aniso O v s χ

private def localRegEuler {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    (S : Set (Place K)) (v : FinPlace K) (s : ℂ) (χ : SphericalToricChar fan) : ℂ :=
  localDiscFactor fan m M_mult S v s χ * localAllDen h_aniso hm_pos hm_gal hM v s χ

private def globalRegEuler {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    (S : Set (Place K)) (s : ℂ) (χ : SphericalToricChar fan) : ℂ :=
  ∏' v : FinPlace K, localRegEuler h_aniso hm_pos hm_gal hM S v s χ

private lemma differentiable_localAllDen {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    (v : FinPlace K) (χ : SphericalToricChar fan) :
    Differentiable ℂ (fun s => localAllDen h_aniso hm_pos hm_gal hM v s χ) := by
  intro s
  unfold localAllDen localOrbitDen
  refine DifferentiableAt.fun_finsetProd fun O _ =>
    DifferentiableAt.fun_finsetProd fun u _ =>
      ((orbitPullbackChar h_aniso O χ).analyticAt_eulerDen u.1 s).differentiableAt

private lemma norm_localAllDen_le_of_re_nonneg {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    (v : FinPlace K) {s : ℂ} (hs : 0 ≤ s.re) (χ : SphericalToricChar fan) :
    ‖localAllDen h_aniso hm_pos hm_gal hM v s χ‖ ≤
      (2 : ℝ) ^ (Fintype.card (WeightOneOrbit fan hm_pos hm_gal hM) * Module.finrank K E) := by
  unfold localAllDen localOrbitDen
  rw [Complex.norm_prod]
  have h1 : (∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
      ‖∏ u : FinPlace.Above (algebraMap K (orbitFixedField O)) v,
        (orbitPullbackChar h_aniso O χ).eulerDen u.1 s‖) ≤
      ∏ _O : WeightOneOrbit fan hm_pos hm_gal hM, (2 : ℝ) ^ Module.finrank K E := by
    gcongr with O _
    rw [Complex.norm_prod]
    have hcard_u : Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v) ≤
        Module.finrank K E := by
      have hsub : Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v) ≤
          Module.finrank K (orbitFixedField O) := by
        have hsum := Place.sum_relDeg K (orbitFixedField O) (.fin v)
        let emb : FinPlace.Above (algebraMap K (orbitFixedField O)) v →
            Place.Above (algebraMap K (orbitFixedField O)) (.fin v) :=
          fun u => ⟨.fin u.1, by rw [Place.comap_fin, u.2]⟩
        have hemb_inj : Function.Injective emb := fun a b h =>
          Subtype.ext (Place.fin.inj (congrArg Subtype.val h))
        calc
          Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v)
            = (Finset.univ.image emb).card := by
                rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
          _ = ∑ _w ∈ Finset.univ.image emb, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ w ∈ Finset.univ.image emb, w.1.relDeg (algebraMap K (orbitFixedField O)) :=
                Finset.sum_le_sum fun w _ =>
                  Place.relDeg_pos (algebraMap K (orbitFixedField O)) w.1
          _ ≤ ∑ w : Place.Above (algebraMap K (orbitFixedField O)) (.fin v),
                w.1.relDeg (algebraMap K (orbitFixedField O)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => Nat.zero_le _)
          _ = Module.finrank K (orbitFixedField O) := hsum
      have hdvd : Module.finrank K (orbitFixedField O) ≤ Module.finrank K E := by
        rw [← Module.finrank_mul_finrank K (orbitFixedField O) E]
        exact Nat.le_mul_of_pos_right _ Module.finrank_pos
      exact hsub.trans hdvd
    calc
      (∏ u : FinPlace.Above (algebraMap K (orbitFixedField O)) v,
        ‖(orbitPullbackChar h_aniso O χ).eulerDen u.1 s‖)
        ≤ ∏ _u : FinPlace.Above (algebraMap K (orbitFixedField O)) v, (2 : ℝ) := by
          gcongr with u _
          unfold SphericalGrossenchar.eulerDen
          have hterm := (orbitPullbackChar h_aniso O χ).norm_euler_term_le u.1 s
          have hrpow_le1 : (u.1.asIdeal.absNorm : ℝ) ^ (-s.re) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (one_lt_absNorm_finPlace_real u.1).le
              (by linarith)
          calc
            ‖(1 : ℂ) - (orbitPullbackChar h_aniso O χ).euler u.1 *
              (u.1.asIdeal.absNorm : ℂ) ^ (-s)‖
              ≤ ‖(1 : ℂ)‖ + ‖(orbitPullbackChar h_aniso O χ).euler u.1 *
                  (u.1.asIdeal.absNorm : ℂ) ^ (-s)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one]; linarith
            _ = 2 := by norm_num
      _ = (2 : ℝ) ^ Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v) := by
          rw [Finset.prod_const, Finset.card_univ]
      _ ≤ (2 : ℝ) ^ Module.finrank K E :=
          pow_le_pow_right₀ (by norm_num) hcard_u
  refine h1.trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

private lemma prod_one_sub_approx {ι : Type*} [DecidableEq ι] (J : Finset ι) (z : ι → ℂ) :
    ‖(∏ j ∈ J, (1 - z j)) - 1‖ ≤
      (∑ j ∈ J, ‖z j‖) * ∏ j ∈ J, (1 + ‖z j‖) ∧
    ‖(∏ j ∈ J, (1 - z j)) - 1 + ∑ j ∈ J, z j‖ ≤
      (∑ j ∈ J, ‖z j‖) ^ 2 * ∏ j ∈ J, (1 + ‖z j‖) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    set P := ∏ j ∈ J, (1 - z j)
    set sumJ := ∑ j ∈ J, z j
    set AJ := ∑ j ∈ J, ‖z j‖
    set prodJ := ∏ j ∈ J, (1 + ‖z j‖)
    have hprodJ_ge1 : 1 ≤ prodJ := by
      dsimp only [prodJ]
      have h : (∏ _j ∈ J, (1 : ℝ)) ≤ ∏ j ∈ J, (1 + ‖z j‖) := by
        gcongr with j _
        linarith [norm_nonneg (z j)]
      simpa using h
    have hAJ_nn : 0 ≤ AJ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    constructor
    · have hid1 : (1 - z a) * P - 1 = (1 - z a) * (P - 1) - z a := by ring
      rw [hid1]
      have h1 : ‖(1 - z a) * (P - 1) - z a‖ ≤ (1 + ‖z a‖) * ‖P - 1‖ + ‖z a‖ := by
        calc
          ‖(1 - z a) * (P - 1) - z a‖ ≤ ‖(1 - z a) * (P - 1)‖ + ‖z a‖ := norm_sub_le _ _
          _ = ‖1 - z a‖ * ‖P - 1‖ + ‖z a‖ := by rw [norm_mul]
          _ ≤ (1 + ‖z a‖) * ‖P - 1‖ + ‖z a‖ := by
              gcongr
              calc ‖(1 : ℂ) - z a‖ ≤ ‖(1 : ℂ)‖ + ‖z a‖ := norm_sub_le _ _
                _ = 1 + ‖z a‖ := by rw [norm_one]
      refine h1.trans ?_
      have h2 : (1 + ‖z a‖) * ‖P - 1‖ ≤ (1 + ‖z a‖) * (AJ * prodJ) :=
        mul_le_mul_of_nonneg_left ih.1 (by linarith [norm_nonneg (z a)])
      have h3 : ‖z a‖ ≤ ‖z a‖ * ((1 + ‖z a‖) * prodJ) :=
        le_mul_of_one_le_right (norm_nonneg _)
          (one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg (z a)]) hprodJ_ge1)
      nlinarith [norm_nonneg (z a)]
    · have hid2 : (1 - z a) * P - 1 + (z a + sumJ) = (P - 1 + sumJ) - z a * (P - 1) := by ring
      rw [hid2]
      have h1 : ‖(P - 1 + sumJ) - z a * (P - 1)‖ ≤ ‖P - 1 + sumJ‖ + ‖z a‖ * ‖P - 1‖ := by
        calc
          ‖(P - 1 + sumJ) - z a * (P - 1)‖ ≤ ‖P - 1 + sumJ‖ + ‖z a * (P - 1)‖ := norm_sub_le _ _
          _ = ‖P - 1 + sumJ‖ + ‖z a‖ * ‖P - 1‖ := by rw [norm_mul]
      refine h1.trans ?_
      have h2 : ‖P - 1 + sumJ‖ + ‖z a‖ * ‖P - 1‖ ≤ AJ ^ 2 * prodJ + ‖z a‖ * (AJ * prodJ) :=
        add_le_add ih.2 (mul_le_mul_of_nonneg_left ih.1 (norm_nonneg _))
      refine h2.trans ?_
      have h3 : AJ ^ 2 * prodJ + ‖z a‖ * (AJ * prodJ) ≤ (‖z a‖ + AJ) ^ 2 * prodJ := by
        have hsq : AJ ^ 2 + ‖z a‖ * AJ ≤ (‖z a‖ + AJ) ^ 2 := by
          nlinarith [norm_nonneg (z a), hAJ_nn]
        calc
          AJ ^ 2 * prodJ + ‖z a‖ * (AJ * prodJ) = (AJ ^ 2 + ‖z a‖ * AJ) * prodJ := by ring
          _ ≤ (‖z a‖ + AJ) ^ 2 * prodJ := mul_le_mul_of_nonneg_right hsq (by linarith)
      exact h3.trans
        (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (by linarith) (by linarith [norm_nonneg (z a)]))
          (sq_nonneg _))

private def regDomAbscissa {R : Type*} [Fintype R] (m : R → ℕ) : ℝ :=
  1 - min (1 / (4 * (prodWeight m : ℝ))) (1 / 6)

private lemma regDomAbscissa_bounds {R : Type*} [Fintype R]
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) :
    (5 / 6 : ℝ) ≤ regDomAbscissa m ∧ regDomAbscissa m < 1 := by
  unfold regDomAbscissa
  have hP_pos : (0 : ℝ) < (prodWeight m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (one_le_prodWeight hm_pos))
  have hmin_pos : 0 < min (1 / (4 * (prodWeight m : ℝ))) (1 / 6) :=
    lt_min (div_pos one_pos (by positivity)) (by norm_num)
  have hmin_le : min (1 / (4 * (prodWeight m : ℝ))) (1 / 6) ≤ 1 / 6 := min_le_right _ _
  constructor <;> linarith

private lemma exists_good_localRegEuler_bound {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (hS_bad : toricBadPlaces K E ⊆ S) :
    let δ_reg : ℝ := min (1 / (4 * (prodWeight m : ℝ))) (2 / 3)
    0 < δ_reg ∧
      ∃ C_reg : ℝ, 0 < C_reg ∧
        ∀ {v : FinPlace K}, Place.fin v ∉ S →
          ∀ {s : ℂ}, regDomAbscissa m ≤ s.re →
            ∀ χ : SphericalToricChar fan,
              ‖localRegEuler h_aniso hm_pos hm_gal hM S v s χ - 1‖ ≤
                C_reg * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
  intro δ_reg
  have hP_ge1 : (1 : ℝ) ≤ (prodWeight m : ℝ) := by exact_mod_cast one_le_prodWeight hm_pos
  have hP_pos : (0 : ℝ) < (prodWeight m : ℝ) := by linarith
  have hmax_pos : (0 : ℝ) < (maxWeight m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (one_le_maxWeight hm_pos))
  have hδ_pos : 0 < δ_reg := lt_min (div_pos one_pos (by positivity)) (by norm_num)
  refine ⟨hδ_pos, ?_⟩
  let r_tail : ℝ := (2 : ℝ) ^ (-(1 / (8 * (prodWeight m : ℝ) * (maxWeight m : ℝ))))
  have hrt_nn : 0 ≤ r_tail := Real.rpow_nonneg (by norm_num) _
  have hrt_lt1 : r_tail < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_neg_of_pos (div_pos one_pos (by positivity)))
  let C_tail : ℝ := ∑ τ ∈ fan.maxCones, ((1 - r_tail)⁻¹) ^ τ.card
  have hCt_nn : 0 ≤ C_tail :=
    Finset.sum_nonneg fun τ _ => pow_nonneg (inv_nonneg.mpr (by linarith)) _
  let B_max : ℕ := Fintype.card (WeightOneOrbit fan hm_pos hm_gal hM) * Module.finrank K E
  let C_reg : ℝ :=
    ((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) + (B_max : ℝ) +
      ((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) +
      (C_tail * ((B_max : ℝ) * (2 : ℝ) ^ B_max + 1)) + 1
  have hCreg_pos : 0 < C_reg := by
    have : 0 ≤ C_tail * ((B_max : ℝ) * (2 : ℝ) ^ B_max + 1) := by positivity
    dsimp only [C_reg]; positivity
  refine ⟨C_reg, hCreg_pos, fun {v} hv_good {s} hs_re χ => ?_⟩
  classical
  have hunr := hunr_of_not_mem_S hS_bad hv_good
  have he_v : (chosenFinAbove K E v).relE (algebraMap K E) = 1 :=
    hunr ⟨chosenFinAbove K E v, chosenFinAbove_comap K E v⟩
  have hdom_bd := regDomAbscissa_bounds hm_pos
  have hs_ge_56 : (5 / 6 : ℝ) ≤ s.re := hdom_bd.1.trans hs_re
  have hs_pos : 0 < s.re := by linarith
  have hqv_ge2 := two_le_absNorm_finPlace_real v
  have hqv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
  let W1_filt : Finset (R → ℕ) :=
    (weightOneVecs fan m M_mult).filter (fun n => IsDvInvariantFanVec fan v n)
  let W1_fin : Finset ↥(DiscToricFiber fan v) :=
    W1_filt.attach.image
      (fun n => (discFiberEquivRayVec fan v).symm ⟨n.1, (Finset.mem_filter.mp n.2).2⟩)
  have h0_not_W1 : (0 : ↥(DiscToricFiber fan v)) ∉ W1_fin := by
    intro hmem
    obtain ⟨n, _, hn_eq⟩ := Finset.mem_image.mp hmem
    have hval := congrArg (fun c => (discFiberEquivRayVec fan v c).1) hn_eq
    rw [(discFiberEquivRayVec fan v).apply_symm_apply, discFiberEquivRayVec_zero] at hval
    have hw1 := (mem_weightOneVecs_iff fan hm_pos M_mult n.1).mp (Finset.mem_filter.mp n.2).1
    rw [hval] at hw1
    have h0w : (∑ i : R, ((0 : R → ℕ) i : ℚ) / (m i : ℚ)) = 0 := by simp
    linarith [hw1.2.2]
  have hmem_W1_iff : ∀ c : ↥(DiscToricFiber fan v),
      c ∈ W1_fin ↔ (discFiberEquivRayVec fan v c).1 ∈ weightOneVecs fan m M_mult := by
    intro c
    constructor
    · intro hmem
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hmem
      rw [(discFiberEquivRayVec fan v).apply_symm_apply]
      exact (Finset.mem_filter.mp n.2).1
    · intro hw1
      have hmem_filt : (discFiberEquivRayVec fan v c).1 ∈ W1_filt :=
        Finset.mem_filter.mpr ⟨hw1, (discFiberEquivRayVec fan v c).2⟩
      refine Finset.mem_image.mpr
        ⟨⟨(discFiberEquivRayVec fan v c).1, hmem_filt⟩,
          Finset.mem_attach _ _, ?_⟩
      exact (discFiberEquivRayVec fan v).symm_apply_apply c
  let S_low : Finset ↥(DiscToricFiber fan v) := insert 0 W1_fin
  obtain ⟨_, hloc_bd⟩ := differentiableOn_and_norm_localDiscFactor fan hm_pos M_mult S v χ
  obtain ⟨_, hloc_s⟩ := hloc_bd hs_pos
  obtain ⟨hsum_norm_c, _⟩ := hloc_s (le_rfl : s.re ≤ s.re)
  have hsum_c : Summable (fun c : ↥(DiscToricFiber fan v) =>
      localDiscTerm fan m M_mult S v s χ c) := hsum_norm_c.of_norm
  let T_val : ℂ := ∑' c : ↥((S_low : Set ↥(DiscToricFiber fan v))ᶜ),
    localDiscTerm fan m M_mult S v s χ c.1
  have hA_split : localDiscFactor fan m M_mult S v s χ =
      1 + (∑ c ∈ W1_fin, localDiscTerm fan m M_mult S v s χ c) + T_val := by
    unfold localDiscFactor
    have h1 := Summable.sum_add_tsum_compl (s := S_low) hsum_c
    rw [← h1]
    dsimp only [S_low, T_val]
    rw [Finset.sum_insert h0_not_W1, localDiscTerm_zero fan hM]
  have hT_bound : ‖T_val‖ ≤ C_tail * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
    obtain ⟨hsum_rt, htsum_rt⟩ := summable_discFiber_geom fan v hrt_nn hrt_lt1
    have hsub_rt : Summable (fun c : ↥((S_low : Set ↥(DiscToricFiber fan v))ᶜ) =>
        r_tail ^ (∑ i : R, (discFiberEquivRayVec fan v c.1).1 i)) :=
      hsum_rt.comp_injective Subtype.val_injective
    have hterm_le : ∀ c : ↥((S_low : Set ↥(DiscToricFiber fan v))ᶜ),
        ‖localDiscTerm fan m M_mult S v s χ c.1‖ ≤
          (v.asIdeal.absNorm : ℝ) ^ (-(1 + 1 / (4 * (prodWeight m : ℝ)))) *
            r_tail ^ (∑ i : R, (discFiberEquivRayVec fan v c.1).1 i) := by
      intro c
      have hc_not_S : c.1 ∉ S_low := Finset.mem_coe.not.mp c.2
      have hc_ne0 : c.1 ≠ 0 := fun h => hc_not_S (by simp [S_low, h])
      have hc_not_W1 : (discFiberEquivRayVec fan v c.1).1 ∉ weightOneVecs fan m M_mult :=
        fun h => hc_not_S (Finset.mem_insert_of_mem ((hmem_W1_iff c.1).mpr h))
      rw [norm_localDiscTerm_eq, he_v, Nat.cast_one, div_one]
      unfold localMIndicator
      rw [ite_eq_left hv_good]
      by_cases hM_c : (discFiberEquivRayVec fan v c.1).1 ∈ M_mult
      · rw [ite_eq_left hM_c, one_mul]
        have hn_ne0 : (discFiberEquivRayVec fan v c.1).1 ≠ 0 := by
          intro h0
          apply hc_ne0
          apply (discFiberEquivRayVec fan v).injective
          apply Subtype.ext
          rw [h0, discFiberEquivRayVec_zero]
        have hgap := higherWeight_gap fan hm_pos hM hM_c
          (discFiberEquivRayVec fan v c.1).2.1 hn_ne0 hc_not_W1
        have hl1 := sum_rayWeight_lower_l1 hm_pos (discFiberEquivRayVec fan v c.1).1
        set w_c : ℝ := ∑ i : R, (((discFiberEquivRayVec fan v c.1).1 i : ℝ) / (m i : ℝ))
        set L_c : ℕ := ∑ i : R, (discFiberEquivRayVec fan v c.1).1 i
        have hs_ge_P : 1 - 1 / (4 * (prodWeight m : ℝ)) ≤ s.re := by
          have : min (1 / (4 * (prodWeight m : ℝ))) (1 / 6) ≤ 1 / (4 * (prodWeight m : ℝ)) :=
            min_le_left _ _
          unfold regDomAbscissa at hs_re
          linarith
        have hsplit_exp :
            (1 + 1 / (4 * (prodWeight m : ℝ))) +
              (1 / (8 * (prodWeight m : ℝ) * (maxWeight m : ℝ))) * (L_c : ℝ) ≤
            s.re * w_c := by
          have h1 : (1 - 3 / (8 * (prodWeight m : ℝ))) * (1 + 1 / (prodWeight m : ℝ)) ≤
              (1 - 3 / (8 * (prodWeight m : ℝ))) * w_c := by
            have hnn : 0 ≤ 1 - 3 / (8 * (prodWeight m : ℝ)) := by
              have : 3 / (8 * (prodWeight m : ℝ)) ≤ 3 / 8 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
              linarith
            exact mul_le_mul_of_nonneg_left hgap hnn
          have h2 : 1 + 1 / (4 * (prodWeight m : ℝ)) ≤
              (1 - 3 / (8 * (prodWeight m : ℝ))) * (1 + 1 / (prodWeight m : ℝ)) := by
            have hinv_le : (1 / (prodWeight m : ℝ)) ^ 2 ≤ 1 / (prodWeight m : ℝ) := by
              have hle1 : 1 / (prodWeight m : ℝ) ≤ 1 := div_le_self zero_le_one hP_ge1
              nlinarith [div_pos one_pos hP_pos]
            have hring : (1 - 3 / (8 * (prodWeight m : ℝ))) * (1 + 1 / (prodWeight m : ℝ)) =
                1 + 5 / (8 * (prodWeight m : ℝ)) - (3 / 8) * (1 / (prodWeight m : ℝ)) ^ 2 := by
              field_simp [hP_pos.ne']; ring
            have h58 : 5 / (8 * (prodWeight m : ℝ)) = (5 / 8) * (1 / (prodWeight m : ℝ)) := by ring
            have h14 : 1 / (4 * (prodWeight m : ℝ)) = (1 / 4) * (1 / (prodWeight m : ℝ)) := by ring
            linarith
          have h3 : (1 / (8 * (prodWeight m : ℝ))) * ((L_c : ℝ) / (maxWeight m : ℝ)) ≤
              (s.re - (1 - 3 / (8 * (prodWeight m : ℝ)))) * w_c := by
            have hcoef : 1 / (8 * (prodWeight m : ℝ)) ≤
                s.re - (1 - 3 / (8 * (prodWeight m : ℝ))) := by
              have : 1 - 1 / (4 * (prodWeight m : ℝ)) - (1 - 3 / (8 * (prodWeight m : ℝ))) =
                  1 / (8 * (prodWeight m : ℝ)) := by field_simp [hP_pos.ne']; ring
              linarith
            have hcoef_nn : 0 ≤ s.re - (1 - 3 / (8 * (prodWeight m : ℝ))) :=
              le_trans (by positivity) hcoef
            exact mul_le_mul hcoef hl1 (div_nonneg (Nat.cast_nonneg _) hmax_pos.le) hcoef_nn
          have hrew : (1 / (8 * (prodWeight m : ℝ) * (maxWeight m : ℝ))) * (L_c : ℝ) =
              (1 / (8 * (prodWeight m : ℝ))) * ((L_c : ℝ) / (maxWeight m : ℝ)) := by ring
          linarith
        calc
          (v.asIdeal.absNorm : ℝ) ^ (-s.re * w_c)
            ≤ (v.asIdeal.absNorm : ℝ) ^
                (-((1 + 1 / (4 * (prodWeight m : ℝ))) +
                  (1 / (8 * (prodWeight m : ℝ) * (maxWeight m : ℝ))) * (L_c : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_finPlace_real v).le
                (by linarith)
          _ = (v.asIdeal.absNorm : ℝ) ^ (-(1 + 1 / (4 * (prodWeight m : ℝ)))) *
                (v.asIdeal.absNorm : ℝ) ^
                  (-((1 / (8 * (prodWeight m : ℝ) * (maxWeight m : ℝ))) * (L_c : ℝ))) := by
              rw [neg_add, Real.rpow_add hqv_pos]
          _ ≤ (v.asIdeal.absNorm : ℝ) ^ (-(1 + 1 / (4 * (prodWeight m : ℝ)))) *
                r_tail ^ L_c := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hqv_pos.le _)
              have hnn_exp : 0 ≤ (1 / (8 * (prodWeight m : ℝ) * (maxWeight m : ℝ))) * (L_c : ℝ) :=
                by positivity
              have hq2 : (v.asIdeal.absNorm : ℝ) ^
                  (-((1 / (8 * (prodWeight m : ℝ) * (maxWeight m : ℝ))) * (L_c : ℝ))) ≤
                  (2 : ℝ) ^
                    (-((1 / (8 * (prodWeight m : ℝ) * (maxWeight m : ℝ))) * (L_c : ℝ))) := by
                rw [Real.rpow_neg hqv_pos.le, Real.rpow_neg (by norm_num)]
                exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                  (Real.rpow_le_rpow (by norm_num) hqv_ge2 hnn_exp)
              refine hq2.trans_eq ?_
              dsimp only [r_tail]
              rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]
              congr 1; ring
      · rw [ite_eq_right hM_c, zero_mul]
        positivity
    have hsum_sub_norm : Summable (fun c : ↥((S_low : Set ↥(DiscToricFiber fan v))ᶜ) =>
        ‖localDiscTerm fan m M_mult S v s χ c.1‖) :=
      hsum_norm_c.comp_injective Subtype.val_injective
    calc
      ‖T_val‖ ≤ ∑' c : ↥((S_low : Set ↥(DiscToricFiber fan v))ᶜ),
          ‖localDiscTerm fan m M_mult S v s χ c.1‖ :=
        norm_tsum_le_tsum_norm hsum_sub_norm
      _ ≤ ∑' c : ↥((S_low : Set ↥(DiscToricFiber fan v))ᶜ),
          (v.asIdeal.absNorm : ℝ) ^ (-(1 + 1 / (4 * (prodWeight m : ℝ)))) *
            r_tail ^ (∑ i : R, (discFiberEquivRayVec fan v c.1).1 i) :=
        hsum_sub_norm.tsum_le_tsum hterm_le (hsub_rt.mul_left _)
      _ = (v.asIdeal.absNorm : ℝ) ^ (-(1 + 1 / (4 * (prodWeight m : ℝ)))) *
          ∑' c : ↥((S_low : Set ↥(DiscToricFiber fan v))ᶜ),
            r_tail ^ (∑ i : R, (discFiberEquivRayVec fan v c.1).1 i) := tsum_mul_left
      _ ≤ (v.asIdeal.absNorm : ℝ) ^ (-(1 + 1 / (4 * (prodWeight m : ℝ)))) * C_tail := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hqv_pos.le _)
        have hsub_le_all :
            (∑' c : ↥((S_low : Set ↥(DiscToricFiber fan v))ᶜ),
              r_tail ^ (∑ i : R, (discFiberEquivRayVec fan v c.1).1 i)) ≤
              ∑' c : ↥(DiscToricFiber fan v),
                r_tail ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i) :=
          hsub_rt.tsum_le_of_sum_le fun F => by
            rw [← Finset.sum_image
              (f := fun c : ↥(DiscToricFiber fan v) =>
                r_tail ^ (∑ i : R, (discFiberEquivRayVec fan v c).1 i))
              (fun _ _ _ _ h => Subtype.ext h)]
            exact hsum_rt.sum_le_tsum _ (fun _ _ => pow_nonneg hrt_nn _)
        exact hsub_le_all.trans htsum_rt
      _ ≤ C_tail * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hCt_nn
        have : δ_reg ≤ 1 / (4 * (prodWeight m : ℝ)) := min_le_left _ _
        exact Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_finPlace_real v).le (by linarith)
  let Idx := Σ O : WeightOneOrbit fan hm_pos hm_gal hM,
    FinPlace.Above (algebraMap K (orbitFixedField O)) v
  let z (idx : Idx) : ℂ :=
    (orbitPullbackChar h_aniso idx.1 χ).euler idx.2.1 *
      (idx.2.1.asIdeal.absNorm : ℂ) ^ (-s)
  let I_1 : Finset Idx :=
    Finset.univ.filter fun idx : Idx => idx.2.1.relF (algebraMap K (orbitFixedField idx.1)) = 1
  have hW1_eq_S1 :
      (∑ c ∈ W1_fin, localDiscTerm fan m M_mult S v s χ c) = ∑ idx ∈ I_1, z idx := by
    let actW : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
      weightOneMulAction fan hm_pos hm_gal hM
    let sW : Setoid ↥(weightOneVecs fan m M_mult) := @MulAction.orbitRel Gal(E/K) _ _ actW
    have hterm_W1 : ∀ c ∈ W1_fin,
        localDiscTerm fan m M_mult S v s χ c =
          (v.asIdeal.absNorm : ℂ) ^ (-s) *
            sphericalAddChar (-χ) (0, DFinsupp.single v c) := by
      intro c hc
      have hw1 := (hmem_W1_iff c).mp hc
      have hw1_prop := (mem_weightOneVecs_iff fan hm_pos M_mult _).mp hw1
      unfold localDiscTerm localMIndicator
      rw [ite_eq_left hv_good, ite_eq_left hw1_prop.1, Complex.ofReal_one, one_mul]
      congr 1
      have hw_r : (∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ))) = 1 := by
        have hq : ((∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℚ) / (m i : ℚ)) : ℚ) : ℝ) = 1 := by
          exact_mod_cast hw1_prop.2.2
        simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast] using hq
      rw [finLocalLogHeight_eq_rayVec, he_v, Nat.cast_one, div_one, hw_r, one_mul, mul_one,
        Real.exp_log hqv_pos, Complex.ofReal_natCast]
    rw [Finset.sum_congr rfl hterm_W1]
    symm
    refine Finset.sum_bij
      (fun (idx : Idx) (hidx : idx ∈ I_1) =>
        (orbitFixedCosetEquivDvFiber idx.1 v
          ((orbitFixedCosetEquivDegOne idx.1 hunr).symm
            ⟨idx.2, (Finset.mem_filter.mp hidx).2⟩)).1)
      (fun idx hidx =>
        (hmem_W1_iff _).mpr
          (orbitFixedCosetEquivDvFiber idx.1 v
            ((orbitFixedCosetEquivDegOne idx.1 hunr).symm
              ⟨idx.2, (Finset.mem_filter.mp hidx).2⟩)).2.choose)
      (fun ⟨O₁, u₁⟩ h₁ ⟨O₂, u₂⟩ h₂ heq => by
        let q₁ := (orbitFixedCosetEquivDegOne O₁ hunr).symm
          ⟨u₁, (Finset.mem_filter.mp h₁).2⟩
        let q₂ := (orbitFixedCosetEquivDegOne O₂ hunr).symm
          ⟨u₂, (Finset.mem_filter.mp h₂).2⟩
        let c₁ := orbitFixedCosetEquivDvFiber O₁ v q₁
        let c₂ := orbitFixedCosetEquivDvFiber O₂ v q₂
        have hc : c₁.1 = c₂.1 := heq
        have hsub : (⟨(discFiberEquivRayVec fan v c₁.1).1, c₁.2.choose⟩ :
            ↥(weightOneVecs fan m M_mult)) =
            ⟨(discFiberEquivRayVec fan v c₂.1).1, c₂.2.choose⟩ :=
          Subtype.ext (congrArg (fun x => (discFiberEquivRayVec fan v x).1) hc)
        have hO : O₁ = O₂ :=
          c₁.2.choose_spec.symm.trans
            ((congrArg (@Quotient.mk _ sW) hsub).trans c₂.2.choose_spec)
        subst hO
        have hq : q₁ = q₂ :=
          (orbitFixedCosetEquivDvFiber O₁ v).injective (Subtype.ext hc)
        have hu : (⟨u₁, (Finset.mem_filter.mp h₁).2⟩ :
            {u : FinPlace.Above (algebraMap K (orbitFixedField O₁)) v //
              u.1.relF (algebraMap K (orbitFixedField O₁)) = 1}) =
            ⟨u₂, (Finset.mem_filter.mp h₂).2⟩ :=
          (orbitFixedCosetEquivDegOne O₁ hunr).symm.injective hq
        exact congrArg (Sigma.mk O₁) (congrArg Subtype.val hu))
      (fun c hc => by
        let hw1 := (hmem_W1_iff c).mp hc
        let O : WeightOneOrbit fan hm_pos hm_gal hM :=
          @Quotient.mk _ sW ⟨(discFiberEquivRayVec fan v c).1, hw1⟩
        let q := (orbitFixedCosetEquivDvFiber O v).symm ⟨c, ⟨hw1, rfl⟩⟩
        let u := orbitFixedCosetEquivDegOne O hunr q
        have hmem : (⟨O, u.1⟩ : Idx) ∈ I_1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
        refine ⟨⟨O, u.1⟩, hmem, ?_⟩
        have hu_eq : (⟨u.1, (Finset.mem_filter.mp hmem).2⟩ :
            {u : FinPlace.Above (algebraMap K (orbitFixedField O)) v //
              u.1.relF (algebraMap K (orbitFixedField O)) = 1}) = u := Subtype.ext rfl
        change (orbitFixedCosetEquivDvFiber O v
          ((orbitFixedCosetEquivDegOne O hunr).symm
            ⟨u.1, (Finset.mem_filter.mp hmem).2⟩)).1 = c
        rw [hu_eq, (orbitFixedCosetEquivDegOne O hunr).symm_apply_apply]
        exact congrArg Subtype.val
          ((orbitFixedCosetEquivDvFiber O v).apply_symm_apply ⟨c, ⟨hw1, rfl⟩⟩))
      (fun ⟨O, u₀⟩ hidx => by
        let u_sub : {u : FinPlace.Above (algebraMap K (orbitFixedField O)) v //
            u.1.relF (algebraMap K (orbitFixedField O)) = 1} :=
          ⟨u₀, (Finset.mem_filter.mp hidx).2⟩
        let q := (orbitFixedCosetEquivDegOne O hunr).symm u_sub
        have hu_q : orbitFixedCosetEquivDegOne O hunr q = u_sub :=
          (orbitFixedCosetEquivDegOne O hunr).apply_symm_apply u_sub
        have hu_val1 : (orbitFixedCosetEquivDegOne O hunr q).1.1 = u₀.1 :=
          congrArg (fun x => x.1.1) hu_q
        have hdeg1 :
            (orbitPullbackChar h_aniso O χ).euler (orbitFixedCosetEquivDegOne O hunr q).1.1 =
              sphericalAddChar (-χ) (0, DFinsupp.single v (orbitFixedCosetEquivDvFiber O v q).1) :=
          orbitPullbackChar_euler_degOne h_aniso O hunr χ q
        have hu_norm : (u₀.1.asIdeal.absNorm : ℂ) = (v.asIdeal.absNorm : ℂ) := by
          have h1 : u₀.1.asIdeal.absNorm = v.asIdeal.absNorm := by
            rw [FinPlace.absNorm_relF u₀.2, (Finset.mem_filter.mp hidx).2, pow_one]
          exact_mod_cast h1
        change (orbitPullbackChar h_aniso O χ).euler u₀.1 *
            (u₀.1.asIdeal.absNorm : ℂ) ^ (-s) =
          (v.asIdeal.absNorm : ℂ) ^ (-s) *
            sphericalAddChar (-χ) (0, DFinsupp.single v (orbitFixedCosetEquivDvFiber O v q).1)
        rw [hu_norm, ← hu_val1, hdeg1, mul_comm])
  have hden_eq : localAllDen h_aniso hm_pos hm_gal hM v s χ = ∏ idx : Idx, (1 - z idx) := by
    unfold localAllDen localOrbitDen SphericalGrossenchar.eulerDen
    exact (Fintype.prod_sigma (f := fun idx : Idx => 1 - z idx)).symm
  let I_2 : Finset Idx :=
    Finset.univ.filter fun idx : Idx => ¬(idx.2.1.relF (algebraMap K (orbitFixedField idx.1)) = 1)
  set P_den : ℂ := ∏ idx : Idx, (1 - z idx)
  set S_1 : ℂ := ∑ idx ∈ I_1, z idx
  set S_2 : ℂ := ∑ idx ∈ I_2, z idx
  have hsum_all : (∑ idx : Idx, z idx) = S_1 + S_2 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun idx : Idx => idx.2.1.relF (algebraMap K (orbitFixedField idx.1)) = 1) z).symm
  have halg : localRegEuler h_aniso hm_pos hm_gal hM S v s χ - 1 =
      (P_den - 1 + (S_1 + S_2)) - S_2 + (S_1 + T_val) * (P_den - 1) + T_val := by
    unfold localRegEuler
    rw [hA_split, hW1_eq_S1, hden_eq]
    dsimp only [P_den, S_1]
    ring
  have hcard_Idx : Fintype.card Idx ≤ B_max := by
    dsimp only [Idx, B_max]
    rw [Fintype.card_sigma]
    have h1 : (∑ O : WeightOneOrbit fan hm_pos hm_gal hM,
        Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v)) ≤
        ∑ _O : WeightOneOrbit fan hm_pos hm_gal hM, Module.finrank K E := by
      refine Finset.sum_le_sum fun O _ => ?_
      have hsum := Place.sum_relDeg K (orbitFixedField O) (.fin v)
      let emb : FinPlace.Above (algebraMap K (orbitFixedField O)) v →
          Place.Above (algebraMap K (orbitFixedField O)) (.fin v) :=
        fun u => ⟨.fin u.1, by rw [Place.comap_fin, u.2]⟩
      have hemb_inj : Function.Injective emb := fun a b h =>
        Subtype.ext (Place.fin.inj (congrArg Subtype.val h))
      have hsub : Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v) ≤
          Module.finrank K (orbitFixedField O) := by
        calc
          Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v)
            = (Finset.univ.image emb).card := by
                rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
          _ = ∑ _w ∈ Finset.univ.image emb, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ w ∈ Finset.univ.image emb, w.1.relDeg (algebraMap K (orbitFixedField O)) :=
                Finset.sum_le_sum fun w _ =>
                  Place.relDeg_pos (algebraMap K (orbitFixedField O)) w.1
          _ ≤ ∑ w : Place.Above (algebraMap K (orbitFixedField O)) (.fin v),
                w.1.relDeg (algebraMap K (orbitFixedField O)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => Nat.zero_le _)
          _ = Module.finrank K (orbitFixedField O) := hsum
      have hdvd : Module.finrank K (orbitFixedField O) ≤ Module.finrank K E := by
        rw [← Module.finrank_mul_finrank K (orbitFixedField O) E]
        exact Nat.le_mul_of_pos_right _ Module.finrank_pos
      exact hsub.trans hdvd
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hz_le : ∀ idx : Idx, ‖z idx‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ)) := by
    intro idx
    dsimp only [z]
    have h1 := (orbitPullbackChar h_aniso idx.1 χ).norm_euler_term_le idx.2.1 s
    have hnorm_ge : (v.asIdeal.absNorm : ℝ) ≤ (idx.2.1.asIdeal.absNorm : ℝ) := by
      have hf_pos := idx.2.1.relF_pos (algebraMap K (orbitFixedField idx.1))
      have h2 : v.asIdeal.absNorm ≤ idx.2.1.asIdeal.absNorm := by
        rw [FinPlace.absNorm_relF idx.2.2]
        exact Nat.le_self_pow hf_pos.ne' _
      exact_mod_cast h2
    have hqu_pos : (0 : ℝ) < (idx.2.1.asIdeal.absNorm : ℝ) := by linarith
    have h3 : (idx.2.1.asIdeal.absNorm : ℝ) ^ (-s.re) ≤ (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
      rw [Real.rpow_neg hqu_pos.le, Real.rpow_neg hqv_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hqv_pos _)
        (Real.rpow_le_rpow hqv_pos.le hnorm_ge hs_pos.le)
    exact h1.trans (h3.trans
      (Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_finPlace_real v).le (by linarith)))
  have hz_le1 : ∀ idx : Idx, ‖z idx‖ ≤ 1 := fun idx =>
    (hz_le idx).trans (Real.rpow_le_one_of_one_le_of_nonpos
      (one_lt_absNorm_finPlace_real v).le (by norm_num))
  have hprod_le_2 : (∏ idx : Idx, (1 + ‖z idx‖)) ≤ (2 : ℝ) ^ B_max := by
    calc
      (∏ idx : Idx, (1 + ‖z idx‖)) ≤ ∏ _idx : Idx, (2 : ℝ) := by
        gcongr with idx _
        linarith [hz_le1 idx]
      _ = (2 : ℝ) ^ Fintype.card Idx := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ (2 : ℝ) ^ B_max := pow_le_pow_right₀ (by norm_num) hcard_Idx
  have hsum_z_le : (∑ idx : Idx, ‖z idx‖) ≤ (B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ)) := by
    calc
      (∑ idx : Idx, ‖z idx‖) ≤ ∑ _idx : Idx, (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ)) :=
        Finset.sum_le_sum fun idx _ => hz_le idx
      _ = (Fintype.card Idx : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Idx) (Real.rpow_nonneg hqv_pos.le _)
  have h53_le : (v.asIdeal.absNorm : ℝ) ^ (-(5 / 3 : ℝ)) ≤
      (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
    have hd23 : δ_reg ≤ 2 / 3 := min_le_right _ _
    exact Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_finPlace_real v).le
      (by linarith only [hd23])
  have hsq_56 : ((v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ))) ^ 2 =
      (v.asIdeal.absNorm : ℝ) ^ (-(5 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hqv_pos.le]
    congr 1; norm_num
  obtain ⟨hP_sub1, hP_rem⟩ := prod_one_sub_approx (Finset.univ : Finset Idx) z
  rw [hsum_all] at hP_rem
  have hrem_bd : ‖P_den - 1 + (S_1 + S_2)‖ ≤
      ((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
    calc
      ‖P_den - 1 + (S_1 + S_2)‖
        ≤ ((B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ))) ^ 2 * (2 : ℝ) ^ B_max :=
          hP_rem.trans (mul_le_mul
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum_z_le 2)
            hprod_le_2 (Finset.prod_nonneg fun idx _ => by linarith only [norm_nonneg (z idx)])
            (sq_nonneg _))
      _ = ((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 3 : ℝ)) := by
          rw [mul_pow, hsq_56]; ring
      _ ≤ ((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) :=
          mul_le_mul_of_nonneg_left h53_le (by positivity)
  have hP1_bd_q : ‖P_den - 1‖ ≤
      ((B_max : ℝ) * (2 : ℝ) ^ B_max) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ)) := by
    calc
      ‖P_den - 1‖ ≤ ((B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ))) * (2 : ℝ) ^ B_max :=
        hP_sub1.trans (mul_le_mul hsum_z_le hprod_le_2
          (Finset.prod_nonneg fun idx _ => by linarith only [norm_nonneg (z idx)]) (by positivity))
      _ = ((B_max : ℝ) * (2 : ℝ) ^ B_max) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ)) := by ring
  have hP1_bd_1 : ‖P_den - 1‖ ≤ (B_max : ℝ) * (2 : ℝ) ^ B_max := by
    refine hP1_bd_q.trans (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_lt_absNorm_finPlace_real v).le (by norm_num)
  have hS1_bd : ‖S_1‖ ≤ (B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ)) := by
    refine (norm_sum_le I_1 z).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I_1)
      (fun _ _ _ => norm_nonneg _)).trans hsum_z_le
  have hS2_bd : ‖S_2‖ ≤ (B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
    have hz2 : ∀ idx ∈ I_2, ‖z idx‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
      intro idx hidx
      have hf_ne1 : idx.2.1.relF (algebraMap K (orbitFixedField idx.1)) ≠ 1 :=
        (Finset.mem_filter.mp hidx).2
      have hf_pos := idx.2.1.relF_pos (algebraMap K (orbitFixedField idx.1))
      have hf_ge2 : 2 ≤ idx.2.1.relF (algebraMap K (orbitFixedField idx.1)) := by omega
      have hnorm_ge2 : (v.asIdeal.absNorm : ℝ) ^ 2 ≤ (idx.2.1.asIdeal.absNorm : ℝ) := by
        rw [FinPlace.absNorm_relF idx.2.2, Nat.cast_pow]
        exact pow_le_pow_right₀ (one_lt_absNorm_finPlace_real v).le hf_ge2
      have hqu_pos : (0 : ℝ) < (idx.2.1.asIdeal.absNorm : ℝ) :=
        lt_of_lt_of_le (pow_pos hqv_pos 2) hnorm_ge2
      have h1 := (orbitPullbackChar h_aniso idx.1 χ).norm_euler_term_le idx.2.1 s
      have h2 : (idx.2.1.asIdeal.absNorm : ℝ) ^ (-s.re) ≤
          ((v.asIdeal.absNorm : ℝ) ^ 2) ^ (-s.re) := by
        rw [Real.rpow_neg hqu_pos.le, Real.rpow_neg (pow_pos hqv_pos 2).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos hqv_pos 2) _)
          (Real.rpow_le_rpow (pow_pos hqv_pos 2).le hnorm_ge2 hs_pos.le)
      have h3 : ((v.asIdeal.absNorm : ℝ) ^ 2) ^ (-s.re) ≤
          (v.asIdeal.absNorm : ℝ) ^ (-(5 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast (v.asIdeal.absNorm : ℝ) 2, ← Real.rpow_mul hqv_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_finPlace_real v).le
          (by push_cast; linarith only [hs_ge_56])
      exact h1.trans (h2.trans (h3.trans h53_le))
    have hcard2 : (I_2.card : ℝ) ≤ (B_max : ℝ) := by
      have hle : I_2.card ≤ Fintype.card Idx := Finset.card_le_univ I_2
      exact_mod_cast hle.trans hcard_Idx
    calc
      ‖S_2‖ ≤ ∑ idx ∈ I_2, ‖z idx‖ := norm_sum_le I_2 z
      _ ≤ ∑ _idx ∈ I_2, (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := Finset.sum_le_sum hz2
      _ = (I_2.card : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) :=
        mul_le_mul_of_nonneg_right hcard2 (Real.rpow_nonneg hqv_pos.le _)
  rw [halg]
  have htri :
      ‖(P_den - 1 + (S_1 + S_2)) - S_2 + (S_1 + T_val) * (P_den - 1) + T_val‖ ≤
        ‖P_den - 1 + (S_1 + S_2)‖ + ‖S_2‖ + ‖S_1‖ * ‖P_den - 1‖ +
          ‖T_val‖ * (‖P_den - 1‖ + 1) := by
    have h1 := norm_add_le ((P_den - 1 + (S_1 + S_2)) - S_2 + (S_1 + T_val) * (P_den - 1)) T_val
    have h2 := norm_add_le ((P_den - 1 + (S_1 + S_2)) - S_2) ((S_1 + T_val) * (P_den - 1))
    have h3 := norm_sub_le (P_den - 1 + (S_1 + S_2)) S_2
    have h4 : ‖(S_1 + T_val) * (P_den - 1)‖ ≤ (‖S_1‖ + ‖T_val‖) * ‖P_den - 1‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le S_1 T_val) (norm_nonneg _)
    linarith only [h1, h2, h3, h4]
  have hS1_P : ‖S_1‖ * ‖P_den - 1‖ ≤
      ((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
    calc
      ‖S_1‖ * ‖P_den - 1‖
        ≤ ((B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ))) *
            (((B_max : ℝ) * (2 : ℝ) ^ B_max) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ))) :=
          mul_le_mul hS1_bd hP1_bd_q (norm_nonneg _) (by positivity)
      _ = ((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) * ((v.asIdeal.absNorm : ℝ) ^ (-(5 / 6 : ℝ))) ^ 2 := by
          ring
      _ = ((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) * (v.asIdeal.absNorm : ℝ) ^ (-(5 / 3 : ℝ)) := by
          rw [hsq_56]
      _ ≤ ((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) :=
          mul_le_mul_of_nonneg_left h53_le (by positivity)
  have hT_P : ‖T_val‖ * (‖P_den - 1‖ + 1) ≤
      (C_tail * ((B_max : ℝ) * (2 : ℝ) ^ B_max + 1)) *
        (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
    calc
      ‖T_val‖ * (‖P_den - 1‖ + 1)
        ≤ (C_tail * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg))) *
            ((B_max : ℝ) * (2 : ℝ) ^ B_max + 1) :=
          mul_le_mul hT_bound (add_le_add hP1_bd_1 le_rfl) (by positivity)
            (mul_nonneg hCt_nn (Real.rpow_nonneg hqv_pos.le _))
      _ = (C_tail * ((B_max : ℝ) * (2 : ℝ) ^ B_max + 1)) *
            (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by ring
  have hq_pos : 0 ≤ (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := Real.rpow_nonneg hqv_pos.le _
  refine htri.trans ?_
  have hsum4 :
      ‖P_den - 1 + (S_1 + S_2)‖ + ‖S_2‖ + ‖S_1‖ * ‖P_den - 1‖ + ‖T_val‖ * (‖P_den - 1‖ + 1) ≤
        (((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) + (B_max : ℝ) +
          ((B_max : ℝ) ^ 2 * (2 : ℝ) ^ B_max) +
          (C_tail * ((B_max : ℝ) * (2 : ℝ) ^ B_max + 1))) *
          (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) := by
    have hsum_lin := add_le_add (add_le_add (add_le_add hrem_bd hS2_bd) hS1_P) hT_P
    refine hsum_lin.trans_eq (by ring)
  refine hsum4.trans ?_
  dsimp only [C_reg]
  linarith only [hq_pos]

private lemma differentiableOn_and_bounded_globalRegEuler {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    (∀ χ : SphericalToricChar fan,
      DifferentiableOn ℂ (fun s => globalRegEuler h_aniso hm_pos hm_gal hM S s χ)
        {s : ℂ | regDomAbscissa m < s.re}) ∧
    (∃ M_reg : ℝ, 0 < M_reg ∧
      ∀ {s : ℂ}, regDomAbscissa m < s.re → ∀ χ : SphericalToricChar fan,
        HasProd (fun v : FinPlace K => localRegEuler h_aniso hm_pos hm_gal hM S v s χ)
          (globalRegEuler h_aniso hm_pos hm_gal hM S s χ) ∧
        ‖globalRegEuler h_aniso hm_pos hm_gal hM S s χ‖ ≤ M_reg) := by
  have hdom_bd := regDomAbscissa_bounds hm_pos
  have hdom_pos : 0 < regDomAbscissa m := by linarith
  obtain ⟨hδ_pos, C_reg, hCreg_pos, hgood⟩ :=
    exists_good_localRegEuler_bound h_aniso hm_pos hm_gal hM hS_bad
  let δ_reg : ℝ := min (1 / (4 * (prodWeight m : ℝ))) (2 / 3)
  let u_maj (v : FinPlace K) : ℝ := C_reg * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg))
  have hu_nn : ∀ v, 0 ≤ u_maj v := fun v =>
    mul_nonneg hCreg_pos.le (Real.rpow_nonneg (zero_le_one.trans (one_lt_absNorm_finPlace_real v).le) _)
  have hu_sum : Summable u_maj :=
    (FinPlace.summable_absNorm K (by linarith : (1 : ℝ) < 1 + δ_reg)).mul_left C_reg
  have hSfin_set : {v : FinPlace K | Place.fin v ∈ S}.Finite :=
    (hS_fin.preimage (Function.Injective.injOn (fun _ _ h => Place.fin.inj h)))
  let B_bad : Finset (FinPlace K) := hSfin_set.toFinset
  have hcof_good : ∀ᶠ v : FinPlace K in cofinite, Place.fin v ∉ S := by
    rw [eventually_cofinite]
    refine hSfin_set.subset fun v hv => ?_
    change ¬ Place.fin v ∉ S at hv
    exact not_not.mp hv
  let U_reg : Set ℂ := {s : ℂ | regDomAbscissa m < s.re}
  have hU_open : IsOpen U_reg := isOpen_lt continuous_const Complex.continuous_re
  have hU_sub : U_reg ⊆ {s : ℂ | 0 < s.re} := fun s hs => lt_trans hdom_pos hs
  have hdiff_loc : ∀ (v : FinPlace K) (χ : SphericalToricChar fan),
      DifferentiableOn ℂ (fun s => localRegEuler h_aniso hm_pos hm_gal hM S v s χ) U_reg := by
    intro v χ
    unfold localRegEuler
    exact ((differentiableOn_and_norm_localDiscFactor fan hm_pos M_mult S v χ).1.mono hU_sub).mul
      (differentiable_localAllDen h_aniso hm_pos hm_gal hM v χ).differentiableOn
  have hhasProd_loc : ∀ χ : SphericalToricChar fan,
      HasProdLocallyUniformlyOn
        (fun v s => localRegEuler h_aniso hm_pos hm_gal hM S v s χ)
        (fun s => globalRegEuler h_aniso hm_pos hm_gal hM S s χ) U_reg := by
    intro χ
    let f_v (v : FinPlace K) (s : ℂ) : ℂ := localRegEuler h_aniso hm_pos hm_gal hM S v s χ - 1
    have h1 := Summable.hasProdLocallyUniformlyOn_one_add (K := U_reg) (f := f_v)
      hU_open hu_sum
      (by
        filter_upwards [hcof_good] with v hv s hs
        exact hgood hv (le_of_lt hs) χ)
      (fun v => ((hdiff_loc v χ).sub (differentiableOn_const 1)).continuousOn)
    have hadd : (fun v s => 1 + f_v v s) =
        fun v s => localRegEuler h_aniso hm_pos hm_gal hM S v s χ := by
      funext v s; dsimp only [f_v]; ring
    have htprod : (fun s => ∏' v, (1 + f_v v s)) =
        fun s => globalRegEuler h_aniso hm_pos hm_gal hM S s χ := by
      funext s; unfold globalRegEuler; congr 1; funext v
      exact congrFun (congrFun hadd v) s
    rwa [hadd, htprod] at h1
  refine ⟨fun χ => ?_, ?_⟩
  · have htend := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (hhasProd_loc χ)
    refine htend.differentiableOn (Eventually.of_forall fun T => ?_) hU_open
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_finsetProd fun v _ => ?_
    exact (hdiff_loc v χ).differentiableAt (hU_open.mem_nhds hs)
  · have hd_pos : (0 : ℝ) < (Module.finrank K E : ℝ) := by exact_mod_cast Module.finrank_pos
    have hmax_pos : (0 : ℝ) < (maxWeight m : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (one_le_maxWeight hm_pos))
    let r_dom : ℝ :=
      (2 : ℝ) ^ (-(regDomAbscissa m / ((Module.finrank K E : ℝ) * (maxWeight m : ℝ))))
    have hr_dom_lt1 : r_dom < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (neg_neg_of_pos (div_pos hdom_pos (mul_pos hd_pos hmax_pos)))
    let M_disc_dom : ℝ := (∑ τ ∈ fan.maxCones, ((1 - r_dom)⁻¹) ^ τ.card) + 1
    have hMdisc_ge1 : 1 ≤ M_disc_dom := by
      have : 0 ≤ ∑ τ ∈ fan.maxCones, ((1 - r_dom)⁻¹) ^ τ.card :=
        Finset.sum_nonneg fun τ _ => pow_nonneg (inv_nonneg.mpr (by linarith)) _
      dsimp only [M_disc_dom]; linarith
    let M_bad_const : ℝ :=
      M_disc_dom * (2 : ℝ) ^ (Fintype.card (WeightOneOrbit fan hm_pos hm_gal hM) * Module.finrank K E)
    have hMbad_ge1 : 1 ≤ M_bad_const :=
      one_le_mul_of_one_le_of_one_le hMdisc_ge1 (one_le_pow₀ (by norm_num))
    let M_reg : ℝ := (M_bad_const ^ B_bad.card) * Real.exp (∑' v : FinPlace K, u_maj v)
    have hMreg_pos : 0 < M_reg :=
      mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one hMbad_ge1) _) (Real.exp_pos _)
    refine ⟨M_reg, hMreg_pos, fun {s} hs χ => ?_⟩
    have hsU : s ∈ U_reg := hs
    have hhp : HasProd (fun v : FinPlace K => localRegEuler h_aniso hm_pos hm_gal hM S v s χ)
        (globalRegEuler h_aniso hm_pos hm_gal hM S s χ) :=
      (hhasProd_loc χ).hasProd hsU
    refine ⟨hhp, ?_⟩
    have hfin_prod_le : ∀ T : Finset (FinPlace K),
        ‖∏ v ∈ T, localRegEuler h_aniso hm_pos hm_gal hM S v s χ‖ ≤ M_reg := by
      intro T
      rw [Complex.norm_prod, ← Finset.prod_filter_mul_prod_filter_not T (· ∈ B_bad)]
      have hbad_part : ∏ v ∈ T.filter (· ∈ B_bad),
          ‖localRegEuler h_aniso hm_pos hm_gal hM S v s χ‖ ≤ M_bad_const ^ B_bad.card := by
        calc
          (∏ v ∈ T.filter (· ∈ B_bad), ‖localRegEuler h_aniso hm_pos hm_gal hM S v s χ‖)
            ≤ ∏ _v ∈ T.filter (· ∈ B_bad), M_bad_const := by
              gcongr with v _
              unfold localRegEuler
              rw [norm_mul]
              have h1 := ((differentiableOn_and_norm_localDiscFactor fan hm_pos M_mult S v χ).2
                hdom_pos).2 (le_of_lt hs) |>.2
              have h2 := norm_localAllDen_le_of_re_nonneg h_aniso hm_pos hm_gal hM v
                (by linarith : 0 ≤ s.re) χ
              exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
          _ = M_bad_const ^ (T.filter (· ∈ B_bad)).card := by
              rw [Finset.prod_const]
          _ ≤ M_bad_const ^ B_bad.card := by
              refine pow_le_pow_right₀ hMbad_ge1 ?_
              have hsub : T.filter (· ∈ B_bad) ⊆ B_bad := fun v hv => (Finset.mem_filter.mp hv).2
              exact Finset.card_le_card hsub
      have hgood_part : ∏ v ∈ T.filter (· ∉ B_bad),
          ‖localRegEuler h_aniso hm_pos hm_gal hM S v s χ‖ ≤
            Real.exp (∑' v : FinPlace K, u_maj v) := by
        calc
          (∏ v ∈ T.filter (· ∉ B_bad), ‖localRegEuler h_aniso hm_pos hm_gal hM S v s χ‖)
            ≤ ∏ v ∈ T.filter (· ∉ B_bad), Real.exp (u_maj v) := by
              gcongr with v hv
              have hv_not_bad : v ∉ B_bad := (Finset.mem_filter.mp hv).2
              have hv_not_S : Place.fin v ∉ S := by
                intro hmem
                exact hv_not_bad (hSfin_set.mem_toFinset.mpr hmem)
              have htri := norm_add_le (1 : ℂ) (localRegEuler h_aniso hm_pos hm_gal hM S v s χ - 1)
              rw [add_sub_cancel, norm_one] at htri
              have h1 := hgood hv_not_S (le_of_lt hs) χ
              exact (htri.trans (by linarith)).trans (Real.add_one_le_exp (u_maj v))
          _ = Real.exp (∑ v ∈ T.filter (· ∉ B_bad), u_maj v) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (∑' v : FinPlace K, u_maj v) :=
              Real.exp_le_exp.mpr (hu_sum.sum_le_tsum _ fun v _ => hu_nn v)
      exact mul_le_mul hbad_part hgood_part
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (pow_nonneg (zero_le_one.trans hMbad_ge1) _)
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hhp)
      (Eventually.of_forall hfin_prod_le)

private lemma dfinsupp_prod_support_eq_of_subset_aux {α : Type*} [DecidableEq α] {A : α → Type*}
    [∀ v, AddGroup (A v)] [∀ (v : α) (x : A v), Decidable (x ≠ 0)]
    (φ : ∀ v, A v → ℂ) (h0 : ∀ v, φ v 0 = 1) {d : Π₀ v, A v} {T : Finset α}
    (hT : d.support ⊆ T) :
    ∏ v ∈ d.support, φ v (d v) = ∏ v ∈ T, φ v (d v) := by
  refine Finset.prod_subset hT fun v _ hv => ?_
  have hdv : d v = 0 := by
    by_contra hne
    exact hv (DFinsupp.mem_support_iff.mpr hne)
  rw [hdv, h0]

private def dfinsuppInsertSupportEquiv_aux {α : Type*} [DecidableEq α] {A : α → Type*}
    [∀ v, AddGroup (A v)] [∀ (v : α) (x : A v), Decidable (x ≠ 0)]
    {v₀ : α} {T₀ : Finset α} (hv₀ : v₀ ∉ T₀) :
    (A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀}) ≃
      {d : Π₀ v, A v // d.support ⊆ insert v₀ T₀} where
  toFun p :=
    ⟨p.2.1 + DFinsupp.single v₀ p.1, fun v hv => by
      rw [DFinsupp.mem_support_iff, DFinsupp.add_apply] at hv
      by_cases h : v = v₀
      · rw [h]; exact Finset.mem_insert_self v₀ T₀
      · rw [DFinsupp.single_eq_of_ne h, add_zero] at hv
        exact Finset.mem_insert_of_mem (p.2.2 (DFinsupp.mem_support_iff.mpr hv))⟩
  invFun d :=
    (d.1 v₀,
     ⟨d.1 - DFinsupp.single v₀ (d.1 v₀), fun v hv => by
        rw [DFinsupp.mem_support_iff, DFinsupp.sub_apply] at hv
        by_cases h : v = v₀
        · rw [h] at hv; simp at hv
        · rw [DFinsupp.single_eq_of_ne h, sub_zero] at hv
          exact Finset.mem_of_mem_insert_of_ne (d.2 (DFinsupp.mem_support_iff.mpr hv)) h⟩)
  left_inv := fun ⟨q₀, d₀⟩ => by
    have hd₀_v₀ : d₀.1 v₀ = 0 := by
      by_contra hne
      exact hv₀ (d₀.2 (DFinsupp.mem_support_iff.mpr hne))
    have hfst : (d₀.1 + DFinsupp.single v₀ q₀) v₀ = q₀ := by
      rw [DFinsupp.add_apply, DFinsupp.single_eq_same, hd₀_v₀, zero_add]
    ext
    · exact hfst
    · dsimp only
      rw [hfst, add_sub_cancel_right]
  right_inv d := Subtype.ext (sub_add_cancel _ _)

private lemma summable_and_tsum_dfinsupp_finset_aux {α : Type*} [DecidableEq α] {A : α → Type*}
    [∀ v, AddGroup (A v)] [∀ (v : α) (x : A v), Decidable (x ≠ 0)]
    (φ : ∀ v, A v → ℂ) (h_loc : ∀ v, Summable (fun q : A v => ‖φ v q‖))
    (T : Finset α) :
    Summable (fun d : {d : Π₀ v, A v // d.support ⊆ T} => ∏ v ∈ T, ‖φ v (d.1 v)‖) ∧
      (∑' d : {d : Π₀ v, A v // d.support ⊆ T}, ∏ v ∈ T, ‖φ v (d.1 v)‖) =
        ∏ v ∈ T, (∑' q : A v, ‖φ v q‖) ∧
      Summable (fun d : {d : Π₀ v, A v // d.support ⊆ T} => ∏ v ∈ T, φ v (d.1 v)) ∧
      (∑' d : {d : Π₀ v, A v // d.support ⊆ T}, ∏ v ∈ T, φ v (d.1 v)) =
        ∏ v ∈ T, (∑' q : A v, φ v q) := by
  induction T using Finset.induction_on with
  | empty =>
    have _ : Unique {d : Π₀ v, A v // d.support ⊆ (∅ : Finset α)} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨d, hd⟩ => Subtype.ext <| by
          ext v
          by_contra hne
          exact Finset.notMem_empty v (hd (DFinsupp.mem_support_iff.mpr hne)) }
    refine ⟨hasSum_fintype _ |>.summable, ?_, hasSum_fintype _ |>.summable, ?_⟩
    · rw [tsum_fintype]; simp
    · rw [tsum_fintype]; simp
  | insert v₀ T₀ hv₀ ih =>
    obtain ⟨hsum_norm, htsum_norm, hsum_c, htsum_c⟩ := ih
    let e := dfinsuppInsertSupportEquiv_aux (A := A) hv₀
    have hprod_split_c : ∀ p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀},
        (∏ v ∈ insert v₀ T₀, φ v ((e p).1 v)) =
          φ v₀ p.1 * ∏ v ∈ T₀, φ v (p.2.1 v) := by
      rintro ⟨q₀, d₀⟩
      rw [Finset.prod_insert hv₀]
      have hd₀_v₀ : d₀.1 v₀ = 0 := by
        by_contra hne
        exact hv₀ (d₀.2 (DFinsupp.mem_support_iff.mpr hne))
      congr 1
      · change φ v₀ ((d₀.1 + DFinsupp.single v₀ q₀) v₀) = φ v₀ q₀
        rw [DFinsupp.add_apply, DFinsupp.single_eq_same, hd₀_v₀, zero_add]
      · refine Finset.prod_congr rfl fun v hv => ?_
        have hne : v ≠ v₀ := fun h => hv₀ (h ▸ hv)
        change φ v (d₀.1 v + DFinsupp.single v₀ q₀ v) = φ v (d₀.1 v)
        rw [DFinsupp.single_eq_of_ne hne, add_zero]
    have hprod_split_n : ∀ p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀},
        (∏ v ∈ insert v₀ T₀, ‖φ v ((e p).1 v)‖) =
          ‖φ v₀ p.1‖ * ∏ v ∈ T₀, ‖φ v (p.2.1 v)‖ := by
      intro p
      rw [← Complex.norm_prod, hprod_split_c p, norm_mul, Complex.norm_prod]
    let fn0 (q : A v₀) : ℝ := ‖φ v₀ q‖
    let gn (d : {d : Π₀ v, A v // d.support ⊆ T₀}) : ℝ := ∏ v ∈ T₀, ‖φ v (d.1 v)‖
    have hfn0_norm : Summable (fun q : A v₀ => ‖fn0 q‖) :=
      (h_loc v₀).congr fun _ => (Real.norm_of_nonneg (norm_nonneg _)).symm
    have hgn_norm : Summable (fun d : {d : Π₀ v, A v // d.support ⊆ T₀} => ‖gn d‖) :=
      hsum_norm.congr fun _ =>
        (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)).symm
    have hmul_norm_prod : Summable (fun p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀} =>
        fn0 p.1 * gn p.2) :=
      summable_mul_of_summable_norm (R := ℝ) hfn0_norm hgn_norm
    have hsum_norm' : Summable (fun d : {d : Π₀ v, A v // d.support ⊆ insert v₀ T₀} =>
        ∏ v ∈ insert v₀ T₀, ‖φ v (d.1 v)‖) := by
      rw [← e.summable_iff]
      exact hmul_norm_prod.congr fun p => (hprod_split_n p).symm
    have htsum_norm' : (∑' d : {d : Π₀ v, A v // d.support ⊆ insert v₀ T₀},
        ∏ v ∈ insert v₀ T₀, ‖φ v (d.1 v)‖) =
        ∏ v ∈ insert v₀ T₀, (∑' q : A v, ‖φ v q‖) := by
      rw [← e.tsum_eq]
      change (∑' p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀},
        ∏ v ∈ insert v₀ T₀, ‖φ v ((e p).1 v)‖) = _
      simp_rw [hprod_split_n]
      have hmul_eq := tsum_mul_tsum_of_summable_norm (R := ℝ) hfn0_norm hgn_norm
      dsimp only [fn0, gn] at hmul_eq
      rw [← hmul_eq, htsum_norm, Finset.prod_insert hv₀]
    let fc0 (q : A v₀) : ℂ := φ v₀ q
    let gc (d : {d : Π₀ v, A v // d.support ⊆ T₀}) : ℂ := ∏ v ∈ T₀, φ v (d.1 v)
    have hfc0_norm : Summable (fun q : A v₀ => ‖fc0 q‖) := h_loc v₀
    have hgc_norm : Summable (fun d : {d : Π₀ v, A v // d.support ⊆ T₀} => ‖gc d‖) :=
      hsum_norm.congr fun d => (Complex.norm_prod T₀ (fun v => φ v (d.1 v))).symm
    have hmul_c_prod : Summable (fun p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀} =>
        fc0 p.1 * gc p.2) :=
      summable_mul_of_summable_norm (R := ℂ) hfc0_norm hgc_norm
    have hsum_c' : Summable (fun d : {d : Π₀ v, A v // d.support ⊆ insert v₀ T₀} =>
        ∏ v ∈ insert v₀ T₀, φ v (d.1 v)) := by
      rw [← e.summable_iff]
      exact hmul_c_prod.congr fun p => (hprod_split_c p).symm
    have htsum_c' : (∑' d : {d : Π₀ v, A v // d.support ⊆ insert v₀ T₀},
        ∏ v ∈ insert v₀ T₀, φ v (d.1 v)) =
        ∏ v ∈ insert v₀ T₀, (∑' q : A v, φ v q) := by
      rw [← e.tsum_eq]
      change (∑' p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀},
        ∏ v ∈ insert v₀ T₀, φ v ((e p).1 v)) = _
      simp_rw [hprod_split_c]
      have hmul_eq := tsum_mul_tsum_of_summable_norm (R := ℂ) hfc0_norm hgc_norm
      dsimp only [fc0, gc] at hmul_eq
      rw [← hmul_eq, htsum_c, Finset.prod_insert hv₀]
    exact ⟨hsum_norm', htsum_norm', hsum_c', htsum_c'⟩

private lemma hasProd_dfinsupp_prod_aux {α : Type*} [DecidableEq α] {A : α → Type*}
    [∀ v, AddGroup (A v)] [∀ (v : α) (x : A v), Decidable (x ≠ 0)]
    (φ : ∀ v, A v → ℂ) (h0 : ∀ v, φ v 0 = 1)
    (h_loc : ∀ v, Summable (fun q : A v => ‖φ v q‖))
    (h_tail : Summable (fun v : α => ∑' q : {q : A v // q ≠ 0}, ‖φ v q.1‖)) :
    let Φ : (Π₀ v, A v) → ℂ := fun d => ∏ v ∈ d.support, φ v (d v)
    Summable (fun d => ‖Φ d‖) ∧
      Summable Φ ∧
      HasProd (fun v : α => ∑' q : A v, φ v q) (∑' d : Π₀ v, A v, Φ d) := by
  intro Φ
  let R (v : α) : ℝ := ∑' q : {q : A v // q ≠ 0}, ‖φ v q.1‖
  have hR_nn : ∀ v, 0 ≤ R v := fun v => tsum_nonneg fun _ => norm_nonneg _
  have hloc_split : ∀ v : α, (∑' q : A v, ‖φ v q‖) = 1 + R v := by
    intro v
    have hsplit := Summable.tsum_subtype_add_tsum_subtype_compl (h_loc v) ({0} : Set (A v))
    have h0_sub : (∑' q : ({0} : Set (A v)), ‖φ v q.1‖) = 1 := by
      let e0 : Unit ≃ ({0} : Set (A v)) :=
        { toFun := fun _ => ⟨0, rfl⟩
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun ⟨x, hx⟩ => Subtype.ext hx.symm }
      rw [← e0.tsum_eq, tsum_fintype]
      simp [e0, h0 v]
    rw [h0_sub] at hsplit
    exact hsplit.symm
  have hfin_bound : ∀ F : Finset (Π₀ v, A v),
      ∑ d ∈ F, ‖Φ d‖ ≤ Real.exp (∑' v : α, R v) := by
    intro F
    let T : Finset α := F.biUnion DFinsupp.support
    have hsubT : ∀ d ∈ F, d.support ⊆ T :=
      fun d hd => Finset.subset_biUnion_of_mem DFinsupp.support hd
    let embF : F → {d : Π₀ v, A v // d.support ⊆ T} := fun d =>
      ⟨d.1, hsubT d.1 d.2⟩
    have hembF_inj : Function.Injective embF := by
      intro a b h
      exact Subtype.ext (congrArg (fun z : {d : Π₀ v, A v // d.support ⊆ T} => z.1) h)
    obtain ⟨hpi_sum, hpi_tsum, -, -⟩ := summable_and_tsum_dfinsupp_finset_aux φ h_loc T
    have hsum_F_eq : ∑ d ∈ F, ‖Φ d‖ =
        ∑ d : F, ∏ v ∈ T, ‖φ v ((embF d).1 v)‖ := by
      rw [← Finset.sum_coe_sort F (fun d => ‖Φ d‖)]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [Φ, embF]
      rw [dfinsupp_prod_support_eq_of_subset_aux φ h0 (hsubT d.1 d.2), Complex.norm_prod]
    rw [hsum_F_eq]
    have hle_pi : (∑ d : F, ∏ v ∈ T, ‖φ v ((embF d).1 v)‖) ≤
        ∑' d : {d : Π₀ v, A v // d.support ⊆ T}, ∏ v ∈ T, ‖φ v (d.1 v)‖ := by
      rw [← Finset.sum_image
        (f := fun d : {d : Π₀ v, A v // d.support ⊆ T} => ∏ v ∈ T, ‖φ v (d.1 v)‖)
        (fun a _ b _ h => hembF_inj h)]
      exact hpi_sum.sum_le_tsum (Finset.univ.image embF) (fun _ _ =>
        Finset.prod_nonneg fun _ _ => norm_nonneg _)
    refine hle_pi.trans ?_
    rw [hpi_tsum]
    calc
      ∏ v ∈ T, (∑' q : A v, ‖φ v q‖) = ∏ v ∈ T, (1 + R v) :=
        Finset.prod_congr rfl fun v _ => hloc_split v
      _ ≤ ∏ v ∈ T, Real.exp (R v) := by
        gcongr with v _
        linarith [Real.add_one_le_exp (R v)]
      _ = Real.exp (∑ v ∈ T, R v) := (Real.exp_sum T R).symm
      _ ≤ Real.exp (∑' v : α, R v) :=
        Real.exp_le_exp.mpr (h_tail.sum_le_tsum T (fun v _ => hR_nn v))
  have hsum_norm : Summable (fun d => ‖Φ d‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin_bound
  have hsum_Φ : Summable Φ := hsum_norm.of_norm
  refine ⟨hsum_norm, hsum_Φ, ?_⟩
  change Tendsto (fun T : Finset α => ∏ v ∈ T, ∑' q : A v, φ v q) atTop (𝓝 (∑' d, Φ d))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas_norm : Tendsto (fun F : Finset (Π₀ v, A v) => ∑ d ∈ F, ‖Φ d‖)
      atTop (𝓝 (∑' d, ‖Φ d‖)) := hsum_norm.hasSum
  rw [Metric.tendsto_atTop] at hhas_norm
  obtain ⟨F₀, hF₀⟩ := hhas_norm ε hε
  let T₀ : Finset α := F₀.biUnion DFinsupp.support
  refine ⟨T₀, fun T hT => ?_⟩
  let s_T : Set (Π₀ v, A v) := {d | d.support ⊆ T}
  obtain ⟨-, -, _, hpi_c_tsum⟩ := summable_and_tsum_dfinsupp_finset_aux φ h_loc T
  have hsub_tsum : (∑' d : s_T, Φ d.1) = ∏ v ∈ T, (∑' q : A v, φ v q) := by
    have hcongr : (∑' d : s_T, Φ d.1) =
        ∑' d : {d : Π₀ v, A v // d.support ⊆ T}, ∏ v ∈ T, φ v (d.1 v) :=
      tsum_congr fun d => dfinsupp_prod_support_eq_of_subset_aux φ h0 d.2
    rw [hcongr, hpi_c_tsum]
  have hsplit_Φ := Summable.tsum_subtype_add_tsum_subtype_compl hsum_Φ s_T
  rw [dist_eq_norm]
  have hdiff_eq : (∏ v ∈ T, ∑' q : A v, φ v q) - (∑' d, Φ d) =
      -(∑' d : (s_Tᶜ : Set (Π₀ v, A v)), Φ d.1) := by
    rw [← hsub_tsum, ← hsplit_Φ]
    ring
  rw [hdiff_eq, norm_neg]
  have hcompl_norm : ‖∑' d : (s_Tᶜ : Set (Π₀ v, A v)), Φ d.1‖ ≤
      ∑' d : (s_Tᶜ : Set (Π₀ v, A v)), ‖Φ d.1‖ :=
    norm_tsum_le_tsum_norm (hsum_norm.subtype _)
  have hF₀_sub_sT : (F₀ : Set (Π₀ v, A v)) ⊆ s_T := by
    intro d hd
    change d.support ⊆ T
    exact (Finset.subset_biUnion_of_mem DFinsupp.support hd).trans hT
  have hsplit_n_sT := Summable.tsum_subtype_add_tsum_subtype_compl hsum_norm s_T
  have hsT_ge_F0 : ∑ d ∈ F₀, ‖Φ d‖ ≤ ∑' d : s_T, ‖Φ d.1‖ := by
    let embS : {x // x ∈ F₀} ↪ s_T :=
      ⟨fun x => ⟨x.1, hF₀_sub_sT x.2⟩,
       fun a b h => Subtype.ext (congrArg (fun z : s_T => z.1) h)⟩
    have hsum_eq : ∑ d ∈ F₀, ‖Φ d‖ = ∑ x ∈ F₀.attach.map embS, ‖Φ x.1‖ := by
      rw [Finset.sum_map]
      exact (Finset.sum_attach F₀ (fun d => ‖Φ d‖)).symm
    rw [hsum_eq]
    exact (hsum_norm.subtype s_T).sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have hF₀_dist := hF₀ F₀ le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (hsum_norm.sum_le_tsum F₀ fun _ _ => norm_nonneg _)), neg_sub] at hF₀_dist
  linarith

private lemma hasProd_eulerDen_above_aux {F₀ F₁ : Type*} [Field F₀] [NumberField F₀]
    [Field F₁] [NumberField F₁] (i : F₀ →+* F₁) (ψ : SphericalGrossenchar F₁)
    {u : ℂ} (hu : 1 < u.re) :
    HasProd (fun v : FinPlace F₀ => (∏ w : FinPlace.Above i v, ψ.eulerDen w.1 u)⁻¹) (ψ.L u) := by
  have hhp := ψ.L_hasProd hu
  let eqvSig : (Σ v : FinPlace F₀, FinPlace.Above i v) ≃ FinPlace F₁ :=
    { toFun := fun ⟨_, w⟩ => w.1
      invFun := fun w => ⟨w.comap i, ⟨w, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hw⟩⟩ => by subst hw; rfl
      right_inv := fun _ => rfl }
  have hsig : HasProd (fun p : Σ v : FinPlace F₀, FinPlace.Above i v => (ψ.eulerDen p.2.1 u)⁻¹)
      (ψ.L u) :=
    eqvSig.hasProd_iff.mpr hhp
  refine HasProd.sigma hsig fun v => ?_
  rw [← Finset.prod_inv_distrib]
  exact hasProd_fintype _

private lemma hasProd_inv_localAllDen {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {s : ℂ} (hs : 1 < s.re) (χ : SphericalToricChar fan) :
    HasProd (fun v : FinPlace K => (localAllDen h_aniso hm_pos hm_gal hM v s χ)⁻¹)
      (∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
        (orbitPullbackChar h_aniso O χ).L s) := by
  have hL_O : ∀ O : WeightOneOrbit fan hm_pos hm_gal hM,
      HasProd
        (fun v : FinPlace K => (localOrbitDen h_aniso O v s χ)⁻¹)
        ((orbitPullbackChar h_aniso O χ).L s) :=
    fun O => hasProd_eulerDen_above_aux (algebraMap K (orbitFixedField O))
      (orbitPullbackChar h_aniso O χ) hs
  have hfin_O : ∀ (S_O : Finset (WeightOneOrbit fan hm_pos hm_gal hM)),
      HasProd
        (fun v : FinPlace K =>
          (∏ O ∈ S_O, localOrbitDen h_aniso O v s χ)⁻¹)
        (∏ O ∈ S_O, (orbitPullbackChar h_aniso O χ).L s) := by
    intro S_O
    induction S_O using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, inv_one]
      exact hasProd_one
    | insert O₀ S₀ hO₀ ih =>
      have hmul := (hL_O O₀).mul ih
      have hfn : (fun v : FinPlace K =>
          (localOrbitDen h_aniso O₀ v s χ)⁻¹ *
          (∏ O ∈ S₀, localOrbitDen h_aniso O v s χ)⁻¹) =
          (fun v : FinPlace K =>
            (∏ O ∈ insert O₀ S₀, localOrbitDen h_aniso O v s χ)⁻¹) := by
        funext v
        rw [Finset.prod_insert hO₀, mul_inv]
      rw [hfn] at hmul
      rw [Finset.prod_insert hO₀]
      exact hmul
  exact hfin_O Finset.univ

private def globalDiscTerm {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ))
    (S : Set (Place K)) (s : ℂ) (χ : SphericalToricChar fan)
    (d : DiscToricSpace fan) : ℂ :=
  ∏ v ∈ d.support, localDiscTerm fan m M_mult S v s χ (d v)

private lemma globalDiscTerm_eq {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    (S : Set (Place K)) (s : ℂ) (χ : SphericalToricChar fan)
    (d : DiscToricSpace fan) :
    globalDiscTerm fan m M_mult S s χ d =
      (sphericalMIndicator fan M_mult S (0, d) : ℂ) *
        ((Real.exp (d.sum fun v y => finLocalLogHeight fan m v y) : ℝ) : ℂ) ^ (-s) *
        sphericalAddChar (-χ) (0, d) := by
  unfold globalDiscTerm localDiscTerm
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  · congr 1
    · rw [sphericalMIndicator_eq_prod fan hM S 0 d]
      push_cast; rfl
    · have hexp_sum :
          Real.exp (d.sum fun v y => finLocalLogHeight fan m v y) =
            ∏ v ∈ d.support, Real.exp (finLocalLogHeight fan m v (d v)) := by
        unfold DFinsupp.sum
        exact Real.exp_sum d.support fun v => finLocalLogHeight fan m v (d v)
      have hcpow_prod : ∀ (T : Finset (FinPlace K)) (g : FinPlace K → ℝ),
          (∀ v ∈ T, 0 < g v) →
          (((∏ v ∈ T, g v : ℝ) : ℂ) ^ (-s)) = ∏ v ∈ T, ((g v : ℝ) : ℂ) ^ (-s) := by
        intro T g hg
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T₀ ha ih =>
          have hga := hg a (Finset.mem_insert_self a T₀)
          have hgT : 0 < ∏ v ∈ T₀, g v :=
            Finset.prod_pos fun v hv => hg v (Finset.mem_insert_of_mem hv)
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih (fun v hv =>
            hg v (Finset.mem_insert_of_mem hv))]
          have hprod_ne : (((g a * ∏ v ∈ T₀, g v : ℝ) : ℂ)) ≠ 0 := by
            exact_mod_cast (mul_pos hga hgT).ne'
          rw [Complex.cpow_def_of_ne_zero hprod_ne (-s),
            ← Complex.ofReal_log (mul_pos hga hgT).le, Real.log_mul hga.ne' hgT.ne',
            Complex.ofReal_add, add_mul, Complex.exp_add,
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hga.ne' : ((g a : ℝ) : ℂ) ≠ 0),
            ← Complex.ofReal_log hga.le,
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hgT.ne' : ((∏ v ∈ T₀, g v : ℝ) : ℂ) ≠ 0),
            ← Complex.ofReal_log hgT.le]
      rw [hexp_sum, hcpow_prod d.support _ (fun _ _ => Real.exp_pos _)]
  · have hd_sum : d = ∑ v ∈ d.support, DFinsupp.single v (d v) := by
      refine DFinsupp.ext fun v₀ => ?_
      have hsum_app : ∀ (T : Finset (FinPlace K)),
          (∑ v ∈ T, DFinsupp.single v (d v)) v₀ = ∑ v ∈ T, (DFinsupp.single v (d v)) v₀ := by
        intro T
        induction T using Finset.induction_on with
        | empty => rfl
        | insert a T₀ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DFinsupp.add_apply, ih]
      rw [hsum_app]
      by_cases hv₀ : v₀ ∈ d.support
      · rw [Finset.sum_eq_single v₀]
        · simp
        · intro v _ hne; exact DFinsupp.single_eq_of_ne hne.symm
        · intro h; exact (h hv₀).elim
      · rw [Finset.sum_eq_zero fun v hv =>
            DFinsupp.single_eq_of_ne (fun h => hv₀ (by simpa [h] using hv))]
        exact DFinsupp.notMem_support_iff.mp hv₀
    conv_rhs => rw [hd_sum]
    have hchar_sum : ∀ (T : Finset (FinPlace K)) (f : FinPlace K → DiscToricSpace fan),
        sphericalAddChar (-χ) (0, ∑ v ∈ T, f v) =
          ∏ v ∈ T, sphericalAddChar (-χ) (0, f v) := by
      intro T f
      induction T using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, Finset.prod_empty]
        exact (sphericalAddChar (-χ)).map_zero_eq_one
      | insert a T₀ ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
        have hpair : ((0 : ArchToricSpace fan), f a + ∑ v ∈ T₀, f v) =
            (0, f a) + (0, ∑ v ∈ T₀, f v) := Prod.ext (add_zero 0).symm rfl
        rw [hpair, AddChar.map_add_eq_mul]
    rw [hchar_sum]

private lemma summable_discTerm_nonzero_tail {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S)
    {s : ℂ} (hs : 1 < s.re) (χ : SphericalToricChar fan) :
    Summable (fun v : FinPlace K =>
      ∑' c : {c : ↥(DiscToricFiber fan v) // c ≠ 0},
        ‖localDiscTerm fan m M_mult S v s χ c.1‖) := by
  -- Notice `‖localDiscTerm fan m M_mult S v s χ c‖ = localDiscTerm fan m M_mult S v (s.re : ℂ) 0 c`!
  let s_r : ℂ := (s.re : ℂ)
  have hsr_gt1 : 1 < s_r.re := by simpa [s_r] using hs
  have hdom_bd := regDomAbscissa_bounds hm_pos
  have hsr_dom : regDomAbscissa m < s_r.re := lt_trans hdom_bd.2 hsr_gt1
  obtain ⟨hδ_pos, C_reg, hCreg_pos, hgood⟩ :=
    exists_good_localRegEuler_bound h_aniso hm_pos hm_gal hM hS_bad
  let δ_reg : ℝ := min (1 / (4 * (prodWeight m : ℝ))) (2 / 3)
  let B_max : ℕ := Fintype.card (WeightOneOrbit fan hm_pos hm_gal hM) * Module.finrank K E
  let K_den : ℝ := (B_max : ℝ) * (2 : ℝ) ^ B_max + 1
  have hKden_pos : 0 < K_den := by positivity
  let u_tail (v : FinPlace K) : ℝ :=
    2 * (C_reg * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) +
      K_den * (v.asIdeal.absNorm : ℝ) ^ (-s.re))
  have hu_sum : Summable u_tail :=
    (((FinPlace.summable_absNorm K (by linarith : (1 : ℝ) < 1 + δ_reg)).mul_left C_reg).add
      ((FinPlace.summable_absNorm K hs).mul_left K_den)).mul_left 2
  have hSfin_set : {v : FinPlace K | Place.fin v ∈ S}.Finite :=
    hS_fin.preimage (Function.Injective.injOn (fun _ _ h => Place.fin.inj h))
  have hcof1 : ∀ᶠ v : FinPlace K in cofinite, Place.fin v ∉ S := by
    rw [eventually_cofinite]
    exact hSfin_set.subset fun v hv => not_not.mp hv
  have hcof2 : ∀ᶠ v : FinPlace K in cofinite,
      (v.asIdeal.absNorm : ℝ) ^ (-s.re) < 1 / (2 * K_den) := by
    have htend : Tendsto (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-s.re))
        cofinite (𝓝 0) :=
      (FinPlace.summable_absNorm K hs).tendsto_cofinite_zero
    exact htend.eventually (gt_mem_nhds (div_pos one_pos (by positivity)))
  have hfin_bad : {v : FinPlace K | ¬(Place.fin v ∉ S ∧ (v.asIdeal.absNorm : ℝ) ^ (-s.re) < 1 / (2 * K_den))}.Finite :=
    eventually_cofinite.mp (hcof1.and hcof2)
  refine Summable.of_norm_bounded_eventually hu_sum ?_
  filter_upwards [hcof1, hcof2] with v hv_good hsmall
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  have hnorm_eq_real : ∀ c : ↥(DiscToricFiber fan v),
      ((‖localDiscTerm fan m M_mult S v s χ c‖ : ℝ) : ℂ) =
        localDiscTerm fan m M_mult S v s_r 0 c := by
    intro c
    rw [norm_localDiscTerm_eq, Complex.ofReal_mul]
    unfold localDiscTerm
    rw [neg_zero, sphericalAddChar_zero, mul_one]
    congr 1
    have hexp_pos : 0 < Real.exp (finLocalLogHeight fan m v c) := Real.exp_pos _
    have hqv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) :=
      zero_lt_one.trans (one_lt_absNorm_finPlace_real v)
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hexp_pos.ne'),
      ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
    dsimp only [s_r]
    have hre_exp : ((finLocalLogHeight fan m v c : ℂ) * -((s.re : ℂ))) =
        ((-(s.re * finLocalLogHeight fan m v c) : ℝ) : ℂ) := by push_cast; ring
    rw [hre_exp, ← Complex.ofReal_exp]
    congr 1
    rw [Real.rpow_def_of_pos hqv_pos, finLocalLogHeight_eq_rayVec]
    congr 1; ring
  obtain ⟨_, hloc_bd⟩ := differentiableOn_and_norm_localDiscFactor fan hm_pos M_mult S v 0
  obtain ⟨_, hloc_sr⟩ := hloc_bd (by linarith : (0 : ℝ) < 1)
  obtain ⟨hsum_sr_norm, _⟩ := hloc_sr hsr_gt1.le
  obtain ⟨_, hloc_bd_χ⟩ := differentiableOn_and_norm_localDiscFactor fan hm_pos M_mult S v χ
  obtain ⟨_, hloc_sχ⟩ := hloc_bd_χ (by linarith : (0 : ℝ) < 1)
  obtain ⟨hsum_sχ_norm, _⟩ := hloc_sχ hs.le
  have hF0_eq : localDiscFactor fan m M_mult S v s_r 0 =
      ((1 + ∑' c : {c : ↥(DiscToricFiber fan v) // c ≠ 0},
        ‖localDiscTerm fan m M_mult S v s χ c.1‖ : ℝ) : ℂ) := by
    unfold localDiscFactor
    simp_rw [← hnorm_eq_real]
    rw [← Complex.ofReal_tsum]
    congr 1
    have hsplit := Summable.tsum_subtype_add_tsum_subtype_compl hsum_sχ_norm
      ({0} : Set ↥(DiscToricFiber fan v))
    have h0_sub : (∑' c : ({0} : Set ↥(DiscToricFiber fan v)),
        ‖localDiscTerm fan m M_mult S v s χ c.1‖) = 1 := by
      let e0 : Unit ≃ ({0} : Set ↥(DiscToricFiber fan v)) :=
        { toFun := fun _ => ⟨0, rfl⟩
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun ⟨x, hx⟩ => Subtype.ext hx.symm }
      rw [← e0.tsum_eq, tsum_fintype]
      simp [e0, localDiscTerm_zero fan hM]
    rw [h0_sub] at hsplit
    exact hsplit.symm
  set F_0 : ℂ := localDiscFactor fan m M_mult S v s_r 0
  set D_0 : ℂ := localAllDen h_aniso hm_pos hm_gal hM v s_r 0
  set R_0 : ℂ := localRegEuler h_aniso hm_pos hm_gal hM S v s_r 0
  have hD0_diff : ‖D_0 - 1‖ ≤ K_den * (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
    let Idx := Σ O : WeightOneOrbit fan hm_pos hm_gal hM,
      FinPlace.Above (algebraMap K (orbitFixedField O)) v
    let z (idx : Idx) : ℂ :=
      (orbitPullbackChar h_aniso idx.1 0).euler idx.2.1 *
        (idx.2.1.asIdeal.absNorm : ℂ) ^ (-s_r)
    have hden_eq : D_0 = ∏ idx : Idx, (1 - z idx) := by
      dsimp only [D_0]
      unfold localAllDen localOrbitDen SphericalGrossenchar.eulerDen
      exact (Fintype.prod_sigma (f := fun idx : Idx => 1 - z idx)).symm
    have hcard_Idx : Fintype.card Idx ≤ B_max := by
      dsimp only [Idx, B_max]
      rw [Fintype.card_sigma]
      have h1 : (∑ O : WeightOneOrbit fan hm_pos hm_gal hM,
          Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v)) ≤
          ∑ _O : WeightOneOrbit fan hm_pos hm_gal hM, Module.finrank K E := by
        refine Finset.sum_le_sum fun O _ => ?_
        have hsum := Place.sum_relDeg K (orbitFixedField O) (.fin v)
        let emb : FinPlace.Above (algebraMap K (orbitFixedField O)) v →
            Place.Above (algebraMap K (orbitFixedField O)) (.fin v) :=
          fun u => ⟨.fin u.1, by rw [Place.comap_fin, u.2]⟩
        have hemb_inj : Function.Injective emb := fun a b h =>
          Subtype.ext (Place.fin.inj (congrArg Subtype.val h))
        have hsub : Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v) ≤
            Module.finrank K (orbitFixedField O) := by
          calc
            Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v)
              = (Finset.univ.image emb).card := by
                  rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
            _ = ∑ _w ∈ Finset.univ.image emb, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ w ∈ Finset.univ.image emb, w.1.relDeg (algebraMap K (orbitFixedField O)) :=
                  Finset.sum_le_sum fun w _ =>
                    Place.relDeg_pos (algebraMap K (orbitFixedField O)) w.1
            _ ≤ ∑ w : Place.Above (algebraMap K (orbitFixedField O)) (.fin v),
                  w.1.relDeg (algebraMap K (orbitFixedField O)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun _ _ _ => Nat.zero_le _)
            _ = Module.finrank K (orbitFixedField O) := hsum
        have hdvd : Module.finrank K (orbitFixedField O) ≤ Module.finrank K E := by
          rw [← Module.finrank_mul_finrank K (orbitFixedField O) E]
          exact Nat.le_mul_of_pos_right _ Module.finrank_pos
        exact hsub.trans hdvd
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    have hqv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) :=
      zero_lt_one.trans (one_lt_absNorm_finPlace_real v)
    have hz_le : ∀ idx : Idx, ‖z idx‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
      intro idx
      dsimp only [z]
      have h1 := (orbitPullbackChar h_aniso idx.1 0).norm_euler_term_le idx.2.1 s_r
      have hnorm_ge : (v.asIdeal.absNorm : ℝ) ≤ (idx.2.1.asIdeal.absNorm : ℝ) := by
        have hf_pos := idx.2.1.relF_pos (algebraMap K (orbitFixedField idx.1))
        have h2 : v.asIdeal.absNorm ≤ idx.2.1.asIdeal.absNorm := by
          rw [FinPlace.absNorm_relF idx.2.2]
          exact Nat.le_self_pow hf_pos.ne' _
        exact_mod_cast h2
      have hqu_pos : (0 : ℝ) < (idx.2.1.asIdeal.absNorm : ℝ) := by linarith
      have hsr_re : s_r.re = s.re := Complex.ofReal_re s.re
      rw [hsr_re] at h1
      have h3 : (idx.2.1.asIdeal.absNorm : ℝ) ^ (-s.re) ≤ (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
        rw [Real.rpow_neg hqu_pos.le, Real.rpow_neg hqv_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hqv_pos _)
          (Real.rpow_le_rpow hqv_pos.le hnorm_ge (by linarith))
      exact h1.trans h3
    have hz_le1 : ∀ idx : Idx, ‖z idx‖ ≤ 1 := fun idx =>
      (hz_le idx).trans (Real.rpow_le_one_of_one_le_of_nonpos
        (one_lt_absNorm_finPlace_real v).le (by linarith))
    obtain ⟨hP1, _⟩ := prod_one_sub_approx (Finset.univ : Finset Idx) z
    rw [hden_eq]
    have hprod_le_2 : (∏ idx : Idx, (1 + ‖z idx‖)) ≤ (2 : ℝ) ^ B_max := by
      calc
        (∏ idx : Idx, (1 + ‖z idx‖)) ≤ ∏ _idx : Idx, (2 : ℝ) := by
          gcongr with idx _
          linarith [hz_le1 idx]
        _ = (2 : ℝ) ^ Fintype.card Idx := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ (2 : ℝ) ^ B_max := pow_le_pow_right₀ (by norm_num) hcard_Idx
    have hsum_z : (∑ idx : Idx, ‖z idx‖) ≤ (B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
      calc
        (∑ idx : Idx, ‖z idx‖) ≤ ∑ _idx : Idx, (v.asIdeal.absNorm : ℝ) ^ (-s.re) :=
          Finset.sum_le_sum fun idx _ => hz_le idx
        _ = (Fintype.card Idx : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Idx) (Real.rpow_nonneg hqv_pos.le _)
    calc
      ‖(∏ idx : Idx, (1 - z idx)) - 1‖
        ≤ ((B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-s.re)) * (2 : ℝ) ^ B_max :=
          hP1.trans (mul_le_mul hsum_z hprod_le_2
            (Finset.prod_nonneg fun idx _ => by linarith [norm_nonneg (z idx)]) (by positivity))
      _ ≤ K_den * (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
          dsimp only [K_den]
          nlinarith [Real.rpow_nonneg hqv_pos.le (-s.re)]
  have hD0_half : (1 / 2 : ℝ) ≤ ‖D_0‖ := by
    have hlt : K_den * (v.asIdeal.absNorm : ℝ) ^ (-s.re) < 1 / 2 := by
      calc
        K_den * (v.asIdeal.absNorm : ℝ) ^ (-s.re) < K_den * (1 / (2 * K_den)) :=
          mul_lt_mul_of_pos_left hsmall hKden_pos
        _ = 1 / 2 := by field_simp [hKden_pos.ne']
    have htri := norm_add_le D_0 (1 - D_0)
    rw [add_sub_cancel, norm_one, norm_sub_rev] at htri
    linarith
  have hD0_ne : D_0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hF0_alg : F_0 - 1 = ((R_0 - 1) - (D_0 - 1)) / D_0 := by
    have hRD : R_0 = F_0 * D_0 := rfl
    rw [hRD]; field_simp [hD0_ne]; ring
  have hR0_le : ‖R_0 - 1‖ ≤ C_reg * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ_reg)) :=
    hgood hv_good hsr_dom.le 0
  have htail_eq :
      (∑' c : {c : ↥(DiscToricFiber fan v) // c ≠ 0},
        ‖localDiscTerm fan m M_mult S v s χ c.1‖) = F_0.re - 1 := by
    rw [hF0_eq, Complex.ofReal_re]
    ring
  rw [htail_eq]
  have hre_le_norm : F_0.re - 1 ≤ ‖F_0 - 1‖ := by
    have h1 : (F_0 - 1).re = F_0.re - 1 := by simp
    rw [← h1]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm (F_0 - 1))
  refine hre_le_norm.trans ?_
  rw [hF0_alg, norm_div]
  calc
    ‖(R_0 - 1) - (D_0 - 1)‖ / ‖D_0‖ ≤ (‖R_0 - 1‖ + ‖D_0 - 1‖) / (1 / 2 : ℝ) :=
      div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hD0_half
    _ = 2 * (‖R_0 - 1‖ + ‖D_0 - 1‖) := by ring
    _ ≤ u_tail v := by dsimp only [u_tail]; linarith

private lemma discGlobalTransform_eq_regEuler_mul_L {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S)
    {s : ℂ} (hs : 1 < s.re) (χ : SphericalToricChar fan) :
    Summable (fun d : DiscToricSpace fan => ‖globalDiscTerm fan m M_mult S s χ d‖) ∧
      Summable (globalDiscTerm fan m M_mult S s χ) ∧
      (∑' d : DiscToricSpace fan, globalDiscTerm fan m M_mult S s χ d) =
        globalRegEuler h_aniso hm_pos hm_gal hM S s χ *
          ∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
            (orbitPullbackChar h_aniso O χ).L s := by
  let φ := fun v c => localDiscTerm fan m M_mult S v s χ c
  have hs_pos : 0 < s.re := lt_trans zero_lt_one hs
  have hdom_lt : regDomAbscissa m < s.re := lt_trans (regDomAbscissa_bounds hm_pos).2 hs
  have hL_prod := hasProd_inv_localAllDen h_aniso hm_pos hm_gal hM hs χ
  obtain ⟨_, M_reg, _, hreg_hp_le⟩ :=
    differentiableOn_and_bounded_globalRegEuler h_aniso hm_pos hm_gal hM hS_fin hS_bad
  have hreg_hp : HasProd (fun v : FinPlace K => localRegEuler h_aniso hm_pos hm_gal hM S v s χ)
      (globalRegEuler h_aniso hm_pos hm_gal hM S s χ) :=
    (hreg_hp_le hdom_lt χ).1
  have hdisc_hp : HasProd (fun v : FinPlace K => localDiscFactor fan m M_mult S v s χ)
      (globalRegEuler h_aniso hm_pos hm_gal hM S s χ *
        ∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
          (orbitPullbackChar h_aniso O χ).L s) := by
    refine (hreg_hp.mul hL_prod).congr fun T => ?_
    refine Finset.prod_congr rfl fun v _ => ?_
    have hden_ne : localAllDen h_aniso hm_pos hm_gal hM v s χ ≠ 0 := by
      unfold localAllDen localOrbitDen
      refine Finset.prod_ne_zero_iff.mpr fun O _ =>
        Finset.prod_ne_zero_iff.mpr fun u _ => ?_
      exact (orbitPullbackChar h_aniso O χ).eulerDen_ne_zero u.1 (by linarith : s.re ≠ 0)
    unfold localRegEuler
    exact mul_inv_cancel_right₀ hden_ne _
  have hφ0 : ∀ v, φ v 0 = 1 := fun v => localDiscTerm_zero fan hM S v s χ
  have hφ_loc : ∀ v, Summable (fun c : ↥(DiscToricFiber fan v) => ‖φ v c‖) := fun v =>
    (((differentiableOn_and_norm_localDiscFactor fan hm_pos M_mult S v χ).2 hs_pos).2 le_rfl).1
  have hφ_tail := summable_discTerm_nonzero_tail h_aniso hm_pos hm_gal hM hS_fin hS_bad hs χ
  obtain ⟨hΦ_norm, hΦ_sum, hΦ_hp⟩ := hasProd_dfinsupp_prod_aux φ hφ0 hφ_loc hφ_tail
  exact ⟨hΦ_norm, hΦ_sum, hΦ_hp.unique hdisc_hp⟩

end FinitePlaceEulerRegularization

section GlobalMeromorphicRegularization

open TruthMines.Results.NormFormCampanaManin

/-! ## 4. Global Regularized Zeta Continuation, Vertical-Strip Growth, and Critical Positivity -/

private lemma sphericalFourierTransform_eq_arch_mul_disc
    {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S)
    {s : ℂ} (hs : 1 < s.re) (χ : SphericalToricChar fan) :
    Integrable
      (fun p : SphericalToricGroup fan =>
        (sphericalMIndicator fan M_mult S p : ℂ) *
          (sphericalHeight fan m p : ℂ) ^ (-s) *
          sphericalAddChar (-χ) p)
      (sphericalHaar fan) ∧
    (∫ p : SphericalToricGroup fan,
      (sphericalMIndicator fan M_mult S p : ℂ) *
        (sphericalHeight fan m p : ℂ) ^ (-s) *
        sphericalAddChar (-χ) p ∂(sphericalHaar fan)) =
      archGlobalTransform fan m s χ.lin *
        globalRegEuler h_aniso hm_pos hm_gal hM S s χ *
        ∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
          (orbitPullbackChar h_aniso O χ).L s := by
  let F_arch (x : ArchToricSpace fan) : ℂ :=
    ((Real.exp (∑ v : InfinitePlace K, archLocalLogHeight fan m (x v)) : ℝ) : ℂ) ^ (-s) *
      sphericalAddChar (-χ) (x, 0)
  have hpt : ∀ p : SphericalToricGroup fan,
      (sphericalMIndicator fan M_mult S p : ℂ) *
        (sphericalHeight fan m p : ℂ) ^ (-s) *
        sphericalAddChar (-χ) p =
      F_arch p.1 * globalDiscTerm fan m M_mult S s χ p.2 := by
    rintro ⟨x, d⟩
    dsimp only [F_arch]
    rw [globalDiscTerm_eq fan hM S s χ d]
    have hM_eq : sphericalMIndicator fan M_mult S (x, d) =
        sphericalMIndicator fan M_mult S (0, d) := rfl
    have hH_split :
        ((sphericalHeight fan m (x, d) : ℝ) : ℂ) ^ (-s) =
          ((Real.exp (∑ v : InfinitePlace K, archLocalLogHeight fan m (x v)) : ℝ) : ℂ) ^ (-s) *
            ((Real.exp (d.sum fun v y => finLocalLogHeight fan m v y) : ℝ) : ℂ) ^ (-s) := by
      unfold sphericalHeight
      set A : ℝ := Real.exp (∑ v : InfinitePlace K, archLocalLogHeight fan m (x v))
      set B : ℝ := Real.exp (d.sum fun v y => finLocalLogHeight fan m v y)
      have hA_pos : 0 < A := Real.exp_pos _
      have hB_pos : 0 < B := Real.exp_pos _
      have hAB_pos : 0 < A * B := mul_pos hA_pos hB_pos
      rw [Real.exp_add]
      change ((A * B : ℝ) : ℂ) ^ (-s) = ((A : ℝ) : ℂ) ^ (-s) * ((B : ℝ) : ℂ) ^ (-s)
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hAB_pos.ne' : ((A * B : ℝ) : ℂ) ≠ 0),
        ← Complex.ofReal_log hAB_pos.le, Real.log_mul hA_pos.ne' hB_pos.ne',
        Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hA_pos.ne' : ((A : ℝ) : ℂ) ≠ 0),
        ← Complex.ofReal_log hA_pos.le,
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hB_pos.ne' : ((B : ℝ) : ℂ) ≠ 0),
        ← Complex.ofReal_log hB_pos.le]
    have hchar_split :
        sphericalAddChar (-χ) (x, d) =
          sphericalAddChar (-χ) (x, 0) * sphericalAddChar (-χ) (0, d) := by
      have hpair : ((x, d) : SphericalToricGroup fan) = (x, 0) + (0, d) :=
        Prod.ext (add_zero x).symm (zero_add d).symm
      rw [hpair, AddChar.map_add_eq_mul]
    rw [hM_eq, hH_split, hchar_split]
    ring
  obtain ⟨hint_arch, heq_arch⟩ :=
    archGlobalTransform_eq_integral fan hm_pos (lt_trans zero_lt_one hs) χ
  obtain ⟨hsum_disc_norm, _, heq_disc⟩ :=
    discGlobalTransform_eq_regEuler_mul_L h_aniso hm_pos hm_gal hM hS_fin hS_bad hs χ
  have hint_disc : Integrable (globalDiscTerm fan m M_mult S s χ) Measure.count :=
    integrable_count_iff.mpr hsum_disc_norm
  have hint_prod :
      Integrable (fun p : SphericalToricGroup fan =>
        F_arch p.1 * globalDiscTerm fan m M_mult S s χ p.2) (sphericalHaar fan) := by
    unfold sphericalHaar
    exact Integrable.smul_prod hint_arch hint_disc
  have hfn_eq :
      (fun p : SphericalToricGroup fan =>
        (sphericalMIndicator fan M_mult S p : ℂ) *
          (sphericalHeight fan m p : ℂ) ^ (-s) *
          sphericalAddChar (-χ) p) =
      (fun p : SphericalToricGroup fan =>
        F_arch p.1 * globalDiscTerm fan m M_mult S s χ p.2) :=
    funext hpt
  rw [hfn_eq]
  refine ⟨hint_prod, ?_⟩
  unfold sphericalHaar
  have hcount_tsum :
      (∫ d : DiscToricSpace fan, globalDiscTerm fan m M_mult S s χ d ∂Measure.count) =
        ∑' d : DiscToricSpace fan, globalDiscTerm fan m M_mult S s χ d := by
    rw [MeasureTheory.integral_countable hint_disc]
    refine tsum_congr fun d => ?_
    simp [MeasureTheory.measureReal_def]
  rw [integral_prod_mul, heq_arch, hcount_tsum, heq_disc, mul_assoc]

private def regOrbitL {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM)
    (χ : SphericalToricChar fan) (s : ℂ) : ℂ :=
  if orbitPullbackChar h_aniso O χ = 1 then
    SphericalGrossenchar.poleRemovedL1 (orbitFixedField O) s
  else
    (s - 1) * (orbitPullbackChar h_aniso O χ).L s

private lemma differentiable_regOrbitL {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (χ : SphericalToricChar fan) :
    Differentiable ℂ (regOrbitL h_aniso O χ) := by
  unfold regOrbitL
  by_cases h1 : orbitPullbackChar h_aniso O χ = 1
  · simp only [h1, ↓reduceIte]
    exact SphericalGrossenchar.differentiable_poleRemovedL1
  · simp only [h1, ↓reduceIte]
    exact (differentiable_id.sub_const 1).mul
      ((orbitPullbackChar h_aniso O χ).differentiable_L_of_ne_one h1)

private lemma regOrbitL_eq_of_ne_one {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (χ : SphericalToricChar fan)
    {s : ℂ} (hs : s ≠ 1) :
    regOrbitL h_aniso O χ s = (s - 1) * (orbitPullbackChar h_aniso O χ).L s := by
  unfold regOrbitL
  by_cases h1 : orbitPullbackChar h_aniso O χ = 1
  · rw [ite_eq_left h1, h1]
    exact SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hs
  · exact ite_eq_right h1

private lemma regOrbitL_at_one {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) (χ : SphericalToricChar fan) :
    regOrbitL h_aniso O χ 1 =
      if orbitPullbackChar h_aniso O χ = 1 then
        (SphericalGrossenchar.residueL1 (orbitFixedField O) : ℂ)
      else 0 := by
  unfold regOrbitL
  by_cases h1 : orbitPullbackChar h_aniso O χ = 1
  · simp only [h1, ↓reduceIte, SphericalGrossenchar.poleRemovedL1_one]
  · simp only [h1, ↓reduceIte, sub_self, zero_mul]

private lemma exists_norm_regOrbitL_le {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {hm_pos : ∀ i : R, 1 ≤ m i}
    {hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i}
    {M_mult : Set (R → ℕ)} {hM : QuasiCampanaMultiplicitySet fan m M_mult}
    (O : WeightOneOrbit fan hm_pos hm_gal hM) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    ∃ C_O : ℝ, 0 < C_O ∧
      ∀ {s : ℂ}, 1 - 2 * η ≤ s.re → ∀ χ : SphericalToricChar fan,
        ‖regOrbitL h_aniso O χ s‖ ≤
          C_O * (2 + ‖s - 1‖) *
            (2 + |s.im| + archLinNorm fan χ.lin) ^
              (2 * (Module.finrank ℚ E : ℝ) * η) := by
  let F_O := orbitFixedField O
  have hη_le1 : η ≤ 1 := hη1.trans (by norm_num)
  have hOpen : ∀ u : FinPlace F_O,
      IsOpen (((orbitUniformKer h_aniso O).comap (Idele.single (.fin u))) :
        Set (Place.fin u).Completionˣ) :=
    isOpen_comap_orbitUniformKer h_aniso O
  have hCof : ∀ᶠ u : FinPlace F_O in cofinite,
      (Place.fin u).subgroup ≤ (orbitUniformKer h_aniso O).comap (Idele.single (.fin u)) :=
    Eventually.of_forall (subgroup_le_comap_orbitUniformKer h_aniso O)
  obtain ⟨C_nt, hCnt_pos, hCnt_bd⟩ :=
    SphericalGrossenchar.uniform_vertical_strip_convexity hOpen hCof hη0 hη_le1
  obtain ⟨C_tr, hCtr_pos, hCtr_bd⟩ :=
    SphericalGrossenchar.poleRemovedL1_vertical_strip_convexity (F := F_O) hη0 hη_le1
  obtain ⟨C_fr, hCfr_nn, hCfr_bd⟩ := exists_archNorm_orbitPullbackChar_le h_aniso O
  let C_right : ℝ := ((1 : SphericalGrossenchar F_O).L (((1 + η : ℝ) : ℂ))).re
  have hCright_pos : 0 < C_right :=
    (SphericalGrossenchar.L_one_real_pos (F := F_O) (by linarith only [hη0] : 1 < 1 + η)).2
  let θ_E : ℝ := 2 * (Module.finrank ℚ E : ℝ) * η
  have hθE_nn : 0 ≤ θ_E := by positivity
  let C_O : ℝ :=
    max C_right (max C_tr (C_nt * (1 + C_fr) ^ θ_E)) + 1
  have hCO_pos : 0 < C_O := by
    have : 0 ≤ max C_right (max C_tr (C_nt * (1 + C_fr) ^ θ_E)) :=
      le_max_of_le_left hCright_pos.le
    dsimp only [C_O]; linarith
  refine ⟨C_O, hCO_pos, fun {s} hs_lo χ => ?_⟩
  have h2_im_le : 2 + |s.im| ≤ 2 + ‖s - 1‖ := by
    have h1 : (s - 1).im = s.im := by simp
    have h2 := Complex.abs_im_le_norm (s - 1)
    rw [h1] at h2
    linarith only [h2]
  have hbase_ge1 : (1 : ℝ) ≤ 2 + |s.im| + archLinNorm fan χ.lin := by
    have hlin_nn := archLinNorm_nonneg fan χ.lin
    have him_nn := abs_nonneg s.im
    linarith only [hlin_nn, him_nn]
  have hd_le : (Module.finrank ℚ F_O : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by
    have hdvd : Module.finrank ℚ F_O ≤ Module.finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ F_O E]
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    exact_mod_cast hdvd
  by_cases hs_hi : s.re ≤ 1 + η
  · have hs_neg_half : (-1 / 2 : ℝ) ≤ s.re := by linarith only [hs_lo, hη1]
    have hexp_le : (Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) / (3 / 2 + η) ≤ θ_E := by
      have hnum1 : 1 + η - s.re ≤ 3 * η := by linarith only [hs_lo]
      have hnum_nn : 0 ≤ 1 + η - s.re := by linarith only [hs_hi]
      have hden_ge : (3 / 2 : ℝ) ≤ 3 / 2 + η := by linarith only [hη0]
      have h1 : (Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) ≤
          (Module.finrank ℚ E : ℝ) * (3 * η) :=
        mul_le_mul hd_le hnum1 hnum_nn (Nat.cast_nonneg _)
      calc
        (Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) / (3 / 2 + η)
          ≤ ((Module.finrank ℚ E : ℝ) * (3 * η)) / (3 / 2 : ℝ) :=
            div_le_div₀ (by positivity) h1 (by norm_num) hden_ge
        _ = θ_E := by dsimp only [θ_E]; ring
    have hexp_nn : 0 ≤ (Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) / (3 / 2 + η) := by
      have hnum_nn : 0 ≤ 1 + η - s.re := by linarith only [hs_hi]
      have hden_pos : (0 : ℝ) < 3 / 2 + η := by linarith only [hη0]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hnum_nn) hden_pos.le
    unfold regOrbitL
    by_cases h1 : orbitPullbackChar h_aniso O χ = 1
    · rw [ite_eq_left h1]
      have hbd := hCtr_bd hs_neg_half hs_hi
      have hpow1 :
          (2 + |s.im|) ^ ((Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) / (3 / 2 + η)) ≤
            (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_E := by
        calc
          (2 + |s.im|) ^ ((Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) / (3 / 2 + η))
            ≤ (2 + |s.im| + archLinNorm fan χ.lin) ^
                ((Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) / (3 / 2 + η)) :=
              Real.rpow_le_rpow (by positivity)
                (by linarith only [archLinNorm_nonneg fan χ.lin]) hexp_nn
          _ ≤ (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_E :=
              Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
      have hCtr_le : C_tr ≤ C_O :=
        (le_max_of_le_right (le_max_left _ _)).trans (by dsimp only [C_O]; linarith)
      calc
        ‖SphericalGrossenchar.poleRemovedL1 F_O s‖
          ≤ C_tr * (2 + |s.im|) *
              (2 + |s.im|) ^ ((Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) / (3 / 2 + η)) := hbd
        _ ≤ C_O * (2 + ‖s - 1‖) *
              (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_E := by
            refine mul_le_mul
              (mul_le_mul hCtr_le h2_im_le (by positivity) hCO_pos.le)
              hpow1 (Real.rpow_nonneg (by positivity) _)
              (mul_nonneg hCO_pos.le (by positivity))
    · rw [ite_eq_right h1, norm_mul]
      have hbd := hCnt_bd (orbitPullbackChar h_aniso O χ) h1
        (orbitUniformKer_le_ker h_aniso O χ) hs_neg_half hs_hi
      have hbase_fr :
          2 + |s.im| + (orbitPullbackChar h_aniso O χ).archNorm ≤
            (1 + C_fr) * (2 + |s.im| + archLinNorm fan χ.lin) := by
        have hfr := hCfr_bd χ
        have him_nn := abs_nonneg s.im
        have hlin_nn := archLinNorm_nonneg fan χ.lin
        nlinarith
      have hpow2 :
          (2 + |s.im| + (orbitPullbackChar h_aniso O χ).archNorm) ^
              ((Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) / (3 / 2 + η)) ≤
            ((1 + C_fr) ^ θ_E) *
              (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_E := by
        calc
          (2 + |s.im| + (orbitPullbackChar h_aniso O χ).archNorm) ^
              ((Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) / (3 / 2 + η))
            ≤ ((1 + C_fr) * (2 + |s.im| + archLinNorm fan χ.lin)) ^
                ((Module.finrank ℚ F_O : ℝ) * (1 + η - s.re) / (3 / 2 + η)) :=
              Real.rpow_le_rpow
                (by linarith only [abs_nonneg s.im,
                  (orbitPullbackChar h_aniso O χ).archNorm_nonneg])
                hbase_fr hexp_nn
          _ ≤ ((1 + C_fr) * (2 + |s.im| + archLinNorm fan χ.lin)) ^ θ_E :=
              Real.rpow_le_rpow_of_exponent_le
                (one_le_mul_of_one_le_of_one_le (by linarith only [hCfr_nn]) hbase_ge1)
                hexp_le
          _ = ((1 + C_fr) ^ θ_E) * (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_E :=
              Real.mul_rpow (by linarith only [hCfr_nn]) (by linarith only [hbase_ge1])
      have hCnt_le : C_nt * (1 + C_fr) ^ θ_E ≤ C_O :=
        (le_max_of_le_right (le_max_right _ _)).trans (by dsimp only [C_O]; linarith)
      have hs1_le : ‖s - 1‖ ≤ 2 + ‖s - 1‖ := by linarith only [norm_nonneg (s - 1)]
      calc
        ‖s - 1‖ * ‖(orbitPullbackChar h_aniso O χ).L s‖
          ≤ (2 + ‖s - 1‖) *
              (C_nt * ((1 + C_fr) ^ θ_E * (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_E)) :=
            mul_le_mul hs1_le
              (hbd.trans (mul_le_mul_of_nonneg_left hpow2 hCnt_pos.le))
              (norm_nonneg _) (by positivity)
        _ = (C_nt * (1 + C_fr) ^ θ_E) * (2 + ‖s - 1‖) *
              (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_E := by ring
        _ ≤ C_O * (2 + ‖s - 1‖) *
              (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_E :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCnt_le (by positivity))
              (Real.rpow_nonneg (by linarith only [hbase_ge1]) _)
  · push Not at hs_hi
    have hs_ne1 : s ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at hs_hi
      linarith only [hs_hi, hη0]
    rw [regOrbitL_eq_of_ne_one h_aniso O χ hs_ne1, norm_mul]
    have hL : ‖(orbitPullbackChar h_aniso O χ).L s‖ ≤ C_right :=
      (orbitPullbackChar h_aniso O χ).norm_L_le_of_re_ge
        (by linarith only [hη0] : 1 < 1 + η) hs_hi.le
    have hCr_le : C_right ≤ C_O :=
      (le_max_left _ _).trans (by dsimp only [C_O]; linarith)
    have hpow_ge1 : (1 : ℝ) ≤ (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_E :=
      Real.one_le_rpow hbase_ge1 hθE_nn
    have hs1_le : ‖s - 1‖ ≤ 2 + ‖s - 1‖ := by linarith only [norm_nonneg (s - 1)]
    calc
      ‖s - 1‖ * ‖(orbitPullbackChar h_aniso O χ).L s‖
        ≤ (2 + ‖s - 1‖) * C_O :=
          mul_le_mul hs1_le (hL.trans hCr_le) (norm_nonneg _) (by positivity)
      _ = C_O * (2 + ‖s - 1‖) * 1 := by ring
      _ ≤ C_O * (2 + ‖s - 1‖) * (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_E :=
          mul_le_mul_of_nonneg_left hpow_ge1 (mul_nonneg hCO_pos.le (by positivity))

private lemma bernoulli_prod_one_sub_ge {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (x : ι → ℝ) (hx0 : ∀ i ∈ J, 0 ≤ x i) (hx1 : ∀ i ∈ J, x i ≤ 1) :
    1 - (∑ i ∈ J, x i) ≤ ∏ i ∈ J, (1 - x i) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa0 := hx0 a (Finset.mem_insert_self a J)
    have hxa1 := hx1 a (Finset.mem_insert_self a J)
    have hJ0 : ∀ i ∈ J, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have hJ1 : ∀ i ∈ J, x i ≤ 1 := fun i hi => hx1 i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ J, (1 - x i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hJ1 i hi)
    by_cases hsum : 1 - (∑ i ∈ J, x i) ≤ 0
    · have hlhs : 1 - (x a + ∑ i ∈ J, x i) ≤ 0 := by linarith only [hsum, hxa0]
      exact hlhs.trans (mul_nonneg (sub_nonneg.mpr hxa1) hprod_nn)
    · push Not at hsum
      have h1 : (1 - x a) * (1 - ∑ i ∈ J, x i) ≤ (1 - x a) * ∏ i ∈ J, (1 - x i) :=
        mul_le_mul_of_nonneg_left (ih hJ0 hJ1) (sub_nonneg.mpr hxa1)
      have hsum_nn : 0 ≤ ∑ i ∈ J, x i := Finset.sum_nonneg hJ0
      have h2 : 1 - (x a + ∑ i ∈ J, x i) ≤ (1 - x a) * (1 - ∑ i ∈ J, x i) := by
        nlinarith only [hxa0, hsum_nn]
      exact h2.trans h1

private lemma exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : (1 : ℝ) ≤ (1 - x) * (1 + 2 * x) := by nlinarith only [hx0, hx_half]
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith only [this]
  have h3 : (1 : ℝ) ≤ (1 - x) * Real.exp (2 * x) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith only [hx_half]))
  have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-2 * x)).le
  rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
  have hzero : 2 * x + -2 * x = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one] at hmul
  exact hmul

private lemma addChar_sum_eq_ite_aux {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ : AddChar G ℂ) :
    (∑ g : G, ψ g) =
      if (∀ g : G, ψ g = 1) then (Fintype.card G : ℂ) else 0 := by
  by_cases hall : ∀ g : G, ψ g = 1
  · rw [ite_eq_left hall, Finset.sum_congr rfl (fun g _ => hall g),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨g₀, hg₀⟩ := hall
    have hshift : (∑ g : G, ψ g) = ψ g₀ * ∑ g : G, ψ g := by
      calc
        (∑ g : G, ψ g) = ∑ g : G, ψ (g + g₀) :=
          (Fintype.sum_equiv (Equiv.addRight g₀) (fun g => ψ (g + g₀)) (fun g => ψ g)
            (fun _ => rfl)).symm
        _ = ∑ g : G, (ψ g₀ * ψ g) :=
          Finset.sum_congr rfl fun g _ => by rw [AddChar.map_add_eq_mul, mul_comm]
        _ = ψ g₀ * ∑ g : G, ψ g := (Finset.mul_sum _ _ _).symm
    have hsub : (1 - ψ g₀) * (∑ g : G, ψ g) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp hsub with h0 | hsum0
    · exact (hg₀ (sub_eq_zero.mp h0).symm).elim
    · exact hsum0

private def vMaxSubgroup {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult) :
    AddSubgroup (SphericalToricChar fan) where
  carrier := {χ : SphericalToricChar fan |
    ∀ O : WeightOneOrbit fan hm_pos hm_gal hM, orbitPullbackChar h_aniso O χ = 1}
  zero_mem' O := by
    apply SphericalGrossenchar.ext
    intro α
    change sphericalAddChar (-(0 : SphericalToricChar fan))
      (Multiplicative.toAdd (orbitToSpherical h_aniso O α)) = 1
    rw [neg_zero, sphericalAddChar_zero]
  add_mem' {χ₁ χ₂} h₁ h₂ O := by
    apply SphericalGrossenchar.ext
    intro α
    have heq₁ : sphericalAddChar (-χ₁)
        (Multiplicative.toAdd (orbitToSpherical h_aniso O α)) = 1 :=
      congrArg (fun ψ : SphericalGrossenchar (orbitFixedField O) => ψ α) (h₁ O)
    have heq₂ : sphericalAddChar (-χ₂)
        (Multiplicative.toAdd (orbitToSpherical h_aniso O α)) = 1 :=
      congrArg (fun ψ : SphericalGrossenchar (orbitFixedField O) => ψ α) (h₂ O)
    change sphericalAddChar (-(χ₁ + χ₂))
      (Multiplicative.toAdd (orbitToSpherical h_aniso O α)) = 1
    have hneg : -(χ₁ + χ₂) = (-χ₁) + (-χ₂) := by abel
    rw [hneg, sphericalAddChar_add, heq₁, heq₂, mul_one]
  neg_mem' {χ} h O := by
    apply SphericalGrossenchar.ext
    intro α
    have heq : sphericalAddChar (-χ)
        (Multiplicative.toAdd (orbitToSpherical h_aniso O α⁻¹)) = 1 :=
      congrArg (fun ψ : SphericalGrossenchar (orbitFixedField O) => ψ α⁻¹) (h O)
    rw [map_inv, toAdd_inv, AddChar.map_neg_eq_inv] at heq
    have h1 : sphericalAddChar (-χ)
        (Multiplicative.toAdd (orbitToSpherical h_aniso O α)) = 1 :=
      inv_eq_one.mp heq
    have hprod : sphericalAddChar (-(-χ))
        (Multiplicative.toAdd (orbitToSpherical h_aniso O α)) *
      sphericalAddChar (-χ)
        (Multiplicative.toAdd (orbitToSpherical h_aniso O α)) = 1 := by
      rw [← sphericalAddChar_add, neg_add_cancel, sphericalAddChar_zero]
    rw [h1, mul_one] at hprod
    exact hprod

private lemma finite_vMaxSubgroup {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult) :
    ((vMaxSubgroup h_aniso hm_pos hm_gal hM : Set (SphericalToricChar fan))).Finite := by
  refine (finite_ker_sphericalCharCoord h_aniso fan).subset fun χ hχ => ?_
  have hlin0 : χ.lin = 0 := lin_eq_zero_of_all_orbitPullbackChar_eq_one h_aniso hχ
  change sphericalCharCoord h_aniso fan χ = 0
  funext k
  apply Int.cast_injective (α := ℝ)
  rw [Pi.zero_apply, Int.cast_zero, sphericalCharCoord_cast h_aniso χ k, hlin0, LinearMap.zero_apply]

private def goodW1Finset {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ))
    (v : FinPlace K) : Finset ↥(DiscToricFiber fan v) :=
  ((weightOneVecs fan m M_mult).filter (fun n => IsDvInvariantFanVec fan v n)).attach.image
    (fun n => (discFiberEquivRayVec fan v).symm ⟨n.1, (Finset.mem_filter.mp n.2).2⟩)

private def goodLowFinset {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ))
    (S : Set (Place K)) (v : FinPlace K) : Finset ↥(DiscToricFiber fan v) :=
  if Place.fin v ∉ S then insert 0 (goodW1Finset fan m M_mult v) else {0}

private lemma local_goodLow_den_lower_bound {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R] [Nonempty R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (hS_bad : toricBadPlaces K E ⊆ S)
    {σ : ℝ} (hσ : 1 < σ) (v : FinPlace K) :
    let B_max : ℕ := Fintype.card (WeightOneOrbit fan hm_pos hm_gal hM) * Module.finrank K E
    let K_B : ℝ := (B_max : ℝ) ^ 2 + (1 + (B_max : ℝ)) * (B_max : ℝ) + 1
    let x_err : ℝ := K_B * (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ))
    let den_re : ℝ :=
      ∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
        ∏ u : FinPlace.Above (algebraMap K (orbitFixedField O)) v,
          (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-σ))
    let loc_sum : ℝ :=
      ∑ c ∈ goodLowFinset fan m M_mult S v,
        localMIndicator fan M_mult S v c * Real.exp (-(σ * finLocalLogHeight fan m v c))
    ((1 / 2 : ℝ) ^ B_max ≤ loc_sum * den_re) ∧
      (Place.fin v ∉ S → 1 - x_err ≤ loc_sum * den_re) := by
  classical
  intro B_max K_B x_err den_re loc_sum
  let Idx := Σ O : WeightOneOrbit fan hm_pos hm_gal hM,
    FinPlace.Above (algebraMap K (orbitFixedField O)) v
  let z0 (idx : Idx) : ℝ := (idx.2.1.asIdeal.absNorm : ℝ) ^ (-σ)
  have hden_idx : den_re = ∏ idx : Idx, (1 - z0 idx) :=
    (Fintype.prod_sigma (f := fun idx : Idx => 1 - z0 idx)).symm
  have hcard_Idx : Fintype.card Idx ≤ B_max := by
    dsimp only [Idx, B_max]
    rw [Fintype.card_sigma]
    have h1 : (∑ O : WeightOneOrbit fan hm_pos hm_gal hM,
        Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v)) ≤
        ∑ _O : WeightOneOrbit fan hm_pos hm_gal hM, Module.finrank K E := by
      refine Finset.sum_le_sum fun O _ => ?_
      have hsum := Place.sum_relDeg K (orbitFixedField O) (.fin v)
      let embP : FinPlace.Above (algebraMap K (orbitFixedField O)) v →
          Place.Above (algebraMap K (orbitFixedField O)) (.fin v) :=
        fun u => ⟨.fin u.1, by rw [Place.comap_fin, u.2]⟩
      have hembP_inj : Function.Injective embP := fun a b h =>
        Subtype.ext (Place.fin.inj (congrArg Subtype.val h))
      have hsub : Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v) ≤
          Module.finrank K (orbitFixedField O) := by
        calc
          Fintype.card (FinPlace.Above (algebraMap K (orbitFixedField O)) v)
            = (Finset.univ.image embP).card := by
                rw [Finset.card_image_of_injective _ hembP_inj, Finset.card_univ]
          _ = ∑ _w ∈ Finset.univ.image embP, 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ w ∈ Finset.univ.image embP,
                w.1.relDeg (algebraMap K (orbitFixedField O)) :=
                Finset.sum_le_sum fun w _ =>
                  Place.relDeg_pos (algebraMap K (orbitFixedField O)) w.1
          _ ≤ ∑ w : Place.Above (algebraMap K (orbitFixedField O)) (.fin v),
                w.1.relDeg (algebraMap K (orbitFixedField O)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => Nat.zero_le _)
          _ = Module.finrank K (orbitFixedField O) := hsum
      have hdvd : Module.finrank K (orbitFixedField O) ≤ Module.finrank K E := by
        rw [← Module.finrank_mul_finrank K (orbitFixedField O) E]
        exact Nat.le_mul_of_pos_right _ Module.finrank_pos
      exact hsub.trans hdvd
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hz0_bounds : ∀ idx : Idx, 0 ≤ z0 idx ∧ z0 idx ≤ (v.asIdeal.absNorm : ℝ) ^ (-σ) ∧
      z0 idx ≤ 1 / 2 := by
    intro idx
    have hqv_ge2 := two_le_absNorm_finPlace_real v
    have hqv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith only [hqv_ge2]
    have hf_pos := idx.2.1.relF_pos (algebraMap K (orbitFixedField idx.1))
    have hnorm_ge : (v.asIdeal.absNorm : ℝ) ≤ (idx.2.1.asIdeal.absNorm : ℝ) := by
      have h2 : v.asIdeal.absNorm ≤ idx.2.1.asIdeal.absNorm := by
        rw [FinPlace.absNorm_relF idx.2.2]
        exact Nat.le_self_pow hf_pos.ne' _
      exact_mod_cast h2
    have hqu_pos : (0 : ℝ) < (idx.2.1.asIdeal.absNorm : ℝ) :=
      lt_of_lt_of_le hqv_pos hnorm_ge
    have hle_qv : z0 idx ≤ (v.asIdeal.absNorm : ℝ) ^ (-σ) := by
      dsimp only [z0]
      rw [Real.rpow_neg hqu_pos.le, Real.rpow_neg hqv_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hqv_pos _)
        (Real.rpow_le_rpow hqv_pos.le hnorm_ge (by linarith only [hσ]))
    have hqv_half : (v.asIdeal.absNorm : ℝ) ^ (-σ) ≤ 1 / 2 := by
      have h1 : (v.asIdeal.absNorm : ℝ) ^ (-σ) ≤ (v.asIdeal.absNorm : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_finPlace_real v).le
          (by linarith only [hσ])
      have h2 : (v.asIdeal.absNorm : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg hqv_pos.le, Real.rpow_one]
        exact (inv_le_comm₀ hqv_pos (by norm_num)).mpr (by linarith only [hqv_ge2])
      exact h1.trans h2
    exact ⟨Real.rpow_nonneg hqu_pos.le _, hle_qv, hle_qv.trans hqv_half⟩
  have hden_ge_half : ((1 / 2 : ℝ) ^ B_max) ≤ den_re := by
    rw [hden_idx]
    calc
      ((1 / 2 : ℝ) ^ B_max)
        ≤ ((1 / 2 : ℝ) ^ Fintype.card Idx) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_Idx
      _ = ∏ _idx : Idx, (1 / 2 : ℝ) := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ idx : Idx, (1 - z0 idx) := by
          gcongr with idx _
          linarith only [(hz0_bounds idx).2.2]
  have hsum_ge_one : (1 : ℝ) ≤ loc_sum := by
    have h0_mem : (0 : ↥(DiscToricFiber fan v)) ∈ goodLowFinset fan m M_mult S v := by
      unfold goodLowFinset
      by_cases hv : Place.fin v ∉ S
      · rw [ite_eq_left hv]; exact Finset.mem_insert_self 0 _
      · rw [ite_eq_right hv]; exact Finset.mem_singleton_self 0
    have h0_val :
        localMIndicator fan M_mult S v 0 *
          Real.exp (-(σ * finLocalLogHeight fan m v 0)) = 1 := by
      rw [localMIndicator_zero fan hM, finLocalLogHeight_zero, mul_zero, neg_zero,
        Real.exp_zero, mul_one]
    dsimp only [loc_sum]
    rw [← h0_val]
    exact Finset.single_le_sum
      (f := fun c : ↥(DiscToricFiber fan v) =>
        localMIndicator fan M_mult S v c * Real.exp (-(σ * finLocalLogHeight fan m v c)))
      (fun c _ => mul_nonneg (localMIndicator_bounds fan M_mult S v c).1 (Real.exp_pos _).le)
      h0_mem
  have hfirst : ((1 / 2 : ℝ) ^ B_max) ≤ loc_sum * den_re := by
    calc
      ((1 / 2 : ℝ) ^ B_max) = 1 * ((1 / 2 : ℝ) ^ B_max) := (one_mul _).symm
      _ ≤ loc_sum * den_re :=
          mul_le_mul hsum_ge_one hden_ge_half (by positivity) (zero_le_one.trans hsum_ge_one)
  refine ⟨hfirst, fun hv_good => ?_⟩
  have hunr := hunr_of_not_mem_S hS_bad hv_good
  have he_v : (chosenFinAbove K E v).relE (algebraMap K E) = 1 :=
    hunr ⟨chosenFinAbove K E v, chosenFinAbove_comap K E v⟩
  have hqv_ge2 := two_le_absNorm_finPlace_real v
  have hqv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith only [hqv_ge2]
  have h0_not_W1 : (0 : ↥(DiscToricFiber fan v)) ∉ goodW1Finset fan m M_mult v := by
    intro hmem
    unfold goodW1Finset at hmem
    obtain ⟨n, _, hn_eq⟩ := Finset.mem_image.mp hmem
    have hval := congrArg (fun c => (discFiberEquivRayVec fan v c).1) hn_eq
    rw [(discFiberEquivRayVec fan v).apply_symm_apply, discFiberEquivRayVec_zero] at hval
    have hw1 := (mem_weightOneVecs_iff fan hm_pos M_mult n.1).mp (Finset.mem_filter.mp n.2).1
    rw [hval] at hw1
    have h0w : (∑ i : R, ((0 : R → ℕ) i : ℚ) / (m i : ℚ)) = 0 := by simp
    linarith [hw1.2.2]
  have hmem_W1 : ∀ c : ↥(DiscToricFiber fan v),
      c ∈ goodW1Finset fan m M_mult v ↔
        (discFiberEquivRayVec fan v c).1 ∈ weightOneVecs fan m M_mult := by
    intro c
    unfold goodW1Finset
    constructor
    · intro hmem
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hmem
      rw [(discFiberEquivRayVec fan v).apply_symm_apply]
      exact (Finset.mem_filter.mp n.2).1
    · intro hw1
      have hfilt : (discFiberEquivRayVec fan v c).1 ∈
          (weightOneVecs fan m M_mult).filter (fun n => IsDvInvariantFanVec fan v n) :=
        Finset.mem_filter.mpr ⟨hw1, (discFiberEquivRayVec fan v c).2⟩
      exact Finset.mem_image.mpr
        ⟨⟨(discFiberEquivRayVec fan v c).1, hfilt⟩, Finset.mem_attach _ _,
          (discFiberEquivRayVec fan v).symm_apply_apply c⟩
  let I_1 : Finset Idx :=
    Finset.univ.filter fun idx : Idx =>
      idx.2.1.relF (algebraMap K (orbitFixedField idx.1)) = 1
  let I_2 : Finset Idx :=
    Finset.univ.filter fun idx : Idx =>
      ¬(idx.2.1.relF (algebraMap K (orbitFixedField idx.1)) = 1)
  have hW1_sum_eq :
      (∑ c ∈ goodW1Finset fan m M_mult v,
        localMIndicator fan M_mult S v c * Real.exp (-(σ * finLocalLogHeight fan m v c))) =
      ∑ idx ∈ I_1, z0 idx := by
    have hloc_c : ∀ c ∈ goodW1Finset fan m M_mult v,
        localMIndicator fan M_mult S v c * Real.exp (-(σ * finLocalLogHeight fan m v c)) =
          (v.asIdeal.absNorm : ℝ) ^ (-σ) := by
      intro c hc
      have hw1_prop := (mem_weightOneVecs_iff fan hm_pos M_mult _).mp ((hmem_W1 c).mp hc)
      unfold localMIndicator
      rw [ite_eq_left hv_good, ite_eq_left hw1_prop.1, one_mul]
      have hw_r :
          (∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℝ) / (m i : ℝ))) = 1 := by
        have hq :
            ((∑ i : R, (((discFiberEquivRayVec fan v c).1 i : ℚ) / (m i : ℚ)) : ℚ) : ℝ) =
              1 := by exact_mod_cast hw1_prop.2.2
        simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast] using hq
      rw [finLocalLogHeight_eq_rayVec, he_v, Nat.cast_one, div_one, hw_r,
        one_mul, mul_one, Real.rpow_def_of_pos hqv_pos]
      congr 1; ring
    rw [Finset.sum_congr rfl hloc_c]
    let actW : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
      weightOneMulAction fan hm_pos hm_gal hM
    let sW : Setoid ↥(weightOneVecs fan m M_mult) := @MulAction.orbitRel Gal(E/K) _ _ actW
    symm
    refine Finset.sum_bij
      (fun (idx : Idx) (hidx : idx ∈ I_1) =>
        (orbitFixedCosetEquivDvFiber idx.1 v
          ((orbitFixedCosetEquivDegOne idx.1 hunr).symm
            ⟨idx.2, (Finset.mem_filter.mp hidx).2⟩)).1)
      (fun idx hidx =>
        (hmem_W1 _).mpr
          (orbitFixedCosetEquivDvFiber idx.1 v
            ((orbitFixedCosetEquivDegOne idx.1 hunr).symm
              ⟨idx.2, (Finset.mem_filter.mp hidx).2⟩)).2.choose)
      (fun ⟨O₁, u₁⟩ h₁ ⟨O₂, u₂⟩ h₂ heq => by
        let q₁ := (orbitFixedCosetEquivDegOne O₁ hunr).symm
          ⟨u₁, (Finset.mem_filter.mp h₁).2⟩
        let q₂ := (orbitFixedCosetEquivDegOne O₂ hunr).symm
          ⟨u₂, (Finset.mem_filter.mp h₂).2⟩
        let c₁ := orbitFixedCosetEquivDvFiber O₁ v q₁
        let c₂ := orbitFixedCosetEquivDvFiber O₂ v q₂
        have hc : c₁.1 = c₂.1 := heq
        have hsub : (⟨(discFiberEquivRayVec fan v c₁.1).1, c₁.2.choose⟩ :
            ↥(weightOneVecs fan m M_mult)) =
            ⟨(discFiberEquivRayVec fan v c₂.1).1, c₂.2.choose⟩ :=
          Subtype.ext (congrArg (fun x => (discFiberEquivRayVec fan v x).1) hc)
        have hO : O₁ = O₂ :=
          c₁.2.choose_spec.symm.trans
            ((congrArg (@Quotient.mk _ sW) hsub).trans c₂.2.choose_spec)
        subst hO
        have hq : q₁ = q₂ :=
          (orbitFixedCosetEquivDvFiber O₁ v).injective (Subtype.ext hc)
        have hu : (⟨u₁, (Finset.mem_filter.mp h₁).2⟩ :
            {u : FinPlace.Above (algebraMap K (orbitFixedField O₁)) v //
              u.1.relF (algebraMap K (orbitFixedField O₁)) = 1}) =
            ⟨u₂, (Finset.mem_filter.mp h₂).2⟩ :=
          (orbitFixedCosetEquivDegOne O₁ hunr).symm.injective hq
        exact congrArg (Sigma.mk O₁) (congrArg Subtype.val hu))
      (fun c hc => by
        let hw1 := (hmem_W1 c).mp hc
        let O : WeightOneOrbit fan hm_pos hm_gal hM :=
          @Quotient.mk _ sW ⟨(discFiberEquivRayVec fan v c).1, hw1⟩
        let q := (orbitFixedCosetEquivDvFiber O v).symm ⟨c, ⟨hw1, rfl⟩⟩
        let u := orbitFixedCosetEquivDegOne O hunr q
        have hmem : (⟨O, u.1⟩ : Idx) ∈ I_1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
        refine ⟨⟨O, u.1⟩, hmem, ?_⟩
        have hu_eq : (⟨u.1, (Finset.mem_filter.mp hmem).2⟩ :
            {u : FinPlace.Above (algebraMap K (orbitFixedField O)) v //
              u.1.relF (algebraMap K (orbitFixedField O)) = 1}) = u := Subtype.ext rfl
        change (orbitFixedCosetEquivDvFiber O v
          ((orbitFixedCosetEquivDegOne O hunr).symm
            ⟨u.1, (Finset.mem_filter.mp hmem).2⟩)).1 = c
        rw [hu_eq, (orbitFixedCosetEquivDegOne O hunr).symm_apply_apply]
        exact congrArg Subtype.val
          ((orbitFixedCosetEquivDvFiber O v).apply_symm_apply ⟨c, ⟨hw1, rfl⟩⟩))
      (fun ⟨O, u₀⟩ hidx => by
        dsimp only [z0]
        have h1 : u₀.1.asIdeal.absNorm = v.asIdeal.absNorm := by
          rw [FinPlace.absNorm_relF u₀.2, (Finset.mem_filter.mp hidx).2, pow_one]
        rw [h1])
  have hAv_eq : loc_sum = 1 + ∑ idx ∈ I_1, z0 idx := by
    dsimp only [loc_sum]
    unfold goodLowFinset
    rw [ite_eq_left hv_good]
    rw [Finset.sum_insert h0_not_W1, hW1_sum_eq]
    congr 1
    rw [localMIndicator_zero fan hM, finLocalLogHeight_zero, mul_zero, neg_zero,
      Real.exp_zero, mul_one]
  set S_1 : ℝ := ∑ idx ∈ I_1, z0 idx
  set S_2 : ℝ := ∑ idx ∈ I_2, z0 idx
  have hS1_nn : 0 ≤ S_1 := Finset.sum_nonneg fun idx _ => (hz0_bounds idx).1
  have hS2_nn : 0 ≤ S_2 := Finset.sum_nonneg fun idx _ => (hz0_bounds idx).1
  have hsum_all : (∑ idx : Idx, z0 idx) = S_1 + S_2 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun idx : Idx => idx.2.1.relF (algebraMap K (orbitFixedField idx.1)) = 1) z0).symm
  have hbern : 1 - (S_1 + S_2) ≤ den_re := by
    rw [hden_idx, ← hsum_all]
    exact bernoulli_prod_one_sub_ge Finset.univ z0
      (fun idx _ => (hz0_bounds idx).1)
      (fun idx _ => ((hz0_bounds idx).2.2).trans (by norm_num))
  have hS1_bd : S_1 ≤ (B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(1 : ℝ)) := by
    have h1 : S_1 ≤ ∑ _idx ∈ I_1, (v.asIdeal.absNorm : ℝ) ^ (-σ) :=
      Finset.sum_le_sum fun idx _ => (hz0_bounds idx).2.1
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard1 : (I_1.card : ℝ) ≤ (B_max : ℝ) := by
      exact_mod_cast (Finset.card_le_univ I_1).trans hcard_Idx
    have hrpow1 : (v.asIdeal.absNorm : ℝ) ^ (-σ) ≤ (v.asIdeal.absNorm : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_finPlace_real v).le
        (by linarith only [hσ])
    exact h1.trans (mul_le_mul hcard1 hrpow1 (Real.rpow_nonneg hqv_pos.le _) (Nat.cast_nonneg _))
  have hS1_le_B : S_1 ≤ (B_max : ℝ) := by
    refine hS1_bd.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (one_lt_absNorm_finPlace_real v).le (by norm_num)
  have hS2_bd : S_2 ≤ (B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) := by
    have hz2 : ∀ idx ∈ I_2, z0 idx ≤ (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) := by
      intro idx hidx
      have hf_ne1 : idx.2.1.relF (algebraMap K (orbitFixedField idx.1)) ≠ 1 :=
        (Finset.mem_filter.mp hidx).2
      have hf_pos := idx.2.1.relF_pos (algebraMap K (orbitFixedField idx.1))
      have hf_ge2 : 2 ≤ idx.2.1.relF (algebraMap K (orbitFixedField idx.1)) := by omega
      have hnorm_ge2 : (v.asIdeal.absNorm : ℝ) ^ 2 ≤ (idx.2.1.asIdeal.absNorm : ℝ) := by
        rw [FinPlace.absNorm_relF idx.2.2, Nat.cast_pow]
        exact pow_le_pow_right₀ (one_lt_absNorm_finPlace_real v).le hf_ge2
      have hqu_pos : (0 : ℝ) < (idx.2.1.asIdeal.absNorm : ℝ) :=
        lt_of_lt_of_le (pow_pos hqv_pos 2) hnorm_ge2
      dsimp only [z0]
      have ha : (idx.2.1.asIdeal.absNorm : ℝ) ^ (-σ) ≤
          ((v.asIdeal.absNorm : ℝ) ^ 2) ^ (-σ) := by
        rw [Real.rpow_neg hqu_pos.le, Real.rpow_neg (pow_pos hqv_pos 2).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos hqv_pos 2) _)
          (Real.rpow_le_rpow (pow_pos hqv_pos 2).le hnorm_ge2 (by linarith only [hσ]))
      have hb : ((v.asIdeal.absNorm : ℝ) ^ 2) ^ (-σ) ≤
          (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast (v.asIdeal.absNorm : ℝ) 2, ← Real.rpow_mul hqv_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_finPlace_real v).le
          (by push_cast; linarith only [hσ])
      exact ha.trans hb
    have h1 := Finset.sum_le_sum hz2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard2 : (I_2.card : ℝ) ≤ (B_max : ℝ) := by
      exact_mod_cast (Finset.card_le_univ I_2).trans hcard_Idx
    exact h1.trans (mul_le_mul_of_nonneg_right hcard2 (Real.rpow_nonneg hqv_pos.le _))
  have hsq_q1 : ((v.asIdeal.absNorm : ℝ) ^ (-(1 : ℝ))) ^ 2 =
      (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hqv_pos.le]
    congr 1; norm_num
  have herr_bd : S_1 ^ 2 + (1 + S_1) * S_2 ≤ x_err := by
    have h1 : S_1 ^ 2 ≤ ((B_max : ℝ) ^ 2) * (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) := by
      calc
        S_1 ^ 2 ≤ ((B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(1 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hS1_nn hS1_bd 2
        _ = ((B_max : ℝ) ^ 2) * (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) := by
          rw [mul_pow, hsq_q1]
    have h2 : (1 + S_1) * S_2 ≤
        ((1 + (B_max : ℝ)) * (B_max : ℝ)) * (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) := by
      calc
        (1 + S_1) * S_2
          ≤ (1 + (B_max : ℝ)) * ((B_max : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ))) :=
            mul_le_mul (add_le_add le_rfl hS1_le_B) hS2_bd hS2_nn (by positivity)
        _ = ((1 + (B_max : ℝ)) * (B_max : ℝ)) *
              (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) := by ring
    have hq2_nn : 0 ≤ (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_nonneg hqv_pos.le _
    dsimp only [x_err, K_B]
    have hsum12 := add_le_add h1 h2
    linarith only [hsum12, hq2_nn]
  rw [hAv_eq]
  calc
    1 - x_err
      ≤ 1 - (S_1 ^ 2 + (1 + S_1) * S_2) := sub_le_sub_left herr_bd 1
    _ = (1 + S_1) * (1 - (S_1 + S_2)) := by ring
    _ ≤ (1 + S_1) * den_re :=
        mul_le_mul_of_nonneg_left hbern (by linarith only [hS1_nn])

private lemma vMax_globalRegEuler_sum_pos {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    ∃ c_V : ℝ, 0 < c_V ∧
      (∑' χ : ↥(vMaxSubgroup h_aniso hm_pos hm_gal hM),
        globalRegEuler h_aniso hm_pos hm_gal hM S 1 χ.1) = (c_V : ℂ) := by
  classical
  let V_max := vMaxSubgroup h_aniso hm_pos hm_gal hM
  have : Finite ↥V_max := (finite_vMaxSubgroup h_aniso hm_pos hm_gal hM).to_subtype
  cases nonempty_fintype ↥V_max
  have hV_card_pos : (0 : ℝ) < (Fintype.card ↥V_max : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let B_max : ℕ := Fintype.card (WeightOneOrbit fan hm_pos hm_gal hM) * Module.finrank K E
  let K_B : ℝ := (B_max : ℝ) ^ 2 + (1 + (B_max : ℝ)) * (B_max : ℝ) + 1
  have hKB_pos : 0 < K_B := by dsimp only [K_B]; positivity
  let x_err (v : FinPlace K) : ℝ := K_B * (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ))
  have hx_nn (v : FinPlace K) : 0 ≤ x_err v :=
    mul_nonneg hKB_pos.le (Real.rpow_nonneg (zero_le_one.trans (one_lt_absNorm_finPlace_real v).le) _)
  have hx_sum : Summable x_err :=
    (FinPlace.summable_absNorm K one_lt_two).mul_left K_B
  have hSfin_set : {v : FinPlace K | Place.fin v ∈ S}.Finite :=
    hS_fin.preimage (Function.Injective.injOn (fun _ _ h => Place.fin.inj h))
  have hlarge_cof : ∀ᶠ v : FinPlace K in cofinite, x_err v ≤ 1 / 2 :=
    hx_sum.tendsto_cofinite_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hexc_fin : {v : FinPlace K | Place.fin v ∈ S ∨ ¬(x_err v ≤ 1 / 2)}.Finite :=
    hSfin_set.union (eventually_cofinite.mp hlarge_cof)
  let B_exc : Finset (FinPlace K) := hexc_fin.toFinset
  let g_min (v : FinPlace K) : ℝ :=
    if v ∈ B_exc then ((1 / 2 : ℝ) ^ B_max) else (1 - x_err v)
  have hg_pos (v : FinPlace K) : 0 < g_min v := by
    dsimp only [g_min]
    split_ifs with hv
    · positivity
    · have hnot : ¬(Place.fin v ∈ S ∨ ¬(x_err v ≤ 1 / 2)) := by
        simpa [B_exc] using hv
      have hle : x_err v ≤ 1 / 2 := not_not.mp (not_or.mp hnot).2
      linarith only [hle]
  let c_prod : ℝ :=
    (((1 / 2 : ℝ) ^ B_max) ^ B_exc.card) * Real.exp (-(2 * ∑' v : FinPlace K, x_err v))
  have hc_prod_pos : 0 < c_prod := by dsimp only [c_prod]; positivity
  have hprod_ge_c : ∀ T' : Finset (FinPlace K), c_prod ≤ ∏ v ∈ T', g_min v := by
    intro T'
    have hsplit : (∏ v ∈ T', g_min v) =
        (∏ v ∈ T'.filter (· ∈ B_exc), g_min v) *
          (∏ v ∈ T'.filter (· ∉ B_exc), g_min v) :=
      (Finset.prod_filter_mul_prod_filter_not T' (· ∈ B_exc) g_min).symm
    rw [hsplit]
    have h1 : (((1 / 2 : ℝ) ^ B_max) ^ B_exc.card) ≤
        ∏ v ∈ T'.filter (· ∈ B_exc), g_min v := by
      have heq_p : (∏ v ∈ T'.filter (· ∈ B_exc), g_min v) =
          ((1 / 2 : ℝ) ^ B_max) ^ (T'.filter (· ∈ B_exc)).card := by
        calc
          (∏ v ∈ T'.filter (· ∈ B_exc), g_min v)
            = ∏ _v ∈ T'.filter (· ∈ B_exc), ((1 / 2 : ℝ) ^ B_max) :=
              Finset.prod_congr rfl fun v hv => by
                dsimp only [g_min]; exact ite_eq_left (Finset.mem_filter.mp hv).2
          _ = ((1 / 2 : ℝ) ^ B_max) ^ (T'.filter (· ∈ B_exc)).card :=
              Finset.prod_const _
      rw [heq_p]
      have hcard_le : (T'.filter (· ∈ B_exc)).card ≤ B_exc.card :=
        Finset.card_le_card (fun v hv => (Finset.mem_filter.mp hv).2)
      exact pow_le_pow_of_le_one (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) hcard_le
    have h2 : Real.exp (-(2 * ∑' v : FinPlace K, x_err v)) ≤
        ∏ v ∈ T'.filter (· ∉ B_exc), g_min v := by
      have hterm : ∀ v ∈ T'.filter (· ∉ B_exc),
          Real.exp (-2 * x_err v) ≤ g_min v := by
        intro v hv
        have hnot_B : v ∉ B_exc := (Finset.mem_filter.mp hv).2
        dsimp only [g_min]
        rw [ite_eq_right hnot_B]
        have hnot : ¬(Place.fin v ∈ S ∨ ¬(x_err v ≤ 1 / 2)) := by
          simpa [B_exc] using hnot_B
        exact exp_neg_two_le_one_sub (hx_nn v) (not_not.mp (not_or.mp hnot).2)
      have hexp_prod :
          (∏ v ∈ T'.filter (· ∉ B_exc), Real.exp (-2 * x_err v)) =
            Real.exp (-(2 * ∑ v ∈ T'.filter (· ∉ B_exc), x_err v)) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      calc
        Real.exp (-(2 * ∑' v : FinPlace K, x_err v))
          ≤ Real.exp (-(2 * ∑ v ∈ T'.filter (· ∉ B_exc), x_err v)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsum_le := hx_sum.sum_le_tsum (T'.filter (· ∉ B_exc)) (fun v _ => hx_nn v)
            linarith only [hsum_le]
        _ = ∏ v ∈ T'.filter (· ∉ B_exc), Real.exp (-2 * x_err v) := hexp_prod.symm
        _ ≤ ∏ v ∈ T'.filter (· ∉ B_exc), g_min v := by
            gcongr with v hv
            exact hterm v hv
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (Finset.prod_nonneg fun v _ => (hg_pos v).le)
  -- Local comparison at real σ > 1:
  have hreal_sigma : ∀ {σ : ℝ}, 1 < σ →
      (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S (σ : ℂ) χ.1).im = 0 ∧
      (Fintype.card ↥V_max : ℝ) * c_prod ≤
        (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S (σ : ℂ) χ.1).re := by
    intro σ hσ
    have hs_re : 1 < (σ : ℂ).re := by simpa using hσ
    let L_val : ℝ := ∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
      ((1 : SphericalGrossenchar (orbitFixedField O)).L (σ : ℂ)).re
    have hL_pos : 0 < L_val :=
      Finset.prod_pos fun O _ => (SphericalGrossenchar.L_one_real_pos hσ).2
    have hL_eq : ∀ χ : ↥V_max,
        (∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
          (orbitPullbackChar h_aniso O χ.1).L (σ : ℂ)) = (L_val : ℂ) := by
      intro χ
      dsimp only [L_val]
      push_cast
      refine Finset.prod_congr rfl fun O _ => ?_
      rw [χ.2 O]
      have him0 := (SphericalGrossenchar.L_one_real_pos (F := orbitFixedField O) hσ).1
      exact Complex.ext rfl (by simpa using him0)
    let w_d (d : DiscToricSpace fan) : ℝ :=
      sphericalMIndicator fan M_mult S (0, d) *
        Real.exp (-(σ * (d.sum fun v y => finLocalLogHeight fan m v y)))
    have hwd_nn (d : DiscToricSpace fan) : 0 ≤ w_d d := by
      refine mul_nonneg ?_ (Real.exp_pos _).le
      unfold sphericalMIndicator; split_ifs <;> norm_num
    let r_d (d : DiscToricSpace fan) : ℝ :=
      if (∀ χ : ↥V_max, sphericalAddChar (-χ.1) (0, d) = 1) then
        (Fintype.card ↥V_max : ℝ) * w_d d
      else 0
    have hrd_nn (d : DiscToricSpace fan) : 0 ≤ r_d d := by
      dsimp only [r_d]; split_ifs; exacts [mul_nonneg hV_card_pos.le (hwd_nn d), le_rfl]
    have hchar_orth (d : DiscToricSpace fan) :
        (∑ χ : ↥V_max, globalDiscTerm fan m M_mult S (σ : ℂ) χ.1 d) = (r_d d : ℂ) := by
      have hterm : ∀ χ : ↥V_max,
          globalDiscTerm fan m M_mult S (σ : ℂ) χ.1 d =
            (w_d d : ℂ) * sphericalAddChar (-χ.1) (0, d) := by
        intro χ
        rw [globalDiscTerm_eq fan hM S (σ : ℂ) χ.1 d]
        congr 1
        dsimp only [w_d]
        rw [Complex.ofReal_mul]
        congr 1
        have hexp_pos : 0 < Real.exp (d.sum fun v y => finLocalLogHeight fan m v y) :=
          Real.exp_pos _
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hexp_pos.ne'),
          ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
        have hmul : (↑(d.sum fun v y => finLocalLogHeight fan m v y) : ℂ) * -(σ : ℂ) =
            ((-(σ * (d.sum fun v y => finLocalLogHeight fan m v y)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hmul, Complex.ofReal_exp]
      rw [Finset.sum_congr rfl fun χ _ => hterm χ, ← Finset.mul_sum]
      let ψ_d : AddChar ↥V_max ℂ :=
        { toFun := fun χ => sphericalAddChar (-χ.1) (0, d)
          map_zero_eq_one' := by
            change sphericalAddChar (-(0 : SphericalToricChar fan)) (0, d) = 1
            rw [neg_zero, sphericalAddChar_zero]
          map_add_eq_mul' := fun χ₁ χ₂ => by
            change sphericalAddChar (-(χ₁.1 + χ₂.1)) (0, d) = _
            have hneg : -(χ₁.1 + χ₂.1) = (-χ₁.1) + (-χ₂.1) := by abel
            rw [hneg, sphericalAddChar_add] }
      have horth := addChar_sum_eq_ite_aux ψ_d
      have hψ_iff : (∀ g : ↥V_max, ψ_d g = 1) ↔
          (∀ χ : ↥V_max, sphericalAddChar (-χ.1) (0, d) = 1) := Iff.rfl
      change (w_d d : ℂ) * (∑ χ : ↥V_max, ψ_d χ) = (r_d d : ℂ)
      rw [horth, if_congr hψ_iff rfl rfl]
      dsimp only [r_d]
      split_ifs
      · push_cast; ring
      · simp
    have hsum_χ : ∀ χ : ↥V_max,
        Summable (globalDiscTerm fan m M_mult S (σ : ℂ) χ.1) ∧
        (∑' d : DiscToricSpace fan, globalDiscTerm fan m M_mult S (σ : ℂ) χ.1 d) =
          globalRegEuler h_aniso hm_pos hm_gal hM S (σ : ℂ) χ.1 * (L_val : ℂ) := by
      intro χ
      obtain ⟨_, hsum_d, heq_d⟩ :=
        discGlobalTransform_eq_regEuler_mul_L h_aniso hm_pos hm_gal hM hS_fin hS_bad hs_re χ.1
      rw [hL_eq χ] at heq_d
      exact ⟨hsum_d, heq_d⟩
    have hsum_rd_c : Summable (fun d : DiscToricSpace fan => (r_d d : ℂ)) := by
      have h1 : Summable (fun d : DiscToricSpace fan =>
          ∑ χ : ↥V_max, globalDiscTerm fan m M_mult S (σ : ℂ) χ.1 d) :=
        summable_sum fun χ _ => (hsum_χ χ).1
      exact h1.congr fun d => hchar_orth d
    have hsum_rd : Summable r_d := Complex.summable_ofReal.mp hsum_rd_c
    have hprod_id :
        (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S (σ : ℂ) χ.1) * (L_val : ℂ) =
          ((∑' d : DiscToricSpace fan, r_d d : ℝ) : ℂ) := by
      rw [Finset.sum_mul]
      calc
        (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S (σ : ℂ) χ.1 * (L_val : ℂ))
          = ∑ χ : ↥V_max, ∑' d : DiscToricSpace fan,
              globalDiscTerm fan m M_mult S (σ : ℂ) χ.1 d :=
            Finset.sum_congr rfl fun χ _ => ((hsum_χ χ).2).symm
        _ = ∑' d : DiscToricSpace fan,
              ∑ χ : ↥V_max, globalDiscTerm fan m M_mult S (σ : ℂ) χ.1 d :=
            (Summable.tsum_finsetSum fun χ _ => (hsum_χ χ).1).symm
        _ = ∑' d : DiscToricSpace fan, (r_d d : ℂ) := tsum_congr hchar_orth
        _ = ((∑' d : DiscToricSpace fan, r_d d : ℝ) : ℂ) := (Complex.ofReal_tsum r_d).symm
    have him_zero :
        (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S (σ : ℂ) χ.1).im = 0 := by
      have him_mul := congrArg Complex.im hprod_id
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.ofReal_im] at him_mul
      exact (mul_eq_zero.mp him_mul).resolve_right hL_pos.ne'
    refine ⟨him_zero, ?_⟩
    have hre_id :
        (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S (σ : ℂ) χ.1).re =
          (∑' d : DiscToricSpace fan, r_d d) * L_val⁻¹ := by
      have hre_mul := congrArg Complex.re hprod_id
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.ofReal_re] at hre_mul
      rw [← hre_mul, mul_inv_cancel_right₀ hL_pos.ne']
    let den_re (v : FinPlace K) : ℝ :=
      ∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
        ∏ u : FinPlace.Above (algebraMap K (orbitFixedField O)) v,
          (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-σ))
    have hden_pos (v : FinPlace K) : 0 < den_re v := by
      refine Finset.prod_pos fun O _ => Finset.prod_pos fun u _ => ?_
      have hlt1 : (u.1.asIdeal.absNorm : ℝ) ^ (-σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (one_lt_absNorm_finPlace_real u.1)
          (by linarith only [hσ])
      linarith only [hlt1]
    have hden_cast (v : FinPlace K) :
        localAllDen h_aniso hm_pos hm_gal hM v (σ : ℂ) 0 = (den_re v : ℂ) := by
      unfold localAllDen localOrbitDen SphericalGrossenchar.eulerDen
      dsimp only [den_re]
      push_cast
      refine Finset.prod_congr rfl fun O _ => Finset.prod_congr rfl fun u _ => ?_
      have h0 : orbitPullbackChar h_aniso O 0 = 1 :=
        (vMaxSubgroup h_aniso hm_pos hm_gal hM).zero_mem O
      have heul : (orbitPullbackChar h_aniso O 0).euler u.1 = 1 := by
        rw [h0]; exact SphericalGrossenchar.euler_one u.1
      rw [heul, one_mul]
      congr 1
      have hqu_pos : (0 : ℝ) < (u.1.asIdeal.absNorm : ℝ) :=
        zero_lt_one.trans (one_lt_absNorm_finPlace_real u.1)
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hqu_pos.ne'),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hqu_pos.le]
      have hmul : (Real.log (u.1.asIdeal.absNorm : ℝ) : ℂ) * -(σ : ℂ) =
          ((Real.log (u.1.asIdeal.absNorm : ℝ) * (-σ) : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hqu_pos]
    have hhp_inv := hasProd_inv_localAllDen h_aniso hm_pos hm_gal hM hs_re 0
    rw [hL_eq ⟨0, V_max.zero_mem⟩] at hhp_inv
    have hden_hp_re : HasProd den_re L_val⁻¹ := by
      have h1 : HasProd (fun v : FinPlace K => (den_re v)⁻¹) L_val := by
        have hre := (Complex.continuous_re.tendsto (L_val : ℂ)).comp hhp_inv
        rw [Complex.ofReal_re] at hre
        refine hre.congr fun T' => ?_
        dsimp only [Function.comp_def]
        have hprod_c : (∏ v ∈ T', (localAllDen h_aniso hm_pos hm_gal hM v (σ : ℂ) 0)⁻¹) =
            ((∏ v ∈ T', (den_re v)⁻¹ : ℝ) : ℂ) := by
          push_cast
          exact Finset.prod_congr rfl fun v _ => by rw [hden_cast v]
        rw [hprod_c, Complex.ofReal_re]
      have h2 := ((continuousAt_inv₀ hL_pos.ne').tendsto).comp h1
      refine h2.congr fun T' => ?_
      dsimp only [Function.comp_def]
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun v _ => inv_inv (den_re v)
    have hT_lower : ∀ T' : Finset (FinPlace K),
        (Fintype.card ↥V_max : ℝ) * c_prod ≤
          (∑' d : DiscToricSpace fan, r_d d) * (∏ v ∈ T', den_re v) := by
      intro T'
      let box : Finset (∀ v : ↥T', ↥(DiscToricFiber fan v.1)) :=
        Fintype.piFinset fun v : ↥T' => goodLowFinset fan m M_mult S v.1
      let singleD (v : FinPlace K) (c : ↥(DiscToricFiber fan v)) : DiscToricSpace fan :=
        DFinsupp.single v c
      let emb (f : ∀ v : ↥T', ↥(DiscToricFiber fan v.1)) : DiscToricSpace fan :=
        ∑ v : ↥T', singleD v.1 (f v)
      have hemb_apply : ∀ (f : ∀ v : ↥T', ↥(DiscToricFiber fan v.1)) (v : FinPlace K),
          emb f v = if hv : v ∈ T' then f ⟨v, hv⟩ else 0 := by
        intro f v
        dsimp only [emb]
        have hsum_app : ∀ (U : Finset ↥T'),
            (∑ u ∈ U, singleD u.1 (f u)) v =
              ∑ u ∈ U, (singleD u.1 (f u)) v := by
          intro U
          induction U using Finset.induction_on with
          | empty => rfl
          | insert a U₀ ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, DFinsupp.add_apply, ih]
        rw [hsum_app]
        by_cases hv : v ∈ T'
        · simp only [hv, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨v, hv⟩]
          · exact DFinsupp.single_eq_same
          · intro u _ hne
            have hne1 : v ≠ u.1 := fun h => hne (Subtype.ext h.symm)
            exact DFinsupp.single_eq_of_ne hne1
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hv, ↓reduceDIte]
          exact Finset.sum_eq_zero fun u _ =>
            DFinsupp.single_eq_of_ne (fun h => hv (h ▸ u.2))
      have hemb_inj : Function.Injective emb := by
        intro f₁ f₂ h
        funext ⟨v, hv⟩
        have hv_eq := congrArg (fun d : DiscToricSpace fan => d v) h
        simpa only [hemb_apply, hv, ↓reduceDIte] using hv_eq
      have hchar_W1 : ∀ (v : FinPlace K), Place.fin v ∉ S →
          ∀ c ∈ goodW1Finset fan m M_mult v, ∀ χ : ↥V_max,
            sphericalAddChar (-χ.1) (0, singleD v c) = 1 := by
        intro v hv_good c hc χ
        have hunr := hunr_of_not_mem_S hS_bad hv_good
        unfold goodW1Finset at hc
        obtain ⟨n_sub, _, rfl⟩ := Finset.mem_image.mp hc
        have hw1 : n_sub.1 ∈ weightOneVecs fan m M_mult := (Finset.mem_filter.mp n_sub.2).1
        let c₀ : ↥(DiscToricFiber fan v) :=
          (discFiberEquivRayVec fan v).symm ⟨n_sub.1, (Finset.mem_filter.mp n_sub.2).2⟩
        have hc₀_vec : (discFiberEquivRayVec fan v c₀).1 = n_sub.1 :=
          congrArg Subtype.val ((discFiberEquivRayVec fan v).apply_symm_apply _)
        have hw1' : (discFiberEquivRayVec fan v c₀).1 ∈ weightOneVecs fan m M_mult :=
          hc₀_vec.symm ▸ hw1
        let actW : MulAction Gal(E/K) ↥(weightOneVecs fan m M_mult) :=
          weightOneMulAction fan hm_pos hm_gal hM
        let sW : Setoid ↥(weightOneVecs fan m M_mult) := @MulAction.orbitRel Gal(E/K) _ _ actW
        let O : WeightOneOrbit fan hm_pos hm_gal hM :=
          @Quotient.mk _ sW ⟨(discFiberEquivRayVec fan v c₀).1, hw1'⟩
        let q := (orbitFixedCosetEquivDvFiber O v).symm ⟨c₀, ⟨hw1', rfl⟩⟩
        have hc_eq : c₀ = (orbitFixedCosetEquivDvFiber O v q).1 :=
          congrArg Subtype.val
            ((orbitFixedCosetEquivDvFiber O v).apply_symm_apply ⟨c₀, ⟨hw1', rfl⟩⟩).symm
        have hdeg1 := orbitPullbackChar_euler_degOne h_aniso O hunr χ.1 q
        change sphericalAddChar (-χ.1) (0, DFinsupp.single v c₀) = 1
        rw [hc_eq, ← hdeg1, χ.2 O]
        exact SphericalGrossenchar.euler_one _
      let loc_w (v : FinPlace K) (c : ↥(DiscToricFiber fan v)) : ℝ :=
        localMIndicator fan M_mult S v c *
          Real.exp (-(σ * finLocalLogHeight fan m v c))
      have hrd_emb : ∀ f ∈ box,
          r_d (emb f) =
            (Fintype.card ↥V_max : ℝ) * ∏ v : ↥T', loc_w v.1 (f v) := by
        intro f hf
        have hf_mem : ∀ v : ↥T', f v ∈ goodLowFinset fan m M_mult S v.1 :=
          Fintype.mem_piFinset.mp hf
        have hall_char : ∀ χ : ↥V_max, sphericalAddChar (-χ.1) (0, emb f) = 1 := by
          intro χ
          dsimp only [emb]
          have hsum_char : ∀ (U : Finset ↥T'),
              sphericalAddChar (-χ.1) (0, ∑ u ∈ U, singleD u.1 (f u)) =
                ∏ u ∈ U, sphericalAddChar (-χ.1) (0, singleD u.1 (f u)) := by
            intro U
            induction U using Finset.induction_on with
            | empty =>
              simp only [Finset.sum_empty, Finset.prod_empty]
              exact (sphericalAddChar (-χ.1)).map_zero_eq_one
            | insert a U₀ ha ih =>
              rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
              have hpair :
                  ((0 : ArchToricSpace fan),
                    singleD a.1 (f a) + ∑ u ∈ U₀, singleD u.1 (f u)) =
                  ((0 : ArchToricSpace fan), singleD a.1 (f a)) +
                    ((0 : ArchToricSpace fan), ∑ u ∈ U₀, singleD u.1 (f u)) :=
                Prod.ext (add_zero (0 : ArchToricSpace fan)).symm rfl
              rw [hpair, AddChar.map_add_eq_mul]
          rw [hsum_char]
          refine Finset.prod_eq_one fun u _ => ?_
          have hfu := hf_mem u
          unfold goodLowFinset at hfu
          by_cases hu_good : Place.fin u.1 ∉ S
          · rw [ite_eq_left hu_good] at hfu
            rcases Finset.mem_insert.mp hfu with h0 | hw
            · rw [h0]
              dsimp only [singleD]
              rw [DFinsupp.single_zero]
              exact (sphericalAddChar (-χ.1)).map_zero_eq_one
            · exact hchar_W1 u.1 hu_good (f u) hw χ
          · rw [ite_eq_right hu_good] at hfu
            rw [Finset.mem_singleton.mp hfu]
            dsimp only [singleD]
            rw [DFinsupp.single_zero]
            exact (sphericalAddChar (-χ.1)).map_zero_eq_one
        dsimp only [r_d]
        rw [ite_eq_left hall_char]
        congr 1
        dsimp only [w_d, loc_w]
        have hsupp_sub : (emb f).support ⊆ T' := by
          intro v hv
          rw [DFinsupp.mem_support_iff, hemb_apply] at hv
          by_contra hnot
          simp only [hnot, ↓reduceDIte] at hv
          exact hv rfl
        have hM_prod : sphericalMIndicator fan M_mult S (0, emb f) =
            ∏ u : ↥T', localMIndicator fan M_mult S u.1 (f u) := by
          rw [sphericalMIndicator_eq_prod fan hM S 0 (emb f)]
          have h1 : (∏ v ∈ (emb f).support, localMIndicator fan M_mult S v (emb f v)) =
              ∏ v ∈ T', localMIndicator fan M_mult S v (emb f v) := by
            refine Finset.prod_subset hsupp_sub fun v _ hv_not => ?_
            rw [DFinsupp.notMem_support_iff.mp hv_not]
            exact localMIndicator_zero fan hM S v
          rw [h1, ← Finset.prod_coe_sort T']
          exact Finset.prod_congr rfl fun u _ => by simp only [hemb_apply, u.2, ↓reduceDIte]
        have hH_sum : (emb f).sum (fun v y => finLocalLogHeight fan m v y) =
            ∑ u : ↥T', finLocalLogHeight fan m u.1 (f u) := by
          change (∑ v ∈ (emb f).support, finLocalLogHeight fan m v (emb f v)) = _
          have h1 : (∑ v ∈ (emb f).support, finLocalLogHeight fan m v (emb f v)) =
              ∑ v ∈ T', finLocalLogHeight fan m v (emb f v) := by
            refine Finset.sum_subset hsupp_sub fun v _ hv_not => ?_
            rw [DFinsupp.notMem_support_iff.mp hv_not]
            exact finLocalLogHeight_zero fan m v
          rw [h1, ← Finset.sum_coe_sort T']
          exact Finset.sum_congr rfl fun u _ => by simp only [hemb_apply, u.2, ↓reduceDIte]
        rw [hM_prod, hH_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
          ← Finset.prod_mul_distrib]
      have htsum_ge :
          (Fintype.card ↥V_max : ℝ) *
              (∏ v ∈ T', ∑ c ∈ goodLowFinset fan m M_mult S v, loc_w v c) ≤
            ∑' d : DiscToricSpace fan, r_d d := by
        calc
          (Fintype.card ↥V_max : ℝ) *
              (∏ v ∈ T', ∑ c ∈ goodLowFinset fan m M_mult S v, loc_w v c)
            = (Fintype.card ↥V_max : ℝ) *
                (∏ u : ↥T', ∑ c ∈ goodLowFinset fan m M_mult S u.1, loc_w u.1 c) := by
                rw [← Finset.prod_coe_sort T'
                  (fun v => ∑ c ∈ goodLowFinset fan m M_mult S v, loc_w v c)]
          _ = (Fintype.card ↥V_max : ℝ) *
                (∑ f ∈ box, ∏ u : ↥T', loc_w u.1 (f u)) := by
                dsimp only [box]
                rw [Finset.prod_univ_sum]
          _ = ∑ f ∈ box, r_d (emb f) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun f hf => (hrd_emb f hf).symm
          _ = ∑ d ∈ box.image emb, r_d d :=
                (Finset.sum_image fun _ _ _ _ h => hemb_inj h).symm
          _ ≤ ∑' d : DiscToricSpace fan, r_d d :=
                hsum_rd.sum_le_tsum _ (fun d _ => hrd_nn d)
      have hloc_ge_gmin : ∀ v ∈ T',
          g_min v ≤ (∑ c ∈ goodLowFinset fan m M_mult S v, loc_w v c) * den_re v := by
        intro v _
        have hloc := local_goodLow_den_lower_bound hm_pos hm_gal hM hS_bad hσ v
        dsimp only [g_min]
        by_cases hv_exc : v ∈ B_exc
        · rw [ite_eq_left hv_exc]
          exact hloc.1
        · rw [ite_eq_right hv_exc]
          have hnot : ¬(Place.fin v ∈ S ∨ ¬(x_err v ≤ 1 / 2)) := by
            simpa [B_exc] using hv_exc
          exact hloc.2 (not_or.mp hnot).1
      calc
        (Fintype.card ↥V_max : ℝ) * c_prod
          ≤ (Fintype.card ↥V_max : ℝ) * (∏ v ∈ T', g_min v) :=
            mul_le_mul_of_nonneg_left (hprod_ge_c T') hV_card_pos.le
        _ ≤ (Fintype.card ↥V_max : ℝ) *
              (∏ v ∈ T', ((∑ c ∈ goodLowFinset fan m M_mult S v, loc_w v c) * den_re v)) := by
            refine mul_le_mul_of_nonneg_left ?_ hV_card_pos.le
            gcongr with v hv
            · exact fun i _ => (hg_pos i).le
            · exact hloc_ge_gmin v hv
        _ = ((Fintype.card ↥V_max : ℝ) *
              (∏ v ∈ T', ∑ c ∈ goodLowFinset fan m M_mult S v, loc_w v c)) *
              (∏ v ∈ T', den_re v) := by
            rw [Finset.prod_mul_distrib, mul_assoc]
        _ ≤ (∑' d : DiscToricSpace fan, r_d d) * (∏ v ∈ T', den_re v) :=
            mul_le_mul_of_nonneg_right htsum_ge
              (Finset.prod_nonneg fun v _ => (hden_pos v).le)
    rw [hre_id]
    have htend_rhs : Tendsto
        (fun T' : Finset (FinPlace K) =>
          (∑' d : DiscToricSpace fan, r_d d) * (∏ v ∈ T', den_re v))
        atTop (𝓝 ((∑' d : DiscToricSpace fan, r_d d) * L_val⁻¹)) :=
      tendsto_const_nhds.mul hden_hp_re
    exact ge_of_tendsto htend_rhs (Eventually.of_forall hT_lower)
  obtain ⟨hdiff_reg, _⟩ :=
    differentiableOn_and_bounded_globalRegEuler h_aniso hm_pos hm_gal hM hS_fin hS_bad
  have h1_in_U : (1 : ℂ) ∈ {s : ℂ | regDomAbscissa m < s.re} := by
    change regDomAbscissa m < 1
    exact (regDomAbscissa_bounds hm_pos).2
  have hU_open : IsOpen {s : ℂ | regDomAbscissa m < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  let σ_seq (n : ℕ) : ℝ := 1 + ((n : ℝ) + 1)⁻¹
  have hσ_gt1 (n : ℕ) : 1 < σ_seq n := by
    dsimp only [σ_seq]
    have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith only [this]
  have hσ_tend : Tendsto (fun n : ℕ => (σ_seq n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h1 : Tendsto σ_seq atTop (𝓝 (1 : ℝ)) := by
      simpa [σ_seq] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
  have hsum_tend : Tendsto
      (fun n : ℕ => ∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S (σ_seq n : ℂ) χ.1)
      atTop (𝓝 (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S 1 χ.1)) := by
    refine tendsto_finsetSum Finset.univ fun χ _ => ?_
    have hcont : ContinuousAt
        (fun s => globalRegEuler h_aniso hm_pos hm_gal hM S s χ.1) 1 :=
      ((hdiff_reg χ.1).differentiableAt (hU_open.mem_nhds h1_in_U)).continuousAt
    exact hcont.tendsto.comp hσ_tend
  have him_tend : Tendsto
      (fun n : ℕ =>
        (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S (σ_seq n : ℂ) χ.1).im)
      atTop (𝓝 (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S 1 χ.1).im) :=
    (Complex.continuous_im.tendsto _).comp hsum_tend
  have him_const :
      (fun n : ℕ =>
        (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S (σ_seq n : ℂ) χ.1).im) =
      fun _ => 0 :=
    funext fun n => (hreal_sigma (hσ_gt1 n)).1
  rw [him_const] at him_tend
  have him0 : (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S 1 χ.1).im = 0 :=
    tendsto_nhds_unique him_tend tendsto_const_nhds
  have hre_tend : Tendsto
      (fun n : ℕ =>
        (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S (σ_seq n : ℂ) χ.1).re)
      atTop (𝓝 (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S 1 χ.1).re) :=
    (Complex.continuous_re.tendsto _).comp hsum_tend
  have hre_ge : (Fintype.card ↥V_max : ℝ) * c_prod ≤
      (∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S 1 χ.1).re :=
    ge_of_tendsto hre_tend (Eventually.of_forall fun n => (hreal_sigma (hσ_gt1 n)).2)
  refine ⟨(∑ χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S 1 χ.1).re,
    lt_of_lt_of_le (mul_pos hV_card_pos hc_prod_pos) hre_ge, ?_⟩
  rw [tsum_fintype]
  exact Complex.ext rfl (by simpa using him0)

/-- **Meromorphic Regularization, Vertical-Strip Polynomial Growth, and Critical Positivity of the
Quasi-Campana Toric `𝓜`-Point Height Zeta Series**:
For `b := rayOrbitCount fan + criticalMultiRayOrbitCount fan m M_mult` (`1 ≤ b`), there exist an
analytic function `F_reg : ℂ → ℂ` and real parameters `η ∈ (0, 1 / 4]`, `σ_1 > 1`, and `C_Z > 0`
such that:
1. `F_reg` is holomorphic (`DifferentiableOn ℂ F_reg`) on `{s : ℂ | 1 - (3 / 2) * η < s.re}`.
2. For all `s : ℂ` with `σ_1 ≤ s.re`, the quasi-Campana toric height zeta series on `T(K)`
   converges absolutely and satisfies
   `F_reg s = (s - 1) ^ b * ∑' t : TorusPoint K E M ρ,
     if IsToricMPoint fan M_mult S t then (logAnticanonicalHeight fan m t : ℂ) ^ (-s) else 0`.
3. For all `s : ℂ` in the punctured vertical strip `1 - η ≤ s.re ∧ s.re ≤ σ_1 ∧ η ≤ ‖s - 1‖`,
   `‖F_reg s / (s - 1) ^ b‖ ≤ C_Z * (1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)`.
4. At `s = 1`, `(F_reg 1).im = 0` and `0 < (F_reg 1).re`. -/
theorem toric_m_point_zeta_meromorphic_regularization
    {K E M R : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (h_nef : IsLogAnticanonicalNef fan m)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    let b : ℕ := rayOrbitCount fan + criticalMultiRayOrbitCount fan m M_mult
    1 ≤ b ∧
    ∃ (F_reg : ℂ → ℂ) (η σ_1 C_Z : ℝ),
      0 < η ∧ η ≤ 1 / 4 ∧ 1 < σ_1 ∧ 0 < C_Z ∧
      DifferentiableOn ℂ F_reg {s : ℂ | 1 - (3 / 2) * η < s.re} ∧
      (∀ {s : ℂ}, σ_1 ≤ s.re →
        Summable (fun t : TorusPoint K E M ρ =>
          if IsToricMPoint fan M_mult S t then
            (logAnticanonicalHeight fan m t : ℝ) ^ (-s.re)
          else 0) ∧
        F_reg s = (s - 1) ^ b *
          ∑' t : TorusPoint K E M ρ,
            if IsToricMPoint fan M_mult S t then
              (logAnticanonicalHeight fan m t : ℂ) ^ (-s)
            else 0) ∧
      (∀ {s : ℂ}, 1 - η ≤ s.re → s.re ≤ σ_1 → η ≤ ‖s - 1‖ →
        ‖F_reg s / (s - 1) ^ b‖ ≤
          C_Z * (1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) ∧
      (F_reg 1).im = 0 ∧ 0 < (F_reg 1).re := by
  classical
  intro b
  have hb_ge1 : 1 ≤ b := one_le_rayOrbitCount_add_crit fan m M_mult
  have hcard_O : Fintype.card (WeightOneOrbit fan hm_pos hm_gal hM) = b :=
    card_weightOneOrbit fan hm_pos hm_gal hM
  refine ⟨hb_ge1, ?_⟩
  have hdom_bd := regDomAbscissa_bounds hm_pos
  have hθ_arch_pos : 0 < archDecayTheta fan := archDecayTheta_pos fan
  let η : ℝ :=
    min (1 / 8)
      (min ((1 - regDomAbscissa m) / 4)
        (archDecayTheta fan / (2 * (b : ℝ) * (Module.finrank ℚ E : ℝ) + 1)))
  have hη_pos : 0 < η := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · have : 0 < 1 - regDomAbscissa m := by linarith only [hdom_bd.2]
      positivity
    · exact div_pos hθ_arch_pos (by positivity)
  have hη_le_eighth : η ≤ 1 / 8 := min_le_left _ _
  have hη_le_quarter : η ≤ 1 / 4 := hη_le_eighth.trans (by norm_num)
  have hdom_lt_2η : regDomAbscissa m < 1 - 2 * η := by
    have h1 : η ≤ (1 - regDomAbscissa m) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h1, hη_pos]
  let θ_tot : ℝ := (b : ℝ) * (2 * (Module.finrank ℚ E : ℝ) * η)
  have hθ_tot_nn : 0 ≤ θ_tot := by dsimp only [θ_tot]; positivity
  have hθ_tot_le : θ_tot ≤ archDecayTheta fan := by
    have h1 : η ≤ archDecayTheta fan / (2 * (b : ℝ) * (Module.finrank ℚ E : ℝ) + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden_pos : (0 : ℝ) < 2 * (b : ℝ) * (Module.finrank ℚ E : ℝ) + 1 := by positivity
    have h2 : (2 * (b : ℝ) * (Module.finrank ℚ E : ℝ)) * η ≤
        (2 * (b : ℝ) * (Module.finrank ℚ E : ℝ)) *
          (archDecayTheta fan / (2 * (b : ℝ) * (Module.finrank ℚ E : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (2 * (b : ℝ) * (Module.finrank ℚ E : ℝ)) *
        (archDecayTheta fan / (2 * (b : ℝ) * (Module.finrank ℚ E : ℝ) + 1)) ≤
        archDecayTheta fan := by
      rw [← mul_div_assoc, div_le_iff₀ hden_pos]
      linarith only [hθ_arch_pos]
    have heq : θ_tot = (2 * (b : ℝ) * (Module.finrank ℚ E : ℝ)) * η := by
      dsimp only [θ_tot]; ring
    rw [heq]
    exact h2.trans h3
  let σ_dom : ℝ := 1 - (3 / 2) * η
  have hσ_dom_pos : 0 < σ_dom := by dsimp only [σ_dom]; linarith only [hη_le_eighth]
  have h2η_lt_dom : 1 - 2 * η < σ_dom := by dsimp only [σ_dom]; linarith only [hη_pos]
  have hreg_lt_dom : regDomAbscissa m < σ_dom := hdom_lt_2η.trans h2η_lt_dom
  let σ_1 : ℝ := (northcottSummableExp fan m : ℝ) + 2
  have hσ1_gt1 : 1 < σ_1 := by
    have : (0 : ℝ) ≤ (northcottSummableExp fan m : ℝ) := Nat.cast_nonneg _
    dsimp only [σ_1]; linarith
  have hker_fin := finite_ker_torusToSpherical fan
  have : Finite ↥(torusToSpherical fan).ker := hker_fin.to_subtype
  have hcard_ker_pos : 0 < Nat.card ↥(torusToSpherical fan).ker := Nat.card_pos
  have hvol_pos := sphericalFundDomain_vol_pos h_aniso fan
  let c_vol : ℝ :=
    (Nat.card ↥(torusToSpherical fan).ker : ℝ) /
      ((sphericalHaar fan).real (sphericalFundDomain h_aniso fan))
  have hc_vol_pos : 0 < c_vol := div_pos (Nat.cast_pos.mpr hcard_ker_pos) hvol_pos
  let charTerm (χ : SphericalToricChar fan) (s : ℂ) : ℂ :=
    archGlobalTransform fan m s χ.lin *
      globalRegEuler h_aniso hm_pos hm_gal hM S s χ *
      ∏ O : WeightOneOrbit fan hm_pos hm_gal hM, regOrbitL h_aniso O χ s
  let F_reg (s : ℂ) : ℂ := (c_vol : ℂ) * ∑' χ : SphericalToricChar fan, charTerm χ s
  obtain ⟨hdiff_reg, M_reg, hM_reg_pos, hreg_bd⟩ :=
    differentiableOn_and_bounded_globalRegEuler h_aniso hm_pos hm_gal hM hS_fin hS_bad
  choose C_O hCO_pos hCO_bd using fun O : WeightOneOrbit fan hm_pos hm_gal hM =>
    exists_norm_regOrbitL_le h_aniso O hη_pos hη_le_quarter
  let C_L : ℝ := ∏ O : WeightOneOrbit fan hm_pos hm_gal hM, C_O O
  have hCL_pos : 0 < C_L := Finset.prod_pos fun O _ => hCO_pos O
  have hnorm_charTerm_le : ∀ {s : ℂ}, 1 - 2 * η ≤ s.re → ∀ χ : SphericalToricChar fan,
      ‖charTerm χ s‖ ≤
        (M_reg * C_L * (2 + ‖s - 1‖) ^ b) *
          (‖archGlobalTransform fan m s χ.lin‖ *
            (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_tot) := by
    intro s hs_lo χ
    have hreg_lt_s : regDomAbscissa m < s.re := hdom_lt_2η.trans_le hs_lo
    have hbase_nn : 0 ≤ 2 + |s.im| + archLinNorm fan χ.lin := by
      have h1 := abs_nonneg s.im
      have h2 := archLinNorm_nonneg fan χ.lin
      linarith only [h1, h2]
    dsimp only [charTerm]
    rw [norm_mul, norm_mul, norm_prod]
    have hE_le : ‖globalRegEuler h_aniso hm_pos hm_gal hM S s χ‖ ≤ M_reg :=
      (hreg_bd hreg_lt_s χ).2
    have hL_prod_le :
        (∏ O : WeightOneOrbit fan hm_pos hm_gal hM, ‖regOrbitL h_aniso O χ s‖) ≤
          C_L * ((2 + ‖s - 1‖) ^ b) *
            (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_tot := by
      have h1 :
          (∏ O : WeightOneOrbit fan hm_pos hm_gal hM, ‖regOrbitL h_aniso O χ s‖) ≤
          ∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
            (C_O O * (2 + ‖s - 1‖) *
              (2 + |s.im| + archLinNorm fan χ.lin) ^
                (2 * (Module.finrank ℚ E : ℝ) * η)) := by
        gcongr with O _
        exact hCO_bd O hs_lo χ
      refine h1.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, hcard_O, ← Real.rpow_natCast (_ ^ _) b,
        ← Real.rpow_mul hbase_nn]
      dsimp only [C_L, θ_tot]
      ring_nf
    calc
      ‖archGlobalTransform fan m s χ.lin‖ *
          ‖globalRegEuler h_aniso hm_pos hm_gal hM S s χ‖ *
          (∏ O : WeightOneOrbit fan hm_pos hm_gal hM, ‖regOrbitL h_aniso O χ s‖)
        ≤ ‖archGlobalTransform fan m s χ.lin‖ * M_reg *
            (C_L * ((2 + ‖s - 1‖) ^ b) *
              (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_tot) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hE_le (norm_nonneg _))
            hL_prod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (mul_nonneg (norm_nonneg _) hM_reg_pos.le)
      _ = (M_reg * C_L * (2 + ‖s - 1‖) ^ b) *
            (‖archGlobalTransform fan m s χ.lin‖ *
              (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_tot) := by ring
  -- 1. Differentiability of F_reg on U_dom := {s : ℂ | σ_dom < s.re}:
  have hdiff_F : DifferentiableOn ℂ F_reg {s : ℂ | σ_dom < s.re} := by
    let U_dom : Set ℂ := {s : ℂ | σ_dom < s.re}
    have hdiff_term : ∀ χ : SphericalToricChar fan, DifferentiableOn ℂ (charTerm χ) U_dom := by
      intro χ
      refine ((differentiableOn_archGlobalTransform fan hm_pos χ.lin).mono
        (fun s hs => lt_trans hσ_dom_pos hs)).mul
        ((hdiff_reg χ).mono (fun s hs => lt_trans hreg_lt_dom hs)) |>.mul ?_
      exact DifferentiableOn.fun_finsetProd fun O _ =>
        (differentiable_regOrbitL h_aniso O χ).differentiableOn
    refine DifferentiableOn.const_mul (fun s₀ hs₀ => ?_) (c_vol : ℂ)
    have hs₀_re : σ_dom < s₀.re := hs₀
    let r₀ : ℝ := (s₀.re - σ_dom) / 2
    have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith only [hs₀_re]
    let B₀ : Set ℂ := Metric.ball s₀ r₀
    have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
    have hB₀_sub : B₀ ⊆ U_dom := by
      intro w hw
      have hw_dist : ‖w - s₀‖ < r₀ := by simpa only [B₀, Metric.mem_ball, Complex.dist_eq] using hw
      have hre : |w.re - s₀.re| < r₀ :=
        (Complex.abs_re_le_norm (w - s₀)).trans_lt hw_dist
      change σ_dom < w.re
      have hlo := (abs_lt.mp hre).1
      dsimp only [r₀] at hlo
      linarith only [hlo, hs₀_re]
    let σ_lo : ℝ := s₀.re - r₀
    let σ_hi : ℝ := s₀.re + r₀
    let T_im : ℝ := |s₀.im| + r₀
    have hσ_lo_ge_dom : σ_dom < σ_lo := by dsimp only [σ_lo, r₀]; linarith only [hs₀_re]
    have hσ_lo_pos : 0 < σ_lo := lt_trans hσ_dom_pos hσ_lo_ge_dom
    have hσ_le_hi : σ_lo ≤ σ_hi := by dsimp only [σ_lo, σ_hi]; linarith only [hr₀_pos]
    have hT_im_nn : 0 ≤ T_im := by dsimp only [T_im]; positivity
    obtain ⟨u_arch, _, hu_sum, hu_bd⟩ :=
      exists_box_majorant_archGlobalTransform h_aniso fan hm_pos h_nef
        hθ_tot_nn hθ_tot_le hσ_lo_pos hσ_le_hi hT_im_nn
    let M_s1 : ℝ := 2 + ‖s₀ - 1‖ + r₀
    let u_box (χ : SphericalToricChar fan) : ℝ :=
      (M_reg * C_L * (M_s1 ^ b)) * u_arch χ
    have hu_box_sum : Summable u_box := hu_sum.mul_left _
    have hdiff_B₀ : DifferentiableOn ℂ
        (fun w : ℂ => ∑' χ : SphericalToricChar fan, charTerm χ w) B₀ := by
      refine Complex.differentiableOn_tsum_of_summable_norm hu_box_sum
        (fun χ => (hdiff_term χ).mono hB₀_sub) hB₀_open fun χ w hw => ?_
      have hw_dist : ‖w - s₀‖ < r₀ := by simpa only [B₀, Metric.mem_ball, Complex.dist_eq] using hw
      have hw_re_abs := abs_lt.mp ((Complex.abs_re_le_norm (w - s₀)).trans_lt hw_dist)
      have hw_im_lt : |(w - s₀).im| < r₀ := (Complex.abs_im_le_norm (w - s₀)).trans_lt hw_dist
      have hw_sub_re : (w - s₀).re = w.re - s₀.re := by simp
      have hw_sub_im : (w - s₀).im = w.im - s₀.im := by simp
      rw [hw_sub_re] at hw_re_abs
      rw [hw_sub_im] at hw_im_lt
      have hw_lo : σ_lo ≤ w.re := by dsimp only [σ_lo]; linarith only [hw_re_abs.1]
      have hw_hi : w.re ≤ σ_hi := by dsimp only [σ_hi]; linarith only [hw_re_abs.2]
      have hw_im : |w.im| ≤ T_im := by
        have htri := abs_add_le s₀.im (w.im - s₀.im)
        have heq : s₀.im + (w.im - s₀.im) = w.im := by ring
        rw [heq] at htri
        dsimp only [T_im]
        linarith only [htri, hw_im_lt]
      have hw_2η : 1 - 2 * η ≤ w.re := (le_of_lt (lt_trans h2η_lt_dom hσ_lo_ge_dom)).trans hw_lo
      have hs1_bd : 2 + ‖w - 1‖ ≤ M_s1 := by
        have htri := norm_add_le (s₀ - 1) (w - s₀)
        have heq : (s₀ - 1) + (w - s₀) = w - 1 := by ring
        rw [heq] at htri
        dsimp only [M_s1]
        linarith only [htri, hw_dist]
      have hbase_nn : 0 ≤ 2 + |w.im| + archLinNorm fan χ.lin := by
        have h1 := abs_nonneg w.im
        have h2 := archLinNorm_nonneg fan χ.lin
        linarith only [h1, h2]
      refine (hnorm_charTerm_le hw_2η χ).trans ?_
      dsimp only [u_box]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs1_bd b)
          (mul_nonneg hM_reg_pos.le hCL_pos.le))
        (hu_bd hw_lo hw_hi hw_im χ)
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hbase_nn _))
        (by positivity)
    exact (hdiff_B₀.differentiableAt
      (hB₀_open.mem_nhds (Metric.mem_ball_self hr₀_pos))).differentiableWithinAt
  -- 2. Vertical-strip bound on 1 - η ≤ s.re ≤ σ_1 ∧ η ≤ ‖s - 1‖:
  have h1η_pos : 0 < 1 - η := by linarith only [hη_le_quarter]
  have h1η_le_σ1 : 1 - η ≤ σ_1 := by linarith only [hη_pos, hσ1_gt1]
  obtain ⟨C_arch_strip, hCarch_pos, harch_strip⟩ :=
    summable_weighted_archGlobalTransform h_aniso fan hm_pos h_nef
      hθ_tot_nn hθ_tot_le h1η_pos h1η_le_σ1
  let C_Z : ℝ := c_vol * M_reg * C_L * ((1 + 2 / η) ^ b) * C_arch_strip + 1
  have hCZ_pos : 0 < C_Z := by dsimp only [C_Z]; positivity
  refine ⟨F_reg, η, σ_1, C_Z, hη_pos, hη_le_quarter, hσ1_gt1, hCZ_pos, hdiff_F, ?_, ?_, ?_⟩
  · -- Identity with (s - 1)^b * toric zeta series for σ_1 ≤ s.re:
    intro s hs_σ1
    have hs_gt1 : 1 < s.re := lt_of_lt_of_le hσ1_gt1 hs_σ1
    have hs_ne1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs_gt1; exact lt_irrefl 1 hs_gt1
    have hs_north : (northcottSummableExp fan m : ℝ) ≤ s.re := by
      dsimp only [σ_1] at hs_σ1; linarith only [hs_σ1]
    have hsum_P_real : Summable (fun t : TorusPoint K E M ρ =>
        if IsToricMPoint fan M_mult S t then
          (logAnticanonicalHeight fan m t : ℝ) ^ (-s.re)
        else 0) := by
      refine Summable.of_nonneg_of_le
        (fun t => by
          split_ifs
          · exact Real.rpow_nonneg (logAnticanonicalHeight_pos fan hm_pos t).le _
          · exact le_rfl)
        (fun t => ?_) (summable_logAnticanonicalHeight_inv_pow fan hm_pos)
      split_ifs
      · rw [← Real.rpow_natCast, ← Real.rpow_neg (logAnticanonicalHeight_pos fan hm_pos t).le]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_logAnticanonicalHeight fan hm_pos t)
          (by linarith only [hs_north])
      · exact inv_nonneg.mpr (pow_nonneg (logAnticanonicalHeight_pos fan hm_pos t).le _)
    have hint0 : Integrable
        (fun p : SphericalToricGroup fan =>
          (sphericalMIndicator fan M_mult S p : ℂ) * (sphericalHeight fan m p : ℂ) ^ (-s))
        (sphericalHaar fan) := by
      have h0 := (sphericalFourierTransform_eq_arch_mul_disc
        h_aniso hm_pos hm_gal hM hS_fin hS_bad hs_gt1 0).1
      refine h0.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [neg_zero, sphericalAddChar_zero]
      exact mul_one _
    obtain ⟨_, _, harch_s⟩ :=
      summable_weighted_archGlobalTransform h_aniso fan hm_pos h_nef
        hθ_tot_nn hθ_tot_le (lt_trans zero_lt_one hs_gt1) (le_rfl : s.re ≤ s.re)
    have hsum_w := (harch_s le_rfl le_rfl).1
    have hs_2η : 1 - 2 * η ≤ s.re := by linarith only [hη_pos, hs_gt1]
    have hsum_char_norm : Summable (fun χ : SphericalToricChar fan => ‖charTerm χ s‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun χ => hnorm_charTerm_le hs_2η χ) (hsum_w.mul_left _)
    have hsum_char : Summable (fun χ : SphericalToricChar fan => charTerm χ s) :=
      hsum_char_norm.of_norm
    have hchar_eq_fourier : ∀ χ : SphericalToricChar fan,
        charTerm χ s = (s - 1) ^ b *
          (∫ p : SphericalToricGroup fan,
            (sphericalMIndicator fan M_mult S p : ℂ) *
              (sphericalHeight fan m p : ℂ) ^ (-s) *
              sphericalAddChar (-χ) p ∂(sphericalHaar fan)) := by
      intro χ
      rw [(sphericalFourierTransform_eq_arch_mul_disc
        h_aniso hm_pos hm_gal hM hS_fin hS_bad hs_gt1 χ).2]
      dsimp only [charTerm]
      have hprod_reg :
          (∏ O : WeightOneOrbit fan hm_pos hm_gal hM, regOrbitL h_aniso O χ s) =
            (s - 1) ^ b *
              ∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
                (orbitPullbackChar h_aniso O χ).L s := by
        rw [Finset.prod_congr rfl fun O _ => regOrbitL_eq_of_ne_one h_aniso O χ hs_ne1,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_O]
      rw [hprod_reg]
      ring
    have hs1_pow_ne : (s - 1) ^ b ≠ 0 := pow_ne_zero b (sub_ne_zero.mpr hs_ne1)
    have hsum_spec : Summable (fun χ : SphericalToricChar fan =>
        ∫ p : SphericalToricGroup fan,
          (sphericalMIndicator fan M_mult S p : ℂ) *
            (sphericalHeight fan m p : ℂ) ^ (-s) *
            sphericalAddChar (-χ) p ∂(sphericalHaar fan)) := by
      have h1 := hsum_char.mul_left ((s - 1) ^ b)⁻¹
      refine h1.congr fun χ => ?_
      rw [hchar_eq_fourier χ, inv_mul_cancel_left₀ hs1_pow_ne]
    obtain ⟨_, hpoisson⟩ := anisotropic_toric_poisson_zeta
      h_aniso fan hm_pos hm_gal h_nef hM S hs_north hint0 hsum_spec
    refine ⟨hsum_P_real, ?_⟩
    rw [hpoisson]
    dsimp only [F_reg, c_vol]
    have htsum_eq :
        (∑' χ : SphericalToricChar fan, charTerm χ s) =
          (s - 1) ^ b *
            ∑' χ : SphericalToricChar fan,
              ∫ p : SphericalToricGroup fan,
                (sphericalMIndicator fan M_mult S p : ℂ) *
                  (sphericalHeight fan m p : ℂ) ^ (-s) *
                  sphericalAddChar (-χ) p ∂(sphericalHaar fan) := by
      rw [← tsum_mul_left]
      exact tsum_congr hchar_eq_fourier
    rw [htsum_eq]
    push_cast
    ring
  · -- Vertical-strip polynomial bound on ‖F_reg s / (s - 1)^b‖:
    intro s hs_lo hs_hi hs_ball
    have hs_2η : 1 - 2 * η ≤ s.re := by linarith only [hs_lo, hη_pos]
    have hs1_pos : 0 < ‖s - 1‖ := lt_of_lt_of_le hη_pos hs_ball
    obtain ⟨hsum_w, htsum_w⟩ := harch_strip hs_lo hs_hi
    have hsum_char_norm : Summable (fun χ : SphericalToricChar fan => ‖charTerm χ s‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun χ => hnorm_charTerm_le hs_2η χ) (hsum_w.mul_left _)
    have hF_norm :
        ‖F_reg s‖ ≤
          c_vol * (M_reg * C_L * (2 + ‖s - 1‖) ^ b) *
            (C_arch_strip * (1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) := by
      dsimp only [F_reg]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_vol_pos.le]
      have h1 : ‖∑' χ : SphericalToricChar fan, charTerm χ s‖ ≤
          ∑' χ : SphericalToricChar fan, ‖charTerm χ s‖ :=
        norm_tsum_le_tsum_norm hsum_char_norm
      have h2 : (∑' χ : SphericalToricChar fan, ‖charTerm χ s‖) ≤
          (M_reg * C_L * (2 + ‖s - 1‖) ^ b) *
            (∑' χ : SphericalToricChar fan,
              ‖archGlobalTransform fan m s χ.lin‖ *
                (2 + |s.im| + archLinNorm fan χ.lin) ^ θ_tot) := by
        rw [← tsum_mul_left]
        exact hsum_char_norm.tsum_le_tsum (fun χ => hnorm_charTerm_le hs_2η χ) (hsum_w.mul_left _)
      calc
        c_vol * ‖∑' χ : SphericalToricChar fan, charTerm χ s‖
          ≤ c_vol * ((M_reg * C_L * (2 + ‖s - 1‖) ^ b) *
              (C_arch_strip * (1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1))) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (h2.trans (mul_le_mul_of_nonneg_left htsum_w (by positivity))))
              hc_vol_pos.le
        _ = c_vol * (M_reg * C_L * (2 + ‖s - 1‖) ^ b) *
              (C_arch_strip * (1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) := by ring
    have hratio : ((2 + ‖s - 1‖) ^ b) / (‖s - 1‖ ^ b) ≤ (1 + 2 / η) ^ b := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ b
      have hsplit : (2 + ‖s - 1‖) / ‖s - 1‖ = 1 + 2 / ‖s - 1‖ := by
        field_simp [hs1_pos.ne']; ring
      rw [hsplit]
      have hdiv : 2 / ‖s - 1‖ ≤ 2 / η :=
        div_le_div_of_nonneg_left (by norm_num) hη_pos hs_ball
      linarith only [hdiv]
    rw [norm_div, norm_pow]
    calc
      ‖F_reg s‖ / (‖s - 1‖ ^ b)
        ≤ (c_vol * (M_reg * C_L * (2 + ‖s - 1‖) ^ b) *
            (C_arch_strip * (1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1))) /
            (‖s - 1‖ ^ b) :=
          div_le_div_of_nonneg_right hF_norm (pow_nonneg (norm_nonneg _) b)
      _ = (c_vol * M_reg * C_L * (((2 + ‖s - 1‖) ^ b) / (‖s - 1‖ ^ b)) * C_arch_strip) *
            ((1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) := by ring
      _ ≤ (c_vol * M_reg * C_L * ((1 + 2 / η) ^ b) * C_arch_strip) *
            ((1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio (by positivity))
              hCarch_pos.le)
            (pow_nonneg (by positivity) _)
      _ ≤ C_Z * ((1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
          dsimp only [C_Z]; linarith
  · -- Critical positivity at s = 1:
    let V_max := vMaxSubgroup h_aniso hm_pos hm_gal hM
    have : Finite ↥V_max := (finite_vMaxSubgroup h_aniso hm_pos hm_gal hM).to_subtype
    cases nonempty_fintype ↥V_max
    obtain ⟨c_inf, hc_inf_pos, harch0⟩ := archGlobalTransform_pos_at_zero fan hm_pos
    let R_res : ℝ := ∏ O : WeightOneOrbit fan hm_pos hm_gal hM,
      SphericalGrossenchar.residueL1 (orbitFixedField O)
    have hR_res_pos : 0 < R_res :=
      Finset.prod_pos fun O _ => SphericalGrossenchar.residueL1_pos
    have hterm_at_one : ∀ χ : SphericalToricChar fan,
        charTerm χ 1 =
          if χ ∈ V_max then
            (c_inf : ℂ) * (R_res : ℂ) * globalRegEuler h_aniso hm_pos hm_gal hM S 1 χ
          else 0 := by
      intro χ
      dsimp only [charTerm]
      by_cases hχ : χ ∈ V_max
      · rw [ite_eq_left hχ]
        have hlin0 : χ.lin = 0 := lin_eq_zero_of_all_orbitPullbackChar_eq_one h_aniso hχ
        have hprod_one :
            (∏ O : WeightOneOrbit fan hm_pos hm_gal hM, regOrbitL h_aniso O χ 1) =
              (R_res : ℂ) := by
          dsimp only [R_res]
          push_cast
          refine Finset.prod_congr rfl fun O _ => ?_
          rw [regOrbitL_at_one, ite_eq_left (hχ O)]
        rw [hlin0, harch0, hprod_one]
        ring
      · rw [ite_eq_right hχ]
        have hnot : ¬(∀ O : WeightOneOrbit fan hm_pos hm_gal hM,
            orbitPullbackChar h_aniso O χ = 1) := hχ
        push Not at hnot
        obtain ⟨O₀, hO₀⟩ := hnot
        have hprod0 :
            (∏ O : WeightOneOrbit fan hm_pos hm_gal hM, regOrbitL h_aniso O χ 1) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ O₀) ?_
          rw [regOrbitL_at_one, ite_eq_right hO₀]
        rw [hprod0, mul_zero]
    obtain ⟨c_V, hc_V_pos, hV_sum⟩ :=
      vMax_globalRegEuler_sum_pos h_aniso hm_pos hm_gal hM hS_fin hS_bad
    let V_fin : Finset (SphericalToricChar fan) :=
      Finset.univ.image (Subtype.val : ↥V_max → SphericalToricChar fan)
    have hF1_eq :
        F_reg 1 = ((c_vol * c_inf * R_res * c_V : ℝ) : ℂ) := by
      dsimp only [F_reg]
      have htsum_fin :
          (∑' χ : SphericalToricChar fan, charTerm χ 1) = ∑ χ ∈ V_fin, charTerm χ 1 := by
        refine tsum_eq_sum fun χ hχ_not => ?_
        have hnot_V : χ ∉ V_max := by
          intro hmem
          exact hχ_not (Finset.mem_image.mpr ⟨⟨χ, hmem⟩, Finset.mem_univ _, rfl⟩)
        rw [hterm_at_one χ, ite_eq_right hnot_V]
      rw [htsum_fin, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      have hsum_V :
          (∑ χ : ↥V_max, charTerm χ.1 1) =
            (c_inf : ℂ) * (R_res : ℂ) *
              ∑' χ : ↥V_max, globalRegEuler h_aniso hm_pos hm_gal hM S 1 χ.1 := by
        rw [tsum_fintype, Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => by
          rw [hterm_at_one χ.1, ite_eq_left χ.2]
      rw [hsum_V, hV_sum]
      push_cast
      ring
    rw [hF1_eq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, mul_pos (mul_pos (mul_pos hc_vol_pos hc_inf_pos) hR_res_pos) hc_V_pos⟩

end GlobalMeromorphicRegularization

end TruthMines.Results.AnisotropicToricMPoints
