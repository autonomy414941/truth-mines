module

public import TruthMines.Core.NumberTheory.Arith.Place.Below
public import TruthMines.Core.NumberTheory.Arith.Thesis.Fourier
public import TruthMines.Core.NumberTheory.Arith.Thesis.Integration
public import TruthMines.Results.VectorGroupMPoints.Statement
public import TruthMines.Results.VectorGroupMPoints.VectorGroupAdeles
public import TruthMines.Results.VectorGroupMPoints.ArchimedeanFubiniStudy
import TruthMines.Core.NumberTheory.Arith.Prime.Summable
import TruthMines.Results.NormFormCampanaManin.SphericalGrossenchar

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Archimedean Shell Fourier Integrals, Mackey Orbit-Place Bijections, and Meromorphic Height Zeta Regularization

This module evaluates the local non-archimedean Fourier transforms of the adelic `𝓜`-point height
kernel `adelicMHeightKernel` across all finite places (both ramified/exceptional `v ∈ S` and
unramified `v ∉ S`), establishes the block-cover global Euler factorization of
`globalVectorFourier`, proves Dedekind-zeta regularization at the trivial character `ξ = 0`
recovering Moerman's exact §8 constant `α((X, 𝓜), L_λ) · τ(F, S, (𝒳, 𝓜), 𝓛_λ) > 0`, proves strict
pole-order drop `≤ b - 1` and polynomial-in-`archVectorNorm` analytic Euler-product bounds for every
nontrivial dual-lattice frequency `ξ ∈ DualVectorLattice V \ {0}`, and combines Poisson summation
with rapid archimedean vertical-strip decay to produce the meromorphic regularization
`vector_group_m_point_zeta_meromorphic_regularization`.
-/

open Filter Finset MeasureTheory Set Topology
open scoped Classical BigOperators ENNReal NNReal NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Results.NormFormCampanaManin

@[expose] public noncomputable section

namespace TruthMines.Results.VectorGroupMPoints

/-! ## 1. Critical Weight-One Orbit Counting, Positivity of Constants, and Exponent Identities -/

lemma le_m_of_isCriticalWeightOneVec {R : Type*} [Fintype R] [DecidableEq R]
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) {M_mult : Set (R → ℕ)}
    {w : R → ℕ} (hw : IsCriticalWeightOneVec m M_mult w) (i : R) :
    w i ≤ m i := by
  have hmi_pos : (0 : ℚ) < (m i : ℚ) := Nat.cast_pos.mpr (hm_pos i)
  have hle : (w i : ℚ) / (m i : ℚ) ≤ ∑ j : R, (w j : ℚ) / (m j : ℚ) :=
    Finset.single_le_sum (f := fun j : R => (w j : ℚ) / (m j : ℚ))
      (fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.mem_univ i)
  rw [hw.2, div_le_one hmi_pos] at hle
  exact_mod_cast hle

/-- Under `∀ i, 1 ≤ m i`, the set `W₁` of critical weight-`1` multiplicity vectors is finite. -/
@[instance_reducible]
def fintypeCriticalWeightOneSubtype {R : Type*} [Fintype R] [DecidableEq R]
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) (M_mult : Set (R → ℕ)) :
    Fintype (CriticalWeightOneSubtype m M_mult) :=
  Fintype.ofInjective
    (fun (w : CriticalWeightOneSubtype m M_mult) (i : R) =>
      (⟨w.1 i, Nat.lt_succ_of_le (le_m_of_isCriticalWeightOneVec hm_pos w.2 i)⟩ : Fin (m i + 1)))
    fun w₁ w₂ h => by
      apply Subtype.ext
      ext i
      exact congrArg Fin.val (congrFun h i)

/-- Under `∀ i, 1 ≤ m i`, the critical orbit quotient `W₁ / Gal(E/F)` is finite. -/
@[instance_reducible]
def fintypeCriticalWeightOneOrbit {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) :
    Fintype (CriticalWeightOneOrbit V hm_gal hM) := by
  letI : Fintype (CriticalWeightOneSubtype m M_mult) :=
    fintypeCriticalWeightOneSubtype hm_pos M_mult
  letI : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
    criticalWeightOneMulAction V hm_gal hM
  exact Fintype.ofSurjective
    (Quotient.mk (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult)))
    Quotient.mk_surjective

private lemma singleRayVec_isCriticalWeightOne {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] {V : EquivariantVectorCompactification F E R}
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) {M_mult : Set (R → ℕ)}
    (hM : QuasiCampanaVectorSet V m M_mult) (i : R) :
    IsCriticalWeightOneVec m M_mult (singleRayVec i (m i)) := by
  refine ⟨hM.single_ray_mem i, ?_⟩
  rw [Finset.sum_eq_single i]
  · unfold singleRayVec
    rw [ite_eq_left rfl]
    have hmi : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := hm_pos i; omega)).ne'
    exact div_self hmi
  · intro j _ hji
    unfold singleRayVec
    rw [ite_eq_right hji, Nat.cast_zero, zero_div]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

private lemma singleRayVec_inj {R : Type*} [DecidableEq R]
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) {i₁ i₂ : R}
    (h : singleRayVec i₁ (m i₁) = singleRayVec i₂ (m i₂)) :
    i₁ = i₂ := by
  by_contra hne
  have hval := congrFun h i₁
  unfold singleRayVec at hval
  simp only [↓reduceIte, hne] at hval
  have := hm_pos i₁
  omega

private lemma singleRayVec_galois_act {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (σ : Gal(E/F)) (i : R) :
    (fun j : R => singleRayVec i (m i) (V.rayAct σ⁻¹ j)) =
      singleRayVec (V.rayAct σ i) (m (V.rayAct σ i)) := by
  ext j
  unfold singleRayVec
  rw [hm_gal σ i]
  have heq : (V.rayAct σ⁻¹ j = i) ↔ (j = V.rayAct σ i) := by
    constructor
    · intro h
      rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    · rintro rfl
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  by_cases hj : j = V.rayAct σ i
  · rw [ite_eq_left (heq.mpr hj), ite_eq_left hj]
  · rw [ite_eq_right fun h => hj (heq.mp h), ite_eq_right hj]

/-- Decomposition of `#(W₁ / Gal(E/F))` into single-divisor boundary orbits `boundaryOrbitCount V`
plus multi-divisor critical orbits `criticalMultiRayOrbitCount V m M_mult`. -/
theorem card_criticalWeightOneOrbit_eq {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) :
    Nat.card (CriticalWeightOneOrbit V hm_gal hM) =
      boundaryOrbitCount V + criticalMultiRayOrbitCount V m M_mult := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  let _ : MulAction Gal(E/F) (R → ℕ) := vectorMultMulAction V
  let _ : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
    criticalWeightOneMulAction V hm_gal hM
  let _ : Fintype (CriticalWeightOneSubtype m M_mult) :=
    fintypeCriticalWeightOneSubtype hm_pos M_mult
  let _ : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  let MultiOrb := ↥(Quotient.mk (MulAction.orbitRel Gal(E/F) (R → ℕ)) ''
    {w : R → ℕ | IsCriticalMultiRayVec m M_mult w})
  let inlMap : BoundaryRayOrbit V → CriticalWeightOneOrbit V hm_gal hM :=
    Quotient.lift
      (fun i : R =>
        Quotient.mk (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult))
          ⟨singleRayVec i (m i), singleRayVec_isCriticalWeightOne hm_pos hM i⟩)
      fun i₁ i₂ hrel => by
        obtain ⟨σ, hσ⟩ := hrel
        apply Quotient.sound
        refine ⟨σ, Subtype.ext ?_⟩
        change (fun j => singleRayVec i₂ (m i₂) (V.rayAct σ⁻¹ j)) =
          singleRayVec i₁ (m i₁)
        have hact : V.rayAct σ i₂ = i₁ := hσ
        rw [singleRayVec_galois_act V hm_gal σ i₂, hact]
  let repMulti : MultiOrb → R → ℕ := fun q => ((Set.mem_image _ _ _).mp q.2).choose
  have hrepMulti_spec : ∀ q : MultiOrb,
      IsCriticalMultiRayVec m M_mult (repMulti q) ∧
      Quotient.mk (MulAction.orbitRel Gal(E/F) (R → ℕ)) (repMulti q) = q.1 :=
    fun q => ((Set.mem_image _ _ _).mp q.2).choose_spec
  let inrMap : MultiOrb → CriticalWeightOneOrbit V hm_gal hM := fun q =>
    Quotient.mk (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult))
      ⟨repMulti q, (hrepMulti_spec q).1.1⟩
  have hequiv : Function.Bijective (Sum.elim inlMap inrMap) := by
    refine ⟨?_, ?_⟩
    · rintro (θ₁ | q₁) (θ₂ | q₂) heq
      · obtain ⟨i₁, rfl⟩ := Quotient.exists_rep θ₁
        obtain ⟨i₂, rfl⟩ := Quotient.exists_rep θ₂
        obtain ⟨σ, hσ⟩ := Quotient.exact heq
        have hvec : (fun j => singleRayVec i₂ (m i₂) (V.rayAct σ⁻¹ j)) =
            singleRayVec i₁ (m i₁) := congrArg Subtype.val hσ
        rw [singleRayVec_galois_act V hm_gal σ i₂] at hvec
        have hi : V.rayAct σ i₂ = i₁ := singleRayVec_inj hm_pos hvec
        exact congrArg Sum.inl (Quotient.sound ⟨σ, hi⟩)
      · obtain ⟨i₁, rfl⟩ := Quotient.exists_rep θ₁
        obtain ⟨σ, hσ⟩ := Quotient.exact heq
        have hvec : (fun j => repMulti q₂ (V.rayAct σ⁻¹ j)) = singleRayVec i₁ (m i₁) :=
          congrArg Subtype.val hσ
        have hvec' : repMulti q₂ = fun j => singleRayVec i₁ (m i₁) (V.rayAct (σ⁻¹)⁻¹ j) := by
          ext j
          have h1 : repMulti q₂ (V.rayAct σ⁻¹ (V.rayAct σ j)) =
              singleRayVec i₁ (m i₁) (V.rayAct σ j) := congrFun hvec (V.rayAct σ j)
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Equiv.Perm.one_apply] at h1
          rw [h1, inv_inv]
        rw [singleRayVec_galois_act V hm_gal σ⁻¹ i₁] at hvec'
        exact False.elim ((hrepMulti_spec q₂).1.2 (V.rayAct σ⁻¹ i₁) hvec')
      · obtain ⟨i₂, rfl⟩ := Quotient.exists_rep θ₂
        obtain ⟨σ, hσ⟩ := Quotient.exact heq.symm
        have hvec : (fun j => repMulti q₁ (V.rayAct σ⁻¹ j)) = singleRayVec i₂ (m i₂) :=
          congrArg Subtype.val hσ
        have hvec' : repMulti q₁ = fun j => singleRayVec i₂ (m i₂) (V.rayAct (σ⁻¹)⁻¹ j) := by
          ext j
          have h1 : repMulti q₁ (V.rayAct σ⁻¹ (V.rayAct σ j)) =
              singleRayVec i₂ (m i₂) (V.rayAct σ j) := congrFun hvec (V.rayAct σ j)
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Equiv.Perm.one_apply] at h1
          rw [h1, inv_inv]
        rw [singleRayVec_galois_act V hm_gal σ⁻¹ i₂] at hvec'
        exact False.elim ((hrepMulti_spec q₁).1.2 (V.rayAct σ⁻¹ i₂) hvec')
      · obtain ⟨σ, hσ⟩ := Quotient.exact heq
        have hrel_vec : MulAction.orbitRel Gal(E/F) (R → ℕ) (repMulti q₁) (repMulti q₂) :=
          ⟨σ, congrArg Subtype.val hσ⟩
        have hq_eq : q₁.1 = q₂.1 :=
          (hrepMulti_spec q₁).2.symm.trans ((Quotient.sound hrel_vec).trans (hrepMulti_spec q₂).2)
        exact congrArg Sum.inr (Subtype.ext hq_eq)
    · intro O
      obtain ⟨w, rfl⟩ := Quotient.exists_rep O
      by_cases hsingle : ∃ i : R, w.1 = singleRayVec i (m i)
      · obtain ⟨i, hi⟩ := hsingle
        refine ⟨Sum.inl (Quotient.mk _ i), ?_⟩
        apply congrArg (Quotient.mk _)
        exact Subtype.ext hi.symm
      · push Not at hsingle
        have hmulti : IsCriticalMultiRayVec m M_mult w.1 := ⟨w.2, hsingle⟩
        let q : MultiOrb := ⟨Quotient.mk _ w.1, ⟨w.1, hmulti, rfl⟩⟩
        refine ⟨Sum.inr q, ?_⟩
        have hrel : MulAction.orbitRel Gal(E/F) (R → ℕ) (repMulti q) w.1 :=
          Quotient.exact (hrepMulti_spec q).2
        obtain ⟨σ, hσ⟩ := hrel
        exact Quotient.sound ⟨σ, Subtype.ext hσ⟩
  have hfin_multi : Finite MultiOrb :=
    Finite.of_injective (Sum.elim inlMap inrMap ∘ Sum.inr)
      (hequiv.1.comp Sum.inr_injective)
  let _ : Fintype MultiOrb := Fintype.ofFinite MultiOrb
  have hcard := Nat.card_congr (Equiv.ofBijective (Sum.elim inlMap inrMap) hequiv)
  rw [Nat.card_sum] at hcard
  exact hcard.symm

lemma orbitAlphaWeight_indep {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} (hlam_gal : ∀ (σ : Gal(E/F)) (i : R), lam (V.rayAct σ i) = lam i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {O : CriticalWeightOneOrbit V hm_gal hM}
    {w : CriticalWeightOneSubtype m M_mult}
    (hw :
      (letI : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
        criticalWeightOneMulAction V hm_gal hM
      Quotient.mk (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult)) w) = O) :
    (∑ i : R, lam i * (w.1 i : ℝ)) = ∑ i : R, lam i * (O.out.1 i : ℝ) := by
  let _ : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
    criticalWeightOneMulAction V hm_gal hM
  obtain ⟨σ, hσ⟩ := Quotient.exact (hw.trans (Quotient.out_eq O).symm)
  have hvec : w.1 = fun i => O.out.1 (V.rayAct σ⁻¹ i) := (congrArg Subtype.val hσ).symm
  rw [hvec]
  calc
    (∑ i : R, lam i * (O.out.1 (V.rayAct σ⁻¹ i) : ℝ))
        = ∑ i : R, lam (V.rayAct σ⁻¹ i) * (O.out.1 (V.rayAct σ⁻¹ i) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hlam_gal σ⁻¹ i]
    _ = ∑ i : R, lam i * (O.out.1 i : ℝ) :=
          Equiv.sum_comp (V.rayAct σ⁻¹) (fun i => lam i * (O.out.1 i : ℝ))

lemma orbitAlphaWeight_pos {R : Type*} [Fintype R]
    {m : R → ℕ} {lam : R → ℝ} (hlam_pos : ∀ i : R, 0 < lam i)
    {M_mult : Set (R → ℕ)} (w : CriticalWeightOneSubtype m M_mult) :
    0 < ∑ i : R, lam i * (w.1 i : ℝ) := by
  have hne : ∃ i₀ : R, w.1 i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum0 : (∑ i : R, (w.1 i : ℚ) / (m i : ℚ)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hall i, Nat.cast_zero, zero_div]
    linarith [w.2.2]
  obtain ⟨i₀, hi₀⟩ := hne
  have hterm_pos : 0 < lam i₀ * (w.1 i₀ : ℝ) :=
    mul_pos (hlam_pos i₀) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi₀))
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (f := fun i : R => lam i * (w.1 i : ℝ))
      (fun i _ => mul_nonneg (hlam_pos i).le (Nat.cast_nonneg _))
      (Finset.mem_univ i₀))

lemma moermanAlphaConstant_pos {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} (hlam_pos : ∀ i : R, 0 < lam i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) :
    0 < moermanAlphaConstant V hm_gal lam hM := by
  let _ : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  unfold moermanAlphaConstant
  rw [finprod_eq_prod_of_fintype]
  exact Finset.prod_pos fun O _ => inv_pos.mpr (orbitAlphaWeight_pos hlam_pos O.out)

lemma moermanPicardLStar_pos {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) :
    0 < moermanPicardLStar V hm_gal hM := by
  let _ : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  unfold moermanPicardLStar
  rw [finprod_eq_prod_of_fintype]
  exact Finset.prod_pos fun O _ => SphericalGrossenchar.residueL1_pos

lemma tamagawaDiscrFactor_pos {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    0 < tamagawaDiscrFactor V := by
  unfold tamagawaDiscrFactor
  rw [finprod_eq_prod_of_fintype]
  refine Finset.prod_pos fun θ _ => Real.rpow_pos_of_pos ?_ _
  exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero (rayOrbitField V θ.out))

/-- Under `IsAdjointRigidPolarization V m lam a` (`a λ_i = dim_i + 1 / m_i`), every critical
weight-`1` vector `w ∈ W₁` satisfies
`∑_i w_i (dim_i - λ_i s) = -(1 + (∑_i λ_i w_i) (s - a))`, matching the shifted Dedekind zeta
argument `u_O(s) = 1 + c_O (s - a)` whose residue at `s = a` produces `(∑_i λ_i w_{O, i})⁻¹`. -/
lemma critical_shell_exponent_eq {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (w : CriticalWeightOneSubtype m M_mult) (s : ℂ) :
    (∑ i : R, (w.1 i : ℂ) * ((V.dim i : ℂ) - (lam i : ℂ) * s)) =
      -(1 + ((∑ i : R, lam i * (w.1 i : ℝ) : ℝ) : ℂ) * (s - (a : ℂ))) := by
  have hw_real : (∑ i : R, (w.1 i : ℝ) * (m i : ℝ)⁻¹) = 1 := by
    have hq := congrArg (fun q : ℚ => (q : ℝ)) w.2.2
    push_cast at hq
    simp_rw [div_eq_mul_inv] at hq
    exact hq
  have hdim_eq : ∀ i : R, (V.dim i : ℝ) = a * lam i - (m i : ℝ)⁻¹ := by
    intro i
    have h := h_pol.2.2.2 i
    unfold logAnticanonicalWeights at h
    linarith
  have hterm : ∀ i : R,
      (w.1 i : ℂ) * ((V.dim i : ℂ) - (lam i : ℂ) * s) =
        -(((w.1 i : ℝ) * (m i : ℝ)⁻¹ : ℝ) : ℂ) -
          (((lam i * (w.1 i : ℝ) : ℝ) : ℂ) * (s - (a : ℂ))) := by
    intro i
    have hd : (V.dim i : ℂ) = ((V.dim i : ℝ) : ℂ) := by norm_cast
    have hw_c : (w.1 i : ℂ) = ((w.1 i : ℝ) : ℂ) := by norm_cast
    rw [hd, hw_c, hdim_eq i]
    push_cast
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
  have h1 : (∑ i : R, (((w.1 i : ℝ) * (m i : ℝ)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hw_real, Complex.ofReal_one]
  have h2 : (∑ i : R, ((lam i * (w.1 i : ℝ) : ℝ) : ℂ)) =
      ((∑ i : R, lam i * (w.1 i : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_sum _ _).symm
  rw [h1, h2]
  ring

/-- Uniform rational gap above `1` for every non-critical nonzero vector `k ∈ M_mult \ (W₁ ∪ {0})`. -/
lemma higher_weight_sum_ge {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] {V : EquivariantVectorCompactification F E R}
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {k : R → ℕ} (hk_mem : k ∈ M_mult) (hk_ne : k ≠ 0)
    (hk_not_crit : ¬ IsCriticalWeightOneVec m M_mult k) :
    (1 : ℝ) + 1 / (∏ i : R, (m i : ℝ)) ≤ ∑ i : R, (k i : ℝ) / (m i : ℝ) := by
  have hge1 : (1 : ℚ) ≤ ∑ i : R, (k i : ℚ) / (m i : ℚ) := hM.weight_ge_one hk_mem hk_ne
  have hne1 : (∑ i : R, (k i : ℚ) / (m i : ℚ)) ≠ 1 := fun h => hk_not_crit ⟨hk_mem, h⟩
  have hgt1 : (1 : ℚ) < ∑ i : R, (k i : ℚ) / (m i : ℚ) := lt_of_le_of_ne hge1 hne1.symm
  let P : ℕ := ∏ i : R, m i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => hm_pos i
  have hP_q_pos : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP_pos
  have hclear : ∃ N : ℕ, (∑ i : R, (k i : ℚ) / (m i : ℚ)) * (P : ℚ) = (N : ℚ) := by
    refine ⟨∑ i : R, k i * (P / m i), ?_⟩
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdvd : m i ∣ P := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    have hmul_nat : m i * (P / m i) = P := Nat.mul_div_cancel' hdvd
    have hmi_ne : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := hm_pos i; omega)).ne'
    have hP_eq : (P : ℚ) = (m i : ℚ) * ((P / m i : ℕ) : ℚ) := by exact_mod_cast hmul_nat.symm
    rw [hP_eq, Nat.cast_mul]
    field_simp [hmi_ne]
  obtain ⟨N, hN⟩ := hclear
  have hPN_q : (P : ℚ) < (N : ℚ) := by
    have := mul_lt_mul_of_pos_right hgt1 hP_q_pos
    rwa [one_mul, hN] at this
  have hPN : P + 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_lt.mp hPN_q)
  have hrat_le : (1 : ℚ) + 1 / (P : ℚ) ≤ ∑ i : R, (k i : ℚ) / (m i : ℚ) := by
    have hsum_eq : (∑ i : R, (k i : ℚ) / (m i : ℚ)) = (N : ℚ) / (P : ℚ) :=
      (eq_div_iff hP_q_pos.ne').mpr hN
    rw [hsum_eq]
    have hle_q : ((P + 1 : ℕ) : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hPN
    calc
      (1 : ℚ) + 1 / (P : ℚ) = ((P : ℚ) + 1) / (P : ℚ) := by
        rw [add_div, div_self hP_q_pos.ne']
      _ = ((P + 1 : ℕ) : ℚ) / (P : ℚ) := by push_cast; rfl
      _ ≤ (N : ℚ) / (P : ℚ) := div_le_div_of_nonneg_right hle_q hP_q_pos.le
  have hreal := (Rat.cast_le (K := ℝ)).mpr hrat_le
  dsimp only [P] at hreal
  push_cast at hreal
  exact hreal

/-! ## 2. Local Non-Archimedean `dualBall`-Conductor Shell Character Integrals -/

lemma localPoleOrder_le_iff {L : Type*} [Field L] [NumberField L] (u : FinPlace L)
    (t : (Place.fin u).Completion) (k : ℕ) :
    localPoleOrder u t ≤ k ↔ ‖t‖ ≤ u.step ^ k := by
  by_cases ht : 1 < ‖t‖
  · unfold localPoleOrder
    rw [dite_eq_left ht]
    let tu : (Place.fin u).Completionˣ :=
      Units.mk0 t (norm_pos_iff.mp (zero_lt_one.trans ht))
    change (-u.ord tu).toNat ≤ k ↔ ‖t‖ ≤ u.step ^ k
    have hnorm : ‖t‖ = u.step ^ (-u.ord tu) := u.norm_eq tu
    have hord_pos : 0 < -u.ord tu := by
      have hgt : u.step ^ (0 : ℤ) < u.step ^ (-u.ord tu) := by
        rw [zpow_zero, ← hnorm]; exact ht
      exact (zpow_right_strictMono₀ u.one_lt_step).lt_iff_lt.mp hgt
    rw [hnorm, ← zpow_natCast, (zpow_right_strictMono₀ u.one_lt_step).le_iff_le]
    omega
  · have hle1 : ‖t‖ ≤ 1 := not_lt.mp ht
    rw [localPoleOrder_of_le_one u hle1]
    refine ⟨fun _ => hle1.trans (one_le_pow₀ u.one_lt_step.le), fun _ => Nat.zero_le k⟩

lemma fold_localPoleOrder_le_iff {L : Type*} [Field L] [NumberField L] (u : FinPlace L)
    {n : ℕ} (y : Fin n → (Place.fin u).Completion) (k : ℕ) :
    (Finset.univ.fold max 0 fun j : Fin n => localPoleOrder u (y j)) ≤ k ↔
      ∀ j : Fin n, ‖y j‖ ≤ u.step ^ k := by
  rw [Finset.fold_max_le]
  simp only [Nat.zero_le, true_and, Finset.mem_univ, forall_true_left, localPoleOrder_le_iff]

lemma localProjLogHeight_fin_of_fold_eq {L : Type*} [Field L] [NumberField L] (u : FinPlace L)
    {n : ℕ} (y : Fin n → (Place.fin u).Completion) {k : ℕ}
    (hk : (Finset.univ.fold max 0 fun j : Fin n => localPoleOrder u (y j)) = k) :
    localProjLogHeight (.fin u) y = (k : ℝ) * Real.log (u.asIdeal.absNorm : ℝ) := by
  rw [localProjLogHeight_fin]
  have hle_all : ∀ j : Fin n, ‖y j‖ ≤ u.step ^ k :=
    (fold_localPoleOrder_le_iff u y k).mp hk.le
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hfold1 : Finset.univ.fold max (1 : ℝ) (fun j : Fin n => ‖y j‖) = 1 := by
      apply le_antisymm
      · rw [Finset.fold_max_le]
        exact ⟨le_rfl, fun j _ => by simpa using hle_all j⟩
      · exact (Finset.le_fold_max (1 : ℝ)).mpr (Or.inl le_rfl)
    rw [hfold1, Real.log_one, mul_zero, Nat.cast_zero, zero_mul]
  · have hex_j : ∃ j₀ : Fin n, ‖y j₀‖ = u.step ^ k := by
      by_contra hno
      push Not at hno
      have hlt_k : (Finset.univ.fold max 0 fun j : Fin n => localPoleOrder u (y j)) ≤ k - 1 := by
        rw [fold_localPoleOrder_le_iff]
        intro j
        have hne : ‖y j‖ ≠ u.step ^ k := hno j
        have hlt : ‖y j‖ < u.step ^ k := lt_of_le_of_ne (hle_all j) hne
        have hpole_lt : ¬ (k ≤ localPoleOrder u (y j)) := by
          intro hge
          have hnot_le : ¬ (localPoleOrder u (y j) ≤ k - 1) := by omega
          rw [localPoleOrder_le_iff] at hnot_le
          by_cases hy0 : y j = 0
          · apply hnot_le; simp [hy0, pow_nonneg u.step_pos.le]
          · obtain ⟨m, hm⟩ := u.norm_eq_step hy0
            rw [hm, ← zpow_natCast, zpow_lt_zpow_iff_right₀ u.one_lt_step] at hlt
            apply hnot_le
            rw [hm, ← zpow_natCast, zpow_le_zpow_iff_right₀ u.one_lt_step]
            omega
        rw [← localPoleOrder_le_iff]
        omega
      omega
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hfold_eq : Finset.univ.fold max (1 : ℝ) (fun j : Fin n => ‖y j‖) = u.step ^ k := by
      apply le_antisymm
      · rw [Finset.fold_max_le]
        exact ⟨one_le_pow₀ u.one_lt_step.le, fun j _ => hle_all j⟩
      · exact (Finset.le_fold_max (u.step ^ k)).mpr
          (Or.inr ⟨j₀, Finset.mem_univ j₀, hj₀.symm.le⟩)
    rw [hfold_eq, Real.log_pow, ← mul_assoc, mul_comm (u.deg : ℝ) (k : ℝ), mul_assoc,
      ← Real.log_pow, u.step_pow_deg]

/-- Exact 1D `p`-adic ball character integral on `{y : ‖y‖ ≤ u.step ^ k}` for arbitrary `dualBall`. -/
lemma integral_closedBall_step_pow_psi_1d {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) (k : ℕ) (x : (Place.fin u).Completion) :
    (∫ y : (Place.fin u).Completion,
      (Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k)).indicator
        (fun _ => (1 : ℂ)) y * (Place.fin u).psi (-(x * y)) ∂(Place.fin u).dx) =
      ((Place.fin u).dx.real (Metric.closedBall 0 1) : ℂ) *
        if ((u.uniformizer ^ k : (Place.fin u).Completionˣ) : (Place.fin u).Completion)⁻¹ * x ∈
            (Place.fin u).dualBall then
          ((u.asIdeal.absNorm : ℂ) ^ k)
        else 0 := by
  let a : (Place.fin u).Completionˣ := u.uniformizer ^ k
  have hord_a : u.ord a = (k : ℤ) := by
    change (u.ordHom (u.uniformizer ^ k)) = Multiplicative.ofAdd (k : ℤ)
    rw [map_pow]
    have h1 : u.ordHom u.uniformizer = Multiplicative.ofAdd (1 : ℤ) := by
      change Multiplicative.ofAdd (u.ord u.uniformizer) = Multiplicative.ofAdd (1 : ℤ)
      rw [u.ord_uniformizer]
    rw [h1, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  have hnorm_a : ‖(a : (Place.fin u).Completion)‖ = (u.step ^ k)⁻¹ := by
    rw [u.norm_eq a, hord_a, zpow_neg, zpow_natCast]
  have hind_eq :
      (Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k)).indicator
        (fun _ => (1 : ℂ)) =
        fun y => (Place.fin u).basic ((a : (Place.fin u).Completion) * y) := by
    funext y
    rw [Place.basic_eq_closedBall]
    simp only [Set.indicator_apply, Metric.mem_closedBall, dist_zero_right, norm_mul, hnorm_a]
    have hpos : 0 < u.step ^ k := pow_pos u.step_pos k
    have hiff : (u.step ^ k)⁻¹ * ‖y‖ ≤ 1 ↔ ‖y‖ ≤ u.step ^ k := by
      rw [inv_mul_le_iff₀ hpos, mul_one]
    by_cases hy : ‖y‖ ≤ u.step ^ k
    · rw [ite_eq_left hy, ite_eq_left (hiff.mpr hy)]
    · rw [ite_eq_right hy, ite_eq_right (mt hiff.mp hy)]
  change (Place.fin u).fourier
    ((Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k)).indicator
      (fun _ => (1 : ℂ))) x = _
  rw [hind_eq, (Place.fin u).fourier_dilate (Place.fin u).basic a x,
    Place.fourier_basic_fin]
  have hmc : ((Place.fin u).moduleCharacter a : ℝ) = ((u.asIdeal.absNorm : ℝ) ^ k)⁻¹ := by
    rw [Place.moduleCharacter_def, hnorm_a, Place.deg_fin, inv_pow, ← pow_mul, mul_comm k u.deg,
      pow_mul, u.step_pow_deg]
  rw [hmc, Complex.ofReal_inv, inv_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  simp only [Set.indicator_apply]
  split_ifs
  · ring
  · ring


/-- Normalized `n`-dimensional ball Fourier factor on `{y : ∀ j, ‖y j‖ ≤ u.step ^ k}`. -/
def normBallFourier {L : Type*} [Field L] [NumberField L] (u : FinPlace L) {n : ℕ}
    (ξ : Fin n → (Place.fin u).Completion) (k : ℕ) : ℂ :=
  if ∀ j : Fin n,
      ((u.uniformizer ^ k : (Place.fin u).Completionˣ) : (Place.fin u).Completion)⁻¹ * ξ j ∈
        (Place.fin u).dualBall then
    ((u.asIdeal.absNorm : ℂ) ^ (k * n))
  else 0

/-- Normalized `n`-dimensional shell Fourier factor on
`{y : (Finset.univ.fold max 0 fun j => localPoleOrder u (y j)) = k}`. -/
def normShellFourier {L : Type*} [Field L] [NumberField L] (u : FinPlace L) {n : ℕ}
    (ξ : Fin n → (Place.fin u).Completion) : ℕ → ℂ
  | 0 => normBallFourier u ξ 0
  | k + 1 => normBallFourier u ξ (k + 1) - normBallFourier u ξ k

/-- Shell `{y : Fin n → (Place.fin u).Completion | fold max 0 (localPoleOrder u (y ·)) = k}`. -/
def finPoleShell {L : Type*} [Field L] [NumberField L] (u : FinPlace L) (n k : ℕ) :
    Set (Fin n → (Place.fin u).Completion) :=
  {y | (Finset.univ.fold max 0 fun j : Fin n => localPoleOrder u (y j)) = k}

/-- Ball `{y : Fin n → (Place.fin u).Completion | ∀ j, ‖y j‖ ≤ u.step ^ k}`. -/
def finPoleBall {L : Type*} [Field L] [NumberField L] (u : FinPlace L) (n k : ℕ) :
    Set (Fin n → (Place.fin u).Completion) :=
  Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k)

lemma mem_finPoleBall_iff {L : Type*} [Field L] [NumberField L] (u : FinPlace L)
    {n k : ℕ} (y : Fin n → (Place.fin u).Completion) :
    y ∈ finPoleBall u n k ↔
      (Finset.univ.fold max 0 fun j : Fin n => localPoleOrder u (y j)) ≤ k := by
  rw [fold_localPoleOrder_le_iff]
  simp [finPoleBall, Metric.mem_closedBall, dist_zero_right]

lemma measurableSet_finPoleBall {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) (n k : ℕ) :
    MeasurableSet (finPoleBall u n k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_closedBall

lemma finPoleShell_zero_eq {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) (n : ℕ) :
    finPoleShell u n 0 = finPoleBall u n 0 := by
  ext y
  rw [mem_finPoleBall_iff]
  change (_ = 0) ↔ (_ ≤ 0)
  omega

lemma finPoleShell_succ_eq {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) (n k : ℕ) :
    finPoleShell u n (k + 1) = finPoleBall u n (k + 1) \ finPoleBall u n k := by
  ext y
  simp only [finPoleShell, Set.mem_sdiff, mem_finPoleBall_iff, Set.mem_ofPred]
  omega

lemma finPoleBall_subset_succ {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) (n k : ℕ) :
    finPoleBall u n k ⊆ finPoleBall u n (k + 1) := by
  intro y hy
  rw [mem_finPoleBall_iff] at hy ⊢
  exact hy.trans (Nat.le_succ k)

lemma measurableSet_finPoleShell {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) (n k : ℕ) :
    MeasurableSet (finPoleShell u n k) := by
  cases k with
  | zero =>
    rw [finPoleShell_zero_eq]
    exact measurableSet_finPoleBall u n 0
  | succ k =>
    rw [finPoleShell_succ_eq]
    exact (measurableSet_finPoleBall u n (k + 1)).diff (measurableSet_finPoleBall u n k)

private lemma integrable_closedBall_step_pow_psi_1d {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) (k : ℕ) (x : (Place.fin u).Completion) :
    Integrable
      (fun y : (Place.fin u).Completion =>
        (Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k)).indicator
          (fun _ => (1 : ℂ)) y * (Place.fin u).psi (-(x * y)))
      (Place.fin u).dx := by
  have hcomp : IsCompact (Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k)) :=
    ProperSpace.isCompact_closedBall 0 (u.step ^ k)
  have hind : Integrable
      ((Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k)).indicator
        (fun _ => (1 : ℂ))) (Place.fin u).dx :=
    (integrableOn_const hcomp.measure_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hcont_psi : Continuous (fun y : (Place.fin u).Completion => (Place.fin u).psi (-(x * y))) :=
    (Place.fin u).continuous_psi.comp ((continuous_const.mul continuous_id).neg)
  refine hind.mono (hind.1.mul hcont_psi.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Place.norm_psi, mul_one]

lemma integrable_finPoleBall_psi {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) {n : ℕ} (k : ℕ) (ξ : Fin n → (Place.fin u).Completion) :
    Integrable
      (fun y : Fin n → (Place.fin u).Completion =>
        (finPoleBall u n k).indicator (fun _ => (1 : ℂ)) y *
          ∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j)))
      (Measure.pi fun _ : Fin n => (Place.fin u).dx) := by
  have hprod :
      (fun y : Fin n → (Place.fin u).Completion =>
        (finPoleBall u n k).indicator (fun _ => (1 : ℂ)) y *
          ∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j))) =
      fun y : Fin n → (Place.fin u).Completion =>
        ∏ j : Fin n,
          ((Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k)).indicator
            (fun _ => (1 : ℂ)) (y j) * (Place.fin u).psi (-(ξ j * y j))) := by
    funext y
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hy : y ∈ finPoleBall u n k
    · rw [Set.indicator_of_mem hy]
      symm
      exact Finset.prod_eq_one fun j _ => Set.indicator_of_mem (hy j trivial) _
    · rw [Set.indicator_of_notMem hy]
      have hex : ∃ j₀ : Fin n,
          y j₀ ∉ Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k) := by
        by_contra hall
        push Not at hall
        exact hy fun j _ => hall j
      obtain ⟨j₀, hj₀⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)
  rw [hprod]
  exact Integrable.fintype_prod_dep fun j => integrable_closedBall_step_pow_psi_1d u k (ξ j)

lemma integral_finPoleBall_psi {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) {n : ℕ} (k : ℕ) (ξ : Fin n → (Place.fin u).Completion) :
    (∫ y : Fin n → (Place.fin u).Completion,
      (finPoleBall u n k).indicator (fun _ => (1 : ℂ)) y *
        (∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j)))
      ∂(Measure.pi fun _ : Fin n => (Place.fin u).dx)) =
      (((Place.fin u).dx.real (Metric.closedBall 0 1) : ℂ) ^ n) * normBallFourier u ξ k := by
  have hprod :
      (fun y : Fin n → (Place.fin u).Completion =>
        (finPoleBall u n k).indicator (fun _ => (1 : ℂ)) y *
          ∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j))) =
      fun y : Fin n → (Place.fin u).Completion =>
        ∏ j : Fin n,
          ((Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k)).indicator
            (fun _ => (1 : ℂ)) (y j) * (Place.fin u).psi (-(ξ j * y j))) := by
    funext y
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hy : y ∈ finPoleBall u n k
    · rw [Set.indicator_of_mem hy]
      symm
      exact Finset.prod_eq_one fun j _ => Set.indicator_of_mem (hy j trivial) _
    · rw [Set.indicator_of_notMem hy]
      have hex : ∃ j₀ : Fin n,
          y j₀ ∉ Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k) := by
        by_contra hall
        push Not at hall
        exact hy fun j _ => hall j
      obtain ⟨j₀, hj₀⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)
  rw [hprod, (integral_fintype_prod_eq_prod fun (j : Fin n) (t : (Place.fin u).Completion) =>
      (Metric.closedBall (0 : (Place.fin u).Completion) (u.step ^ k)).indicator
        (fun _ => (1 : ℂ)) t * (Place.fin u).psi (-(ξ j * t)))]
  simp_rw [integral_closedBall_step_pow_psi_1d]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  congr 1
  unfold normBallFourier
  by_cases hall : ∀ j : Fin n,
      ((u.uniformizer ^ k : (Place.fin u).Completionˣ) : (Place.fin u).Completion)⁻¹ * ξ j ∈
        (Place.fin u).dualBall
  · rw [ite_eq_left hall]
    calc
      (∏ j : Fin n,
          if ((u.uniformizer ^ k : (Place.fin u).Completionˣ) : (Place.fin u).Completion)⁻¹ *
              ξ j ∈ (Place.fin u).dualBall then
            (u.asIdeal.absNorm : ℂ) ^ k
          else 0)
          = ∏ _j : Fin n, ((u.asIdeal.absNorm : ℂ) ^ k) := by
            refine Finset.prod_congr rfl fun j _ => ite_eq_left (hall j)
      _ = (u.asIdeal.absNorm : ℂ) ^ (k * n) := by
            rw [Finset.prod_const, Finset.card_fin, ← pow_mul]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

lemma integrable_finPoleShell_psi {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) {n : ℕ} (k : ℕ) (ξ : Fin n → (Place.fin u).Completion) :
    Integrable
      (fun y : Fin n → (Place.fin u).Completion =>
        (finPoleShell u n k).indicator (fun _ => (1 : ℂ)) y *
          ∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j)))
      (Measure.pi fun _ : Fin n => (Place.fin u).dx) := by
  cases k with
  | zero =>
    rw [finPoleShell_zero_eq]
    exact integrable_finPoleBall_psi u 0 ξ
  | succ k =>
    have hdiff :
        (fun y : Fin n → (Place.fin u).Completion =>
          (finPoleShell u n (k + 1)).indicator (fun _ => (1 : ℂ)) y *
            ∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j))) =
        fun y =>
          (finPoleBall u n (k + 1)).indicator (fun _ => (1 : ℂ)) y *
            (∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j))) -
          (finPoleBall u n k).indicator (fun _ => (1 : ℂ)) y *
            (∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j))) := by
      funext y
      rw [finPoleShell_succ_eq, ← sub_mul]
      congr 1
      by_cases hy1 : y ∈ finPoleBall u n (k + 1)
      · by_cases hy0 : y ∈ finPoleBall u n k <;> simp [hy1, hy0]
      · have hy0 : y ∉ finPoleBall u n k := fun h => hy1 (finPoleBall_subset_succ u n k h)
        simp [hy1, hy0]
    rw [hdiff]
    exact (integrable_finPoleBall_psi u (k + 1) ξ).sub (integrable_finPoleBall_psi u k ξ)

lemma integral_finPoleShell_psi {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) {n : ℕ} (k : ℕ) (ξ : Fin n → (Place.fin u).Completion) :
    (∫ y : Fin n → (Place.fin u).Completion,
      (finPoleShell u n k).indicator (fun _ => (1 : ℂ)) y *
        (∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j)))
      ∂(Measure.pi fun _ : Fin n => (Place.fin u).dx)) =
      (((Place.fin u).dx.real (Metric.closedBall 0 1) : ℂ) ^ n) * normShellFourier u ξ k := by
  cases k with
  | zero =>
    rw [finPoleShell_zero_eq, normShellFourier]
    exact integral_finPoleBall_psi u 0 ξ
  | succ k =>
    have hdiff :
        (fun y : Fin n → (Place.fin u).Completion =>
          (finPoleShell u n (k + 1)).indicator (fun _ => (1 : ℂ)) y *
            ∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j))) =
        fun y =>
          (finPoleBall u n (k + 1)).indicator (fun _ => (1 : ℂ)) y *
            (∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j))) -
          (finPoleBall u n k).indicator (fun _ => (1 : ℂ)) y *
            (∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j))) := by
      funext y
      rw [finPoleShell_succ_eq, ← sub_mul]
      congr 1
      by_cases hy1 : y ∈ finPoleBall u n (k + 1)
      · by_cases hy0 : y ∈ finPoleBall u n k <;> simp [hy1, hy0]
      · have hy0 : y ∉ finPoleBall u n k := fun h => hy1 (finPoleBall_subset_succ u n k h)
        simp [hy1, hy0]
    rw [hdiff, integral_sub (integrable_finPoleBall_psi u (k + 1) ξ)
      (integrable_finPoleBall_psi u k ξ),
      integral_finPoleBall_psi u (k + 1) ξ, integral_finPoleBall_psi u k ξ,
      normShellFourier, mul_sub]

lemma normShellFourier_zero_freq_zero {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) (n : ℕ) :
    normShellFourier u (0 : Fin n → (Place.fin u).Completion) 0 = 1 := by
  change normBallFourier u (0 : Fin n → (Place.fin u).Completion) 0 = 1
  unfold normBallFourier
  have hall : ∀ j : Fin n,
      ((u.uniformizer ^ 0 : (Place.fin u).Completionˣ) : (Place.fin u).Completion)⁻¹ *
        (0 : Fin n → (Place.fin u).Completion) j ∈ (Place.fin u).dualBall := by
    intro j
    simp only [Pi.zero_apply, mul_zero]
    exact Place.closedBall_subset_dualBall u (Metric.mem_closedBall_self zero_le_one)
  rw [ite_eq_left hall, zero_mul, pow_zero]

lemma normShellFourier_zero_freq_succ {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) (n k : ℕ) :
    normShellFourier u (0 : Fin n → (Place.fin u).Completion) (k + 1) =
      ((u.asIdeal.absNorm : ℂ) ^ ((k + 1) * n)) - ((u.asIdeal.absNorm : ℂ) ^ (k * n)) := by
  change normBallFourier u (0 : Fin n → (Place.fin u).Completion) (k + 1) -
    normBallFourier u (0 : Fin n → (Place.fin u).Completion) k = _
  unfold normBallFourier
  have hall : ∀ (m : ℕ) (j : Fin n),
      ((u.uniformizer ^ m : (Place.fin u).Completionˣ) : (Place.fin u).Completion)⁻¹ *
        (0 : Fin n → (Place.fin u).Completion) j ∈ (Place.fin u).dualBall := by
    intro m j
    simp only [Pi.zero_apply, mul_zero]
    exact Place.closedBall_subset_dualBall u (Metric.mem_closedBall_self zero_le_one)
  rw [ite_eq_left (hall (k + 1)), ite_eq_left (hall k)]

private lemma measureReal_restrict_univ {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) :
    (μ.restrict s).real Set.univ = μ.real s := by
  simp [measureReal_def]

lemma measureReal_finPoleShell_le {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) (n k : ℕ) :
    (Measure.pi fun _ : Fin n => (Place.fin u).dx).real (finPoleShell u n k) ≤
      ((Place.fin u).dx.real (Metric.closedBall 0 1)) ^ n *
        ((u.asIdeal.absNorm : ℝ) ^ (k * n)) := by
  have hint := integral_finPoleShell_psi u k (0 : Fin n → (Place.fin u).Completion)
  have hpsi1 :
      (fun y : Fin n → (Place.fin u).Completion =>
        (finPoleShell u n k).indicator (fun _ => (1 : ℂ)) y *
          ∏ j : Fin n, (Place.fin u).psi (-((0 : Fin n → _) j * y j))) =
      (finPoleShell u n k).indicator (fun _ => (1 : ℂ)) := by
    funext y
    have hp : (∏ j : Fin n, (Place.fin u).psi (-((0 : Fin n → _) j * y j))) = 1 :=
      Finset.prod_eq_one fun j _ => by simp
    rw [hp, mul_one]
  rw [hpsi1, integral_indicator (measurableSet_finPoleShell u n k), integral_const,
    Complex.real_smul, mul_one, measureReal_restrict_univ] at hint
  cases k with
  | zero =>
    rw [normShellFourier_zero_freq_zero, mul_one] at hint
    have hre := congrArg Complex.re hint
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
    rw [zero_mul, pow_zero, mul_one]
    exact hre.le
  | succ k =>
    rw [normShellFourier_zero_freq_succ] at hint
    have hre := congrArg Complex.re hint
    have hcast :
        (((Place.fin u).dx.real (Metric.closedBall 0 1) : ℂ) ^ n *
          (((u.asIdeal.absNorm : ℂ) ^ ((k + 1) * n)) - ((u.asIdeal.absNorm : ℂ) ^ (k * n)))).re =
        ((Place.fin u).dx.real (Metric.closedBall 0 1)) ^ n *
          (((u.asIdeal.absNorm : ℝ) ^ ((k + 1) * n)) - ((u.asIdeal.absNorm : ℝ) ^ (k * n))) := by
      have h1 : (((u.asIdeal.absNorm : ℂ) ^ ((k + 1) * n)) -
          ((u.asIdeal.absNorm : ℂ) ^ (k * n))) =
        ((((u.asIdeal.absNorm : ℝ) ^ ((k + 1) * n)) -
          ((u.asIdeal.absNorm : ℝ) ^ (k * n)) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [h1, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Complex.ofReal_re, hcast] at hre
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg measureReal_nonneg n)
    have hnn : (0 : ℝ) ≤ ((u.asIdeal.absNorm : ℝ) ^ (k * n)) := by positivity
    linarith

lemma dx_real_closedBall_one_pos {L : Type*} [Field L] [NumberField L] (u : FinPlace L) :
    0 < (Place.fin u).dx.real (Metric.closedBall 0 1) := by
  have hball_pos : 0 < (Place.fin u).dx (Metric.ball 0 1) :=
    Metric.isOpen_ball.measure_pos (Place.fin u).dx ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hmeas_pos : 0 < (Place.fin u).dx (Metric.closedBall 0 1) :=
    lt_of_lt_of_le hball_pos (measure_mono Metric.ball_subset_closedBall)
  have hcomp : IsCompact (Metric.closedBall (0 : (Place.fin u).Completion) 1) :=
    ProperSpace.isCompact_closedBall 0 1
  exact ENNReal.toReal_pos hmeas_pos.ne' hcomp.measure_lt_top.ne

lemma norm_normShellFourier_le {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) {n : ℕ} (ξ : Fin n → (Place.fin u).Completion) (k : ℕ) :
    ‖normShellFourier u ξ k‖ ≤ (u.asIdeal.absNorm : ℝ) ^ (k * n) := by
  have hint := integral_finPoleShell_psi u k ξ
  have hvol_pos : 0 < ((Place.fin u).dx.real (Metric.closedBall 0 1)) ^ n :=
    pow_pos (dx_real_closedBall_one_pos u) n
  have hbound :
      ‖∫ y : Fin n → (Place.fin u).Completion,
        (finPoleShell u n k).indicator (fun _ => (1 : ℂ)) y *
          (∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j)))
        ∂(Measure.pi fun _ : Fin n => (Place.fin u).dx)‖ ≤
      (Measure.pi fun _ : Fin n => (Place.fin u).dx).real (finPoleShell u n k) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hnorm_eq :
        (fun y : Fin n → (Place.fin u).Completion =>
          ‖(finPoleShell u n k).indicator (fun _ => (1 : ℂ)) y *
            (∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j)))‖) =
        (finPoleShell u n k).indicator (fun _ => (1 : ℝ)) := by
      funext y
      rw [norm_mul]
      have hp : ‖∏ j : Fin n, (Place.fin u).psi (-(ξ j * y j))‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun j _ => Place.norm_psi _ _
      rw [hp, mul_one]
      by_cases hy : y ∈ finPoleShell u n k <;> simp [hy]
    rw [hnorm_eq, integral_indicator (measurableSet_finPoleShell u n k), integral_const,
      smul_eq_mul, mul_one, measureReal_restrict_univ]
  rw [hint, norm_mul, ← Complex.ofReal_pow, Complex.norm_of_nonneg hvol_pos.le] at hbound
  exact le_of_mul_le_mul_left (hbound.trans (measureReal_finPoleShell_le u n k)) hvol_pos

/-- Exact cancellation of `normShellFourier u ξ k` when `(Place.fin u).dualBall = closedBall 0 1`,
`ξ ∈ dualBall^n`, and at least one coordinate `ξ j₀` is a `u`-adic unit (`‖ξ j₀‖ = 1`):
`k = 0 ↦ 1`, `k = 1 ↦ -1`, and `k ≥ 2 ↦ 0` (losing the `q_u^n` volume factor at `k = 1` and
vanishing identically for all higher shells `k ≥ 2`). -/
lemma normShellFourier_of_dualBall_unit {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) {n : ℕ} (ξ : Fin n → (Place.fin u).Completion)
    (hdual : (Place.fin u).dualBall = Metric.closedBall 0 1)
    (hξ_in : ∀ j : Fin n, ξ j ∈ (Place.fin u).dualBall)
    (hunit : ∃ j₀ : Fin n, ‖ξ j₀‖ = 1) :
    normShellFourier u ξ 0 = 1 ∧
      normShellFourier u ξ 1 = -1 ∧
      ∀ k : ℕ, normShellFourier u ξ (k + 2) = 0 := by
  have hball0 : normBallFourier u ξ 0 = 1 := by
    unfold normBallFourier
    have hall0 : ∀ j : Fin n,
        ((u.uniformizer ^ 0 : (Place.fin u).Completionˣ) : (Place.fin u).Completion)⁻¹ * ξ j ∈
          (Place.fin u).dualBall := by
      intro j
      simpa using hξ_in j
    rw [ite_eq_left hall0, zero_mul, pow_zero]
  have hball_pos : ∀ m : ℕ, 1 ≤ m → normBallFourier u ξ m = 0 := by
    intro m hm
    unfold normBallFourier
    refine ite_eq_right fun hall => ?_
    obtain ⟨j₀, hj₀⟩ := hunit
    have hmem := hall j₀
    rw [hdual, Metric.mem_closedBall, dist_zero_right, norm_mul, norm_inv] at hmem
    have hord_m : u.ord (u.uniformizer ^ m) = (m : ℤ) := by
      change u.ordHom (u.uniformizer ^ m) = Multiplicative.ofAdd (m : ℤ)
      rw [map_pow]
      have h1 : u.ordHom u.uniformizer = Multiplicative.ofAdd (1 : ℤ) := by
        change Multiplicative.ofAdd (u.ord u.uniformizer) = Multiplicative.ofAdd (1 : ℤ)
        rw [u.ord_uniformizer]
      rw [h1, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    have hnorm_u : ‖((u.uniformizer ^ m : (Place.fin u).Completionˣ) :
        (Place.fin u).Completion)‖ = (u.step ^ m)⁻¹ := by
      rw [u.norm_eq _, hord_m, zpow_neg, zpow_natCast]
    rw [hnorm_u, inv_inv, hj₀, mul_one] at hmem
    have hgt1 : 1 < u.step ^ m := one_lt_pow₀ u.one_lt_step (by omega)
    linarith
  refine ⟨hball0, ?_, fun k => ?_⟩
  · change normBallFourier u ξ 1 - normBallFourier u ξ 0 = -1
    rw [hball_pos 1 le_rfl, hball0, zero_sub]
  · change normBallFourier u ξ (k + 2) - normBallFourier u ξ (k + 1) = 0
    rw [hball_pos (k + 2) (by omega), hball_pos (k + 1) (by omega), sub_zero]

/-! ### Abstract Multi-Place Shell Engine (Isolated from `BoundaryRayOrbit` Unfolding) -/

private lemma integrable_tsum_of_summable_integral_norm
    {ι α : Type*} [Countable ι] [MeasurableSpace α] {μ : Measure α}
    {F : ι → α → ℂ} (hF_int : ∀ i : ι, Integrable (F i) μ)
    (hF_sum : Summable fun i : ι => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i : ι, F i a) μ := by
  refine ⟨AEStronglyMeasurable.tsum fun i => (hF_int i).1, ?_⟩
  change (∫⁻ a, ‖∑' i : ι, F i a‖ₑ ∂μ) < ⊤
  have hle_pt : ∀ a : α, ‖∑' i : ι, F i a‖ₑ ≤ ∑' i : ι, ‖F i a‖ₑ := by
    intro a
    by_cases hsum_a : Summable fun i : ι => ‖F i a‖
    · have h1 : ‖∑' i : ι, F i a‖ ≤ ∑' i : ι, ‖F i a‖ := norm_tsum_le_tsum_norm hsum_a
      calc
        ‖∑' i : ι, F i a‖ₑ = ENNReal.ofReal ‖∑' i : ι, F i a‖ := by
          rw [enorm_eq_nnnorm, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
        _ ≤ ENNReal.ofReal (∑' i : ι, ‖F i a‖) := ENNReal.ofReal_le_ofReal h1
        _ = ∑' i : ι, ENNReal.ofReal ‖F i a‖ :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum_a
        _ = ∑' i : ι, ‖F i a‖ₑ := by
          refine tsum_congr fun i => ?_
          rw [enorm_eq_nnnorm, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
    · have htop : (∑' i : ι, ‖F i a‖ₑ) = ⊤ := by
        by_contra hne_top
        apply hsum_a
        have hnn_sum : Summable fun i : ι => ‖F i a‖₊ :=
          ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [enorm_eq_nnnorm] using hne_top)
        exact NNReal.summable_coe.mpr hnn_sum
      rw [htop]
      exact le_top
  calc
    (∫⁻ a, ‖∑' i : ι, F i a‖ₑ ∂μ)
        ≤ ∫⁻ a, ∑' i : ι, ‖F i a‖ₑ ∂μ := lintegral_mono hle_pt
    _ = ∑' i : ι, ∫⁻ a, ‖F i a‖ₑ ∂μ :=
        lintegral_tsum fun i => (hF_int i).1.enorm
    _ < ⊤ := by
        have heq : ∀ i : ι, ∫⁻ a, ‖F i a‖ₑ ∂μ = ↑‖∫ a, ‖F i a‖ ∂μ‖₊ := by
          intro i
          simp_rw [enorm_eq_nnnorm]
          rw [lintegral_coe_eq_integral _ (hF_int i).norm]
          have hnn : 0 ≤ ∫ a, ‖F i a‖ ∂μ := integral_nonneg fun a => norm_nonneg (F i a)
          have hnorm_eq : ∫ a, (‖F i a‖₊ : ℝ) ∂μ = ‖∫ a, ‖F i a‖ ∂μ‖ := by
            simp_rw [coe_nnnorm]
            exact (Real.norm_of_nonneg hnn).symm
          rw [hnorm_eq, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
        simp_rw [heq]
        exact lt_top_iff_ne_top.mpr
          (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hF_sum.abs))

private lemma hasSum_fin_geometric :
    ∀ (m : ℕ) (r : Fin m → ℝ), (∀ i, 0 ≤ r i) → (∀ i, r i < 1) →
      HasSum (fun f : Fin m → ℕ => ∏ i : Fin m, (r i) ^ (f i))
        (∏ i : Fin m, (1 - r i)⁻¹) := by
  intro m
  induction m with
  | zero =>
    intro r _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have h := hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℝ))
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h
  | succ m ih =>
    intro r hr0 hr1
    rw [Fin.prod_univ_succ]
    let f₁ : ℕ → ℝ := fun k => (r 0) ^ k
    let f₂ : (Fin m → ℕ) → ℝ := fun g => ∏ i : Fin m, (r i.succ) ^ (g i)
    have h0 : HasSum f₁ ((1 - r 0)⁻¹) := hasSum_geometric_of_lt_one (hr0 0) (hr1 0)
    have htail : HasSum f₂ (∏ i : Fin m, (1 - r i.succ)⁻¹) :=
      ih (fun i => r i.succ) (fun i => hr0 i.succ) (fun i => hr1 i.succ)
    have hsum_prod : Summable (fun p : ℕ × (Fin m → ℕ) => f₁ p.1 * f₂ p.2) :=
      Summable.mul_of_nonneg (f := f₁) (g := f₂) h0.summable htail.summable
        (fun _ => pow_nonneg (hr0 0) _)
        (fun _ => Finset.prod_nonneg fun i _ => pow_nonneg (hr0 i.succ) _)
    have hmul : HasSum (fun p : ℕ × (Fin m → ℕ) => f₁ p.1 * f₂ p.2)
        ((1 - r 0)⁻¹ * ∏ i : Fin m, (1 - r i.succ)⁻¹) :=
      HasSum.mul (f := f₁) (g := f₂) h0 htail hsum_prod
    let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
      Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℕ) 0
    rw [← e.hasSum_iff]
    refine hmul.congr_fun fun ⟨k, g⟩ => ?_
    dsimp only [Function.comp_apply, e]
    symm
    have ha0 : Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℕ) 0 (k, g) 0 = k :=
      Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) => ℕ) 0 k g
    have has : ∀ i : Fin m,
        Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℕ) 0 (k, g) i.succ = g i :=
      fun i => Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℕ) 0 k g i
    rw [Fin.prod_univ_succ, ha0]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [has i]

lemma hasSum_fintype_geometric {Ι : Type*} [Fintype Ι]
    (r : Ι → ℝ) (hr0 : ∀ i : Ι, 0 ≤ r i) (hr1 : ∀ i : Ι, r i < 1) :
    HasSum (fun f : Ι → ℕ => ∏ i : Ι, (r i) ^ (f i))
      (∏ i : Ι, (1 - r i)⁻¹) := by
  let e : Ι ≃ Fin (Fintype.card Ι) := Fintype.equivFin Ι
  have hfin := hasSum_fin_geometric (Fintype.card Ι) (r ∘ e.symm)
    (fun i => hr0 (e.symm i)) (fun i => hr1 (e.symm i))
  have hprod_eq : (∏ i : Fin (Fintype.card Ι), (1 - (r ∘ e.symm) i)⁻¹) =
      ∏ i : Ι, (1 - r i)⁻¹ :=
    e.symm.prod_comp (fun i => (1 - r i)⁻¹)
  rw [hprod_eq] at hfin
  let ef : (Ι → ℕ) ≃ (Fin (Fintype.card Ι) → ℕ) := Equiv.piCongrLeft' (fun _ => ℕ) e
  refine (ef.hasSum_iff.mpr hfin).congr_fun fun f => ?_
  symm
  exact e.symm.prod_comp (fun i => (r i) ^ (f i))

private lemma cexp_neg_mul_log_nat {q : ℕ} (hq : 0 < q) (c : ℝ) (s : ℂ) :
    Complex.exp (-((c * Real.log (q : ℝ) : ℝ) : ℂ) * s) =
      (q : ℂ) ^ (-((c : ℂ) * s)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hq.ne')]
  have hlog : Complex.log (q : ℂ) = ((Real.log (q : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hq_pos.le]
  rw [hlog]
  congr 1
  push_cast
  ring

private lemma norm_nat_cpow_neg_mul {q : ℕ} (hq : 0 < q) (c : ℝ) (s : ℂ) :
    ‖(q : ℂ) ^ (-((c : ℂ) * s))‖ = (q : ℝ) ^ (-(c * s.re)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
  congr 1
  simp [Complex.mul_re]

private lemma abstractMultiShell_integrable_and_integral
    {Ι : Type*} [Fintype Ι]
    {L : Ι → Type*} [∀ p, Field (L p)] [∀ p, NumberField (L p)]
    (u : ∀ p : Ι, FinPlace (L p)) (n : Ι → ℕ) (lam_p : Ι → ℝ)
    (allowed : (Ι → ℕ) → ℝ) (hallowed : ∀ κ, ‖(allowed κ : ℂ)‖ ≤ 1)
    (ξ : ∀ p : Ι, Fin (n p) → (Place.fin (u p)).Completion)
    {s : ℂ} (hs : ∀ p : Ι, (n p : ℝ) < lam_p p * s.re) :
    let μ := Measure.pi fun p : Ι => Measure.pi fun _ : Fin (n p) => (Place.fin (u p)).dx
    let shellOf : (∀ p : Ι, Fin (n p) → (Place.fin (u p)).Completion) → (Ι → ℕ) :=
      fun y p => Finset.univ.fold max 0 fun j : Fin (n p) => localPoleOrder (u p) (y p j)
    let K_fn : (∀ p : Ι, Fin (n p) → (Place.fin (u p)).Completion) → ℂ := fun y =>
      (allowed (shellOf y) : ℂ) *
        ∏ p : Ι,
          (Complex.exp (-((lam_p p * localProjLogHeight (.fin (u p)) (y p) : ℝ) : ℂ) * s) *
            ∏ j : Fin (n p), (Place.fin (u p)).psi (-(ξ p j * y p j)))
    Integrable K_fn μ ∧
      (∫ y, K_fn y ∂μ) =
        ((∏ p : Ι, ((Place.fin (u p)).dx.real (Metric.closedBall 0 1)) ^ (n p) : ℝ) : ℂ) *
          ∑' κ : Ι → ℕ,
            (allowed κ : ℂ) *
              ∏ p : Ι,
                (normShellFourier (u p) (ξ p) (κ p) *
                  (((u p).asIdeal.absNorm : ℂ) ^ (-(((κ p : ℝ) * lam_p p : ℝ) : ℂ) * s))) := by
  intro μ shellOf K_fn
  let F_shell : (Ι → ℕ) → (∀ p : Ι, Fin (n p) → (Place.fin (u p)).Completion) → ℂ := fun κ y =>
    (allowed κ : ℂ) *
      ((∏ p : Ι, (((u p).asIdeal.absNorm : ℂ) ^ (-(((κ p : ℝ) * lam_p p : ℝ) : ℂ) * s))) *
        (∏ p : Ι,
          ((finPoleShell (u p) (n p) (κ p)).indicator (fun _ => (1 : ℂ)) (y p) *
            ∏ j : Fin (n p), (Place.fin (u p)).psi (-(ξ p j * y p j)))))
  have hsum_pt : ∀ y, (∑' κ : Ι → ℕ, F_shell κ y) = K_fn y := by
    intro y
    rw [tsum_eq_single (shellOf y)]
    · dsimp only [F_shell, K_fn]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hmem : y p ∈ finPoleShell (u p) (n p) (shellOf y p) := rfl
      rw [Set.indicator_of_mem hmem, one_mul]
      congr 1
      have hlog := localProjLogHeight_fin_of_fold_eq (u p) (y p) (k := shellOf y p) rfl
      have hq_pos : 0 < (u p).asIdeal.absNorm :=
        zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm (u p))
      rw [hlog, ← mul_assoc, mul_comm (lam_p p) (shellOf y p : ℝ),
        cexp_neg_mul_log_nat hq_pos, neg_mul]
    · intro κ hne
      have hex : ∃ p₀ : Ι, shellOf y p₀ ≠ κ p₀ := by
        by_contra hall
        push Not at hall
        exact hne (funext fun p => (hall p).symm)
      obtain ⟨p₀, hne_p⟩ := hex
      dsimp only [F_shell]
      have h0 :
          (∏ p : Ι,
            ((finPoleShell (u p) (n p) (κ p)).indicator (fun _ => (1 : ℂ)) (y p) *
              ∏ j : Fin (n p), (Place.fin (u p)).psi (-(ξ p j * y p j)))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
        have hnot : y p₀ ∉ finPoleShell (u p₀) (n p₀) (κ p₀) := hne_p
        rw [Set.indicator_of_notMem hnot, zero_mul]
      rw [h0, mul_zero, mul_zero]
  have hF_int : ∀ κ : Ι → ℕ, Integrable (F_shell κ) μ := by
    intro κ
    dsimp only [F_shell, μ]
    refine Integrable.const_mul ?_ _
    refine Integrable.const_mul ?_ _
    exact Integrable.fintype_prod_dep fun p => integrable_finPoleShell_psi (u p) (κ p) (ξ p)
  have hF_eval : ∀ κ : Ι → ℕ,
      (∫ y, F_shell κ y ∂μ) =
        ((∏ p : Ι, ((Place.fin (u p)).dx.real (Metric.closedBall 0 1)) ^ (n p) : ℝ) : ℂ) *
          ((allowed κ : ℂ) *
            ∏ p : Ι,
              (normShellFourier (u p) (ξ p) (κ p) *
                (((u p).asIdeal.absNorm : ℂ) ^ (-(((κ p : ℝ) * lam_p p : ℝ) : ℂ) * s)))) := by
    intro κ
    dsimp only [F_shell, μ]
    rw [integral_const_mul, integral_const_mul,
      (integral_fintype_prod_eq_prod fun (p : Ι) (z : Fin (n p) → (Place.fin (u p)).Completion) =>
        (finPoleShell (u p) (n p) (κ p)).indicator (fun _ => (1 : ℂ)) z *
          ∏ j : Fin (n p), (Place.fin (u p)).psi (-(ξ p j * z j)))]
    simp_rw [integral_finPoleShell_psi]
    push_cast
    simp_rw [Finset.prod_mul_distrib]
    ring
  let r : Ι → ℝ := fun p => ((u p).asIdeal.absNorm : ℝ) ^ ((n p : ℝ) - lam_p p * s.re)
  have hr0 : ∀ p, 0 ≤ r p := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr1 : ∀ p, r p < 1 := fun p =>
    Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (u p))
      (by linarith [hs p])
  have hF_norm_le : ∀ κ : Ι → ℕ,
      (∫ y, ‖F_shell κ y‖ ∂μ) ≤
        (∏ p : Ι, ((Place.fin (u p)).dx.real (Metric.closedBall 0 1)) ^ (n p)) *
          ∏ p : Ι, (r p) ^ (κ p) := by
    intro κ
    have hpt : ∀ y,
        ‖F_shell κ y‖ ≤
          (∏ p : Ι, (((u p).asIdeal.absNorm : ℝ) ^ (-((κ p : ℝ) * (lam_p p * s.re))))) *
          (∏ p : Ι, (finPoleShell (u p) (n p) (κ p)).indicator (fun _ => (1 : ℝ)) (y p)) := by
      intro y
      dsimp only [F_shell]
      rw [norm_mul, norm_mul]
      have h2 :
          ‖∏ p : Ι, (((u p).asIdeal.absNorm : ℂ) ^ (-(((κ p : ℝ) * lam_p p : ℝ) : ℂ) * s))‖ =
          ∏ p : Ι, (((u p).asIdeal.absNorm : ℝ) ^ (-((κ p : ℝ) * (lam_p p * s.re)))) := by
        rw [norm_prod]
        refine Finset.prod_congr rfl fun p _ => ?_
        have hq_pos : 0 < (u p).asIdeal.absNorm :=
          zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm (u p))
        rw [neg_mul, norm_nat_cpow_neg_mul hq_pos, mul_assoc]
      have h3 :
          ‖∏ p : Ι,
            ((finPoleShell (u p) (n p) (κ p)).indicator (fun _ => (1 : ℂ)) (y p) *
              ∏ j : Fin (n p), (Place.fin (u p)).psi (-(ξ p j * y p j)))‖ =
          ∏ p : Ι, (finPoleShell (u p) (n p) (κ p)).indicator (fun _ => (1 : ℝ)) (y p) := by
        rw [norm_prod]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [norm_mul, norm_prod]
        have hp1 : (∏ j : Fin (n p), ‖(Place.fin (u p)).psi (-(ξ p j * y p j))‖) = 1 :=
          Finset.prod_eq_one fun _ _ => Place.norm_psi _ _
        rw [hp1, mul_one]
        by_cases hy : y p ∈ finPoleShell (u p) (n p) (κ p) <;> simp [hy]
      rw [h2, h3]
      calc
        ‖(allowed κ : ℂ)‖ * _ ≤ 1 * _ := by
          refine mul_le_mul_of_nonneg_right (hallowed κ) ?_
          refine mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Finset.prod_nonneg fun p _ => ?_)
          by_cases hy : y p ∈ finPoleShell (u p) (n p) (κ p) <;> simp [hy]
        _ = _ := one_mul _
    have hdom_int : Integrable
        (fun y : ∀ p : Ι, Fin (n p) → (Place.fin (u p)).Completion =>
          (∏ p : Ι, (((u p).asIdeal.absNorm : ℝ) ^ (-((κ p : ℝ) * (lam_p p * s.re))))) *
          (∏ p : Ι, (finPoleShell (u p) (n p) (κ p)).indicator (fun _ => (1 : ℝ)) (y p))) μ := by
      dsimp only [μ]
      refine Integrable.const_mul ?_ _
      refine Integrable.fintype_prod_dep fun p => ?_
      have hfin_m : (Measure.pi fun _ : Fin (n p) => (Place.fin (u p)).dx)
          (finPoleShell (u p) (n p) (κ p)) < ⊤ := by
        cases hκ : κ p with
        | zero =>
          rw [finPoleShell_zero_eq, finPoleBall, Measure.pi_pi]
          exact ENNReal.prod_lt_top fun _ _ =>
            (ProperSpace.isCompact_closedBall 0 ((u p).step ^ 0)).measure_lt_top
        | succ k =>
          rw [finPoleShell_succ_eq]
          refine lt_of_le_of_lt (measure_mono Set.sdiff_subset) ?_
          rw [finPoleBall, Measure.pi_pi]
          exact ENNReal.prod_lt_top fun _ _ =>
            (ProperSpace.isCompact_closedBall 0 ((u p).step ^ (k + 1))).measure_lt_top
      exact (integrableOn_const hfin_m.ne).integrable_indicator
        (measurableSet_finPoleShell (u p) (n p) (κ p))
    refine (integral_mono (hF_int κ).norm hdom_int hpt).trans ?_
    dsimp only [μ]
    rw [integral_const_mul,
      (integral_fintype_prod_eq_prod fun (p : Ι) (z : Fin (n p) → (Place.fin (u p)).Completion) =>
        (finPoleShell (u p) (n p) (κ p)).indicator (fun _ => (1 : ℝ)) z)]
    have hind_eval : ∀ p : Ι,
        (∫ z : Fin (n p) → (Place.fin (u p)).Completion,
          (finPoleShell (u p) (n p) (κ p)).indicator (fun _ => (1 : ℝ)) z
          ∂(Measure.pi fun _ => (Place.fin (u p)).dx)) =
        (Measure.pi fun _ : Fin (n p) => (Place.fin (u p)).dx).real
          (finPoleShell (u p) (n p) (κ p)) := by
      intro p
      rw [integral_indicator (measurableSet_finPoleShell (u p) (n p) (κ p)),
        integral_const, smul_eq_mul, mul_one, measureReal_restrict_univ]
    simp_rw [hind_eval]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun p _ =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg) fun p _ => ?_
    have hsh := measureReal_finPoleShell_le (u p) (n p) (κ p)
    have hq_pos : (0 : ℝ) < ((u p).asIdeal.absNorm : ℝ) := by
      exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm (u p)))
    calc
      ((u p).asIdeal.absNorm : ℝ) ^ (-((κ p : ℝ) * (lam_p p * s.re))) *
          (Measure.pi fun _ : Fin (n p) => (Place.fin (u p)).dx).real
            (finPoleShell (u p) (n p) (κ p))
          ≤ ((u p).asIdeal.absNorm : ℝ) ^ (-((κ p : ℝ) * (lam_p p * s.re))) *
              (((Place.fin (u p)).dx.real (Metric.closedBall 0 1)) ^ (n p) *
                (((u p).asIdeal.absNorm : ℝ) ^ ((κ p) * (n p)))) :=
            mul_le_mul_of_nonneg_left hsh (Real.rpow_nonneg hq_pos.le _)
      _ = ((Place.fin (u p)).dx.real (Metric.closedBall 0 1)) ^ (n p) * (r p) ^ (κ p) := by
            dsimp only [r]
            rw [← Real.rpow_natCast ((u p).asIdeal.absNorm : ℝ) ((κ p) * (n p)),
              ← Real.rpow_natCast (((u p).asIdeal.absNorm : ℝ) ^ _) (κ p),
              ← Real.rpow_mul hq_pos.le, mul_left_comm, ← Real.rpow_add hq_pos]
            congr 2
            push_cast
            ring
  have hF_sum : Summable fun κ : Ι → ℕ => ∫ y, ‖F_shell κ y‖ ∂μ :=
    Summable.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
      hF_norm_le
      ((hasSum_fintype_geometric r hr0 hr1).summable.mul_left _)
  have hint_tot : Integrable K_fn μ := by
    have hfun : (fun y => ∑' κ : Ι → ℕ, F_shell κ y) = K_fn := funext hsum_pt
    rw [← hfun]
    exact integrable_tsum_of_summable_integral_norm hF_int hF_sum
  refine ⟨hint_tot, ?_⟩
  have hfun : K_fn = fun y => ∑' κ : Ι → ℕ, F_shell κ y := (funext hsum_pt).symm
  rw [hfun, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  simp_rw [hF_eval]
  rw [tsum_mul_left]

private lemma abstractMultiShell_differentiableOn_and_norm_le
    {Ι : Type*} [Fintype Ι]
    {L : Ι → Type*} [∀ p, Field (L p)] [∀ p, NumberField (L p)]
    (u : ∀ p : Ι, FinPlace (L p)) (n : Ι → ℕ) (lam_p : Ι → ℝ)
    (allowed : (Ι → ℕ) → ℝ) (hallowed : ∀ κ, ‖(allowed κ : ℂ)‖ ≤ 1)
    (ξ : ∀ p : Ι, Fin (n p) → (Place.fin (u p)).Completion)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    let U_fn : ℂ → ℂ := fun s =>
      ∑' κ : Ι → ℕ,
        (allowed κ : ℂ) *
          ∏ p : Ι,
            (normShellFourier (u p) (ξ p) (κ p) *
              (((u p).asIdeal.absNorm : ℂ) ^ (-(((κ p : ℝ) * lam_p p : ℝ) : ℂ) * s)))
    DifferentiableOn ℂ U_fn {s : ℂ | ∀ p : Ι, (n p : ℝ) + δ₀ < lam_p p * s.re} ∧
      ∀ {s : ℂ}, (∀ p : Ι, (n p : ℝ) + δ₀ ≤ lam_p p * s.re) →
        ‖U_fn s‖ ≤ ((1 - (2 : ℝ) ^ (-δ₀))⁻¹) ^ (Fintype.card Ι) := by
  intro U_fn
  let r : Ι → ℝ := fun p => ((u p).asIdeal.absNorm : ℝ) ^ (-δ₀)
  have hr0 : ∀ p, 0 ≤ r p := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr1 : ∀ p, r p < 1 := fun p =>
    Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (u p)) (by linarith)
  have hgeom := hasSum_fintype_geometric r hr0 hr1
  have hterm_le : ∀ (κ : Ι → ℕ) {s : ℂ},
      (∀ p : Ι, (n p : ℝ) + δ₀ ≤ lam_p p * s.re) →
        ‖(allowed κ : ℂ) *
          ∏ p : Ι,
            (normShellFourier (u p) (ξ p) (κ p) *
              (((u p).asIdeal.absNorm : ℂ) ^ (-(((κ p : ℝ) * lam_p p : ℝ) : ℂ) * s)))‖ ≤
        ∏ p : Ι, (r p) ^ (κ p) := by
    intro κ s hs
    rw [norm_mul, norm_prod]
    calc
      ‖(allowed κ : ℂ)‖ *
          (∏ p : Ι, ‖normShellFourier (u p) (ξ p) (κ p) *
            (((u p).asIdeal.absNorm : ℂ) ^ (-(((κ p : ℝ) * lam_p p : ℝ) : ℂ) * s))‖)
          ≤ 1 * ∏ p : Ι, (r p) ^ (κ p) := by
            refine mul_le_mul (hallowed κ) ?_
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
            rw [norm_mul]
            have hsh := norm_normShellFourier_le (u p) (ξ p) (κ p)
            have hq_pos_nat : 0 < (u p).asIdeal.absNorm :=
              zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm (u p))
            have hq1 : 1 < ((u p).asIdeal.absNorm : ℝ) := by
              exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (u p)
            rw [neg_mul, norm_nat_cpow_neg_mul hq_pos_nat]
            calc
              ‖normShellFourier (u p) (ξ p) (κ p)‖ *
                  ((u p).asIdeal.absNorm : ℝ) ^ (-((κ p : ℝ) * lam_p p * s.re))
                  ≤ (((u p).asIdeal.absNorm : ℝ) ^ ((κ p) * (n p))) *
                      ((u p).asIdeal.absNorm : ℝ) ^ (-((κ p : ℝ) * lam_p p * s.re)) :=
                    mul_le_mul_of_nonneg_right hsh (Real.rpow_nonneg (by linarith) _)
              _ = ((u p).asIdeal.absNorm : ℝ) ^
                    ((κ p : ℝ) * ((n p : ℝ) - lam_p p * s.re)) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith : (0 : ℝ) < _)]
                    congr 1; push_cast; ring
              _ ≤ ((u p).asIdeal.absNorm : ℝ) ^ ((κ p : ℝ) * (-δ₀)) := by
                    refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
                    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                    linarith [hs p]
              _ = (r p) ^ (κ p) := by
                    dsimp only [r]
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ _), mul_comm]
      _ = _ := one_mul _
  refine ⟨?_, fun {s} hs => ?_⟩
  · let U : Set ℂ := {s : ℂ | ∀ p : Ι, (n p : ℝ) + δ₀ < lam_p p * s.re}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ p : Ι, {s : ℂ | (n p : ℝ) + δ₀ < lam_p p * s.re} := by
        ext s; simp [U]
      rw [heq]
      exact isOpen_iInter_of_finite fun p =>
        isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
    refine Complex.differentiableOn_tsum_of_summable_norm hgeom.summable
      (fun κ => ?_) hU_open (fun κ s hs => hterm_le κ fun p => (hs p).le)
    refine Differentiable.differentiableOn ?_
    refine Differentiable.const_mul ?_ _
    refine fun s => DifferentiableAt.fun_finsetProd fun p _ => ?_
    refine DifferentiableAt.const_mul ?_ _
    have hq_ne : ((u p).asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm (u p))).ne'
    have hfun : (fun s : ℂ =>
        ((u p).asIdeal.absNorm : ℂ) ^ (-(((κ p : ℝ) * lam_p p : ℝ) : ℂ) * s)) =
        fun s : ℂ =>
          Complex.exp (Complex.log ((u p).asIdeal.absNorm : ℂ) *
            (-(((κ p : ℝ) * lam_p p : ℝ) : ℂ) * s)) := by
      funext s
      exact Complex.cpow_def_of_ne_zero hq_ne _
    rw [hfun]
    exact (((differentiable_id.const_mul _).const_mul _).cexp) s
  · have hnorm_sum : Summable fun κ : Ι → ℕ =>
        ‖(allowed κ : ℂ) *
          ∏ p : Ι,
            (normShellFourier (u p) (ξ p) (κ p) *
              (((u p).asIdeal.absNorm : ℂ) ^ (-(((κ p : ℝ) * lam_p p : ℝ) : ℂ) * s)))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun κ => hterm_le κ hs) hgeom.summable
    have htsum_le : ‖U_fn s‖ ≤ ∏ p : Ι, (1 - r p)⁻¹ :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans
        ((Summable.tsum_le_tsum (fun κ => hterm_le κ hs) hnorm_sum hgeom.summable).trans
          hgeom.tsum_eq.le)
    refine htsum_le.trans ?_
    have h2_lt : (2 : ℝ) ^ (-δ₀) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    calc
      (∏ p : Ι, (1 - r p)⁻¹)
          ≤ ∏ _p : Ι, (1 - (2 : ℝ) ^ (-δ₀))⁻¹ := by
            refine Finset.prod_le_prod₀ (fun p _ => inv_nonneg.mpr (sub_nonneg.mpr (hr1 p).le))
              fun p _ => inv_anti₀ (sub_pos.mpr h2_lt) (sub_le_sub_left ?_ 1)
            dsimp only [r]
            have hq2 : (2 : ℝ) ≤ ((u p).asIdeal.absNorm : ℝ) := by
              exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm (u p) :
                2 ≤ (u p).asIdeal.absNorm)
            exact Real.rpow_le_rpow_of_nonpos (by norm_num) hq2 (by linarith)
      _ = ((1 - (2 : ℝ) ^ (-δ₀))⁻¹) ^ (Fintype.card Ι) := by
            rw [Finset.prod_const, Finset.card_univ]

/-! ### Instantiation on `FinFiberIdx V v` at Each Finite Place `v : FinPlace F` -/

/-- Finite index type `Σ θ : BoundaryRayOrbit V, {u | v in E_θ}` of places above `v : FinPlace F`. -/
abbrev FinFiberIdx {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (v : FinPlace F) : Type _ :=
  Σ θ : BoundaryRayOrbit V, ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v})

/-- Fiber space `∏_{p : FinFiberIdx V v} (E_{θ_p, u_p})^{dim_{θ_p}}` above `v : FinPlace F`. -/
abbrev LocalFinSpace {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (v : FinPlace F) : Type _ :=
  ∀ p : FinFiberIdx V v, Fin (V.dim p.1.out) → (Place.fin p.2.1).Completion

/-- Product additive Haar measure on `LocalFinSpace V v`. -/
def localFinHaar {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (v : FinPlace F) : Measure (LocalFinSpace V v) :=
  Measure.pi fun p : FinFiberIdx V v =>
    Measure.pi fun _ : Fin (V.dim p.1.out) => (Place.fin p.2.1).dx

/-- Subring volume factor `∏_{p : FinFiberIdx V v} dx(𝒪_{u_p})^{dim_{θ_p}}` at `v : FinPlace F`. -/
def localFinSubringVol {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (v : FinPlace F) : ℝ :=
  ∏ p : FinFiberIdx V v,
    ((Place.fin p.2.1).dx.real (Metric.closedBall 0 1)) ^ (V.dim p.1.out)

/-- Multi-shell index tuple `κ : FinFiberIdx V v → ℕ` above `v : FinPlace F`. -/
abbrev MultiShellIndex {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (v : FinPlace F) : Type _ :=
  FinFiberIdx V v → ℕ

/-- Multi-shell index `κ(y_v)` of a fiber tuple `y_v : LocalFinSpace V v`. -/
def multiShellOf {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (v : FinPlace F) (y_v : LocalFinSpace V v) : MultiShellIndex V v :=
  fun p => Finset.univ.fold max 0 fun j : Fin (V.dim p.1.out) => localPoleOrder p.2.1 (y_v p j)

lemma rayFinPlace_mem_overPlaces {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    (z : FinPlace E) (hz : z.comap (algebraMap F E) = v) (i : R) :
    rayFinPlace V z i ∈
      overPlaces (algebraMap F (rayOrbitField V (rayOrbMk V i).out)) {v} := by
  rw [mem_overPlaces, Finset.mem_singleton]
  let θ := rayOrbMk V i
  let L := rayOrbitField V θ.out
  let σ := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
  change ((σ⁻¹ • z).comap (algebraMap L E)).comap (algebraMap F L) = v
  rw [← FinPlace.comap_comp, ← IsScalarTower.algebraMap_eq F L E, FinPlace.comap_smul, hz]

/-- Boundary multiplicity vector induced by a multi-shell `κ : MultiShellIndex V v` at `z | v`. -/
def localShellBoundaryMult {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    (z : FinPlace E) (hz : z.comap (algebraMap F E) = v)
    (κ : MultiShellIndex V v) (i : R) : ℕ :=
  κ ⟨rayOrbMk V i, ⟨rayFinPlace V z i, rayFinPlace_mem_overPlaces V z hz i⟩⟩

lemma localShellBoundaryMult_multiShellOf {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    (z : FinPlace E) (hz : z.comap (algebraMap F E) = v)
    (y : AdelicVectorGroup V) :
    localShellBoundaryMult V z hz
      (multiShellOf V v (fun p j => y p.1 j (.fin p.2.1))) =
      adelicBoundaryMult V z y := by
  ext i
  unfold localShellBoundaryMult multiShellOf adelicBoundaryMult
  dsimp only
  let θ := rayOrbMk V i
  let σ := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
  have hσ : V.rayAct σ θ.out = i := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose_spec
  have hdim : V.dim i = V.dim θ.out := (congrArg V.dim hσ).symm.trans (V.dim_gal σ θ.out)
  let u := rayFinPlace V z i
  let f : Fin (V.dim θ.out) → ℕ := fun j' => localPoleOrder u (y θ j' (.fin u))
  change Finset.univ.fold max 0 f = Finset.univ.fold max 0 (fun j : Fin (V.dim i) => f (j.cast hdim))
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j' _ => ?_⟩
    let j : Fin (V.dim i) := j'.cast hdim.symm
    have hj : j.cast hdim = j' := rfl
    rw [← hj]
    exact (Finset.le_fold_max (f j')).mpr (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)
  · rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    exact (Finset.le_fold_max (f (j.cast hdim))).mpr
      (Or.inr ⟨j.cast hdim, Finset.mem_univ _, le_rfl⟩)

/-- Local `𝓜`-point indicator (`0` or `1`) on multi-shells above `v : FinPlace F`. -/
def localShellAllowed {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (M_mult : Set (R → ℕ))
    (S : Set (Place F)) (v : FinPlace F) (κ : MultiShellIndex V v) : ℝ :=
  if (.fin v : Place F) ∈ S then 1
  else if ∀ (z : FinPlace E) (hz : z.comap (algebraMap F E) = v),
      localShellBoundaryMult V z hz κ ∈ M_mult then 1 else 0

lemma localShellAllowed_zero {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ}
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (S : Set (Place F)) (v : FinPlace F) :
    localShellAllowed V M_mult S v (fun _ => 0) = 1 := by
  unfold localShellAllowed
  split_ifs with hvS hall
  · rfl
  · rfl
  · exfalso
    apply hall
    intro z hz
    have h0 : localShellBoundaryMult V z hz (fun _ => 0) = 0 := rfl
    rw [h0]
    exact hM.zero_mem

lemma norm_localShellAllowed_le_one {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (M_mult : Set (R → ℕ))
    (S : Set (Place F)) (v : FinPlace F) (κ : MultiShellIndex V v) :
    ‖(localShellAllowed V M_mult S v κ : ℂ)‖ ≤ 1 := by
  unfold localShellAllowed
  split_ifs <;> simp

/-- Local `v`-adic `𝓜`-point Fourier integrand on `LocalFinSpace V v`. -/
def localFinKernel {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (s : ℂ) (ξ : VectorGroupPoint V)
    (v : FinPlace F) (y_v : LocalFinSpace V v) : ℂ :=
  (localShellAllowed V M_mult S v (multiShellOf V v y_v) : ℂ) *
    ∏ p : FinFiberIdx V v,
      (Complex.exp (-((lam p.1.out * localProjLogHeight (.fin p.2.1) (y_v p) : ℝ) : ℂ) * s) *
        ∏ j : Fin (V.dim p.1.out),
          (Place.fin p.2.1).psi
            (-(algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
              (vectorGroupOrbitEquiv V ξ p.1 j) * y_v p j)))

/-- Normalized (`𝒪`-unit volume `1`) local Fourier factor at `v : FinPlace F`, expressed directly
as the multi-shell series over `κ : MultiShellIndex V v`. -/
def unitFinFourierFactor {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (s : ℂ) (ξ : VectorGroupPoint V)
    (v : FinPlace F) : ℂ :=
  ∑' κ : MultiShellIndex V v,
    (localShellAllowed V M_mult S v κ : ℂ) *
      ∏ p : FinFiberIdx V v,
        (normShellFourier p.2.1
          (fun j => algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
            (vectorGroupOrbitEquiv V ξ p.1 j)) (κ p) *
          ((p.2.1.asIdeal.absNorm : ℂ) ^ (-(((κ p : ℝ) * lam p.1.out : ℝ) : ℂ) * s)))

/-- Unnormalized self-dual Haar local Fourier factor at `v : FinPlace F`. -/
def rawFinFourierFactor {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (s : ℂ) (ξ : VectorGroupPoint V)
    (v : FinPlace F) : ℂ :=
  (localFinSubringVol V v : ℂ) * unitFinFourierFactor V lam M_mult S s ξ v

/-- Local `L¹` integrability and exact multi-shell evaluation of `localFinKernel` at any finite
place `v : FinPlace F` whenever `∀ θ, dim_θ < λ_θ · Re(s)`. -/
theorem integrable_and_integral_localFinKernel {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) {s : ℂ}
    (hs : ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) < lam θ.out * s.re)
    (ξ : VectorGroupPoint V) (v : FinPlace F) :
    Integrable (localFinKernel V lam M_mult S s ξ v) (localFinHaar V v) ∧
      (∫ y_v, localFinKernel V lam M_mult S s ξ v y_v ∂(localFinHaar V v)) =
        rawFinFourierFactor V lam M_mult S s ξ v :=
  abstractMultiShell_integrable_and_integral
    (Ι := FinFiberIdx V v)
    (L := fun p => rayOrbitField V p.1.out)
    (fun p => p.2.1) (fun p => V.dim p.1.out) (fun p => lam p.1.out)
    (localShellAllowed V M_mult S v) (norm_localShellAllowed_le_one V M_mult S v)
    (fun p j => algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
      (vectorGroupOrbitEquiv V ξ p.1 j))
    (fun p => hs p.1)

/-- Holomorphicity of `s ↦ unitFinFourierFactor V lam M_mult S s ξ v` on
`{s : ℂ | ∀ θ, dim_θ + δ₀ < λ_θ · Re(s)}` for any `δ₀ > 0`. -/
theorem differentiableOn_unitFinFourierFactor {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (ξ : VectorGroupPoint V) (v : FinPlace F) :
    DifferentiableOn ℂ (fun s : ℂ => unitFinFourierFactor V lam M_mult S s ξ v)
      {s : ℂ | ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) + δ₀ < lam θ.out * s.re} := by
  have h := (abstractMultiShell_differentiableOn_and_norm_le
    (Ι := FinFiberIdx V v)
    (L := fun p => rayOrbitField V p.1.out)
    (fun p => p.2.1) (fun p => V.dim p.1.out) (fun p => lam p.1.out)
    (localShellAllowed V M_mult S v) (norm_localShellAllowed_le_one V M_mult S v)
    (fun p j => algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
      (vectorGroupOrbitEquiv V ξ p.1 j))
    hδ₀).1
  refine h.mono fun s hs p => hs p.1

/-- Uniform place-independent, frequency-independent upper bound on `‖unitFinFourierFactor‖` on
the half-plane `∀ θ, dim_θ + δ₀ ≤ λ_θ · Re(s)`. -/
theorem norm_unitFinFourierFactor_le {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {s : ℂ} (hs : ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) + δ₀ ≤ lam θ.out * s.re)
    (ξ : VectorGroupPoint V) (v : FinPlace F) :
    ‖unitFinFourierFactor V lam M_mult S s ξ v‖ ≤
      ((1 - (2 : ℝ) ^ (-δ₀))⁻¹) ^
        (∑ θ : BoundaryRayOrbit V, Module.finrank ℚ (rayOrbitField V θ.out)) := by
  have h := (abstractMultiShell_differentiableOn_and_norm_le
    (Ι := FinFiberIdx V v)
    (L := fun p => rayOrbitField V p.1.out)
    (fun p => p.2.1) (fun p => V.dim p.1.out) (fun p => lam p.1.out)
    (localShellAllowed V M_mult S v) (norm_localShellAllowed_le_one V M_mult S v)
    (fun p j => algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
      (vectorGroupOrbitEquiv V ξ p.1 j))
    hδ₀).2 (fun p => hs p.1)
  refine h.trans ?_
  have h2_lt : (2 : ℝ) ^ (-δ₀) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbase_ge1 : 1 ≤ (1 - (2 : ℝ) ^ (-δ₀))⁻¹ := by
    rw [one_le_inv₀ (sub_pos.mpr h2_lt)]
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-δ₀)]
  refine pow_le_pow_right₀ hbase_ge1 ?_
  rw [Fintype.card_sigma]
  refine Finset.sum_le_sum fun θ _ => ?_
  rw [Fintype.card_coe]
  have hc := card_overPlaces_le (algebraMap F (rayOrbitField V θ.out)) {v}
  simpa using hc


/-! ## 3. General Galois–Mackey Double-Coset Place Bijection and Unramified Local Evaluation -/

lemma unramified_of_notMem_S {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {S : Set (Place F)}
    (hS_bad : vectorBadPlaces F E ≤ S) {v : FinPlace F} (hv : (.fin v : Place F) ∉ S) :
    ∀ z : FinPlace E, z.comap (algebraMap F E) = v → z.relE (algebraMap F E) = 1 := by
  intro z hz
  by_contra hne
  apply hv
  apply hS_bad
  refine Or.inr ⟨z, ?_, hne⟩
  rw [Place.comap_fin, hz]

lemma chosenPlaceAbove_comap (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (v : FinPlace F) :
    (chosenPlaceAbove F E v).comap (algebraMap F E) = v :=
  (Classical.arbitrary (FinPlace.Above (algebraMap F E) v)).2

lemma ringHom_comp_fixedField {F E : Type*} [Field F] [Field E] [Algebra F E]
    (H : Subgroup Gal(E/F)) {h : Gal(E/F)} (hh : h ∈ H) :
    (h : E →+* E).comp (algebraMap (IntermediateField.fixedField H) E) =
      algebraMap (IntermediateField.fixedField H) E := by
  ext x
  exact (IntermediateField.mem_fixedField_iff H x.1).mp x.2 h hh

lemma finPlace_comap_gal_eq {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (g : Gal(E/F)) (w : FinPlace E) :
    w.comap (g : E →+* E) = g⁻¹ • w := by
  have h := FinPlace.comap_smul_self g (g⁻¹ • w)
  rwa [smul_inv_smul] at h

lemma restrictScalars_smul_finPlace_eq {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (L : IntermediateField F E)
    (σ : Gal(E/L)) (w : FinPlace E) :
    (σ.restrictScalars F) • w = σ • w := by
  apply Place.fin.inj
  rw [← Place.smul_fin, ← Place.smul_fin]
  exact Place.ext fun _ => by
    rw [Place.abv_smul, Place.abv_smul]
    rfl

def cosetToOverPlace {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (H : Subgroup Gal(E/F))
    {v : FinPlace F} {w : FinPlace E} (hw : w.comap (algebraMap F E) = v)
    (q : Gal(E/F) ⧸ H) :
    ↥(overPlaces (algebraMap F (IntermediateField.fixedField H)) {v}) :=
  let L_H := IntermediateField.fixedField H
  ⟨Quotient.liftOn' q (fun σ : Gal(E/F) => (σ⁻¹ • w).comap (algebraMap L_H E))
    (fun a b hab => by
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      let h : Gal(E/F) := b⁻¹ * a
      have hh : h ∈ H := by
        dsimp only [h]
        have : b⁻¹ * a = (a⁻¹ * b)⁻¹ := by group
        rw [this]; exact H.inv_mem hmem
      have hcomp := ringHom_comp_fixedField H hh
      conv_rhs => rw [← hcomp]
      rw [FinPlace.comap_comp, finPlace_comap_gal_eq]
      have hsmul : h⁻¹ • (b⁻¹ • w) = a⁻¹ • w := by
        dsimp only [h]; rw [← mul_smul]
        have : (b⁻¹ * a)⁻¹ * b⁻¹ = a⁻¹ := by group
        rw [this]
      rw [hsmul]),
    by
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
      rw [mem_overPlaces, Finset.mem_singleton]
      change ((σ⁻¹ • w).comap (algebraMap L_H E)).comap (algebraMap F L_H) = v
      rw [← FinPlace.comap_comp, ← IsScalarTower.algebraMap_eq F L_H E,
        FinPlace.comap_smul, hw]⟩

lemma cosetToOverPlace_smul_decomp {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (H : Subgroup Gal(E/F))
    {v : FinPlace F} {w : FinPlace E} (hw : w.comap (algebraMap F E) = v)
    (d : decompSubgroup F w) (q : Gal(E/F) ⧸ H) :
    cosetToOverPlace H hw ((d : Gal(E/F)) • q) = cosetToOverPlace H hw q := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  apply Subtype.ext
  change (((d.1 * σ)⁻¹ • w).comap _) = ((σ⁻¹ • w).comap _)
  have hd : d.1⁻¹ • w = w := by
    have h1 : d.1 • w = w := d.2
    calc
      d.1⁻¹ • w = d.1⁻¹ • (d.1 • w) := by rw [h1]
      _ = w := inv_smul_smul d.1 w
  rw [mul_inv_rev, mul_smul, hd]

/-- **General Galois–Mackey Orbit-Place Bijection**:
For any subgroup `H ≤ Gal(E/F)` with fixed field `L_H = E^H` and any chosen place `w | v` of `E`,
the `D_w`-orbits on `Gal(E/F) ⧸ H` correspond bijectively to the finite places `u | v` of `L_H`. -/
def mackeyOrbitEquiv {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    (H : Subgroup Gal(E/F)) {v : FinPlace F} {w : FinPlace E}
    (hw : w.comap (algebraMap F E) = v) :
    letI : MulAction ↥(decompSubgroup F w) (Gal(E/F) ⧸ H) :=
      MulAction.compHom (Gal(E/F) ⧸ H) (decompSubgroup F w).subtype
    Quotient (MulAction.orbitRel ↥(decompSubgroup F w) (Gal(E/F) ⧸ H)) ≃
      ↥(overPlaces (algebraMap F (IntermediateField.fixedField H)) {v}) := by
  let L_H := IntermediateField.fixedField H
  let D_w := decompSubgroup F w
  letI : MulAction ↥D_w (Gal(E/F) ⧸ H) :=
    MulAction.compHom (Gal(E/F) ⧸ H) D_w.subtype
  let f : Quotient (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) →
      ↥(overPlaces (algebraMap F L_H) {v}) :=
    Quotient.lift (cosetToOverPlace H hw) fun q₁ q₂ hrel => by
      obtain ⟨d, rfl⟩ := hrel
      exact cosetToOverPlace_smul_decomp H hw d q₂
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro ω₁ ω₂ heq
    obtain ⟨q₁, rfl⟩ := Quotient.exists_rep ω₁
    obtain ⟨q₂, rfl⟩ := Quotient.exists_rep ω₂
    obtain ⟨σ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨σ₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hcomap : (σ₁⁻¹ • w).comap (algebraMap L_H E) = (σ₂⁻¹ • w).comap (algebraMap L_H E) :=
      congrArg Subtype.val heq
    obtain ⟨g, hg⟩ := FinPlace.exists_smul (K := L_H) (L := E) hcomap
    have hfix : L_H.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
    let h : Gal(E/F) := g.restrictScalars F
    have hh : h ∈ H := by
      rw [← hfix]
      intro x
      exact g.commutes x
    have hsmul : h • (σ₁⁻¹ • w) = σ₂⁻¹ • w :=
      (restrictScalars_smul_finPlace_eq L_H g (σ₁⁻¹ • w)).trans hg
    let d_el : Gal(E/F) := σ₁ * h⁻¹ * σ₂⁻¹
    have hd_mem : d_el ∈ D_w := by
      change (σ₁ * h⁻¹ * σ₂⁻¹) • w = w
      calc
        (σ₁ * h⁻¹ * σ₂⁻¹) • w = σ₁ • (h⁻¹ • (σ₂⁻¹ • w)) := by rw [mul_assoc, mul_smul, mul_smul]
        _ = σ₁ • (h⁻¹ • (h • (σ₁⁻¹ • w))) := by rw [← hsmul]
        _ = w := by rw [inv_smul_smul, smul_inv_smul]
    apply Quotient.sound
    refine ⟨⟨d_el, hd_mem⟩, ?_⟩
    change (((σ₁ * h⁻¹ * σ₂⁻¹) * σ₂ : Gal(E/F)) : Gal(E/F) ⧸ H) = (σ₁ : Gal(E/F) ⧸ H)
    apply QuotientGroup.eq.mpr
    have hgrp : ((σ₁ * h⁻¹ * σ₂⁻¹) * σ₂)⁻¹ * σ₁ = h := by group
    rw [hgrp]
    exact hh
  · rintro ⟨u, hu⟩
    have hu_v : u.comap (algebraMap F L_H) = v := by
      simpa using mem_overPlaces.mp hu
    obtain ⟨z, hz⟩ := FinPlace.comap_surjective (algebraMap L_H E) u
    have hz_v : z.comap (algebraMap F E) = v := by
      have hcomp : (algebraMap L_H E).comp (algebraMap F L_H) = algebraMap F E :=
        IsScalarTower.algebraMap_eq F L_H E
      rw [← hcomp, FinPlace.comap_comp, hz, hu_v]
    obtain ⟨g, hg⟩ := FinPlace.exists_smul (K := F) (L := E) (hz_v.trans hw.symm)
    have hgw : g⁻¹ • w = z := by rw [← hg, inv_smul_smul]
    refine ⟨Quotient.mk _ (g : Gal(E/F) ⧸ H), ?_⟩
    apply Subtype.ext
    change (g⁻¹ • w).comap (algebraMap L_H E) = u
    rw [hgw, hz]

@[simp]
lemma mackeyOrbitEquiv_mk {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    (H : Subgroup Gal(E/F)) {v : FinPlace F} {w : FinPlace E}
    (hw : w.comap (algebraMap F E) = v) (q : Gal(E/F) ⧸ H) :
    (letI : MulAction ↥(decompSubgroup F w) (Gal(E/F) ⧸ H) :=
      MulAction.compHom (Gal(E/F) ⧸ H) (decompSubgroup F w).subtype
    mackeyOrbitEquiv H hw (Quotient.mk _ q)) = cosetToOverPlace H hw q :=
  rfl

/-- **Exact Unramified Residue Degree under `mackeyOrbitEquiv`**:
When `v` is unramified in `E / F`, the relative residue degree `f(u_ω / v)` equals the cardinality
`|ω|` of the corresponding `D_w`-orbit `ω ⊆ Gal(E/F) ⧸ H`. -/
theorem relF_mackeyOrbitEquiv {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    (H : Subgroup Gal(E/F)) {v : FinPlace F}
    (hunr : ∀ z : FinPlace E, z.comap (algebraMap F E) = v → z.relE (algebraMap F E) = 1)
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v)
    (ω :
      (letI : MulAction ↥(decompSubgroup F w) (Gal(E/F) ⧸ H) :=
        MulAction.compHom (Gal(E/F) ⧸ H) (decompSubgroup F w).subtype
      Quotient (MulAction.orbitRel ↥(decompSubgroup F w) (Gal(E/F) ⧸ H)))) :
    letI : MulAction ↥(decompSubgroup F w) (Gal(E/F) ⧸ H) :=
      MulAction.compHom (Gal(E/F) ⧸ H) (decompSubgroup F w).subtype
    (mackeyOrbitEquiv H hw ω).1.relF (algebraMap F (IntermediateField.fixedField H)) =
      (Finset.univ.filter
        (fun q : Gal(E/F) ⧸ H =>
          Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) (Gal(E/F) ⧸ H)) q = ω)).card := by
  let L_H := IntermediateField.fixedField H
  let D_w := decompSubgroup F w
  let _ : MulAction ↥D_w (Gal(E/F) ⧸ H) :=
    MulAction.compHom (Gal(E/F) ⧸ H) D_w.subtype
  obtain ⟨q, rfl⟩ := Quotient.exists_rep ω
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  let w' : FinPlace E := σ⁻¹ • w
  have hw'_v : w'.comap (algebraMap F E) = v := (FinPlace.comap_smul σ⁻¹ w).trans hw
  have hrelE_FE : w'.relE (algebraMap F E) = 1 := hunr w' hw'_v
  have hrelE_LE : w'.relE (algebraMap L_H E) = 1 := by
    have hmul := FinPlace.relE_comp (algebraMap F L_H) (algebraMap L_H E) w'
    rw [← IsScalarTower.algebraMap_eq F L_H E, hrelE_FE] at hmul
    exact Nat.eq_one_of_mul_eq_one_left hmul.symm
  have hDw_equiv : ↥D_w ≃ ↥(MulAction.stabilizer Gal(E/F) (Place.fin w)) :=
    { toFun := fun d => ⟨d.1, by rw [MulAction.mem_stabilizer_iff, Place.smul_fin, d.2]⟩
      invFun := fun d => ⟨d.1, Place.fin.inj (by rw [← Place.smul_fin]; exact d.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_Dw : Nat.card ↥D_w = w'.relF (algebraMap F E) := by
    rw [Nat.card_congr hDw_equiv, Place.card_stabilizer F (Place.fin w),
      FinPlace.relDeg_fin, hunr w hw, one_mul]
    exact (FinPlace.relF_smul (K := F) (g := σ⁻¹) (w := w)).symm
  have hfix : L_H.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
  let e_gal : L_H.fixingSubgroup ≃* Gal(E/L_H) := IntermediateField.fixingSubgroupEquiv L_H
  let stab_equiv : ↥(MulAction.stabilizer ↥D_w (σ : Gal(E/F) ⧸ H)) ≃
      ↥(MulAction.stabilizer Gal(E/L_H) (Place.fin w')) :=
    { toFun := fun d =>
        let g : Gal(E/F) := σ⁻¹ * d.1.1 * σ
        have hg_H : g ∈ H := by
          have hq : ((d.1.1 * σ : Gal(E/F)) : Gal(E/F) ⧸ H) = (σ : Gal(E/F) ⧸ H) := d.2
          have hmem := QuotientGroup.eq.mp hq
          have : (d.1.1 * σ)⁻¹ * σ = (σ⁻¹ * d.1.1 * σ)⁻¹ := by group
          rw [this] at hmem
          exact H.inv_mem hmem
        ⟨e_gal ⟨g, hfix.symm ▸ hg_H⟩, by
          rw [MulAction.mem_stabilizer_iff, Place.smul_fin]
          apply congrArg Place.fin
          have hrs : (e_gal ⟨g, hfix.symm ▸ hg_H⟩).restrictScalars F = g := rfl
          rw [← restrictScalars_smul_finPlace_eq L_H, hrs]
          dsimp only [g, w']
          rw [mul_assoc, mul_smul, mul_smul, smul_inv_smul, d.1.2]⟩
      invFun := fun τ =>
        let g : Gal(E/F) := τ.1.restrictScalars F
        have hg_H : g ∈ H := hfix ▸ (e_gal.symm τ.1).2
        let d_el : Gal(E/F) := σ * g * σ⁻¹
        have hd_Dw : d_el ∈ D_w := by
          change (σ * g * σ⁻¹) • w = w
          have hgw' : g • w' = w' := by
            rw [restrictScalars_smul_finPlace_eq L_H]
            have hfin := τ.2
            rw [MulAction.mem_stabilizer_iff, Place.smul_fin] at hfin
            exact Place.fin.inj hfin
          calc
            (σ * g * σ⁻¹) • w = σ • (g • w') := by dsimp [w']; rw [mul_assoc, mul_smul, mul_smul]
            _ = σ • w' := by rw [hgw']
            _ = w := smul_inv_smul σ w
        ⟨⟨d_el, hd_Dw⟩, by
          change (((σ * g * σ⁻¹) * σ : Gal(E/F)) : Gal(E/F) ⧸ H) = (σ : Gal(E/F) ⧸ H)
          apply QuotientGroup.eq.mpr
          have : ((σ * g * σ⁻¹) * σ)⁻¹ * σ = g⁻¹ := by group
          rw [this]
          exact H.inv_mem hg_H⟩
      left_inv := fun d => by
        apply Subtype.ext; apply Subtype.ext
        change σ * (σ⁻¹ * d.1.1 * σ) * σ⁻¹ = d.1.1
        group
      right_inv := fun τ => by
        apply Subtype.ext
        apply AlgEquiv.restrictScalars_injective F
        change σ⁻¹ * (σ * (τ.1.restrictScalars F) * σ⁻¹) * σ = τ.1.restrictScalars F
        group }
  have hcard_stab :
      Nat.card ↥(MulAction.stabilizer ↥D_w (σ : Gal(E/F) ⧸ H)) =
        w'.relF (algebraMap L_H E) := by
    rw [Nat.card_congr stab_equiv, Place.card_stabilizer L_H (Place.fin w'),
      FinPlace.relDeg_fin, hrelE_LE, one_mul]
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group ↥D_w (σ : Gal(E/F) ⧸ H)
  simp_rw [← Nat.card_eq_fintype_card] at hos
  have horb_set :
      MulAction.orbit ↥D_w (σ : Gal(E/F) ⧸ H) =
        (↑(Finset.univ.filter (fun q' : Gal(E/F) ⧸ H =>
          Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) q' =
            Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) (σ : Gal(E/F) ⧸ H))) :
          Set (Gal(E/F) ⧸ H)) := by
    ext q'
    simp only [coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred, Quotient.eq]
    exact Iff.rfl
  have hcard_orb :
      Nat.card (MulAction.orbit ↥D_w (σ : Gal(E/F) ⧸ H)) =
        (Finset.univ.filter (fun q' : Gal(E/F) ⧸ H =>
          Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) q' =
            Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) (σ : Gal(E/F) ⧸ H))).card := by
    rw [horb_set, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard_orb, hcard_stab, hcard_Dw] at hos
  have hf_comp : w'.relF (algebraMap F E) =
      (w'.comap (algebraMap L_H E)).relF (algebraMap F L_H) * w'.relF (algebraMap L_H E) := by
    have h := FinPlace.relF_comp (algebraMap F L_H) (algebraMap L_H E) w'
    rwa [← IsScalarTower.algebraMap_eq F L_H E] at h
  have hf_pos : 0 < w'.relF (algebraMap L_H E) := FinPlace.relF_pos (algebraMap L_H E) w'
  exact Nat.eq_of_mul_eq_mul_right hf_pos (hf_comp.symm.trans hos.symm)

/-- Specialization of `mackeyOrbitEquiv` + `relF_mackeyOrbitEquiv` to `D_w`-fixed cosets (`|ω| = 1`):
`D_w`-fixed cosets in `Gal(E/F) ⧸ H` correspond bijectively to degree-`1` places `u | v` of `E^H`. -/
def mackeyFixedCosetEquivDegOne {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    (H : Subgroup Gal(E/F)) {v : FinPlace F}
    (hunr : ∀ z : FinPlace E, z.comap (algebraMap F E) = v → z.relE (algebraMap F E) = 1)
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v) :
    {q : Gal(E/F) ⧸ H // ∀ d : decompSubgroup F w, (d : Gal(E/F)) • q = q} ≃
      {u : ↥(overPlaces (algebraMap F (IntermediateField.fixedField H)) {v}) //
        u.1.relF (algebraMap F (IntermediateField.fixedField H)) = 1} := by
  let D_w := decompSubgroup F w
  letI : MulAction ↥D_w (Gal(E/F) ⧸ H) :=
    MulAction.compHom (Gal(E/F) ⧸ H) D_w.subtype
  have hfix_iff : ∀ q : Gal(E/F) ⧸ H,
      (∀ d : D_w, (d : Gal(E/F)) • q = q) ↔
        (Finset.univ.filter (fun q' : Gal(E/F) ⧸ H =>
          Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) q' =
            Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) q)).card = 1 := by
    intro q
    rw [Finset.card_eq_one]
    constructor
    · intro hfix
      refine ⟨q, ?_⟩
      ext q'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hmk
        obtain ⟨d, rfl⟩ := Quotient.exact hmk
        exact hfix d
      · intro hqq
        rw [hqq]
    · rintro ⟨q₀, hset⟩ d
      have hq_mem : q ∈ Finset.univ.filter (fun q' : Gal(E/F) ⧸ H =>
          Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) q' = Quotient.mk _ q) := by
        simp
      have hdq_mem : ((d : Gal(E/F)) • q) ∈ Finset.univ.filter (fun q' : Gal(E/F) ⧸ H =>
          Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) q' = Quotient.mk _ q) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Quotient.sound ⟨d, rfl⟩
      rw [hset, Finset.mem_singleton] at hq_mem hdq_mem
      exact hdq_mem.trans hq_mem.symm
  refine Equiv.ofBijective
    (fun q => ⟨cosetToOverPlace H hw q.1, by
      have hrelF := relF_mackeyOrbitEquiv H hunr hw (Quotient.mk _ q.1)
      rw [mackeyOrbitEquiv_mk] at hrelF
      exact hrelF.trans ((hfix_iff q.1).mp q.2)⟩)
    ⟨?_, ?_⟩
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
    apply Subtype.ext
    have hmk_eq :
        (Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) q₁) =
          (Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) q₂) :=
      (mackeyOrbitEquiv H hw).injective (congrArg Subtype.val heq)
    obtain ⟨d, rfl⟩ := Quotient.exact hmk_eq
    exact hq₂ d
  · rintro ⟨u, hu1⟩
    let ω := (mackeyOrbitEquiv H hw).symm u
    obtain ⟨q₀, hq_ω⟩ := Quotient.exists_rep ω
    have hu_eq : cosetToOverPlace H hw q₀ = u := by
      rw [← mackeyOrbitEquiv_mk, hq_ω, Equiv.apply_symm_apply]
    have hcard1 :
        (Finset.univ.filter (fun q' : Gal(E/F) ⧸ H =>
          Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) q' =
            Quotient.mk (MulAction.orbitRel ↥D_w (Gal(E/F) ⧸ H)) q₀)).card = 1 := by
      have hrelF := relF_mackeyOrbitEquiv H hunr hw (Quotient.mk _ q₀)
      rw [mackeyOrbitEquiv_mk, hu_eq] at hrelF
      exact hrelF.symm.trans hu1
    refine ⟨⟨q₀, (hfix_iff q₀).mpr hcard1⟩, ?_⟩
    exact Subtype.ext hu_eq

/-! ### Mackey Bijection 1 on `R`: `DwRayOrbit V w ≃ FinFiberIdx V v` and `localShellAllowed` -/

/-- `D_w`-orbits on `R` at a finite place `w : FinPlace E`. -/
abbrev DwRayOrbit {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (w : FinPlace E) : Type _ :=
  letI : MulAction Gal(E/F) R := vectorRayMulAction V
  letI : MulAction ↥(decompSubgroup F w) R := MulAction.compHom R (decompSubgroup F w).subtype
  Quotient (MulAction.orbitRel ↥(decompSubgroup F w) R)

instance instFintypeDwRayOrbit {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (w : FinPlace E) :
    Fintype (DwRayOrbit V w) := by
  letI : MulAction Gal(E/F) R := vectorRayMulAction V
  letI : MulAction ↥(decompSubgroup F w) R := MulAction.compHom R (decompSubgroup F w).subtype
  exact Fintype.ofSurjective
    (Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R)) Quotient.mk_surjective

def orbitPlaceAt {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (θ : BoundaryRayOrbit V)
    {v : FinPlace F} (z : FinPlace E) (hz : z.comap (algebraMap F E) = v)
    (σ : Gal(E/F)) : FinFiberIdx V v :=
  ⟨θ, cosetToOverPlace (rayStabilizer V θ.out) hz (σ : Gal(E/F) ⧸ rayStabilizer V θ.out)⟩

lemma orbitPlaceAt_congr {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (θ : BoundaryRayOrbit V)
    {v : FinPlace F} (z : FinPlace E) (hz : z.comap (algebraMap F E) = v)
    {σ₁ σ₂ : Gal(E/F)} (hact : V.rayAct σ₁ θ.out = V.rayAct σ₂ θ.out) :
    orbitPlaceAt V θ z hz σ₁ = orbitPlaceAt V θ z hz σ₂ := by
  unfold orbitPlaceAt
  congr 1
  apply congrArg (cosetToOverPlace (rayStabilizer V θ.out) hz)
  apply QuotientGroup.eq.mpr
  change V.rayAct (σ₁⁻¹ * σ₂) θ.out = θ.out
  rw [map_mul, Equiv.Perm.mul_apply, ← hact, ← Equiv.Perm.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Equiv.Perm.one_apply]

lemma orbitPlaceAt_of_eq {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {θ₁ θ₂ : BoundaryRayOrbit V}
    (hθ : θ₁ = θ₂) {v : FinPlace F} (z : FinPlace E) (hz : z.comap (algebraMap F E) = v)
    {σ₁ σ₂ : Gal(E/F)} (hact : V.rayAct σ₁ θ₁.out = V.rayAct σ₂ θ₂.out) :
    orbitPlaceAt V θ₁ z hz σ₁ = orbitPlaceAt V θ₂ z hz σ₂ := by
  subst hθ
  exact orbitPlaceAt_congr V θ₁ z hz hact

lemma orbitPlaceAt_smul_place {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (θ : BoundaryRayOrbit V)
    {v : FinPlace F} {w : FinPlace E} (hw : w.comap (algebraMap F E) = v)
    (τ σ : Gal(E/F)) :
    orbitPlaceAt V θ (τ • w) ((FinPlace.comap_smul τ w).trans hw) (τ * σ) =
      orbitPlaceAt V θ w hw σ := by
  unfold orbitPlaceAt cosetToOverPlace
  congr 1
  apply Subtype.ext
  change (((τ * σ)⁻¹ • (τ • w)).comap _) = ((σ⁻¹ • w).comap _)
  have hsmul : (τ * σ)⁻¹ • (τ • w) = σ⁻¹ • w := by
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
  rw [hsmul]

lemma localShellBoundaryMult_smul {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v)
    (τ : Gal(E/F)) (κ : MultiShellIndex V v) (i : R) :
    localShellBoundaryMult V (τ • w) ((FinPlace.comap_smul τ w).trans hw) κ i =
      localShellBoundaryMult V w hw κ (V.rayAct τ⁻¹ i) := by
  let θ := rayOrbMk V i
  let σ_i := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
  have hσ_i : V.rayAct σ_i θ.out = i :=
    (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose_spec
  let θ' := rayOrbMk V (V.rayAct τ⁻¹ i)
  have hθ_eq : θ' = θ := by
    let _ : MulAction Gal(E/F) R := vectorRayMulAction V
    exact Quotient.sound ⟨τ⁻¹, rfl⟩
  let σ' := (exists_rayAct_out_eq V (θ := θ') (i := V.rayAct τ⁻¹ i) rfl).choose
  have hσ' : V.rayAct σ' θ'.out = V.rayAct τ⁻¹ i :=
    (exists_rayAct_out_eq V (θ := θ') (i := V.rayAct τ⁻¹ i) rfl).choose_spec
  have hleft : localShellBoundaryMult V (τ • w) ((FinPlace.comap_smul τ w).trans hw) κ i =
      κ (orbitPlaceAt V θ (τ • w) ((FinPlace.comap_smul τ w).trans hw) σ_i) := rfl
  have hright : localShellBoundaryMult V w hw κ (V.rayAct τ⁻¹ i) =
      κ (orbitPlaceAt V θ' w hw σ') := rfl
  rw [hleft, hright]
  congr 1
  have hact : V.rayAct σ_i θ.out = V.rayAct (τ * σ') θ'.out := by
    rw [hσ_i, map_mul, Equiv.Perm.mul_apply, hσ', ← Equiv.Perm.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  rw [orbitPlaceAt_of_eq V hθ_eq.symm (τ • w) _ hact,
    orbitPlaceAt_smul_place V θ' hw τ σ']

/-- Map sending each `i : R` to its `FinFiberIdx V v` place `(rayOrbMk V i, rayFinPlace V w i)`. -/
def rayToFinFiber {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v) (i : R) : FinFiberIdx V v :=
  orbitPlaceAt V (rayOrbMk V i) w hw
    (exists_rayAct_out_eq V (θ := rayOrbMk V i) (i := i) rfl).choose

lemma rayToFinFiber_smul_decomp {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v)
    (d : decompSubgroup F w) (i : R) :
    rayToFinFiber V hw (V.rayAct d.1 i) = rayToFinFiber V hw i := by
  let θ := rayOrbMk V i
  let σ_i := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
  have hσ_i : V.rayAct σ_i θ.out = i :=
    (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose_spec
  let θ' := rayOrbMk V (V.rayAct d.1 i)
  have hθ : θ' = θ := by
    let _ : MulAction Gal(E/F) R := vectorRayMulAction V
    exact Quotient.sound ⟨d.1, rfl⟩
  let σ' := (exists_rayAct_out_eq V (θ := θ') (i := V.rayAct d.1 i) rfl).choose
  have hσ' : V.rayAct σ' θ'.out = V.rayAct d.1 i :=
    (exists_rayAct_out_eq V (θ := θ') (i := V.rayAct d.1 i) rfl).choose_spec
  change orbitPlaceAt V θ' w hw σ' = orbitPlaceAt V θ w hw σ_i
  have hdσ : V.rayAct σ' θ'.out = V.rayAct (d.1 * σ_i) θ.out := by
    rw [hσ', map_mul, Equiv.Perm.mul_apply, hσ_i]
  rw [orbitPlaceAt_of_eq V hθ w hw hdσ]
  unfold orbitPlaceAt
  congr 1
  exact cosetToOverPlace_smul_decomp (rayStabilizer V θ.out) hw d
    (σ_i : Gal(E/F) ⧸ rayStabilizer V θ.out)

/-- Bijection `DwRayOrbit V w ≃ FinFiberIdx V v` between `D_w`-orbits of boundary hyperplanes
`R` and places `(θ, u | v)` of `E_θ` above `v`. -/
def dwRayOrbitEquivFinFiber {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v) :
    DwRayOrbit V w ≃ FinFiberIdx V v := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  let _ : MulAction ↥(decompSubgroup F w) R := MulAction.compHom R (decompSubgroup F w).subtype
  let f : DwRayOrbit V w → FinFiberIdx V v :=
    Quotient.lift (rayToFinFiber V hw) fun i₁ i₂ hrel => by
      obtain ⟨d, rfl⟩ := hrel
      exact rayToFinFiber_smul_decomp V hw d i₂
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro η₁ η₂ heq
    obtain ⟨i₁, rfl⟩ := Quotient.exists_rep η₁
    obtain ⟨i₂, rfl⟩ := Quotient.exists_rep η₂
    change rayToFinFiber V hw i₁ = rayToFinFiber V hw i₂ at heq
    have hθ : rayOrbMk V i₁ = rayOrbMk V i₂ := congrArg Sigma.fst heq
    let θ₁ := rayOrbMk V i₁
    let σ₁ := (exists_rayAct_out_eq V (θ := θ₁) (i := i₁) rfl).choose
    have hσ₁ : V.rayAct σ₁ θ₁.out = i₁ :=
      (exists_rayAct_out_eq V (θ := θ₁) (i := i₁) rfl).choose_spec
    let θ₂ := rayOrbMk V i₂
    let σ₂ := (exists_rayAct_out_eq V (θ := θ₂) (i := i₂) rfl).choose
    have hσ₂ : V.rayAct σ₂ θ₂.out = i₂ :=
      (exists_rayAct_out_eq V (θ := θ₂) (i := i₂) rfl).choose_spec
    -- Transport `σ₂` to `θ₁` using `exists_rayAct_out_eq` on `hθ.symm : rayOrbMk V i₂ = θ₁`
    obtain ⟨σ₂', hσ₂'⟩ := exists_rayAct_out_eq V (θ := θ₁) (i := i₂) hθ.symm
    have h2_eq : orbitPlaceAt V θ₂ w hw σ₂ = orbitPlaceAt V θ₁ w hw σ₂' :=
      orbitPlaceAt_of_eq V hθ.symm w hw (hσ₂.trans hσ₂'.symm)
    have hp_eq : orbitPlaceAt V θ₁ w hw σ₁ = orbitPlaceAt V θ₁ w hw σ₂' :=
      heq.trans h2_eq
    have hu_eq :
        cosetToOverPlace (rayStabilizer V θ₁.out) hw (σ₁ : Gal(E/F) ⧸ rayStabilizer V θ₁.out) =
          cosetToOverPlace (rayStabilizer V θ₁.out) hw (σ₂' : Gal(E/F) ⧸ rayStabilizer V θ₁.out) :=
      eq_of_heq (Sigma.mk.inj hp_eq).2
    let _ : MulAction ↥(decompSubgroup F w) (Gal(E/F) ⧸ rayStabilizer V θ₁.out) :=
      MulAction.compHom _ (decompSubgroup F w).subtype
    rw [← mackeyOrbitEquiv_mk, ← mackeyOrbitEquiv_mk] at hu_eq
    have hmk_eq := (mackeyOrbitEquiv (rayStabilizer V θ₁.out) hw).injective hu_eq
    obtain ⟨d, hd⟩ := Quotient.exact hmk_eq
    have hrel_H := QuotientGroup.eq.mp hd
    change ((d.1 * σ₂')⁻¹ * σ₁) ∈ rayStabilizer V θ₁.out at hrel_H
    have hfix_θ : V.rayAct ((d.1 * σ₂')⁻¹ * σ₁) θ₁.out = θ₁.out := hrel_H
    apply Quotient.sound
    refine ⟨d, ?_⟩
    change V.rayAct d.1 i₂ = i₁
    rw [← hσ₂', ← hσ₁]
    have h1 := congrArg (V.rayAct (d.1 * σ₂')) hfix_θ
    simpa [map_mul, mul_assoc] using h1.symm
  · intro p
    let θ := p.1
    let u := p.2
    let _ : MulAction ↥(decompSubgroup F w) (Gal(E/F) ⧸ rayStabilizer V θ.out) :=
      MulAction.compHom _ (decompSubgroup F w).subtype
    let ω := (mackeyOrbitEquiv (rayStabilizer V θ.out) hw).symm u
    obtain ⟨q, hq⟩ := Quotient.exists_rep ω
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    have hu_eq :
        cosetToOverPlace (rayStabilizer V θ.out) hw (σ : Gal(E/F) ⧸ rayStabilizer V θ.out) = u := by
      rw [← mackeyOrbitEquiv_mk, hq, Equiv.apply_symm_apply]
    let i := V.rayAct σ θ.out
    let η_i : DwRayOrbit V w :=
      @Quotient.mk _ (MulAction.orbitRel ↥(decompSubgroup F w) R) i
    refine ⟨η_i, ?_⟩
    change rayToFinFiber V hw i = Sigma.mk θ u
    let θ' := rayOrbMk V i
    have hθ : θ' = θ :=
      (@Quotient.sound _ (MulAction.orbitRel Gal(E/F) R) _ _ ⟨σ, rfl⟩).trans (Quotient.out_eq θ)
    let σ' := (exists_rayAct_out_eq V (θ := θ') (i := i) rfl).choose
    have hσ' : V.rayAct σ' θ'.out = i :=
      (exists_rayAct_out_eq V (θ := θ') (i := i) rfl).choose_spec
    change orbitPlaceAt V θ' w hw σ' = Sigma.mk θ u
    rw [orbitPlaceAt_of_eq V hθ w hw (hσ' : V.rayAct σ' θ'.out = V.rayAct σ θ.out)]
    unfold orbitPlaceAt
    rw [hu_eq]

lemma dwRayOrbitEquivFinFiber_fst {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v) (η : DwRayOrbit V w) :
    (dwRayOrbitEquivFinFiber V hw η).1 = rayOrbMk V η.out := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  let _ : MulAction ↥(decompSubgroup F w) R := MulAction.compHom R (decompSubgroup F w).subtype
  conv_lhs => rw [← Quotient.out_eq η]
  rfl

lemma dim_dwRayOrbitEquivFinFiber {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v) (η : DwRayOrbit V w) :
    V.dim (dwRayOrbitEquivFinFiber V hw η).1.out = V.dim η.out := by
  rw [dwRayOrbitEquivFinFiber_fst]
  obtain ⟨σ, hσ⟩ := exists_rayAct_out_eq V (θ := rayOrbMk V η.out) (i := η.out) rfl
  exact (V.dim_gal σ _).symm.trans (congrArg V.dim hσ)

lemma lam_dwRayOrbitEquivFinFiber {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_gal : ∀ (σ : Gal(E/F)) (i : R), lam (V.rayAct σ i) = lam i)
    {v : FinPlace F} {w : FinPlace E} (hw : w.comap (algebraMap F E) = v)
    (η : DwRayOrbit V w) :
    lam (dwRayOrbitEquivFinFiber V hw η).1.out = lam η.out := by
  rw [dwRayOrbitEquivFinFiber_fst]
  obtain ⟨σ, hσ⟩ := exists_rayAct_out_eq V (θ := rayOrbMk V η.out) (i := η.out) rfl
  exact (hlam_gal σ _).symm.trans (congrArg lam hσ)

/-- Unramified norm identity `N(𝔭_{u_η}) = N(𝔭_v)^{|η|}` on `DwRayOrbit V w`. -/
theorem absNorm_dwRayOrbitEquivFinFiber {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    (hunr : ∀ z : FinPlace E, z.comap (algebraMap F E) = v → z.relE (algebraMap F E) = 1)
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v) (η : DwRayOrbit V w) :
    (dwRayOrbitEquivFinFiber V hw η).2.1.asIdeal.absNorm =
      v.asIdeal.absNorm ^
        (letI : MulAction Gal(E/F) R := vectorRayMulAction V
        letI : MulAction ↥(decompSubgroup F w) R :=
          MulAction.compHom R (decompSubgroup F w).subtype
        (Finset.univ.filter
          (fun j : R =>
            Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card) := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  let _ : MulAction ↥(decompSubgroup F w) R :=
    MulAction.compHom R (decompSubgroup F w).subtype
  have hη_eq : Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) η.out = η :=
    Quotient.out_eq η
  let i := η.out
  let θ := rayOrbMk V i
  let H := rayStabilizer V θ.out
  let L_H := rayOrbitField V θ.out
  let σ₀ := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
  have hσ₀ : V.rayAct σ₀ θ.out = i :=
    (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose_spec
  let _ : MulAction ↥(decompSubgroup F w) (Gal(E/F) ⧸ H) :=
    MulAction.compHom (Gal(E/F) ⧸ H) (decompSubgroup F w).subtype
  have hfib_eq : dwRayOrbitEquivFinFiber V hw η =
      ⟨θ, cosetToOverPlace H hw (σ₀ : Gal(E/F) ⧸ H)⟩ := by
    rw [← hη_eq]
    rfl
  rw [hfib_eq]
  have hu_over : (cosetToOverPlace H hw (σ₀ : Gal(E/F) ⧸ H)).1.comap (algebraMap F L_H) = v := by
    simpa using mem_overPlaces.mp (cosetToOverPlace H hw (σ₀ : Gal(E/F) ⧸ H)).2
  rw [FinPlace.absNorm_relF hu_over]
  congr 1
  have hm_eq : cosetToOverPlace H hw (σ₀ : Gal(E/F) ⧸ H) =
      mackeyOrbitEquiv H hw (Quotient.mk _ (σ₀ : Gal(E/F) ⧸ H)) := rfl
  rw [hm_eq, relF_mackeyOrbitEquiv H hunr hw]
  let cosetAct : (Gal(E/F) ⧸ H) → R := fun q =>
    Quotient.liftOn' q (fun σ : Gal(E/F) => V.rayAct σ θ.out) fun a b hab => by
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      have hfix : V.rayAct (a⁻¹ * b) θ.out = θ.out := hmem
      have h1 := congrArg (V.rayAct a) hfix
      simpa [map_mul, ← mul_assoc] using h1.symm
  have hcoset_inj : Function.Injective cosetAct := by
    intro q₁ q₂ h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
    apply QuotientGroup.eq.mpr
    change V.rayAct (a⁻¹ * b) θ.out = θ.out
    have ha := congrArg (V.rayAct a⁻¹) h
    dsimp [cosetAct] at ha
    rw [map_mul, Equiv.Perm.mul_apply, ← ha, ← Equiv.Perm.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  have hcoset_dw : ∀ (d : ↥(decompSubgroup F w)) (q : Gal(E/F) ⧸ H),
      cosetAct (d • q) = V.rayAct d.1 (cosetAct q) := by
    intro d q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change V.rayAct (d.1 * a) θ.out = V.rayAct d.1 (V.rayAct a θ.out)
    rw [map_mul, Equiv.Perm.mul_apply]
  have hcoset_σ₀ : cosetAct (σ₀ : Gal(E/F) ⧸ H) = i := hσ₀
  refine Finset.card_bij (fun q _ => cosetAct q) (fun q hq => ?_)
    (fun q₁ _ q₂ _ h => hcoset_inj h) (fun j hj => ?_)
  · rw [Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨d, hd⟩ := Quotient.exact hq.2
    rw [← hη_eq]
    apply Quotient.sound
    refine ⟨d, ?_⟩
    change V.rayAct d.1 i = cosetAct q
    have h1 := congrArg cosetAct hd
    rwa [hcoset_dw, hcoset_σ₀] at h1
  · rw [Finset.mem_filter, ← hη_eq] at hj
    obtain ⟨d, hd⟩ := Quotient.exact hj.2
    refine ⟨d • (σ₀ : Gal(E/F) ⧸ H), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Quotient.sound ⟨d, rfl⟩⟩
    · rw [hcoset_dw, hcoset_σ₀]
      exact hd

/-- Equivalence between `MultiShellIndex V v` and `D_w`-invariant vectors `k : R → ℕ`. -/
def multiShellEquivDwVec {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {v : FinPlace F}
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v) :
    MultiShellIndex V v ≃
      {k : R → ℕ // ∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i} := by
  letI : MulAction Gal(E/F) R := vectorRayMulAction V
  letI : MulAction ↥(decompSubgroup F w) R :=
    MulAction.compHom R (decompSubgroup F w).subtype
  let e := dwRayOrbitEquivFinFiber V hw
  refine
    { toFun := fun κ =>
        ⟨fun i => κ (e (Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) i)),
          fun σ hσ i => by
            have hmk :
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) (V.rayAct σ i) =
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) i :=
              Quotient.sound ⟨⟨σ, hσ⟩, rfl⟩
            exact congrArg (fun η => κ (e η)) hmk⟩
      invFun := fun k p => k.1 (e.symm p).out
      left_inv := fun κ => by
        ext p
        change κ (e (Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) (e.symm p).out)) = κ p
        have hmk :
            Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) (e.symm p).out = e.symm p :=
          Quotient.out_eq (e.symm p)
        rw [hmk, Equiv.apply_symm_apply]
      right_inv := fun k => by
        apply Subtype.ext
        ext i
        change k.1 (e.symm (e (Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) i))).out =
          k.1 i
        rw [Equiv.symm_apply_apply]
        have hrel : MulAction.orbitRel ↥(decompSubgroup F w) R
            (Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) i).out i :=
          Quotient.exact (Quotient.out_eq _)
        obtain ⟨d, hd⟩ := hrel
        rw [← hd]
        exact k.2 d.1 d.2 i }

/-- At any place `v ∉ S`, `localShellAllowed V M_mult S v κ` equals `1` if and only if the
corresponding `D_w`-invariant vector `multiShellEquivDwVec V hw κ` lies in `M_mult`. -/
lemma localShellAllowed_unramified_eq {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ}
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} {v : FinPlace F} (hv : (.fin v : Place F) ∉ S)
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v)
    (κ : MultiShellIndex V v) :
    localShellAllowed V M_mult S v κ =
      if (multiShellEquivDwVec V hw κ).1 ∈ M_mult then 1 else 0 := by
  unfold localShellAllowed
  rw [ite_eq_right hv]
  have hk_eq : (multiShellEquivDwVec V hw κ).1 = localShellBoundaryMult V w hw κ := rfl
  rw [hk_eq]
  have hiff :
      (∀ (z : FinPlace E) (hz : z.comap (algebraMap F E) = v),
        localShellBoundaryMult V z hz κ ∈ M_mult) ↔
      localShellBoundaryMult V w hw κ ∈ M_mult := by
    refine ⟨fun hall => hall w hw, fun hmem z hz => ?_⟩
    obtain ⟨τ, rfl⟩ := FinPlace.exists_smul (K := F) (L := E) (hw.trans hz.symm)
    have hfun : localShellBoundaryMult V (τ • w) hz κ =
        fun i => localShellBoundaryMult V w hw κ (V.rayAct τ⁻¹ i) :=
      funext (localShellBoundaryMult_smul V hw τ κ)
    rw [hfun]
    exact hM.galois_invariant τ hmem
  by_cases hm : localShellBoundaryMult V w hw κ ∈ M_mult
  · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]

/-- Exact unramified expansion of `unitFinFourierFactor` over `D_w`-invariant vectors in `M_mult`. -/
theorem unitFinFourierFactor_unramified_eq {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ}
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (lam : R → ℝ) {S : Set (Place F)} {v : FinPlace F} (hv : (.fin v : Place F) ∉ S)
    (s : ℂ) (ξ : VectorGroupPoint V) :
    let w := chosenPlaceAbove F E v
    let hw := chosenPlaceAbove_comap F E v
    let e := dwRayOrbitEquivFinFiber V hw
    unitFinFourierFactor V lam M_mult S s ξ v =
      ∑' k : {k : R → ℕ // k ∈ M_mult ∧
          ∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i},
        ∏ η : DwRayOrbit V w,
          (normShellFourier (e η).2.1
            (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
              (vectorGroupOrbitEquiv V ξ (e η).1 j)) (k.1 η.out) *
            (((e η).2.1.asIdeal.absNorm : ℂ) ^
              (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s))) := by
  intro w hw e
  unfold unitFinFourierFactor
  rw [← (multiShellEquivDwVec V hw).symm.tsum_eq]
  simp_rw [localShellAllowed_unramified_eq V hM hv hw, Equiv.apply_symm_apply]
  let DwAll := {k : R → ℕ // ∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i}
  let DwSub := {k : R → ℕ // k ∈ M_mult ∧
    ∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i}
  let g : DwAll → ℂ := fun k =>
    ∏ η : DwRayOrbit V w,
      (normShellFourier (e η).2.1
        (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
          (vectorGroupOrbitEquiv V ξ (e η).1 j)) (k.1 η.out) *
        (((e η).2.1.asIdeal.absNorm : ℂ) ^
          (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s)))
  let S_sub : Set DwAll := {k : DwAll | k.1 ∈ M_mult}
  have hterm_eq : ∀ k : DwAll,
      ((if k.1 ∈ M_mult then (1 : ℝ) else 0 : ℝ) : ℂ) *
        (∏ p : FinFiberIdx V v,
          (normShellFourier p.2.1
            (fun j => algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
              (vectorGroupOrbitEquiv V ξ p.1 j))
            ((multiShellEquivDwVec V hw).symm k p) *
            ((p.2.1.asIdeal.absNorm : ℂ) ^
              (-((((multiShellEquivDwVec V hw).symm k p : ℝ) * lam p.1.out : ℝ) : ℂ) * s)))) =
      S_sub.indicator g k := by
    intro k
    have hprod :
        (∏ p : FinFiberIdx V v,
          (normShellFourier p.2.1
            (fun j => algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
              (vectorGroupOrbitEquiv V ξ p.1 j))
            ((multiShellEquivDwVec V hw).symm k p) *
            ((p.2.1.asIdeal.absNorm : ℂ) ^
              (-((((multiShellEquivDwVec V hw).symm k p : ℝ) * lam p.1.out : ℝ) : ℂ) * s)))) =
        g k := by
      rw [← e.prod_comp]
      refine Finset.prod_congr rfl fun η _ => ?_
      have hk_val : (multiShellEquivDwVec V hw).symm k (e η) = k.1 η.out := by
        change k.1 (e.symm (e η)).out = k.1 η.out
        rw [Equiv.symm_apply_apply]
      rw [hk_val]
    rw [hprod]
    by_cases hm : k.1 ∈ M_mult
    · have hm' : k ∈ S_sub := hm
      rw [ite_eq_left hm, Complex.ofReal_one, one_mul, Set.indicator_of_mem hm']
    · have hm' : k ∉ S_sub := hm
      rw [ite_eq_right hm, Complex.ofReal_zero, zero_mul, Set.indicator_of_notMem hm']
  rw [funext hterm_eq, ← tsum_subtype S_sub g]
  let e_sub : DwSub ≃ ↥S_sub :=
    { toFun := fun k => ⟨⟨k.1, k.2.2⟩, k.2.1⟩
      invFun := fun k => ⟨k.1.1, k.2, k.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e_sub.tsum_eq (fun x : ↥S_sub => g x.1)).symm

/-! ### Exact Match `unitFinFourierFactor V lam M_mult S (a : ℂ) 0 v = finLocalHeightIntegral` -/

private lemma hasSum_fin_complex_prod :
    ∀ (m : ℕ) (g : Fin m → ℕ → ℂ),
      (∀ i : Fin m, Summable fun k : ℕ => ‖g i k‖) →
      HasSum (fun f : Fin m → ℕ => ∏ i : Fin m, g i (f i))
        (∏ i : Fin m, ∑' k : ℕ, g i k) := by
  intro m
  induction m with
  | zero =>
    intro g _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have h := hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℂ))
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h
  | succ m ih =>
    intro g hg
    rw [Fin.prod_univ_succ]
    let f₁ : ℕ → ℂ := g 0
    let f₂ : (Fin m → ℕ) → ℂ := fun c => ∏ i : Fin m, g i.succ (c i)
    have h0 : HasSum f₁ (∑' k : ℕ, g 0 k) := (hg 0).of_norm.hasSum
    have htail : HasSum f₂ (∏ i : Fin m, ∑' k : ℕ, g i.succ k) :=
      ih (fun i => g i.succ) (fun i => hg i.succ)
    have htail_norm : Summable fun c : Fin m → ℕ => ‖f₂ c‖ := by
      have hprod_norm := ih (fun i k => (‖g i.succ k‖ : ℂ))
        (fun i => by simpa using hg i.succ)
      have hreal : Summable fun c : Fin m → ℕ => ∏ i : Fin m, ‖g i.succ (c i)‖ := by
        have hre := (Complex.continuous_re.tendsto _).comp hprod_norm
        have hre' : Tendsto (fun S : Finset (Fin m → ℕ) =>
            ∑ c ∈ S, ∏ i : Fin m, ‖g i.succ (c i)‖) atTop
            (𝓝 ((∏ i : Fin m, ∑' k : ℕ, (‖g i.succ k‖ : ℂ)).re)) := by
          refine hre.congr fun S => ?_
          change ((∑ c ∈ S, ∏ i : Fin m, (‖g i.succ (c i)‖ : ℂ))).re = _
          push_cast [← Complex.ofReal_prod, ← Complex.ofReal_sum]
          exact Complex.ofReal_re _
        exact ⟨_, hre'⟩
      refine hreal.congr fun c => ?_
      dsimp only [f₂]
      exact (norm_prod _ _).symm
    have hsum_prod : Summable (fun p : ℕ × (Fin m → ℕ) => f₁ p.1 * f₂ p.2) :=
      summable_mul_of_summable_norm (f := f₁) (g := f₂) (hg 0) htail_norm
    have hmul : HasSum (fun p : ℕ × (Fin m → ℕ) => f₁ p.1 * f₂ p.2)
        ((∑' k : ℕ, g 0 k) * ∏ i : Fin m, ∑' k : ℕ, g i.succ k) :=
      HasSum.mul (f := f₁) (g := f₂) h0 htail hsum_prod
    let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
      Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℕ) 0
    rw [← e.hasSum_iff]
    refine hmul.congr_fun fun ⟨k, c⟩ => ?_
    dsimp only [Function.comp_apply, e, f₁, f₂]
    symm
    have ha0 : Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℕ) 0 (k, c) 0 = k :=
      Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) => ℕ) 0 k c
    have has : ∀ i : Fin m,
        Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℕ) 0 (k, c) i.succ = c i :=
      fun i => Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℕ) 0 k c i
    rw [Fin.prod_univ_succ, ha0]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [has i]

private lemma tsum_fintype_complex_prod {Ι : Type*} [Fintype Ι]
    (g : Ι → ℕ → ℂ) (hg : ∀ p : Ι, Summable fun k : ℕ => ‖g p k‖) :
    (∑' κ : Ι → ℕ, ∏ p : Ι, g p (κ p)) = ∏ p : Ι, ∑' k : ℕ, g p k := by
  let e : Ι ≃ Fin (Fintype.card Ι) := Fintype.equivFin Ι
  have hfin := hasSum_fin_complex_prod (Fintype.card Ι) (fun i => g (e.symm i))
    (fun i => hg (e.symm i))
  have hprod_eq : (∏ i : Fin (Fintype.card Ι), ∑' k : ℕ, g (e.symm i) k) =
      ∏ p : Ι, ∑' k : ℕ, g p k :=
    e.symm.prod_comp (fun p => ∑' k : ℕ, g p k)
  rw [hprod_eq] at hfin
  let ef : (Ι → ℕ) ≃ (Fin (Fintype.card Ι) → ℕ) := Equiv.piCongrLeft' (fun _ => ℕ) e
  have hsum : HasSum (fun κ : Ι → ℕ => ∏ p : Ι, g p (κ p)) (∏ p : Ι, ∑' k : ℕ, g p k) := by
    refine (ef.hasSum_iff.mpr hfin).congr_fun fun κ => ?_
    symm
    exact e.symm.prod_comp (fun p => g p (κ p))
  exact hsum.tsum_eq

/-- Isolated 1-place unrestricted zero-frequency geometric shell series evaluation (free of
`BoundaryRayOrbit` types). -/
lemma one_le_finset_prod_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 1 ≤ f a) : 1 ≤ ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ b ∈ s, f b := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    nlinarith

lemma localZeroFreqGeomSum {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) {n m_i : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m_i)
    {lam_i a : ℝ} (hal : lam_i * a = (n : ℝ) + (m_i : ℝ)⁻¹) :
    let g : ℕ → ℂ := fun k =>
      normShellFourier u (0 : Fin n → (Place.fin u).Completion) k *
        ((u.asIdeal.absNorm : ℂ) ^ (-(((k : ℝ) * lam_i : ℝ) : ℂ) * (a : ℂ)))
    Summable (fun k : ℕ => ‖g k‖) ∧
      (∑' k : ℕ, g k) =
        (((1 + (1 - (u.asIdeal.absNorm : ℝ) ^ (-(n : ℝ))) *
          ((u.asIdeal.absNorm : ℝ) ^ (-(m_i : ℝ)⁻¹)) /
          (1 - (u.asIdeal.absNorm : ℝ) ^ (-(m_i : ℝ)⁻¹))) : ℝ) : ℂ) ∧
      1 ≤ 1 + (1 - (u.asIdeal.absNorm : ℝ) ^ (-(n : ℝ))) *
        ((u.asIdeal.absNorm : ℝ) ^ (-(m_i : ℝ)⁻¹)) /
        (1 - (u.asIdeal.absNorm : ℝ) ^ (-(m_i : ℝ)⁻¹)) := by
  intro g
  let q_nat := u.asIdeal.absNorm
  let q_r : ℝ := (q_nat : ℝ)
  have hq1 : 1 < q_r := by
    dsimp [q_r, q_nat]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm u
  have hq_pos : 0 < q_r := zero_lt_one.trans hq1
  let r_p : ℝ := q_r ^ (-(m_i : ℝ)⁻¹)
  let c_p : ℝ := 1 - q_r ^ (-(n : ℝ))
  have hm_pos : (0 : ℝ) < (m_i : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr0 : 0 ≤ r_p := Real.rpow_nonneg hq_pos.le _
  have hr1 : r_p < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_neg_of_pos (inv_pos.mpr hm_pos))
  have hc0 : 0 ≤ c_p := by
    dsimp [c_p]
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_neg_of_pos hn_pos)]
  let gr : ℕ → ℝ := fun k => if k = 0 then 1 else c_p * r_p ^ k
  have hgr_nn : ∀ k, 0 ≤ gr k := fun k => by
    dsimp [gr]; split_ifs <;> positivity
  have hg_real : ∀ k : ℕ, g k = (gr k : ℂ) := by
    intro k
    cases k with
    | zero =>
      dsimp only [g, gr]
      rw [normShellFourier_zero_freq_zero]
      simp
    | succ k =>
      dsimp only [g, gr]
      rw [normShellFourier_zero_freq_succ, ite_eq_right (Nat.succ_ne_zero k)]
      have hcpow :
          ((q_nat : ℂ) ^ (-((((k + 1 : ℕ) : ℝ) * lam_i : ℝ) : ℂ) * (a : ℂ))) =
            ((q_r ^ (-(((k + 1 : ℕ) : ℝ) * ((n : ℝ) + (m_i : ℝ)⁻¹))) : ℝ) : ℂ) := by
        have hexp : -((((k + 1 : ℕ) : ℝ) * lam_i : ℝ) : ℂ) * (a : ℂ) =
            (((-(((k + 1 : ℕ) : ℝ) * (lam_i * a))) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hexp, hal]
        dsimp only [q_r]
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hq_pos.le]
      change (((q_nat : ℂ) ^ ((k + 1) * n) - (q_nat : ℂ) ^ (k * n)) *
        ((q_nat : ℂ) ^ (-((((k + 1 : ℕ) : ℝ) * lam_i : ℝ) : ℂ) * (a : ℂ)))) = _
      rw [hcpow]
      have hsub_cast :
          ((q_nat : ℂ) ^ ((k + 1) * n) - (q_nat : ℂ) ^ (k * n)) =
            (((q_r ^ ((k + 1) * n) - q_r ^ (k * n)) : ℝ) : ℂ) := by
        dsimp only [q_r]; push_cast; rfl
      rw [hsub_cast, ← Complex.ofReal_mul]
      congr 1
      dsimp only [c_p, r_p]
      have hsub_rpow :
          q_r ^ ((k + 1) * n) - q_r ^ (k * n) =
            c_p * q_r ^ (((k + 1 : ℕ) : ℝ) * (n : ℝ)) := by
        dsimp only [c_p]
        rw [sub_mul, one_mul, ← Real.rpow_add hq_pos, ← Real.rpow_natCast, ← Real.rpow_natCast]
        congr 2 <;> (push_cast; ring)
      rw [hsub_rpow]
      dsimp only [c_p]
      rw [mul_assoc, ← Real.rpow_add hq_pos, ← Real.rpow_natCast (q_r ^ _),
        ← Real.rpow_mul hq_pos.le]
      congr 2
      ring
  have hgr_sum : HasSum gr (1 + c_p * r_p / (1 - r_p)) := by
    have hshift : HasSum (fun k : ℕ => gr (k + 1)) (c_p * r_p * (1 - r_p)⁻¹) := by
      have heq : (fun k : ℕ => gr (k + 1)) = fun k : ℕ => (c_p * r_p) * r_p ^ k := by
        funext k
        change (if k + 1 = 0 then 1 else c_p * r_p ^ (k + 1)) = (c_p * r_p) * r_p ^ k
        rw [ite_eq_right (Nat.succ_ne_zero k), pow_succ]
        ring
      rw [heq]
      exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left (c_p * r_p)
    rw [div_eq_mul_inv]
    have hsub_sum : c_p * r_p * (1 - r_p)⁻¹ =
        (1 + c_p * r_p * (1 - r_p)⁻¹) - ∑ i ∈ Finset.range 1, gr i := by
      rw [Finset.sum_range_one]
      have hgr0 : gr 0 = 1 := rfl
      rw [hgr0]; ring
    rw [hsub_sum] at hshift
    exact (hasSum_nat_add_iff' (f := gr) 1).mp hshift
  have hnorm_eq : (fun k : ℕ => ‖g k‖) = gr := by
    funext k
    rw [hg_real k, Complex.norm_of_nonneg (hgr_nn k)]
  refine ⟨hnorm_eq ▸ hgr_sum.summable, ?_, ?_⟩
  · simp_rw [hg_real]
    exact (Complex.ofRealCLM.hasSum hgr_sum).tsum_eq
  · have hdiv_nn : 0 ≤ c_p * r_p / (1 - r_p) :=
      div_nonneg (mul_nonneg hc0 hr0) (sub_nonneg.mpr hr1.le)
    dsimp only [c_p, r_p, q_r, q_nat] at hdiv_nn
    linarith

/-- Exact agreement of `unitFinFourierFactor` at `(s = a, ξ = 0)` with Moerman's local height
integral `finLocalHeightIntegral V m M_mult S v ≥ 1` at EVERY finite place `v : FinPlace F`
(both `v ∈ S` and unramified `v ∉ S`). -/
theorem unitFinFourierFactor_at_a_zero {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_bad : vectorBadPlaces F E ≤ S) (v : FinPlace F) :
    unitFinFourierFactor V lam M_mult S (a : ℂ) 0 v =
      (finLocalHeightIntegral V m M_mult S v : ℂ) ∧
    1 ≤ finLocalHeightIntegral V m M_mult S v := by
  by_cases hv : (.fin v : Place F) ∈ S
  · have hallow : ∀ κ : MultiShellIndex V v, localShellAllowed V M_mult S v κ = 1 := by
      intro κ; unfold localShellAllowed; exact ite_eq_left hv
    let g : FinFiberIdx V v → ℕ → ℂ := fun p k =>
      normShellFourier p.2.1 (0 : Fin (V.dim p.1.out) → (Place.fin p.2.1).Completion) k *
        ((p.2.1.asIdeal.absNorm : ℂ) ^ (-(((k : ℝ) * lam p.1.out : ℝ) : ℂ) * (a : ℂ)))
    have hg_all : ∀ p : FinFiberIdx V v,
        Summable (fun k : ℕ => ‖g p k‖) ∧
        (∑' k : ℕ, g p k) =
          (((1 + (1 - (p.2.1.asIdeal.absNorm : ℝ) ^ (-(V.dim p.1.out : ℝ))) *
            ((p.2.1.asIdeal.absNorm : ℝ) ^ (-(m p.1.out : ℝ)⁻¹)) /
            (1 - (p.2.1.asIdeal.absNorm : ℝ) ^ (-(m p.1.out : ℝ)⁻¹))) : ℝ) : ℂ) ∧
        1 ≤ 1 + (1 - (p.2.1.asIdeal.absNorm : ℝ) ^ (-(V.dim p.1.out : ℝ))) *
          ((p.2.1.asIdeal.absNorm : ℝ) ^ (-(m p.1.out : ℝ)⁻¹)) /
          (1 - (p.2.1.asIdeal.absNorm : ℝ) ^ (-(m p.1.out : ℝ)⁻¹)) := by
      intro p
      refine localZeroFreqGeomSum p.2.1 (V.dim_pos p.1.out) (hm_pos p.1.out) ?_
      have h := h_pol.2.2.2 p.1.out
      unfold logAnticanonicalWeights at h
      linarith
    have hunit :
        unitFinFourierFactor V lam M_mult S (a : ℂ) 0 v =
          ∏ p : FinFiberIdx V v, ∑' k : ℕ, g p k := by
      unfold unitFinFourierFactor
      have h0 : ∀ (p : FinFiberIdx V v) (j : Fin (V.dim p.1.out)),
          algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
            (vectorGroupOrbitEquiv V 0 p.1 j) = 0 := fun _ _ => by
        rw [vectorGroupOrbitEquiv_zero, map_zero]
      simp_rw [hallow, Complex.ofReal_one, one_mul, h0]
      exact tsum_fintype_complex_prod g fun p => (hg_all p).1
    rw [hunit]
    simp_rw [(hg_all _).2.1]
    unfold finLocalHeightIntegral
    rw [ite_eq_left hv, finprod_eq_prod_of_fintype, Fintype.prod_sigma]
    have hfin_eq : ∀ θ : BoundaryRayOrbit V,
        (∏ᶠ u : FinPlace (rayOrbitField V θ.out),
          if FinPlace.comap (algebraMap F (rayOrbitField V θ.out)) u = v then
            1 + (1 - (u.asIdeal.absNorm : ℝ) ^ (-(V.dim θ.out : ℝ))) *
              ((u.asIdeal.absNorm : ℝ) ^ (-(m θ.out : ℝ)⁻¹)) /
              (1 - (u.asIdeal.absNorm : ℝ) ^ (-(m θ.out : ℝ)⁻¹))
          else 1) =
        ∏ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
          (1 + (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-(V.dim θ.out : ℝ))) *
            ((u.1.asIdeal.absNorm : ℝ) ^ (-(m θ.out : ℝ)⁻¹)) /
            (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-(m θ.out : ℝ)⁻¹))) := by
      intro θ
      let S_u := overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := S_u) (fun u hu => by
        rw [Function.mem_mulSupport] at hu
        rw [Finset.mem_coe, mem_overPlaces, Finset.mem_singleton]
        by_contra hne
        exact hu (ite_eq_right hne)),
        ← S_u.prod_attach]
      refine Finset.prod_congr rfl fun u _ => ?_
      have huv : u.1.comap (algebraMap F (rayOrbitField V θ.out)) = v := by
        simpa using mem_overPlaces.mp u.2
      exact ite_eq_left huv
    simp_rw [hfin_eq]
    refine ⟨?_, ?_⟩
    · simp_rw [← Complex.ofReal_prod]
    · exact one_le_finset_prod_real _ _ fun θ _ =>
        one_le_finset_prod_real _ _ fun u _ => (hg_all ⟨θ, u⟩).2.2
  · have hunr := unramified_of_notMem_S hS_bad hv
    let w := chosenPlaceAbove F E v
    have hw := chosenPlaceAbove_comap F E v
    let e := dwRayOrbitEquivFinFiber V hw
    rw [unitFinFourierFactor_unramified_eq V hM lam hv (a : ℂ) 0]
    unfold finLocalHeightIntegral
    rw [ite_eq_right hv]
    let _ : MulAction Gal(E/F) R := vectorRayMulAction V
    let _ : MulAction ↥(decompSubgroup F w) R :=
      MulAction.compHom R (decompSubgroup F w).subtype
    let DwSub := {k : R → ℕ // k ∈ M_mult ∧
      ∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i}
    let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
    have hqv_pos : 0 < q_v :=
      Nat.cast_pos.mpr (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
    have hqv_gt1 : 1 < q_v :=
      Nat.one_lt_cast.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    let term_r : DwSub → ℝ := fun k =>
      (∏ᶠ η : DwRayOrbit V w,
        if 1 ≤ k.1 η.out then
          let orbCard : ℕ :=
            (Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card
          1 - q_v ^ (-((orbCard * V.dim η.out : ℕ) : ℝ))
        else 1) *
      q_v ^ (-∑ i : R, (k.1 i : ℝ) / (m i : ℝ))
    have hterm_eq : ∀ k : DwSub,
        (∏ η : DwRayOrbit V w,
          (normShellFourier (e η).2.1
            (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
              (vectorGroupOrbitEquiv V 0 (e η).1 j)) (k.1 η.out) *
            (((e η).2.1.asIdeal.absNorm : ℂ) ^
              (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * (a : ℂ))))) =
        (term_r k : ℂ) := by
      intro k
      dsimp only [term_r]
      rw [finprod_eq_prod_of_fintype]
      have h0 : ∀ (η : DwRayOrbit V w),
          (fun j : Fin (V.dim (e η).1.out) =>
            algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
              (vectorGroupOrbitEquiv V 0 (e η).1 j)) = 0 := fun _ => by
        funext j
        rw [vectorGroupOrbitEquiv_zero, map_zero, Pi.zero_apply]
      rw [Finset.prod_congr rfl fun η _ => by rw [h0 η]]
      have hfac_η : ∀ η : DwRayOrbit V w,
          normShellFourier (e η).2.1 (0 : Fin (V.dim (e η).1.out) → _) (k.1 η.out) *
            (((e η).2.1.asIdeal.absNorm : ℂ) ^
              (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * (a : ℂ))) =
          (((if 1 ≤ k.1 η.out then
              let orbCard : ℕ :=
                (Finset.univ.filter
                  (fun j : R =>
                    Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card
              1 - q_v ^ (-((orbCard * V.dim η.out : ℕ) : ℝ))
            else 1) *
            q_v ^ (-(((Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
              (k.1 η.out : ℝ) / (m η.out : ℝ))) : ℝ) : ℂ) := by
        intro η
        let orbCard : ℕ :=
          (Finset.univ.filter
            (fun j : R =>
              Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card
        have habs : (e η).2.1.asIdeal.absNorm = v.asIdeal.absNorm ^ orbCard :=
          absNorm_dwRayOrbitEquivFinFiber V hunr hw η
        have hdim_η : V.dim (e η).1.out = V.dim η.out := dim_dwRayOrbitEquivFinFiber V hw η
        have hlam_η : lam (e η).1.out = lam η.out := lam_dwRayOrbitEquivFinFiber V h_pol.2.2.1 hw η
        have hal : lam η.out * a = (V.dim η.out : ℝ) + (m η.out : ℝ)⁻¹ := by
          have h := h_pol.2.2.2 η.out
          unfold logAnticanonicalWeights at h
          linarith
        cases hk_η : k.1 η.out with
        | zero =>
          rw [normShellFourier_zero_freq_zero, ite_eq_right (by omega : ¬ 1 ≤ 0)]
          rw [Nat.cast_zero, zero_mul, Complex.ofReal_zero, neg_zero, zero_mul,
            Complex.cpow_zero, mul_one, mul_zero, zero_div, neg_zero, Real.rpow_zero,
            one_mul, Complex.ofReal_one]
        | succ r =>
          rw [normShellFourier_zero_freq_succ, ite_eq_left (Nat.succ_le_succ (Nat.zero_le r))]
          rw [habs, hdim_η, hlam_η]
          have hqu_pos : (0 : ℝ) < ((v.asIdeal.absNorm ^ orbCard : ℕ) : ℝ) := by
            rw [Nat.cast_pow]; exact pow_pos hqv_pos orbCard
          have hcpow :
              (((v.asIdeal.absNorm ^ orbCard : ℕ) : ℂ) ^
                (-((((r + 1 : ℕ) : ℝ) * lam η.out : ℝ) : ℂ) * (a : ℂ))) =
              ((((v.asIdeal.absNorm ^ orbCard : ℕ) : ℝ) ^
                (-(((r + 1 : ℕ) : ℝ) * ((V.dim η.out : ℝ) + (m η.out : ℝ)⁻¹))) : ℝ) : ℂ) := by
            have hexp : -((((r + 1 : ℕ) : ℝ) * lam η.out : ℝ) : ℂ) * (a : ℂ) =
                (((-(((r + 1 : ℕ) : ℝ) * (lam η.out * a))) : ℝ) : ℂ) := by
              push_cast; ring
            rw [hexp, hal, ← Complex.ofReal_natCast, Complex.ofReal_cpow hqu_pos.le]
          rw [hcpow]
          have hsub_c :
              (((v.asIdeal.absNorm ^ orbCard : ℕ) : ℂ) ^ ((r + 1) * V.dim η.out) -
                ((v.asIdeal.absNorm ^ orbCard : ℕ) : ℂ) ^ (r * V.dim η.out)) =
              ((((v.asIdeal.absNorm ^ orbCard : ℕ) : ℝ) ^ ((r + 1) * V.dim η.out) -
                ((v.asIdeal.absNorm ^ orbCard : ℕ) : ℝ) ^ (r * V.dim η.out) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hsub_c, ← Complex.ofReal_mul]
          congr 1
          dsimp only [q_v]
          rw [Nat.cast_pow, ← Real.rpow_natCast (v.asIdeal.absNorm : ℝ) orbCard,
            ← Real.rpow_natCast _ ((r + 1) * V.dim η.out),
            ← Real.rpow_natCast _ (r * V.dim η.out),
            ← Real.rpow_mul hqv_pos.le, ← Real.rpow_mul hqv_pos.le, ← Real.rpow_mul hqv_pos.le]
          have hdiff_eq :
              (v.asIdeal.absNorm : ℝ) ^ ((orbCard : ℝ) * (((r + 1) * V.dim η.out : ℕ) : ℝ)) -
                (v.asIdeal.absNorm : ℝ) ^ ((orbCard : ℝ) * ((r * V.dim η.out : ℕ) : ℝ)) =
              (1 - (v.asIdeal.absNorm : ℝ) ^ (-((orbCard * V.dim η.out : ℕ) : ℝ))) *
                (v.asIdeal.absNorm : ℝ) ^ ((orbCard : ℝ) * (((r + 1) * V.dim η.out : ℕ) : ℝ)) := by
            rw [sub_mul, one_mul, ← Real.rpow_add hqv_pos]
            congr 2
            push_cast; ring
          rw [hdiff_eq, mul_assoc, ← Real.rpow_add hqv_pos]
          congr 2
          push_cast
          ring
      rw [Finset.prod_congr rfl fun η _ => hfac_η η, ← Complex.ofReal_prod, Finset.prod_mul_distrib]
      congr 1
      congr 1
      have hprod_rpow :
          (∏ η : DwRayOrbit V w,
            q_v ^ (-(((Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
              (k.1 η.out : ℝ) / (m η.out : ℝ)))) =
          q_v ^ (∑ η : DwRayOrbit V w,
            (-(((Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
              (k.1 η.out : ℝ) / (m η.out : ℝ)))) := by
        clear hfac_η
        induction (Finset.univ : Finset (DwRayOrbit V w)) using Finset.induction_on with
        | empty => rw [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero]
        | @insert η₀ s hη ih =>
          rw [Finset.prod_insert hη, Finset.sum_insert hη, Real.rpow_add hqv_pos, ih]
      rw [hprod_rpow]
      congr 1
      rw [Finset.sum_neg_distrib, neg_inj]
      rw [← Finset.sum_fiberwise Finset.univ
        (fun j : R => Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j)
        (fun j : R => (k.1 j : ℝ) / (m j : ℝ))]
      refine Finset.sum_congr rfl fun η _ => ?_
      calc
        ((Finset.univ.filter
            (fun j : R =>
              Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
            (k.1 η.out : ℝ) / (m η.out : ℝ)
            = ∑ _j ∈ Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η),
                (k.1 η.out : ℝ) / (m η.out : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
        _ = ∑ j ∈ Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η),
              (k.1 j : ℝ) / (m j : ℝ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_filter] at hj
              have hrel : MulAction.orbitRel ↥(decompSubgroup F w) R j η.out :=
                Quotient.exact (hj.2.trans (Quotient.out_eq η).symm)
              obtain ⟨d, hd⟩ := hrel
              have hkj : k.1 j = k.1 η.out := by
                rw [← hd]; exact k.2.2 d.1 d.2 η.out
              have hmj : m j = m η.out := by
                rw [← hd]; exact hm_gal d.1 η.out
              rw [hkj, hmj]
    rw [tsum_congr hterm_eq]
    have hterm_nn : ∀ k : DwSub, 0 ≤ term_r k := by
      intro k
      dsimp only [term_r]
      rw [finprod_eq_prod_of_fintype]
      refine mul_nonneg (Finset.prod_nonneg fun η _ => ?_) (Real.rpow_nonneg hqv_pos.le _)
      split_ifs with h1
      · have horb_pos : 0 < (Finset.univ.filter
            (fun j : R =>
              Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card :=
          Finset.card_pos.mpr ⟨η.out, (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq η⟩)⟩
        have hprod_pos : (0 : ℝ) < ((_ * V.dim η.out : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos horb_pos (V.dim_pos η.out))
        linarith [Real.rpow_lt_one_of_one_lt_of_neg hqv_gt1 (neg_neg_of_pos hprod_pos)]
      · exact zero_le_one
    have hsum_r : Summable term_r := by
      let r_i : R → ℝ := fun i => q_v ^ (-(m i : ℝ)⁻¹)
      have hr0 : ∀ i, 0 ≤ r_i i := fun _ => Real.rpow_nonneg hqv_pos.le _
      have hr1 : ∀ i, r_i i < 1 := fun i =>
        Real.rpow_lt_one_of_one_lt_of_neg hqv_gt1
          (neg_neg_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (hm_pos i))))
      have hgeom := ((hasSum_fintype_geometric r_i hr0 hr1).summable).comp_injective
        (fun (k₁ k₂ : DwSub) (h : k₁.1 = k₂.1) => Subtype.ext h)
      refine Summable.of_nonneg_of_le hterm_nn (fun k => ?_) hgeom
      dsimp only [term_r, Function.comp_apply]
      rw [finprod_eq_prod_of_fintype]
      have hprod_le1 :
          (∏ η : DwRayOrbit V w,
            if 1 ≤ k.1 η.out then
              1 - q_v ^ (-(((Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card *
                V.dim η.out : ℕ) : ℝ))
            else 1) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun η _ => ?_) (fun η _ => ?_)
        · split_ifs
          · have horb_pos : 0 < (Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card :=
              Finset.card_pos.mpr ⟨η.out, (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq η⟩)⟩
            have hprod_pos : (0 : ℝ) < ((_ * V.dim η.out : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (Nat.mul_pos horb_pos (V.dim_pos η.out))
            linarith [Real.rpow_lt_one_of_one_lt_of_neg hqv_gt1 (neg_neg_of_pos hprod_pos)]
          · exact zero_le_one
        · split_ifs
          · linarith [Real.rpow_nonneg hqv_pos.le
              (-(((Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card *
                V.dim η.out : ℕ) : ℝ))]
          · exact le_rfl
      calc
        _ ≤ 1 * q_v ^ (-∑ i : R, (k.1 i : ℝ) / (m i : ℝ)) :=
            mul_le_mul_of_nonneg_right hprod_le1 (Real.rpow_nonneg hqv_pos.le _)
        _ = ∏ i : R, (r_i i) ^ (k.1 i) := by
            rw [one_mul]
            dsimp only [r_i]
            have hrew : ∀ i : R, (q_v ^ (-(m i : ℝ)⁻¹)) ^ (k.1 i) =
                q_v ^ (-((k.1 i : ℝ) / (m i : ℝ))) := fun i => by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hqv_pos.le]
              congr 1; ring
            simp_rw [hrew]
            rw [← Finset.sum_neg_distrib]
            induction (Finset.univ : Finset R) using Finset.induction_on with
            | empty => rw [Finset.sum_empty, Finset.prod_empty, Real.rpow_zero]
            | @insert i₀ s hi₀ ih =>
              rw [Finset.sum_insert hi₀, Finset.prod_insert hi₀, Real.rpow_add hqv_pos, ih]
    refine ⟨(Complex.ofRealCLM.hasSum hsum_r.hasSum).tsum_eq, ?_⟩
    let k0 : DwSub := ⟨0, hM.zero_mem, fun _ _ _ => rfl⟩
    have hk0_eq : term_r k0 = 1 := by
      dsimp only [term_r, k0]
      rw [finprod_eq_prod_of_fintype]
      have hp1 : (∏ η : DwRayOrbit V w,
          if 1 ≤ (0 : R → ℕ) η.out then
            1 - q_v ^ (-(((Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card *
              V.dim η.out : ℕ) : ℝ))
          else 1) = 1 := Finset.prod_eq_one fun _ _ => rfl
      have hs0 : (∑ i : R, ((0 : R → ℕ) i : ℝ) / (m i : ℝ)) = 0 :=
        Finset.sum_eq_zero fun _ _ => by rw [Pi.zero_apply, Nat.cast_zero, zero_div]
      rw [hp1, hs0, neg_zero, Real.rpow_zero, mul_one]
    exact hk0_eq.symm.le.trans (Summable.le_tsum hsum_r k0 fun k _ => hterm_nn k)


/-! ## 4. Global Block-Cover Factorization of `globalVectorFourier` and `L¹` Integrability -/

instance instCountableFinPlace (K : Type*) [Field K] [NumberField K] :
    Countable (FinPlace K) :=
  Function.Injective.countable (f := Place.fin (K := K)) fun _ _ => Place.fin.inj

private lemma finset_prod_pow_real {α : Type*} (s : Finset α) (f : α → ℝ) (n : ℕ) :
    (∏ a ∈ s, f a ^ n) = (∏ a ∈ s, f a) ^ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, mul_pow]

/-- Exact infinite-product evaluation `∏' v : FinPlace F, localFinSubringVol V v = tamagawaDiscrFactor V`,
obtained by grouping the finite places `u` of each `E_θ` into fibers above `v : FinPlace F` and
applying `prod_orbit_finPlace_dx_subring_eq_tamagawaDiscrFactor`. -/
theorem hasProd_localFinSubringVol_tamagawaDiscrFactor
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    HasProd (localFinSubringVol V) (tamagawaDiscrFactor V) := by
  have hfin_θ : ∀ θ : BoundaryRayOrbit V,
      {u : FinPlace (rayOrbitField V θ.out) |
        (Place.fin u).dx (Metric.closedBall 0 1) ≠ 1}.Finite :=
    fun _ => Place.eventually_dx
  choose B_θ hB_θ using fun θ => (hfin_θ θ).exists_finset_coe
  let T₀ : Finset (FinPlace F) :=
    Finset.univ.biUnion fun θ : BoundaryRayOrbit V =>
      (B_θ θ).image (FinPlace.comap (algebraMap F (rayOrbitField V θ.out)))
  have hunit_outside : ∀ (θ : BoundaryRayOrbit V) (u : FinPlace (rayOrbitField V θ.out)),
      u.comap (algebraMap F (rayOrbitField V θ.out)) ∉ T₀ →
      (Place.fin u).dx.real (Metric.closedBall 0 1) = 1 := by
    intro θ u hu_not
    have hu_not_B : u ∉ B_θ θ := by
      intro huB
      apply hu_not
      rw [Finset.mem_biUnion]
      exact ⟨θ, Finset.mem_univ θ, Finset.mem_image_of_mem _ huB⟩
    have hdx1 : (Place.fin u).dx (Metric.closedBall 0 1) = 1 := by
      by_contra hne
      have hmem : u ∈ (↑(B_θ θ) : Set (FinPlace (rayOrbitField V θ.out))) := by
        rw [hB_θ θ]; exact hne
      exact hu_not_B (Finset.mem_coe.mp hmem)
    rw [MeasureTheory.measureReal_def, hdx1, ENNReal.toReal_one]
  have hvol_outside : ∀ v : FinPlace F, v ∉ T₀ → localFinSubringVol V v = 1 := by
    intro v hv_not
    unfold localFinSubringVol
    refine Finset.prod_eq_one fun p _ => ?_
    have huv : p.2.1.comap (algebraMap F (rayOrbitField V p.1.out)) = v := by
      simpa using mem_overPlaces.mp p.2.2
    rw [hunit_outside p.1 p.2.1 (by rwa [huv]), one_pow]
  have hprod_T₀ : (∏ v ∈ T₀, localFinSubringVol V v) = tamagawaDiscrFactor V := by
    have hloc_split : ∀ v : FinPlace F,
        localFinSubringVol V v =
          ∏ θ : BoundaryRayOrbit V,
            (∏ u ∈ overPlaces (algebraMap F (rayOrbitField V θ.out)) {v},
              (Place.fin u).dx.real ((Place.fin u).subring : Set _)) ^ (V.dim θ.out) := by
      intro v
      unfold localFinSubringVol
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun θ _ => ?_
      dsimp only
      rw [finset_prod_pow_real, ← (overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}).prod_attach]
      refine congrArg (· ^ V.dim θ.out) (Finset.prod_congr rfl fun u _ => ?_)
      have hsub : ((Place.fin u.1).subring : Set (Place.fin u.1).Completion) =
          Metric.closedBall 0 1 := by
        ext x; simp
      rw [hsub]
    rw [Finset.prod_congr rfl fun v _ => hloc_split v,
      Finset.prod_comm, ← prod_orbit_finPlace_dx_subring_eq_tamagawaDiscrFactor V]
    refine Finset.prod_congr rfl fun θ _ => ?_
    rw [finset_prod_pow_real]
    refine congrArg (· ^ V.dim θ.out) ?_
    let L := rayOrbitField V θ.out
    let f_L := algebraMap F L
    have hbiU : overPlaces f_L T₀ = T₀.biUnion (fun v => overPlaces f_L {v}) := by
      ext u
      simp only [mem_overPlaces, Finset.mem_biUnion, Finset.mem_singleton]
      exact ⟨fun h => ⟨u.comap f_L, h, rfl⟩, fun ⟨v, hv, huv⟩ => huv ▸ hv⟩
    have hdisj : (T₀ : Set (FinPlace F)).PairwiseDisjoint (fun v => overPlaces f_L {v}) := by
      intro v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      rw [mem_overPlaces, Finset.mem_singleton] at hu₁ hu₂
      exact hne (hu₁.symm.trans hu₂)
    rw [← Finset.prod_biUnion hdisj, ← hbiU]
    symm
    refine finprod_eq_prod_of_mulSupport_subset _ (s := overPlaces f_L T₀) fun u hu => ?_
    rw [Function.mem_mulSupport] at hu
    rw [Finset.mem_coe, mem_overPlaces]
    by_contra hnot
    apply hu
    have hsub : ((Place.fin u).subring : Set (Place.fin u).Completion) =
        Metric.closedBall 0 1 := by
      ext x; simp
    rw [hsub]
    exact hunit_outside θ u hnot
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop T₀] with T hT
  rw [← Finset.prod_subset hT (fun v _ hv => hvol_outside v hv), hprod_T₀]

private def measurableEquivUncurryPi {α : Type*} {β : α → Type*}
    {X : ∀ a, β a → Type*} [∀ a b, MeasurableSpace (X a b)] :
    (∀ a b, X a b) ≃ᵐ (∀ p : Σ a, β a, X p.1 p.2) where
  toFun f p := f p.1 p.2
  invFun g a b := g ⟨a, b⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun := measurable_pi_iff.mpr fun a =>
    measurable_pi_iff.mpr fun b => measurable_pi_apply (⟨a, b⟩ : Σ a, β a)

private lemma measurePreserving_measurableEquivUncurryPi
    {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    {X : ∀ a, β a → Type*} [∀ a b, MeasurableSpace (X a b)]
    (μ : ∀ a b, Measure (X a b)) [∀ a b, SigmaFinite (μ a b)] :
    MeasurePreserving (measurableEquivUncurryPi (X := X))
      (Measure.pi fun a => Measure.pi fun b => μ a b)
      (Measure.pi fun p : Σ a, β a => μ p.1 p.2) := by
  refine ⟨measurableEquivUncurryPi.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [measurableEquivUncurryPi.map_apply]
  have hpre : measurableEquivUncurryPi ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun a => Set.univ.pi fun b => s ⟨a, b⟩ := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h a b => h ⟨a, b⟩, fun h ⟨a, b⟩ => h a b⟩
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma (f := fun p : Σ a, β a => μ p.1 p.2 (s p))).symm

/-- Finite set of places of `E_θ` consisting of all infinite places together with all finite places
lying above `T : Finset (FinPlace F)`. -/
def orbitPlaceFinset {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (θ : BoundaryRayOrbit V) (T : Finset (FinPlace F)) :
    Finset (Place (rayOrbitField V θ.out)) :=
  (Finset.univ.image (Place.inf (K := rayOrbitField V θ.out))) ∪
    ((overPlaces (algebraMap F (rayOrbitField V θ.out)) T).image
      (Place.fin (K := rayOrbitField V θ.out)))

lemma mem_orbitPlaceFinset_inf {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (θ : BoundaryRayOrbit V) (T : Finset (FinPlace F))
    (w : NumberField.InfinitePlace (rayOrbitField V θ.out)) :
    (.inf w : Place (rayOrbitField V θ.out)) ∈ orbitPlaceFinset V θ T := by
  unfold orbitPlaceFinset
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))

lemma mem_orbitPlaceFinset_fin {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (θ : BoundaryRayOrbit V) (T : Finset (FinPlace F))
    (u : FinPlace (rayOrbitField V θ.out)) :
    (.fin u : Place (rayOrbitField V θ.out)) ∈ orbitPlaceFinset V θ T ↔
      u.comap (algebraMap F (rayOrbitField V θ.out)) ∈ T := by
  unfold orbitPlaceFinset
  rw [Finset.mem_union]
  constructor
  · rintro (hinf | hfin)
    · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hinf
      exact False.elim (Place.not_isInf_fin u (hw ▸ Place.isInf_inf w))
    · obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hfin
      cases Place.fin.inj heq
      exact mem_overPlaces.mp hu'
  · intro huT
    exact Or.inr (Finset.mem_image_of_mem _ (mem_overPlaces.mpr huT))

lemma tendsto_orbitPlaceFinset_atTop {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (θ : BoundaryRayOrbit V) :
    Tendsto (orbitPlaceFinset V θ) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro A
  let T_A : Finset (FinPlace F) :=
    A.biUnion fun p =>
      match p with
      | .inf _ => ∅
      | .fin u => {u.comap (algebraMap F (rayOrbitField V θ.out))}
  refine ⟨T_A, fun T hT p hp => ?_⟩
  cases p with
  | inf w => exact mem_orbitPlaceFinset_inf V θ T w
  | fin u =>
    rw [mem_orbitPlaceFinset_fin]
    apply hT
    rw [Finset.mem_biUnion]
    exact ⟨.fin u, hp, Finset.mem_singleton_self _⟩

/-- Adelic block slice over `T : Finset (FinPlace F)`: adeles integral outside `orbitPlaceFinset V θ T`. -/
def vectorBlockSlice {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (T : Finset (FinPlace F)) : Set (AdelicVectorGroup V) :=
  Set.univ.pi fun θ : BoundaryRayOrbit V =>
    Set.univ.pi fun _ : Fin (V.dim θ.out) => RProd.slice (orbitPlaceFinset V θ T)

lemma measurableSet_vectorBlockSlice {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (T : Finset (FinPlace F)) :
    MeasurableSet (vectorBlockSlice V T) :=
  MeasurableSet.univ_pi fun θ =>
    MeasurableSet.univ_pi fun _ =>
      (Adele.projective (rayOrbitField V θ.out)).slice (orbitPlaceFinset V θ T)

lemma vectorBlockSlice_mono {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {T₁ T₂ : Finset (FinPlace F)}
    (hT : T₁ ⊆ T₂) :
    vectorBlockSlice V T₁ ⊆ vectorBlockSlice V T₂ := by
  intro y hy θ _ j _ p hp
  apply hy θ trivial j trivial p
  intro hp₁
  apply hp
  cases p with
  | inf w => exact mem_orbitPlaceFinset_inf V θ T₂ w
  | fin u =>
    rw [mem_orbitPlaceFinset_fin] at hp₁ ⊢
    exact hT hp₁

lemma aeCover_vectorBlockSlice {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    AECover (adelicVectorHaar V) atTop (vectorBlockSlice V) := by
  refine ⟨Eventually.of_forall fun y => ?_, measurableSet_vectorBlockSlice V⟩
  have hall : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)),
      ∀ᶠ T : Finset (FinPlace F) in atTop,
        y θ j ∈ RProd.slice (orbitPlaceFinset V θ T) := fun θ j =>
    (tendsto_orbitPlaceFinset_atTop V θ).eventually
      (RProd.eventually_outside (y θ j).eventually_mem)
  have h1 : ∀ᶠ T : Finset (FinPlace F) in atTop,
      ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)),
        y θ j ∈ RProd.slice (orbitPlaceFinset V θ T) :=
    eventually_all.mpr fun θ => eventually_all.mpr fun j => hall θ j
  filter_upwards [h1] with T hT θ _ j _
  exact hT θ j

/-- Archimedean orbit-place index `Σ θ : BoundaryRayOrbit V, InfinitePlace E_θ`. -/
abbrev ArchPlaceIdx {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) : Type _ :=
  Σ θ : BoundaryRayOrbit V, NumberField.InfinitePlace (rayOrbitField V θ.out)

/-- Total archimedean completion space `∏_{q : ArchPlaceIdx V} (E_{θ_q, w_q})^{dim_{θ_q}}`. -/
abbrev ArchBlockSpace {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) : Type _ :=
  ∀ q : ArchPlaceIdx V, Fin (V.dim q.1.out) → (Place.inf q.2).Completion

/-- Product Haar measure on `ArchBlockSpace V`. -/
def archBlockHaar {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) : Measure (ArchBlockSpace V) :=
  Measure.pi fun q : ArchPlaceIdx V =>
    Measure.pi fun _ : Fin (V.dim q.1.out) => (Place.inf q.2).dx

instance instSigmaFiniteLocalFinHaar {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (v : FinPlace F) :
    SigmaFinite (localFinHaar V v) := by
  unfold localFinHaar; infer_instance

instance instSigmaFiniteArchBlockHaar {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    SigmaFinite (archBlockHaar V) := by
  unfold archBlockHaar; infer_instance

/-- Finite-block completion space `∏_{v ∈ T} LocalFinSpace V v`. -/
abbrev FinBlockSpace {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (T : Finset (FinPlace F)) : Type _ :=
  ∀ v : ↥T, LocalFinSpace V v.1

/-- Product Haar measure on `FinBlockSpace V T`. -/
def finBlockHaar {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (T : Finset (FinPlace F)) :
    Measure (FinBlockSpace V T) :=
  Measure.pi fun v : ↥T => localFinHaar V v.1

instance instSigmaFiniteFinBlockHaar {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (T : Finset (FinPlace F)) :
    SigmaFinite (finBlockHaar V T) := by
  unfold finBlockHaar; infer_instance

/-- Block projection from `AdelicVectorGroup V` onto `ArchBlockSpace V × FinBlockSpace V T`. -/
def blockToProd {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (T : Finset (FinPlace F))
    (y : AdelicVectorGroup V) : ArchBlockSpace V × FinBlockSpace V T :=
  (fun q j => y q.1 j (.inf q.2), fun _v p j => y p.1 j (.fin p.2.1))

lemma eventually_measurePreserving_blockToProd {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    ∀ᶠ T : Finset (FinPlace F) in atTop,
      MeasurePreserving (blockToProd V T)
        ((adelicVectorHaar V).restrict (vectorBlockSlice V T))
        ((archBlockHaar V).prod (finBlockHaar V T)) := by
  have hev_θ : ∀ᶠ T : Finset (FinPlace F) in atTop,
      ∀ θ : BoundaryRayOrbit V,
        MeasurePreserving (RProd.block (orbitPlaceFinset V θ T))
          ((Adele.dx (rayOrbitField V θ.out)).restrict
            (RProd.slice (orbitPlaceFinset V θ T)))
          (Measure.pi fun p : ↥(orbitPlaceFinset V θ T) => p.1.dx) :=
    eventually_all.mpr fun θ =>
      (tendsto_orbitPlaceFinset_atTop V θ).eventually
        (Adele.projective (rayOrbitField V θ.out)).eventually
  filter_upwards [hev_θ] with T hT
  have hrest_eq :
      (adelicVectorHaar V).restrict (vectorBlockSlice V T) =
        Measure.pi fun θ : BoundaryRayOrbit V =>
          Measure.pi fun _ : Fin (V.dim θ.out) =>
            (Adele.dx (rayOrbitField V θ.out)).restrict
              (RProd.slice (orbitPlaceFinset V θ T)) := by
    unfold adelicVectorHaar vectorBlockSlice
    rw [Measure.restrict_pi_pi]
    congr 1; funext θ
    rw [Measure.restrict_pi_pi]
  rw [hrest_eq]
  let LeftSub (θ : BoundaryRayOrbit V) :=
    Σ _ : Fin (V.dim θ.out), ↥(orbitPlaceFinset V θ T)
  let LeftIdx := Σ θ : BoundaryRayOrbit V, LeftSub θ
  have hmp_block :
      MeasurePreserving
        (fun (y : AdelicVectorGroup V) (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)) =>
          RProd.block (orbitPlaceFinset V θ T) (y θ j))
        (Measure.pi fun θ : BoundaryRayOrbit V =>
          Measure.pi fun _ : Fin (V.dim θ.out) =>
            (Adele.dx (rayOrbitField V θ.out)).restrict
              (RProd.slice (orbitPlaceFinset V θ T)))
        (Measure.pi fun θ : BoundaryRayOrbit V =>
          Measure.pi fun _ : Fin (V.dim θ.out) =>
            Measure.pi fun p : ↥(orbitPlaceFinset V θ T) => p.1.dx) :=
    measurePreserving_pi _ _ fun θ =>
      measurePreserving_pi _ _ fun _ => hT θ
  have hmp_flat1 :
      MeasurePreserving
        (fun (g : ∀ (θ : BoundaryRayOrbit V) (_ : Fin (V.dim θ.out))
            (p : ↥(orbitPlaceFinset V θ T)), p.1.Completion)
          (θ : BoundaryRayOrbit V) =>
          measurableEquivUncurryPi (g θ))
        (Measure.pi fun θ : BoundaryRayOrbit V =>
          Measure.pi fun _ : Fin (V.dim θ.out) =>
            Measure.pi fun p : ↥(orbitPlaceFinset V θ T) => p.1.dx)
        (Measure.pi fun θ : BoundaryRayOrbit V =>
          Measure.pi fun s : LeftSub θ => s.2.1.dx) :=
    measurePreserving_pi _ _ fun θ =>
      measurePreserving_measurableEquivUncurryPi
        (fun (_ : Fin (V.dim θ.out)) (p : ↥(orbitPlaceFinset V θ T)) => p.1.dx)
  have hmp_flat2 :
      MeasurePreserving
        (measurableEquivUncurryPi
          (X := fun (θ : BoundaryRayOrbit V) (s : LeftSub θ) => s.2.1.Completion))
        (Measure.pi fun θ : BoundaryRayOrbit V =>
          Measure.pi fun s : LeftSub θ => s.2.1.dx)
        (Measure.pi fun c : LeftIdx => c.2.2.1.dx) :=
    measurePreserving_measurableEquivUncurryPi
      (fun (θ : BoundaryRayOrbit V) (s : LeftSub θ) => s.2.1.dx)
  have hmp_split :=
    measurePreserving_piEquivPiSubtypeProd
      (fun c : LeftIdx => c.2.2.1.dx) (fun c : LeftIdx => c.2.2.1.IsInf)
  -- Archimedean side:
  let ArchFlatIdx := Σ q : ArchPlaceIdx V, Fin (V.dim q.1.out)
  let toArchLeft : ArchFlatIdx ≃ {c : LeftIdx // c.2.2.1.IsInf} :=
    { toFun := fun ⟨q, j⟩ =>
        ⟨⟨q.1, ⟨j, ⟨.inf q.2, mem_orbitPlaceFinset_inf V q.1 T q.2⟩⟩⟩, Place.isInf_inf q.2⟩
      invFun := fun c =>
        match c.1.2.2.1, c.2 with
        | .inf w, _ => ⟨⟨c.1.1, w⟩, c.1.2.1⟩
        | .fin u, hf => False.elim (Place.not_isInf_fin u hf)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := by
        rintro ⟨⟨θ, ⟨j, ⟨p, hp⟩⟩⟩, hinf⟩
        cases p with
        | inf w => rfl
        | fin u => exact False.elim (Place.not_isInf_fin u hinf) }
  have hmp_arch_reindex :
      MeasurePreserving
        (MeasurableEquiv.piCongrLeft
          (fun c : {c : LeftIdx // c.2.2.1.IsInf} => c.1.2.2.1.Completion) toArchLeft).symm
        (Measure.pi fun c : {c : LeftIdx // c.2.2.1.IsInf} => c.1.2.2.1.dx)
        (Measure.pi fun d : ArchFlatIdx => (Place.inf d.1.2).dx) :=
    (measurePreserving_piCongrLeft
      (fun c : {c : LeftIdx // c.2.2.1.IsInf} => c.1.2.2.1.dx) toArchLeft).symm
  have hmp_arch_curry :
      MeasurePreserving
        (measurableEquivUncurryPi
          (X := fun (q : ArchPlaceIdx V) (_ : Fin (V.dim q.1.out)) =>
            (Place.inf q.2).Completion)).symm
        (Measure.pi fun d : ArchFlatIdx => (Place.inf d.1.2).dx)
        (archBlockHaar V) :=
    (measurePreserving_measurableEquivUncurryPi
      (fun (q : ArchPlaceIdx V) (_ : Fin (V.dim q.1.out)) => (Place.inf q.2).dx)).symm
  -- Finite-place side:
  let FinSubIdx (v : ↥T) := Σ p : FinFiberIdx V v.1, Fin (V.dim p.1.out)
  let FinFlatIdx := Σ v : ↥T, FinSubIdx v
  let toFinLeft : FinFlatIdx ≃ {c : LeftIdx // ¬ c.2.2.1.IsInf} :=
    { toFun := fun ⟨v, ⟨p, j⟩⟩ =>
        ⟨⟨p.1, ⟨j, ⟨.fin p.2.1, (mem_orbitPlaceFinset_fin V p.1 T p.2.1).mpr
          (by
            have huv : p.2.1.comap (algebraMap F (rayOrbitField V p.1.out)) = v.1 := by
              simpa using mem_overPlaces.mp p.2.2
            rw [huv]; exact v.2)⟩⟩⟩,
          Place.not_isInf_fin p.2.1⟩
      invFun := fun c =>
        match c.1.2.2.1, c.1.2.2.2, c.2 with
        | .inf z, _, hn => False.elim (hn (Place.isInf_inf z))
        | .fin u, hu, _ =>
          ⟨⟨u.comap (algebraMap F (rayOrbitField V c.1.1.out)),
              (mem_orbitPlaceFinset_fin V c.1.1 T u).mp hu⟩,
            ⟨⟨c.1.1, ⟨u, mem_overPlaces.mpr (Finset.mem_singleton_self _)⟩⟩, c.1.2.1⟩⟩
      left_inv := by
        rintro ⟨⟨v_val, hvT⟩, ⟨⟨θ, ⟨u, hu⟩⟩, j⟩⟩
        have huv : u.comap (algebraMap F (rayOrbitField V θ.out)) = v_val := by
          simpa using mem_overPlaces.mp hu
        subst huv
        rfl
      right_inv := by
        rintro ⟨⟨θ, ⟨j, ⟨w, hw⟩⟩⟩, hnot⟩
        cases w with
        | inf z => exact False.elim (hnot (Place.isInf_inf z))
        | fin u => rfl }
  have hmp_fin_reindex :
      MeasurePreserving
        (MeasurableEquiv.piCongrLeft
          (fun c : {c : LeftIdx // ¬ c.2.2.1.IsInf} => c.1.2.2.1.Completion) toFinLeft).symm
        (Measure.pi fun c : {c : LeftIdx // ¬ c.2.2.1.IsInf} => c.1.2.2.1.dx)
        (Measure.pi fun d : FinFlatIdx => (Place.fin d.2.1.2.1).dx) :=
    (measurePreserving_piCongrLeft
      (fun c : {c : LeftIdx // ¬ c.2.2.1.IsInf} => c.1.2.2.1.dx) toFinLeft).symm
  have hmp_fin_curry1 :
      MeasurePreserving
        (measurableEquivUncurryPi
          (X := fun (v : ↥T) (s : FinSubIdx v) => (Place.fin s.1.2.1).Completion)).symm
        (Measure.pi fun d : FinFlatIdx => (Place.fin d.2.1.2.1).dx)
        (Measure.pi fun v : ↥T => Measure.pi fun s : FinSubIdx v => (Place.fin s.1.2.1).dx) :=
    (measurePreserving_measurableEquivUncurryPi
      (fun (v : ↥T) (s : FinSubIdx v) => (Place.fin s.1.2.1).dx)).symm
  have hmp_fin_curry2 :
      MeasurePreserving
        (fun (g : ∀ v : ↥T, ∀ s : FinSubIdx v, (Place.fin s.1.2.1).Completion) (v : ↥T) =>
          (measurableEquivUncurryPi
            (X := fun (p : FinFiberIdx V v.1) (_ : Fin (V.dim p.1.out)) =>
              (Place.fin p.2.1).Completion)).symm (g v))
        (Measure.pi fun v : ↥T => Measure.pi fun s : FinSubIdx v => (Place.fin s.1.2.1).dx)
        (finBlockHaar V T) :=
    measurePreserving_pi _ _ fun v =>
      (measurePreserving_measurableEquivUncurryPi
        (fun (p : FinFiberIdx V v.1) (_ : Fin (V.dim p.1.out)) => (Place.fin p.2.1).dx)).symm
  have hmp_prod :=
    (hmp_arch_curry.comp hmp_arch_reindex).prod
      ((hmp_fin_curry2.comp hmp_fin_curry1).comp hmp_fin_reindex)
  have hcomp :=
    hmp_prod.comp (hmp_split.comp ((hmp_flat2.comp hmp_flat1).comp hmp_block))
  convert hcomp using 1
  funext y
  apply Prod.ext <;> rfl

/-- Archimedean factor integrand on `ArchBlockSpace V` at `(s, ξ)`. -/
def archBlockFn {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (s : ℂ) (ξ : VectorGroupPoint V) (z_arch : ArchBlockSpace V) : ℂ :=
  ∏ q : ArchPlaceIdx V,
    (localArchFSKernel q.2 (lam q.1.out) s (z_arch q) *
      ∏ j : Fin (V.dim q.1.out),
        (Place.inf q.2).psi
          (-algebraMap (rayOrbitField V q.1.out) (Place.inf q.2).Completion
            (vectorGroupOrbitEquiv V ξ q.1 j) * z_arch q j))

/-- Finite-block factor integrand on `FinBlockSpace V T` at `(s, ξ)`. -/
def finBlockFn {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (s : ℂ) (ξ : VectorGroupPoint V)
    (T : Finset (FinPlace F)) (z_fin : FinBlockSpace V T) : ℂ :=
  ∏ v : ↥T, localFinKernel V lam M_mult S s ξ v.1 (z_fin v)

private lemma integrable_and_integral_archBlockFn {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ) {s : ℂ}
    (hs : ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) < lam θ.out * s.re)
    (ξ : VectorGroupPoint V) :
    Integrable (archBlockFn V lam s ξ) (archBlockHaar V) ∧
      (∫ z_arch, archBlockFn V lam s ξ z_arch ∂(archBlockHaar V)) =
        archFourierFactor V lam s ξ := by
  let f_q : ∀ q : ArchPlaceIdx V,
      (Fin (V.dim q.1.out) → (Place.inf q.2).Completion) → ℂ :=
    fun q y_q =>
      localArchFSKernel q.2 (lam q.1.out) s y_q *
        ∏ j : Fin (V.dim q.1.out),
          (Place.inf q.2).psi
            (-algebraMap (rayOrbitField V q.1.out) (Place.inf q.2).Completion
              (vectorGroupOrbitEquiv V ξ q.1 j) * y_q j)
  have hf_int : ∀ q : ArchPlaceIdx V,
      Integrable (f_q q) (Measure.pi fun _ : Fin (V.dim q.1.out) => (Place.inf q.2).dx) := by
    intro q
    have hint_fs := integrable_localArchFSKernel q.2 (V.dim_pos q.1.out) (hs q.1)
    have hcont_fs : Continuous (localArchFSKernel q.2 (n := V.dim q.1.out) (lam q.1.out) s) := by
      unfold localArchFSKernel
      refine Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul ?_)).neg).mul continuous_const)
      change Continuous (fun y : Fin (V.dim q.1.out) → (Place.inf q.2).Completion =>
        ((q.2.mult : ℝ) / 2) * Real.log (1 + ∑ j : Fin (V.dim q.1.out), ‖y j‖ ^ 2))
      refine continuous_const.mul (Continuous.log ?_ fun y => ?_)
      · exact continuous_const.add (continuous_finsetSum Finset.univ fun j _ =>
          (continuous_norm.comp (continuous_apply j)).pow 2)
      · exact (lt_of_lt_of_le zero_lt_one
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))).ne'
    have hcont_psi : Continuous (fun y_q : Fin (V.dim q.1.out) → (Place.inf q.2).Completion =>
        ∏ j : Fin (V.dim q.1.out),
          (Place.inf q.2).psi
            (-algebraMap (rayOrbitField V q.1.out) (Place.inf q.2).Completion
              (vectorGroupOrbitEquiv V ξ q.1 j) * y_q j)) :=
      continuous_finsetProd Finset.univ fun j _ =>
        (Place.continuous_psi (Place.inf q.2)).comp (continuous_const.mul (continuous_apply j))
    refine hint_fs.mono (hcont_fs.mul hcont_psi).aestronglyMeasurable
      (Eventually.of_forall fun y_q => ?_)
    dsimp [f_q]
    rw [norm_mul, norm_prod]
    have h1 : (∏ j : Fin (V.dim q.1.out),
        ‖(Place.inf q.2).psi
          (-algebraMap (rayOrbitField V q.1.out) (Place.inf q.2).Completion
            (vectorGroupOrbitEquiv V ξ q.1 j) * y_q j)‖) = 1 :=
      Finset.prod_eq_one fun j _ => Place.norm_psi _ _
    rw [h1, mul_one]
  refine ⟨Integrable.fintype_prod_dep hf_int, ?_⟩
  unfold archBlockFn archBlockHaar archFourierFactor
  rw [integral_fintype_prod_eq_prod f_q]
  exact Fintype.prod_sigma (f := fun q : ArchPlaceIdx V => localArchFourierFactor V lam s q.1 q.2 ξ)

private lemma integrable_and_integral_finBlockFn {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) {s : ℂ}
    (hs : ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) < lam θ.out * s.re)
    (ξ : VectorGroupPoint V) (T : Finset (FinPlace F)) :
    Integrable (finBlockFn V lam M_mult S s ξ T) (finBlockHaar V T) ∧
      (∫ z_fin, finBlockFn V lam M_mult S s ξ T z_fin ∂(finBlockHaar V T)) =
        ∏ v ∈ T, rawFinFourierFactor V lam M_mult S s ξ v := by
  have hloc := fun v : ↥T => integrable_and_integral_localFinKernel V lam M_mult S hs ξ v.1
  refine ⟨Integrable.fintype_prod_dep fun v => (hloc v).1, ?_⟩
  unfold finBlockFn finBlockHaar
  rw [integral_fintype_prod_eq_prod fun v : ↥T => localFinKernel V lam M_mult S s ξ v.1]
  rw [Finset.prod_congr rfl fun v _ => (hloc v).2]
  exact T.prod_attach (rawFinFourierFactor V lam M_mult S s ξ)

private lemma adelicMIndicator_eq_prod_on_slice {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ}
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (S : Set (Place F)) (T : Finset (FinPlace F))
    {y : AdelicVectorGroup V} (hy : y ∈ vectorBlockSlice V T) :
    (adelicMIndicator V M_mult S y : ℂ) =
      ∏ v : ↥T,
        (localShellAllowed V M_mult S v.1
          (multiShellOf V v.1 ((blockToProd V T y).2 v)) : ℂ) := by
  have hout_zero : ∀ (z : FinPlace E), z.comap (algebraMap F E) ∉ T →
      adelicBoundaryMult V z y = 0 := by
    intro z hz_not
    ext i
    unfold adelicBoundaryMult
    dsimp only
    let θ := rayOrbMk V i
    let σ := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
    have hσ : V.rayAct σ θ.out = i := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose_spec
    have hdim : V.dim i = V.dim θ.out := (congrArg V.dim hσ).symm.trans (V.dim_gal σ θ.out)
    let u := rayFinPlace V z i
    have hu_not : (.fin u : Place (rayOrbitField V θ.out)) ∉ orbitPlaceFinset V θ T := by
      rw [mem_orbitPlaceFinset_fin]
      have huv : u.comap (algebraMap F (rayOrbitField V θ.out)) = z.comap (algebraMap F E) := by
        simpa using mem_overPlaces.mp (rayFinPlace_mem_overPlaces V z rfl i)
      rwa [huv]
    apply Nat.eq_zero_of_le_zero
    rw [Finset.fold_max_le]
    refine ⟨le_rfl, fun j _ => ?_⟩
    have hmem : y θ (j.cast hdim) (.fin u) ∈ (Place.fin u).subring :=
      hy θ trivial (j.cast hdim) trivial (.fin u) hu_not
    rw [localPoleOrder_of_le_one u ((Place.mem_subring_fin u _).mp hmem)]
  by_cases hall : ∀ z : FinPlace E, Place.comap (algebraMap F E) (.fin z) ∉ S →
      adelicBoundaryMult V z y ∈ M_mult
  · unfold adelicMIndicator
    rw [ite_eq_left hall, Complex.ofReal_one]
    symm
    refine Finset.prod_eq_one fun v _ => ?_
    unfold localShellAllowed
    split_ifs with hvS hz_all
    · exact Complex.ofReal_one
    · exact Complex.ofReal_one
    · exfalso
      apply hz_all
      intro z hz
      change localShellBoundaryMult V z hz
        (multiShellOf V v.1 (fun p j => y p.1 j (.fin p.2.1))) ∈ M_mult
      rw [localShellBoundaryMult_multiShellOf V z hz y]
      apply hall z
      rw [Place.comap_fin, hz]
      exact hvS
  · unfold adelicMIndicator
    rw [ite_eq_right hall, Complex.ofReal_zero]
    push Not at hall
    obtain ⟨z₀, hz₀S, hz₀_not⟩ := hall
    let v₀ := z₀.comap (algebraMap F E)
    have hv₀T : v₀ ∈ T := by
      by_contra hnotT
      rw [hout_zero z₀ hnotT] at hz₀_not
      exact hz₀_not hM.zero_mem
    have hv₀_notS : (.fin v₀ : Place F) ∉ S := by
      rwa [← Place.comap_fin]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨v₀, hv₀T⟩ : ↥T)) ?_
    unfold localShellAllowed
    rw [ite_eq_right hv₀_notS, ite_eq_right]
    · exact Complex.ofReal_zero
    · intro hz_all
      have h1 : localShellBoundaryMult V z₀ rfl
          (multiShellOf V v₀ (fun p j => y p.1 j (.fin p.2.1))) ∈ M_mult := hz_all z₀ rfl
      rw [localShellBoundaryMult_multiShellOf V z₀ rfl y] at h1
      exact hz₀_not h1

private lemma adelicVectorHeight_cpow_eq_on_slice {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ) (s : ℂ)
    (T : Finset (FinPlace F)) {y : AdelicVectorGroup V} (hy : y ∈ vectorBlockSlice V T) :
    (adelicVectorHeight V lam y : ℂ) ^ (-s) =
      (∏ q : ArchPlaceIdx V, localArchFSKernel q.2 (lam q.1.out) s (fun j => y q.1 j (.inf q.2))) *
      (∏ v : ↥T, ∏ p : FinFiberIdx V v.1,
        Complex.exp (-((lam p.1.out *
          localProjLogHeight (.fin p.2.1) (fun j => y p.1 j (.fin p.2.1)) : ℝ) : ℂ) * s)) := by
  have hdisj_orbit : ∀ θ : BoundaryRayOrbit V,
      Disjoint
        (Finset.univ.image (Place.inf (K := rayOrbitField V θ.out)))
        ((overPlaces (algebraMap F (rayOrbitField V θ.out)) T).image
          (Place.fin (K := rayOrbitField V θ.out))) := by
    intro θ
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hp₂
    exact Place.not_isInf_fin u (heq ▸ Place.isInf_inf w)
  unfold adelicVectorHeight
  set A : ℝ := ∑ θ : BoundaryRayOrbit V, lam θ.out *
    ∑ᶠ u : Place (rayOrbitField V θ.out), localProjLogHeight u (fun j => y θ j u)
  have hexp_pos : 0 < Real.exp A := Real.exp_pos A
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hexp_pos.ne' : ((Real.exp A : ℝ) : ℂ) ≠ 0),
    ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
  have hA_split : A =
      (∑ q : ArchPlaceIdx V, lam q.1.out * localProjLogHeight (.inf q.2) (fun j => y q.1 j (.inf q.2))) +
      (∑ v : ↥T, ∑ p : FinFiberIdx V v.1,
        lam p.1.out * localProjLogHeight (.fin p.2.1) (fun j => y p.1 j (.fin p.2.1))) := by
    dsimp only [A]
    have hθ_sum : ∀ θ : BoundaryRayOrbit V,
        (∑ᶠ u : Place (rayOrbitField V θ.out), localProjLogHeight u (fun j => y θ j u)) =
          (∑ w : NumberField.InfinitePlace (rayOrbitField V θ.out),
            localProjLogHeight (.inf w) (fun j => y θ j (.inf w))) +
          (∑ v ∈ T, ∑ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
            localProjLogHeight (.fin u.1) (fun j => y θ j (.fin u.1))) := by
      intro θ
      let L := rayOrbitField V θ.out
      rw [finsum_eq_sum_of_support_subset _ (s := orbitPlaceFinset V θ T) (fun p hp => by
        rw [Function.mem_support] at hp
        by_contra hnot
        apply hp
        cases p with
        | inf w => exact False.elim (hnot (mem_orbitPlaceFinset_inf V θ T w))
        | fin u =>
          have hmem : ∀ j : Fin (V.dim θ.out), y θ j (.fin u) ∈ (Place.fin u).subring :=
            fun j => hy θ trivial j trivial (.fin u) hnot
          rw [localProjLogHeight_fin]
          have h1 : Finset.univ.fold max (1 : ℝ)
              (fun j : Fin (V.dim θ.out) => ‖y θ j (.fin u)‖) = 1 := by
            apply le_antisymm
            · rw [Finset.fold_max_le]
              exact ⟨le_rfl, fun j _ => (Place.mem_subring_fin u _).mp (hmem j)⟩
            · rw [Finset.le_fold_max]; exact Or.inl le_rfl
          rw [h1, Real.log_one, mul_zero])]
      unfold orbitPlaceFinset
      rw [Finset.sum_union (hdisj_orbit θ),
        Finset.sum_image (fun _ _ _ _ h => Place.inf.inj h),
        Finset.sum_image (fun _ _ _ _ h => Place.fin.inj h)]
      congr 1
      let f_L := algebraMap F L
      have hbiU : overPlaces f_L T = T.biUnion (fun v => overPlaces f_L {v}) := by
        ext u
        simp only [mem_overPlaces, Finset.mem_biUnion, Finset.mem_singleton]
        exact ⟨fun h => ⟨u.comap f_L, h, rfl⟩, fun ⟨v, hv, huv⟩ => huv ▸ hv⟩
      have hdisj_T : (T : Set (FinPlace F)).PairwiseDisjoint (fun v => overPlaces f_L {v}) := by
        intro v₁ _ v₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu₁ hu₂
        rw [mem_overPlaces, Finset.mem_singleton] at hu₁ hu₂
        exact hne (hu₁.symm.trans hu₂)
      rw [hbiU, Finset.sum_biUnion hdisj_T]
      exact Finset.sum_congr rfl fun v _ => (overPlaces f_L {v}).sum_attach _ |>.symm
    rw [Finset.sum_congr rfl fun θ _ => by rw [hθ_sum θ, mul_add], Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_sigma
        (f := fun q : ArchPlaceIdx V =>
          lam q.1.out * localProjLogHeight (.inf q.2) (fun j => y q.1 j (.inf q.2)))]
      exact Finset.sum_congr rfl fun θ _ => Finset.mul_sum _ _ _
    · rw [Finset.sum_congr rfl fun θ _ => Finset.mul_sum _ _ _,
        Finset.sum_comm, ← T.sum_attach]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_sigma
        (f := fun p : FinFiberIdx V v.1 =>
          lam p.1.out * localProjLogHeight (.fin p.2.1) (fun j => y p.1 j (.fin p.2.1)))]
      exact Finset.sum_congr rfl fun θ _ => Finset.mul_sum _ _ _
  rw [hA_split, Complex.ofReal_add, add_mul, Complex.exp_add]
  congr 1
  · rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun q _ => ?_
    unfold localArchFSKernel
    congr 1; ring
  · rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    congr 1; ring

private lemma adelicMHeightKernel_mul_psi_eq_on_slice {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ}
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (lam : R → ℝ) (S : Set (Place F)) (s : ℂ) (ξ : VectorGroupPoint V) :
    ∀ᶠ T : Finset (FinPlace F) in atTop,
      ∀ y ∈ vectorBlockSlice V T,
        adelicMHeightKernel V lam M_mult S s y * adelicVectorPsi V (-ξ) y =
          archBlockFn V lam s ξ (blockToProd V T y).1 *
            finBlockFn V lam M_mult S s ξ T (blockToProd V T y).2 := by
  have hfin_ξ : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)),
      {u : FinPlace (rayOrbitField V θ.out) |
        ¬ (‖algebraMap (rayOrbitField V θ.out) (Place.fin u).Completion
          (vectorGroupOrbitEquiv V (-ξ) θ j)‖ ≤ 1)}.Finite := by
    intro θ j
    have hev : ∀ᶠ u : FinPlace (rayOrbitField V θ.out) in cofinite,
        (Place.fin u).abv (vectorGroupOrbitEquiv V (-ξ) θ j) ≤ 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one (vectorGroupOrbitEquiv V (-ξ) θ j))
    refine (eventually_cofinite.mp hev).subset fun u hu hle => hu ?_
    rwa [Place.norm_algebraMap]
  choose B_ξ hB_ξ using fun θ j => (hfin_ξ θ j).exists_finset_coe
  let T_ξ : Finset (FinPlace F) :=
    Finset.univ.biUnion fun θ : BoundaryRayOrbit V =>
      Finset.univ.biUnion fun j : Fin (V.dim θ.out) =>
        (B_ξ θ j).image (FinPlace.comap (algebraMap F (rayOrbitField V θ.out)))
  filter_upwards [eventually_ge_atTop T_ξ] with T hT_ξ y hy
  have hξ_outside : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (u : FinPlace (rayOrbitField V θ.out)),
      u.comap (algebraMap F (rayOrbitField V θ.out)) ∉ T →
      ‖algebraMap (rayOrbitField V θ.out) (Place.fin u).Completion
        (vectorGroupOrbitEquiv V (-ξ) θ j)‖ ≤ 1 := by
    intro θ j u hu_notT
    have hu_notTξ : u.comap (algebraMap F (rayOrbitField V θ.out)) ∉ T_ξ :=
      fun h => hu_notT (hT_ξ h)
    have hu_notB : u ∉ B_ξ θ j := by
      intro huB
      apply hu_notTξ
      rw [Finset.mem_biUnion]
      refine ⟨θ, Finset.mem_univ θ, ?_⟩
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ huB⟩
    by_contra hnot_le
    have hmem : u ∈ (↑(B_ξ θ j) : Set (FinPlace (rayOrbitField V θ.out))) := by
      rw [hB_ξ θ j]; exact hnot_le
    exact hu_notB (Finset.mem_coe.mp hmem)
  have hdisj_orbit : ∀ θ : BoundaryRayOrbit V,
      Disjoint
        (Finset.univ.image (Place.inf (K := rayOrbitField V θ.out)))
        ((overPlaces (algebraMap F (rayOrbitField V θ.out)) T).image
          (Place.fin (K := rayOrbitField V θ.out))) := by
    intro θ
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hp₂
    exact Place.not_isInf_fin u (heq ▸ Place.isInf_inf w)
  have hht_eq := adelicVectorHeight_cpow_eq_on_slice V lam s T hy
  have hpsi_eq :
      adelicVectorPsi V (-ξ) y =
        (∏ q : ArchPlaceIdx V, ∏ j : Fin (V.dim q.1.out),
          (Place.inf q.2).psi
            (-algebraMap (rayOrbitField V q.1.out) (Place.inf q.2).Completion
              (vectorGroupOrbitEquiv V ξ q.1 j) * y q.1 j (.inf q.2))) *
        (∏ v : ↥T, ∏ p : FinFiberIdx V v.1, ∏ j : Fin (V.dim p.1.out),
          (Place.fin p.2.1).psi
            (-(algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
              (vectorGroupOrbitEquiv V ξ p.1 j) * y p.1 j (.fin p.2.1)))) := by
    change (∏ θ : BoundaryRayOrbit V, ∏ j : Fin (V.dim θ.out),
      Adele.psi (algebraMap _ _ (vectorGroupOrbitEquiv V (-ξ) θ j) * y θ j)) = _
    have hθ_psi : ∀ θ : BoundaryRayOrbit V,
        (∏ j : Fin (V.dim θ.out),
          Adele.psi (algebraMap _ _ (vectorGroupOrbitEquiv V (-ξ) θ j) * y θ j)) =
        (∏ w : NumberField.InfinitePlace (rayOrbitField V θ.out), ∏ j : Fin (V.dim θ.out),
          (Place.inf w).psi
            (-algebraMap (rayOrbitField V θ.out) (Place.inf w).Completion
              (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.inf w))) *
        (∏ v ∈ T, ∏ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
          ∏ j : Fin (V.dim θ.out),
            (Place.fin u.1).psi
              (-(algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1)))) := by
      intro θ
      let L := rayOrbitField V θ.out
      have hj_psi : ∀ j : Fin (V.dim θ.out),
          Adele.psi (algebraMap L (Adele L) (vectorGroupOrbitEquiv V (-ξ) θ j) * y θ j) =
            (∏ w : NumberField.InfinitePlace L,
              (Place.inf w).psi
                (-algebraMap L (Place.inf w).Completion
                  (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.inf w))) *
            (∏ v ∈ T, ∏ u : ↥(overPlaces (algebraMap F L) {v}),
              (Place.fin u.1).psi
                (-(algebraMap L (Place.fin u.1).Completion
                  (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1)))) := by
        intro j
        rw [Adele.psi_def, finprod_eq_prod_of_mulSupport_subset _
          (s := orbitPlaceFinset V θ T) (fun p hp => by
            rw [Function.mem_mulSupport] at hp
            by_contra hnot
            apply hp
            cases p with
            | inf w => exact False.elim (hnot (mem_orbitPlaceFinset_inf V θ T w))
            | fin u =>
              have hu_notT : u.comap (algebraMap F L) ∉ T :=
                mt (mem_orbitPlaceFinset_fin V θ T u).mpr hnot
              have h1 : ‖algebraMap L (Place.fin u).Completion
                  (vectorGroupOrbitEquiv V (-ξ) θ j)‖ ≤ 1 := hξ_outside θ j u hu_notT
              have h2 : ‖y θ j (.fin u)‖ ≤ 1 :=
                (Place.mem_subring_fin u _).mp (hy θ trivial j trivial (.fin u) hnot)
              have hprod_le :
                  ‖(algebraMap L (Adele L) (vectorGroupOrbitEquiv V (-ξ) θ j) * y θ j) (.fin u)‖ ≤
                    1 := by
                change ‖algebraMap L (Place.fin u).Completion
                  (vectorGroupOrbitEquiv V (-ξ) θ j) * y θ j (.fin u)‖ ≤ 1
                rw [norm_mul]
                exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
              exact Place.psi_fin_eq_one u _ hprod_le)]
        unfold orbitPlaceFinset
        rw [Finset.prod_union (hdisj_orbit θ),
          Finset.prod_image (fun _ _ _ _ h => Place.inf.inj h),
          Finset.prod_image (fun _ _ _ _ h => Place.fin.inj h)]
        congr 1
        · refine Finset.prod_congr rfl fun w _ => ?_
          change (Place.inf w).psi
            (algebraMap L (Place.inf w).Completion (vectorGroupOrbitEquiv V (-ξ) θ j) *
              y θ j (.inf w)) = _
          rw [vectorGroupOrbitEquiv_neg, map_neg]
        · let f_L := algebraMap F L
          have hbiU : overPlaces f_L T = T.biUnion (fun v => overPlaces f_L {v}) := by
            ext u
            simp only [mem_overPlaces, Finset.mem_biUnion, Finset.mem_singleton]
            exact ⟨fun h => ⟨u.comap f_L, h, rfl⟩, fun ⟨v, hv, huv⟩ => huv ▸ hv⟩
          have hdisj_T : (T : Set (FinPlace F)).PairwiseDisjoint (fun v => overPlaces f_L {v}) := by
            intro v₁ _ v₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro u hu₁ hu₂
            rw [mem_overPlaces, Finset.mem_singleton] at hu₁ hu₂
            exact hne (hu₁.symm.trans hu₂)
          rw [hbiU, Finset.prod_biUnion hdisj_T]
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [← (overPlaces f_L {v}).prod_attach]
          refine Finset.prod_congr rfl fun u _ => ?_
          change (Place.fin u.1).psi
            (algebraMap L (Place.fin u.1).Completion (vectorGroupOrbitEquiv V (-ξ) θ j) *
              y θ j (.fin u.1)) = _
          rw [vectorGroupOrbitEquiv_neg, map_neg, neg_mul]
      rw [Finset.prod_congr rfl fun j _ => hj_psi j, Finset.prod_mul_distrib]
      congr 1
      · exact Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun (j : Fin (V.dim θ.out)) (w : NumberField.InfinitePlace L) =>
            (Place.inf w).psi
              (-algebraMap L (Place.inf w).Completion
                (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.inf w)))
      · have hswap1 :
            (∏ j : Fin (V.dim θ.out), ∏ v ∈ T, ∏ u : ↥(overPlaces (algebraMap F L) {v}),
              (Place.fin u.1).psi
                (-(algebraMap L (Place.fin u.1).Completion
                  (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1)))) =
            (∏ v ∈ T, ∏ j : Fin (V.dim θ.out), ∏ u : ↥(overPlaces (algebraMap F L) {v}),
              (Place.fin u.1).psi
                (-(algebraMap L (Place.fin u.1).Completion
                  (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1)))) :=
          Finset.prod_comm (s := Finset.univ) (t := T)
            (f := fun (j : Fin (V.dim θ.out)) (v : FinPlace F) =>
              ∏ u : ↥(overPlaces (algebraMap F L) {v}),
                (Place.fin u.1).psi
                  (-(algebraMap L (Place.fin u.1).Completion
                    (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1))))
        exact hswap1.trans (Finset.prod_congr rfl fun v _ =>
          Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun (j : Fin (V.dim θ.out)) (u : ↥(overPlaces (algebraMap F L) {v})) =>
              (Place.fin u.1).psi
                (-(algebraMap L (Place.fin u.1).Completion
                  (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1)))))
    refine (Finset.prod_congr rfl fun θ _ => hθ_psi θ).trans ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Fintype.prod_sigma (f := fun q : ArchPlaceIdx V =>
        ∏ j : Fin (V.dim q.1.out),
          (Place.inf q.2).psi
            (-algebraMap (rayOrbitField V q.1.out) (Place.inf q.2).Completion
              (vectorGroupOrbitEquiv V ξ q.1 j) * y q.1 j (.inf q.2)))]
    · have hswap2 :
          (∏ θ : BoundaryRayOrbit V, ∏ v ∈ T,
            ∏ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
              ∏ j : Fin (V.dim θ.out),
                (Place.fin u.1).psi
                  (-(algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                    (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1)))) =
          (∏ v ∈ T, ∏ θ : BoundaryRayOrbit V,
            ∏ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
              ∏ j : Fin (V.dim θ.out),
                (Place.fin u.1).psi
                  (-(algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                    (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1)))) :=
        Finset.prod_comm (s := Finset.univ) (t := T)
          (f := fun (θ : BoundaryRayOrbit V) (v : FinPlace F) =>
            ∏ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
              ∏ j : Fin (V.dim θ.out),
                (Place.fin u.1).psi
                  (-(algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                    (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1))))
      have hatt :
          (∏ v ∈ T, ∏ θ : BoundaryRayOrbit V,
            ∏ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
              ∏ j : Fin (V.dim θ.out),
                (Place.fin u.1).psi
                  (-(algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                    (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1)))) =
          (∏ v : ↥T, ∏ θ : BoundaryRayOrbit V,
            ∏ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v.1}),
              ∏ j : Fin (V.dim θ.out),
                (Place.fin u.1).psi
                  (-(algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                    (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1)))) :=
        (T.prod_attach (fun v =>
          ∏ θ : BoundaryRayOrbit V,
            ∏ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
              ∏ j : Fin (V.dim θ.out),
                (Place.fin u.1).psi
                  (-(algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                    (vectorGroupOrbitEquiv V ξ θ j) * y θ j (.fin u.1))))).symm
      refine (hswap2.trans hatt).trans (Finset.prod_congr rfl fun v _ => ?_)
      rw [Fintype.prod_sigma (f := fun p : FinFiberIdx V v.1 =>
        ∏ j : Fin (V.dim p.1.out),
          (Place.fin p.2.1).psi
            (-(algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
              (vectorGroupOrbitEquiv V ξ p.1 j) * y p.1 j (.fin p.2.1))))]
  unfold adelicMHeightKernel
  rw [adelicMIndicator_eq_prod_on_slice V hM S T hy, hht_eq, hpsi_eq]
  have harch_combine :
      (∏ q : ArchPlaceIdx V, localArchFSKernel q.2 (lam q.1.out) s (fun j => y q.1 j (.inf q.2))) *
        (∏ q : ArchPlaceIdx V, ∏ j : Fin (V.dim q.1.out),
          (Place.inf q.2).psi
            (-algebraMap (rayOrbitField V q.1.out) (Place.inf q.2).Completion
              (vectorGroupOrbitEquiv V ξ q.1 j) * y q.1 j (.inf q.2))) =
      archBlockFn V lam s ξ (blockToProd V T y).1 := by
    rw [← Finset.prod_mul_distrib]
    rfl
  have hfin_combine :
      (∏ v : ↥T,
        (localShellAllowed V M_mult S v.1 (multiShellOf V v.1 ((blockToProd V T y).2 v)) : ℂ)) *
        (∏ v : ↥T, ∏ p : FinFiberIdx V v.1,
          Complex.exp (-((lam p.1.out *
            localProjLogHeight (.fin p.2.1) (fun j => y p.1 j (.fin p.2.1)) : ℝ) : ℂ) * s)) *
        (∏ v : ↥T, ∏ p : FinFiberIdx V v.1, ∏ j : Fin (V.dim p.1.out),
          (Place.fin p.2.1).psi
            (-(algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
              (vectorGroupOrbitEquiv V ξ p.1 j) * y p.1 j (.fin p.2.1)))) =
      finBlockFn V lam M_mult S s ξ T (blockToProd V T y).2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    rfl
  have hrearr : ∀ (a b c d e : ℂ), a * (b * c) * (d * e) = (b * d) * (a * c * e) :=
    fun _ _ _ _ _ => by ring
  exact (hrearr _ _ _ _ _).trans (congrArg₂ (· * ·) harch_combine hfin_combine)

private lemma eventually_integral_vectorBlockSlice {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ}
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (lam : R → ℝ) (S : Set (Place F)) {s : ℂ}
    (hs : ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) < lam θ.out * s.re)
    (ξ : VectorGroupPoint V) :
    ∀ᶠ T : Finset (FinPlace F) in atTop,
      IntegrableOn
        (fun y => adelicMHeightKernel V lam M_mult S s y * adelicVectorPsi V (-ξ) y)
        (vectorBlockSlice V T) (adelicVectorHaar V) ∧
      (∫ y in vectorBlockSlice V T,
        adelicMHeightKernel V lam M_mult S s y * adelicVectorPsi V (-ξ) y ∂(adelicVectorHaar V)) =
      archFourierFactor V lam s ξ *
        ∏ v ∈ T, rawFinFourierFactor V lam M_mult S s ξ v := by
  filter_upwards [eventually_measurePreserving_blockToProd V,
    adelicMHeightKernel_mul_psi_eq_on_slice V hM lam S s ξ] with T hmp hpt
  obtain ⟨harch_int, harch_eq⟩ := integrable_and_integral_archBlockFn V lam hs ξ
  obtain ⟨hfin_int, hfin_eq⟩ := integrable_and_integral_finBlockFn V lam M_mult S hs ξ T
  let g : ArchBlockSpace V × FinBlockSpace V T → ℂ := fun z =>
    archBlockFn V lam s ξ z.1 * finBlockFn V lam M_mult S s ξ T z.2
  have hg_int : Integrable g ((archBlockHaar V).prod (finBlockHaar V T)) :=
    harch_int.mul_prod hfin_int
  have hae :
      (fun y => adelicMHeightKernel V lam M_mult S s y * adelicVectorPsi V (-ξ) y)
        =ᵐ[(adelicVectorHaar V).restrict (vectorBlockSlice V T)]
      fun y => g (blockToProd V T y) := by
    filter_upwards [ae_restrict_mem (measurableSet_vectorBlockSlice V T)] with y hy
    exact hpt y hy
  refine ⟨((hmp.integrable_comp hg_int.1).mpr hg_int).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, ← integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg_int.1),
    hmp.map_eq]
  dsimp only [g]
  rw [integral_prod_mul, harch_eq, hfin_eq]

private lemma normShellFourier_zero_of_dualBall_unit {L : Type*} [Field L] [NumberField L]
    (u : FinPlace L) {n : ℕ} (ξ : Fin n → (Place.fin u).Completion)
    (hdual : (Place.fin u).dualBall = Metric.closedBall 0 1)
    (hξ : ∀ j : Fin n, ‖ξ j‖ ≤ 1) :
    normShellFourier u ξ 0 = 1 := by
  unfold normShellFourier normBallFourier
  rw [ite_eq_left]
  · simp
  · intro j
    rw [pow_zero, Units.val_one, inv_one, one_mul, hdual, Metric.mem_closedBall, dist_zero_right]
    exact hξ j

/-- Absolute Euler-product convergence (`Multipliable`) of `unitFinFourierFactor V lam M_mult S s ξ`
across all finite places `v : FinPlace F` for every `s : ℂ` with `a < s.re` and every rational
frequency `ξ : VectorGroupPoint V`. -/
theorem multipliable_unitFinFourierFactor_of_gt {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S)
    {s : ℂ} (hs : a < s.re) (ξ : VectorGroupPoint V) :
    Multipliable (unitFinFourierFactor V lam M_mult S s ξ) := by
  by_cases hR : Nonempty R
  · have hU_ne : (@Finset.univ R _).Nonempty := @Finset.univ_nonempty R _ hR
    let δ₁ : ℝ := s.re - a
    have hδ₁_pos : 0 < δ₁ := sub_pos.mpr hs
    let c_inf : ℝ := Finset.univ.inf' hU_ne (fun i : R => lam i * δ₁)
    have hc_inf_pos : 0 < c_inf :=
      (Finset.lt_inf'_iff hU_ne).mpr fun i _ => mul_pos (h_pol.2.1 i) hδ₁_pos
    let m_sup : ℝ := Finset.univ.sup' hU_ne (fun i : R => (m i : ℝ))
    have hm_sup_pos : 0 < m_sup :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (hm_pos hR.some))
        (Finset.le_sup' (fun i : R => (m i : ℝ)) (Finset.mem_univ hR.some))
    let ε_s : ℝ := min (1 / 2) (c_inf / (2 * m_sup))
    have hε_pos : 0 < ε_s := lt_min (by norm_num) (div_pos hc_inf_pos (by positivity))
    have hlam_gap : ∀ i : R, (1 + 2 * ε_s) / (m i : ℝ) ≤ lam i * s.re - (V.dim i : ℝ) := by
      intro i
      have hmi_pos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm_pos i)
      have hmi_le : (m i : ℝ) ≤ m_sup :=
        Finset.le_sup' (fun j : R => (m j : ℝ)) (Finset.mem_univ i)
      have hci_ge : c_inf ≤ lam i * δ₁ :=
        Finset.inf'_le (fun j : R => lam j * δ₁) (Finset.mem_univ i)
      have h2ε_le : 2 * ε_s / (m i : ℝ) ≤ lam i * δ₁ := by
        have h1 : 2 * ε_s ≤ c_inf / m_sup := by
          have h2 : ε_s ≤ c_inf / (2 * m_sup) := min_le_right _ _
          have : 2 * (c_inf / (2 * m_sup)) = c_inf / m_sup := by field_simp
          linarith
        calc
          2 * ε_s / (m i : ℝ) ≤ (c_inf / m_sup) / (m i : ℝ) :=
            div_le_div_of_nonneg_right h1 hmi_pos.le
          _ ≤ c_inf / (m i : ℝ) := by
            rw [div_div, mul_comm m_sup (m i : ℝ), ← div_div]
            exact div_le_self (div_nonneg hc_inf_pos.le hmi_pos.le)
              (le_trans (Nat.one_le_cast.mpr (hm_pos i)) hmi_le)
          _ ≤ c_inf := div_le_self hc_inf_pos.le (Nat.one_le_cast.mpr (hm_pos i))
          _ ≤ lam i * δ₁ := hci_ge
      have hadj := h_pol.2.2.2 i
      unfold logAnticanonicalWeights at hadj
      have hsplit : lam i * s.re - (V.dim i : ℝ) = (m i : ℝ)⁻¹ + lam i * δ₁ := by
        dsimp [δ₁]; linarith
      rw [hsplit, add_div, ← one_div]
      linarith
    have hSfin_v : {v : FinPlace F | (.fin v : Place F) ∈ S}.Finite :=
      hS_fin.preimage (Function.Injective.injOn fun _ _ h => Place.fin.inj h)
    have hdual_θ : ∀ θ : BoundaryRayOrbit V,
        {u : FinPlace (rayOrbitField V θ.out) |
          (Place.fin u).dualBall ≠ Metric.closedBall 0 1}.Finite :=
      fun _ => Place.eventually_dualBall
    choose B_dual hB_dual using fun θ => (hdual_θ θ).exists_finset_coe
    have hξ_θ : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)),
        {u : FinPlace (rayOrbitField V θ.out) |
          ¬ (‖algebraMap (rayOrbitField V θ.out) (Place.fin u).Completion
            (vectorGroupOrbitEquiv V ξ θ j)‖ ≤ 1)}.Finite := by
      intro θ j
      have hev : ∀ᶠ u : FinPlace (rayOrbitField V θ.out) in cofinite,
          (Place.fin u).abv (vectorGroupOrbitEquiv V ξ θ j) ≤ 1 :=
        Place.eventually_iff_fin.mp (Place.eventually_le_one (vectorGroupOrbitEquiv V ξ θ j))
      refine (eventually_cofinite.mp hev).subset fun u hu hle => hu ?_
      rwa [Place.norm_algebraMap]
    choose B_ξ hB_ξ using fun θ j => (hξ_θ θ j).exists_finset_coe
    obtain ⟨B_S, hB_S⟩ := hSfin_v.exists_finset_coe
    let T_bad : Finset (FinPlace F) :=
      B_S ∪
      (Finset.univ.biUnion fun θ : BoundaryRayOrbit V =>
        (B_dual θ).image (FinPlace.comap (algebraMap F (rayOrbitField V θ.out)))) ∪
      (Finset.univ.biUnion fun θ : BoundaryRayOrbit V =>
        Finset.univ.biUnion fun j : Fin (V.dim θ.out) =>
          (B_ξ θ j).image (FinPlace.comap (algebraMap F (rayOrbitField V θ.out))))
    let C_ε : ℝ := ∏ i : R, (1 - (2 : ℝ) ^ (-(ε_s / (m i : ℝ))))⁻¹
    have hdiff_sum : Summable (fun v : FinPlace F =>
        ‖unitFinFourierFactor V lam M_mult S s ξ v - 1‖) := by
      have hmaj : Summable (fun v : FinPlace F =>
          C_ε * (v.asIdeal.absNorm : ℝ) ^ (-(1 + ε_s))) :=
        (FinPlace.summable_absNorm F (by linarith : (1 : ℝ) < 1 + ε_s)).mul_left C_ε
      have hcof : ∀ᶠ v : FinPlace F in cofinite, v ∉ T_bad := by
        rw [eventually_cofinite]
        exact T_bad.finite_toSet.subset fun v hv => not_not.mp hv
      refine Summable.of_norm_bounded_eventually hmaj ?_
      filter_upwards [hcof] with v hv_good
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hv_notS : (.fin v : Place F) ∉ S := by
        intro hmem
        apply hv_good
        have hvBS : v ∈ (↑B_S : Set (FinPlace F)) := by rw [hB_S]; exact hmem
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.mp hvBS))
      have hv_dual : ∀ p : FinFiberIdx V v,
          (Place.fin p.2.1).dualBall = Metric.closedBall 0 1 := by
        intro p
        by_contra hne
        apply hv_good
        have hpB : p.2.1 ∈ (↑(B_dual p.1) : Set (FinPlace (rayOrbitField V p.1.out))) := by
          rw [hB_dual p.1]; exact hne
        have huv : p.2.1.comap (algebraMap F (rayOrbitField V p.1.out)) = v := by
          simpa using mem_overPlaces.mp p.2.2
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_biUnion]
        exact ⟨p.1, Finset.mem_univ p.1, Finset.mem_image.mpr ⟨p.2.1, Finset.mem_coe.mp hpB, huv⟩⟩
      have hv_ξ : ∀ (p : FinFiberIdx V v) (j : Fin (V.dim p.1.out)),
          ‖algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
            (vectorGroupOrbitEquiv V ξ p.1 j)‖ ≤ 1 := by
        intro p j
        by_contra hnot_le
        apply hv_good
        have hpB : p.2.1 ∈ (↑(B_ξ p.1 j) : Set (FinPlace (rayOrbitField V p.1.out))) := by
          rw [hB_ξ p.1 j]; exact hnot_le
        have huv : p.2.1.comap (algebraMap F (rayOrbitField V p.1.out)) = v := by
          simpa using mem_overPlaces.mp p.2.2
        refine Finset.mem_union_right _ ?_
        rw [Finset.mem_biUnion]
        refine ⟨p.1, Finset.mem_univ p.1, ?_⟩
        rw [Finset.mem_biUnion]
        exact ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨p.2.1, Finset.mem_coe.mp hpB, huv⟩⟩
      let w := chosenPlaceAbove F E v
      have hw := chosenPlaceAbove_comap F E v
      have hunr := unramified_of_notMem_S hS_bad hv_notS
      let e := dwRayOrbitEquivFinFiber V hw
      let actDw : MulAction ↥(decompSubgroup F w) R := by
        letI : MulAction Gal(E/F) R := vectorRayMulAction V
        exact MulAction.compHom R (decompSubgroup F w).subtype
      let _ : MulAction ↥(decompSubgroup F w) R := actDw
      rw [unitFinFourierFactor_unramified_eq V hM lam hv_notS s ξ]
      let DwSub := {k : R → ℕ // k ∈ M_mult ∧
        ∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i}
      let term_k : DwSub → ℂ := fun k =>
        ∏ η : DwRayOrbit V w,
          (normShellFourier (e η).2.1
            (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
              (vectorGroupOrbitEquiv V ξ (e η).1 j)) (k.1 η.out) *
            (((e η).2.1.asIdeal.absNorm : ℂ) ^
              (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s)))
      let k0 : DwSub := ⟨0, hM.zero_mem, fun _ _ _ => rfl⟩
      have hk0_eq : term_k k0 = 1 := by
        dsimp only [term_k, k0]
        refine Finset.prod_eq_one fun η _ => ?_
        have hpow1 :
            (((e η).2.1.asIdeal.absNorm : ℂ) ^
              (-((((0 : R → ℕ) η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s)) = 1 := by
          rw [Pi.zero_apply, Nat.cast_zero, zero_mul, Complex.ofReal_zero, neg_zero, zero_mul,
            Complex.cpow_zero]
        rw [hpow1, mul_one, Pi.zero_apply]
        exact normShellFourier_zero_of_dualBall_unit (e η).2.1 _ (hv_dual (e η)) (hv_ξ (e η))
      let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
      have hqv_ge2 : (2 : ℝ) ≤ q_v := by
        dsimp only [q_v]
        have h2nat : 2 ≤ v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
        exact Nat.ofNat_le_cast.mpr h2nat
      have hqv_pos : 0 < q_v := by linarith
      have hqv_gt1 : 1 < q_v := by linarith
      let r_i : R → ℝ := fun i => q_v ^ (-(ε_s / (m i : ℝ)))
      have hr0 : ∀ i, 0 ≤ r_i i := fun _ => Real.rpow_nonneg hqv_pos.le _
      have hr1 : ∀ i, r_i i < 1 := fun i =>
        Real.rpow_lt_one_of_one_lt_of_neg hqv_gt1
          (neg_neg_of_pos (div_pos hε_pos (Nat.cast_pos.mpr (hm_pos i))))
      have hterm_le : ∀ k : DwSub,
          ‖term_k k‖ ≤ q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ))) := by
        intro k
        dsimp only [term_k]
        rw [Complex.norm_prod]
        have hη_le : ∀ η : DwRayOrbit V w,
            ‖normShellFourier (e η).2.1
              (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
                (vectorGroupOrbitEquiv V ξ (e η).1 j)) (k.1 η.out) *
              (((e η).2.1.asIdeal.absNorm : ℂ) ^
                (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s))‖ ≤
            q_v ^ (-(((Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
              (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)))) := by
          intro η
          rw [norm_mul]
          have h1 := norm_normShellFourier_le (e η).2.1
            (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
              (vectorGroupOrbitEquiv V ξ (e η).1 j)) (k.1 η.out)
          have hqu_pos : (0 : ℝ) < ((e η).2.1.asIdeal.absNorm : ℝ) := by
            exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm (e η).2.1))
          have h2 :
              ‖(((e η).2.1.asIdeal.absNorm : ℂ) ^
                (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s))‖ =
                ((e η).2.1.asIdeal.absNorm : ℝ) ^ (-((k.1 η.out : ℝ) * lam (e η).1.out * s.re)) := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqu_pos]
            congr 1
            simp [Complex.mul_re]
          rw [h2]
          calc
            ‖normShellFourier (e η).2.1 _ (k.1 η.out)‖ *
                ((e η).2.1.asIdeal.absNorm : ℝ) ^ (-((k.1 η.out : ℝ) * lam (e η).1.out * s.re))
                ≤ (((e η).2.1.asIdeal.absNorm : ℝ) ^ (k.1 η.out * V.dim (e η).1.out)) *
                    ((e η).2.1.asIdeal.absNorm : ℝ) ^ (-((k.1 η.out : ℝ) * lam (e η).1.out * s.re)) :=
                  mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hqu_pos.le _)
            _ = q_v ^ (-(((Finset.univ.filter
                  (fun j : R =>
                    Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                  (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)))) := by
                  rw [← Real.rpow_natCast ((e η).2.1.asIdeal.absNorm : ℝ) (k.1 η.out * V.dim (e η).1.out),
                    ← Real.rpow_add hqu_pos,
                    absNorm_dwRayOrbitEquivFinFiber V hunr hw η,
                    dim_dwRayOrbitEquivFinFiber V hw η,
                    lam_dwRayOrbitEquivFinFiber V h_pol.2.2.1 hw η,
                    Nat.cast_pow, ← Real.rpow_natCast q_v _, ← Real.rpow_mul hqv_pos.le]
                  congr 1; push_cast; ring
        calc
          (∏ η : DwRayOrbit V w, ‖_‖)
              ≤ ∏ η : DwRayOrbit V w,
                  q_v ^ (-(((Finset.univ.filter
                    (fun j : R =>
                      Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                    (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)))) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun η _ => hη_le η
          _ = q_v ^ (∑ η : DwRayOrbit V w,
                (-(((Finset.univ.filter
                  (fun j : R =>
                    Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                  (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ))))) := by
                clear hη_le
                induction (Finset.univ : Finset (DwRayOrbit V w)) using Finset.induction_on with
                | empty => rw [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero]
                | @insert η₀ s' hη₀ ih =>
                  rw [Finset.prod_insert hη₀, Finset.sum_insert hη₀, Real.rpow_add hqv_pos, ih]
          _ = q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ))) := by
                congr 1
                rw [Finset.sum_neg_distrib, neg_inj]
                rw [← Finset.sum_fiberwise Finset.univ
                  (fun j : R => Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j)
                  (fun j : R => (k.1 j : ℝ) * (lam j * s.re - (V.dim j : ℝ)))]
                refine Finset.sum_congr rfl fun η _ => ?_
                have hconst_sum :
                    ((Finset.univ.filter
                      (fun j : R =>
                        Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                      (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)) =
                    ∑ _j ∈ Finset.univ.filter
                      (fun j : R =>
                        Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η),
                      (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
                rw [hconst_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Finset.mem_filter] at hj
                obtain ⟨d, hd⟩ := Quotient.exact (hj.2.trans (Quotient.out_eq η).symm)
                have hkj : k.1 j = k.1 η.out := by rw [← hd]; exact k.2.2 d.1 d.2 η.out
                have hlj : lam j = lam η.out := by rw [← hd]; exact h_pol.2.2.1 d.1 η.out
                have hdj : V.dim j = V.dim η.out := by rw [← hd]; exact V.dim_gal d.1 η.out
                rw [hkj, hlj, hdj]
      have hgeom_dom : ∀ k : DwSub,
          q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ))) ≤
            ∏ i : R, (r_i i) ^ (k.1 i) := by
        intro k
        have hrew : ∏ i : R, (r_i i) ^ (k.1 i) =
            q_v ^ (-∑ i : R, ε_s * ((k.1 i : ℝ) / (m i : ℝ))) := by
          dsimp only [r_i]
          have h1 : ∀ i : R, (q_v ^ (-(ε_s / (m i : ℝ)))) ^ (k.1 i) =
              q_v ^ (-(ε_s * ((k.1 i : ℝ) / (m i : ℝ)))) := fun i => by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hqv_pos.le]
            congr 1; ring
          rw [Finset.prod_congr rfl fun i _ => h1 i, ← Finset.sum_neg_distrib]
          induction (Finset.univ : Finset R) using Finset.induction_on with
          | empty => rw [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero]
          | @insert i₀ s' hi₀ ih =>
            rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀, Real.rpow_add hqv_pos, ih]
        rw [hrew]
        refine Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (neg_le_neg ?_)
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hlam_gap i
        have h2 : ε_s / (m i : ℝ) ≤ (1 + 2 * ε_s) / (m i : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        have h3 : ε_s * ((k.1 i : ℝ) / (m i : ℝ)) = (k.1 i : ℝ) * (ε_s / (m i : ℝ)) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left (h2.trans h1) (Nat.cast_nonneg _)
      have hsum_geom : Summable (fun k : DwSub => ∏ i : R, (r_i i) ^ (k.1 i)) :=
        ((hasSum_fintype_geometric r_i hr0 hr1).summable).comp_injective
          fun k₁ k₂ h => Subtype.ext h
      have hsum_norm : Summable (fun k : DwSub => ‖term_k k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => (hterm_le k).trans (hgeom_dom k)) hsum_geom
      have hsplit := Summable.tsum_subtype_add_tsum_subtype_compl hsum_norm.of_norm ({k0} : Set DwSub)
      have h0_sub : (∑' k : ({k0} : Set DwSub), term_k k.1) = 1 := by
        let e0 : Unit ≃ ({k0} : Set DwSub) :=
          { toFun := fun _ => ⟨k0, rfl⟩
            invFun := fun _ => ()
            left_inv := fun _ => rfl
            right_inv := fun ⟨x, hx⟩ => Subtype.ext hx.symm }
        rw [← e0.tsum_eq, tsum_fintype]
        simp [e0, hk0_eq]
      have hsub_one : (∑' k : DwSub, term_k k) - 1 =
          ∑' k : (({k0} : Set DwSub)ᶜ : Set DwSub), term_k k.1 := by
        rw [← hsplit, h0_sub]; ring
      rw [hsub_one]
      have hcompl_maj : ∀ k : (({k0} : Set DwSub)ᶜ : Set DwSub),
          ‖term_k k.1‖ ≤ q_v ^ (-(1 + ε_s)) * ∏ i : R, (r_i i) ^ (k.1.1 i) := by
        intro k
        have hkne : k.1.1 ≠ 0 := by
          intro h0
          apply k.2
          exact Subtype.ext h0
        have hw_ge1 : (1 : ℝ) ≤ ∑ i : R, (k.1.1 i : ℝ) / (m i : ℝ) := by
          have hq := hM.weight_ge_one k.1.2.1 hkne
          have hr : ((1 : ℚ) : ℝ) ≤ ((∑ i : R, (k.1.1 i : ℚ) / (m i : ℚ) : ℚ) : ℝ) :=
            Rat.cast_mono hq
          push_cast at hr
          exact hr
        have hrew : ∏ i : R, (r_i i) ^ (k.1.1 i) =
            q_v ^ (-∑ i : R, ε_s * ((k.1.1 i : ℝ) / (m i : ℝ))) := by
          dsimp only [r_i]
          have h1 : ∀ i : R, (q_v ^ (-(ε_s / (m i : ℝ)))) ^ (k.1.1 i) =
              q_v ^ (-(ε_s * ((k.1.1 i : ℝ) / (m i : ℝ)))) := fun i => by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hqv_pos.le]
            congr 1; ring
          rw [Finset.prod_congr rfl fun i _ => h1 i, ← Finset.sum_neg_distrib]
          induction (Finset.univ : Finset R) using Finset.induction_on with
          | empty => rw [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero]
          | @insert i₀ s' hi₀ ih =>
            rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀, Real.rpow_add hqv_pos, ih]
        rw [hrew, ← Real.rpow_add hqv_pos, ← neg_add]
        refine (hterm_le k.1).trans (Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (neg_le_neg ?_))
        have hsum_gap :
            (1 + 2 * ε_s) * (∑ i : R, (k.1.1 i : ℝ) / (m i : ℝ)) ≤
              ∑ i : R, (k.1.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (hlam_gap i) (Nat.cast_nonneg (k.1.1 i))
          linarith [show (1 + 2 * ε_s) * ((k.1.1 i : ℝ) / (m i : ℝ)) =
            (k.1.1 i : ℝ) * ((1 + 2 * ε_s) / (m i : ℝ)) by ring]
        have hε_sum :
            (∑ i : R, ε_s * ((k.1.1 i : ℝ) / (m i : ℝ))) =
              ε_s * ∑ i : R, (k.1.1 i : ℝ) / (m i : ℝ) :=
          (Finset.mul_sum _ _ _).symm
        rw [hε_sum]
        nlinarith
      calc
        ‖∑' k : (({k0} : Set DwSub)ᶜ : Set DwSub), term_k k.1‖
            ≤ ∑' k : (({k0} : Set DwSub)ᶜ : Set DwSub), ‖term_k k.1‖ :=
              norm_tsum_le_tsum_norm (hsum_norm.subtype _)
        _ ≤ ∑' k : (({k0} : Set DwSub)ᶜ : Set DwSub),
              q_v ^ (-(1 + ε_s)) * ∏ i : R, (r_i i) ^ (k.1.1 i) :=
              Summable.tsum_le_tsum hcompl_maj (hsum_norm.subtype _)
                ((hsum_geom.subtype _).mul_left _)
        _ = q_v ^ (-(1 + ε_s)) *
              ∑' k : (({k0} : Set DwSub)ᶜ : Set DwSub), ∏ i : R, (r_i i) ^ (k.1.1 i) :=
              tsum_mul_left
        _ ≤ q_v ^ (-(1 + ε_s)) * (∏ i : R, (1 - r_i i)⁻¹) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hqv_pos.le _)
              have hle1 :
                  (∑' k : (({k0} : Set DwSub)ᶜ : Set DwSub), ∏ i : R, (r_i i) ^ (k.1.1 i)) ≤
                    ∑' c : R → ℕ, ∏ i : R, (r_i i) ^ (c i) :=
                Summable.tsum_le_tsum_of_inj (fun k => k.1.1)
                  (fun k₁ k₂ h => Subtype.ext (Subtype.ext h))
                  (fun c _ => Finset.prod_nonneg fun i _ => pow_nonneg (hr0 i) _)
                  (fun _ => le_rfl)
                  (hsum_geom.subtype _)
                  (hasSum_fintype_geometric r_i hr0 hr1).summable
              exact hle1.trans (hasSum_fintype_geometric r_i hr0 hr1).tsum_eq.le
        _ ≤ C_ε * q_v ^ (-(1 + ε_s)) := by
              rw [mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hqv_pos.le _)
              dsimp only [C_ε, r_i]
              refine Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (sub_nonneg.mpr (hr1 i).le))
                fun i _ => ?_
              have h2_lt : (2 : ℝ) ^ (-(ε_s / (m i : ℝ))) < 1 :=
                Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
                  (neg_neg_of_pos (div_pos hε_pos (Nat.cast_pos.mpr (hm_pos i))))
              refine inv_anti₀ (sub_pos.mpr h2_lt) (sub_le_sub_left ?_ 1)
              exact Real.rpow_le_rpow_of_nonpos (by norm_num) hqv_ge2
                (neg_nonpos.mpr (div_nonneg hε_pos.le (Nat.cast_nonneg _)))
    have hm1 := multipliable_one_add_of_summable hdiff_sum
    have heq_fn :
        (fun v : FinPlace F => 1 + (unitFinFourierFactor V lam M_mult S s ξ v - 1)) =
          unitFinFourierFactor V lam M_mult S s ξ := by
      funext v; ring
    rwa [heq_fn] at hm1
  · have hE : IsEmpty R := not_nonempty_iff.mp hR
    have hBO_empty : IsEmpty (BoundaryRayOrbit V) := by
      let _ : MulAction Gal(E/F) R := vectorRayMulAction V
      exact ⟨fun q => @IsEmpty.false R hE q.out⟩
    have h1 : unitFinFourierFactor V lam M_mult S s ξ = fun _ => 1 := by
      funext v
      have hfib_empty : IsEmpty (FinFiberIdx V v) := ⟨fun p => @IsEmpty.false _ hBO_empty p.1⟩
      unfold unitFinFourierFactor
      rw [tsum_eq_single (fun _ => 0) (fun κ hκ => (hκ (Subsingleton.elim κ _)).elim)]
      have hprod_empty :
          (∏ p : FinFiberIdx V v,
            (normShellFourier p.2.1
              (fun j => algebraMap (rayOrbitField V p.1.out) (Place.fin p.2.1).Completion
                (vectorGroupOrbitEquiv V ξ p.1 j)) 0 *
              ((p.2.1.asIdeal.absNorm : ℂ) ^
                (-(((0 : ℕ) : ℝ) * lam p.1.out : ℝ) * s)))) = 1 :=
        Finset.prod_eq_one fun p _ => (@IsEmpty.false _ hfib_empty p).elim
      have hall0 : ((localShellAllowed V M_mult S v (fun _ => 0) : ℝ) : ℂ) = 1 := by
        rw [localShellAllowed_zero V hM S v, Complex.ofReal_one]
      exact (congrArg₂ (· * ·) hall0 hprod_empty).trans (mul_one 1)
    rw [h1]
    exact hasProd_one.multipliable

/-- **Global `L¹` Integrability and Exact Euler Factorization of `globalVectorFourier`
(`integrable_and_globalVectorFourier_euler_eq`)**:
Under `IsAdjointRigidPolarization V m lam a`, `QuasiCampanaVectorSet V m M_mult`, finite `S`
containing `vectorBadPlaces F E`, and `a < s.re`:
1. `adelicMHeightKernel V lam M_mult S s` is `adelicVectorHaar`-integrable; and
2. for every rational frequency `ξ : VectorGroupPoint V`,
   `globalVectorFourier V lam M_mult S s ξ = archFourierFactor V lam s ξ * (tamagawaDiscrFactor V : ℂ) * ∏' v : FinPlace F, unitFinFourierFactor V lam M_mult S s ξ v`. -/
theorem integrable_and_globalVectorFourier_euler_eq
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S)
    {s : ℂ} (hs : a < s.re) :
    Integrable (adelicMHeightKernel V lam M_mult S s) (adelicVectorHaar V) ∧
      ∀ ξ : VectorGroupPoint V,
        globalVectorFourier V lam M_mult S s ξ =
          archFourierFactor V lam s ξ * (tamagawaDiscrFactor V : ℂ) *
            ∏' v : FinPlace F, unitFinFourierFactor V lam M_mult S s ξ v := by
  have hlam_nn : ∀ i : R, 0 ≤ lam i := fun i => (h_pol.2.1 i).le
  have hs_dim : ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) < lam θ.out * s.re := by
    intro θ
    have hadj := h_pol.2.2.2 θ.out
    unfold logAnticanonicalWeights at hadj
    have hm_inv_pos : (0 : ℝ) < (m θ.out : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (hm_pos θ.out))
    have h1 : lam θ.out * a < lam θ.out * s.re :=
      mul_lt_mul_of_pos_left hs (h_pol.2.1 θ.out)
    linarith
  have hsr_gt : a < (s.re : ℂ).re := by simpa using hs
  have hsr_dim : ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) < lam θ.out * (s.re : ℂ).re := by
    simpa using hs_dim
  have hhp_vol_c : HasProd (fun v : FinPlace F => (localFinSubringVol V v : ℂ))
      (tamagawaDiscrFactor V : ℂ) := by
    have h := (Complex.continuous_ofReal.tendsto (tamagawaDiscrFactor V)).comp
      (hasProd_localFinSubringVol_tamagawaDiscrFactor V)
    refine h.congr fun T => ?_
    exact Complex.ofReal_prod T (localFinSubringVol V)
  have hhp_raw : ∀ (s' : ℂ), a < s'.re → ∀ (ξ' : VectorGroupPoint V),
      HasProd (rawFinFourierFactor V lam M_mult S s' ξ')
        ((tamagawaDiscrFactor V : ℂ) *
          ∏' v : FinPlace F, unitFinFourierFactor V lam M_mult S s' ξ' v) := by
    intro s' hs' ξ'
    have hm_unit := multipliable_unitFinFourierFactor_of_gt V hm_pos h_pol hM hS_fin hS_bad hs' ξ'
    exact hhp_vol_c.mul hm_unit.hasProd
  have hc := aeCover_vectorBlockSlice V
  have hev_s0 := eventually_integral_vectorBlockSlice V hM lam S hs_dim 0
  have hev_sr := eventually_integral_vectorBlockSlice V hM lam S hsr_dim 0
  have hnorm_kern_eq : ∀ y : AdelicVectorGroup V,
      adelicMHeightKernel V lam M_mult S (s.re : ℂ) y * adelicVectorPsi V (-(0 : VectorGroupPoint V)) y =
        ((‖adelicMHeightKernel V lam M_mult S s y‖ : ℝ) : ℂ) := by
    intro y
    rw [neg_zero, adelicVectorPsi_zero_left, mul_one, norm_adelicMHeightKernel V hlam_nn,
      Complex.ofReal_mul]
    unfold adelicMHeightKernel
    congr 1
    have hpos : 0 < adelicVectorHeight V lam y :=
      lt_of_lt_of_le zero_lt_one (one_le_adelicVectorHeight V hlam_nn y)
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow hpos.le]
  let I_lim : ℝ :=
    (archFourierFactor V lam (s.re : ℂ) 0 *
      ((tamagawaDiscrFactor V : ℂ) *
        ∏' v : FinPlace F, unitFinFourierFactor V lam M_mult S (s.re : ℂ) 0 v)).re
  have hint_kern : Integrable (adelicMHeightKernel V lam M_mult S s) (adelicVectorHaar V) := by
    refine hc.integrable_of_integral_norm_tendsto I_lim (fun T => ?_) ?_
    · obtain ⟨T', hT', hTT'⟩ := (hev_s0.and (eventually_ge_atTop T)).exists
      have hint_s0 : IntegrableOn (adelicMHeightKernel V lam M_mult S s)
          (vectorBlockSlice V T') (adelicVectorHaar V) := by
        refine hT'.1.congr_fun (fun y _ => ?_) (measurableSet_vectorBlockSlice V T')
        dsimp only
        rw [neg_zero, adelicVectorPsi_zero_left, mul_one]
      exact hint_s0.mono_set (vectorBlockSlice_mono V hTT')
    · have htend_c : Tendsto
          (fun T : Finset (FinPlace F) =>
            archFourierFactor V lam (s.re : ℂ) 0 *
              ∏ v ∈ T, rawFinFourierFactor V lam M_mult S (s.re : ℂ) 0 v)
          atTop
          (𝓝 (archFourierFactor V lam (s.re : ℂ) 0 *
            ((tamagawaDiscrFactor V : ℂ) *
              ∏' v : FinPlace F, unitFinFourierFactor V lam M_mult S (s.re : ℂ) 0 v))) :=
        tendsto_const_nhds.mul (hhp_raw (s.re : ℂ) hsr_gt 0)
      have htend_re : Tendsto
          (fun T : Finset (FinPlace F) =>
            (archFourierFactor V lam (s.re : ℂ) 0 *
              ∏ v ∈ T, rawFinFourierFactor V lam M_mult S (s.re : ℂ) 0 v).re)
          atTop (𝓝 I_lim) :=
        (Complex.continuous_re.tendsto _).comp htend_c
      refine htend_re.congr' (hev_sr.mono fun T hT => ?_)
      rw [← hT.2]
      have hfn_eq :
          (fun y : AdelicVectorGroup V =>
            adelicMHeightKernel V lam M_mult S (s.re : ℂ) y *
              adelicVectorPsi V (-(0 : VectorGroupPoint V)) y) =
          fun y => ((‖adelicMHeightKernel V lam M_mult S s y‖ : ℝ) : ℂ) :=
        funext hnorm_kern_eq
      rw [hfn_eq]
      change (∫ y in vectorBlockSlice V T,
          Complex.ofRealCLM (‖adelicMHeightKernel V lam M_mult S s y‖) ∂(adelicVectorHaar V)).re = _
      have hint_c : Integrable
          (fun y => ((‖adelicMHeightKernel V lam M_mult S s y‖ : ℝ) : ℂ))
          ((adelicVectorHaar V).restrict (vectorBlockSlice V T)) := by
        have h1 : IntegrableOn
            (fun y => ((‖adelicMHeightKernel V lam M_mult S s y‖ : ℝ) : ℂ))
            (vectorBlockSlice V T) (adelicVectorHaar V) := by
          rw [← hfn_eq]; exact hT.1
        exact h1
      have hint_r : Integrable
          (fun y => ‖adelicMHeightKernel V lam M_mult S s y‖)
          ((adelicVectorHaar V).restrict (vectorBlockSlice V T)) := by
        simpa using (Complex.reCLM.integrable_comp hint_c)
      rw [Complex.ofRealCLM.integral_comp_comm hint_r]
      exact Complex.ofReal_re _
  refine ⟨hint_kern, fun ξ => ?_⟩
  have hint_psi : Integrable
      (fun y => adelicMHeightKernel V lam M_mult S s y * adelicVectorPsi V (-ξ) y)
      (adelicVectorHaar V) :=
    integrable_adelicMHeightKernel_mul_psi V hlam_nn M_mult S hint_kern (-ξ)
  have htend_int := hc.integral_tendsto_of_countably_generated hint_psi
  have hev_s := eventually_integral_vectorBlockSlice V hM lam S hs_dim ξ
  have htend_prod : Tendsto
      (fun T : Finset (FinPlace F) =>
        archFourierFactor V lam s ξ *
          ∏ v ∈ T, rawFinFourierFactor V lam M_mult S s ξ v)
      atTop
      (𝓝 (archFourierFactor V lam s ξ *
        ((tamagawaDiscrFactor V : ℂ) *
          ∏' v : FinPlace F, unitFinFourierFactor V lam M_mult S s ξ v))) :=
    tendsto_const_nhds.mul (hhp_raw s hs ξ)
  have heq := tendsto_nhds_unique htend_int
    (htend_prod.congr' (hev_s.mono fun T hT => hT.2.symm))
  unfold globalVectorFourier
  rw [heq, ← mul_assoc]

/-! ## 5. Dedekind Zeta Regularization, Pole-Order Drop, and Global Meromorphic Continuation -/

private lemma norm_finset_prod_one_sub_le {α : Type*} (s : Finset α) (z : α → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) :
    ‖∏ i ∈ s, (1 - z i)‖ ≤ (2 : ℝ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul, Finset.card_insert_of_notMem ha, pow_succ']
    have hza : ‖1 - z a‖ ≤ 2 := by
      have h1 := norm_sub_le (1 : ℂ) (z a)
      have h2 := hz a (Finset.mem_insert_self a s)
      rw [norm_one] at h1
      linarith
    have hs : ‖∏ i ∈ s, (1 - z i)‖ ≤ (2 : ℝ) ^ s.card :=
      ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hza hs (norm_nonneg _) (by norm_num)

private lemma norm_finset_prod_one_sub_sub_one_le {α : Type*} (s : Finset α) (z : α → ℂ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hz : ∀ i ∈ s, ‖z i‖ ≤ M) :
    ‖(∏ i ∈ s, (1 - z i)) - 1‖ ≤ ((2 : ℝ) ^ s.card) * (s.card : ℝ) * M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hza : ‖z a‖ ≤ M := hz a (Finset.mem_insert_self a s)
    have hPs : ‖∏ i ∈ s, (1 - z i)‖ ≤ (2 : ℝ) ^ s.card :=
      norm_finset_prod_one_sub_le s z fun i hi =>
        (hz i (Finset.mem_insert_of_mem hi)).trans hM1
    have hih : ‖(∏ i ∈ s, (1 - z i)) - 1‖ ≤ ((2 : ℝ) ^ s.card) * (s.card : ℝ) * M :=
      ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have halg :
        (1 - z a) * (∏ i ∈ s, (1 - z i)) - 1 =
          ((∏ i ∈ s, (1 - z i)) - 1) - z a * (∏ i ∈ s, (1 - z i)) := by ring
    rw [halg]
    have htri := norm_sub_le ((∏ i ∈ s, (1 - z i)) - 1) (z a * (∏ i ∈ s, (1 - z i)))
    rw [norm_mul] at htri
    have hmul : ‖z a‖ * ‖∏ i ∈ s, (1 - z i)‖ ≤ M * ((2 : ℝ) ^ s.card) :=
      mul_le_mul hza hPs (norm_nonneg _) hM0
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ s.card := pow_pos (by norm_num) _
    have hp2 : (2 : ℝ) ^ (s.card + 1) = 2 * (2 : ℝ) ^ s.card := pow_succ' 2 s.card
    rw [hp2]
    have hsum_le :
        ((2 : ℝ) ^ s.card) * (s.card : ℝ) * M + M * ((2 : ℝ) ^ s.card) ≤
          (2 * (2 : ℝ) ^ s.card) * ((s.card : ℝ) + 1) * M := by
      have h1 : (0 : ℝ) ≤ ((2 : ℝ) ^ s.card) * M := mul_nonneg hpow_pos.le hM0
      have h2 : (s.card : ℝ) + 1 ≤ 2 * ((s.card : ℝ) + 1) := by
        linarith [Nat.cast_nonneg (α := ℝ) s.card]
      calc
        ((2 : ℝ) ^ s.card) * (s.card : ℝ) * M + M * ((2 : ℝ) ^ s.card)
            = (((2 : ℝ) ^ s.card) * M) * ((s.card : ℝ) + 1) := by ring
        _ ≤ (((2 : ℝ) ^ s.card) * M) * (2 * ((s.card : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h2 h1
        _ = (2 * (2 : ℝ) ^ s.card) * ((s.card : ℝ) + 1) * M := by ring
    exact (htri.trans (add_le_add hih hmul)).trans hsum_le

private lemma norm_finset_prod_one_sub_linear_le {α : Type*} (s : Finset α) (z : α → ℂ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hz : ∀ i ∈ s, ‖z i‖ ≤ M) :
    ‖(∏ i ∈ s, (1 - z i)) - (1 - ∑ i ∈ s, z i)‖ ≤
      ((2 : ℝ) ^ s.card) * ((s.card : ℝ) ^ 2) * M ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hza : ‖z a‖ ≤ M := hz a (Finset.mem_insert_self a s)
    have hs_z : ∀ i ∈ s, ‖z i‖ ≤ M := fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have hih := ih hs_z
    have hsub1 := norm_finset_prod_one_sub_sub_one_le s z hM0 hM1 hs_z
    have halg :
        (1 - z a) * (∏ i ∈ s, (1 - z i)) - (1 - (z a + ∑ i ∈ s, z i)) =
          ((∏ i ∈ s, (1 - z i)) - (1 - ∑ i ∈ s, z i)) -
            z a * ((∏ i ∈ s, (1 - z i)) - 1) := by ring
    rw [halg]
    have htri := norm_sub_le
      ((∏ i ∈ s, (1 - z i)) - (1 - ∑ i ∈ s, z i))
      (z a * ((∏ i ∈ s, (1 - z i)) - 1))
    rw [norm_mul] at htri
    have hmul : ‖z a‖ * ‖(∏ i ∈ s, (1 - z i)) - 1‖ ≤
        M * (((2 : ℝ) ^ s.card) * (s.card : ℝ) * M) :=
      mul_le_mul hza hsub1 (norm_nonneg _) hM0
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ s.card := pow_pos (by norm_num) _
    have hstep :
        ((2 : ℝ) ^ s.card) * ((s.card : ℝ) ^ 2) * M ^ 2 +
            M * (((2 : ℝ) ^ s.card) * (s.card : ℝ) * M) ≤
          ((2 : ℝ) ^ (s.card + 1)) * (((s.card : ℝ) + 1) ^ 2) * M ^ 2 := by
      have hp2 : (2 : ℝ) ^ (s.card + 1) = 2 * (2 : ℝ) ^ s.card := pow_succ' 2 s.card
      rw [hp2]
      have h1 : (0 : ℝ) ≤ ((2 : ℝ) ^ s.card) * M ^ 2 := by positivity
      have h2 : (s.card : ℝ) ^ 2 + (s.card : ℝ) ≤ 2 * (((s.card : ℝ) + 1) ^ 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) s.card]
      calc
        ((2 : ℝ) ^ s.card) * ((s.card : ℝ) ^ 2) * M ^ 2 +
            M * (((2 : ℝ) ^ s.card) * (s.card : ℝ) * M)
            = (((2 : ℝ) ^ s.card) * M ^ 2) * ((s.card : ℝ) ^ 2 + (s.card : ℝ)) := by ring
        _ ≤ (((2 : ℝ) ^ s.card) * M ^ 2) * (2 * (((s.card : ℝ) + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 h1
        _ = (2 * (2 : ℝ) ^ s.card) * (((s.card : ℝ) + 1) ^ 2) * M ^ 2 := by ring
    exact (htri.trans (add_le_add hih hmul)).trans hstep

private lemma exp_neg_two_abs_le_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp (-2 * |x|) ≤ 1 + x := by
  let y : ℝ := |x|
  have hy0 : 0 ≤ y := abs_nonneg x
  have hy1 : y ≤ 1 / 2 := hx
  have h1 : 1 - y ≤ 1 + x := by
    have := neg_abs_le x
    dsimp [y]; linarith
  have hpoly : 1 ≤ (1 - y) * (1 + 2 * y) := by nlinarith
  have hexp : 1 + 2 * y ≤ Real.exp (2 * y) := by
    have := Real.add_one_le_exp (2 * y)
    linarith
  have hmul : 1 ≤ (1 - y) * Real.exp (2 * y) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hpos : 0 < Real.exp (-2 * y) := Real.exp_pos _
  have hprod_one : Real.exp (-2 * y) * Real.exp (2 * y) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hle : Real.exp (-2 * y) ≤ 1 - y := by
    have := mul_le_mul_of_nonneg_left hmul hpos.le
    rwa [mul_one, ← mul_assoc, mul_comm (Real.exp (-2 * y)) (1 - y), mul_assoc,
      hprod_one, mul_one] at this
  exact hle.trans h1

private lemma tprod_pos_of_pos_of_summable_sub_one {α : Type*} {f : α → ℝ}
    (hf_pos : ∀ a : α, 0 < f a) (hsum : Summable (fun a : α => |f a - 1|)) :
    HasProd f (∏' a : α, f a) ∧ 0 < ∏' a : α, f a := by
  let g_c : α → ℂ → ℂ := fun a _ => ((f a - 1 : ℝ) : ℂ)
  have hunif := Summable.hasProdLocallyUniformlyOn_one_add
    (K := (Set.univ : Set ℂ)) (f := g_c) isOpen_univ hsum
    (Eventually.of_forall fun a _ _ => by
      dsimp [g_c]
      rw [Complex.norm_real, Real.norm_eq_abs])
    (fun _ => continuousOn_const)
  have hhp_c : HasProd (fun a : α => (f a : ℂ)) (∏' a : α, (1 + g_c a 0)) := by
    have h1 := hunif.hasProd (Set.mem_univ (0 : ℂ))
    refine h1.congr fun T => Finset.prod_congr rfl fun a _ => ?_
    dsimp [g_c]
    push_cast
    ring
  have hhp_re : HasProd f ((∏' a : α, (1 + g_c a 0)).re) := by
    have hre := (Complex.continuous_re.tendsto _).comp hhp_c
    refine hre.congr fun T => ?_
    dsimp only [Function.comp_def]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hmult : Multipliable f := ⟨_, hhp_re⟩
  have hhp : HasProd f (∏' a : α, f a) := hmult.hasProd
  have hcof : ∀ᶠ a : α in cofinite, |f a - 1| ≤ 1 / 2 := by
    have ht := hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    exact ht.mono fun a ha => ha.le
  have hB_fin : {a : α | ¬(|f a - 1| ≤ 1 / 2)}.Finite := eventually_cofinite.mp hcof
  let B : Finset α := hB_fin.toFinset
  let c_bad : ℝ := ∏ a ∈ B, min (1 : ℝ) (f a)
  have hc_bad_pos : 0 < c_bad :=
    Finset.prod_pos fun a _ => lt_min zero_lt_one (hf_pos a)
  let c_good : ℝ := Real.exp (-2 * ∑' a : α, |f a - 1|)
  have hc_good_pos : 0 < c_good := Real.exp_pos _
  have hT_ge : ∀ T : Finset α, c_bad * c_good ≤ ∏ a ∈ T, f a := by
    intro T
    rw [← Finset.prod_filter_mul_prod_filter_not T (· ∈ B)]
    have hbad_ge : c_bad ≤ ∏ a ∈ T.filter (· ∈ B), f a := by
      have hsub : T.filter (· ∈ B) ⊆ B := fun a ha => (Finset.mem_filter.mp ha).2
      calc
        c_bad = (∏ a ∈ B \ T.filter (· ∈ B), min (1 : ℝ) (f a)) *
            (∏ a ∈ T.filter (· ∈ B), min (1 : ℝ) (f a)) :=
              (Finset.prod_sdiff hsub).symm
        _ ≤ 1 * (∏ a ∈ T.filter (· ∈ B), min (1 : ℝ) (f a)) := by
              refine mul_le_mul_of_nonneg_right ?_
                (Finset.prod_nonneg fun a _ => (lt_min zero_lt_one (hf_pos a)).le)
              exact Finset.prod_le_one₀
                (fun a _ => (lt_min zero_lt_one (hf_pos a)).le)
                (fun a _ => min_le_left _ _)
        _ = ∏ a ∈ T.filter (· ∈ B), min (1 : ℝ) (f a) := one_mul _
        _ ≤ ∏ a ∈ T.filter (· ∈ B), f a :=
              Finset.prod_le_prod₀ (fun a _ => (lt_min zero_lt_one (hf_pos a)).le)
                (fun a _ => min_le_right _ _)
    have hgood_ge : c_good ≤ ∏ a ∈ T.filter (· ∉ B), f a := by
      have hsum_le :
          (∑ a ∈ T.filter (· ∉ B), |f a - 1|) ≤ ∑' a : α, |f a - 1| :=
        hsum.sum_le_tsum _ fun a _ => abs_nonneg _
      calc
        c_good ≤ Real.exp (-2 * ∑ a ∈ T.filter (· ∉ B), |f a - 1|) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (∑ a ∈ T.filter (· ∉ B), (-2 * |f a - 1|)) := by
          rw [Finset.mul_sum]
        _ = ∏ a ∈ T.filter (· ∉ B), Real.exp (-2 * |f a - 1|) :=
          Real.exp_sum _ _
        _ ≤ ∏ a ∈ T.filter (· ∉ B), f a := by
          refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun a ha => ?_
          have hnot : a ∉ B := (Finset.mem_filter.mp ha).2
          have habs : |f a - 1| ≤ 1 / 2 := by
            by_contra hgt
            exact hnot (hB_fin.mem_toFinset.mpr hgt)
          have h1 := exp_neg_two_abs_le_one_add habs
          linarith
    exact mul_le_mul hbad_ge hgood_ge hc_good_pos.le
      (Finset.prod_nonneg fun a _ => (hf_pos a).le)
  exact ⟨hhp, lt_of_lt_of_le (mul_pos hc_bad_pos hc_good_pos) (ge_of_tendsto' hhp hT_ge)⟩

/-- Product-formula bound on the number of finite places `u : FinPlace L` where a nonzero element
`x ∈ L` with `(D₀ : L) * x ∈ 𝓞 L` fails to be a `u`-adic unit (`‖x‖_u ≠ 1`):
`2 ^ (# bad places) ≤ (D₀ ^ 2 · M) ^ (∑_{w | ∞} deg(w))`. -/
private lemma card_finPlace_drop_le_arch {L : Type*} [Field L] [NumberField L]
    {D₀ : ℕ} (hD₀ : 0 < D₀) {x : L} (hx : x ≠ 0)
    (hx_int : IsIntegral ℤ ((D₀ : L) * x))
    {M : ℝ} (_hM_one : 1 ≤ M)
    (hM : ∀ w : NumberField.InfinitePlace L,
      ‖algebraMap L (Place.inf w).Completion x‖ ≤ M) :
    ∃ T_x : Finset (FinPlace L),
      (∀ u : FinPlace L, u ∉ T_x →
        ‖algebraMap L (Place.fin u).Completion x‖ = 1) ∧
      (2 : ℝ) ^ T_x.card ≤
        ((D₀ : ℝ) ^ 2 * M) ^ (∑ w : NumberField.InfinitePlace L, w.mult) := by
  let z : 𝓞 L := ⟨(D₀ : L) * x, hx_int⟩
  let y : 𝓞 L := (D₀ : 𝓞 L) * z
  have hD₀_ne : (D₀ : L) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
  have hy_val : (y : L) = (D₀ : L) * ((D₀ : L) * x) := by
    dsimp [y, z]
    rfl
  have hy_ne : (y : L) ≠ 0 := by
    rw [hy_val]
    exact mul_ne_zero hD₀_ne (mul_ne_zero hD₀_ne hx)
  have hsupp_fin : Function.HasFiniteMulSupport
      (fun v : Place L => v.abv (y : L) ^ v.deg) := by
    refine (Place.hasFiniteMulSupport hy_ne).subset fun v hv (he : v.abv (y : L) = 1) => hv ?_
    change v.abv (y : L) ^ v.deg = 1
    rw [he, one_pow]
  have hSy_fin : {u : FinPlace L | u.abv (y : L) < 1}.Finite := by
    refine (hsupp_fin.preimage Place.fin_injective.injOn).subset fun u (hu : u.abv (y : L) < 1) => ?_
    change (Place.fin u).abv (y : L) ^ (Place.fin u).deg ≠ 1
    rw [Place.abv_fin, Place.deg_fin]
    exact (pow_lt_one₀ (u.abv.nonneg _) hu u.deg_pos.ne').ne
  let T_x : Finset (FinPlace L) := hSy_fin.toFinset
  refine ⟨T_x, ?_, ?_⟩
  · intro u hu_not
    rw [Place.norm_algebraMap, Place.abv_fin]
    have hy_not_lt : ¬(u.abv (y : L) < 1) := fun hlt =>
      hu_not (hSy_fin.mem_toFinset.mpr hlt)
    have hy_le : u.abv (y : L) ≤ 1 := u.abv_le_one y
    have hy_eq1 : u.abv (y : L) = 1 := le_antisymm hy_le (not_lt.mp hy_not_lt)
    have hD_le : u.abv (D₀ : L) ≤ 1 := by
      simpa using u.abv_le_one (D₀ : 𝓞 L)
    have hz_le : u.abv (z : L) ≤ 1 := u.abv_le_one z
    have hz_pos : 0 < u.abv (z : L) := u.abv.pos (mul_ne_zero hD₀_ne hx)
    have hmul_yz : u.abv (y : L) = u.abv (D₀ : L) * u.abv (z : L) := by
      rw [hy_val, map_mul]
      rfl
    have hD_eq1 : u.abv (D₀ : L) = 1 := by nlinarith
    have hz_eq1 : u.abv (z : L) = 1 := by nlinarith
    have hzx : u.abv (z : L) = u.abv (D₀ : L) * u.abv x := by
      change u.abv ((D₀ : L) * x) = _
      exact map_mul u.abv (D₀ : L) x
    rw [hD_eq1, hz_eq1, one_mul] at hzx
    exact hzx.symm
  · have hfin_eq :
        (∏ᶠ u : FinPlace L, (Place.fin u).abv (y : L) ^ (Place.fin u).deg) =
          ∏ u ∈ T_x, u.abv (y : L) ^ u.deg := by
      simp_rw [Place.abv_fin, Place.deg_fin]
      refine finprod_eq_prod_of_mulSupport_subset _ (s := T_x) fun u hu => ?_
      rw [Function.mem_mulSupport] at hu
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      change u.abv (y : L) < 1
      refine lt_of_le_of_ne (u.abv_le_one y) fun heq => hu ?_
      rw [heq, one_pow]
    have hpf := Place.finprod_abv_pow_deg hy_ne
    rw [Place.finprod_split hsupp_fin, hfin_eq] at hpf
    have hu_pos : ∀ u ∈ T_x, 0 < u.abv (y : L) ^ u.deg :=
      fun u _ => pow_pos (u.abv.pos hy_ne) _
    have hu_half : ∀ u ∈ T_x, (2 : ℝ) ≤ (u.abv (y : L) ^ u.deg)⁻¹ := by
      intro u hu
      have hlt1 : u.abv (y : L) < 1 := hSy_fin.mem_toFinset.mp hu
      have hstep_eq := u.abv_eq_step hy_ne
      let k : ℤ := WithZero.log (u.valuation L (y : L))
      have hk_neg : k ≤ -1 := by
        by_contra hge
        have hk0 : (0 : ℤ) ≤ k := by omega
        have hge1 : (1 : ℝ) ≤ u.step ^ k := by
          simpa using zpow_le_zpow_right₀ u.one_lt_step.le hk0
        linarith
      have habv_le : u.abv (y : L) ≤ (u.step)⁻¹ := by
        rw [hstep_eq]
        simpa [zpow_neg_one] using zpow_le_zpow_right₀ u.one_lt_step.le hk_neg
      have hpow_le : u.abv (y : L) ^ u.deg ≤ (u.asIdeal.absNorm : ℝ)⁻¹ := by
        calc
          u.abv (y : L) ^ u.deg ≤ ((u.step)⁻¹) ^ u.deg :=
            pow_le_pow_left₀ (u.abv.nonneg _) habv_le u.deg
          _ = (u.step ^ u.deg)⁻¹ := inv_pow u.step u.deg
          _ = (u.asIdeal.absNorm : ℝ)⁻¹ := by rw [u.step_pow_deg]
      have hq_ge2 : (2 : ℝ) ≤ (u.asIdeal.absNorm : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm u))
      have hinv_ge : (u.asIdeal.absNorm : ℝ) ≤ (u.abv (y : L) ^ u.deg)⁻¹ := by
        rw [le_inv_comm₀ (by linarith) (hu_pos u hu)]
        exact hpow_le
      exact hq_ge2.trans hinv_ge
    have hinv_eq :
        (∏ u ∈ T_x, (u.abv (y : L) ^ u.deg)⁻¹) =
          ∏ w : NumberField.InfinitePlace L, (Place.inf w).abv (y : L) ^ (Place.inf w).deg := by
      rw [Finset.prod_inv_distrib]
      exact (eq_inv_of_mul_eq_one_left hpf).symm
    calc
      (2 : ℝ) ^ T_x.card = ∏ _u ∈ T_x, (2 : ℝ) := by rw [Finset.prod_const]
      _ ≤ ∏ u ∈ T_x, (u.abv (y : L) ^ u.deg)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num) hu_half
      _ = ∏ w : NumberField.InfinitePlace L, (Place.inf w).abv (y : L) ^ (Place.inf w).deg :=
          hinv_eq
      _ ≤ ∏ w : NumberField.InfinitePlace L, ((D₀ : ℝ) ^ 2 * M) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg ((Place.inf w).abv.nonneg _) _)
            fun w _ => ?_
          rw [Place.deg_inf]
          refine pow_le_pow_left₀ ((Place.inf w).abv.nonneg _) ?_ w.mult
          rw [← Place.norm_algebraMap, hy_val, map_mul, map_mul, norm_mul, norm_mul]
          have hD_inf :
              ‖algebraMap L (Place.inf w).Completion (D₀ : L)‖ = (D₀ : ℝ) := by
            rw [← Place.Infinity.norm_embedding, Place.Infinity.embedding_algebraMap,
              map_natCast, Complex.norm_natCast]
          rw [hD_inf]
          calc
            (D₀ : ℝ) * ((D₀ : ℝ) * ‖algebraMap L (Place.inf w).Completion x‖)
                ≤ (D₀ : ℝ) * ((D₀ : ℝ) * M) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hM w) (Nat.cast_nonneg D₀))
                    (Nat.cast_nonneg D₀)
            _ = (D₀ : ℝ) ^ 2 * M := by ring
      _ = ((D₀ : ℝ) ^ 2 * M) ^ (∑ w : NumberField.InfinitePlace L, w.mult) := by
          rw [Finset.prod_pow_eq_pow_sum]

/-! ### Zero-Frequency Orbit Support, Strict Pole-Order Drop, and Mackey Degree-`1` Bijection -/

private lemma rayOrbMk_rayAct {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (σ : Gal(E/F)) (i : R) :
    rayOrbMk V (V.rayAct σ i) = rayOrbMk V i := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  exact Quotient.sound ⟨σ, rfl⟩

private lemma rayOrbMk_out {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (θ : BoundaryRayOrbit V) :
    rayOrbMk V θ.out = θ := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  exact Quotient.out_eq θ

private def zeroOrbitSet {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (ξ : VectorGroupPoint V) : Finset (BoundaryRayOrbit V) :=
  Finset.univ.filter (fun θ => vectorGroupOrbitEquiv V ξ θ = 0)

private lemma mem_zeroOrbitSet_iff {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (ξ : VectorGroupPoint V) (θ : BoundaryRayOrbit V) :
    θ ∈ zeroOrbitSet V ξ ↔ vectorGroupOrbitEquiv V ξ θ = 0 := by
  simp [zeroOrbitSet]

private lemma zeroOrbitSet_zero {F E R : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    zeroOrbitSet V 0 = Finset.univ := by
  ext θ
  simp only [mem_zeroOrbitSet_iff, Finset.mem_univ, iff_true]
  funext j
  exact vectorGroupOrbitEquiv_zero V θ j

private lemma exists_notMem_zeroOrbitSet_of_ne_zero {F E R : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {ξ : VectorGroupPoint V} (hξ : ξ ≠ 0) :
    ∃ θ₀ : BoundaryRayOrbit V, θ₀ ∉ zeroOrbitSet V ξ := by
  by_contra hall
  push Not at hall
  apply hξ
  apply (vectorGroupOrbitEquiv V).injective
  funext θ j
  rw [(mem_zeroOrbitSet_iff V ξ θ).mp (hall θ), Pi.zero_apply, vectorGroupOrbitEquiv_zero]

/-- The Picard rank `rank Pic(X) = dim_ℚ (⊕_{i ∈ R} ℚ[D_i])^{Gal(E/F)}` equals `#(R / Gal(E/F))`. -/
theorem vectorPicardRank_eq_boundaryOrbitCount_aux {F E R : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    vectorPicardRank V = boundaryOrbitCount V := by
  let e : gInvariantBoundaryDiv V ≃ₗ[ℚ] (BoundaryRayOrbit V → ℚ) :=
    { toFun := fun d θ => d.1 θ.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun i => f (rayOrbMk V i), fun σ i => congrArg f (rayOrbMk_rayAct V σ i)⟩
      left_inv := fun d => by
        ext i
        dsimp only
        obtain ⟨σ, hσ⟩ := exists_rayAct_out_eq V (θ := rayOrbMk V i) (i := i) rfl
        have hd := d.2 σ (rayOrbMk V i).out
        rw [hσ] at hd
        exact hd.symm
      right_inv := fun f => by
        ext θ
        dsimp only
        let _ : MulAction Gal(E/F) R := vectorRayMulAction V
        exact congrArg f (Quotient.out_eq θ) }
  unfold vectorPicardRank boundaryOrbitCount
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_eq_nat_card]

private def critOrbitsIn {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (J : Finset (BoundaryRayOrbit V)) : Finset (CriticalWeightOneOrbit V hm_gal hM) :=
  letI : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  Finset.univ.filter (fun O => ∀ i : R, O.out.1 i ≠ 0 → rayOrbMk V i ∈ J)

private lemma mem_critOrbitsIn_iff {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (J : Finset (BoundaryRayOrbit V)) (O : CriticalWeightOneOrbit V hm_gal hM) :
    O ∈ critOrbitsIn V hm_pos hm_gal hM J ↔
      ∀ i : R, O.out.1 i ≠ 0 → rayOrbMk V i ∈ J := by
  let _ : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  change O ∈ Finset.univ.filter _ ↔ _
  simp

private lemma mem_critOrbitsIn_of_eq {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (J : Finset (BoundaryRayOrbit V))
    {O : CriticalWeightOneOrbit V hm_gal hM}
    {w : CriticalWeightOneSubtype m M_mult}
    (hw :
      (letI : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
        criticalWeightOneMulAction V hm_gal hM
      Quotient.mk (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult)) w) = O) :
    O ∈ critOrbitsIn V hm_pos hm_gal hM J ↔
      ∀ i : R, w.1 i ≠ 0 → rayOrbMk V i ∈ J := by
  rw [mem_critOrbitsIn_iff]
  let _ : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
    criticalWeightOneMulAction V hm_gal hM
  obtain ⟨σ, hσ⟩ := Quotient.exact (hw.trans (Quotient.out_eq O).symm)
  have hvec : ∀ j : R, w.1 j = O.out.1 (V.rayAct σ⁻¹ j) :=
    fun j => congrFun (congrArg Subtype.val hσ).symm j
  constructor
  · intro hO i hwi
    rw [hvec i] at hwi
    have hmem := hO (V.rayAct σ⁻¹ i) hwi
    rwa [rayOrbMk_rayAct] at hmem
  · intro hwJ i hOi
    have hwi : w.1 (V.rayAct σ i) ≠ 0 := by
      rw [hvec (V.rayAct σ i), ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Equiv.Perm.one_apply]
      exact hOi
    have hmem := hwJ (V.rayAct σ i) hwi
    rwa [rayOrbMk_rayAct] at hmem

private lemma one_le_moermanVectorLogExponent {F E R : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R) (m : R → ℕ) (M_mult : Set (R → ℕ)) :
    1 ≤ moermanVectorLogExponent V m M_mult := by
  unfold moermanVectorLogExponent
  rw [vectorPicardRank_eq_boundaryOrbitCount_aux]
  unfold boundaryOrbitCount
  have hne : Nonempty (BoundaryRayOrbit V) := ⟨rayOrbMk V (Classical.arbitrary R)⟩
  have hpos : 0 < Nat.card (BoundaryRayOrbit V) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  omega

private lemma card_critOrbitsIn_univ {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) :
    critOrbitsIn V hm_pos hm_gal hM Finset.univ =
      @Finset.univ (CriticalWeightOneOrbit V hm_gal hM)
        (fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM) ∧
    (critOrbitsIn V hm_pos hm_gal hM Finset.univ).card =
      moermanVectorLogExponent V m M_mult := by
  let _ : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  have huniv : critOrbitsIn V hm_pos hm_gal hM Finset.univ = Finset.univ := by
    ext O
    simp [mem_critOrbitsIn_iff]
  refine ⟨huniv, ?_⟩
  rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_criticalWeightOneOrbit_eq V hm_pos hm_gal hM]
  unfold moermanVectorLogExponent
  rw [vectorPicardRank_eq_boundaryOrbitCount_aux]

private lemma card_critOrbitsIn_le {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (J : Finset (BoundaryRayOrbit V)) :
    (critOrbitsIn V hm_pos hm_gal hM J).card ≤ moermanVectorLogExponent V m M_mult := by
  let _ : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  have hsub : critOrbitsIn V hm_pos hm_gal hM J ⊆
      critOrbitsIn V hm_pos hm_gal hM Finset.univ := by
    rw [(card_critOrbitsIn_univ V hm_pos hm_gal hM).1]
    exact Finset.subset_univ _
  exact (Finset.card_le_card hsub).trans (card_critOrbitsIn_univ V hm_pos hm_gal hM).2.le

private lemma card_critOrbitsIn_lt_of_ne_zero {F E R : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {ξ : VectorGroupPoint V} (hξ : ξ ≠ 0) :
    (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ)).card <
      moermanVectorLogExponent V m M_mult := by
  let _ : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  obtain ⟨θ₀, hθ₀⟩ := exists_notMem_zeroOrbitSet_of_ne_zero V hξ
  let w₀ : CriticalWeightOneSubtype m M_mult :=
    ⟨singleRayVec θ₀.out (m θ₀.out), singleRayVec_isCriticalWeightOne hm_pos hM θ₀.out⟩
  let O₀ : CriticalWeightOneOrbit V hm_gal hM :=
    (letI : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
      criticalWeightOneMulAction V hm_gal hM
    Quotient.mk (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult)) w₀)
  have hO₀_not : O₀ ∉ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ) := by
    rw [mem_critOrbitsIn_of_eq V hm_pos hm_gal hM (zeroOrbitSet V ξ) rfl]
    intro hall
    have hnz : w₀.1 θ₀.out ≠ 0 := by
      change singleRayVec θ₀.out (m θ₀.out) θ₀.out ≠ 0
      unfold singleRayVec
      rw [ite_eq_left rfl]
      have := hm_pos θ₀.out
      omega
    have hmem := hall θ₀.out hnz
    rw [rayOrbMk_out] at hmem
    exact hθ₀ hmem
  have hO₀_univ : O₀ ∈ critOrbitsIn V hm_pos hm_gal hM Finset.univ := by
    rw [(card_critOrbitsIn_univ V hm_pos hm_gal hM).1]
    exact Finset.mem_univ O₀
  have hssub :
      critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ) ⊂
        critOrbitsIn V hm_pos hm_gal hM Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, fun heq => hO₀_not (heq ▸ hO₀_univ)⟩
    rw [(card_critOrbitsIn_univ V hm_pos hm_gal hM).1]
    exact Finset.subset_univ _
  exact (Finset.card_lt_card hssub).trans_eq (card_critOrbitsIn_univ V hm_pos hm_gal hM).2

private def critOrbitCosetVec {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM)
    (q : Gal(E/F) ⧸ vecStabilizer V O.out.1) : CriticalWeightOneSubtype m M_mult :=
  letI : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
    criticalWeightOneMulAction V hm_gal hM
  Quotient.liftOn' q (fun σ : Gal(E/F) => σ • O.out) fun a b hab => by
    have hmem : a⁻¹ * b ∈ vecStabilizer V O.out.1 := QuotientGroup.leftRel_apply.mp hab
    have hfix_vec : (letI := vectorMultMulAction V; (a⁻¹ * b) • O.out.1) = O.out.1 := hmem
    have hfix : (a⁻¹ * b) • O.out = O.out := Subtype.ext hfix_vec
    have hb : b = a * (a⁻¹ * b) := by group
    conv_rhs => rw [hb, mul_smul, hfix]

private lemma critOrbitCosetVec_orb {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM)
    (q : Gal(E/F) ⧸ vecStabilizer V O.out.1) :
    (letI : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
      criticalWeightOneMulAction V hm_gal hM
    Quotient.mk (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult))
      (critOrbitCosetVec V hm_gal hM O q)) = O := by
  let _ : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
    criticalWeightOneMulAction V hm_gal hM
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  exact (@Quotient.sound _ (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult))
    _ _ ⟨σ, rfl⟩).trans (Quotient.out_eq O)

/-- Orbit-stabilizer bijection between `D_w`-invariant critical weight-`1` vectors supported on `J`
and pairs `(O, u)` with `O ∈ critOrbitsIn V hm_pos hm_gal hM J` and `u | v` of relative degree `1`
in `vecOrbitField V O.out.1`. -/
private def dwCritVecEquivDegOnePlace {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {v : FinPlace F}
    (hunr : ∀ z : FinPlace E, z.comap (algebraMap F E) = v → z.relE (algebraMap F E) = 1)
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v)
    (J : Finset (BoundaryRayOrbit V)) :
    {k : R → ℕ // IsCriticalWeightOneVec m M_mult k ∧
      (∀ i : R, k i ≠ 0 → rayOrbMk V i ∈ J) ∧
      (∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i)} ≃
    (Σ O : ↥(critOrbitsIn V hm_pos hm_gal hM J),
      {u : ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v}) //
        u.1.relF (algebraMap F (vecOrbitField V O.1.out.1)) = 1}) := by
  let _ : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
    criticalWeightOneMulAction V hm_gal hM
  have hcosetVec_inj : ∀ O : CriticalWeightOneOrbit V hm_gal hM,
      Function.Injective (critOrbitCosetVec V hm_gal hM O) := by
    intro O q₁ q₂ h
    obtain ⟨σ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨σ₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    apply QuotientGroup.eq.mpr
    change (letI := vectorMultMulAction V; (σ₁⁻¹ * σ₂) • O.out.1) = O.out.1
    have hval : (σ₁ • O.out).1 = (σ₂ • O.out).1 := congrArg Subtype.val h
    ext i
    have hi := congrFun hval (V.rayAct σ₁ i)
    change O.out.1 (V.rayAct σ₁⁻¹ (V.rayAct σ₁ i)) =
      O.out.1 (V.rayAct σ₂⁻¹ (V.rayAct σ₁ i)) at hi
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Equiv.Perm.one_apply] at hi
    change O.out.1 (V.rayAct (σ₁⁻¹ * σ₂)⁻¹ i) = O.out.1 i
    rw [mul_inv_rev, inv_inv, map_mul, Equiv.Perm.mul_apply]
    exact hi.symm
  have hcosetVec_smul : ∀ (O : CriticalWeightOneOrbit V hm_gal hM) (g : Gal(E/F))
      (q : Gal(E/F) ⧸ vecStabilizer V O.out.1),
      critOrbitCosetVec V hm_gal hM O (g • q) = g • critOrbitCosetVec V hm_gal hM O q := by
    intro O g q
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    change (g * σ) • O.out = g • (σ • O.out)
    exact mul_smul g σ O.out
  have hfix_iff : ∀ (O : CriticalWeightOneOrbit V hm_gal hM)
      (q : Gal(E/F) ⧸ vecStabilizer V O.out.1),
      (∀ d : decompSubgroup F w, (d : Gal(E/F)) • q = q) ↔
        (∀ σ ∈ decompSubgroup F w, ∀ i : R,
          (critOrbitCosetVec V hm_gal hM O q).1 (V.rayAct σ i) =
            (critOrbitCosetVec V hm_gal hM O q).1 i) := by
    intro O q
    constructor
    · intro hfix σ hσ i
      have hd_inv : σ⁻¹ ∈ decompSubgroup F w := (decompSubgroup F w).inv_mem hσ
      have hq := congrArg (critOrbitCosetVec V hm_gal hM O) (hfix ⟨σ⁻¹, hd_inv⟩)
      rw [hcosetVec_smul] at hq
      have hval := congrFun (congrArg Subtype.val hq) i
      change (critOrbitCosetVec V hm_gal hM O q).1 (V.rayAct (σ⁻¹)⁻¹ i) =
        (critOrbitCosetVec V hm_gal hM O q).1 i at hval
      rwa [inv_inv] at hval
    · intro hinv d
      apply hcosetVec_inj O
      rw [hcosetVec_smul]
      apply Subtype.ext
      ext i
      change (critOrbitCosetVec V hm_gal hM O q).1 (V.rayAct (d : Gal(E/F))⁻¹ i) =
        (critOrbitCosetVec V hm_gal hM O q).1 i
      exact hinv (d : Gal(E/F))⁻¹ ((decompSubgroup F w).inv_mem d.2) i
  let invMap :
      (Σ O : ↥(critOrbitsIn V hm_pos hm_gal hM J),
        {u : ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v}) //
          u.1.relF (algebraMap F (vecOrbitField V O.1.out.1)) = 1}) →
      {k : R → ℕ // IsCriticalWeightOneVec m M_mult k ∧
        (∀ i : R, k i ≠ 0 → rayOrbMk V i ∈ J) ∧
        (∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i)} :=
    fun ⟨O, u⟩ =>
      let q := (mackeyFixedCosetEquivDegOne (vecStabilizer V O.1.out.1) hunr hw).symm u
      let w_vec := critOrbitCosetVec V hm_gal hM O.1 q.1
      ⟨w_vec.1, w_vec.2,
        (mem_critOrbitsIn_of_eq V hm_pos hm_gal hM J
          (critOrbitCosetVec_orb V hm_gal hM O.1 q.1)).mp O.2,
        (hfix_iff O.1 q.1).mp q.2⟩
  refine (Equiv.ofBijective invMap ⟨?_, ?_⟩).symm
  · rintro ⟨O₁, u₁⟩ ⟨O₂, u₂⟩ heq
    let q₁ := (mackeyFixedCosetEquivDegOne (vecStabilizer V O₁.1.out.1) hunr hw).symm u₁
    let q₂ := (mackeyFixedCosetEquivDegOne (vecStabilizer V O₂.1.out.1) hunr hw).symm u₂
    have hw_val : (critOrbitCosetVec V hm_gal hM O₁.1 q₁.1).1 =
        (critOrbitCosetVec V hm_gal hM O₂.1 q₂.1).1 := by
      exact congrArg (fun x => x.1) heq
    have hw_eq : critOrbitCosetVec V hm_gal hM O₁.1 q₁.1 =
        critOrbitCosetVec V hm_gal hM O₂.1 q₂.1 :=
      Subtype.ext hw_val
    have hO_val : O₁.1 = O₂.1 :=
      (critOrbitCosetVec_orb V hm_gal hM O₁.1 q₁.1).symm.trans
        ((congrArg (Quotient.mk _) hw_eq).trans (critOrbitCosetVec_orb V hm_gal hM O₂.1 q₂.1))
    have hO : O₁ = O₂ := Subtype.ext hO_val
    subst hO
    have hq_val : q₁.1 = q₂.1 := hcosetVec_inj O₁.1 hw_eq
    have hq : q₁ = q₂ := Subtype.ext hq_val
    have hu : u₁ = u₂ := by
      have := congrArg (mackeyFixedCosetEquivDegOne (vecStabilizer V O₁.1.out.1) hunr hw) hq
      simpa [q₁, q₂] using this
    rw [hu]
  · rintro ⟨k, hk_crit, hk_J, hk_dw⟩
    let w_k : CriticalWeightOneSubtype m M_mult := ⟨k, hk_crit⟩
    let O_k : CriticalWeightOneOrbit V hm_gal hM :=
      Quotient.mk (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult)) w_k
    have hO_mem : O_k ∈ critOrbitsIn V hm_pos hm_gal hM J :=
      (mem_critOrbitsIn_of_eq V hm_pos hm_gal hM J rfl).mpr hk_J
    obtain ⟨σ, hσ⟩ := Quotient.exact (Quotient.out_eq O_k)
    let q₀ : Gal(E/F) ⧸ vecStabilizer V O_k.out.1 := QuotientGroup.mk (σ⁻¹)
    have hwk_eq : critOrbitCosetVec V hm_gal hM O_k q₀ = w_k := by
      change σ⁻¹ • O_k.out = w_k
      have h1 := congrArg (fun x => σ⁻¹ • x) hσ
      simpa [smul_smul] using h1.symm
    have hfix_q : ∀ d : decompSubgroup F w, (d : Gal(E/F)) • q₀ = q₀ := by
      rw [hfix_iff O_k]
      simpa [hwk_eq] using hk_dw
    let u_k := mackeyFixedCosetEquivDegOne (vecStabilizer V O_k.out.1) hunr hw ⟨q₀, hfix_q⟩
    refine ⟨⟨⟨O_k, hO_mem⟩, u_k⟩, ?_⟩
    apply Subtype.ext
    dsimp [invMap, u_k]
    rw [Equiv.symm_apply_apply, hwk_eq]

private lemma dwCritVecEquivDegOnePlace_orbit {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {v : FinPlace F}
    (hunr : ∀ z : FinPlace E, z.comap (algebraMap F E) = v → z.relE (algebraMap F E) = 1)
    {w : FinPlace E} (hw : w.comap (algebraMap F E) = v)
    (J : Finset (BoundaryRayOrbit V))
    (k : {k : R → ℕ // IsCriticalWeightOneVec m M_mult k ∧
      (∀ i : R, k i ≠ 0 → rayOrbMk V i ∈ J) ∧
      (∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i)}) :
    (dwCritVecEquivDegOnePlace V hm_pos hm_gal hM hunr hw J k).1.1 =
      (letI : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
        criticalWeightOneMulAction V hm_gal hM
      Quotient.mk (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult))
        ⟨k.1, k.2.1⟩) := by
  let p := dwCritVecEquivDegOnePlace V hm_pos hm_gal hM hunr hw J k
  have hsymm : (dwCritVecEquivDegOnePlace V hm_pos hm_gal hM hunr hw J).symm p = k :=
    Equiv.symm_apply_apply _ k
  let q := (mackeyFixedCosetEquivDegOne (vecStabilizer V p.1.1.out.1) hunr hw).symm p.2
  have hk_val : k.1 = (critOrbitCosetVec V hm_gal hM p.1.1 q.1).1 := by
    rw [← hsymm]
    rfl
  have hk_sub : (⟨k.1, k.2.1⟩ : CriticalWeightOneSubtype m M_mult) =
      critOrbitCosetVec V hm_gal hM p.1.1 q.1 :=
    Subtype.ext hk_val
  rw [hk_sub]
  exact (critOrbitCosetVec_orb V hm_gal hM p.1.1 q.1).symm

/-! ### Shifted Dedekind Zeta Factors `regCritOrbitL` and Vertical-Strip Convexity -/

private def orbitSlope {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM) : ℝ :=
  ∑ i : R, lam i * (O.out.1 i : ℝ)

private lemma orbitSlope_pos {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} (hlam_pos : ∀ i : R, 0 < lam i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM) :
    0 < orbitSlope V hm_gal lam hM O :=
  orbitAlphaWeight_pos hlam_pos O.out

private def orbitShiftedArg {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM) (s : ℂ) : ℂ :=
  1 + (orbitSlope V hm_gal lam hM O : ℂ) * (s - (a : ℂ))

private lemma orbitShiftedArg_at_a {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM) :
    orbitShiftedArg V hm_gal lam a hM O (a : ℂ) = 1 := by
  simp [orbitShiftedArg]

private lemma orbitShiftedArg_re {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM) (s : ℂ) :
    (orbitShiftedArg V hm_gal lam a hM O s).re =
      1 + orbitSlope V hm_gal lam hM O * (s.re - a) := by
  simp [orbitShiftedArg]

private lemma orbitShiftedArg_im {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM) (s : ℂ) :
    (orbitShiftedArg V hm_gal lam a hM O s).im =
      orbitSlope V hm_gal lam hM O * s.im := by
  simp [orbitShiftedArg]

private def regCritOrbitL {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM) (s : ℂ) : ℂ :=
  ((orbitSlope V hm_gal lam hM O : ℂ))⁻¹ *
    SphericalGrossenchar.poleRemovedL1 (vecOrbitField V O.out.1)
      (orbitShiftedArg V hm_gal lam a hM O s)

private lemma differentiable_regCritOrbitL {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM) :
    Differentiable ℂ (regCritOrbitL V hm_gal lam a hM O) := by
  unfold regCritOrbitL orbitShiftedArg
  have hlin : Differentiable ℂ
      (fun s : ℂ => 1 + (orbitSlope V hm_gal lam hM O : ℂ) * (s - (a : ℂ))) :=
    (differentiable_const (1 : ℂ)).add
      ((differentiable_id.sub_const (a : ℂ)).const_mul _)
  exact (SphericalGrossenchar.differentiable_poleRemovedL1.comp hlin).const_mul _

private lemma regCritOrbitL_at_a {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM) :
    regCritOrbitL V hm_gal lam a hM O (a : ℂ) =
      ((((orbitSlope V hm_gal lam hM O)⁻¹ *
        SphericalGrossenchar.residueL1 (vecOrbitField V O.out.1)) : ℝ) : ℂ) := by
  unfold regCritOrbitL
  rw [orbitShiftedArg_at_a, SphericalGrossenchar.poleRemovedL1_one]
  push_cast
  rfl

private lemma prod_regCritOrbitL_at_a {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) :
    (∏ O ∈ critOrbitsIn V hm_pos hm_gal hM Finset.univ,
      regCritOrbitL V hm_gal lam a hM O (a : ℂ)) =
      ((moermanAlphaConstant V hm_gal lam hM * moermanPicardLStar V hm_gal hM : ℝ) : ℂ) := by
  let _ : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  rw [(card_critOrbitsIn_univ V hm_pos hm_gal hM).1]
  simp_rw [regCritOrbitL_at_a]
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib]
  unfold moermanAlphaConstant moermanPicardLStar orbitSlope
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]

private lemma regCritOrbitL_eq_of_ne {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} (hlam_pos : ∀ i : R, 0 < lam i)
    (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (O : CriticalWeightOneOrbit V hm_gal hM) {s : ℂ} (hs : s ≠ (a : ℂ)) :
    regCritOrbitL V hm_gal lam a hM O s =
      (s - (a : ℂ)) *
        (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L
          (orbitShiftedArg V hm_gal lam a hM O s) := by
  have hc_pos := orbitSlope_pos V hm_gal hlam_pos hM O
  have hc_ne : (orbitSlope V hm_gal lam hM O : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hu_ne : orbitShiftedArg V hm_gal lam a hM O s ≠ 1 := by
    unfold orbitShiftedArg
    intro heq
    have hmul : (orbitSlope V hm_gal lam hM O : ℂ) * (s - (a : ℂ)) = 0 := by
      linear_combination heq
    exact sub_ne_zero.mpr hs ((mul_eq_zero.mp hmul).resolve_left hc_ne)
  unfold regCritOrbitL
  rw [SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hu_ne]
  have hsub : orbitShiftedArg V hm_gal lam a hM O s - 1 =
      (orbitSlope V hm_gal lam hM O : ℂ) * (s - (a : ℂ)) := by
    unfold orbitShiftedArg
    ring
  rw [hsub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]

private lemma exists_regCritOrbitL_vertical_bound {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} (hlam_pos : ∀ i : R, 0 < lam i)
    (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {σ_hi : ℝ} (hσ_hi : a < σ_hi) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ (O : CriticalWeightOneOrbit V hm_gal hM) {s : ℂ},
        (7 / 8 : ℝ) ≤ (orbitShiftedArg V hm_gal lam a hM O s).re →
        s.re ≤ σ_hi →
        ‖regCritOrbitL V hm_gal lam a hM O s‖ ≤
          C_L * (1 + |s.im|) ^ (Module.finrank ℚ E + 1) := by
  let _ : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  have hsingle : ∀ O : CriticalWeightOneOrbit V hm_gal hM,
      ∃ C_O : ℝ, 0 < C_O ∧
        ∀ {s : ℂ}, (7 / 8 : ℝ) ≤ (orbitShiftedArg V hm_gal lam a hM O s).re →
          s.re ≤ σ_hi →
          ‖regCritOrbitL V hm_gal lam a hM O s‖ ≤
            C_O * (1 + |s.im|) ^ (Module.finrank ℚ E + 1) := by
    intro O
    let F_O := vecOrbitField V O.out.1
    let c_O := orbitSlope V hm_gal lam hM O
    have hc_pos : 0 < c_O := orbitSlope_pos V hm_gal hlam_pos hM O
    obtain ⟨C₁, hC₁_pos, hconv⟩ :=
      SphericalGrossenchar.poleRemovedL1_vertical_strip_convexity
        (F := F_O) (ε := 1 / 2) (by norm_num) (by norm_num)
    let L_32 : ℝ := ((1 : SphericalGrossenchar F_O).L ((3 / 2 : ℝ) : ℂ)).re
    have hL32_pos : 0 < L_32 :=
      (SphericalGrossenchar.L_one_real_pos (F := F_O) (by norm_num : (1 : ℝ) < 3 / 2)).2
    let M_im : ℝ := 2 + c_O
    have hMim_pos : 0 < M_im := by dsimp [M_im]; linarith
    let M_re : ℝ := 1 + (σ_hi - a) + (8 * c_O)⁻¹
    have hMre_pos : 0 < M_re := by
      dsimp [M_re]
      have : 0 < (8 * c_O)⁻¹ := inv_pos.mpr (by linarith)
      linarith
    let C_O : ℝ :=
      c_O⁻¹ * (C₁ * (M_im ^ (Module.finrank ℚ E + 1))) + M_re * L_32
    have hCO_pos : 0 < C_O := by dsimp [C_O]; positivity
    refine ⟨C_O, hCO_pos, fun {s} hu_lo hs_hi => ?_⟩
    let u := orbitShiftedArg V hm_gal lam a hM O s
    have hu_im : |u.im| = c_O * |s.im| := by
      rw [orbitShiftedArg_im, abs_mul, abs_of_pos hc_pos]
    have hdeg_le : (Module.finrank ℚ F_O : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by
      have hdvd : Module.finrank ℚ F_O ≤ Module.finrank ℚ E := by
        rw [← Module.finrank_mul_finrank ℚ F_O E]
        exact Nat.le_mul_of_pos_right _ Module.finrank_pos
      exact_mod_cast hdvd
    by_cases hu_hi : u.re ≤ 3 / 2
    · have hu_mhalf : (-1 / 2 : ℝ) ≤ u.re := by linarith
      have hu_32 : u.re ≤ 1 + 1 / 2 := by linarith
      have h1 := hconv hu_mhalf hu_32
      have hexp_le :
          (Module.finrank ℚ F_O : ℝ) * (1 + 1 / 2 - u.re) / (3 / 2 + 1 / 2) ≤
            (Module.finrank ℚ E : ℝ) := by
        have hfrac : (1 + 1 / 2 - u.re) / (3 / 2 + 1 / 2) ≤ 1 := by linarith
        calc
          (Module.finrank ℚ F_O : ℝ) * (1 + 1 / 2 - u.re) / (3 / 2 + 1 / 2)
              = (Module.finrank ℚ F_O : ℝ) * ((1 + 1 / 2 - u.re) / (3 / 2 + 1 / 2)) :=
                mul_div_assoc _ _ _
          _ ≤ (Module.finrank ℚ F_O : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
          _ ≤ (Module.finrank ℚ E : ℝ) := by linarith
      have hbase_ge1 : (1 : ℝ) ≤ 2 + |u.im| := by linarith [abs_nonneg u.im]
      have hrpow_le :
          (2 + |u.im|) ^
              ((Module.finrank ℚ F_O : ℝ) * (1 + 1 / 2 - u.re) / (3 / 2 + 1 / 2)) ≤
            (2 + |u.im|) ^ (Module.finrank ℚ E) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
      have h2im_le : 2 + |u.im| ≤ M_im * (1 + |s.im|) := by
        rw [hu_im]
        dsimp [M_im]
        nlinarith [abs_nonneg s.im, hc_pos.le]
      have hpole_le :
          ‖SphericalGrossenchar.poleRemovedL1 F_O u‖ ≤
            C₁ * (M_im ^ (Module.finrank ℚ E + 1)) *
              (1 + |s.im|) ^ (Module.finrank ℚ E + 1) := by
        calc
          ‖SphericalGrossenchar.poleRemovedL1 F_O u‖
              ≤ C₁ * (2 + |u.im|) * (2 + |u.im|) ^ (Module.finrank ℚ E) :=
                h1.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
          _ = C₁ * (2 + |u.im|) ^ (Module.finrank ℚ E + 1) := by
                rw [pow_succ', ← mul_assoc]
          _ ≤ C₁ * (M_im * (1 + |s.im|)) ^ (Module.finrank ℚ E + 1) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) h2im_le _) hC₁_pos.le
          _ = C₁ * (M_im ^ (Module.finrank ℚ E + 1)) *
                (1 + |s.im|) ^ (Module.finrank ℚ E + 1) := by
                rw [mul_pow, ← mul_assoc]
      have hreg_norm :
          ‖regCritOrbitL V hm_gal lam a hM O s‖ =
            c_O⁻¹ * ‖SphericalGrossenchar.poleRemovedL1 F_O u‖ := by
        unfold regCritOrbitL
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      rw [hreg_norm]
      calc
        c_O⁻¹ * ‖SphericalGrossenchar.poleRemovedL1 F_O u‖
            ≤ c_O⁻¹ * (C₁ * (M_im ^ (Module.finrank ℚ E + 1)) *
                (1 + |s.im|) ^ (Module.finrank ℚ E + 1)) :=
              mul_le_mul_of_nonneg_left hpole_le (inv_nonneg.mpr hc_pos.le)
        _ ≤ C_O * (1 + |s.im|) ^ (Module.finrank ℚ E + 1) := by
              have hpow_nn : 0 ≤ (1 + |s.im|) ^ (Module.finrank ℚ E + 1) :=
                pow_nonneg (by linarith [abs_nonneg s.im]) _
              have hterm_nn : 0 ≤ M_re * L_32 := mul_nonneg hMre_pos.le hL32_pos.le
              dsimp [C_O]
              nlinarith
    · push Not at hu_hi
      have hs_ne : s ≠ (a : ℂ) := by
        intro heq
        have : u.re = 1 := by
          dsimp [u]
          rw [heq, orbitShiftedArg_at_a, Complex.one_re]
        linarith
      rw [regCritOrbitL_eq_of_ne V hm_gal hlam_pos a hM O hs_ne, norm_mul]
      have hL_le : ‖(1 : SphericalGrossenchar F_O).L u‖ ≤ L_32 :=
        SphericalGrossenchar.norm_L_le_of_re_ge (1 : SphericalGrossenchar F_O)
          (by norm_num : (1 : ℝ) < 3 / 2) hu_hi.le
      have hs_re_ge : -(8 * c_O)⁻¹ ≤ s.re - a := by
        have hre := orbitShiftedArg_re V hm_gal lam a hM O s
        change (7 / 8 : ℝ) ≤ (orbitShiftedArg V hm_gal lam a hM O s).re at hu_lo
        rw [hre] at hu_lo
        have h8c : 0 < 8 * c_O := by linarith
        have hprod : (8 * c_O) * (-(8 * c_O)⁻¹) ≤ (8 * c_O) * (s.re - a) := by
          rw [mul_neg, mul_inv_cancel₀ h8c.ne']
          linarith
        exact le_of_mul_le_mul_left hprod h8c
      have habs_re : |(s - (a : ℂ)).re| ≤ M_re := by
        rw [Complex.sub_re, Complex.ofReal_re, abs_le]
        dsimp [M_re]
        have : 0 < (8 * c_O)⁻¹ := inv_pos.mpr (by linarith)
        constructor <;> linarith
      have hsa_le : ‖s - (a : ℂ)‖ ≤ M_re * (1 + |s.im|) := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (s - (a : ℂ))
        have him : |(s - (a : ℂ)).im| = |s.im| := by simp
        rw [him] at h1
        have hM1 : 1 ≤ M_re := by
          dsimp [M_re]
          have : 0 < (8 * c_O)⁻¹ := inv_pos.mpr (by linarith)
          linarith
        nlinarith [abs_nonneg s.im]
      have hpow_ge : 1 + |s.im| ≤ (1 + |s.im|) ^ (Module.finrank ℚ E + 1) :=
        le_self_pow₀ (by linarith [abs_nonneg s.im]) (Nat.succ_ne_zero _)
      calc
        ‖s - (a : ℂ)‖ * ‖(1 : SphericalGrossenchar F_O).L u‖
            ≤ (M_re * (1 + |s.im|)) * L_32 :=
              mul_le_mul hsa_le hL_le (norm_nonneg _) (by positivity)
        _ = (M_re * L_32) * (1 + |s.im|) := by ring
        _ ≤ (M_re * L_32) * (1 + |s.im|) ^ (Module.finrank ℚ E + 1) :=
              mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg hMre_pos.le hL32_pos.le)
        _ ≤ C_O * (1 + |s.im|) ^ (Module.finrank ℚ E + 1) := by
              refine mul_le_mul_of_nonneg_right ?_
                (pow_nonneg (by linarith [abs_nonneg s.im]) _)
              have hfirst_nn : 0 ≤ c_O⁻¹ * (C₁ * M_im ^ (Module.finrank ℚ E + 1)) := by
                positivity
              dsimp [C_O]
              linarith
  choose C_fn hC_pos hC_bd using hsingle
  let C_L : ℝ := 1 + ∑ O : CriticalWeightOneOrbit V hm_gal hM, C_fn O
  have hCL_pos : 0 < C_L := by
    have : 0 ≤ ∑ O : CriticalWeightOneOrbit V hm_gal hM, C_fn O :=
      Finset.sum_nonneg fun O _ => (hC_pos O).le
    dsimp [C_L]; linarith
  refine ⟨C_L, hCL_pos, fun O {s} hu_lo hs_hi => ?_⟩
  have hle : C_fn O ≤ C_L := by
    have h1 := Finset.single_le_sum (f := C_fn)
      (fun O' _ => (hC_pos O').le) (Finset.mem_univ O)
    dsimp [C_L]; linarith
  exact (hC_bd O hu_lo hs_hi).trans
    (mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith [abs_nonneg s.im]) _))

/-! ### Local Regularized Factors `localDenFactor` and `localRegVectorEuler` -/

private def localDenFactor {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (J : Finset (BoundaryRayOrbit V)) (v : FinPlace F) (s : ℂ) : ℂ :=
  ∏ O ∈ critOrbitsIn V hm_pos hm_gal hM J,
    ∏ u : ↥(overPlaces (algebraMap F (vecOrbitField V O.out.1)) {v}),
      (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).eulerDen u.1
        (orbitShiftedArg V hm_gal lam a hM O s)

private lemma differentiable_localDenFactor {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (J : Finset (BoundaryRayOrbit V)) (v : FinPlace F) :
    Differentiable ℂ (localDenFactor V hm_pos hm_gal lam a hM J v) := by
  intro s
  unfold localDenFactor
  refine DifferentiableAt.fun_finsetProd fun O _ =>
    DifferentiableAt.fun_finsetProd fun u _ => ?_
  have hlin : DifferentiableAt ℂ (orbitShiftedArg V hm_gal lam a hM O) s := by
    unfold orbitShiftedArg
    exact (differentiableAt_const (1 : ℂ)).add
      ((differentiableAt_id.sub_const (a : ℂ)).const_mul _)
  exact ((1 : SphericalGrossenchar (vecOrbitField V O.out.1)).analyticAt_eulerDen u.1
    (orbitShiftedArg V hm_gal lam a hM O s)).differentiableAt.comp s hlin

private lemma localDenFactor_ne_zero_of_gt {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} (hlam_pos : ∀ i : R, 0 < lam i)
    (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (J : Finset (BoundaryRayOrbit V)) (v : FinPlace F) {s : ℂ} (hs : a < s.re) :
    localDenFactor V hm_pos hm_gal lam a hM J v s ≠ 0 := by
  unfold localDenFactor
  refine Finset.prod_ne_zero_iff.mpr fun O _ =>
    Finset.prod_ne_zero_iff.mpr fun u _ => ?_
  have hc_pos := orbitSlope_pos V hm_gal hlam_pos hM O
  have hu_re : 1 < (orbitShiftedArg V hm_gal lam a hM O s).re := by
    rw [orbitShiftedArg_re]
    nlinarith
  exact (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).eulerDen_ne_zero u.1
    (by linarith)

private lemma hasProd_inv_localDenFactor_of_gt {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} (hlam_pos : ∀ i : R, 0 < lam i)
    (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (J : Finset (BoundaryRayOrbit V)) {s : ℂ} (hs : a < s.re) :
    HasProd (fun v : FinPlace F => (localDenFactor V hm_pos hm_gal lam a hM J v s)⁻¹)
      (∏ O ∈ critOrbitsIn V hm_pos hm_gal hM J,
        (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L
          (orbitShiftedArg V hm_gal lam a hM O s)) := by
  have hsingle : ∀ O : CriticalWeightOneOrbit V hm_gal hM,
      HasProd
        (fun v : FinPlace F =>
          (∏ u : ↥(overPlaces (algebraMap F (vecOrbitField V O.out.1)) {v}),
            (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).eulerDen u.1
              (orbitShiftedArg V hm_gal lam a hM O s))⁻¹)
        ((1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L
          (orbitShiftedArg V hm_gal lam a hM O s)) := by
    intro O
    let i_O := algebraMap F (vecOrbitField V O.out.1)
    let u_s := orbitShiftedArg V hm_gal lam a hM O s
    have hc_pos := orbitSlope_pos V hm_gal hlam_pos hM O
    have hu_re : 1 < u_s.re := by
      dsimp [u_s]
      rw [orbitShiftedArg_re]
      nlinarith
    have hhp := (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L_hasProd hu_re
    let eqvSig :
        (Σ v : FinPlace F, ↥(overPlaces i_O {v})) ≃
          FinPlace (vecOrbitField V O.out.1) :=
      { toFun := fun ⟨_, u⟩ => u.1
        invFun := fun u => ⟨u.comap i_O, u, by simp [mem_overPlaces]⟩
        left_inv := fun ⟨v, ⟨u, hu⟩⟩ => by
          have hv : u.comap i_O = v := by simpa using mem_overPlaces.mp hu
          subst hv; rfl
        right_inv := fun _ => rfl }
    have hsig :
        HasProd
          (fun p : Σ v : FinPlace F, ↥(overPlaces i_O {v}) =>
            ((1 : SphericalGrossenchar (vecOrbitField V O.out.1)).eulerDen p.2.1 u_s)⁻¹)
          ((1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L u_s) :=
      eqvSig.hasProd_iff.mpr hhp
    refine HasProd.sigma hsig fun v => ?_
    rw [← Finset.prod_inv_distrib]
    exact hasProd_fintype _
  have hfin : ∀ S_O : Finset (CriticalWeightOneOrbit V hm_gal hM),
      HasProd
        (fun v : FinPlace F =>
          (∏ O ∈ S_O,
            ∏ u : ↥(overPlaces (algebraMap F (vecOrbitField V O.out.1)) {v}),
              (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).eulerDen u.1
                (orbitShiftedArg V hm_gal lam a hM O s))⁻¹)
        (∏ O ∈ S_O,
          (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L
            (orbitShiftedArg V hm_gal lam a hM O s)) := by
    intro S_O
    induction S_O using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, inv_one]
      exact hasProd_one
    | @insert O₀ S₀ hO₀ ih =>
      let f_den (O : CriticalWeightOneOrbit V hm_gal hM) (v : FinPlace F) : ℂ :=
        ∏ u : ↥(overPlaces (algebraMap F (vecOrbitField V O.out.1)) {v}),
          (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).eulerDen u.1
            (orbitShiftedArg V hm_gal lam a hM O s)
      change HasProd (fun v : FinPlace F => (∏ O ∈ insert O₀ S₀, f_den O v)⁻¹) _
      rw [Finset.prod_insert hO₀]
      have hmul :
          HasProd (fun v : FinPlace F => (f_den O₀ v)⁻¹ * (∏ O ∈ S₀, f_den O v)⁻¹) _ :=
        (hsingle O₀).mul ih
      refine hmul.congr fun T => Finset.prod_congr rfl fun v _ => ?_
      dsimp only
      rw [Finset.prod_insert hO₀, mul_inv]
  exact hfin (critOrbitsIn V hm_pos hm_gal hM J)

private def localRegVectorEuler {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (S : Set (Place F)) (ξ : DualVectorLattice V) (v : FinPlace F) (s : ℂ) : ℂ :=
  localDenFactor V hm_pos hm_gal lam a hM (zeroOrbitSet V ξ.1) v s *
    unitFinFourierFactor V lam M_mult S s ξ.1 v

private def globalRegVectorEuler {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (S : Set (Place F)) (ξ : DualVectorLattice V) (s : ℂ) : ℂ :=
  ∏' v : FinPlace F, localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s

private lemma localRegVectorEuler_at_a_zero {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_bad : vectorBadPlaces F E ≤ S) (v : FinPlace F) :
    localRegVectorEuler V hm_pos hm_gal lam a hM S 0 v (a : ℂ) =
      (finTamagawaLocalFactor V hm_gal hM S v : ℂ) ∧
    0 < finTamagawaLocalFactor V hm_gal hM S v := by
  let _ : Fintype (CriticalWeightOneOrbit V hm_gal hM) :=
    fintypeCriticalWeightOneOrbit V hm_pos hm_gal hM
  obtain ⟨hunit_eq, hunit_ge1⟩ :=
    unitFinFourierFactor_at_a_zero V hm_pos hm_gal h_pol hM hS_bad v
  have hinv_eq :
      invLocalPicardLFactor V hm_gal hM v =
        ∏ O : CriticalWeightOneOrbit V hm_gal hM,
          ∏ u : ↥(overPlaces (algebraMap F (vecOrbitField V O.out.1)) {v}),
            (1 - (u.1.asIdeal.absNorm : ℝ)⁻¹) := by
    unfold invLocalPicardLFactor
    rw [finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun O _ => ?_
    let S_u := overPlaces (algebraMap F (vecOrbitField V O.out.1)) {v}
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S_u) (fun u hu => by
      rw [Function.mem_mulSupport] at hu
      rw [Finset.mem_coe, mem_overPlaces, Finset.mem_singleton]
      by_contra hne
      exact hu (ite_eq_right hne)),
      ← S_u.prod_attach]
    refine Finset.prod_congr rfl fun u _ => ?_
    have huv : u.1.comap (algebraMap F (vecOrbitField V O.out.1)) = v := by
      simpa using mem_overPlaces.mp u.2
    exact ite_eq_left huv
  have hinv_pos : 0 < invLocalPicardLFactor V hm_gal hM v := by
    rw [hinv_eq]
    refine Finset.prod_pos fun O _ => Finset.prod_pos fun u _ => ?_
    have hq_gt1 : (1 : ℝ) < (u.1.asIdeal.absNorm : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm u.1
    have hinv_lt1 : (u.1.asIdeal.absNorm : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
    linarith
  have hden_eq :
      localDenFactor V hm_pos hm_gal lam a hM (zeroOrbitSet V 0) v (a : ℂ) =
        (invLocalPicardLFactor V hm_gal hM v : ℂ) := by
    unfold localDenFactor
    rw [zeroOrbitSet_zero, (card_critOrbitsIn_univ V hm_pos hm_gal hM).1, hinv_eq,
      Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun O _ => ?_
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [orbitShiftedArg_at_a]
    unfold SphericalGrossenchar.eulerDen
    rw [SphericalGrossenchar.euler_one, one_mul, Complex.cpow_neg_one]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · unfold localRegVectorEuler finTamagawaLocalFactor
    change localDenFactor V hm_pos hm_gal lam a hM (zeroOrbitSet V 0) v (a : ℂ) *
      unitFinFourierFactor V lam M_mult S (a : ℂ) 0 v = _
    rw [hden_eq, hunit_eq, Complex.ofReal_mul]
  · unfold finTamagawaLocalFactor
    exact mul_pos hinv_pos (lt_of_lt_of_le zero_lt_one hunit_ge1)

/-! ### 4-Part Good-Place Cancellation and Polynomial-in-`archVectorNorm` Regularized Euler Product -/

private def weightProd {R : Type*} [Fintype R] (m : R → ℕ) : ℕ :=
  ∏ i : R, m i

private def regGapEps {R : Type*} [Fintype R] (m : R → ℕ) : ℝ :=
  1 / (8 * (weightProd m : ℝ))

private def regGoodExp {R : Type*} [Fintype R] (m : R → ℕ) : ℝ :=
  min (1 / 2) (1 / (4 * (weightProd m : ℝ)))

private def regMargin {R : Type*} [Fintype R] (m : R → ℕ) (lam : R → ℝ) (a : ℝ) : ℝ :=
  min (a / 8)
    (min (regGapEps m / (2 * (weightProd m : ℝ) * (1 + ∑ i : R, lam i)))
      (1 / (16 * (1 + ∑ i : R, lam i * (m i : ℝ)))))

private lemma regMargin_spec {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) :
    0 < weightProd m ∧
    0 < regGapEps m ∧ regGapEps m ≤ 1 / 8 ∧
    0 < regGoodExp m ∧ regGoodExp m ≤ 1 / 2 ∧ regGoodExp m ≤ 4 * regGapEps m ∧
    0 < regMargin m lam a ∧ 2 * regMargin m lam a ≤ a / 4 ∧
    (∀ {s : ℂ}, a - 2 * regMargin m lam a < s.re →
      0 < s.re ∧
      (∀ i : R,
        (1 - regGapEps m) / (m i : ℝ) ≤ lam i * s.re - (V.dim i : ℝ) ∧
        1 / (2 * (m i : ℝ)) ≤ lam i * s.re - (V.dim i : ℝ) ∧
        1 / (2 * (weightProd m : ℝ)) ≤ lam i * s.re - (V.dim i : ℝ)) ∧
      (∀ O : CriticalWeightOneOrbit V hm_gal hM,
        (7 / 8 : ℝ) ≤ (orbitShiftedArg V hm_gal lam a hM O s).re)) := by
  have ha_pos : 0 < a := h_pol.1
  have hlam_pos : ∀ i : R, 0 < lam i := h_pol.2.1
  have hM_pos : 0 < weightProd m := Finset.prod_pos fun i _ => hm_pos i
  have hM_ge1 : (1 : ℝ) ≤ (weightProd m : ℝ) := Nat.one_le_cast.mpr hM_pos
  have hm_le_M : ∀ i : R, (m i : ℝ) ≤ (weightProd m : ℝ) := fun i => by
    exact_mod_cast Nat.le_of_dvd hM_pos (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
  have heps_pos : 0 < regGapEps m := by
    unfold regGapEps; positivity
  have heps_le : regGapEps m ≤ 1 / 8 := by
    unfold regGapEps
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have heta_pos : 0 < regGoodExp m := by
    unfold regGoodExp
    exact lt_min (by norm_num) (by positivity)
  have heta_half : regGoodExp m ≤ 1 / 2 := min_le_left _ _
  have heta_4eps : regGoodExp m ≤ 4 * regGapEps m := by
    refine (min_le_right _ _).trans ?_
    unfold regGapEps
    have : 4 * (1 / (8 * (weightProd m : ℝ))) = 1 / (2 * (weightProd m : ℝ)) := by ring
    rw [this]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlam_sum_pos : 0 < 1 + ∑ i : R, lam i := by
    have : 0 ≤ ∑ i : R, lam i := Finset.sum_nonneg fun i _ => (hlam_pos i).le
    linarith
  have hslope_sum_pos : 0 < 1 + ∑ i : R, lam i * (m i : ℝ) := by
    have : 0 ≤ ∑ i : R, lam i * (m i : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hlam_pos i).le (Nat.cast_nonneg _)
    linarith
  have hδ_pos : 0 < regMargin m lam a := by
    unfold regMargin
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h2δ_le : 2 * regMargin m lam a ≤ a / 4 := by
    have h1 : regMargin m lam a ≤ a / 8 := min_le_left _ _
    linarith
  refine ⟨hM_pos, heps_pos, heps_le, heta_pos, heta_half, heta_4eps, hδ_pos, h2δ_le, ?_⟩
  intro s hs
  have hs_pos : 0 < s.re := by linarith
  refine ⟨hs_pos, fun i => ?_, fun O => ?_⟩
  · have hmi_pos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm_pos i)
    have hadj_i : lam i * a = (V.dim i : ℝ) + (m i : ℝ)⁻¹ := by
      have h := h_pol.2.2.2 i
      unfold logAnticanonicalWeights at h
      linarith
    have hlam_le : lam i ≤ 1 + ∑ j : R, lam j := by
      have h := Finset.single_le_sum (f := lam)
        (fun j _ => (hlam_pos j).le) (Finset.mem_univ i)
      linarith
    have hδ_mid :
        regMargin m lam a ≤
          regGapEps m / (2 * (weightProd m : ℝ) * (1 + ∑ j : R, lam j)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2δ_lam : 2 * regMargin m lam a * lam i ≤ regGapEps m / (m i : ℝ) := by
      calc
        2 * regMargin m lam a * lam i
            ≤ 2 * (regGapEps m / (2 * (weightProd m : ℝ) * (1 + ∑ j : R, lam j))) *
                (1 + ∑ j : R, lam j) := by
              have h1 : 2 * regMargin m lam a ≤
                  2 * (regGapEps m / (2 * (weightProd m : ℝ) * (1 + ∑ j : R, lam j))) := by
                linarith
              exact mul_le_mul h1 hlam_le (hlam_pos i).le (by positivity)
        _ = regGapEps m / (weightProd m : ℝ) := by
              have hne : (1 + ∑ j : R, lam j) ≠ 0 := hlam_sum_pos.ne'
              field_simp [hne]
        _ ≤ regGapEps m / (m i : ℝ) :=
              div_le_div_of_nonneg_left heps_pos.le hmi_pos (hm_le_M i)
    have hdiff :
        (1 - regGapEps m) / (m i : ℝ) ≤ lam i * s.re - (V.dim i : ℝ) := by
      have hgt : lam i * (a - 2 * regMargin m lam a) < lam i * s.re :=
        mul_lt_mul_of_pos_left hs (hlam_pos i)
      have hsub : (1 - regGapEps m) / (m i : ℝ) = (m i : ℝ)⁻¹ - regGapEps m / (m i : ℝ) := by
        rw [sub_div, one_div]
      linarith
    have hhalf_m : 1 / (2 * (m i : ℝ)) ≤ (1 - regGapEps m) / (m i : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - regGapEps m := by linarith
      calc
        1 / (2 * (m i : ℝ)) = (1 / 2 : ℝ) / (m i : ℝ) := by ring
        _ ≤ (1 - regGapEps m) / (m i : ℝ) :=
              div_le_div_of_nonneg_right h1 hmi_pos.le
    have hhalf_M : 1 / (2 * (weightProd m : ℝ)) ≤ 1 / (2 * (m i : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [hm_le_M i])
    exact ⟨hdiff, hhalf_m.trans hdiff, (hhalf_M.trans hhalf_m).trans hdiff⟩
  · rw [orbitShiftedArg_re]
    have hsl_pos := orbitSlope_pos V hm_gal hlam_pos hM O
    have hsl_le : orbitSlope V hm_gal lam hM O ≤ 1 + ∑ i : R, lam i * (m i : ℝ) := by
      unfold orbitSlope
      have hsum_le :
          (∑ i : R, lam i * (O.out.1 i : ℝ)) ≤ ∑ i : R, lam i * (m i : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hlam_pos i).le
        exact_mod_cast le_m_of_isCriticalWeightOneVec hm_pos O.out.2 i
      linarith
    have hδ_sl :
        regMargin m lam a ≤ 1 / (16 * (1 + ∑ i : R, lam i * (m i : ℝ))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hprod_le : 2 * regMargin m lam a * orbitSlope V hm_gal lam hM O ≤ 1 / 8 := by
      calc
        2 * regMargin m lam a * orbitSlope V hm_gal lam hM O
            ≤ 2 * (1 / (16 * (1 + ∑ i : R, lam i * (m i : ℝ)))) *
                (1 + ∑ i : R, lam i * (m i : ℝ)) := by
              have h1 : 2 * regMargin m lam a ≤
                  2 * (1 / (16 * (1 + ∑ i : R, lam i * (m i : ℝ)))) := by linarith
              exact mul_le_mul h1 hsl_le hsl_pos.le (by positivity)
        _ = 1 / 8 := by
              have hne : (1 + ∑ i : R, lam i * (m i : ℝ)) ≠ 0 := hslope_sum_pos.ne'
              field_simp [hne]
              norm_num
    have hgt :
        orbitSlope V hm_gal lam hM O * (-2 * regMargin m lam a) <
          orbitSlope V hm_gal lam hM O * (s.re - a) :=
      mul_lt_mul_of_pos_left (by linarith) hsl_pos
    linarith

private lemma abs_finset_prod_one_sub_real_le {α : Type*} (s : Finset α) (a : α → ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 ∧ a i ≤ M) :
    |(∏ i ∈ s, (1 - a i)) - 1| ≤ (s.card : ℝ) * M := by
  have hbounds : 0 ≤ ∏ i ∈ s, (1 - a i) ∧ (∏ i ∈ s, (1 - a i)) ≤ 1 ∧
      1 - (∏ i ∈ s, (1 - a i)) ≤ (s.card : ℝ) * M := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      have hxa := ha x (Finset.mem_insert_self x s)
      have hsa : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 ∧ a i ≤ M :=
        fun i hi => ha i (Finset.mem_insert_of_mem hi)
      obtain ⟨hP0, hP1, hPdiff⟩ := ih hsa
      rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
      refine ⟨mul_nonneg (by linarith) hP0, ?_, ?_⟩
      · calc
          (1 - a x) * (∏ i ∈ s, (1 - a i)) ≤ 1 * 1 :=
            mul_le_mul (by linarith) hP1 hP0 zero_le_one
          _ = 1 := one_mul 1
      · have halg :
            1 - (1 - a x) * (∏ i ∈ s, (1 - a i)) =
              (1 - (∏ i ∈ s, (1 - a i))) + a x * (∏ i ∈ s, (1 - a i)) := by ring
        rw [halg]
        have haxP : a x * (∏ i ∈ s, (1 - a i)) ≤ M := by
          calc
            a x * (∏ i ∈ s, (1 - a i)) ≤ M * 1 :=
              mul_le_mul hxa.2.2 hP1 hP0 hM0
            _ = M := mul_one M
        linarith
  rw [abs_of_nonpos (by linarith : (∏ i ∈ s, (1 - a i)) - 1 ≤ 0)]
  linarith

private lemma nat_pow_shell_cpow_mul {q : ℕ} (hq : 1 < q) (d n r : ℕ) (lam_r : ℝ) (s : ℂ) :
    (((q ^ d : ℕ) : ℂ) ^ ((r + 1) * n) - ((q ^ d : ℕ) : ℂ) ^ (r * n)) *
      (((q ^ d : ℕ) : ℂ) ^ (-((((r + 1 : ℕ) : ℝ) * lam_r : ℝ) : ℂ) * s)) =
    ((1 - (q : ℝ) ^ (-((d * n : ℕ) : ℝ)) : ℝ) : ℂ) *
      ((q : ℂ) ^ (((d * (r + 1) : ℕ) : ℂ) * ((n : ℂ) - (lam_r : ℂ) * s))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hq)
  have hq_c_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have h1 :
      (((q ^ d : ℕ) : ℂ) ^ ((r + 1) * n) - ((q ^ d : ℕ) : ℂ) ^ (r * n)) =
      ((1 - (q : ℝ) ^ (-((d * n : ℕ) : ℝ)) : ℝ) : ℂ) *
        ((q : ℂ) ^ (((d * (r + 1) * n : ℕ) : ℂ))) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow hq_pos.le,
      Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_natCast,
      sub_mul, one_mul, ← Complex.cpow_add _ _ hq_c_ne]
    have hexp_diff :
        (-((d * n : ℕ) : ℂ) + ((d * (r + 1) * n : ℕ) : ℂ)) =
          ((d * (r * n) : ℕ) : ℂ) := by
      push_cast; ring
    rw [hexp_diff, Complex.cpow_natCast, Complex.cpow_natCast]
    push_cast
    rw [← pow_mul, ← pow_mul]
    congr 2; ring
  have h2 :
      (((q ^ d : ℕ) : ℂ) ^ (-((((r + 1 : ℕ) : ℝ) * lam_r : ℝ) : ℂ) * s)) =
      (q : ℂ) ^ (-(((d * (r + 1) : ℕ) : ℂ) * (lam_r : ℂ) * s)) := by
    have hqd_pos : (0 : ℝ) < ((q ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_pos hq_pos d
    rw [Complex.cpow_def_of_ne_zero (by rw [Nat.cast_pow]; exact pow_ne_zero d hq_c_ne),
      Complex.cpow_def_of_ne_zero hq_c_ne]
    have hlog :
        Complex.log ((q ^ d : ℕ) : ℂ) = (d : ℂ) * Complex.log (q : ℂ) := by
      have hqd_cast : ((q ^ d : ℕ) : ℂ) = (((q ^ d : ℕ) : ℝ) : ℂ) :=
        (Complex.ofReal_natCast (q ^ d)).symm
      have hq_cast : ((q : ℕ) : ℂ) = (((q : ℕ) : ℝ) : ℂ) :=
        (Complex.ofReal_natCast q).symm
      rw [hqd_cast, hq_cast, ← Complex.ofReal_log hqd_pos.le, ← Complex.ofReal_log hq_pos.le,
        Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hlog]
    congr 1; push_cast; ring
  rw [h1, h2, mul_assoc, ← Complex.cpow_add _ _ hq_c_ne]
  congr 2
  push_cast; ring

/-- Abstract cardinality bridge from `Σ a, {b // p ⟨a, b⟩}` to `Finset.univ.filter p` accepting
independent `DecidablePred` instances so complex dependent predicates never trigger `DecidablePred`
unification at call sites. -/
private lemma card_sigma_subtype_eq_card_filter {α : Type*} {β : α → Type*}
    [instα : Fintype α] [∀ a, Fintype (β a)]
    (p : (Σ a : α, β a) → Prop)
    [inst1 : ∀ a, DecidablePred (fun b : β a => p ⟨a, b⟩)]
    [inst2 : DecidablePred p] :
    (@Fintype.card (Σ a : α, {b : β a // p ⟨a, b⟩})
      (@Sigma.instFintype α (fun a => {b : β a // p ⟨a, b⟩})
        (fun a => @Subtype.fintype (β a) (fun b => p ⟨a, b⟩) (inst1 a) _) instα)) =
    (@Finset.filter (Σ a : α, β a) p inst2 Finset.univ).card := by
  let _ : ∀ a, Fintype {b : β a // p ⟨a, b⟩} :=
    fun a => @Subtype.fintype (β a) (fun b => p ⟨a, b⟩) (inst1 a) _
  let S : Finset (Σ a : α, β a) := @Finset.filter (Σ a : α, β a) p inst2 Finset.univ
  have heqv : (Σ a : α, {b : β a // p ⟨a, b⟩}) ≃ ↥S :=
    { toFun := fun ⟨a, b⟩ => ⟨⟨a, b.1⟩, @Finset.mem_filter _ p inst2 _ _ |>.mpr ⟨Finset.mem_univ _, b.2⟩⟩
      invFun := fun idx => ⟨idx.1.1, ⟨idx.1.2, (@Finset.mem_filter _ p inst2 _ _ |>.mp idx.2).2⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  exact (Fintype.card_congr heqv).trans (Fintype.card_coe S)

/-- Abstract sum bridge from `Σ a, {b // p ⟨a, b⟩}` to `Finset.univ.filter p` accepting
independent `DecidablePred` instances. -/
private lemma sum_sigma_subtype_eq_sum_filter {α γ : Type*} {β : α → Type*}
    [instα : Fintype α] [∀ a, Fintype (β a)] [AddCommMonoid γ]
    (p : (Σ a : α, β a) → Prop)
    [inst1 : ∀ a, DecidablePred (fun b : β a => p ⟨a, b⟩)]
    [inst2 : DecidablePred p]
    (f : (Σ a : α, β a) → γ) :
    (@Finset.sum (Σ a : α, {b : β a // p ⟨a, b⟩}) γ _
      (@Finset.univ (Σ a : α, {b : β a // p ⟨a, b⟩})
        (@Sigma.instFintype α (fun a => {b : β a // p ⟨a, b⟩})
          (fun a => @Subtype.fintype (β a) (fun b => p ⟨a, b⟩) (inst1 a) _) instα))
      (fun d => f ⟨d.1, d.2.1⟩)) =
    ∑ idx ∈ @Finset.filter (Σ a : α, β a) p inst2 Finset.univ, f idx := by
  let _ : ∀ a, Fintype {b : β a // p ⟨a, b⟩} :=
    fun a => @Subtype.fintype (β a) (fun b => p ⟨a, b⟩) (inst1 a) _
  let S : Finset (Σ a : α, β a) := @Finset.filter (Σ a : α, β a) p inst2 Finset.univ
  let heqv : (Σ a : α, {b : β a // p ⟨a, b⟩}) ≃ ↥S :=
    { toFun := fun ⟨a, b⟩ => ⟨⟨a, b.1⟩, @Finset.mem_filter _ p inst2 _ _ |>.mpr ⟨Finset.mem_univ _, b.2⟩⟩
      invFun := fun idx => ⟨idx.1.1, ⟨idx.1.2, (@Finset.mem_filter _ p inst2 _ _ |>.mp idx.2).2⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  exact (heqv.sum_comp (fun x : ↥S => f x.1)).trans (S.sum_coe_sort f)

/-- Degree-one critical-orbit linear term at `v` shared between `localDenFactor` (`1 - L_1 + E_D`)
and `unitFinFourierFactor` (`1 + L_1 + E_U`). -/
private noncomputable def goodLinearTerm {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (J : Finset (BoundaryRayOrbit V)) (v : FinPlace F) (s : ℂ) : ℂ :=
  ∑ idx : (Σ O : ↥(critOrbitsIn V hm_pos hm_gal hM J),
      {u : ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v}) //
        u.1.relF (algebraMap F (vecOrbitField V O.1.out.1)) = 1}),
    (v.asIdeal.absNorm : ℂ) ^ (-orbitShiftedArg V hm_gal lam a hM idx.1.1 s)

/-- Linear approximation `localDenFactor = 1 - goodLinearTerm + E_D` at good places `v` on
`a - 2 * regMargin m lam a < s.re`. -/
private lemma good_localDenFactor_approx {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (J : Finset (BoundaryRayOrbit V)) (v : FinPlace F)
    {s : ℂ} (hs : a - 2 * regMargin m lam a < s.re) :
    let B_max : ℕ := moermanVectorLogExponent V m M_mult * Module.finrank ℚ E
    let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
    Fintype.card (Σ O : ↥(critOrbitsIn V hm_pos hm_gal hM J),
      {u : ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v}) //
        u.1.relF (algebraMap F (vecOrbitField V O.1.out.1)) = 1}) ≤ B_max ∧
    ‖goodLinearTerm V hm_pos hm_gal lam a hM J v s‖ ≤ (B_max : ℝ) * q_v ^ (-(7 / 8 : ℝ)) ∧
    ‖localDenFactor V hm_pos hm_gal lam a hM J v s -
        (1 - goodLinearTerm V hm_pos hm_gal lam a hM J v s)‖ ≤
      (((2 : ℝ) ^ B_max) * ((B_max : ℝ) ^ 2) + (B_max : ℝ)) * q_v ^ (-(1 + regGoodExp m)) := by
  obtain ⟨_, _, _, _, heta_half, _, _, _, hspec⟩ := regMargin_spec V hm_pos hm_gal h_pol hM
  obtain ⟨_, _, hs_orbs⟩ := hspec hs
  let B_max : ℕ := moermanVectorLogExponent V m M_mult * Module.finrank ℚ E
  let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
  have hqv_ge2 : (2 : ℝ) ≤ q_v := by
    dsimp only [q_v]
    exact_mod_cast Nat.succ_le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hqv_gt1 : (1 : ℝ) < q_v := lt_of_lt_of_le one_lt_two hqv_ge2
  have hqv_pos : 0 < q_v := zero_lt_one.trans hqv_gt1
  let Idx_J := Σ O : ↥(critOrbitsIn V hm_pos hm_gal hM J),
    ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v})
  let z_den : Idx_J → ℂ := fun idx =>
    (idx.2.1.asIdeal.absNorm : ℂ) ^ (-orbitShiftedArg V hm_gal lam a hM idx.1.1 s)
  have hcard_Idx : Fintype.card Idx_J ≤ B_max := by
    dsimp only [Idx_J, B_max]
    rw [Fintype.card_sigma]
    have h1 :
        (∑ O : ↥(critOrbitsIn V hm_pos hm_gal hM J),
          Fintype.card ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v})) ≤
        ∑ _O : ↥(critOrbitsIn V hm_pos hm_gal hM J), Module.finrank ℚ E := by
      refine Finset.sum_le_sum fun O _ => ?_
      rw [Fintype.card_coe]
      have hc := card_overPlaces_le (algebraMap F (vecOrbitField V O.1.out.1)) {v}
      rw [Finset.card_singleton, one_mul] at hc
      have hdvd : Module.finrank ℚ (vecOrbitField V O.1.out.1) ≤ Module.finrank ℚ E := by
        rw [← Module.finrank_mul_finrank ℚ (vecOrbitField V O.1.out.1) E]
        exact Nat.le_mul_of_pos_right _ Module.finrank_pos
      exact hc.trans hdvd
    calc
      (∑ O : ↥(critOrbitsIn V hm_pos hm_gal hM J),
          Fintype.card ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v}))
          ≤ (critOrbitsIn V hm_pos hm_gal hM J).card * Module.finrank ℚ E := by
            simpa [Finset.sum_const, nsmul_eq_mul] using h1
      _ ≤ moermanVectorLogExponent V m M_mult * Module.finrank ℚ E :=
            Nat.mul_le_mul_right _ (card_critOrbitsIn_le V hm_pos hm_gal hM J)
  have hden_prod :
      localDenFactor V hm_pos hm_gal lam a hM J v s = ∏ idx : Idx_J, (1 - z_den idx) := by
    unfold localDenFactor SphericalGrossenchar.eulerDen
    simp_rw [SphericalGrossenchar.euler_one, one_mul]
    rw [← (critOrbitsIn V hm_pos hm_gal hM J).prod_attach]
    exact (Fintype.prod_sigma (f := fun idx : Idx_J => 1 - z_den idx)).symm
  have hz_norm : ∀ idx : Idx_J,
      ‖z_den idx‖ =
        (idx.2.1.asIdeal.absNorm : ℝ) ^
          (-(orbitShiftedArg V hm_gal lam a hM idx.1.1 s).re) := by
    intro idx
    dsimp only [z_den]
    have hqu_pos : (0 : ℝ) < (idx.2.1.asIdeal.absNorm : ℝ) := by
      exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm idx.2.1))
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqu_pos, Complex.neg_re]
  have hz_le_qv : ∀ idx : Idx_J, ‖z_den idx‖ ≤ q_v ^ (-(7 / 8 : ℝ)) := by
    intro idx
    rw [hz_norm]
    have hu_comap : idx.2.1.comap (algebraMap F (vecOrbitField V idx.1.1.out.1)) = v := by
      simpa using mem_overPlaces.mp idx.2.2
    have hf_pos := idx.2.1.relF_pos (algebraMap F (vecOrbitField V idx.1.1.out.1))
    have hqu_ge : q_v ≤ (idx.2.1.asIdeal.absNorm : ℝ) := by
      dsimp only [q_v]
      rw [FinPlace.absNorm_relF hu_comap]
      exact_mod_cast Nat.le_self_pow hf_pos.ne' _
    have hqu_gt1 : (1 : ℝ) < (idx.2.1.asIdeal.absNorm : ℝ) := lt_of_lt_of_le hqv_gt1 hqu_ge
    have hre_ge := hs_orbs idx.1.1
    calc
      (idx.2.1.asIdeal.absNorm : ℝ) ^
          (-(orbitShiftedArg V hm_gal lam a hM idx.1.1 s).re)
          ≤ (idx.2.1.asIdeal.absNorm : ℝ) ^ (-(7 / 8 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hqu_gt1.le (neg_le_neg hre_ge)
      _ ≤ q_v ^ (-(7 / 8 : ℝ)) := by
            rw [Real.rpow_neg (zero_lt_one.trans hqu_gt1).le, Real.rpow_neg hqv_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hqv_pos _)
              (Real.rpow_le_rpow hqv_pos.le hqu_ge (by norm_num))
  have hqv_78_le1 : q_v ^ (-(7 / 8 : ℝ)) ≤ 1 :=
    (Real.rpow_lt_one_of_one_lt_of_neg hqv_gt1 (by norm_num)).le
  have hqv_74_le_eta : q_v ^ (-(7 / 4 : ℝ)) ≤ q_v ^ (-(1 + regGoodExp m)) :=
    Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (by linarith only [heta_half])
  let p_deg1 : Idx_J → Prop := fun idx =>
    idx.2.1.relF (algebraMap F (vecOrbitField V idx.1.1.out.1)) = 1
  let Idx_1 : Finset Idx_J := Finset.univ.filter p_deg1
  have hL1_eq : goodLinearTerm V hm_pos hm_gal lam a hM J v s = ∑ idx ∈ Idx_1, z_den idx := by
    have h1 :
        goodLinearTerm V hm_pos hm_gal lam a hM J v s =
          ∑ d : (Σ O : ↥(critOrbitsIn V hm_pos hm_gal hM J),
            {u : ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v}) //
              p_deg1 ⟨O, u⟩}),
            z_den ⟨d.1, d.2.1⟩ := by
      unfold goodLinearTerm
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [z_den]
      have hu_comap :
          d.2.1.1.comap (algebraMap F (vecOrbitField V d.1.1.out.1)) = v := by
        simpa using mem_overPlaces.mp d.2.1.2
      have habs1 : d.2.1.1.asIdeal.absNorm = v.asIdeal.absNorm := by
        rw [FinPlace.absNorm_relF hu_comap, d.2.2, pow_one]
      rw [habs1]
    exact h1.trans (sum_sigma_subtype_eq_sum_filter p_deg1 z_den)
  have hL1_le :
      ‖goodLinearTerm V hm_pos hm_gal lam a hM J v s‖ ≤
        (B_max : ℝ) * q_v ^ (-(7 / 8 : ℝ)) := by
    rw [hL1_eq]
    calc
      ‖∑ idx ∈ Idx_1, z_den idx‖ ≤ ∑ idx ∈ Idx_1, ‖z_den idx‖ := norm_sum_le _ _
      _ ≤ ∑ _idx ∈ Idx_1, q_v ^ (-(7 / 8 : ℝ)) :=
            Finset.sum_le_sum fun idx _ => hz_le_qv idx
      _ = (Idx_1.card : ℝ) * q_v ^ (-(7 / 8 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B_max : ℝ) * q_v ^ (-(7 / 8 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hqv_pos.le _)
            have h1 : Idx_1.card ≤ Fintype.card Idx_J := Finset.card_le_univ _
            exact_mod_cast h1.trans hcard_Idx
  have hED_le :
      ‖localDenFactor V hm_pos hm_gal lam a hM J v s -
          (1 - goodLinearTerm V hm_pos hm_gal lam a hM J v s)‖ ≤
        (((2 : ℝ) ^ B_max) * ((B_max : ℝ) ^ 2) + (B_max : ℝ)) * q_v ^ (-(1 + regGoodExp m)) := by
    let Idx_2 : Finset Idx_J := Finset.univ.filter (fun idx => ¬p_deg1 idx)
    have hsplit_sum :
        (∑ idx : Idx_J, z_den idx) =
          goodLinearTerm V hm_pos hm_gal lam a hM J v s + ∑ idx ∈ Idx_2, z_den idx := by
      rw [hL1_eq]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ p_deg1 z_den).symm
    have halg_ED :
        localDenFactor V hm_pos hm_gal lam a hM J v s -
            (1 - goodLinearTerm V hm_pos hm_gal lam a hM J v s) =
          ((∏ idx : Idx_J, (1 - z_den idx)) - (1 - ∑ idx : Idx_J, z_den idx)) -
            ∑ idx ∈ Idx_2, z_den idx := by
      rw [hden_prod, hsplit_sum]
      ring
    have hlin_err :
        ‖(∏ idx : Idx_J, (1 - z_den idx)) - (1 - ∑ idx : Idx_J, z_den idx)‖ ≤
          ((2 : ℝ) ^ B_max) * ((B_max : ℝ) ^ 2) * q_v ^ (-(1 + regGoodExp m)) := by
      have h1 := norm_finset_prod_one_sub_linear_le (Finset.univ : Finset Idx_J) z_den
        (Real.rpow_nonneg hqv_pos.le _) hqv_78_le1 (fun idx _ => hz_le_qv idx)
      rw [Finset.card_univ] at h1
      have hsq : (q_v ^ (-(7 / 8 : ℝ))) ^ 2 = q_v ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hqv_pos.le]
        norm_num
      rw [hsq] at h1
      have hpow_le : (2 : ℝ) ^ Fintype.card Idx_J ≤ (2 : ℝ) ^ B_max :=
        pow_le_pow_right₀ (by norm_num) hcard_Idx
      have hcard_sq : ((Fintype.card Idx_J : ℝ) ^ 2) ≤ (B_max : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard_Idx) 2
      have hcoef :
          ((2 : ℝ) ^ Fintype.card Idx_J) * ((Fintype.card Idx_J : ℝ) ^ 2) ≤
            ((2 : ℝ) ^ B_max) * ((B_max : ℝ) ^ 2) :=
        mul_le_mul hpow_le hcard_sq (sq_nonneg _) (pow_nonneg (by norm_num) _)
      exact h1.trans (mul_le_mul hcoef hqv_74_le_eta (Real.rpow_nonneg hqv_pos.le _)
        (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)))
    have hdeg2_err :
        ‖∑ idx ∈ Idx_2, z_den idx‖ ≤ (B_max : ℝ) * q_v ^ (-(1 + regGoodExp m)) := by
      calc
        ‖∑ idx ∈ Idx_2, z_den idx‖ ≤ ∑ idx ∈ Idx_2, ‖z_den idx‖ := norm_sum_le _ _
        _ ≤ ∑ _idx ∈ Idx_2, q_v ^ (-(1 + regGoodExp m)) := by
              refine Finset.sum_le_sum fun idx hidx => ?_
              have hne1 : idx.2.1.relF (algebraMap F (vecOrbitField V idx.1.1.out.1)) ≠ 1 :=
                (Finset.mem_filter.mp hidx).2
              have hf_pos := idx.2.1.relF_pos (algebraMap F (vecOrbitField V idx.1.1.out.1))
              have hf_ge2 : 2 ≤ idx.2.1.relF (algebraMap F (vecOrbitField V idx.1.1.out.1)) :=
                Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hf_pos hne1.symm)
              have hu_comap :
                  idx.2.1.comap (algebraMap F (vecOrbitField V idx.1.1.out.1)) = v := by
                simpa using mem_overPlaces.mp idx.2.2
              have hqu_ge_sq : q_v ^ 2 ≤ (idx.2.1.asIdeal.absNorm : ℝ) := by
                dsimp only [q_v]
                rw [FinPlace.absNorm_relF hu_comap]
                exact_mod_cast Nat.pow_le_pow_right (zero_lt_one.trans
                  (NumberField.HeightOneSpectrum.one_lt_absNorm v)) hf_ge2
              have hqu_gt1 : (1 : ℝ) < (idx.2.1.asIdeal.absNorm : ℝ) :=
                lt_of_lt_of_le (one_lt_pow₀ hqv_gt1 (by norm_num)) hqu_ge_sq
              rw [hz_norm]
              calc
                (idx.2.1.asIdeal.absNorm : ℝ) ^
                    (-(orbitShiftedArg V hm_gal lam a hM idx.1.1 s).re)
                    ≤ (idx.2.1.asIdeal.absNorm : ℝ) ^ (-(7 / 8 : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_le hqu_gt1.le (neg_le_neg (hs_orbs idx.1.1))
                _ ≤ (q_v ^ 2) ^ (-(7 / 8 : ℝ)) := by
                      rw [Real.rpow_neg (zero_lt_one.trans hqu_gt1).le,
                        Real.rpow_neg (pow_nonneg hqv_pos.le 2)]
                      exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos hqv_pos 2) _)
                        (Real.rpow_le_rpow (pow_nonneg hqv_pos.le 2) hqu_ge_sq (by norm_num))
                _ = q_v ^ (-(7 / 4 : ℝ)) := by
                      rw [← Real.rpow_natCast q_v 2, ← Real.rpow_mul hqv_pos.le]
                      norm_num
                _ ≤ q_v ^ (-(1 + regGoodExp m)) := hqv_74_le_eta
        _ = (Idx_2.card : ℝ) * q_v ^ (-(1 + regGoodExp m)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B_max : ℝ) * q_v ^ (-(1 + regGoodExp m)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hqv_pos.le _)
              have h1 : Idx_2.card ≤ Fintype.card Idx_J := Finset.card_le_univ _
              exact_mod_cast h1.trans hcard_Idx
    rw [halg_ED]
    refine (norm_sub_le _ _).trans ?_
    calc
      ‖(∏ idx : Idx_J, (1 - z_den idx)) - (1 - ∑ idx : Idx_J, z_den idx)‖ +
          ‖∑ idx ∈ Idx_2, z_den idx‖
          ≤ ((2 : ℝ) ^ B_max) * ((B_max : ℝ) ^ 2) * q_v ^ (-(1 + regGoodExp m)) +
              (B_max : ℝ) * q_v ^ (-(1 + regGoodExp m)) :=
            add_le_add hlin_err hdeg2_err
      _ = (((2 : ℝ) ^ B_max) * ((B_max : ℝ) ^ 2) + (B_max : ℝ)) *
            q_v ^ (-(1 + regGoodExp m)) := by ring
  refine ⟨?_, hL1_le, hED_le⟩
  rw [card_sigma_subtype_eq_card_filter p_deg1]
  exact (Finset.card_le_univ _).trans hcard_Idx

/-- `D_w`-invariant multiplicity vectors inside `M_mult` at `w := chosenPlaceAbove F E v`. -/
private abbrev GoodDwSub {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    (M_mult : Set (R → ℕ)) (v : FinPlace F) : Type _ :=
  {k : R → ℕ // k ∈ M_mult ∧
    ∀ σ ∈ decompSubgroup F (chosenPlaceAbove F E v), ∀ i : R, k (V.rayAct σ i) = k i}

/-- Single `D_w`-shell summand in the unramified local Fourier expansion at `v`. -/
private noncomputable def goodShellTerm {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    (lam : R → ℝ) (M_mult : Set (R → ℕ)) (ξ : DualVectorLattice V)
    (v : FinPlace F) (s : ℂ) (k : GoodDwSub V M_mult v) : ℂ :=
  let w := chosenPlaceAbove F E v
  let hw := chosenPlaceAbove_comap F E v
  let e := dwRayOrbitEquivFinFiber V hw
  ∏ η : DwRayOrbit V w,
    (normShellFourier (e η).2.1
      (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
        (vectorGroupOrbitEquiv V ξ.1 (e η).1 j)) (k.1 η.out) *
      (((e η).2.1.asIdeal.absNorm : ℂ) ^
        (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s)))

/-- Universal shell norm bound and geometric majorant for `goodShellTerm` at unramified places `v`. -/
private lemma good_shellTerm_norm_and_geom {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_bad : vectorBadPlaces F E ≤ S)
    (ξ : DualVectorLattice V) (v : FinPlace F) (hv_not_S : (.fin v : Place F) ∉ S)
    {s : ℂ} (hs : a - 2 * regMargin m lam a < s.re) :
    let k_zero : GoodDwSub V M_mult v := ⟨0, hM.zero_mem, fun _ _ _ => rfl⟩
    let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
    let r_geom : R → ℝ := fun i => (2 : ℝ) ^ (-(regGapEps m / (m i : ℝ)))
    goodShellTerm V lam M_mult ξ v s k_zero = 1 ∧
    (∀ k : GoodDwSub V M_mult v,
      ‖goodShellTerm V lam M_mult ξ v s k‖ ≤
        q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ)))) ∧
    (∀ k : GoodDwSub V M_mult v,
      ‖goodShellTerm V lam M_mult ξ v s k‖ ≤ ∏ i : R, (r_geom i) ^ (k.1 i)) := by
  obtain ⟨_, heps_pos, heps_le, _, _, _, _, _, hspec⟩ := regMargin_spec V hm_pos hm_gal h_pol hM
  obtain ⟨_, hs_rays, _⟩ := hspec hs
  have hunr := unramified_of_notMem_S hS_bad hv_not_S
  let w := chosenPlaceAbove F E v
  have hw := chosenPlaceAbove_comap F E v
  let e := dwRayOrbitEquivFinFiber V hw
  let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
  have hqv_ge2 : (2 : ℝ) ≤ q_v := by
    dsimp only [q_v]
    exact_mod_cast Nat.succ_le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hqv_gt1 : (1 : ℝ) < q_v := lt_of_lt_of_le one_lt_two hqv_ge2
  have hqv_pos : 0 < q_v := zero_lt_one.trans hqv_gt1
  let r_geom : R → ℝ := fun i => (2 : ℝ) ^ (-(regGapEps m / (m i : ℝ)))
  let actDw : MulAction ↥(decompSubgroup F w) R := by
    letI := vectorRayMulAction V
    exact MulAction.compHom R (decompSubgroup F w).subtype
  let _ : MulAction ↥(decompSubgroup F w) R := actDw
  let DwSub := GoodDwSub V M_mult v
  let shellTerm : DwSub → ℂ := goodShellTerm V lam M_mult ξ v s
  let k_zero : DwSub := ⟨0, hM.zero_mem, fun _ _ _ => rfl⟩
  have hshell_zero : shellTerm k_zero = 1 := by
    dsimp only [shellTerm, goodShellTerm, k_zero]
    refine Finset.prod_eq_one fun η _ => ?_
    change normBallFourier (e η).2.1 _ 0 * _ = 1
    unfold normBallFourier
    have hall : ∀ j : Fin (V.dim (e η).1.out),
        (((e η).2.1.uniformizer ^ 0 : (Place.fin (e η).2.1).Completionˣ) :
          (Place.fin (e η).2.1).Completion)⁻¹ *
          algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
            (vectorGroupOrbitEquiv V ξ.1 (e η).1 j) ∈
          (Place.fin (e η).2.1).dualBall := by
      intro j
      simpa using ξ.2 (e η).1 j (e η).2.1
    rw [ite_eq_left hall]
    simp
  have hshell_norm_univ : ∀ k : DwSub,
      ‖shellTerm k‖ ≤ q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ))) := by
    intro k
    dsimp only [shellTerm, goodShellTerm]
    rw [norm_prod]
    have hη_le : ∀ η : DwRayOrbit V w,
        ‖normShellFourier (e η).2.1
            (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
              (vectorGroupOrbitEquiv V ξ.1 (e η).1 j)) (k.1 η.out) *
          (((e η).2.1.asIdeal.absNorm : ℂ) ^
            (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s))‖ ≤
        q_v ^ (-(((Finset.univ.filter
          (fun j : R =>
            Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
          (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)))) := by
      intro η
      let orbCard : ℕ :=
        (Finset.univ.filter
          (fun j : R =>
            Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card
      have habs : (e η).2.1.asIdeal.absNorm = v.asIdeal.absNorm ^ orbCard :=
        absNorm_dwRayOrbitEquivFinFiber V hunr hw η
      have hdim_η : V.dim (e η).1.out = V.dim η.out := dim_dwRayOrbitEquivFinFiber V hw η
      have hlam_η : lam (e η).1.out = lam η.out := lam_dwRayOrbitEquivFinFiber V h_pol.2.2.1 hw η
      rw [norm_mul]
      have h1 := norm_normShellFourier_le (e η).2.1
        (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
          (vectorGroupOrbitEquiv V ξ.1 (e η).1 j)) (k.1 η.out)
      have hqu_pos : (0 : ℝ) < ((e η).2.1.asIdeal.absNorm : ℝ) := by
        exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm (e η).2.1))
      rw [← Complex.ofReal_natCast ((e η).2.1.asIdeal.absNorm),
        Complex.norm_cpow_eq_rpow_re_of_pos hqu_pos]
      have hre_exp :
          (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s).re =
            -(k.1 η.out : ℝ) * lam η.out * s.re := by
        rw [hlam_η]
        simp [mul_assoc]
      rw [hre_exp]
      refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hqu_pos.le _)).trans ?_
      rw [habs, hdim_η, Nat.cast_pow]
      dsimp only [q_v]
      rw [← Real.rpow_natCast ((v.asIdeal.absNorm : ℝ) ^ orbCard),
        ← Real.rpow_natCast (v.asIdeal.absNorm : ℝ) orbCard,
        ← Real.rpow_mul hqv_pos.le, ← Real.rpow_mul hqv_pos.le, ← Real.rpow_add hqv_pos]
      refine le_of_eq (congrArg _ ?_)
      push_cast
      ring
    calc
      (∏ η : DwRayOrbit V w,
          ‖normShellFourier (e η).2.1
              (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
                (vectorGroupOrbitEquiv V ξ.1 (e η).1 j)) (k.1 η.out) *
            (((e η).2.1.asIdeal.absNorm : ℂ) ^
              (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s))‖)
          ≤ ∏ η : DwRayOrbit V w,
              q_v ^ (-(((Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)))) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun η _ => hη_le η
      _ = q_v ^ (∑ η : DwRayOrbit V w,
            (-(((Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
              (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ))))) := by
            clear hη_le
            induction (Finset.univ : Finset (DwRayOrbit V w)) using Finset.induction_on with
            | empty => rw [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero]
            | @insert η₀ s' hη ih =>
              rw [Finset.prod_insert hη, Finset.sum_insert hη, Real.rpow_add hqv_pos, ih]
      _ = q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ))) := by
            congr 1
            rw [Finset.sum_neg_distrib, neg_inj]
            rw [← Finset.sum_fiberwise Finset.univ
              (fun j : R => Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j)
              (fun j : R => (k.1 j : ℝ) * (lam j * s.re - (V.dim j : ℝ)))]
            refine Finset.sum_congr rfl fun η _ => ?_
            calc
              ((Finset.univ.filter
                  (fun j : R =>
                    Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                  (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ))
                  = ∑ _j ∈ Finset.univ.filter
                      (fun j : R =>
                        Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η),
                      (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
              _ = ∑ j ∈ Finset.univ.filter
                    (fun j : R =>
                      Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η),
                    (k.1 j : ℝ) * (lam j * s.re - (V.dim j : ℝ)) := by
                    refine Finset.sum_congr rfl fun j hj => ?_
                    have hmk :
                        Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η :=
                      (Finset.mem_filter.mp hj).2
                    have hrel :
                        MulAction.orbitRel ↥(decompSubgroup F w) R j η.out :=
                      Quotient.exact (hmk.trans (Quotient.out_eq η).symm)
                    obtain ⟨d, hd⟩ := hrel
                    have hj_eq : V.rayAct d.1 η.out = j := hd
                    rw [← hj_eq, k.2.2 d.1 d.2 η.out, V.dim_gal d.1 η.out, h_pol.2.2.1 d.1 η.out]
  have hshell_le_geom : ∀ k : DwSub, ‖shellTerm k‖ ≤ ∏ i : R, (r_geom i) ^ (k.1 i) := by
    intro k
    refine (hshell_norm_univ k).trans ?_
    have hexp_le :
        (∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ))) ≤
          ∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 := (hs_rays i).1
      have hmi_pos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm_pos i)
      have hle_num : regGapEps m ≤ 1 - regGapEps m := by linarith only [heps_le]
      exact (div_le_div_of_nonneg_right hle_num hmi_pos.le).trans h1
    calc
      q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ)))
          ≤ q_v ^ (-∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (neg_le_neg hexp_le)
      _ ≤ (2 : ℝ) ^ (-∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ))) := by
            have hnn : 0 ≤ ∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ)) :=
              Finset.sum_nonneg fun i _ =>
                mul_nonneg (Nat.cast_nonneg _) (div_nonneg heps_pos.le (Nat.cast_nonneg _))
            rw [Real.rpow_neg hqv_pos.le, Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hqv_ge2 hnn)
      _ = ∏ i : R, (r_geom i) ^ (k.1 i) := by
            rw [← Finset.sum_neg_distrib]
            induction (Finset.univ : Finset R) using Finset.induction_on with
            | empty => simp
            | @insert i₀ s' hi ih =>
              rw [Finset.sum_insert hi, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                Finset.prod_insert hi, ← ih]
              congr 1
              dsimp only [r_geom]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 1
              ring
  exact ⟨hshell_zero, hshell_norm_univ, hshell_le_geom⟩

/-- Critical weight-one shell approximation against `goodLinearTerm` at unramified good places. -/
private lemma good_crit_shell_diff_bound {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_bad : vectorBadPlaces F E ≤ S)
    (ξ : DualVectorLattice V) (v : FinPlace F) (hv_not_S : (.fin v : Place F) ∉ S)
    {s : ℂ} (hs : a - 2 * regMargin m lam a < s.re) :
    let J := zeroOrbitSet V ξ.1
    let w := chosenPlaceAbove F E v
    let hunr := unramified_of_notMem_S hS_bad hv_not_S
    let hw := chosenPlaceAbove_comap F E v
    let eqvCrit := dwCritVecEquivDegOnePlace V hm_pos hm_gal hM hunr hw J
    let _ : Fintype {k : R → ℕ // IsCriticalWeightOneVec m M_mult k ∧
      (∀ i : R, k i ≠ 0 → rayOrbMk V i ∈ J) ∧
      (∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i)} :=
      Fintype.ofEquiv _ eqvCrit.symm
    let embCrit : {k : R → ℕ // IsCriticalWeightOneVec m M_mult k ∧
      (∀ i : R, k i ≠ 0 → rayOrbMk V i ∈ J) ∧
      (∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i)} ↪ GoodDwSub V M_mult v :=
      ⟨fun c => ⟨c.1, c.2.1.1, c.2.2.2⟩,
       fun _ _ h => Subtype.ext (congrArg (fun x : GoodDwSub V M_mult v => x.1) h)⟩
    let S_crit_fin : Finset (GoodDwSub V M_mult v) := Finset.univ.map embCrit
    let B_max : ℕ := moermanVectorLogExponent V m M_mult * Module.finrank ℚ E
    ‖(∑ k ∈ S_crit_fin, goodShellTerm V lam M_mult ξ v s k) -
        goodLinearTerm V hm_pos hm_gal lam a hM J v s‖ ≤
      (B_max : ℝ) * (Fintype.card R : ℝ) *
        (v.asIdeal.absNorm : ℝ) ^ (-(1 + regGoodExp m)) := by
  obtain ⟨_, _, _, _, heta_half, _, _, _, hspec⟩ := regMargin_spec V hm_pos hm_gal h_pol hM
  obtain ⟨_, _, hs_orbs⟩ := hspec hs
  have hunr := unramified_of_notMem_S hS_bad hv_not_S
  let J := zeroOrbitSet V ξ.1
  let L_1 : ℂ := goodLinearTerm V hm_pos hm_gal lam a hM J v s
  let w := chosenPlaceAbove F E v
  have hw := chosenPlaceAbove_comap F E v
  let e := dwRayOrbitEquivFinFiber V hw
  let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
  have hqv_ge2 : (2 : ℝ) ≤ q_v := by
    dsimp only [q_v]
    exact_mod_cast Nat.succ_le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hqv_gt1 : (1 : ℝ) < q_v := lt_of_lt_of_le one_lt_two hqv_ge2
  have hqv_pos : 0 < q_v := zero_lt_one.trans hqv_gt1
  let B_max : ℕ := moermanVectorLogExponent V m M_mult * Module.finrank ℚ E
  let actDw : MulAction ↥(decompSubgroup F w) R := by
    letI := vectorRayMulAction V
    exact MulAction.compHom R (decompSubgroup F w).subtype
  let _ : MulAction ↥(decompSubgroup F w) R := actDw
  let DwSub := GoodDwSub V M_mult v
  let shellTerm : DwSub → ℂ := goodShellTerm V lam M_mult ξ v s
  let k_zero : DwSub := ⟨0, hM.zero_mem, fun _ _ _ => rfl⟩
  -- Finite low-weight set `F_low = {0} ∪ S_crit_J`
  let CritJSub := {k : R → ℕ // IsCriticalWeightOneVec m M_mult k ∧
    (∀ i : R, k i ≠ 0 → rayOrbMk V i ∈ J) ∧
    (∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i)}
  let eqvCrit := dwCritVecEquivDegOnePlace V hm_pos hm_gal hM hunr hw J
  let _ : Fintype CritJSub := Fintype.ofEquiv _ eqvCrit.symm
  let embCrit : CritJSub ↪ DwSub :=
    ⟨fun c => ⟨c.1, c.2.1.1, c.2.2.2⟩,
     fun _ _ h => Subtype.ext (congrArg (fun x : DwSub => x.1) h)⟩
  let S_crit_fin : Finset DwSub := Finset.univ.map embCrit
  have hk0_not_crit : k_zero ∉ S_crit_fin := by
    intro hmem
    obtain ⟨c, _, hc⟩ := Finset.mem_map.mp hmem
    have h0 : c.1 = 0 := congrArg Subtype.val hc
    have hw1 := c.2.1.2
    rw [h0] at hw1
    simp at hw1
  let F_low : Finset DwSub := insert k_zero S_crit_fin
  -- Compare `∑ k ∈ S_crit_fin, shellTerm k` with `L_1`
  have hcrit_diff :
      ‖(∑ k ∈ S_crit_fin, shellTerm k) - L_1‖ ≤
        (B_max : ℝ) * (Fintype.card R : ℝ) * q_v ^ (-(1 + regGoodExp m)) := by
    have hL1_eq_crit :
        L_1 = ∑ c : CritJSub,
          (v.asIdeal.absNorm : ℂ) ^
            (-orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s) :=
      (eqvCrit.sum_comp (fun idx =>
        (v.asIdeal.absNorm : ℂ) ^ (-orbitShiftedArg V hm_gal lam a hM idx.1.1 s))).symm
    rw [Finset.sum_map, hL1_eq_crit, ← Finset.sum_sub_distrib]
    have hsingle_crit : ∀ c : CritJSub,
        ‖shellTerm (embCrit c) -
            (v.asIdeal.absNorm : ℂ) ^
              (-orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s)‖ ≤
          (Fintype.card R : ℝ) * q_v ^ (-(1 + regGoodExp m)) := by
      intro c
      let a_η : DwRayOrbit V w → ℝ := fun η =>
        if 1 ≤ c.1 η.out then
          let orbCard : ℕ :=
            (Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card
          q_v ^ (-((orbCard * V.dim η.out : ℕ) : ℝ))
        else 0
      have hfac_c : ∀ η : DwRayOrbit V w,
          normShellFourier (e η).2.1
            (fun j => algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
              (vectorGroupOrbitEquiv V ξ.1 (e η).1 j)) (c.1 η.out) *
            (((e η).2.1.asIdeal.absNorm : ℂ) ^
              (-(((c.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s)) =
          ((1 - a_η η : ℝ) : ℂ) *
            ((v.asIdeal.absNorm : ℂ) ^
              ((((Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card *
                c.1 η.out : ℕ) : ℂ) *
                ((V.dim η.out : ℂ) - (lam η.out : ℂ) * s))) := by
        intro η
        let orbCard : ℕ :=
          (Finset.univ.filter
            (fun j : R =>
              Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card
        have habs : (e η).2.1.asIdeal.absNorm = v.asIdeal.absNorm ^ orbCard :=
          absNorm_dwRayOrbitEquivFinFiber V hunr hw η
        have hdim_η : V.dim (e η).1.out = V.dim η.out := dim_dwRayOrbitEquivFinFiber V hw η
        have hlam_η : lam (e η).1.out = lam η.out := lam_dwRayOrbitEquivFinFiber V h_pol.2.2.1 hw η
        cases hc_η : c.1 η.out with
        | zero =>
          have ha0 : a_η η = 0 := by
            dsimp only [a_η]
            rw [hc_η, ite_eq_right (Nat.not_succ_le_zero 0)]
          rw [ha0]
          change normBallFourier (e η).2.1 _ 0 * _ = _
          unfold normBallFourier
          have hall : ∀ j : Fin (V.dim (e η).1.out),
              (((e η).2.1.uniformizer ^ 0 : (Place.fin (e η).2.1).Completionˣ) :
                (Place.fin (e η).2.1).Completion)⁻¹ *
                algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
                  (vectorGroupOrbitEquiv V ξ.1 (e η).1 j) ∈
                (Place.fin (e η).2.1).dualBall := by
            intro j
            simpa using ξ.2 (e η).1 j (e η).2.1
          rw [ite_eq_left hall]
          simp
        | succ r =>
          have hmem_J : (e η).1 ∈ J := by
            rw [dwRayOrbitEquivFinFiber_fst]
            exact c.2.2.1 η.out (by rw [hc_η]; exact Nat.succ_ne_zero r)
          have hξ_zero :
              (fun j : Fin (V.dim (e η).1.out) =>
                algebraMap (rayOrbitField V (e η).1.out) (Place.fin (e η).2.1).Completion
                  (vectorGroupOrbitEquiv V ξ.1 (e η).1 j)) = 0 := by
            funext j
            rw [(mem_zeroOrbitSet_iff V ξ.1 (e η).1).mp hmem_J, Pi.zero_apply, map_zero,
              Pi.zero_apply]
          have ha_succ : a_η η = (v.asIdeal.absNorm : ℝ) ^ (-((orbCard * V.dim η.out : ℕ) : ℝ)) := by
            dsimp only [a_η, q_v]
            rw [hc_η, ite_eq_left (Nat.succ_le_succ (Nat.zero_le r))]
          rw [ha_succ, hξ_zero, normShellFourier_zero_freq_succ, habs, hdim_η, hlam_η]
          exact nat_pow_shell_cpow_mul (NumberField.HeightOneSpectrum.one_lt_absNorm v)
            orbCard (V.dim η.out) r (lam η.out) s
      have hqv_c_ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans
          (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
      have hprod_cpow :
          (∏ η : DwRayOrbit V w,
            (v.asIdeal.absNorm : ℂ) ^
              ((((Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card *
                c.1 η.out : ℕ) : ℂ) *
                ((V.dim η.out : ℂ) - (lam η.out : ℂ) * s))) =
          (v.asIdeal.absNorm : ℂ) ^
            (-orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s) := by
        have hsum_cpow :
            ∀ S_η : Finset (DwRayOrbit V w),
              (∏ η ∈ S_η,
                (v.asIdeal.absNorm : ℂ) ^
                  ((((Finset.univ.filter
                    (fun j : R =>
                      Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card *
                    c.1 η.out : ℕ) : ℂ) *
                    ((V.dim η.out : ℂ) - (lam η.out : ℂ) * s))) =
              (v.asIdeal.absNorm : ℂ) ^
                (∑ η ∈ S_η,
                  ((((Finset.univ.filter
                    (fun j : R =>
                      Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card *
                    c.1 η.out : ℕ) : ℂ) *
                    ((V.dim η.out : ℂ) - (lam η.out : ℂ) * s))) := by
          intro S_η
          induction S_η using Finset.induction_on with
          | empty => simp
          | @insert η₀ S₀ hη ih =>
            rw [Finset.prod_insert hη, Finset.sum_insert hη, ih,
              ← Complex.cpow_add _ _ hqv_c_ne]
        rw [hsum_cpow]
        congr 1
        have hfib :
            (∑ η : DwRayOrbit V w,
              ((((Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card *
                c.1 η.out : ℕ) : ℂ) *
                ((V.dim η.out : ℂ) - (lam η.out : ℂ) * s))) =
            ∑ i : R, (c.1 i : ℂ) * ((V.dim i : ℂ) - (lam i : ℂ) * s) := by
          rw [← Finset.sum_fiberwise Finset.univ
            (fun j : R => Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j)
            (fun j : R => (c.1 j : ℂ) * ((V.dim j : ℂ) - (lam j : ℂ) * s))]
          refine Finset.sum_congr rfl fun η _ => ?_
          calc
            ((((Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card *
              c.1 η.out : ℕ) : ℂ) *
              ((V.dim η.out : ℂ) - (lam η.out : ℂ) * s))
                = ∑ _j ∈ Finset.univ.filter
                    (fun j : R =>
                      Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η),
                    (c.1 η.out : ℂ) * ((V.dim η.out : ℂ) - (lam η.out : ℂ) * s) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  push_cast; ring
            _ = ∑ j ∈ Finset.univ.filter
                  (fun j : R =>
                    Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η),
                  (c.1 j : ℂ) * ((V.dim j : ℂ) - (lam j : ℂ) * s) := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hmk :
                      Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η :=
                    (Finset.mem_filter.mp hj).2
                  obtain ⟨d, hd⟩ := Quotient.exact (hmk.trans (Quotient.out_eq η).symm)
                  have hj_eq : V.rayAct d.1 η.out = j := hd
                  rw [← hj_eq, c.2.2.2 d.1 d.2 η.out, V.dim_gal d.1 η.out, h_pol.2.2.1 d.1 η.out]
        rw [hfib, critical_shell_exponent_eq V h_pol ⟨c.1, c.2.1⟩ s]
        have horb_eq :=
          (dwCritVecEquivDegOnePlace_orbit V hm_pos hm_gal hM hunr hw J c).symm
        have hslope_eq :
            (∑ i : R, lam i * (c.1 i : ℝ)) = orbitSlope V hm_gal lam hM (eqvCrit c).1.1 :=
          orbitAlphaWeight_indep V hm_gal h_pol.2.2.1 hM horb_eq
        rw [hslope_eq]
        rfl
      have hshell_c :
          shellTerm (embCrit c) =
            ((∏ η : DwRayOrbit V w, (1 - a_η η) : ℝ) : ℂ) *
              (v.asIdeal.absNorm : ℂ) ^
                (-orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s) := by
        have hemb : (embCrit c).1 = c.1 := rfl
        dsimp only [shellTerm, goodShellTerm]
        simp_rw [hemb]
        rw [Finset.prod_congr rfl fun η _ => hfac_c η, Finset.prod_mul_distrib,
          ← Complex.ofReal_prod, hprod_cpow]
      rw [hshell_c]
      have hsub_fac :
          ((∏ η : DwRayOrbit V w, (1 - a_η η) : ℝ) : ℂ) *
              (v.asIdeal.absNorm : ℂ) ^
                (-orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s) -
            (v.asIdeal.absNorm : ℂ) ^
              (-orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s) =
          ((((∏ η : DwRayOrbit V w, (1 - a_η η)) - 1) : ℝ) : ℂ) *
            (v.asIdeal.absNorm : ℂ) ^
              (-orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s) := by
        push_cast; ring
      rw [hsub_fac, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqv_pos, Complex.neg_re]
      have ha_bounds : ∀ η ∈ (Finset.univ : Finset (DwRayOrbit V w)),
          0 ≤ a_η η ∧ a_η η ≤ 1 ∧ a_η η ≤ q_v ^ (-(1 : ℝ)) := by
        intro η _
        dsimp only [a_η]
        split_ifs with h1
        · let orbCard : ℕ :=
            (Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card
          have horb_pos : 1 ≤ orbCard :=
            Finset.card_pos.mpr ⟨η.out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq η⟩⟩
          have hprod_ge1 : 1 ≤ orbCard * V.dim η.out := Nat.mul_pos horb_pos (V.dim_pos η.out)
          have hle_qv1 : q_v ^ (-((orbCard * V.dim η.out : ℕ) : ℝ)) ≤ q_v ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hqv_gt1.le
              (neg_le_neg (by exact_mod_cast hprod_ge1))
          have hqv1_le1 : q_v ^ (-(1 : ℝ)) ≤ 1 :=
            (Real.rpow_lt_one_of_one_lt_of_neg hqv_gt1 (by norm_num)).le
          exact ⟨Real.rpow_nonneg hqv_pos.le _, hle_qv1.trans hqv1_le1, hle_qv1⟩
        · exact ⟨le_rfl, zero_le_one, Real.rpow_nonneg hqv_pos.le _⟩
      have habs_prod := abs_finset_prod_one_sub_real_le
        (Finset.univ : Finset (DwRayOrbit V w)) a_η
        (Real.rpow_nonneg hqv_pos.le _) ha_bounds
      rw [Finset.card_univ] at habs_prod
      have hcard_dw : Fintype.card (DwRayOrbit V w) ≤ Fintype.card R :=
        Fintype.card_le_of_surjective
          (Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R))
          Quotient.mk_surjective
      have hqv_re_le :
          q_v ^ (-(orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s).re) ≤
            q_v ^ (-(7 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (neg_le_neg (hs_orbs (eqvCrit c).1.1))
      calc
        |(∏ η : DwRayOrbit V w, (1 - a_η η)) - 1| *
            q_v ^ (-(orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s).re)
            ≤ ((Fintype.card (DwRayOrbit V w) : ℝ) * q_v ^ (-(1 : ℝ))) * q_v ^ (-(7 / 8 : ℝ)) :=
              mul_le_mul habs_prod hqv_re_le (Real.rpow_nonneg hqv_pos.le _) (by positivity)
        _ = (Fintype.card (DwRayOrbit V w) : ℝ) * q_v ^ (-(15 / 8 : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add hqv_pos]
              norm_num
        _ ≤ (Fintype.card R : ℝ) * q_v ^ (-(1 + regGoodExp m)) := by
              refine mul_le_mul (by exact_mod_cast hcard_dw) ?_
                (Real.rpow_nonneg hqv_pos.le _) (Nat.cast_nonneg _)
              exact Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (by linarith only [heta_half])
    calc
      ‖∑ c : CritJSub,
          (shellTerm (embCrit c) -
            (v.asIdeal.absNorm : ℂ) ^
              (-orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s))‖
          ≤ ∑ c : CritJSub,
              ‖shellTerm (embCrit c) -
                (v.asIdeal.absNorm : ℂ) ^
                  (-orbitShiftedArg V hm_gal lam a hM (eqvCrit c).1.1 s)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _c : CritJSub, (Fintype.card R : ℝ) * q_v ^ (-(1 + regGoodExp m)) :=
            Finset.sum_le_sum fun c _ => hsingle_crit c
      _ = (Fintype.card CritJSub : ℝ) * ((Fintype.card R : ℝ) * q_v ^ (-(1 + regGoodExp m))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (B_max : ℝ) * (Fintype.card R : ℝ) * q_v ^ (-(1 + regGoodExp m)) := by
            have hcard_crit : Fintype.card CritJSub ≤ B_max :=
              (Fintype.card_congr eqvCrit).trans_le
                (good_localDenFactor_approx V hm_pos hm_gal h_pol hM J v hs).1
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_crit) (Nat.cast_nonneg _))
              (Real.rpow_nonneg hqv_pos.le _)
  exact hcrit_diff

/-- Pointwise tail bound on non-zero, non-critical-`J` shells `k ∉ F_low` at good places `v`. -/
private lemma good_tail_shell_pt_bound {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_bad : vectorBadPlaces F E ≤ S)
    (ξ : DualVectorLattice V) (v : FinPlace F) (hv_not_S : (.fin v : Place F) ∉ S)
    (hdual : ∀ (θ : BoundaryRayOrbit V)
        (u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v})),
      (Place.fin u.1).dualBall = Metric.closedBall 0 1)
    (hunit : ∀ θ : BoundaryRayOrbit V, θ ∉ zeroOrbitSet V ξ.1 →
      ∀ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
        ∃ j₀ : Fin (V.dim θ.out),
          ‖algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
            (vectorGroupOrbitEquiv V ξ.1 θ j₀)‖ = 1)
    {s : ℂ} (hs : a - 2 * regMargin m lam a < s.re) :
    let J := zeroOrbitSet V ξ.1
    let w := chosenPlaceAbove F E v
    let hunr := unramified_of_notMem_S hS_bad hv_not_S
    let hw := chosenPlaceAbove_comap F E v
    let eqvCrit := dwCritVecEquivDegOnePlace V hm_pos hm_gal hM hunr hw J
    let _ : Fintype {k : R → ℕ // IsCriticalWeightOneVec m M_mult k ∧
      (∀ i : R, k i ≠ 0 → rayOrbMk V i ∈ J) ∧
      (∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i)} :=
      Fintype.ofEquiv _ eqvCrit.symm
    let embCrit : {k : R → ℕ // IsCriticalWeightOneVec m M_mult k ∧
      (∀ i : R, k i ≠ 0 → rayOrbMk V i ∈ J) ∧
      (∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i)} ↪ GoodDwSub V M_mult v :=
      ⟨fun c => ⟨c.1, c.2.1.1, c.2.2.2⟩,
       fun _ _ h => Subtype.ext (congrArg (fun x : GoodDwSub V M_mult v => x.1) h)⟩
    let k_zero : GoodDwSub V M_mult v := ⟨0, hM.zero_mem, fun _ _ _ => rfl⟩
    let F_low : Finset (GoodDwSub V M_mult v) := insert k_zero (Finset.univ.map embCrit)
    let r_geom : R → ℝ := fun i => (2 : ℝ) ^ (-(regGapEps m / (m i : ℝ)))
    ∀ k : GoodDwSub V M_mult v, k ∉ F_low →
      ‖goodShellTerm V lam M_mult ξ v s k‖ ≤
        (v.asIdeal.absNorm : ℝ) ^ (-(1 + regGoodExp m)) *
          ∏ i : R, (r_geom i) ^ (k.1 i) := by
  obtain ⟨hM_pos, heps_pos, heps_le, _, _, heta_4eps, _, _, hspec⟩ :=
    regMargin_spec V hm_pos hm_gal h_pol hM
  obtain ⟨_, hs_rays, _⟩ := hspec hs
  have hunr := unramified_of_notMem_S hS_bad hv_not_S
  let J := zeroOrbitSet V ξ.1
  let w := chosenPlaceAbove F E v
  have hw := chosenPlaceAbove_comap F E v
  let e := dwRayOrbitEquivFinFiber V hw
  let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
  have hqv_ge2 : (2 : ℝ) ≤ q_v := by
    dsimp only [q_v]
    exact_mod_cast Nat.succ_le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hqv_gt1 : (1 : ℝ) < q_v := lt_of_lt_of_le one_lt_two hqv_ge2
  have hqv_pos : 0 < q_v := zero_lt_one.trans hqv_gt1
  let r_geom : R → ℝ := fun i => (2 : ℝ) ^ (-(regGapEps m / (m i : ℝ)))
  have hr0 : ∀ i : R, 0 ≤ r_geom i := fun _ => Real.rpow_nonneg (by norm_num) _
  let actDw : MulAction ↥(decompSubgroup F w) R := by
    letI := vectorRayMulAction V
    exact MulAction.compHom R (decompSubgroup F w).subtype
  let _ : MulAction ↥(decompSubgroup F w) R := actDw
  let DwSub := GoodDwSub V M_mult v
  let shellTerm : DwSub → ℂ := goodShellTerm V lam M_mult ξ v s
  obtain ⟨_, hshell_norm_univ, _⟩ :=
    good_shellTerm_norm_and_geom V hm_pos hm_gal h_pol hM hS_bad ξ v hv_not_S hs
  let CritJSub := {k : R → ℕ // IsCriticalWeightOneVec m M_mult k ∧
    (∀ i : R, k i ≠ 0 → rayOrbMk V i ∈ J) ∧
    (∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i)}
  let eqvCrit := dwCritVecEquivDegOnePlace V hm_pos hm_gal hM hunr hw J
  let _ : Fintype CritJSub := Fintype.ofEquiv _ eqvCrit.symm
  let embCrit : CritJSub ↪ DwSub :=
    ⟨fun c => ⟨c.1, c.2.1.1, c.2.2.2⟩,
     fun _ _ h => Subtype.ext (congrArg (fun x : DwSub => x.1) h)⟩
  let S_crit_fin : Finset DwSub := Finset.univ.map embCrit
  let k_zero : DwSub := ⟨0, hM.zero_mem, fun _ _ _ => rfl⟩
  let F_low : Finset DwSub := insert k_zero S_crit_fin
  change ∀ k : DwSub, k ∉ F_low →
    ‖shellTerm k‖ ≤ q_v ^ (-(1 + regGoodExp m)) * ∏ i : R, (r_geom i) ^ (k.1 i)
  intro k hk_not
  have hk_ne0 : k ≠ k_zero := fun h => hk_not (by rw [h]; exact Finset.mem_insert_self _ _)
  have hk_not_critJ : k ∉ S_crit_fin :=
    fun h => hk_not (Finset.mem_insert_of_mem h)
  have hgeom_eq :
      q_v ^ (-∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ))) ≤
        ∏ i : R, (r_geom i) ^ (k.1 i) := by
    have hnn : 0 ≤ ∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ)) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg heps_pos.le (Nat.cast_nonneg _))
    calc
      q_v ^ (-∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ)))
          ≤ (2 : ℝ) ^ (-∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ))) := by
            rw [Real.rpow_neg hqv_pos.le, Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hqv_ge2 hnn)
      _ = ∏ i : R, (r_geom i) ^ (k.1 i) := by
            rw [← Finset.sum_neg_distrib]
            induction (Finset.univ : Finset R) using Finset.induction_on with
            | empty => simp
            | @insert i₀ s' hi ih =>
              rw [Finset.sum_insert hi, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                Finset.prod_insert hi, ← ih]
              congr 1
              dsimp only [r_geom]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 1
              ring
  by_cases hsuppJ : ∀ i : R, k.1 i ≠ 0 → rayOrbMk V i ∈ J
  · -- Case 3: `k` supported on `J`, `k ≠ 0`, `k ∉ W₁`
    have hk_vec_ne : k.1 ≠ 0 := fun h => hk_ne0 (Subtype.ext h)
    have hk_not_W1 : ¬IsCriticalWeightOneVec m M_mult k.1 := by
      intro hw1
      apply hk_not_critJ
      exact Finset.mem_map.mpr
        ⟨⟨k.1, hw1, hsuppJ, k.2.2⟩, Finset.mem_univ _, rfl⟩
    have hhigh := higher_weight_sum_ge hm_pos hM k.2.1 hk_vec_ne hk_not_W1
    have hhigh' : 1 + 8 * regGapEps m ≤ ∑ i : R, (k.1 i : ℝ) / (m i : ℝ) := by
      have h1 : 1 / (∏ i : R, (m i : ℝ)) = 8 * regGapEps m := by
        unfold regGapEps weightProd
        push_cast
        ring
      rwa [h1] at hhigh
    have hexp_high :
        (1 + regGoodExp m) + ∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ)) ≤
          ∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ)) := by
      have h1 :
          (∑ i : R, (k.1 i : ℝ) * ((1 - regGapEps m) / (m i : ℝ))) ≤
            ∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ)) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hs_rays i).1 (Nat.cast_nonneg _)
      have h2 :
          (∑ i : R, (k.1 i : ℝ) * ((1 - regGapEps m) / (m i : ℝ))) =
            (1 - 2 * regGapEps m) * (∑ i : R, (k.1 i : ℝ) / (m i : ℝ)) +
              ∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have h3 : 1 + 4 * regGapEps m ≤ (1 - 2 * regGapEps m) * (1 + 8 * regGapEps m) := by
        nlinarith only [heps_pos, heps_le]
      have h4 :
          (1 - 2 * regGapEps m) * (1 + 8 * regGapEps m) ≤
            (1 - 2 * regGapEps m) * (∑ i : R, (k.1 i : ℝ) / (m i : ℝ)) :=
        mul_le_mul_of_nonneg_left hhigh' (by linarith only [heps_le])
      linarith only [h1, h2, h3, h4, heta_4eps]
    calc
      ‖shellTerm k‖
          ≤ q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ))) :=
            hshell_norm_univ k
      _ ≤ q_v ^ (-((1 + regGoodExp m) + ∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ)))) :=
            Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (neg_le_neg hexp_high)
      _ = q_v ^ (-(1 + regGoodExp m)) *
            q_v ^ (-∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ))) := by
            rw [neg_add, Real.rpow_add hqv_pos]
      _ ≤ q_v ^ (-(1 + regGoodExp m)) * ∏ i : R, (r_geom i) ^ (k.1 i) :=
            mul_le_mul_of_nonneg_left hgeom_eq (Real.rpow_nonneg hqv_pos.le _)
  · -- Case 4: `k` has a nonzero coordinate `i₀` outside `J`, losing `q_{u_{η₀}}^{dim} ≥ q_v`
    push Not at hsuppJ
    obtain ⟨i₀, hi₀_nz, hi₀_notJ⟩ := hsuppJ
    let η₀ : DwRayOrbit V w :=
      Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) i₀
    have hk_η₀ : k.1 η₀.out = k.1 i₀ := by
      obtain ⟨d, hd⟩ := Quotient.exact (Quotient.out_eq η₀)
      have hact : V.rayAct d.1 i₀ = η₀.out := hd
      rw [← hact, k.2.2 d.1 d.2 i₀]
    have hk_η₀_pos : 1 ≤ k.1 η₀.out := Nat.pos_of_ne_zero (by rwa [hk_η₀])
    have hθ₀_notJ : (e η₀).1 ∉ J := by
      rw [dwRayOrbitEquivFinFiber_fst]
      obtain ⟨d, hd⟩ := Quotient.exact (Quotient.out_eq η₀)
      have hact : V.rayAct d.1 i₀ = η₀.out := hd
      rwa [← hact, rayOrbMk_rayAct]
    obtain ⟨_, hnsf1, hnsf2⟩ :=
      normShellFourier_of_dualBall_unit (e η₀).2.1
        (fun j => algebraMap (rayOrbitField V (e η₀).1.out) (Place.fin (e η₀).2.1).Completion
          (vectorGroupOrbitEquiv V ξ.1 (e η₀).1 j))
        (hdual (e η₀).1 (e η₀).2)
        (fun j => ξ.2 (e η₀).1 j (e η₀).2.1)
        (hunit (e η₀).1 hθ₀_notJ (e η₀).2)
    by_cases hk2 : 2 ≤ k.1 η₀.out
    · have hzero_fac :
          normShellFourier (e η₀).2.1
            (fun j => algebraMap (rayOrbitField V (e η₀).1.out) (Place.fin (e η₀).2.1).Completion
              (vectorGroupOrbitEquiv V ξ.1 (e η₀).1 j)) (k.1 η₀.out) = 0 := by
        obtain ⟨r, hr⟩ : ∃ r : ℕ, k.1 η₀.out = r + 2 := Nat.exists_eq_add_of_le' hk2
        rw [hr, hnsf2 r]
      have hterm0 : shellTerm k = 0 := by
        dsimp only [shellTerm, goodShellTerm]
        exact Finset.prod_eq_zero (Finset.mem_univ η₀) (by rw [hzero_fac, zero_mul])
      rw [hterm0, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hqv_pos.le _)
        (Finset.prod_nonneg fun i _ => pow_nonneg (hr0 i) _)
    · have hk1 : k.1 η₀.out = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hk2)) hk_η₀_pos
      have hnorm_η₀_gain :
          ‖normShellFourier (e η₀).2.1
            (fun j => algebraMap (rayOrbitField V (e η₀).1.out) (Place.fin (e η₀).2.1).Completion
              (vectorGroupOrbitEquiv V ξ.1 (e η₀).1 j)) (k.1 η₀.out)‖ ≤
          q_v ^ (-(1 : ℝ)) *
            ((e η₀).2.1.asIdeal.absNorm : ℝ) ^ (k.1 η₀.out * V.dim (e η₀).1.out) := by
        rw [hk1, hnsf1, norm_neg, norm_one, one_mul]
        let orbCard₀ : ℕ :=
          (Finset.univ.filter
            (fun j : R =>
              Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η₀)).card
        have habs₀ : (e η₀).2.1.asIdeal.absNorm = v.asIdeal.absNorm ^ orbCard₀ :=
          absNorm_dwRayOrbitEquivFinFiber V hunr hw η₀
        have horb_pos : 1 ≤ orbCard₀ :=
          Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
        have hdim_pos : 1 ≤ V.dim (e η₀).1.out := V.dim_pos _
        have hexp_ge1 : 1 ≤ orbCard₀ * V.dim (e η₀).1.out := Nat.mul_pos horb_pos hdim_pos
        rw [habs₀, Nat.cast_pow, ← pow_mul]
        dsimp only [q_v]
        calc
          (1 : ℝ) = (v.asIdeal.absNorm : ℝ) ^ (-(1 : ℝ)) * (v.asIdeal.absNorm : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hqv_pos]; norm_num
          _ ≤ (v.asIdeal.absNorm : ℝ) ^ (-(1 : ℝ)) *
                (v.asIdeal.absNorm : ℝ) ^ (orbCard₀ * V.dim (e η₀).1.out) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hqv_pos.le _)
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (by exact_mod_cast hexp_ge1)
      have hshell_gain :
          ‖shellTerm k‖ ≤
            q_v ^ (-(1 : ℝ)) *
              q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ))) := by
        dsimp only [shellTerm, goodShellTerm]
        rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ η₀)]
        have hfac_bound : ∀ η : DwRayOrbit V w,
            (((e η).2.1.asIdeal.absNorm : ℝ) ^ (k.1 η.out * V.dim (e η).1.out)) *
              ‖((e η).2.1.asIdeal.absNorm : ℂ) ^
                (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s)‖ =
            q_v ^ (-(((Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
              (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)))) := by
          intro η
          let orbCard : ℕ :=
            (Finset.univ.filter
              (fun j : R =>
                Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card
          have habs : (e η).2.1.asIdeal.absNorm = v.asIdeal.absNorm ^ orbCard :=
            absNorm_dwRayOrbitEquivFinFiber V hunr hw η
          have hdim_η : V.dim (e η).1.out = V.dim η.out := dim_dwRayOrbitEquivFinFiber V hw η
          have hlam_η : lam (e η).1.out = lam η.out :=
            lam_dwRayOrbitEquivFinFiber V h_pol.2.2.1 hw η
          have hqu_pos : (0 : ℝ) < ((e η).2.1.asIdeal.absNorm : ℝ) := by
            exact_mod_cast (zero_lt_one.trans
              (NumberField.HeightOneSpectrum.one_lt_absNorm (e η).2.1))
          rw [← Complex.ofReal_natCast ((e η).2.1.asIdeal.absNorm),
            Complex.norm_cpow_eq_rpow_re_of_pos hqu_pos]
          have hre_exp :
              (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s).re =
                -(k.1 η.out : ℝ) * lam η.out * s.re := by
            rw [hlam_η]; simp [mul_assoc]
          rw [hre_exp, habs, hdim_η, Nat.cast_pow]
          dsimp only [q_v]
          rw [← Real.rpow_natCast ((v.asIdeal.absNorm : ℝ) ^ orbCard),
            ← Real.rpow_natCast (v.asIdeal.absNorm : ℝ) orbCard,
            ← Real.rpow_mul hqv_pos.le, ← Real.rpow_mul hqv_pos.le, ← Real.rpow_add hqv_pos]
          congr 1; push_cast; ring
        have hη₀_le :
            ‖normShellFourier (e η₀).2.1
                (fun j => algebraMap (rayOrbitField V (e η₀).1.out)
                  (Place.fin (e η₀).2.1).Completion
                  (vectorGroupOrbitEquiv V ξ.1 (e η₀).1 j)) (k.1 η₀.out) *
              (((e η₀).2.1.asIdeal.absNorm : ℂ) ^
                (-(((k.1 η₀.out : ℝ) * lam (e η₀).1.out : ℝ) : ℂ) * s))‖ ≤
            q_v ^ (-(1 : ℝ)) *
              q_v ^ (-(((Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η₀)).card : ℝ) *
                (k.1 η₀.out : ℝ) * (lam η₀.out * s.re - (V.dim η₀.out : ℝ)))) := by
          rw [norm_mul, ← hfac_bound η₀, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hnorm_η₀_gain (norm_nonneg _)
        have herase_le :
            (∏ η ∈ Finset.univ.erase η₀,
              ‖normShellFourier (e η).2.1
                  (fun j => algebraMap (rayOrbitField V (e η).1.out)
                    (Place.fin (e η).2.1).Completion
                    (vectorGroupOrbitEquiv V ξ.1 (e η).1 j)) (k.1 η.out) *
                (((e η).2.1.asIdeal.absNorm : ℂ) ^
                  (-(((k.1 η.out : ℝ) * lam (e η).1.out : ℝ) : ℂ) * s))‖) ≤
            ∏ η ∈ Finset.univ.erase η₀,
              q_v ^ (-(((Finset.univ.filter
                (fun j : R =>
                  Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)))) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun η _ => ?_
          rw [norm_mul, ← hfac_bound η]
          exact mul_le_mul_of_nonneg_right
            (norm_normShellFourier_le (e η).2.1 _ (k.1 η.out)) (norm_nonneg _)
        calc
          ‖normShellFourier (e η₀).2.1 _ (k.1 η₀.out) * _‖ *
              (∏ η ∈ Finset.univ.erase η₀, ‖normShellFourier (e η).2.1 _ (k.1 η.out) * _‖)
              ≤ (q_v ^ (-(1 : ℝ)) * _) *
                  (∏ η ∈ Finset.univ.erase η₀, _) :=
                mul_le_mul hη₀_le herase_le
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          _ = q_v ^ (-(1 : ℝ)) *
                (∏ η : DwRayOrbit V w,
                  q_v ^ (-(((Finset.univ.filter
                    (fun j : R =>
                      Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                    (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ))))) := by
                rw [mul_assoc, Finset.mul_prod_erase Finset.univ
                  (fun η : DwRayOrbit V w =>
                    q_v ^ (-(((Finset.univ.filter
                      (fun j : R =>
                        Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                      (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)))))
                  (Finset.mem_univ η₀)]
          _ = q_v ^ (-(1 : ℝ)) *
                q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ))) := by
                congr 1
                have hprod_sum :
                    ∀ S_η : Finset (DwRayOrbit V w),
                      (∏ η ∈ S_η,
                        q_v ^ (-(((Finset.univ.filter
                          (fun j : R =>
                            Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                          (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ))))) =
                      q_v ^ (∑ η ∈ S_η,
                        (-(((Finset.univ.filter
                          (fun j : R =>
                            Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                          (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ))))) := by
                  intro S_η
                  induction S_η using Finset.induction_on with
                  | empty => rw [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero]
                  | @insert η₁ S₀ hη ih =>
                    rw [Finset.prod_insert hη, Finset.sum_insert hη, Real.rpow_add hqv_pos, ih]
                rw [hprod_sum Finset.univ]
                congr 1
                rw [Finset.sum_neg_distrib, neg_inj,
                  ← Finset.sum_fiberwise Finset.univ
                    (fun j : R => Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j)
                    (fun j : R => (k.1 j : ℝ) * (lam j * s.re - (V.dim j : ℝ)))]
                refine Finset.sum_congr rfl fun η _ => ?_
                calc
                  ((Finset.univ.filter
                      (fun j : R =>
                        Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card : ℝ) *
                      (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ))
                      = ∑ _j ∈ Finset.univ.filter
                          (fun j : R =>
                            Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η),
                          (k.1 η.out : ℝ) * (lam η.out * s.re - (V.dim η.out : ℝ)) := by
                        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
                  _ = ∑ j ∈ Finset.univ.filter
                        (fun j : R =>
                          Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η),
                        (k.1 j : ℝ) * (lam j * s.re - (V.dim j : ℝ)) := by
                        refine Finset.sum_congr rfl fun j hj => ?_
                        have hmk :
                            Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η :=
                          (Finset.mem_filter.mp hj).2
                        obtain ⟨d, hd⟩ := Quotient.exact (hmk.trans (Quotient.out_eq η).symm)
                        have hj_eq : V.rayAct d.1 η.out = j := hd
                        rw [← hj_eq, k.2.2 d.1 d.2 η.out, V.dim_gal d.1 η.out,
                          h_pol.2.2.1 d.1 η.out]
      have hexp_out :
          regGoodExp m + ∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ)) ≤
            ∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ)) := by
        have hquarter_sum :
            (∑ i : R, (k.1 i : ℝ) * (1 / (4 * (m i : ℝ)))) +
              (∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ))) ≤
            ∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hmi_pos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm_pos i)
          have hle_q : 1 / (4 * (m i : ℝ)) + regGapEps m / (m i : ℝ) ≤ 1 / (2 * (m i : ℝ)) := by
            have hnum : (1 / 4 : ℝ) + regGapEps m ≤ 1 / 2 := by linarith only [heps_le]
            calc
              1 / (4 * (m i : ℝ)) + regGapEps m / (m i : ℝ)
                  = ((1 / 4 : ℝ) + regGapEps m) / (m i : ℝ) := by ring
              _ ≤ (1 / 2 : ℝ) / (m i : ℝ) := div_le_div_of_nonneg_right hnum hmi_pos.le
              _ = 1 / (2 * (m i : ℝ)) := by ring
          exact hle_q.trans (hs_rays i).2.1
        have hi₀_ge :
            regGoodExp m ≤ ∑ i : R, (k.1 i : ℝ) * (1 / (4 * (m i : ℝ))) := by
          have hsingle := Finset.single_le_sum
            (f := fun i : R => (k.1 i : ℝ) * (1 / (4 * (m i : ℝ))))
            (fun i _ => by positivity) (Finset.mem_univ i₀)
          have hki₀ : (1 : ℝ) ≤ (k.1 i₀ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi₀_nz)
          have hm_le : (m i₀ : ℝ) ≤ (weightProd m : ℝ) := by
            exact_mod_cast Nat.le_of_dvd hM_pos
              (Finset.dvd_prod_of_mem m (Finset.mem_univ i₀))
          have hmi₀_pos : (0 : ℝ) < (m i₀ : ℝ) := Nat.cast_pos.mpr (hm_pos i₀)
          have h1 : regGoodExp m ≤ 1 / (4 * (m i₀ : ℝ)) :=
            (min_le_right _ _).trans
              (one_div_le_one_div_of_le (by positivity) (by linarith only [hm_le]))
          have h2 : 1 / (4 * (m i₀ : ℝ)) ≤ (k.1 i₀ : ℝ) * (1 / (4 * (m i₀ : ℝ))) := by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hki₀ (show (0 : ℝ) ≤ 1 / (4 * (m i₀ : ℝ)) by positivity)
          exact (h1.trans h2).trans hsingle
        linarith only [hquarter_sum, hi₀_ge]
      calc
        ‖shellTerm k‖
            ≤ q_v ^ (-(1 : ℝ)) *
                q_v ^ (-∑ i : R, (k.1 i : ℝ) * (lam i * s.re - (V.dim i : ℝ))) :=
              hshell_gain
        _ ≤ q_v ^ (-(1 : ℝ)) *
              q_v ^ (-(regGoodExp m + ∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (neg_le_neg hexp_out))
                (Real.rpow_nonneg hqv_pos.le _)
        _ = q_v ^ (-(1 + regGoodExp m)) *
              q_v ^ (-∑ i : R, (k.1 i : ℝ) * (regGapEps m / (m i : ℝ))) := by
              rw [neg_add, Real.rpow_add hqv_pos, ← mul_assoc, ← Real.rpow_add hqv_pos]
              congr 2; ring
        _ ≤ q_v ^ (-(1 + regGoodExp m)) * ∏ i : R, (r_geom i) ^ (k.1 i) :=
              mul_le_mul_of_nonneg_left hgeom_eq (Real.rpow_nonneg hqv_pos.le _)

/-- 4-part shell approximation `unitFinFourierFactor = 1 + goodLinearTerm + E_U` at good places `v`
on `a - 2 * regMargin m lam a < s.re`. -/
private lemma exists_good_unitFinFourierFactor_approx {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_bad : vectorBadPlaces F E ≤ S) :
    ∃ C_U : ℝ, 0 < C_U ∧
      ∀ (ξ : DualVectorLattice V) (v : FinPlace F),
        (.fin v : Place F) ∉ S →
        (∀ (θ : BoundaryRayOrbit V)
            (u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v})),
          (Place.fin u.1).dualBall = Metric.closedBall 0 1) →
        (∀ θ : BoundaryRayOrbit V, θ ∉ zeroOrbitSet V ξ.1 →
          ∀ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
            ∃ j₀ : Fin (V.dim θ.out),
              ‖algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                (vectorGroupOrbitEquiv V ξ.1 θ j₀)‖ = 1) →
        ∀ {s : ℂ}, a - 2 * regMargin m lam a < s.re →
          ‖unitFinFourierFactor V lam M_mult S s ξ.1 v -
              (1 + goodLinearTerm V hm_pos hm_gal lam a hM (zeroOrbitSet V ξ.1) v s)‖ ≤
            C_U * (v.asIdeal.absNorm : ℝ) ^ (-(1 + regGoodExp m)) := by
  obtain ⟨_, heps_pos, _, _, _, _, _, _, _⟩ := regMargin_spec V hm_pos hm_gal h_pol hM
  let B_max : ℕ := moermanVectorLogExponent V m M_mult * Module.finrank ℚ E
  let r_geom : R → ℝ := fun i => (2 : ℝ) ^ (-(regGapEps m / (m i : ℝ)))
  have hr0 : ∀ i : R, 0 ≤ r_geom i := fun _ => Real.rpow_nonneg (by norm_num) _
  have hr1 : ∀ i : R, r_geom i < 1 := fun i => by
    have hmi : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm_pos i)
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (div_pos heps_pos hmi))
  let C_geom : ℝ := ∏ i : R, (1 - r_geom i)⁻¹
  have hCgeom_pos : 0 < C_geom :=
    Finset.prod_pos fun i _ => inv_pos.mpr (sub_pos.mpr (hr1 i))
  let C_U : ℝ := (B_max : ℝ) * (Fintype.card R : ℝ) + C_geom
  have hCU_pos : 0 < C_U := by dsimp only [C_U]; positivity
  have hgeom_sum : HasSum (fun f : R → ℕ => ∏ i : R, (r_geom i) ^ (f i)) C_geom :=
    hasSum_fintype_geometric r_geom hr0 hr1
  refine ⟨C_U, hCU_pos, fun ξ v hv_not_S hdual hunit {s} hs => ?_⟩
  have hunr := unramified_of_notMem_S hS_bad hv_not_S
  let J := zeroOrbitSet V ξ.1
  let L_1 : ℂ := goodLinearTerm V hm_pos hm_gal lam a hM J v s
  let w := chosenPlaceAbove F E v
  have hw := chosenPlaceAbove_comap F E v
  let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
  have hqv_pos : 0 < q_v := by
    dsimp only [q_v]
    exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  let DwSub := GoodDwSub V M_mult v
  let shellTerm : DwSub → ℂ := goodShellTerm V lam M_mult ξ v s
  have hunit_unr : unitFinFourierFactor V lam M_mult S s ξ.1 v = ∑' k : DwSub, shellTerm k :=
    unitFinFourierFactor_unramified_eq V hM lam hv_not_S s ξ.1
  obtain ⟨hshell_zero, _, hshell_le_geom⟩ :=
    good_shellTerm_norm_and_geom V hm_pos hm_gal h_pol hM hS_bad ξ v hv_not_S hs
  have hgeom_sub : Summable (fun k : DwSub => ∏ i : R, (r_geom i) ^ (k.1 i)) :=
    hgeom_sum.summable.comp_injective Subtype.val_injective
  have hsum_shell_norm : Summable (fun k : DwSub => ‖shellTerm k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hshell_le_geom hgeom_sub
  let CritJSub := {k : R → ℕ // IsCriticalWeightOneVec m M_mult k ∧
    (∀ i : R, k i ≠ 0 → rayOrbMk V i ∈ J) ∧
    (∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i)}
  let eqvCrit := dwCritVecEquivDegOnePlace V hm_pos hm_gal hM hunr hw J
  let _ : Fintype CritJSub := Fintype.ofEquiv _ eqvCrit.symm
  let embCrit : CritJSub ↪ DwSub :=
    ⟨fun c => ⟨c.1, c.2.1.1, c.2.2.2⟩,
     fun _ _ h => Subtype.ext (congrArg (fun x : DwSub => x.1) h)⟩
  let S_crit_fin : Finset DwSub := Finset.univ.map embCrit
  let k_zero : DwSub := ⟨0, hM.zero_mem, fun _ _ _ => rfl⟩
  have hk0_not_crit : k_zero ∉ S_crit_fin := by
    intro hmem
    obtain ⟨c, _, hc⟩ := Finset.mem_map.mp hmem
    have h0 : c.1 = 0 := congrArg Subtype.val hc
    have hw1 := c.2.1.2
    rw [h0] at hw1
    simp at hw1
  let F_low : Finset DwSub := insert k_zero S_crit_fin
  have hcrit_diff :
      ‖(∑ k ∈ S_crit_fin, shellTerm k) - L_1‖ ≤
        (B_max : ℝ) * (Fintype.card R : ℝ) * q_v ^ (-(1 + regGoodExp m)) :=
    good_crit_shell_diff_bound V hm_pos hm_gal h_pol hM hS_bad ξ v hv_not_S hs
  have htail_pt : ∀ k : DwSub, k ∉ F_low →
      ‖shellTerm k‖ ≤ q_v ^ (-(1 + regGoodExp m)) * ∏ i : R, (r_geom i) ^ (k.1 i) :=
    good_tail_shell_pt_bound V hm_pos hm_gal h_pol hM hS_bad ξ v hv_not_S hdual hunit hs
  have hsplit_tsum :=
    Summable.sum_add_tsum_compl (s := F_low) hsum_shell_norm.of_norm
  have hlow_sum :
      (∑ k ∈ F_low, shellTerm k) = 1 + ∑ k ∈ S_crit_fin, shellTerm k := by
    dsimp only [F_low]
    rw [Finset.sum_insert hk0_not_crit]
    have h0 : shellTerm k_zero = 1 := hshell_zero
    rw [h0]
  let S_compl : Set DwSub := (F_low : Set DwSub)ᶜ
  have halg_EU :
      unitFinFourierFactor V lam M_mult S s ξ.1 v - (1 + L_1) =
        ((∑ k ∈ S_crit_fin, shellTerm k) - L_1) +
          (∑' k : S_compl, shellTerm k.1) := by
    rw [hunit_unr, ← hsplit_tsum, hlow_sum]
    ring
  have htail_le :
      ‖∑' k : S_compl, shellTerm k.1‖ ≤
        C_geom * q_v ^ (-(1 + regGoodExp m)) := by
    have hsub_norm : Summable (fun k : S_compl => ‖shellTerm k.1‖) :=
      hsum_shell_norm.subtype _
    have hsub_geom :
        Summable (fun k : S_compl =>
          q_v ^ (-(1 + regGoodExp m)) * ∏ i : R, (r_geom i) ^ (k.1.1 i)) :=
      (hgeom_sub.subtype _).mul_left _
    have hle1 :
        (∑' k : S_compl, ‖shellTerm k.1‖) ≤
          q_v ^ (-(1 + regGoodExp m)) *
            ∑' k : S_compl, ∏ i : R, (r_geom i) ^ (k.1.1 i) := by
      rw [← tsum_mul_left]
      exact hsub_norm.tsum_le_tsum
        (fun k => htail_pt k.1 k.2) hsub_geom
    have hle2 :
        (∑' k : S_compl, ∏ i : R, (r_geom i) ^ (k.1.1 i)) ≤ C_geom := by
      have hinj : Function.Injective (fun k : S_compl => k.1.1) :=
        fun _ _ h => Subtype.ext (Subtype.ext h)
      rw [← hgeom_sum.tsum_eq]
      exact Summable.tsum_le_tsum_of_inj _ hinj
        (fun _ _ => Finset.prod_nonneg fun i _ => pow_nonneg (hr0 i) _)
        (fun _ => le_rfl) (hgeom_sub.subtype _) hgeom_sum.summable
    calc
      ‖∑' k : S_compl, shellTerm k.1‖
          ≤ ∑' k : S_compl, ‖shellTerm k.1‖ :=
            norm_tsum_le_tsum_norm hsub_norm
      _ ≤ q_v ^ (-(1 + regGoodExp m)) * C_geom :=
            hle1.trans (mul_le_mul_of_nonneg_left hle2 (Real.rpow_nonneg hqv_pos.le _))
      _ = C_geom * q_v ^ (-(1 + regGoodExp m)) := mul_comm _ _
  rw [halg_EU]
  refine (norm_add_le _ _).trans ?_
  calc
    ‖(∑ k ∈ S_crit_fin, shellTerm k) - L_1‖ +
        ‖∑' k : S_compl, shellTerm k.1‖
        ≤ (B_max : ℝ) * (Fintype.card R : ℝ) * q_v ^ (-(1 + regGoodExp m)) +
            C_geom * q_v ^ (-(1 + regGoodExp m)) :=
          add_le_add hcrit_diff htail_le
    _ = C_U * q_v ^ (-(1 + regGoodExp m)) := by dsimp only [C_U]; ring

/-- Uniform 4-part good-place bound
`‖localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s - 1‖ ≤ C_good * q_v ^ (-(1 + regGoodExp m))`
across all `s` with `a - 2 * regMargin m lam a < s.re`, all `ξ ∈ DualVectorLattice V`, and all
places `v ∉ S` where every local different above `v` is trivial and every nonzero orbit block of `ξ`
has a `u`-adic unit coordinate at every `u | v`. -/
private lemma exists_good_localRegVectorEuler_bound {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_bad : vectorBadPlaces F E ≤ S) :
    ∃ C_good : ℝ, 0 < C_good ∧
      ∀ (ξ : DualVectorLattice V) (v : FinPlace F),
        (.fin v : Place F) ∉ S →
        (∀ (θ : BoundaryRayOrbit V)
            (u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v})),
          (Place.fin u.1).dualBall = Metric.closedBall 0 1) →
        (∀ θ : BoundaryRayOrbit V, θ ∉ zeroOrbitSet V ξ.1 →
          ∀ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
            ∃ j₀ : Fin (V.dim θ.out),
              ‖algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                (vectorGroupOrbitEquiv V ξ.1 θ j₀)‖ = 1) →
        ∀ {s : ℂ}, a - 2 * regMargin m lam a < s.re →
          ‖localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s - 1‖ ≤
            C_good * (v.asIdeal.absNorm : ℝ) ^ (-(1 + regGoodExp m)) := by
  obtain ⟨_, _, _, heta_pos, heta_half, _, _, _, _⟩ := regMargin_spec V hm_pos hm_gal h_pol hM
  obtain ⟨C_U, hCU_pos, hU_approx⟩ :=
    exists_good_unitFinFourierFactor_approx V hm_pos hm_gal h_pol hM hS_bad
  let B_max : ℕ := moermanVectorLogExponent V m M_mult * Module.finrank ℚ E
  let C_D : ℝ := ((2 : ℝ) ^ B_max) * ((B_max : ℝ) ^ 2) + (B_max : ℝ)
  let C_good : ℝ :=
    1 + (B_max : ℝ) ^ 2 + (1 + (B_max : ℝ)) * C_U + C_D * (1 + (B_max : ℝ) + C_U)
  have hCD_nn : 0 ≤ C_D := by dsimp only [C_D]; positivity
  have hCgood_pos : 0 < C_good := by dsimp only [C_good]; positivity
  refine ⟨C_good, hCgood_pos, fun ξ v hv_not_S hdual hunit {s} hs => ?_⟩
  let J := zeroOrbitSet V ξ.1
  let L_1 : ℂ := goodLinearTerm V hm_pos hm_gal lam a hM J v s
  let E_D : ℂ := localDenFactor V hm_pos hm_gal lam a hM J v s - (1 - L_1)
  let E_U : ℂ := unitFinFourierFactor V lam M_mult S s ξ.1 v - (1 + L_1)
  let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
  have hqv_ge2 : (2 : ℝ) ≤ q_v := by
    dsimp only [q_v]
    exact_mod_cast Nat.succ_le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hqv_gt1 : (1 : ℝ) < q_v := lt_of_lt_of_le one_lt_two hqv_ge2
  have hqv_pos : 0 < q_v := zero_lt_one.trans hqv_gt1
  have hqv_78_le1 : q_v ^ (-(7 / 8 : ℝ)) ≤ 1 :=
    (Real.rpow_lt_one_of_one_lt_of_neg hqv_gt1 (by norm_num)).le
  have hqv_74_le_eta : q_v ^ (-(7 / 4 : ℝ)) ≤ q_v ^ (-(1 + regGoodExp m)) :=
    Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (by linarith only [heta_half])
  have hL1_le : ‖L_1‖ ≤ (B_max : ℝ) * q_v ^ (-(7 / 8 : ℝ)) :=
    (good_localDenFactor_approx V hm_pos hm_gal h_pol hM J v hs).2.1
  have hED_le : ‖E_D‖ ≤ C_D * q_v ^ (-(1 + regGoodExp m)) :=
    (good_localDenFactor_approx V hm_pos hm_gal h_pol hM J v hs).2.2
  have hEU_le : ‖E_U‖ ≤ C_U * q_v ^ (-(1 + regGoodExp m)) :=
    hU_approx ξ v hv_not_S hdual hunit hs
  have hprod_alg :
      localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s - 1 =
        -(L_1 ^ 2) + (1 - L_1) * E_U + E_D * (1 + L_1 + E_U) := by
    unfold localRegVectorEuler
    have hD : localDenFactor V hm_pos hm_gal lam a hM J v s = 1 - L_1 + E_D := by
      dsimp only [E_D]; ring
    have hU : unitFinFourierFactor V lam M_mult S s ξ.1 v = 1 + L_1 + E_U := by
      dsimp only [E_U]; ring
    dsimp only [J] at hD
    rw [hD, hU]
    ring
  rw [hprod_alg]
  have hL1_le_B : ‖L_1‖ ≤ (B_max : ℝ) := by
    calc
      ‖L_1‖ ≤ (B_max : ℝ) * q_v ^ (-(7 / 8 : ℝ)) := hL1_le
      _ ≤ (B_max : ℝ) * 1 := mul_le_mul_of_nonneg_left hqv_78_le1 (Nat.cast_nonneg _)
      _ = (B_max : ℝ) := mul_one _
  have hL1_sq : ‖-(L_1 ^ 2)‖ ≤ ((B_max : ℝ) ^ 2) * q_v ^ (-(1 + regGoodExp m)) := by
    rw [norm_neg, norm_pow]
    have h1 : ‖L_1‖ ^ 2 ≤ ((B_max : ℝ) ^ 2) * (q_v ^ (-(7 / 8 : ℝ))) ^ 2 := by
      calc
        ‖L_1‖ ^ 2 ≤ ((B_max : ℝ) * q_v ^ (-(7 / 8 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hL1_le 2
        _ = ((B_max : ℝ) ^ 2) * (q_v ^ (-(7 / 8 : ℝ))) ^ 2 := mul_pow _ _ 2
    have hsq : (q_v ^ (-(7 / 8 : ℝ))) ^ 2 = q_v ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqv_pos.le]; norm_num
    rw [hsq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hqv_74_le_eta (sq_nonneg _))
  have hEU_le_CU : ‖E_U‖ ≤ C_U := by
    have hqv_eta_le1 : q_v ^ (-(1 + regGoodExp m)) ≤ 1 :=
      (Real.rpow_lt_one_of_one_lt_of_neg hqv_gt1 (by linarith only [heta_pos])).le
    calc
      ‖E_U‖ ≤ C_U * q_v ^ (-(1 + regGoodExp m)) := hEU_le
      _ ≤ C_U * 1 := mul_le_mul_of_nonneg_left hqv_eta_le1 hCU_pos.le
      _ = C_U := mul_one _
  have hB_nn : (0 : ℝ) ≤ (B_max : ℝ) := Nat.cast_nonneg _
  have hq_nn : 0 ≤ q_v ^ (-(1 + regGoodExp m)) := Real.rpow_nonneg hqv_pos.le _
  have hterm2 :
      ‖(1 - L_1) * E_U‖ ≤ (1 + (B_max : ℝ)) * C_U * q_v ^ (-(1 + regGoodExp m)) := by
    rw [norm_mul]
    have h1L : ‖1 - L_1‖ ≤ 1 + (B_max : ℝ) := by
      have h := norm_sub_le (1 : ℂ) L_1
      rw [norm_one] at h
      linarith only [h, hL1_le_B]
    calc
      ‖1 - L_1‖ * ‖E_U‖ ≤ (1 + (B_max : ℝ)) * (C_U * q_v ^ (-(1 + regGoodExp m))) :=
        mul_le_mul h1L hEU_le (norm_nonneg _) (by linarith only [hB_nn])
      _ = (1 + (B_max : ℝ)) * C_U * q_v ^ (-(1 + regGoodExp m)) := by ring
  have hterm3 :
      ‖E_D * (1 + L_1 + E_U)‖ ≤
        C_D * (1 + (B_max : ℝ) + C_U) * q_v ^ (-(1 + regGoodExp m)) := by
    rw [norm_mul]
    have h1LU : ‖1 + L_1 + E_U‖ ≤ 1 + (B_max : ℝ) + C_U := by
      have h1 := norm_add_le (1 + L_1) E_U
      have h2 := norm_add_le (1 : ℂ) L_1
      rw [norm_one] at h2
      linarith only [h1, h2, hL1_le_B, hEU_le_CU]
    calc
      ‖E_D‖ * ‖1 + L_1 + E_U‖
          ≤ (C_D * q_v ^ (-(1 + regGoodExp m))) * (1 + (B_max : ℝ) + C_U) :=
            mul_le_mul hED_le h1LU (norm_nonneg _) (mul_nonneg hCD_nn hq_nn)
      _ = C_D * (1 + (B_max : ℝ) + C_U) * q_v ^ (-(1 + regGoodExp m)) := by ring
  have htri1 := norm_add_le (-(L_1 ^ 2) + (1 - L_1) * E_U) (E_D * (1 + L_1 + E_U))
  have htri2 := norm_add_le (-(L_1 ^ 2)) ((1 - L_1) * E_U)
  dsimp only [C_good]
  nlinarith only [htri1, htri2, hL1_sq, hterm2, hterm3, hq_nn]


/-! ### Sub-block 5E: Global Regularized Euler Product, Tamagawa Positivity, and Normalized Zeta Continuation -/

/-- Dynamic product-formula bad-place set `B_dyn ξ : Finset (FinPlace F)` outside which every
nonzero orbit block `θ ∉ zeroOrbitSet V ξ.1` has a `u`-adic unit coordinate at every place `u | v`,
with `(2 : ℝ) ^ (B_dyn ξ).card` bounded polynomially in `1 + archVectorNorm V ξ.1`. -/
private lemma exists_dynamic_bad_places_bound {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    ∃ (C_dyn : ℝ) (D_tot : ℕ), 0 < C_dyn ∧
      ∀ ξ : DualVectorLattice V,
        ∃ B_dyn : Finset (FinPlace F),
          (∀ v : FinPlace F, v ∉ B_dyn →
            ∀ θ : BoundaryRayOrbit V, θ ∉ zeroOrbitSet V ξ.1 →
              ∀ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
                ∃ j₀ : Fin (V.dim θ.out),
                  ‖algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                    (vectorGroupOrbitEquiv V ξ.1 θ j₀)‖ = 1) ∧
          (2 : ℝ) ^ B_dyn.card ≤ C_dyn * (1 + archVectorNorm V ξ.1) ^ D_tot := by
  obtain ⟨D₀, hD₀_pos, hD₀_int⟩ := exists_dualVectorLattice_denom V
  let D_tot : ℕ :=
    ∑ θ : BoundaryRayOrbit V,
      ∑ w : NumberField.InfinitePlace (rayOrbitField V θ.out), w.mult
  let C_dyn : ℝ := ((D₀ : ℝ) ^ 2) ^ D_tot
  have hD₀_ge1 : (1 : ℝ) ≤ (D₀ : ℝ) := Nat.one_le_cast.mpr hD₀_pos
  have hCdyn_pos : 0 < C_dyn := by
    dsimp only [C_dyn]
    exact pow_pos (pow_pos (lt_of_lt_of_le zero_lt_one hD₀_ge1) 2) D_tot
  refine ⟨C_dyn, D_tot, hCdyn_pos, fun ξ => ?_⟩
  let M_ξ : ℝ := 1 + archVectorNorm V ξ.1
  have harch_nn : 0 ≤ archVectorNorm V ξ.1 := by
    unfold archVectorNorm
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM_ge1 : 1 ≤ M_ξ := by dsimp only [M_ξ]; linarith only [harch_nn]
  have hM_pos : 0 < M_ξ := lt_of_lt_of_le zero_lt_one hM_ge1
  have hbase_ge1 : 1 ≤ (D₀ : ℝ) ^ 2 * M_ξ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD₀_ge1) hM_ge1
  have hex_θ : ∀ θ : BoundaryRayOrbit V,
      ∃ B_θ : Finset (FinPlace F),
        (∀ v : FinPlace F, v ∉ B_θ → θ ∉ zeroOrbitSet V ξ.1 →
          ∀ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
            ∃ j₀ : Fin (V.dim θ.out),
              ‖algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
                (vectorGroupOrbitEquiv V ξ.1 θ j₀)‖ = 1) ∧
        (2 : ℝ) ^ B_θ.card ≤
          ((D₀ : ℝ) ^ 2 * M_ξ) ^
            (∑ w : NumberField.InfinitePlace (rayOrbitField V θ.out), w.mult) := by
    intro θ
    by_cases hθ : θ ∈ zeroOrbitSet V ξ.1
    · refine ⟨∅, fun _ _ hnot => (hnot hθ).elim, ?_⟩
      rw [Finset.card_empty, pow_zero]
      exact one_le_pow₀ hbase_ge1
    · have hnez : vectorGroupOrbitEquiv V ξ.1 θ ≠ 0 := by
        intro h0
        exact hθ ((mem_zeroOrbitSet_iff V ξ.1 θ).mpr h0)
      have hex_j : ∃ j₀ : Fin (V.dim θ.out), vectorGroupOrbitEquiv V ξ.1 θ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hnez (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex_j
      obtain ⟨T_θ, hT_unit, hT_card⟩ := card_finPlace_drop_le_arch hD₀_pos hj₀
        (hD₀_int ξ.1 ξ.2 θ j₀) hM_ge1
        (fun w => (norm_coord_le_archVectorNorm V ξ.1 θ w j₀).trans
          (le_add_of_nonneg_left zero_le_one))
      let B_θ : Finset (FinPlace F) :=
        T_θ.image (FinPlace.comap (algebraMap F (rayOrbitField V θ.out)))
      refine ⟨B_θ, fun v hv_not _ u => ⟨j₀, hT_unit u.1 fun hu_in => hv_not ?_⟩, ?_⟩
      · have hcomap : u.1.comap (algebraMap F (rayOrbitField V θ.out)) = v := by
          simpa using mem_overPlaces.mp u.2
        exact hcomap ▸ Finset.mem_image_of_mem _ hu_in
      · exact (pow_le_pow_right₀ (by norm_num) Finset.card_image_le).trans hT_card
  choose B_θ hB_unit hB_card using hex_θ
  let B_dyn : Finset (FinPlace F) := Finset.univ.biUnion B_θ
  refine ⟨B_dyn, fun v hv_not θ hθ u => hB_unit θ v ?_ hθ u, ?_⟩
  · intro hv_in
    exact hv_not (Finset.mem_biUnion.mpr ⟨θ, Finset.mem_univ θ, hv_in⟩)
  · have hcard_le : B_dyn.card ≤ ∑ θ : BoundaryRayOrbit V, (B_θ θ).card :=
      Finset.card_biUnion_le
    have hpow_sum :
        ∀ S_θ : Finset (BoundaryRayOrbit V),
          (2 : ℝ) ^ (∑ θ ∈ S_θ, (B_θ θ).card) =
            ∏ θ ∈ S_θ, (2 : ℝ) ^ (B_θ θ).card := by
      intro S_θ
      induction S_θ using Finset.induction_on with
      | empty => simp
      | @insert θ₀ S₀ hθ ih => rw [Finset.sum_insert hθ, pow_add, Finset.prod_insert hθ, ih]
    have hpow_base_sum :
        ∀ S_θ : Finset (BoundaryRayOrbit V),
          (∏ θ ∈ S_θ,
            ((D₀ : ℝ) ^ 2 * M_ξ) ^
              (∑ w : NumberField.InfinitePlace (rayOrbitField V θ.out), w.mult)) =
          ((D₀ : ℝ) ^ 2 * M_ξ) ^
            (∑ θ ∈ S_θ,
              ∑ w : NumberField.InfinitePlace (rayOrbitField V θ.out), w.mult) := by
      intro S_θ
      induction S_θ using Finset.induction_on with
      | empty => simp
      | @insert θ₀ S₀ hθ ih => rw [Finset.prod_insert hθ, Finset.sum_insert hθ, pow_add, ih]
    calc
      (2 : ℝ) ^ B_dyn.card
          ≤ (2 : ℝ) ^ (∑ θ : BoundaryRayOrbit V, (B_θ θ).card) :=
            pow_le_pow_right₀ (by norm_num) hcard_le
      _ = ∏ θ : BoundaryRayOrbit V, (2 : ℝ) ^ (B_θ θ).card := hpow_sum Finset.univ
      _ ≤ ∏ θ : BoundaryRayOrbit V,
            ((D₀ : ℝ) ^ 2 * M_ξ) ^
              (∑ w : NumberField.InfinitePlace (rayOrbitField V θ.out), w.mult) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun θ _ => hB_card θ
      _ = ((D₀ : ℝ) ^ 2 * M_ξ) ^ D_tot := hpow_base_sum Finset.univ
      _ = C_dyn * (1 + archVectorNorm V ξ.1) ^ D_tot := by
            dsimp only [C_dyn, M_ξ]
            rw [mul_pow]

/-- Worst-case single-place bound and holomorphicity of `localRegVectorEuler` on the open half-plane
`{s : ℂ | a - 2 * regMargin m lam a < s.re}` across all places `v` (including ramified/bad places). -/
private lemma exists_localRegVectorEuler_diff_and_worst_bound {F E R : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (S : Set (Place F)) :
    ∃ k_bad : ℕ,
      (∀ (ξ : DualVectorLattice V) (v : FinPlace F),
        DifferentiableOn ℂ (localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v)
          {s : ℂ | a - 2 * regMargin m lam a < s.re}) ∧
      (∀ (ξ : DualVectorLattice V) (v : FinPlace F) {s : ℂ},
        a - 2 * regMargin m lam a < s.re →
        ‖localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s‖ ≤ (2 : ℝ) ^ k_bad) := by
  obtain ⟨hM_pos, _, _, _, _, _, _, _, hspec⟩ := regMargin_spec V hm_pos hm_gal h_pol hM
  let δ₀ : ℝ := 1 / (4 * (weightProd m : ℝ))
  have hwm_pos : (0 : ℝ) < (weightProd m : ℝ) := Nat.cast_pos.mpr hM_pos
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  let B_max : ℕ := moermanVectorLogExponent V m M_mult * Module.finrank ℚ E
  let M_raw : ℝ :=
    ((2 : ℝ) ^ B_max) *
      (((1 - (2 : ℝ) ^ (-δ₀))⁻¹) ^
        (∑ θ : BoundaryRayOrbit V, Module.finrank ℚ (rayOrbitField V θ.out)))
  let k_bad : ℕ := Nat.ceil M_raw + 1
  have hU_sub :
      {s : ℂ | a - 2 * regMargin m lam a < s.re} ⊆
        {s : ℂ | ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) + δ₀ < lam θ.out * s.re} := by
    intro s hs θ
    have hray := ((hspec hs).2.1 θ.out).2.2
    have hlt : δ₀ < 1 / (2 * (weightProd m : ℝ)) := by
      dsimp only [δ₀]
      have h1 : (4 : ℝ) * (weightProd m : ℝ) > 2 * (weightProd m : ℝ) := by
        linarith only [hwm_pos]
      exact one_div_lt_one_div_of_lt (by positivity) h1
    linarith only [hray, hlt]
  refine ⟨k_bad, fun ξ v => ?_, fun ξ v {s} hs => ?_⟩
  · unfold localRegVectorEuler
    exact (differentiable_localDenFactor V hm_pos hm_gal lam a hM
      (zeroOrbitSet V ξ.1) v).differentiableOn.mul
      ((differentiableOn_unitFinFourierFactor V lam M_mult S hδ₀_pos ξ.1 v).mono hU_sub)
  · unfold localRegVectorEuler
    rw [norm_mul]
    have hs_orbs := (hspec hs).2.2
    let Idx_J := Σ O : ↥(critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)),
      ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v})
    let z_den : Idx_J → ℂ := fun idx =>
      (idx.2.1.asIdeal.absNorm : ℂ) ^ (-orbitShiftedArg V hm_gal lam a hM idx.1.1 s)
    have hcard_Idx : Fintype.card Idx_J ≤ B_max := by
      dsimp only [Idx_J, B_max]
      rw [Fintype.card_sigma]
      have h1 :
          (∑ O : ↥(critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)),
            Fintype.card ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v})) ≤
          ∑ _O : ↥(critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)),
            Module.finrank ℚ E := by
        refine Finset.sum_le_sum fun O _ => ?_
        rw [Fintype.card_coe]
        have hc := card_overPlaces_le (algebraMap F (vecOrbitField V O.1.out.1)) {v}
        rw [Finset.card_singleton, one_mul] at hc
        have hdvd : Module.finrank ℚ (vecOrbitField V O.1.out.1) ≤ Module.finrank ℚ E := by
          rw [← Module.finrank_mul_finrank ℚ (vecOrbitField V O.1.out.1) E]
          exact Nat.le_mul_of_pos_right _ Module.finrank_pos
        exact hc.trans hdvd
      calc
        (∑ O : ↥(critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)),
            Fintype.card ↥(overPlaces (algebraMap F (vecOrbitField V O.1.out.1)) {v}))
            ≤ (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)).card *
                Module.finrank ℚ E := by
              simpa [Finset.sum_const, nsmul_eq_mul] using h1
        _ ≤ moermanVectorLogExponent V m M_mult * Module.finrank ℚ E :=
              Nat.mul_le_mul_right _ (card_critOrbitsIn_le V hm_pos hm_gal hM _)
    have hden_prod :
        localDenFactor V hm_pos hm_gal lam a hM (zeroOrbitSet V ξ.1) v s =
          ∏ idx : Idx_J, (1 - z_den idx) := by
      unfold localDenFactor SphericalGrossenchar.eulerDen
      simp_rw [SphericalGrossenchar.euler_one, one_mul]
      rw [← (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)).prod_attach]
      exact (Fintype.prod_sigma (f := fun idx : Idx_J => 1 - z_den idx)).symm
    have hz_le1 : ∀ idx ∈ (Finset.univ : Finset Idx_J), ‖z_den idx‖ ≤ 1 := by
      intro idx _
      dsimp only [z_den]
      have hqu_gt1 : (1 : ℝ) < (idx.2.1.asIdeal.absNorm : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm idx.2.1
      have hqu_pos : (0 : ℝ) < (idx.2.1.asIdeal.absNorm : ℝ) := zero_lt_one.trans hqu_gt1
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqu_pos, Complex.neg_re]
      have hre_ge := hs_orbs idx.1.1
      exact Real.rpow_le_one_of_one_le_of_nonpos hqu_gt1.le (by linarith only [hre_ge])
    have hden_le :
        ‖localDenFactor V hm_pos hm_gal lam a hM (zeroOrbitSet V ξ.1) v s‖ ≤ (2 : ℝ) ^ B_max := by
      rw [hden_prod]
      have h1 := norm_finset_prod_one_sub_le (Finset.univ : Finset Idx_J) z_den hz_le1
      rw [Finset.card_univ] at h1
      exact h1.trans (pow_le_pow_right₀ (by norm_num) hcard_Idx)
    have hunit_le :
        ‖unitFinFourierFactor V lam M_mult S s ξ.1 v‖ ≤
          (((1 - (2 : ℝ) ^ (-δ₀))⁻¹) ^
            (∑ θ : BoundaryRayOrbit V, Module.finrank ℚ (rayOrbitField V θ.out))) :=
      norm_unitFinFourierFactor_le V lam M_mult S hδ₀_pos
        (fun θ => (hU_sub hs θ).le) ξ.1 v
    have hprod_le_raw :
        ‖localDenFactor V hm_pos hm_gal lam a hM (zeroOrbitSet V ξ.1) v s‖ *
          ‖unitFinFourierFactor V lam M_mult S s ξ.1 v‖ ≤ M_raw :=
      mul_le_mul hden_le hunit_le (norm_nonneg _) (pow_nonneg (by norm_num) _)
    have hraw_le_k : M_raw ≤ (k_bad : ℝ) := by
      dsimp only [k_bad]
      push_cast
      linarith only [Nat.le_ceil M_raw]
    have hk_le_pow : (k_bad : ℝ) ≤ (2 : ℝ) ^ k_bad := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k_bad)).le
    exact (hprod_le_raw.trans hraw_le_k).trans hk_le_pow

/-- Global holomorphicity, polynomial-in-`archVectorNorm` vertical bound, and right-half-plane
Euler factorization of `globalRegVectorEuler` on `{s : ℂ | a - 2 * regMargin m lam a < s.re}`. -/
private lemma exists_globalRegVectorEuler_holomorphic_and_poly_bound
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S) :
    ∃ (M_euler : ℝ) (N_euler : ℕ), 0 < M_euler ∧
      (∀ ξ : DualVectorLattice V,
        DifferentiableOn ℂ (globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ)
          {s : ℂ | a - 2 * regMargin m lam a < s.re}) ∧
      (∀ (ξ : DualVectorLattice V) {s : ℂ},
        a - 2 * regMargin m lam a < s.re →
        HasProd (fun v : FinPlace F => localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s)
          (globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s) ∧
        ‖globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s‖ ≤
          M_euler * (1 + archVectorNorm V ξ.1) ^ N_euler) ∧
      (∀ (ξ : DualVectorLattice V) {s : ℂ}, a < s.re →
        (∏' v : FinPlace F, unitFinFourierFactor V lam M_mult S s ξ.1 v) =
          globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s *
            ∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
              (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L
                (orbitShiftedArg V hm_gal lam a hM O s)) := by
  obtain ⟨_, _, _, heta_pos, _, _, hmargin_pos, _, _⟩ := regMargin_spec V hm_pos hm_gal h_pol hM
  obtain ⟨C_good, hCgood_pos, hgood⟩ :=
    exists_good_localRegVectorEuler_bound V hm_pos hm_gal h_pol hM hS_bad
  obtain ⟨C_dyn, D_tot, hCdyn_pos, hdyn⟩ := exists_dynamic_bad_places_bound V
  obtain ⟨k_bad, hdiff_loc, hworst⟩ :=
    exists_localRegVectorEuler_diff_and_worst_bound V hm_pos hm_gal h_pol hM S
  let U_reg : Set ℂ := {s : ℂ | a - 2 * regMargin m lam a < s.re}
  have hU_open : IsOpen U_reg := isOpen_lt continuous_const Complex.continuous_re
  let u_maj (v : FinPlace F) : ℝ :=
    C_good * (v.asIdeal.absNorm : ℝ) ^ (-(1 + regGoodExp m))
  have hu_nn : ∀ v : FinPlace F, 0 ≤ u_maj v := fun v => by
    have hqv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
    exact mul_nonneg hCgood_pos.le (Real.rpow_nonneg hqv_pos.le _)
  have hu_sum : Summable u_maj :=
    (FinPlace.summable_absNorm F (by linarith only [heta_pos] : (1 : ℝ) < 1 + regGoodExp m)).mul_left
      C_good
  have hSfin_set : {v : FinPlace F | Place.fin v ∈ S}.Finite :=
    hS_fin.preimage (Function.Injective.injOn (fun _ _ h => Place.fin.inj h))
  let D_dual : ∀ θ : BoundaryRayOrbit V, Finset (FinPlace (rayOrbitField V θ.out)) := fun θ =>
    (eventually_cofinite.mp (Place.eventually_dualBall (K := rayOrbitField V θ.out))).toFinset
  let B_static : Finset (FinPlace F) :=
    hSfin_set.toFinset ∪
      Finset.univ.biUnion (fun θ : BoundaryRayOrbit V =>
        (D_dual θ).image (FinPlace.comap (algebraMap F (rayOrbitField V θ.out))))
  have hstatic_prop : ∀ v : FinPlace F, v ∉ B_static →
      (.fin v : Place F) ∉ S ∧
      (∀ (θ : BoundaryRayOrbit V)
          (u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v})),
        (Place.fin u.1).dualBall = Metric.closedBall 0 1) := by
    intro v hv_not
    refine ⟨fun hvS => hv_not (Finset.mem_union_left _ (hSfin_set.mem_toFinset.mpr hvS)),
      fun θ u => ?_⟩
    by_contra hdb
    apply hv_not
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨θ, Finset.mem_univ θ, ?_⟩
    have hu_in : u.1 ∈ D_dual θ := by
      dsimp only [D_dual]
      rw [Set.Finite.mem_toFinset]
      exact hdb
    have hcomap : u.1.comap (algebraMap F (rayOrbitField V θ.out)) = v := by
      simpa using mem_overPlaces.mp u.2
    exact hcomap ▸ Finset.mem_image_of_mem _ hu_in
  let N_euler : ℕ := D_tot * k_bad
  let M_euler : ℝ :=
    (((2 : ℝ) ^ k_bad) ^ B_static.card) * (C_dyn ^ k_bad) * Real.exp (∑' v : FinPlace F, u_maj v)
  have hMeuler_pos : 0 < M_euler := by
    dsimp only [M_euler]
    exact mul_pos (mul_pos (pow_pos (pow_pos (by norm_num) _) _) (pow_pos hCdyn_pos _))
      (Real.exp_pos _)
  have hhasProd_unif : ∀ ξ : DualVectorLattice V,
      HasProdLocallyUniformlyOn
        (fun v s => localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s)
        (globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ) U_reg := by
    intro ξ
    obtain ⟨B_dyn, hBdyn_unit, _⟩ := hdyn ξ
    let B_exc : Finset (FinPlace F) := B_static ∪ B_dyn
    have hcof_exc : ∀ᶠ v : FinPlace F in cofinite, v ∉ B_exc := by
      rw [eventually_cofinite]
      exact B_exc.finite_toSet.subset fun v hv => not_not.mp hv
    let f_v (v : FinPlace F) (s : ℂ) : ℂ :=
      localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s - 1
    have h1 := Summable.hasProdLocallyUniformlyOn_one_add (K := U_reg) (f := f_v)
      hU_open hu_sum
      (by
        filter_upwards [hcof_exc] with v hv_not s hs
        have hv_stat : v ∉ B_static := fun h => hv_not (Finset.mem_union_left _ h)
        have hv_dyn : v ∉ B_dyn := fun h => hv_not (Finset.mem_union_right _ h)
        obtain ⟨hv_not_S, hdual⟩ := hstatic_prop v hv_stat
        exact hgood ξ v hv_not_S hdual (hBdyn_unit v hv_dyn) hs)
      (fun v => ((hdiff_loc ξ v).sub (differentiableOn_const 1)).continuousOn)
    have hadd : (fun v s => 1 + f_v v s) =
        fun v s => localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s := by
      funext v s; dsimp only [f_v]; ring
    have htprod : (fun s => ∏' v : FinPlace F, (1 + f_v v s)) =
        globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ := by
      funext s; unfold globalRegVectorEuler; congr 1; funext v
      exact congrFun (congrFun hadd v) s
    rwa [hadd, htprod] at h1
  refine ⟨M_euler, N_euler, hMeuler_pos, fun ξ => ?_, fun ξ {s} hs => ?_, fun ξ {s} hs => ?_⟩
  · have htend := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (hhasProd_unif ξ)
    refine htend.differentiableOn (Eventually.of_forall fun T => ?_) hU_open
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_finsetProd fun v _ => ?_
    exact (hdiff_loc ξ v).differentiableAt (hU_open.mem_nhds hs)
  · have hhp : HasProd (fun v : FinPlace F => localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s)
        (globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s) :=
      (hhasProd_unif ξ).hasProd hs
    refine ⟨hhp, ?_⟩
    obtain ⟨B_dyn, hBdyn_unit, hBdyn_card⟩ := hdyn ξ
    let B_exc : Finset (FinPlace F) := B_static ∪ B_dyn
    have hfin_le : ∀ T : Finset (FinPlace F),
        ‖∏ v ∈ T, localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s‖ ≤
          M_euler * (1 + archVectorNorm V ξ.1) ^ N_euler := by
      intro T
      rw [norm_prod, ← Finset.prod_filter_mul_prod_filter_not T (· ∈ B_exc)]
      have hbad_part :
          (∏ v ∈ T.filter (· ∈ B_exc),
            ‖localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s‖) ≤
          (((2 : ℝ) ^ k_bad) ^ B_static.card) * (C_dyn ^ k_bad) *
            (1 + archVectorNorm V ξ.1) ^ N_euler := by
        have hcard_exc : (T.filter (· ∈ B_exc)).card ≤ B_static.card + B_dyn.card := by
          have hsub : T.filter (· ∈ B_exc) ⊆ B_exc :=
            fun v hv => (Finset.mem_filter.mp hv).2
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le B_static B_dyn)
        have hdyn_pow :
            (((2 : ℝ) ^ B_dyn.card) ^ k_bad) ≤
              (C_dyn ^ k_bad) * (1 + archVectorNorm V ξ.1) ^ N_euler := by
          have h1 :
              (((2 : ℝ) ^ B_dyn.card) ^ k_bad) ≤
                (C_dyn * (1 + archVectorNorm V ξ.1) ^ D_tot) ^ k_bad :=
            pow_le_pow_left₀ (by positivity) hBdyn_card k_bad
          have h2 : (C_dyn * (1 + archVectorNorm V ξ.1) ^ D_tot) ^ k_bad =
              (C_dyn ^ k_bad) * (1 + archVectorNorm V ξ.1) ^ N_euler := by
            dsimp only [N_euler]
            rw [mul_pow, ← pow_mul]
          exact h1.trans_eq h2
        calc
          (∏ v ∈ T.filter (· ∈ B_exc),
              ‖localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s‖)
              ≤ ∏ _v ∈ T.filter (· ∈ B_exc), ((2 : ℝ) ^ k_bad) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hworst ξ v hs
          _ = ((2 : ℝ) ^ k_bad) ^ (T.filter (· ∈ B_exc)).card := Finset.prod_const _
          _ ≤ ((2 : ℝ) ^ k_bad) ^ (B_static.card + B_dyn.card) :=
                pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hcard_exc
          _ = (((2 : ℝ) ^ k_bad) ^ B_static.card) * (((2 : ℝ) ^ B_dyn.card) ^ k_bad) := by
                rw [pow_add]
                congr 1
                rw [← pow_mul, mul_comm k_bad B_dyn.card, pow_mul]
          _ ≤ (((2 : ℝ) ^ k_bad) ^ B_static.card) *
                ((C_dyn ^ k_bad) * (1 + archVectorNorm V ξ.1) ^ N_euler) :=
                mul_le_mul_of_nonneg_left hdyn_pow (by positivity)
          _ = (((2 : ℝ) ^ k_bad) ^ B_static.card) * (C_dyn ^ k_bad) *
                (1 + archVectorNorm V ξ.1) ^ N_euler := by ring
      have hgood_part :
          (∏ v ∈ T.filter (· ∉ B_exc),
            ‖localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s‖) ≤
          Real.exp (∑' v : FinPlace F, u_maj v) := by
        have hpt : ∀ v ∈ T.filter (· ∉ B_exc),
            ‖localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s‖ ≤ Real.exp (u_maj v) := by
          intro v hv
          have hv_not : v ∉ B_exc := (Finset.mem_filter.mp hv).2
          have hv_stat : v ∉ B_static := fun h => hv_not (Finset.mem_union_left _ h)
          have hv_dyn : v ∉ B_dyn := fun h => hv_not (Finset.mem_union_right _ h)
          obtain ⟨hv_not_S, hdual⟩ := hstatic_prop v hv_stat
          have hsub1 := hgood ξ v hv_not_S hdual (hBdyn_unit v hv_dyn) hs
          have htri := norm_add_le (1 : ℂ)
            (localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s - 1)
          rw [add_sub_cancel, norm_one] at htri
          exact (htri.trans (add_le_add le_rfl hsub1)).trans
            (by linarith only [Real.add_one_le_exp (u_maj v)])
        calc
          (∏ v ∈ T.filter (· ∉ B_exc),
              ‖localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s‖)
              ≤ ∏ v ∈ T.filter (· ∉ B_exc), Real.exp (u_maj v) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hpt
          _ = Real.exp (∑ v ∈ T.filter (· ∉ B_exc), u_maj v) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (∑' v : FinPlace F, u_maj v) :=
                Real.exp_le_exp.mpr
                  (hu_sum.sum_le_tsum (T.filter (· ∉ B_exc)) fun v _ => hu_nn v)
      calc
        (∏ v ∈ T.filter (· ∈ B_exc),
            ‖localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s‖) *
          (∏ v ∈ T.filter (· ∉ B_exc),
            ‖localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s‖)
            ≤ ((((2 : ℝ) ^ k_bad) ^ B_static.card) * (C_dyn ^ k_bad) *
                (1 + archVectorNorm V ξ.1) ^ N_euler) *
              Real.exp (∑' v : FinPlace F, u_maj v) :=
              mul_le_mul hbad_part hgood_part
                (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                (mul_nonneg (by positivity)
                  (pow_nonneg (by
                    have : 0 ≤ archVectorNorm V ξ.1 := by
                      unfold archVectorNorm
                      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                        Finset.sum_nonneg fun _ _ => norm_nonneg _
                    linarith only [this]) _))
        _ = M_euler * (1 + archVectorNorm V ξ.1) ^ N_euler := by
              dsimp only [M_euler]; ring
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hhp)
      (Eventually.of_forall hfin_le)
  · have hs_U : s ∈ U_reg := by
      change a - 2 * regMargin m lam a < s.re
      linarith only [hs, hmargin_pos]
    have hhp_reg : HasProd
        (fun v : FinPlace F => localRegVectorEuler V hm_pos hm_gal lam a hM S ξ v s)
        (globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s) :=
      (hhasProd_unif ξ).hasProd hs_U
    have hhp_inv :=
      hasProd_inv_localDenFactor_of_gt V hm_pos hm_gal h_pol.2.1 a hM
        (zeroOrbitSet V ξ.1) hs
    have hhp_unit : HasProd
        (fun v : FinPlace F => unitFinFourierFactor V lam M_mult S s ξ.1 v)
        (globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s *
          ∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
            (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L
              (orbitShiftedArg V hm_gal lam a hM O s)) := by
      refine (hhp_reg.mul hhp_inv).congr fun T => Finset.prod_congr rfl fun v _ => ?_
      have hne := localDenFactor_ne_zero_of_gt V hm_pos hm_gal h_pol.2.1 a hM
        (zeroOrbitSet V ξ.1) v hs
      change (localDenFactor V hm_pos hm_gal lam a hM (zeroOrbitSet V ξ.1) v s *
          unitFinFourierFactor V lam M_mult S s ξ.1 v) *
          (localDenFactor V hm_pos hm_gal lam a hM (zeroOrbitSet V ξ.1) v s)⁻¹ =
        unitFinFourierFactor V lam M_mult S s ξ.1 v
      rw [mul_comm (localDenFactor V hm_pos hm_gal lam a hM (zeroOrbitSet V ξ.1) v s) _,
        mul_assoc, mul_inv_cancel₀ hne, mul_one]
    exact hhp_unit.tprod_eq

/-- Strict positivity of Moerman's §8 Tamagawa measure `moermanTamagawaConstant > 0` and leading
constant `moermanVectorLeadingConstant > 0`, together with the exact critical Euler evaluation
`globalRegVectorEuler ... 0 (a : ℂ) = ∏' v, finTamagawaLocalFactor V hm_gal hM S v`. -/
private lemma moermanTamagawaConstant_pos_and_euler_eval
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S) :
    globalRegVectorEuler V hm_pos hm_gal lam a hM S 0 (a : ℂ) =
      ((∏' v : FinPlace F, finTamagawaLocalFactor V hm_gal hM S v : ℝ) : ℂ) ∧
    0 < moermanTamagawaConstant V hm_gal hM S ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S := by
  obtain ⟨_, _, _, heta_pos, _, _, hmargin_pos, _, _⟩ := regMargin_spec V hm_pos hm_gal h_pol hM
  obtain ⟨C_good, hCgood_pos, hgood⟩ :=
    exists_good_localRegVectorEuler_bound V hm_pos hm_gal h_pol hM hS_bad
  have ha_in : a - 2 * regMargin m lam a < (a : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith only [hmargin_pos]
  let u_maj (v : FinPlace F) : ℝ :=
    C_good * (v.asIdeal.absNorm : ℝ) ^ (-(1 + regGoodExp m))
  have hu_sum : Summable u_maj :=
    (FinPlace.summable_absNorm F (by linarith only [heta_pos] : (1 : ℝ) < 1 + regGoodExp m)).mul_left
      C_good
  have hSfin_set : {v : FinPlace F | Place.fin v ∈ S}.Finite :=
    hS_fin.preimage (Function.Injective.injOn (fun _ _ h => Place.fin.inj h))
  let D_dual : ∀ θ : BoundaryRayOrbit V, Finset (FinPlace (rayOrbitField V θ.out)) := fun θ =>
    (eventually_cofinite.mp (Place.eventually_dualBall (K := rayOrbitField V θ.out))).toFinset
  let B_static : Finset (FinPlace F) :=
    hSfin_set.toFinset ∪
      Finset.univ.biUnion (fun θ : BoundaryRayOrbit V =>
        (D_dual θ).image (FinPlace.comap (algebraMap F (rayOrbitField V θ.out))))
  have hcof : ∀ᶠ v : FinPlace F in cofinite,
      ‖finTamagawaLocalFactor V hm_gal hM S v - 1‖ ≤ u_maj v := by
    have hcof_stat : ∀ᶠ v : FinPlace F in cofinite, v ∉ B_static := by
      rw [eventually_cofinite]
      exact B_static.finite_toSet.subset fun v hv => not_not.mp hv
    filter_upwards [hcof_stat] with v hv_not
    have hv_not_S : (.fin v : Place F) ∉ S :=
      fun hvS => hv_not (Finset.mem_union_left _ (hSfin_set.mem_toFinset.mpr hvS))
    have hdual : ∀ (θ : BoundaryRayOrbit V)
        (u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v})),
        (Place.fin u.1).dualBall = Metric.closedBall 0 1 := by
      intro θ u
      by_contra hdb
      apply hv_not
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨θ, Finset.mem_univ θ, ?_⟩
      have hu_in : u.1 ∈ D_dual θ := by
        dsimp only [D_dual]; rw [Set.Finite.mem_toFinset]; exact hdb
      have hcomap : u.1.comap (algebraMap F (rayOrbitField V θ.out)) = v := by
        simpa using mem_overPlaces.mp u.2
      exact hcomap ▸ Finset.mem_image_of_mem _ hu_in
    have hunit0 : ∀ θ : BoundaryRayOrbit V, θ ∉ zeroOrbitSet V (0 : DualVectorLattice V).1 →
        ∀ u : ↥(overPlaces (algebraMap F (rayOrbitField V θ.out)) {v}),
          ∃ j₀ : Fin (V.dim θ.out),
            ‖algebraMap (rayOrbitField V θ.out) (Place.fin u.1).Completion
              (vectorGroupOrbitEquiv V (0 : DualVectorLattice V).1 θ j₀)‖ = 1 := by
      intro θ hnot
      exfalso
      apply hnot
      change θ ∈ zeroOrbitSet V 0
      rw [zeroOrbitSet_zero]
      exact Finset.mem_univ θ
    have hbd := hgood 0 v hv_not_S hdual hunit0 ha_in
    rw [(localRegVectorEuler_at_a_zero V hm_pos hm_gal h_pol hM hS_bad v).1] at hbd
    have hcast :
        ((finTamagawaLocalFactor V hm_gal hM S v : ℂ) - 1) =
          ((finTamagawaLocalFactor V hm_gal hM S v - 1 : ℝ) : ℂ) := by
      push_cast; rfl
    rwa [hcast, Complex.norm_real] at hbd
  have hsum_tam : Summable (fun v : FinPlace F => |finTamagawaLocalFactor V hm_gal hM S v - 1|) := by
    have h := Summable.of_norm_bounded_eventually hu_sum hcof
    simpa only [Real.norm_eq_abs] using h.abs
  obtain ⟨hhp_tam, htam_prod_pos⟩ := tprod_pos_of_pos_of_summable_sub_one
    (fun v => (localRegVectorEuler_at_a_zero V hm_pos hm_gal h_pol hM hS_bad v).2) hsum_tam
  obtain ⟨_, _, _, _, hreg_hp, _⟩ :=
    exists_globalRegVectorEuler_holomorphic_and_poly_bound V hm_pos hm_gal h_pol hM hS_fin hS_bad
  have hhp_c : HasProd
      (fun v : FinPlace F => localRegVectorEuler V hm_pos hm_gal lam a hM S 0 v (a : ℂ))
      (((∏' v : FinPlace F, finTamagawaLocalFactor V hm_gal hM S v : ℝ) : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto _).comp hhp_tam
    refine h1.congr fun T => ?_
    change (((∏ b ∈ T, finTamagawaLocalFactor V hm_gal hM S b : ℝ) : ℂ)) =
      ∏ b ∈ T, localRegVectorEuler V hm_pos hm_gal lam a hM S 0 b (a : ℂ)
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun v _ =>
      ((localRegVectorEuler_at_a_zero V hm_pos hm_gal h_pol hM hS_bad v).1).symm
  have heuler_eq :
      globalRegVectorEuler V hm_pos hm_gal lam a hM S 0 (a : ℂ) =
        ((∏' v : FinPlace F, finTamagawaLocalFactor V hm_gal hM S v : ℝ) : ℂ) :=
    (hreg_hp 0 ha_in).1.unique hhp_c
  have htam_pos : 0 < moermanTamagawaConstant V hm_gal hM S := by
    unfold moermanTamagawaConstant
    have hL_pos := moermanPicardLStar_pos V hm_pos hm_gal hM
    have hd_pos := tamagawaDiscrFactor_pos V
    have ha_arch_pos := archTamagawaFactor_pos V (fun i => lt_of_lt_of_le zero_lt_one (hm_pos i))
    positivity
  have hlead_pos : 0 < moermanVectorLeadingConstant V hm_gal lam a hM S := by
    unfold moermanVectorLeadingConstant
    have halpha_pos := moermanAlphaConstant_pos V hm_pos hm_gal h_pol.2.1 hM
    have ha_pos := h_pol.1
    have hfac_pos : (0 : ℝ) < ((moermanVectorLogExponent V m M_mult - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  exact ⟨heuler_eq, htam_pos, hlead_pos⟩

/-- **Meromorphic Regularization, Vertical-Strip Polynomial Growth, and Exact Critical Evaluation
of the Quasi-Campana Vector-Group `𝓜`-Point Height Zeta Series**:
In normalized complex coordinate `u` (`s = a · u`) for the normalized height
`H_{\boldsymbol{\lambda}}(x)^a ≥ 1`, with `b := moermanVectorLogExponent V m M_mult` (`1 ≤ b`),
there exist a holomorphic regularized function `F_reg : ℂ → ℂ`, strip width `η ∈ (0, 1 / 4]`,
polynomial growth degree `d_growth : ℕ`, and `C_Z > 0` such that:
1. `F_reg` is holomorphic on `{u : ℂ | 1 - (3 / 2) * η < u.re}`.
2. For `2 ≤ u.re`, the quasi-Campana vector-group height zeta series converges absolutely and
   `F_reg u = (u - 1) ^ b * ∑' x, if IsVectorMPoint V M_mult S x then (H_λ(x)^a : ℂ)^(-u) else 0`.
3. On the punctured vertical strip `1 - η ≤ u.re ≤ 2 ∧ η ≤ ‖u - 1‖`,
   `‖F_reg u / (u - 1) ^ b‖ ≤ C_Z * (1 + |u.im|) ^ d_growth`.
4. At `u = 1`, `F_reg 1 = (a ^ b)⁻¹ * (moermanAlphaConstant * moermanTamagawaConstant)`. -/
theorem vector_group_m_point_zeta_meromorphic_regularization
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S) :
    let b : ℕ := moermanVectorLogExponent V m M_mult
    1 ≤ b ∧
    0 < moermanTamagawaConstant V hm_gal hM S ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (F_reg : ℂ → ℂ) (η : ℝ) (d_growth : ℕ) (C_Z : ℝ),
      0 < η ∧ η ≤ 1 / 4 ∧ 0 < C_Z ∧
      DifferentiableOn ℂ F_reg {u : ℂ | 1 - (3 / 2) * η < u.re} ∧
      (∀ {u : ℂ}, (2 : ℝ) ≤ u.re →
        Summable (fun x : VectorGroupPoint V =>
          if IsVectorMPoint V M_mult S x then
            ((vectorAdelicHeight V lam x) ^ a) ^ (-u.re)
          else 0) ∧
        F_reg u = (u - 1) ^ b *
          ∑' x : VectorGroupPoint V,
            if IsVectorMPoint V M_mult S x then
              (((vectorAdelicHeight V lam x) ^ a : ℝ) : ℂ) ^ (-u)
            else 0) ∧
      (∀ {u : ℂ}, 1 - η ≤ u.re → u.re ≤ 2 → η ≤ ‖u - 1‖ →
        ‖F_reg u / (u - 1) ^ b‖ ≤ C_Z * (1 + |u.im|) ^ d_growth) ∧
      F_reg 1 =
        (((a ^ b)⁻¹ *
          (moermanAlphaConstant V hm_gal lam hM *
            moermanTamagawaConstant V hm_gal hM S) : ℝ) : ℂ) := by
  intro b
  have hb_ge1 : 1 ≤ b := one_le_moermanVectorLogExponent V m M_mult
  obtain ⟨heuler_zero, htam_pos, hlead_pos⟩ :=
    moermanTamagawaConstant_pos_and_euler_eval V hm_pos hm_gal h_pol hM hS_fin hS_bad
  refine ⟨hb_ge1, htam_pos, hlead_pos, ?_⟩
  have ha_pos : 0 < a := h_pol.1
  obtain ⟨hM_pos, _, _, _, _, _, hmargin_pos, _, hspec⟩ :=
    regMargin_spec V hm_pos hm_gal h_pol hM
  obtain ⟨M_euler, N_euler, hMeuler_pos, hreg_diff, hreg_hp_bd, hreg_prod_gt⟩ :=
    exists_globalRegVectorEuler_holomorphic_and_poly_bound V hm_pos hm_gal h_pol hM hS_fin hS_bad
  obtain ⟨K₀, hK₀_sum⟩ := exists_summable_dualVectorLattice_archVectorNorm_pow V
  let K : ℕ := K₀ + N_euler
  have hsum_K₀ : Summable (fun ξ : DualVectorLattice V =>
      (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀) :=
    hK₀_sum K₀ le_rfl
  let δ₀ : ℝ := 1 / (4 * (weightProd m : ℝ))
  have hwm_pos : (0 : ℝ) < (weightProd m : ℝ) := Nat.cast_pos.mpr hM_pos
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  obtain ⟨C_K, hCK_pos, harch_decay⟩ :=
    exists_archFourierFactor_vertical_decay V h_pol.2.1 hδ₀_pos K
  let η : ℝ := min (regMargin m lam a / (2 * a)) (1 / 4)
  have hη_pos : 0 < η := lt_min (div_pos hmargin_pos (by positivity)) (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  have hη_margin : 2 * a * η ≤ regMargin m lam a := by
    have h1 : η ≤ regMargin m lam a / (2 * a) := min_le_left _ _
    have h2 : 0 < 2 * a := by positivity
    exact (mul_le_mul_of_nonneg_left h1 h2.le).trans_eq (mul_div_cancel₀ _ h2.ne')
  let U_s : Set ℂ := {s : ℂ | a - 2 * regMargin m lam a < s.re}
  have hs_in_Us : ∀ {u : ℂ}, 1 - (3 / 2) * η < u.re → ((a : ℂ) * u) ∈ U_s := by
    intro u hu
    change a - 2 * regMargin m lam a < ((a : ℂ) * u).re
    have hre : ((a : ℂ) * u).re = a * u.re := by simp
    rw [hre]
    have hmul : a * (1 - (3 / 2) * η) < a * u.re := mul_lt_mul_of_pos_left hu ha_pos
    nlinarith only [hmul, hη_margin, hmargin_pos, ha_pos, hη_pos]
  have hUs_arch_le : ∀ {s : ℂ}, s ∈ U_s →
      ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) + δ₀ ≤ s.re * lam θ.out := by
    intro s hs θ
    have hray := ((hspec hs).2.1 θ.out).2.2
    have hlt : δ₀ < 1 / (2 * (weightProd m : ℝ)) := by
      dsimp only [δ₀]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [hwm_pos])
    rw [mul_comm s.re (lam θ.out)]
    linarith only [hray, hlt]
  have hUs_arch_div : ∀ {s : ℂ}, s ∈ U_s →
      ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) / lam θ.out < s.re := by
    intro s hs θ
    have hlam_pos := h_pol.2.1 θ.out
    rw [div_lt_iff₀ hlam_pos]
    have hle := hUs_arch_le hs θ
    linarith only [hle, hδ₀_pos]
  let charTerm (ξ : DualVectorLattice V) (s : ℂ) : ℂ :=
    (s - (a : ℂ)) ^ (b - (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)).card) *
      (∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
        regCritOrbitL V hm_gal lam a hM O s) *
      archFourierFactor V lam s ξ.1 *
      (tamagawaDiscrFactor V : ℂ) *
      globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s
  have hchar_diff : ∀ ξ : DualVectorLattice V, DifferentiableOn ℂ (charTerm ξ) U_s := by
    intro ξ
    have h1 : DifferentiableOn ℂ
        (fun s : ℂ =>
          (s - (a : ℂ)) ^ (b - (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)).card))
        U_s :=
      ((differentiable_id.sub_const (a : ℂ)).pow _).differentiableOn
    have h2 : DifferentiableOn ℂ
        (fun s : ℂ =>
          ∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
            regCritOrbitL V hm_gal lam a hM O s) U_s := by
      intro s hs
      refine DifferentiableAt.differentiableWithinAt ?_
      exact DifferentiableAt.fun_finsetProd fun O _ =>
        differentiable_regCritOrbitL V hm_gal lam a hM O s
    have h3 : DifferentiableOn ℂ (fun s : ℂ => archFourierFactor V lam s ξ.1) U_s :=
      (differentiableOn_archFourierFactor V h_pol.2.1 ξ.1).mono (fun _ hs => hUs_arch_div hs)
    have h4 : DifferentiableOn ℂ (fun _ : ℂ => (tamagawaDiscrFactor V : ℂ)) U_s :=
      differentiableOn_const _
    have h5 : DifferentiableOn ℂ (globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ) U_s :=
      hreg_diff ξ
    exact (((h1.mul h2).mul h3).mul h4).mul h5
  have harch_pow_cancel : ∀ ξ : DualVectorLattice V,
      ((1 + archVectorNorm V ξ.1) ^ N_euler) / ((1 + archVectorNorm V ξ.1) ^ K) =
        (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀ := by
    intro ξ
    have hbase_pos : 0 < 1 + archVectorNorm V ξ.1 := by
      have : 0 ≤ archVectorNorm V ξ.1 := by
        unfold archVectorNorm
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith only [this]
    have hK_eq : K = N_euler + K₀ := add_comm K₀ N_euler
    rw [hK_eq, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero N_euler hbase_pos.ne')]
  let F_raw (s : ℂ) : ℂ := ∑' ξ : DualVectorLattice V, charTerm ξ s
  have hFraw_bound_on_ball : ∀ (R_rad : ℝ), 0 < R_rad →
      ∃ M_R : ℝ, 0 < M_R ∧
        ∀ (ξ : DualVectorLattice V) {s : ℂ}, s ∈ U_s → ‖s‖ < R_rad →
          ‖charTerm ξ s‖ ≤ M_R * ((1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀) := by
    intro R_rad hR_pos
    let σ_hi : ℝ := max (a + 1) (R_rad + 1)
    have hσ_hi : a < σ_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    obtain ⟨C_L, hCL_pos, hCL_bd⟩ :=
      exists_regCritOrbitL_vertical_bound V hm_pos hm_gal h_pol.2.1 a hM hσ_hi
    let M_L : ℝ := max 1 (C_L * (1 + R_rad) ^ (Module.finrank ℚ E + 1))
    have hML_ge1 : 1 ≤ M_L := le_max_left _ _
    let M_sa : ℝ := max 1 (R_rad + a)
    have hMsa_ge1 : 1 ≤ M_sa := le_max_left _ _
    have htd_pos := tamagawaDiscrFactor_pos V
    let M_R : ℝ :=
      (M_sa ^ b) * (M_L ^ b) * (C_K * (1 + R_rad) ^ K) * tamagawaDiscrFactor V * M_euler
    have hMR_pos : 0 < M_R := by
      dsimp only [M_R]
      have : 0 < M_sa := lt_of_lt_of_le zero_lt_one hMsa_ge1
      have : 0 < M_L := lt_of_lt_of_le zero_lt_one hML_ge1
      positivity
    refine ⟨M_R, hMR_pos, fun ξ {s} hs hnorm_lt => ?_⟩
    dsimp only [charTerm]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg htd_pos.le]
    have hcard_le : (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)).card ≤ b :=
      card_critOrbitsIn_le V hm_pos hm_gal hM _
    have hsa_le : ‖s - (a : ℂ)‖ ^ (b - (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)).card) ≤
        M_sa ^ b := by
      have h1 : ‖s - (a : ℂ)‖ ≤ M_sa := by
        have htri := norm_sub_le s (a : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le] at htri
        exact (htri.trans (by linarith only [hnorm_lt])).trans (le_max_right _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans
        (pow_le_pow_right₀ hMsa_ge1 (Nat.sub_le _ _))
    have hL_prod_le :
        ‖∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
          regCritOrbitL V hm_gal lam a hM O s‖ ≤ M_L ^ b := by
      rw [norm_prod]
      have hs_re_le : s.re ≤ σ_hi := by
        have h1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
        have h2 : R_rad ≤ σ_hi := (by linarith : R_rad ≤ R_rad + 1).trans (le_max_right _ _)
        linarith only [h1, hnorm_lt, h2]
      have him_le : |s.im| ≤ R_rad := (Complex.abs_im_le_norm s).trans hnorm_lt.le
      calc
        (∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
            ‖regCritOrbitL V hm_gal lam a hM O s‖)
            ≤ ∏ _O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1), M_L := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun O _ => ?_
              have hO := hCL_bd O ((hspec hs).2.2 O) hs_re_le
              have hpow : (1 + |s.im|) ^ (Module.finrank ℚ E + 1) ≤
                  (1 + R_rad) ^ (Module.finrank ℚ E + 1) :=
                pow_le_pow_left₀ (by positivity) (by linarith only [him_le]) _
              exact (hO.trans (mul_le_mul_of_nonneg_left hpow hCL_pos.le)).trans
                (le_max_right _ _)
        _ = M_L ^ (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)).card :=
              Finset.prod_const _
        _ ≤ M_L ^ b := pow_le_pow_right₀ hML_ge1 hcard_le
    have harch_le :
        ‖archFourierFactor V lam s ξ.1‖ ≤
          C_K * (1 + R_rad) ^ K / (1 + archVectorNorm V ξ.1) ^ K := by
      have h1 := harch_decay (hUs_arch_le hs) ξ.1
      have hpow : (1 + ‖s‖) ^ K ≤ (1 + R_rad) ^ K :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hnorm_lt]) K
      refine h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hCK_pos.le) ?_)
      have : 0 ≤ archVectorNorm V ξ.1 := by
        unfold archVectorNorm
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => norm_nonneg _
      exact pow_nonneg (by linarith only [this]) K
    have heuler_le := (hreg_hp_bd ξ hs).2
    have h12 := mul_le_mul hsa_le hL_prod_le (norm_nonneg _)
      (pow_nonneg (lt_of_lt_of_le zero_lt_one hMsa_ge1).le _)
    have h123 := mul_le_mul h12 harch_le (norm_nonneg _)
      (mul_nonneg (pow_nonneg (lt_of_lt_of_le zero_lt_one hMsa_ge1).le _)
        (pow_nonneg (lt_of_lt_of_le zero_lt_one hML_ge1).le _))
    have h1234 := mul_le_mul_of_nonneg_right h123 htd_pos.le
    have harch_nn_ξ : 0 ≤ archVectorNorm V ξ.1 := by
      unfold archVectorNorm
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1234_nn :
        0 ≤ (M_sa ^ b) * (M_L ^ b) *
          (C_K * (1 + R_rad) ^ K / (1 + archVectorNorm V ξ.1) ^ K) *
          tamagawaDiscrFactor V :=
      mul_nonneg
        (mul_nonneg
          (mul_nonneg (pow_nonneg (lt_of_lt_of_le zero_lt_one hMsa_ge1).le _)
            (pow_nonneg (lt_of_lt_of_le zero_lt_one hML_ge1).le _))
          (div_nonneg (by positivity) (pow_nonneg (by linarith only [harch_nn_ξ]) K)))
        htd_pos.le
    have h12345 := mul_le_mul h1234 heuler_le (norm_nonneg _) h1234_nn
    refine h12345.trans (le_of_eq ?_)
    have hrew :
        (M_sa ^ b) * (M_L ^ b) * (C_K * (1 + R_rad) ^ K / (1 + archVectorNorm V ξ.1) ^ K) *
            tamagawaDiscrFactor V * (M_euler * (1 + archVectorNorm V ξ.1) ^ N_euler) =
          M_R * (((1 + archVectorNorm V ξ.1) ^ N_euler) / ((1 + archVectorNorm V ξ.1) ^ K)) := by
      dsimp only [M_R]; ring
    rw [hrew, harch_pow_cancel ξ]
  have hsum_charTerm : ∀ {s : ℂ}, s ∈ U_s →
      Summable (fun ξ : DualVectorLattice V => ‖charTerm ξ s‖) := by
    intro s hs
    obtain ⟨M_R, _, hbd⟩ := hFraw_bound_on_ball (‖s‖ + 1) (by positivity)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun ξ => hbd ξ hs (by linarith)) (hsum_K₀.mul_left M_R)
  have hFraw_diff : DifferentiableOn ℂ F_raw U_s := by
    intro s₀ hs₀
    let R_rad : ℝ := ‖s₀‖ + 1
    let V_ball : Set ℂ := U_s ∩ Metric.ball 0 R_rad
    have hV_open : IsOpen V_ball :=
      (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
    have hs₀_in : s₀ ∈ V_ball :=
      ⟨hs₀, by simp only [Metric.mem_ball, dist_zero_right, R_rad]; linarith⟩
    obtain ⟨M_R, _, hbd⟩ := hFraw_bound_on_ball R_rad (by dsimp only [R_rad]; positivity)
    have hdiff_V : DifferentiableOn ℂ F_raw V_ball := by
      have hc := (tendstoUniformlyOn_tsum (hsum_K₀.mul_left M_R)
        (fun (ξ : DualVectorLattice V) (w : ℂ) (hw : w ∈ V_ball) => hbd ξ hw.1
          (by simpa only [Metric.mem_ball, dist_zero_right] using hw.2))).tendstoLocallyUniformlyOn
      refine hc.differentiableOn (Eventually.of_forall fun T => ?_) hV_open
      intro w hw
      refine DifferentiableAt.differentiableWithinAt ?_
      exact DifferentiableAt.fun_sum fun ξ _ =>
        ((hchar_diff ξ).mono Set.inter_subset_left).differentiableAt (hV_open.mem_nhds hw)
    exact (hdiff_V.differentiableAt (hV_open.mem_nhds hs₀_in)).differentiableWithinAt
  let F_reg (u : ℂ) : ℂ := (((a ^ b)⁻¹ : ℝ) : ℂ) * F_raw ((a : ℂ) * u)
  let d_growth : ℕ := b * (Module.finrank ℚ E + 1) + K
  obtain ⟨C_L_strip, hCLs_pos, hCLs_bd⟩ :=
    exists_regCritOrbitL_vertical_bound V hm_pos hm_gal h_pol.2.1 a hM
      (show a < 2 * a + 1 by linarith only [ha_pos])
  let M_pole : ℝ := (max 1 ((a * η)⁻¹)) ^ b
  have hMpole_pos : 0 < M_pole := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) b
  let C_im_L : ℝ := max 1 (C_L_strip * (max 1 a) ^ (Module.finrank ℚ E + 1))
  have hCimL_ge1 : 1 ≤ C_im_L := le_max_left _ _
  let C_im_arch : ℝ := C_K * (1 + 2 * a + a) ^ K
  have hCimarch_pos : 0 < C_im_arch := by dsimp only [C_im_arch]; positivity
  let S_K₀ : ℝ := (∑' ξ : DualVectorLattice V, (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀) + 1
  have hSK₀_pos : 0 < S_K₀ := by
    have hnn : 0 ≤ ∑' ξ : DualVectorLattice V, (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀ :=
      tsum_nonneg fun ξ => div_nonneg zero_le_one (pow_nonneg (by
        have : 0 ≤ archVectorNorm V ξ.1 := by
          unfold archVectorNorm
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith only [this]) _)
    dsimp only [S_K₀]; linarith only [hnn]
  let C_Z : ℝ :=
    M_pole * (C_im_L ^ b) * C_im_arch * tamagawaDiscrFactor V * M_euler * S_K₀
  have hCZ_pos : 0 < C_Z := by
    have htd_pos := tamagawaDiscrFactor_pos V
    have : 0 < C_im_L := lt_of_lt_of_le zero_lt_one hCimL_ge1
    dsimp only [C_Z]; positivity
  refine ⟨F_reg, η, d_growth, C_Z, hη_pos, hη_le, hCZ_pos, ?_, ?_, ?_, ?_⟩
  · -- 1. Holomorphicity of `F_reg` on `{u : ℂ | 1 - (3 / 2) * η < u.re}`
    have hmul_diff : DifferentiableOn ℂ (fun u : ℂ => (a : ℂ) * u)
        {u : ℂ | 1 - (3 / 2) * η < u.re} :=
      (differentiable_id.const_mul (a : ℂ)).differentiableOn
    exact (differentiableOn_const _).mul
      (hFraw_diff.comp hmul_diff (fun _ hu => hs_in_Us hu))
  · -- 2. Poisson identity and height zeta representation on `2 ≤ u.re`
    intro u hu_re
    let s : ℂ := (a : ℂ) * u
    have hs_re_eq : s.re = a * u.re := by simp [s]
    have hs_gt_a : a < s.re := by
      rw [hs_re_eq]; nlinarith only [hu_re, ha_pos]
    have hs_ne_a : s ≠ (a : ℂ) := by
      intro heq
      have hre := congrArg Complex.re heq
      rw [Complex.ofReal_re] at hre
      linarith only [hs_gt_a, hre]
    have hs_Us : s ∈ U_s := by
      change a - 2 * regMargin m lam a < s.re
      linarith only [hs_gt_a, hmargin_pos]
    obtain ⟨hint_kern, heuler_fourier⟩ :=
      integrable_and_globalVectorFourier_euler_eq V hm_pos h_pol hM hS_fin hS_bad hs_gt_a
    have hchar_eq_fourier : ∀ ξ : DualVectorLattice V,
        charTerm ξ s = (s - (a : ℂ)) ^ b * globalVectorFourier V lam M_mult S s ξ.1 := by
      intro ξ
      let c_ξ : ℕ := (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)).card
      have hc_le : c_ξ ≤ b := card_critOrbitsIn_le V hm_pos hm_gal hM _
      have hreg_prod :
          (∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
            regCritOrbitL V hm_gal lam a hM O s) =
          (s - (a : ℂ)) ^ c_ξ *
            ∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
              (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L
                (orbitShiftedArg V hm_gal lam a hM O s) := by
        simp_rw [regCritOrbitL_eq_of_ne V hm_gal h_pol.2.1 a hM _ hs_ne_a]
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hpow_comb : (s - (a : ℂ)) ^ (b - c_ξ) * (s - (a : ℂ)) ^ c_ξ = (s - (a : ℂ)) ^ b := by
        rw [← pow_add, Nat.sub_add_cancel hc_le]
      rw [heuler_fourier ξ.1, hreg_prod_gt ξ hs_gt_a]
      dsimp only [charTerm]
      rw [hreg_prod]
      calc
        (s - (a : ℂ)) ^ (b - c_ξ) *
            ((s - (a : ℂ)) ^ c_ξ *
              ∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
                (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L
                  (orbitShiftedArg V hm_gal lam a hM O s)) *
            archFourierFactor V lam s ξ.1 *
            (tamagawaDiscrFactor V : ℂ) *
            globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s
            = ((s - (a : ℂ)) ^ (b - c_ξ) * (s - (a : ℂ)) ^ c_ξ) *
                (archFourierFactor V lam s ξ.1 * (tamagawaDiscrFactor V : ℂ) *
                  (globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s *
                    ∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
                      (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L
                        (orbitShiftedArg V hm_gal lam a hM O s))) := by ring
        _ = (s - (a : ℂ)) ^ b *
              (archFourierFactor V lam s ξ.1 * (tamagawaDiscrFactor V : ℂ) *
                (globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s *
                  ∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
                    (1 : SphericalGrossenchar (vecOrbitField V O.out.1)).L
                      (orbitShiftedArg V hm_gal lam a hM O s))) := by rw [hpow_comb]
    have hsa_pow_ne : (s - (a : ℂ)) ^ b ≠ 0 := pow_ne_zero b (sub_ne_zero.mpr hs_ne_a)
    have hsum_fourier : Summable (fun ξ : DualVectorLattice V =>
        globalVectorFourier V lam M_mult S s ξ.1) := by
      have h1 : (fun ξ : DualVectorLattice V => globalVectorFourier V lam M_mult S s ξ.1) =
          fun ξ => ((s - (a : ℂ)) ^ b)⁻¹ * charTerm ξ s := by
        funext ξ
        rw [hchar_eq_fourier ξ, inv_mul_cancel_left₀ hsa_pow_ne]
      rw [h1]
      exact (hsum_charTerm hs_Us).of_norm.mul_left _
    obtain ⟨hsum_dir_c, hpoisson_eq⟩ := vector_group_poisson_zeta V
      (fun i => (h_pol.2.1 i).le) h_pol.2.2.1 M_mult hS_bad
      (by linarith only [hs_gt_a, ha_pos] : 0 ≤ s.re) hint_kern hsum_fourier
    have hH_pos : ∀ x : VectorGroupPoint V, 0 < vectorAdelicHeight V lam x := fun x => by
      have hge1 : 1 ≤ vectorAdelicHeight V lam x := by
        rw [← adelicVectorHeight_principal V h_pol.2.2.1 x]
        exact one_le_adelicVectorHeight V (fun i => (h_pol.2.1 i).le) (principalToAdelic V x)
      exact lt_of_lt_of_le zero_lt_one hge1
    have hcpow_eq : ∀ x : VectorGroupPoint V,
        (((vectorAdelicHeight V lam x) ^ a : ℝ) : ℂ) ^ (-u) =
          (vectorAdelicHeight V lam x : ℂ) ^ (-s) := by
      intro x
      have hx_pos := hH_pos x
      have hxa_pos : 0 < (vectorAdelicHeight V lam x) ^ a := Real.rpow_pos_of_pos hx_pos a
      have hx_c_ne : (vectorAdelicHeight V lam x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
      have hxa_c_ne : (((vectorAdelicHeight V lam x) ^ a : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hxa_pos.ne'
      rw [Complex.cpow_def_of_ne_zero hxa_c_ne, Complex.cpow_def_of_ne_zero hx_c_ne]
      congr 1
      rw [← Complex.ofReal_log hxa_pos.le, ← Complex.ofReal_log hx_pos.le,
        Real.log_rpow hx_pos, Complex.ofReal_mul]
      dsimp only [s]; ring
    have hnorm_dir_eq :
        (fun x : VectorGroupPoint V =>
          if IsVectorMPoint V M_mult S x then
            ((vectorAdelicHeight V lam x) ^ a) ^ (-u.re)
          else 0) =
        fun x : VectorGroupPoint V =>
          ‖if IsVectorMPoint V M_mult S x then
            (vectorAdelicHeight V lam x : ℂ) ^ (-s)
          else 0‖ := by
      funext x
      split_ifs
      · have hx_pos := hH_pos x
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.neg_re, hs_re_eq,
          ← Real.rpow_mul hx_pos.le, neg_mul_eq_mul_neg]
      · simp
    refine ⟨by rw [hnorm_dir_eq]; exact hsum_dir_c.norm, ?_⟩
    have hFraw_eq :
        F_raw s = (s - (a : ℂ)) ^ b *
          ∑' x : VectorGroupPoint V,
            if IsVectorMPoint V M_mult S x then
              (((vectorAdelicHeight V lam x) ^ a : ℝ) : ℂ) ^ (-u)
            else 0 := by
      dsimp only [F_raw]
      simp_rw [hchar_eq_fourier, tsum_mul_left, ← hpoisson_eq]
      congr 2; funext x; split_ifs
      · exact (hcpow_eq x).symm
      · rfl
    have hab_ne : ((a ^ b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos ha_pos b).ne'
    have hsa_factor : (s - (a : ℂ)) ^ b = ((a ^ b : ℝ) : ℂ) * (u - 1) ^ b := by
      have h1 : s - (a : ℂ) = (a : ℂ) * (u - 1) := by dsimp only [s]; ring
      rw [h1, mul_pow, ← Complex.ofReal_pow]
    dsimp only [F_reg]
    change (((a ^ b)⁻¹ : ℝ) : ℂ) * F_raw s = _
    rw [hFraw_eq, hsa_factor, Complex.ofReal_inv]
    have hmul_cancel :
        ((a ^ b : ℝ) : ℂ)⁻¹ * (((a ^ b : ℝ) : ℂ) * (u - 1) ^ b *
          ∑' x : VectorGroupPoint V,
            if IsVectorMPoint V M_mult S x then
              (((vectorAdelicHeight V lam x) ^ a : ℝ) : ℂ) ^ (-u)
            else 0) =
        (((a ^ b : ℝ) : ℂ)⁻¹ * ((a ^ b : ℝ) : ℂ)) * ((u - 1) ^ b *
          ∑' x : VectorGroupPoint V,
            if IsVectorMPoint V M_mult S x then
              (((vectorAdelicHeight V lam x) ^ a : ℝ) : ℂ) ^ (-u)
            else 0) := by ring
    rw [hmul_cancel, inv_mul_cancel₀ hab_ne, one_mul]
  · -- 3. Vertical-strip polynomial bound on `1 - η ≤ u.re ≤ 2 ∧ η ≤ ‖u - 1‖`
    intro u hu_lo hu_hi hu_dist
    let s : ℂ := (a : ℂ) * u
    have hs_re : s.re = a * u.re := by simp [s]
    have hs_im : s.im = a * u.im := by simp [s]
    have hs_Us : s ∈ U_s := hs_in_Us (by linarith only [hu_lo, hη_pos])
    have hab_ne : ((a ^ b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos ha_pos b).ne'
    have hsa_factor : (s - (a : ℂ)) ^ b = ((a ^ b : ℝ) : ℂ) * (u - 1) ^ b := by
      have h1 : s - (a : ℂ) = (a : ℂ) * (u - 1) := by dsimp only [s]; ring
      rw [h1, mul_pow, ← Complex.ofReal_pow]
    have hu1_ne : (u - 1) ^ b ≠ 0 :=
      pow_ne_zero b fun h0 => by
        rw [h0, norm_zero] at hu_dist
        linarith only [hu_dist, hη_pos]
    have hdiv_eq : F_reg u / (u - 1) ^ b = F_raw s / (s - (a : ℂ)) ^ b := by
      dsimp only [F_reg]
      change ((((a ^ b)⁻¹ : ℝ) : ℂ) * F_raw s) / (u - 1) ^ b = _
      rw [hsa_factor, Complex.ofReal_inv]
      field_simp [hab_ne, hu1_ne]
    rw [hdiv_eq]
    have hsa_norm_ge : a * η ≤ ‖s - (a : ℂ)‖ := by
      have h1 : s - (a : ℂ) = (a : ℂ) * (u - 1) := by dsimp only [s]; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      exact mul_le_mul_of_nonneg_left hu_dist ha_pos.le
    have hsa_ne : s - (a : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hsa_norm_ge
      nlinarith only [hsa_norm_ge, ha_pos, hη_pos]
    have hs_norm_le : 1 + ‖s‖ ≤ (1 + 2 * a + a) * (1 + |u.im|) := by
      have hre_abs : |s.re| ≤ 2 * a := by
        rw [hs_re, abs_mul, abs_of_pos ha_pos]
        have hu_abs : |u.re| ≤ 2 := abs_le.mpr ⟨by linarith only [hu_lo, hη_le], hu_hi⟩
        nlinarith only [hu_abs, ha_pos]
      have hnorm_s : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      rw [hs_im, abs_mul, abs_of_pos ha_pos] at hnorm_s
      have him_nn : 0 ≤ |u.im| := abs_nonneg _
      nlinarith only [hnorm_s, hre_abs, ha_pos, him_nn]
    have hL_im_le : ∀ O : CriticalWeightOneOrbit V hm_gal hM,
        ‖regCritOrbitL V hm_gal lam a hM O s‖ ≤
          C_im_L * (1 + |u.im|) ^ (Module.finrank ℚ E + 1) := by
      intro O
      have hs_re_hi : s.re ≤ 2 * a + 1 := by
        rw [hs_re]; nlinarith only [hu_hi, ha_pos]
      have h1 := hCLs_bd O ((hspec hs_Us).2.2 O) hs_re_hi
      have him_step : 1 + |s.im| ≤ (max 1 a) * (1 + |u.im|) := by
        rw [hs_im, abs_mul, abs_of_pos ha_pos]
        have h1_le : (1 : ℝ) ≤ max 1 a := le_max_left _ _
        have ha_le : a ≤ max 1 a := le_max_right _ _
        have him_nn : 0 ≤ |u.im| := abs_nonneg _
        nlinarith only [h1_le, ha_le, him_nn]
      have hpow : (1 + |s.im|) ^ (Module.finrank ℚ E + 1) ≤
          ((max 1 a) ^ (Module.finrank ℚ E + 1)) *
            (1 + |u.im|) ^ (Module.finrank ℚ E + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) him_step _
      calc
        ‖regCritOrbitL V hm_gal lam a hM O s‖
            ≤ C_L_strip * (((max 1 a) ^ (Module.finrank ℚ E + 1)) *
                (1 + |u.im|) ^ (Module.finrank ℚ E + 1)) :=
              h1.trans (mul_le_mul_of_nonneg_left hpow hCLs_pos.le)
        _ = (C_L_strip * (max 1 a) ^ (Module.finrank ℚ E + 1)) *
              (1 + |u.im|) ^ (Module.finrank ℚ E + 1) := by ring
        _ ≤ C_im_L * (1 + |u.im|) ^ (Module.finrank ℚ E + 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hpt_strip : ∀ ξ : DualVectorLattice V,
        ‖charTerm ξ s / (s - (a : ℂ)) ^ b‖ ≤
          (M_pole * (C_im_L ^ b) * C_im_arch * tamagawaDiscrFactor V * M_euler *
            (1 + |u.im|) ^ d_growth) *
          ((1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀) := by
      intro ξ
      let c_ξ : ℕ := (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)).card
      have hc_le : c_ξ ≤ b := card_critOrbitsIn_le V hm_pos hm_gal hM _
      have hpole_le : ‖(s - (a : ℂ)) ^ (b - c_ξ) / (s - (a : ℂ)) ^ b‖ ≤ M_pole := by
        have hpow_split : (s - (a : ℂ)) ^ b = (s - (a : ℂ)) ^ (b - c_ξ) * (s - (a : ℂ)) ^ c_ξ := by
          rw [← pow_add, Nat.sub_add_cancel hc_le]
        rw [hpow_split, div_mul_eq_div_div,
          div_self (pow_ne_zero (b - c_ξ) hsa_ne), one_div, norm_inv, norm_pow, ← inv_pow]
        have hinv_le : ‖s - (a : ℂ)‖⁻¹ ≤ max 1 ((a * η)⁻¹) :=
          (inv_anti₀ (mul_pos ha_pos hη_pos) hsa_norm_ge).trans (le_max_right _ _)
        exact (pow_le_pow_left₀ (by positivity) hinv_le c_ξ).trans
          (pow_le_pow_right₀ (le_max_left _ _) hc_le)
      have hL_prod_le :
          ‖∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
            regCritOrbitL V hm_gal lam a hM O s‖ ≤
          (C_im_L ^ b) * ((1 + |u.im|) ^ (Module.finrank ℚ E + 1)) ^ b := by
        rw [norm_prod]
        have hbase_ge1 : 1 ≤ C_im_L * (1 + |u.im|) ^ (Module.finrank ℚ E + 1) :=
          one_le_mul_of_one_le_of_one_le hCimL_ge1
            (one_le_pow₀ (by linarith [abs_nonneg u.im]))
        calc
          (∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
              ‖regCritOrbitL V hm_gal lam a hM O s‖)
              ≤ ∏ _O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
                  (C_im_L * (1 + |u.im|) ^ (Module.finrank ℚ E + 1)) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun O _ => hL_im_le O
          _ = (C_im_L * (1 + |u.im|) ^ (Module.finrank ℚ E + 1)) ^ c_ξ := Finset.prod_const _
          _ ≤ (C_im_L * (1 + |u.im|) ^ (Module.finrank ℚ E + 1)) ^ b :=
                pow_le_pow_right₀ hbase_ge1 hc_le
          _ = (C_im_L ^ b) * ((1 + |u.im|) ^ (Module.finrank ℚ E + 1)) ^ b := mul_pow _ _ b
      have harch_le :
          ‖archFourierFactor V lam s ξ.1‖ ≤
            (C_im_arch * (1 + |u.im|) ^ K) / (1 + archVectorNorm V ξ.1) ^ K := by
        have h1 := harch_decay (hUs_arch_le hs_Us) ξ.1
        have hpow : (1 + ‖s‖) ^ K ≤ ((1 + 2 * a + a) ^ K) * (1 + |u.im|) ^ K := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hs_norm_le K
        refine h1.trans (div_le_div_of_nonneg_right ?_ ?_)
        · calc
            C_K * (1 + ‖s‖) ^ K
                ≤ C_K * (((1 + 2 * a + a) ^ K) * (1 + |u.im|) ^ K) :=
                  mul_le_mul_of_nonneg_left hpow hCK_pos.le
            _ = C_im_arch * (1 + |u.im|) ^ K := by dsimp only [C_im_arch]; ring
        · have : 0 ≤ archVectorNorm V ξ.1 := by
            unfold archVectorNorm
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => norm_nonneg _
          exact pow_nonneg (by linarith only [this]) K
      have heuler_le := (hreg_hp_bd ξ hs_Us).2
      have htd_pos := tamagawaDiscrFactor_pos V
      have hrew_div :
          charTerm ξ s / (s - (a : ℂ)) ^ b =
            ((s - (a : ℂ)) ^ (b - c_ξ) / (s - (a : ℂ)) ^ b) *
              (∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1),
                regCritOrbitL V hm_gal lam a hM O s) *
              archFourierFactor V lam s ξ.1 *
              (tamagawaDiscrFactor V : ℂ) *
              globalRegVectorEuler V hm_pos hm_gal lam a hM S ξ s := by
        dsimp only [charTerm, c_ξ]; ring
      rw [hrew_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg htd_pos.le]
      have him_pow_nn : 0 ≤ ((1 + |u.im|) ^ (Module.finrank ℚ E + 1)) ^ b :=
        pow_nonneg (pow_nonneg (by linarith [abs_nonneg u.im]) _) b
      have h12 := mul_le_mul hpole_le hL_prod_le (norm_nonneg _) hMpole_pos.le
      have h12_nn : 0 ≤ M_pole * ((C_im_L ^ b) * ((1 + |u.im|) ^ (Module.finrank ℚ E + 1)) ^ b) :=
        mul_nonneg hMpole_pos.le
          (mul_nonneg (pow_nonneg (lt_of_lt_of_le zero_lt_one hCimL_ge1).le b) him_pow_nn)
      have h123 := mul_le_mul h12 harch_le (norm_nonneg _) h12_nn
      have h1234 := mul_le_mul_of_nonneg_right h123 htd_pos.le
      have harch_nn_ξ : 0 ≤ archVectorNorm V ξ.1 := by
        unfold archVectorNorm
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h1234_nn :
          0 ≤ M_pole * ((C_im_L ^ b) * ((1 + |u.im|) ^ (Module.finrank ℚ E + 1)) ^ b) *
            ((C_im_arch * (1 + |u.im|) ^ K) / (1 + archVectorNorm V ξ.1) ^ K) *
            tamagawaDiscrFactor V :=
        mul_nonneg
          (mul_nonneg h12_nn
            (div_nonneg
              (mul_nonneg hCimarch_pos.le (pow_nonneg (by linarith [abs_nonneg u.im]) K))
              (pow_nonneg (by linarith only [harch_nn_ξ]) K)))
          htd_pos.le
      have h12345 := mul_le_mul h1234 heuler_le (norm_nonneg _) h1234_nn
      refine h12345.trans (le_of_eq ?_)
      have him_pow :
          ((1 + |u.im|) ^ (Module.finrank ℚ E + 1)) ^ b * (1 + |u.im|) ^ K =
            (1 + |u.im|) ^ d_growth := by
        rw [← pow_mul, mul_comm (Module.finrank ℚ E + 1) b, ← pow_add]
      have halg :
          M_pole * ((C_im_L ^ b) * ((1 + |u.im|) ^ (Module.finrank ℚ E + 1)) ^ b) *
              ((C_im_arch * (1 + |u.im|) ^ K) / (1 + archVectorNorm V ξ.1) ^ K) *
              tamagawaDiscrFactor V * (M_euler * (1 + archVectorNorm V ξ.1) ^ N_euler) =
            (M_pole * (C_im_L ^ b) * C_im_arch * tamagawaDiscrFactor V * M_euler *
              (((1 + |u.im|) ^ (Module.finrank ℚ E + 1)) ^ b * (1 + |u.im|) ^ K)) *
            (((1 + archVectorNorm V ξ.1) ^ N_euler) / ((1 + archVectorNorm V ξ.1) ^ K)) := by
        ring
      rw [halg, him_pow, harch_pow_cancel ξ]
    have hdiv_tsum :
        F_raw s / (s - (a : ℂ)) ^ b =
          ∑' ξ : DualVectorLattice V, charTerm ξ s / (s - (a : ℂ)) ^ b := by
      dsimp only [F_raw]
      simp_rw [div_eq_mul_inv]
      exact (tsum_mul_right).symm
    rw [hdiv_tsum]
    have hsum_div_norm :
        Summable (fun ξ : DualVectorLattice V => ‖charTerm ξ s / (s - (a : ℂ)) ^ b‖) := by
      simp_rw [norm_div]
      exact (hsum_charTerm hs_Us).div_const _
    calc
      ‖∑' ξ : DualVectorLattice V, charTerm ξ s / (s - (a : ℂ)) ^ b‖
          ≤ ∑' ξ : DualVectorLattice V, ‖charTerm ξ s / (s - (a : ℂ)) ^ b‖ :=
            norm_tsum_le_tsum_norm hsum_div_norm
      _ ≤ ∑' ξ : DualVectorLattice V,
            (M_pole * (C_im_L ^ b) * C_im_arch * tamagawaDiscrFactor V * M_euler *
              (1 + |u.im|) ^ d_growth) *
            ((1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀) :=
            hsum_div_norm.tsum_le_tsum hpt_strip (hsum_K₀.mul_left _)
      _ = (M_pole * (C_im_L ^ b) * C_im_arch * tamagawaDiscrFactor V * M_euler *
            (1 + |u.im|) ^ d_growth) *
          (∑' ξ : DualVectorLattice V, (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀) :=
            tsum_mul_left
      _ ≤ C_Z * (1 + |u.im|) ^ d_growth := by
            have hle_S :
                (∑' ξ : DualVectorLattice V, (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀) ≤ S_K₀ := by
              dsimp only [S_K₀]; linarith
            have hC_nn :
                0 ≤ M_pole * (C_im_L ^ b) * C_im_arch * tamagawaDiscrFactor V * M_euler *
                  (1 + |u.im|) ^ d_growth := by
              have htd_pos := tamagawaDiscrFactor_pos V
              have : 0 < C_im_L := lt_of_lt_of_le zero_lt_one hCimL_ge1
              positivity
            calc
              (M_pole * (C_im_L ^ b) * C_im_arch * tamagawaDiscrFactor V * M_euler *
                  (1 + |u.im|) ^ d_growth) *
                (∑' ξ : DualVectorLattice V, (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀)
                  ≤ (M_pole * (C_im_L ^ b) * C_im_arch * tamagawaDiscrFactor V * M_euler *
                      (1 + |u.im|) ^ d_growth) * S_K₀ :=
                    mul_le_mul_of_nonneg_left hle_S hC_nn
              _ = C_Z * (1 + |u.im|) ^ d_growth := by dsimp only [C_Z]; ring
  · -- 4. Exact critical evaluation at `u = 1` (`s = a`)
    have hFraw_at_a :
        F_raw (a : ℂ) =
          ((moermanAlphaConstant V hm_gal lam hM *
            moermanTamagawaConstant V hm_gal hM S : ℝ) : ℂ) := by
      have hchar_ne_zero : ∀ ξ : DualVectorLattice V, ξ ≠ 0 → charTerm ξ (a : ℂ) = 0 := by
        intro ξ hξ
        have hξ1_ne : ξ.1 ≠ 0 := fun h0 => hξ (Subtype.ext h0)
        have hlt := card_critOrbitsIn_lt_of_ne_zero V hm_pos hm_gal hM hξ1_ne
        have hsub_ne : b - (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V ξ.1)).card ≠ 0 :=
          Nat.sub_ne_zero_of_lt hlt
        dsimp only [charTerm]
        rw [sub_self, zero_pow hsub_ne, zero_mul, zero_mul, zero_mul, zero_mul]
      dsimp only [F_raw]
      rw [tsum_eq_single (0 : DualVectorLattice V) hchar_ne_zero]
      dsimp only [charTerm]
      change ((a : ℂ) - (a : ℂ)) ^
          (b - (critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V 0)).card) *
        (∏ O ∈ critOrbitsIn V hm_pos hm_gal hM (zeroOrbitSet V 0),
          regCritOrbitL V hm_gal lam a hM O (a : ℂ)) *
        archFourierFactor V lam (a : ℂ) 0 *
        (tamagawaDiscrFactor V : ℂ) *
        globalRegVectorEuler V hm_pos hm_gal lam a hM S 0 (a : ℂ) = _
      rw [zeroOrbitSet_zero, (card_critOrbitsIn_univ V hm_pos hm_gal hM).2,
        Nat.sub_self, pow_zero, one_mul,
        prod_regCritOrbitL_at_a V hm_pos hm_gal lam a hM,
        archFourierFactor_at_a_zero V (fun i => lt_of_lt_of_le zero_lt_one (hm_pos i)) h_pol,
        heuler_zero]
      unfold moermanTamagawaConstant
      push_cast
      ring
    dsimp only [F_reg]
    rw [mul_one, hFraw_at_a, ← Complex.ofReal_mul]

end TruthMines.Results.VectorGroupMPoints
