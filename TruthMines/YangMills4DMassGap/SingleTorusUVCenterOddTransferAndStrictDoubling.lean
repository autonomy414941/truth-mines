module

public import TruthMines.YangMills4DMassGap.SingleTorusUVAsymptoticDoublingAndToronCancellation

/-!
# `'t Hooft` Spatial Center-Odd Polyakov Witness, Unconditional Strict Positivity of All `SU(2)` Physical Transfer Eigenvalues & `temporalDoublingDefect`, and Continuous Gauge-Invariant Eigenfunctions

Closes the remaining structural positivity and non-degeneracy hypotheses on the microscopic 4D
`SU(2)` Wilson Haar probability measure (`wilsonMeasure 2 L β`) and physical gauge-fixed transfer
Hilbert space (`gaugeFixed (S := S) (N := 2)`):

1. **4D `'t Hooft` Spatial Center Symmetry & Zero-Slice Spatial Polyakov Loop Witness
   (`spatialCenterFlip1`, `zeroSlicePolyakov1`, `wilsonExpectation_zeroSlicePolyakov1_eq_zero`,
   `sliceConnectedCorrelator_zero_zeroSlicePolyakov1_pos`)**:
   - Constructs the Haar-preserving `'t Hooft` center involution `spatialCenterFlip1 L` flipping
     `U (x, 1) ↦ -U (x, 1)` on the 3D hyperplane `x₁ = 0`, proves exact invariance of every 4D
     plaquette holonomy and `boltzmannWeight β`, and proves that the spatial axis-1 Polyakov loop
     `zeroSlicePolyakov1` (`∈ [-1, 1]`, continuous, gauge-invariant, zero-slice spatial) satisfies
     `zeroSlicePolyakov1 (spatialCenterFlip1 L U) = - zeroSlicePolyakov1 U`, forcing
     `wilsonExpectation 2 L β zeroSlicePolyakov1 = 0` and unconditional strict variance positivity
     `0 < sliceConnectedCorrelator 2 L β zeroSlicePolyakov1 0` for **all** `L` and **all** `β ∈ ℝ`
     (discharging `hc0_pos` unconditionally).

2. **Unconditional Strict Positivity of All Physical Transfer Eigenvalues, `dim ≥ 2` Excited
   Sector Existence, Continuous Gauge-Invariant Eigenfunctions, & `0 < temporalDoublingDefect`
   (`su2_physicalTransfer_allEigenvalues_pos_and_exists_excited`,
   `su2_temporalDoublingDefect_pos`)**:
   - Uses `spatialPhysicalWilsonTransfer_strict` to prove `0 < lam j` for **every** basis
     eigenstate `e j` when `β > 0`, and `coe_spatialPhysicalWilsonTransfer` + `gaussContinuous` to
     extract an exact continuous slice-gauge-invariant eigenfunction representative
     `Φ j : C(SliceSpace S 2, ℂ)` with `(e j).1 = sliceToLp (Φ j)`.
   - Exhibits two nonzero orthogonal vectors (`sliceToLp 1` and the center-odd spatial slice
     Polyakov loop `sliceToLp slicePolyakov1Cont`) inside `gaugeFixed (S := S) (N := 2)` to prove
     `∃ j₁ ≠ j₀` on every 3D spatial torus `S` (`S j ≥ 1`), yielding unconditional strict
     positivity `0 < temporalDoublingDefect 2 S T β` for **every** `S`, **every** `T ≥ 1`, and
     **every** `β > 0`.

3. **Unconditional `O := zeroSlicePolyakov1` Specialization of Lag-2 Non-Collapse**:
   - Discharges `hO`, `hO_cont`, and `hc0_pos` simultaneously in
     `su2_finiteTorus_twoLoop_massGap_and_nonCollapse_of_lagTwoDiffSq`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology InnerProductSpace
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace ENNReal

attribute [local instance 10000] _root_.TruthMines.Core.MeasureTheory.GaugeTheory.instMeasurableSpaceSUN

private instance instNeZeroTwoMulCtr (n : ℕ) [NeZero n] : NeZero (2 * n) :=
  ⟨by have := NeZero.ne n; omega⟩

/-! ## Section 1: Strict Integral Positivity on Compact Open-Positive Probability Spaces & `SU(2)` Center Algebra -/

/-- Strictly positive integral of any nonnegative continuous real function on a compact space with
`[μ.IsOpenPosMeasure]` (`[IsFiniteMeasure μ]`) that is strictly positive at one point `x₀`. -/
private theorem integral_pos_of_continuous_nonneg_of_pos_at
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f : X → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (x₀ : X) (hx₀ : 0 < f x₀) :
    0 < ∫ x, f x ∂μ := by
  set c := f x₀ / 2
  have hc_pos : 0 < c := half_pos hx₀
  let Ω : Set X := {x : X | c < f x}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const hf_cont
  have hΩ_ne : Ω.Nonempty := ⟨x₀, half_lt_self hx₀⟩
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hμΩ_ne : μ Ω ≠ 0 := hΩ_open.measure_ne_zero μ hΩ_ne
  have hμΩ_top : μ Ω ≠ ⊤ := measure_ne_top μ Ω
  have hμΩ_real_pos : 0 < μ.real Ω :=
    ENNReal.toReal_pos hμΩ_ne hμΩ_top
  have hint_f : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub_int : ∫ x in Ω, c ∂μ ≤ ∫ x in Ω, f x ∂μ :=
    setIntegral_mono_on (integrableOn_const hμΩ_top) hint_f.integrableOn hΩ_meas
      (fun x hx => le_of_lt hx)
  have hset_le : ∫ x in Ω, f x ∂μ ≤ ∫ x, f x ∂μ :=
    setIntegral_le_integral hint_f (Eventually.of_forall hf_nn)
  have hconst_eq : (∫ _x in Ω, c ∂μ) = μ.real Ω * c := by
    simp [Measure.real, smul_eq_mul]
  linarith [mul_pos hμΩ_real_pos hc_pos]

private theorem su2CenterNegOne_mul_comm (A : SUN 2) :
    su2CenterNegOne * A = A * su2CenterNegOne := by
  apply Subtype.ext
  change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * A.1 = A.1 * (-(1 : Matrix (Fin 2) (Fin 2) ℂ))
  simp

private theorem su2CenterNegOne_mul_self :
    su2CenterNegOne * su2CenterNegOne = (1 : SUN 2) := by
  apply Subtype.ext
  change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
  simp

private theorem su2CenterMask_conj_cancel (m A B : SUN 2)
    (hm : m = 1 ∨ m = su2CenterNegOne) :
    (m * A) * (m * B)⁻¹ = A * B⁻¹ := by
  rcases hm with rfl | rfl
  · simp
  · apply Subtype.ext
    change ((-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * A.1) *
        ((su2CenterNegOne * B)⁻¹).1 = A.1 * (B⁻¹).1
    have hinv : ((su2CenterNegOne * B)⁻¹ : SUN 2) = B⁻¹ * su2CenterNegOne := by
      rw [_root_.mul_inv_rev]
      have h1 : su2CenterNegOne⁻¹ = su2CenterNegOne :=
        inv_eq_of_mul_eq_one_right su2CenterNegOne_mul_self
      rw [h1]
    rw [hinv, ← su2CenterNegOne_mul_comm (B⁻¹)]
    change (-(1 : Matrix (Fin 2) (Fin 2) ℂ) * A.1) *
        (-(1 : Matrix (Fin 2) (Fin 2) ℂ) * (B⁻¹).1) = A.1 * (B⁻¹).1
    simp

private theorem trace_su2CenterNegOne_mul (A : SUN 2) :
    ((su2CenterNegOne * A).1.trace) = -(A.1.trace) := by
  change ((-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * A.1).trace = -(A.1.trace)
  simp


/-! ## Section 2: 4D `'t Hooft` Spatial Center Flip & Zero-Slice Spatial Polyakov Loop Witness -/

/-- Center mask equal to `-I₂` on spatial axis-1 links crossing the hyperplane `x₁ = 0` and `+I₂`
everywhere else. -/
def spatialCenterMask1 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (e : Link4D L) : SUN 2 :=
  if e.2 = 1 ∧ e.1 1 = 0 then su2CenterNegOne else 1

/-- Haar-preserving 4D `'t Hooft` spatial center flip on `GaugeConfig 2 L`. -/
noncomputable def spatialCenterFlip1 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    GaugeConfig 2 L ≃ᵐ GaugeConfig 2 L :=
  _root_.TruthMines.Core.MeasureTheory.GaugeTheory.leftRightMulPiEquiv
    (spatialCenterMask1 L) (fun _ => (1 : SUN 2))

theorem spatialCenterFlip1_apply {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (e : Link4D L) :
    spatialCenterFlip1 L U e = spatialCenterMask1 L e * U e := by
  change spatialCenterMask1 L e * U e * 1 = _
  exact mul_one _

theorem measurePreserving_spatialCenterFlip1 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    MeasurePreserving (spatialCenterFlip1 L) (configHaar 2 L) (configHaar 2 L) := by
  rw [configHaar_eq_core]
  exact _root_.TruthMines.Core.MeasureTheory.GaugeTheory.measurePreserving_leftRightMulPiEquiv
    (spatialCenterMask1 L) (fun _ => (1 : SUN 2))

/-- Every 4D plaquette holonomy is strictly invariant under `spatialCenterFlip1 L`. -/
theorem plaquetteHolonomy_spatialCenterFlip1 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L)
    (p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy (spatialCenterFlip1 L U) p =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  have hne : μ ≠ ν := ne_of_lt hμν
  have hm_μ : spatialCenterMask1 L (shiftSite x ν, μ) = spatialCenterMask1 L (x, μ) := by
    unfold spatialCenterMask1
    by_cases hμ1 : μ = 1
    · subst hμ1
      have hν1 : (1 : Fin 4) ≠ ν := hne
      have hsh : (shiftSite x ν) 1 = x 1 := by
        simp [shiftSite, Function.update_of_ne hν1]
      simp [hsh]
    · simp [hμ1]
  have hm_ν : spatialCenterMask1 L (shiftSite x μ, ν) = spatialCenterMask1 L (x, ν) := by
    unfold spatialCenterMask1
    by_cases hν1 : ν = 1
    · subst hν1
      have hμ1 : (1 : Fin 4) ≠ μ := Ne.symm hne
      have hsh : (shiftSite x μ) 1 = x 1 := by
        simp [shiftSite, Function.update_of_ne hμ1]
      simp [hsh]
    · simp [hν1]
  have hcent : ∀ e : Link4D L,
      spatialCenterMask1 L e = 1 ∨ spatialCenterMask1 L e = su2CenterNegOne := by
    intro e; unfold spatialCenterMask1; split_ifs <;> simp
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
  change spatialCenterFlip1 L U (x, μ) *
      spatialCenterFlip1 L U (shiftSite x μ, ν) *
      (spatialCenterFlip1 L U (shiftSite x ν, μ))⁻¹ *
      (spatialCenterFlip1 L U (x, ν))⁻¹ =
    U (x, μ) * U (shiftSite x μ, ν) * (U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹
  rw [spatialCenterFlip1_apply, spatialCenterFlip1_apply,
    spatialCenterFlip1_apply, spatialCenterFlip1_apply, hm_μ, hm_ν]
  set m1 := spatialCenterMask1 L (x, μ)
  set m2 := spatialCenterMask1 L (x, ν)
  have hm2_comm : ∀ X : SUN 2, m2 * X = X * m2 := by
    intro X
    rcases (show m2 = 1 ∨ m2 = su2CenterNegOne from hcent (x, ν)) with h1 | h2
    · rw [h1]; simp
    · rw [h2]; exact su2CenterNegOne_mul_comm X
  have hmid : (m2 * U (shiftSite x μ, ν)) * (m1 * U (shiftSite x ν, μ))⁻¹ * (m2 * U (x, ν))⁻¹ =
      U (shiftSite x μ, ν) * ((m1 * U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹) := by
    have h2inv : (m2 * U (x, ν))⁻¹ = (U (x, ν))⁻¹ * m2⁻¹ := _root_.mul_inv_rev m2 (U (x, ν))
    have hm2_self : m2 * m2⁻¹ = 1 := mul_inv_cancel m2
    calc (m2 * U (shiftSite x μ, ν)) * (m1 * U (shiftSite x ν, μ))⁻¹ * (m2 * U (x, ν))⁻¹
        = U (shiftSite x μ, ν) * m2 * (m1 * U (shiftSite x ν, μ))⁻¹ * ((U (x, ν))⁻¹ * m2⁻¹) := by
            rw [hm2_comm (U (shiftSite x μ, ν)), h2inv]
      _ = U (shiftSite x μ, ν) * (m2 * ((m1 * U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹)) * m2⁻¹ := by
            group
      _ = U (shiftSite x μ, ν) * (((m1 * U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹) * (m2 * m2⁻¹)) := by
            rw [hm2_comm ((m1 * U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹)]
            group
      _ = U (shiftSite x μ, ν) * ((m1 * U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹) := by
            rw [hm2_self, mul_one]
  have hm1_comm : ∀ X : SUN 2, m1 * X = X * m1 := by
    intro X
    rcases (show m1 = 1 ∨ m1 = su2CenterNegOne from hcent (x, μ)) with h1 | h2
    · rw [h1]; simp
    · rw [h2]; exact su2CenterNegOne_mul_comm X
  calc (m1 * U (x, μ)) * (m2 * U (shiftSite x μ, ν)) *
        (m1 * U (shiftSite x ν, μ))⁻¹ * (m2 * U (x, ν))⁻¹
      = (m1 * U (x, μ)) * ((m2 * U (shiftSite x μ, ν)) *
          (m1 * U (shiftSite x ν, μ))⁻¹ * (m2 * U (x, ν))⁻¹) := by group
    _ = (m1 * U (x, μ)) * (U (shiftSite x μ, ν) *
          ((m1 * U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹)) := by rw [hmid]
    _ = U (x, μ) * (m1 * U (shiftSite x μ, ν)) *
          (m1 * U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹ := by
          rw [hm1_comm (U (x, μ))]
          group
    _ = U (x, μ) * ((m1 * U (shiftSite x μ, ν)) * (m1 * U (shiftSite x ν, μ))⁻¹) *
          (U (x, ν))⁻¹ := by group
    _ = U (x, μ) * (U (shiftSite x μ, ν) * (U (shiftSite x ν, μ))⁻¹) * (U (x, ν))⁻¹ := by
          rw [su2CenterMask_conj_cancel m1 _ _ (hcent (x, μ))]
    _ = U (x, μ) * U (shiftSite x μ, ν) * (U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹ := by group

theorem boltzmannWeight_spatialCenterFlip1 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig 2 L) :
    boltzmannWeight β (spatialCenterFlip1 L U) = boltzmannWeight β U := by
  have hcore :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β (spatialCenterFlip1 L U) =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β U := by
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction
    simp_rw [plaquetteHolonomy_spatialCenterFlip1 U]
  exact hcore

/-- Zero-slice spatial Polyakov loop `Re Tr (∏_{k=0}^{L₁ - 1} U((0, k, 0, 0), 1)) / 2 ∈ [-1, 1]`
winding once around spatial axis `1` on time slice `t = 0`. -/
noncomputable def zeroSlicePolyakov1 {L : Fin 4 → ℕ} (U : GaugeConfig 2 L) : ℝ :=
  ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
    U 1 (L 1) (0 : Site4D L)).1.trace.re) / 2

theorem continuous_zeroSlicePolyakov1 {L : Fin 4 → ℕ} :
    Continuous (zeroSlicePolyakov1 (L := L)) := by
  unfold zeroSlicePolyakov1
  have hsh : ∀ (n : ℕ) (z : Site4D L),
      Continuous (fun U : GaugeConfig 2 L =>
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy U 1 n z) := by
    intro n
    induction n with
    | zero => intro _; exact continuous_const
    | succ k ih =>
        intro z
        unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        exact (continuous_apply (z, (1 : Fin 4))).mul (ih _)
  have htr : Continuous (fun U : GaugeConfig 2 L =>
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        U 1 (L 1) (0 : Site4D L)).1.trace.re)) := by
    have hsum : (fun U : GaugeConfig 2 L =>
        ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
          U 1 (L 1) (0 : Site4D L)).1.trace.re)) =
        fun U => ∑ i : Fin 2,
          (((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
            U 1 (L 1) (0 : Site4D L)).1 i i).re) := by
      funext U
      change Complex.reAddGroupHom (∑ i : Fin 2, _) = _
      exact map_sum Complex.reAddGroupHom _ _
    rw [hsum]
    refine continuous_finsetSum _ fun i _ => ?_
    have hentry : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i i) :=
      (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (hentry.comp (continuous_subtype_val.comp (hsh (L 1) 0)))
  exact htr.div_const 2

theorem zeroSlicePolyakov1_gaugeTransform {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (g : Site4D L → SUN 2) (U : GaugeConfig 2 L) :
    zeroSlicePolyakov1 (gaugeTransform g U) = zeroSlicePolyakov1 U := by
  unfold zeroSlicePolyakov1
  have hgt_eq : gaugeTransform g U =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g U := rfl
  have hwrap :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN (0 : Site4D L) 1 (L 1) = 0 := by
    funext ν
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_coord]
    by_cases hν : ν = 1
    · subst hν
      simp
    · simp [hν]
  have hhol :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
          (gaugeTransform g U) 1 (L 1) (0 : Site4D L) =
        g 0 *
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy U 1 (L 1) 0 *
          (g 0)⁻¹ := by
    rw [hgt_eq,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy_gaugeTransform, hwrap]
  have htr :
      ((g 0 *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy U 1 (L 1) 0 *
        (g 0)⁻¹).1.trace) =
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy U 1 (L 1) 0).1.trace := by
    have hinv : ((g 0)⁻¹ : SUN 2).1 * (g 0).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (g 0))
    change Matrix.trace ((g 0).1 * _ * ((g 0)⁻¹).1) = _
    rw [Matrix.trace_mul_cycle, hinv, Matrix.one_mul]
  rw [hhol, congrArg Complex.re htr]

theorem isZeroSliceSpatialObservable_zeroSlicePolyakov1 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    IsZeroSliceSpatialObservable (zeroSlicePolyakov1 (L := L)) := by
  intro U V hUV
  unfold zeroSlicePolyakov1
  have haux : ∀ (n : ℕ) (x : Site4D L), x 0 = 0 →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy U 1 n x =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy V 1 n x := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro x hx0
        unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        have h1 : U (x, 1) = V (x, 1) := hUV (x, 1) (show (1 : Fin 4) ≠ 0 by decide) hx0
        have hsh0 : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x 1) 0 = 0 := by
          simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite, hx0]
        rw [h1, ih _ hsh0]
  rw [haux (L 1) 0 rfl]

private theorem shiftSite_shiftSiteN_local {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) (μ : Fin 4) (n : ℕ) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN x μ n) μ =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN x μ (n + 1) := by
  induction n generalizing x with
  | zero =>
      rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_succ x μ 0,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_zero,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_zero]
  | succ k ih =>
      rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_succ x μ k,
        ih (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ)]
      exact (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_succ x μ (k + 1)).symm

private theorem straightHolonomy_spatialCenterFlip1_tail {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) :
    ∀ (k : ℕ) (m : ℕ), 1 ≤ m → m + k ≤ L 1 →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
          (spatialCenterFlip1 L U) 1 k
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN (0 : Site4D L) 1 m) =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy U 1 k
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN (0 : Site4D L) 1 m) := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ r ih =>
      intro m hm1 hmk
      unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
      set xm := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN (0 : Site4D L) 1 m
      have hxm1_ne : xm 1 ≠ 0 := by
        have hc : xm 1 = (m : ZMod (L 1)) := by
          dsimp only [xm]
          rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_coord]
          simp
        rw [hc]
        intro hz
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega
      have hflip_link : spatialCenterFlip1 L U (xm, 1) = U (xm, 1) := by
        rw [spatialCenterFlip1_apply]
        unfold spatialCenterMask1
        simp [hxm1_ne]
      have hsh_eq :
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite xm 1 =
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN (0 : Site4D L) 1 (m + 1) :=
        shiftSite_shiftSiteN_local (0 : Site4D L) 1 m
      rw [hflip_link, hsh_eq, ih (m + 1) (by omega) (by omega)]

/-- Exact center-odd negation `zeroSlicePolyakov1 (spatialCenterFlip1 L U) = - zeroSlicePolyakov1 U`. -/
theorem zeroSlicePolyakov1_spatialCenterFlip1 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) :
    zeroSlicePolyakov1 (spatialCenterFlip1 L U) = -zeroSlicePolyakov1 U := by
  have hL1_pos : 1 ≤ L 1 := NeZero.pos (L 1)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, L 1 = k + 1 := ⟨L 1 - 1, by omega⟩
  have hhol :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
          (spatialCenterFlip1 L U) 1 (L 1) (0 : Site4D L) =
        su2CenterNegOne *
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy U 1 (L 1) 0 := by
    rw [hk]
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
    have h0 : spatialCenterFlip1 L U (0, 1) = su2CenterNegOne * U (0, 1) := by
      rw [spatialCenterFlip1_apply]
      unfold spatialCenterMask1
      simp
    have hsh1 :
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite (0 : Site4D L) 1 =
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN (0 : Site4D L) 1 1 := by
      simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_zero] using
        shiftSite_shiftSiteN_local (0 : Site4D L) 1 0
    rw [h0, hsh1, straightHolonomy_spatialCenterFlip1_tail U k 1 (le_refl 1) (by omega),
      mul_assoc]
  unfold zeroSlicePolyakov1
  rw [hhol, trace_su2CenterNegOne_mul]
  simp [neg_div]

/-- **Exact Vanishing Vacuum Expectation `𝔼_{2, L, β}[zeroSlicePolyakov1] = 0`** for all `L, β`. -/
theorem wilsonExpectation_zeroSlicePolyakov1_eq_zero
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    wilsonExpectation 2 L β (zeroSlicePolyakov1 (L := L)) = 0 := by
  unfold wilsonExpectation
  set I := ∫ U : GaugeConfig 2 L,
    zeroSlicePolyakov1 U * boltzmannWeight β U ∂(configHaar 2 L)
  have hmp := measurePreserving_spatialCenterFlip1 L
  have hcomp := hmp.integral_comp'
    (fun U : GaugeConfig 2 L => zeroSlicePolyakov1 U * boltzmannWeight β U)
  have hneg_fn :
      (fun U : GaugeConfig 2 L =>
        zeroSlicePolyakov1 (spatialCenterFlip1 L U) *
          boltzmannWeight β (spatialCenterFlip1 L U)) =
      fun U => -(zeroSlicePolyakov1 U * boltzmannWeight β U) := by
    funext U
    rw [zeroSlicePolyakov1_spatialCenterFlip1 U, boltzmannWeight_spatialCenterFlip1 β U, neg_mul]
  change (∫ U : GaugeConfig 2 L,
      zeroSlicePolyakov1 (spatialCenterFlip1 L U) *
        boltzmannWeight β (spatialCenterFlip1 L U) ∂(configHaar 2 L)) = I at hcomp
  rw [hneg_fn, integral_neg] at hcomp
  have hI0 : I = 0 := by linarith
  rw [hI0, zero_div]

/-- **Unconditional Strict Variance Positivity `0 < sliceConnectedCorrelator 2 L β zeroSlicePolyakov1 0`**:
Discharges `hc0_pos` on `wilsonMeasure 2 L β` for **every** periodic 4D torus `L` and **every**
coupling `β ∈ ℝ` without any small-coupling or Monte Carlo assumption. -/
theorem sliceConnectedCorrelator_zero_zeroSlicePolyakov1_pos
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    0 < sliceConnectedCorrelator 2 L β (zeroSlicePolyakov1 (L := L)) 0 := by
  unfold sliceConnectedCorrelator
  simp only [Nat.cast_zero, timeShiftConfig_zero,
    wilsonExpectation_zeroSlicePolyakov1_eq_zero L β, sub_zero]
  unfold wilsonExpectation
  have hZ_pos : 0 < partitionFunction 2 L β := partitionFunction_pos 2 L β
  refine div_pos ?_ hZ_pos
  have hcont : Continuous (fun U : GaugeConfig 2 L =>
      (zeroSlicePolyakov1 U * zeroSlicePolyakov1 U) * boltzmannWeight β U) :=
    (continuous_zeroSlicePolyakov1.mul continuous_zeroSlicePolyakov1).mul
      (continuous_boltzmannWeight β)
  have hnn : ∀ U : GaugeConfig 2 L,
      0 ≤ (zeroSlicePolyakov1 U * zeroSlicePolyakov1 U) * boltzmannWeight β U :=
    fun U => mul_nonneg (mul_self_nonneg _) (le_of_lt (boltzmannWeight_pos β U))
  have h1_hol :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        (fun _ : Link4D L => (1 : SUN 2)) 1 (L 1) (0 : Site4D L) = 1 := by
    have haux : ∀ (n : ℕ) (z : Site4D L),
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
          (fun _ : Link4D L => (1 : SUN 2)) 1 n z = 1 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
          intro z
          unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
          rw [ih, one_mul]
    exact haux (L 1) 0
  have h1_pol : zeroSlicePolyakov1 (fun _ : Link4D L => (1 : SUN 2)) = 1 := by
    unfold zeroSlicePolyakov1
    rw [h1_hol]
    change ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re) / 2 = 1
    simp [Matrix.trace]
  have h1_pos :
      0 < (zeroSlicePolyakov1 (fun _ : Link4D L => (1 : SUN 2)) *
            zeroSlicePolyakov1 (fun _ : Link4D L => (1 : SUN 2))) *
          boltzmannWeight β (fun _ : Link4D L => (1 : SUN 2)) := by
    rw [h1_pol, one_mul, one_mul]
    exact boltzmannWeight_pos β _
  have hopen_pos : Measure.IsOpenPosMeasure (configHaar 2 L) := by
    rw [configHaar_eq_core]; infer_instance
  exact integral_pos_of_continuous_nonneg_of_pos_at (configHaar 2 L) hcont hnn
    (fun _ => (1 : SUN 2)) h1_pos


/-! ## Section 3: Unconditional Strict Positivity of All `SU(2)` Physical Transfer Eigenvalues, `dim ≥ 2` Excited Sector, & `0 < temporalDoublingDefect` -/

/-- Complex continuous spatial Polyakov loop `Tr (∏_{k=0}^{S₀ - 1} V((0, k, 0, 0), 1))` on
`SliceSpace S 2`. -/
noncomputable def slicePolyakov1Cont (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] :
    C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S 2, ℂ) :=
  ⟨fun V =>
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift V)
        1 (S 0) 0).1.trace,
    by
      have hsh : ∀ (n : ℕ)
          (z : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths S)),
          Continuous (fun V :
              _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S 2 =>
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
              (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift V)
              1 n z) := by
        intro n
        induction n with
        | zero => intro _; exact continuous_const
        | succ k ih =>
            intro z
            unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
            exact ((continuous_apply (z, (1 : Fin 4))).comp
              _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.continuous_sliceLift).mul
              (ih _)
      have hsum : (fun V :
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S 2 =>
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift V)
            1 (S 0) 0).1.trace) =
          fun V => ∑ i : Fin 2,
            ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
              (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift V)
              1 (S 0) 0).1 i i) := by
        funext V; rfl
      rw [hsum]
      refine continuous_finsetSum _ fun i _ => ?_
      have hentry : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i i) :=
        (continuous_apply i).comp (continuous_apply i)
      exact hentry.comp (continuous_subtype_val.comp (hsh (S 0) 0))⟩

private theorem slicePolyakov1Cont_sliceGauge (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths S) → SUN 2)
    (V : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S 2) :
    slicePolyakov1Cont S
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
      slicePolyakov1Cont S V := by
  have hhol_eq : ∀ (n : ℕ)
      (z : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths S)),
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V))
          1 n z =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift V))
          1 n z := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
        intro z
        unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        have h1 :
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift
              (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V)
              (z, (1 : Fin 4)) =
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g
              (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift V)
              (z, (1 : Fin 4)) := by
          simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift,
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge]
        rw [h1, ih]
  have hwrap :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN
        (0 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths S))
        1 (S 0) = 0 := by
    funext ν
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_coord]
    by_cases hν : ν = 1
    · subst hν
      change (((0 : ZMod (S 0)) + ((S 0 : ℕ) : ZMod (S 0))) : ZMod (S 0)) = 0
      rw [zero_add, ZMod.natCast_self]
    · simp [hν]
  change (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V))
      1 (S 0) 0).1.trace = _
  rw [hhol_eq (S 0) 0,
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy_gaugeTransform, hwrap]
  have hinv : ((g 0)⁻¹ : SUN 2).1 * (g 0).1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel (g 0))
  change Matrix.trace ((g 0).1 * _ * ((g 0)⁻¹).1) = _
  rw [Matrix.trace_mul_cycle, hinv, Matrix.one_mul]
  rfl

/-- Two explicit nonzero orthogonal vectors (`sliceToLp 1` and `sliceToLp (slicePolyakov1Cont S)`)
in the physical Hilbert space `gaugeFixed (S := S) (N := 2)`. -/
theorem exists_two_orthogonal_nonzero_states_gaugeFixed_su2
    (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] :
    ∃ (u v : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
        (S := S) (N := 2)),
      u ≠ 0 ∧ v ≠ 0 ∧ ⟪u, v⟫_ℂ = 0 := by
  let X := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S 2
  let μ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sunProductHaar 2
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceLink S)
  let f_one : C(X, ℂ) := 1
  let f_pol : C(X, ℂ) := slicePolyakov1Cont S
  let u : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
      (S := S) (N := 2) :=
    ⟨_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceToLp f_one,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceToLp_mem_gaugeFixed_of_invariant
        f_one (fun _ _ => rfl)⟩
  let v : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
      (S := S) (N := 2) :=
    ⟨_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceToLp f_pol,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceToLp_mem_gaugeFixed_of_invariant
        f_pol (slicePolyakov1Cont_sliceGauge S)⟩
  have hinner_toLp : ∀ (a b : C(X, ℂ)),
      ⟪_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceToLp a,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceToLp b⟫_ℂ =
        ∫ V : X, star (a V) * b V ∂μ := by
    intro a b
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) a,
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) b] with V ha hb
    rw [ha, hb, RCLike.inner_apply, mul_comm]
    rfl
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h0 : ⟪u, u⟫_ℂ = 0 := by rw [hu0, inner_zero_left]
    have hprob : IsProbabilityMeasure μ := inferInstance
    have h1 : ⟪u, u⟫_ℂ = 1 := by
      change ⟪u.1, u.1⟫_ℂ = 1
      rw [hinner_toLp f_one f_one]
      have hfn : (fun V : X => star (f_one V) * f_one V) = fun _ => (1 : ℂ) := by
        funext _; simp [f_one]
      rw [hfn, MeasureTheory.integral_const]
      simp [Measure.real, measure_univ]
    exact one_ne_zero (h1.symm.trans h0)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : (⟪v, v⟫_ℂ).re = 0 := by rw [hv0, inner_zero_left, Complex.zero_re]
    have hvv : (⟪v, v⟫_ℂ).re = ∫ V : X, ‖f_pol V‖ ^ 2 ∂μ := by
      change (⟪v.1, v.1⟫_ℂ).re = _
      rw [hinner_toLp f_pol f_pol]
      have hre_int :
          (∫ V : X, star (f_pol V) * f_pol V ∂μ).re =
            ∫ V : X, (star (f_pol V) * f_pol V).re ∂μ := by
        exact (Complex.reCLM.integral_comp_comm
          ((f_pol.continuous.star.mul f_pol.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm
      rw [hre_int]
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      dsimp only
      change ((starRingEnd ℂ) (f_pol V) * f_pol V).re = ‖f_pol V‖ ^ 2
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h1_pol : f_pol (fun _ => (1 : SUN 2)) = 2 := by
      change (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift
          (fun _ => (1 : SUN 2))) 1 (S 0) 0).1.trace = 2
      have haux : ∀ (n : ℕ) (z : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths S)),
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift
              (fun _ => (1 : SUN 2))) 1 n z = 1 := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ k ih =>
            intro z
            unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
            have hl : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift
                (fun _ => (1 : SUN 2)) (z, (1 : Fin 4)) = 1 := by
              simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift]
            rw [hl, ih, one_mul]
      rw [haux (S 0) 0]
      change (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2
      simp [Matrix.trace]
    have hpos_at1 : (0 : ℝ) < ‖f_pol (fun _ => (1 : SUN 2))‖ ^ 2 := by
      rw [h1_pol]; norm_num
    have hpos_int : 0 < ∫ V : X, ‖f_pol V‖ ^ 2 ∂μ :=
      integral_pos_of_continuous_nonneg_of_pos_at μ
        ((continuous_norm.comp f_pol.continuous).pow 2)
        (fun _ => sq_nonneg _) (fun _ => (1 : SUN 2)) hpos_at1
    linarith
  have horth : ⟪u, v⟫_ℂ = 0 := by
    change ⟪u.1, v.1⟫_ℂ = 0
    rw [hinner_toLp f_one f_pol]
    have hsimp : (fun V : X => star (f_one V) * f_pol V) = fun V => f_pol V := by
      funext V; simp [f_one]
    rw [hsimp]
    -- Flip the single slice link e₀ = ((0, 0, 0, 0), 1) by su2CenterNegOne
    let e₀ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceLink S :=
      ⟨(0, (1 : Fin 4)), show (1 : Fin 4) ≠ 0 by decide⟩
    let mask : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceLink S → SUN 2 :=
      fun e => if e = e₀ then su2CenterNegOne else 1
    let flip := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.leftRightMulPiEquiv
      mask (fun _ => (1 : SUN 2))
    have hmp : MeasurePreserving flip μ μ :=
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.measurePreserving_leftRightMulPiEquiv
        mask (fun _ => (1 : SUN 2))
    -- Clean universally quantified tail lemma over V : X:
    have hflip_pol : ∀ V : X, f_pol (flip V) = -f_pol V := by
      intro V
      have htailV : ∀ (k m : ℕ), 1 ≤ m → m + k ≤ S 0 →
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift (flip V))
            1 k
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN 0 1 m) =
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift V)
            1 k
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN 0 1 m) := by
        intro k
        induction k with
        | zero => intro _ _ _; rfl
        | succ r ih =>
            intro m hm1 hmk
            unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
            set xm := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN
              (0 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
                (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths S))
              1 m
            have hxm_ne0 : xm ≠ 0 := by
              intro h0
              have hc : xm 1 = (m : ZMod (S 0)) := by
                dsimp only [xm]
                rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_coord]
                change ((0 : ZMod (S 0)) + (m : ZMod (S 0))) = (m : ZMod (S 0))
                exact zero_add _
              have h01 : (0 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
                  (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths S)) 1 =
                (0 : ZMod (S 0)) := rfl
              rw [h0, h01] at hc
              have hval := congrArg ZMod.val hc.symm
              rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
              omega
            have he_ne : (⟨(xm, (1 : Fin 4)), show (1 : Fin 4) ≠ 0 by decide⟩ :
                _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceLink S) ≠ e₀ := by
              intro heq
              exact hxm_ne0 (congrArg (fun q => q.1.1) heq)
            have hlink :
                _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift (flip V)
                  (xm, (1 : Fin 4)) =
                _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift V
                  (xm, (1 : Fin 4)) := by
              dsimp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift]
              rw [dite_eq_left (show (1 : Fin 4) ≠ 0 by decide),
                dite_eq_left (show (1 : Fin 4) ≠ 0 by decide)]
              change mask ⟨(xm, 1), show (1 : Fin 4) ≠ 0 by decide⟩ *
                  V ⟨(xm, 1), show (1 : Fin 4) ≠ 0 by decide⟩ * 1 =
                V ⟨(xm, 1), show (1 : Fin 4) ≠ 0 by decide⟩
              simp [mask, he_ne]
            have hsh_eq :
                _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite xm 1 =
                  _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN 0 1 (m + 1) :=
              shiftSite_shiftSiteN_local 0 1 m
            rw [hlink, hsh_eq, ih (m + 1) (by omega) (by omega)]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, S 0 = k + 1 := ⟨S 0 - 1, by have := NeZero.pos (S 0); omega⟩
      change (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift (flip V))
        1 (S 0) 0).1.trace = -(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift V)
        1 (S 0) 0).1.trace
      rw [hk]
      unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
      have h0_link :
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift (flip V)
            (0, (1 : Fin 4)) =
          su2CenterNegOne *
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift V
              (0, (1 : Fin 4)) := by
        dsimp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLift]
        rw [dite_eq_left (show (1 : Fin 4) ≠ 0 by decide),
          dite_eq_left (show (1 : Fin 4) ≠ 0 by decide)]
        change mask e₀ * V e₀ * 1 = su2CenterNegOne * V e₀
        simp [mask]
      have hsh1 :
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite
            (0 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
              (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths S)) 1 =
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN 0 1 1 := by
        simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_zero] using
          shiftSite_shiftSiteN_local
            (0 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
              (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths S)) 1 0
      rw [h0_link, hsh1, htailV k 1 (le_refl 1) (by omega), mul_assoc, trace_su2CenterNegOne_mul]
    have hcomp := hmp.integral_comp' (fun V : X => f_pol V)
    change (∫ V : X, f_pol (flip V) ∂μ) = ∫ V : X, f_pol V ∂μ at hcomp
    simp_rw [hflip_pol] at hcomp
    rw [integral_neg] at hcomp
    have hre0 : (∫ V : X, f_pol V ∂μ).re = 0 := by
      have := congrArg Complex.re hcomp; simp at this; linarith
    have him0 : (∫ V : X, f_pol V ∂μ).im = 0 := by
      have := congrArg Complex.im hcomp; simp at this; linarith
    exact Complex.ext hre0 him0
  exact ⟨u, v, hu_ne, hv_ne, horth⟩

private theorem exists_ne_of_two_orthogonal_nonzero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (e : HilbertBasis ι ℂ H) (j₀ : ι)
    {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) (horth : ⟪u, v⟫_ℂ = 0) :
    ∃ j₁ : ι, j₁ ≠ j₀ := by
  by_contra hall
  push Not at hall
  have hspan : ∀ w : H, w = (e.repr w j₀) • e j₀ := by
    intro w
    have hsum1 : HasSum (fun j : ι => (e.repr w j) • e j) w := e.hasSum_repr w
    have hsum2 : HasSum (fun j : ι => (e.repr w j) • e j)
        (∑ j ∈ ({j₀} : Finset ι), (e.repr w j) • e j) :=
      hasSum_sum_of_ne_finset_zero fun j hj => False.elim (hj ( Finset.mem_singleton.mpr (hall j)))
    have heq := hsum1.unique hsum2
    simpa using heq
  have hu_eq := hspan u
  have hv_eq := hspan v
  have hcu_ne : e.repr u j₀ ≠ 0 := fun h0 => hu (by rw [hu_eq, h0, zero_smul])
  have hcv_ne : e.repr v j₀ ≠ 0 := fun h0 => hv (by rw [hv_eq, h0, zero_smul])
  have hinner : ⟪u, v⟫_ℂ = star (e.repr u j₀) * e.repr v j₀ := by
    calc ⟪u, v⟫_ℂ
        = ⟪(e.repr u j₀) • e j₀, (e.repr v j₀) • e j₀⟫_ℂ := by
            nth_rw 1 [hu_eq]; nth_rw 1 [hv_eq]
      _ = star (e.repr u j₀) * (e.repr v j₀ * ⟪e j₀, e j₀⟫_ℂ) := by
            rw [inner_smul_left, inner_smul_right]; rfl
      _ = star (e.repr u j₀) * e.repr v j₀ := by
            rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j₀]; simp
  rw [horth] at hinner
  rcases mul_eq_zero.mp hinner.symm with h1 | h2
  · exact hcu_ne (star_eq_zero.mp h1)
  · exact hcv_ne h2

/-- **Unconditional Strict Positivity of All `SU(2)` Physical Transfer Eigenvalues, Continuous
Gauge-Invariant Eigenfunctions, & Existence of Global First Excited Eigenstate**:
For every 3D spatial torus `S` (`S j ≥ 1`) and every `β > 0`, `spatialPhysicalWilsonTransfer β`
on `gaugeFixed (S := S) (N := 2)` admits an orthonormal eigenbasis `e : HilbertBasis ι ℂ ...` such
that:
1. `0 < lam j` for **every** `j : ι` (`spatialPhysicalWilsonTransfer_strict`),
2. Every `(e j).1` equals `sliceToLp (Φ j)` for an explicit continuous slice-gauge-invariant
   function `Φ j : C(SliceSpace S 2, ℂ)`,
3. There exist a global ground state `j₀` and a distinct global first excited state `j₁ ≠ j₀`
   with `0 < lam j₁ ≤ lam j₀` and `∀ j ≠ j₀, lam j ≤ lam j₁`. -/
theorem su2_physicalTransfer_allEigenvalues_pos_and_exists_excited
    (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] {β : ℝ} (hβ : 0 < β) :
    ∃ (ι : Type)
      (e : HilbertBasis ι ℂ
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
          (S := S) (N := 2)))
      (lam : ι → ℝ)
      (Φ : ι → C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S 2, ℂ))
      (j₀ j₁ : ι),
      j₁ ≠ j₀ ∧
      (∀ j : ι, 0 < lam j) ∧
      (∀ j : ι, lam j ≤ lam j₀) ∧
      (∀ j : ι, j ≠ j₀ → lam j ≤ lam j₁) ∧
      (∀ j : ι,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
          (S := S) (N := 2) β (e j) = (lam j : ℂ) • e j) ∧
      (∀ j : ι,
        ((e j).1 :
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.WilsonLinkL2 2
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceLink S)) =
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceToLp (Φ j)) ∧
      (∀ (j : ι) g V,
        Φ j (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
          Φ j V) ∧
      (∀ (T : ℕ) [NeZero T],
        HasSum (fun j : ι => (lam j) ^ T) (partitionFunction 2 (timeSpaceDim T S) β)) := by
  classical
  obtain ⟨ι, e, lam, j₀, _, hj₀_pos, hj₀_max, heig, hsum⟩ :=
    exists_max_eigenvalue_spatialPhysicalWilsonTransfer 2 S (le_of_lt hβ)
  have hlam_pos : ∀ j : ι, 0 < lam j := by
    intro j
    have hstrict :=
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer_strict
        (S := S) (N := 2) hβ (e.orthonormal.ne_zero j)
    have hinner_eig :
        ⟪e j,
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
            (S := S) (N := 2) β (e j)⟫_ℂ = (lam j : ℂ) := by
      rw [heig j, Submodule.coe_inner, Submodule.coe_smul, inner_smul_right,
        inner_self_eq_norm_sq_to_K, Submodule.norm_coe, e.orthonormal.1 j]
      simp
    rw [hinner_eig, Complex.ofReal_re] at hstrict
    exact hstrict
  obtain ⟨u, v, hu, hv, horth⟩ := exists_two_orthogonal_nonzero_states_gaugeFixed_su2 S
  obtain ⟨j_other, hj_other⟩ := exists_ne_of_two_orthogonal_nonzero e j₀ hu hv horth
  -- Attain global maximum among {j | j ≠ j₀} using summability of lam^1 = Z(1, S)
  have hsum1 : Summable (fun j : ι => (lam j) ^ (1 : ℕ)) := (hsum 1).summable
  have hsum_lam : Summable lam := by simpa using hsum1
  let f_exc : ι → ℝ := fun j => if j = j₀ then 0 else lam j
  have hf_nn : ∀ j : ι, 0 ≤ f_exc j := fun j => by
    dsimp only [f_exc]; split_ifs
    · exact le_rfl
    · exact le_of_lt (hlam_pos j)
  have hf_le : ∀ j : ι, f_exc j ≤ lam j := fun j => by
    dsimp only [f_exc]; split_ifs
    · exact le_of_lt (hlam_pos j)
    · exact le_rfl
  have hf_summable : Summable f_exc := Summable.of_nonneg_of_le hf_nn hf_le hsum_lam
  have hf_tsum_pos : 0 < ∑' j : ι, f_exc j := by
    have hge : f_exc j_other ≤ ∑' j : ι, f_exc j :=
      hf_summable.le_tsum j_other (fun k _ => hf_nn k)
    have hpos_other : 0 < f_exc j_other := by
      simp [f_exc, hj_other, hlam_pos j_other]
    exact lt_of_lt_of_le hpos_other hge
  obtain ⟨j₁, hj₁_pos, hj₁_max⟩ := exists_max_of_summable_of_tsum_pos hf_nn hf_summable hf_tsum_pos
  have hj₁_ne : j₁ ≠ j₀ := by
    intro h0; subst h0; simp [f_exc] at hj₁_pos
  have hj₁_bound : ∀ j : ι, j ≠ j₀ → lam j ≤ lam j₁ := by
    intro j hj
    have h := hj₁_max j
    simpa [f_exc, hj, hj₁_ne] using h
  -- Construct exact continuous slice-gauge-invariant eigenfunctions Φ j
  let Φ_raw : ι → C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S 2, ℂ) :=
    fun j =>
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaussContinuous
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.wilsonTransferContinuous
          β (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceWeight β) (e j).1)
  let Φ : ι → C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S 2, ℂ) :=
    fun j => (((lam j)⁻¹ : ℝ) : ℂ) • Φ_raw j
  have hΦ_toLp : ∀ j : ι,
      ((e j).1 :
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.WilsonLinkL2 2
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceLink S)) =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceToLp (Φ j) := by
    intro j
    have hcoe :=
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.coe_spatialPhysicalWilsonTransfer
        (S := S) (N := 2) β (e j)
    rw [heig j] at hcoe
    change ((lam j : ℂ) • (e j).1) =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceToLp (Φ_raw j) at hcoe
    dsimp only [Φ]
    rw [map_smul, ← hcoe, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (ne_of_gt (hlam_pos j)), Complex.ofReal_one, one_smul]
  have hΦ_gauge : ∀ (j : ι) g V,
      Φ j (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        Φ j V := by
    intro j g V
    dsimp only [Φ, Φ_raw]
    simp only [ContinuousMap.smul_apply]
    congr 1
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaussContinuous_apply,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaussContinuous_apply]
    let μG := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.vertexHaar S 2
    let eR := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.leftRightMulPiEquiv
      (fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths S) => (1 : SUN 2))
      (fun i => g i)
    have hmpR : MeasurePreserving eR μG μG :=
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.measurePreserving_leftRightMulPiEquiv _ _
    rw [← hmpR.integral_comp' (fun h =>
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.wilsonTransferContinuous
        β (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceWeight β) (e j).1
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge h V))]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    dsimp only
    have hmul_g :
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge (eR h) V =
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge h
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) := by
      funext el
      simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge_apply,
        eR, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.leftRightMulPiEquiv]
      change (1 * h el.1.1 * g el.1.1) * V el *
          (1 * h (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite el.1.1 el.1.2) *
            g (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite el.1.1 el.1.2))⁻¹ = _
      group
    rw [hmul_g]
  exact ⟨ι, e, lam, Φ, j₀, j₁, hj₁_ne, hlam_pos, hj₀_max, hj₁_bound, heig,
    hΦ_toLp, hΦ_gauge, hsum⟩

/-- **Unconditional Strict Positivity `0 < temporalDoublingDefect 2 S T β` for Every `β > 0`**:
On every 3D spatial torus `S` (`S j ≥ 1`), every temporal extent `T ≥ 1`, and every positive
coupling `β > 0`, `(partitionFunction 2 (timeSpaceDim (2 * T) S) β) <
(partitionFunction 2 (timeSpaceDim T S) β) ^ 2` and `0 < temporalDoublingDefect 2 S T β`. -/
theorem su2_temporalDoublingDefect_pos
    (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (T : ℕ) [NeZero T] {β : ℝ} (hβ : 0 < β) :
    0 < temporalDoublingDefect 2 S T β := by
  classical
  obtain ⟨ι, _, lam, _, j₀, j₁, hj₁_ne, hlam_pos, _, _, _, _, _, hsum⟩ :=
    su2_physicalTransfer_allEigenvalues_pos_and_exists_excited S hβ
  have hZ_T := hsum T
  have hZ_2T := hsum (2 * T)
  let c : ι → ℝ := fun j => (lam j) ^ T
  have hc_pos : ∀ j : ι, 0 < c j := fun j => pow_pos (hlam_pos j) T
  have hc_nn : ∀ j : ι, 0 ≤ c j := fun j => le_of_lt (hc_pos j)
  have hsum_c : HasSum c (partitionFunction 2 (timeSpaceDim T S) β) := hZ_T
  have hfn2 : (fun j : ι => (lam j) ^ (2 * T)) = fun j => (c j) ^ 2 := by
    funext j; dsimp only [c]; rw [← pow_mul, mul_comm]
  have hsum_c2 : HasSum (fun j : ι => (c j) ^ 2)
      (partitionFunction 2 (timeSpaceDim (2 * T) S) β) := hfn2 ▸ hZ_2T
  -- Separate the strict cross term 2 * c j₀ * c j₁ > 0 on {j₀, j₁}
  have hpair_gap : ∀ F : Finset ι, j₀ ∈ F → j₁ ∈ F →
      (∑ j ∈ F, (c j) ^ 2) + 2 * c j₀ * c j₁ ≤ (∑ j ∈ F, c j) ^ 2 := by
    intro F hj₀F hj₁F
    let P : Finset ι := {j₀, j₁}
    have hP_sub : P ⊆ F := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hj₀F
      · rw [Finset.mem_singleton.mp hx1]; exact hj₁F
    have hsplit1 : (∑ j ∈ F, c j) = (∑ j ∈ P, c j) + ∑ j ∈ F \ P, c j := by
      rw [← Finset.sum_sdiff hP_sub, add_comm]
    have hsplit2 : (∑ j ∈ F, (c j) ^ 2) = (∑ j ∈ P, (c j) ^ 2) + ∑ j ∈ F \ P, (c j) ^ 2 := by
      rw [← Finset.sum_sdiff hP_sub, add_comm]
    have hP_sum : (∑ j ∈ P, c j) = c j₀ + c j₁ := Finset.sum_pair hj₁_ne.symm
    have hP_sq : (∑ j ∈ P, (c j) ^ 2) = (c j₀) ^ 2 + (c j₁) ^ 2 :=
      Finset.sum_pair hj₁_ne.symm
    have hrest_sq : (∑ j ∈ F \ P, (c j) ^ 2) ≤ (∑ j ∈ F \ P, c j) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hc_nn j
    have hrest_nn : 0 ≤ ∑ j ∈ F \ P, c j := Finset.sum_nonneg fun j _ => hc_nn j
    have hP_nn : 0 ≤ c j₀ + c j₁ := add_nonneg (hc_nn j₀) (hc_nn j₁)
    have hcross_nn : 0 ≤ 2 * (c j₀ + c j₁) * (∑ j ∈ F \ P, c j) := by positivity
    rw [hsplit1, hsplit2, hP_sum, hP_sq]
    nlinarith
  have hev : ∀ᶠ F : Finset ι in atTop,
      (∑ j ∈ F, (c j) ^ 2) + 2 * c j₀ * c j₁ ≤ (∑ j ∈ F, c j) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop ({j₀, j₁} : Finset ι)] with F hF
    exact hpair_gap F (hF (by simp)) (hF (by simp))
  have hlim_le :
      partitionFunction 2 (timeSpaceDim (2 * T) S) β + 2 * c j₀ * c j₁ ≤
        (partitionFunction 2 (timeSpaceDim T S) β) ^ 2 :=
    le_of_tendsto_of_tendsto (hsum_c2.add_const (2 * c j₀ * c j₁)) (hsum_c.pow 2) hev
  have hstrict_Z :
      partitionFunction 2 (timeSpaceDim (2 * T) S) β <
        (partitionFunction 2 (timeSpaceDim T S) β) ^ 2 := by
    have hcross_pos : 0 < 2 * c j₀ * c j₁ := by positivity [hc_pos j₀, hc_pos j₁]
    linarith
  have hZ2_pos : 0 < partitionFunction 2 (timeSpaceDim (2 * T) S) β :=
    partitionFunction_pos 2 (timeSpaceDim (2 * T) S) β
  have hlog_lt :
      Real.log (partitionFunction 2 (timeSpaceDim (2 * T) S) β) <
        Real.log ((partitionFunction 2 (timeSpaceDim T S) β) ^ 2) :=
    Real.log_lt_log hZ2_pos hstrict_Z
  rw [Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  unfold temporalDoublingDefect
  linarith


/-! ## Section 4: Unconditional `zeroSlicePolyakov1` Specialization of Calibrated Lag-2 Non-Collapse -/

/-- **Calibrated Two-Loop Mass-Gap & Continuum Positive-Time Non-Collapse for `zeroSlicePolyakov1`
with `hO`, `hO_cont`, and `hc0_pos` Unconditionally Discharged**:
Instantiates `su2_finiteTorus_twoLoop_massGap_and_nonCollapse_of_lagTwoDiffSq` at
`O = zeroSlicePolyakov1` on `isoDoubleTorusDim (2 * Q)`. -/
theorem su2_polyakov1_twoLoop_massGap_and_nonCollapse_of_lagTwoDiffSq
    {Λ_L D_phys β m_lat c δ : ℝ} (b₀ Q : ℕ) [NeZero b₀] [NeZero Q]
    (hΛ : 0 < Λ_L) (hD_phys : 0 < D_phys) (hβ : 0 < β) (hδ : 0 < δ)
    (hle : (b₀ : ℝ) * twoLoopLatticeSpacing 2 Λ_L β ≤ D_phys)
    (hc_nn : 0 ≤ c)
    (hc_half : 2 * c ≤ ((2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ : ℕ) : ℝ))
    (hcorr_exp : Real.exp (-(2 * c)) ≤ Real.exp (-(2 * m_lat *
      ((2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ : ℕ) : ℝ))))
    (hRQ : 2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ ≤ Q)
    (hlag2_diff :
      wilsonExpectation 2 (isoDoubleTorusDim (2 * Q)) β
          (fun U =>
            (zeroSlicePolyakov1 (timeShiftConfig 2 U) - zeroSlicePolyakov1 U) ^ 2) ≤
        (2 * c / ((2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ : ℕ) : ℝ)) *
          sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β zeroSlicePolyakov1 0)
    {m_k : ℕ} (hmQ : m_k ≤ Q)
    (hm_le : (m_k : ℝ) ≤ (2 * δ / D_phys + 1) *
      ((2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ : ℕ) : ℝ)) :
    m_lat ≤ ((2 * c) / D_phys) * twoLoopLatticeSpacing 2 Λ_L β ∧
    0 < (Real.exp (-(2 * c))) ^ (2 * δ / D_phys + 1) ∧
    (Real.exp (-(2 * c))) ^ (2 * δ / D_phys + 1) ≤
      sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β zeroSlicePolyakov1 (2 * m_k) /
        sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β zeroSlicePolyakov1 0 :=
  su2_finiteTorus_twoLoop_massGap_and_nonCollapse_of_lagTwoDiffSq
    b₀ Q hΛ hD_phys hβ hδ hle hc_nn hc_half hcorr_exp
    isZeroSliceSpatialObservable_zeroSlicePolyakov1
    continuous_zeroSlicePolyakov1
    hRQ
    (sliceConnectedCorrelator_zero_zeroSlicePolyakov1_pos (isoDoubleTorusDim (2 * Q)) β)
    hlag2_diff hmQ hm_le

end TruthMines.YangMills4DMassGap
