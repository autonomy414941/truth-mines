/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.UnitaryCommutant
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-! # Normalized Haar probability on the full unitary group

Positive-rank U(N) is compact as a continuous surjective image of
the actual circle times the existing actual special-unitary group.
This uses its genuine scalar-times-SU decomposition rather than
a second auxiliary matrix group.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open TruthMines.Core.LinearAlgebra

open BigOperators Matrix Finset _root_.MeasureTheory Set Metric
open scoped Matrix
variable {N : ℕ}

/-- The actual compact unitary matrix group. -/
abbrev UN (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

/-- Multiply a scalar unit-circle phase by an actual special-unitary matrix. -/
def phaseTimesSUN (p : Circle × SUN N) : UN N := ⟨(p.1:ℂ) • p.2.val, by
  have hu : p.2.val*p.2.valᴴ=1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp p.2.prop).1
  have hz : (p.1:ℂ)*star (p.1:ℂ)=1 := by
    rw [complex_mul_star_eq_norm_sq,Circle.norm_coe]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,hu,hz,one_smul]⟩

private theorem continuous_phaseTimesSUN : Continuous (phaseTimesSUN (N:=N)) := by
  exact ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private theorem phaseTimesSUN_surjective (hN : 0<N) :
    Function.Surjective (phaseTimesSUN (N:=N)) := by
  intro U
  obtain ⟨z,g,hz,hU⟩ := SUNSchurWeingarten.scalar_times_sun hN U.prop
  let w : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  exact ⟨(w,g),Subtype.ext hU.symm⟩

instance instCompactSpaceUN (N : ℕ) [NeZero N] : CompactSpace (UN N) := by
  have hc := isCompact_univ.image (continuous_phaseTimesSUN (N:=N))
  rw [Set.image_univ,Set.range_eq_univ.mpr (phaseTimesSUN_surjective (NeZero.pos N))] at hc
  exact ⟨hc⟩

instance instSecondCountableUN (N : ℕ) : SecondCountableTopology (UN N) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- Normalized Haar probability on the actual U(N). -/
def unHaar (N : ℕ) [NeZero N] : Measure (UN N) := Measure.haarMeasure ⊤

instance instIsProbabilityMeasureUNHaar (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (unHaar N) := ⟨Measure.haarMeasure_self⟩

instance instIsHaarMeasureUNHaar (N : ℕ) [NeZero N] :
    Measure.IsHaarMeasure (unHaar N) := Measure.isHaarMeasure_haarMeasure ⊤

/-- The actual scalar coordinate of the one-dimensional unitary group. -/
def un1Entry (u : UN 1) : ℂ := u.val 0 0

theorem un1Entry_mul (u v : UN 1) : un1Entry (u*v) = un1Entry u * un1Entry v := by
  change (u.val*v.val) 0 0 = _
  simp [Matrix.mul_apply,un1Entry]

theorem un1Entry_norm (u : UN 1) : ‖un1Entry u‖=1 := by
  have h := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary u.prop)
  simpa only [Matrix.det_fin_one,un1Entry] using h

theorem un1Entry_ne_zero (u : UN 1) : un1Entry u≠0 := by
  intro h
  have hh := un1Entry_norm u
  rw [h,norm_zero] at hh
  norm_num at hh

theorem continuous_un1Entry : Continuous un1Entry :=
  (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)

/-- The rank-one unitary matrix with prescribed unit-modulus entry. -/
def un1Scalar {z : ℂ} (hz : ‖z‖=1) : UN 1 :=
  ⟨diagonal (fun _ => z),SUNSchurWeingarten.diagonal_unitary _ (fun _ => hz)⟩

@[simp] theorem un1Entry_scalar {z : ℂ} (hz : ‖z‖=1) :
    un1Entry (un1Scalar hz)=z := by simp [un1Entry,un1Scalar]

/-- The scalar-times-SU product as a genuine homomorphism from the actual
unitary group of rank one and the special-unitary group. -/
def unPhaseProductHom (N : ℕ) : (UN 1 × SUN N) →* UN N where
  toFun p := phaseTimesSUN (⟨un1Entry p.1,mem_sphere_zero_iff_norm.mpr (un1Entry_norm p.1)⟩,p.2)
  map_one' := by
    apply Subtype.ext
    change un1Entry (1 : UN 1) • (1 : Matrix (Fin N) (Fin N) ℂ) = 1
    have h : un1Entry (1 : UN 1)=1 := by simp [un1Entry]
    rw [h,one_smul]
  map_mul' p q := by
    apply Subtype.ext
    change un1Entry (p.1*q.1) • (p.2.val*q.2.val) =
      (un1Entry p.1 • p.2.val)*(un1Entry q.1 • q.2.val)
    rw [un1Entry_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem continuous_unPhaseProductHom (N : ℕ) : Continuous (unPhaseProductHom N) := by
  have h : Continuous (fun p : UN 1 × SUN N => un1Entry p.1 • p.2.val) :=
    (continuous_un1Entry.comp continuous_fst).smul
      ((continuous_subtype_val : Continuous (fun g : SUN N => g.val)).comp continuous_snd)
  exact h.subtype_mk _

theorem unPhaseProductHom_surjective [NeZero N] : Function.Surjective (unPhaseProductHom N) := by
  intro U
  obtain ⟨z,g,hz,hU⟩ := SUNSchurWeingarten.scalar_times_sun (NeZero.pos N) U.prop
  refine ⟨(un1Scalar hz,g),Subtype.ext ?_⟩
  change un1Entry (un1Scalar hz) • g.val = U.val
  rw [un1Entry_scalar]
  exact hU.symm

/-- The canonical phase decomposition transports the product of normalized
Haar probabilities to the normalized full unitary Haar probability. -/
theorem unPhaseProductHom_measurePreserving [NeZero N] :
    MeasurePreserving (unPhaseProductHom N) ((unHaar 1).prod (sunHaar N)) (unHaar N) :=
  MonoidHom.measurePreserving (continuous_unPhaseProductHom N) unPhaseProductHom_surjective (by simp)

theorem integral_unPhaseProduct [NeZero N] (f : UN N → ℂ) (hf : Continuous f) :
    (∫ U, f U ∂unHaar N) =
      ∫ z, ∫ g, f (unPhaseProductHom N (z,g)) ∂sunHaar N ∂unHaar 1 := by
  have h := unPhaseProductHom_measurePreserving (N:=N)
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod (f ∘ unPhaseProductHom N)
    ((hf.comp (continuous_unPhaseProductHom N)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem unPhaseProduct_det (z : UN 1) (g : SUN N) :
    (unPhaseProductHom N (z,g)).val.det = un1Entry z ^ N := by
  change (un1Entry z • g.val).det = _
  rw [Matrix.det_smul,Fintype.card_fin,(Matrix.mem_specialUnitaryGroup_iff.mp g.prop).2,mul_one]

/-- Exact character orthogonality for every integer power of the actual
rank-one unitary coordinate. -/
theorem integral_un1Entry_zpow (k : ℤ) :
    (∫ z : UN 1, un1Entry z ^ k ∂unHaar 1) = if k=0 then 1 else 0 := by
  by_cases hk : k=0
  · simp [hk]
  · rw [ite_eq_right hk]
    let θ : ℝ := Real.pi/(k:ℝ)
    let a := Complex.exp ((θ:ℂ)*Complex.I)
    have ha : ‖a‖=1 := by simp [a,Complex.norm_exp,Complex.mul_re]
    have hp : a^k = -1 := by
      dsimp [a]
      rw [← Complex.exp_int_mul]
      rw [show (k:ℂ)*((θ:ℂ)*Complex.I) = (Real.pi:ℂ)*Complex.I by
        dsimp [θ]
        push_cast
        have hkn : (k:ℂ)≠0 := by exact_mod_cast hk
        field_simp]
      exact Complex.exp_pi_mul_I
    apply integral_eq_zero_of_mul_left_eq_neg (g:=un1Scalar ha)
    intro u
    rw [un1Entry_mul,un1Entry_scalar,mul_zpow,hp,neg_one_mul]

instance instIsMulRightInvariantUNHaar (N : ℕ) [NeZero N] :
    Measure.IsMulRightInvariant (unHaar N) where
  map_mul_right_eq_self g := by
    let : IsProbabilityMeasure ((unHaar N).map (· * g)) :=
      ⟨by rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

instance instIsInvInvariantUNHaar (N : ℕ) [NeZero N] :
    Measure.IsInvInvariant (unHaar N) where
  inv_eq_self := by
    let : IsProbabilityMeasure (unHaar N).inv :=
      ⟨by change (Measure.map Inv.inv (unHaar N)) Set.univ = 1
          rw [Measure.map_apply measurable_inv MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    let : Measure.IsHaarMeasure (unHaar N).inv := {}
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem un1Entry_star (u : UN 1) : star (un1Entry u) = (un1Entry u)⁻¹ := by
  apply ((mul_eq_one_iff_inv_eq₀ (un1Entry_ne_zero u)).mp ?_).symm
  rw [complex_mul_star_eq_norm_sq,un1Entry_norm]
  norm_num

theorem integral_un1Entry_mixed (a b : ℕ) :
    (∫ z : UN 1, un1Entry z^a * (star (un1Entry z))^b ∂unHaar 1) =
      if a=b then 1 else 0 := by
  have he (z : UN 1) : un1Entry z^a * (star (un1Entry z))^b =
      un1Entry z ^ ((a:ℤ)-(b:ℤ)) := by
    rw [un1Entry_star,← zpow_natCast,← zpow_natCast,_root_.inv_zpow,
      ← div_eq_mul_inv,← zpow_sub₀ (un1Entry_ne_zero z)]
  simp_rw [he,integral_un1Entry_zpow]
  simp [sub_eq_zero]

end TruthMines.Core.MeasureTheory.GaugeTheory
