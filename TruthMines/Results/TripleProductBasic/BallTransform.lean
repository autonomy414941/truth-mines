/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LocalOrder

/-!
# Orthogonality on the additive balls

Use the dual ball of the given arithmetic character. The cutoff
and its transform are computed for the actual additive Haar measure.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open TruthMines.Core.NumberTheory.Automorphic.Intertwining Metric
open scoped Pointwise ENNReal

@[expose] public def lattice (n : ℤ) : AddSubgroup (LocalField v) :=
  (IsUltrametricDist.closedBall_openAddSubgroup (LocalField v)
    (zpow_pos v.step_pos n)).toAddSubgroup

public lemma lattice_eq_ball (n : ℤ) :
    (lattice v n : Set (LocalField v)) = closedBall 0 (v.step ^ n) := rfl

public lemma mem_lattice_iff (n : ℤ) (t : LocalField v) :
    t ∈ lattice v n ↔ ‖t‖ ≤ v.step ^ n := by
  change t ∈ (lattice v n : Set (LocalField v)) ↔ _
  rw [lattice_eq_ball,mem_closedBall,dist_zero_right]

public lemma lattice_measurable (n : ℤ) : MeasurableSet (lattice v n : Set (LocalField v)) :=
  measurableSet_closedBall

public lemma phase_norm (χ : Scale v) (x : LocalField v) : ‖phase v χ x‖ = 1 :=
  (Place.fin v).norm_psi _

public lemma phase_continuous (χ : Scale v) : Continuous (phase v χ) :=
  (Place.fin v).continuous_psi.comp (continuous_const.mul continuous_id)

public lemma phase_integral (χ : Scale v) {x : LocalField v} (hx : ‖x‖ ≤ 1) :
    phase v χ x = 1 := by
  have ha : χ.val.val ∈ (Place.fin v).dualBall :=
    (Set.ext_iff.mp χ.property _).mpr (by simp)
  exact ha x hx

public theorem cutoff_mass (n : ℤ) :
    unitAdditiveHaar v (lattice v n : Set (LocalField v)) =
      ENNReal.ofReal ((v.asIdeal.absNorm : ℝ)^n) := by
  let a := v.uniformizer ^ (-n)
  have ha : ‖a.val‖ = v.step ^ n := by simpa [a,power] using norm_power v (-n)
  have he : (lattice v n : Set (LocalField v)) =
      a • closedBall 0 1 := by
    ext x
    rw [lattice_eq_ball,Set.mem_smul_set_iff_inv_smul_mem,mem_closedBall,mem_closedBall,
      dist_zero_right,dist_zero_right]
    change ‖x‖ ≤ _ ↔ ‖(a⁻¹ : (LocalField v)ˣ).val * x‖ ≤ 1
    rw [norm_mul,Units.val_inv_eq_inv_val,norm_inv,ha, ← div_eq_inv_mul,
      div_le_iff₀ (zpow_pos v.step_pos _),one_mul]
  rw [he,unitAdditiveHaar_smul_set,unitAdditiveHaar_closedBall_one,
    moduleCharacter_uniformizer_zpow,neg_neg,mul_one]

public lemma detect_outside (χ : Scale v) {l : LocalField v} {n : ℤ}
    (h : 1 < ‖l‖ * v.step ^ n) :
    ∃ t ∈ lattice v n, phase v χ (l*t) ≠ 1 := by
  let b := power v (-n)
  have hb : ‖b‖ = v.step ^ n := by simpa [b] using norm_power v (-n)
  have ha : χ.val.val * (l*b) ∉ (Place.fin v).dualBall := by
    rw [Set.ext_iff.mp χ.property _,Metric.mem_closedBall,dist_zero_right,
      norm_mul,norm_mul,hb]
    exact not_le.mpr (lt_mul_of_one_lt_right (norm_pos_iff.mpr χ.val.ne_zero) h)
  obtain ⟨x,hx,hne⟩ : ∃ x : LocalField v, ‖x‖ ≤ 1 ∧ phase v χ (l*b*x) ≠ 1 := by
    by_contra! hn
    apply ha
    intro y hy
    simpa only [phase,AddChar.mulShift_apply,mul_assoc] using hn y hy
  refine ⟨b*x,(mem_lattice_iff v n _).mpr ?_,by rwa [← mul_assoc]⟩
  rw [norm_mul,hb]
  exact mul_le_of_le_one_right (zpow_pos v.step_pos _).le hx

public lemma ball_transform (χ : Scale v) (n : ℤ) (l : LocalField v) :
    (∫ t in (lattice v n : Set (LocalField v)), phase v χ (l*t) ∂unitAdditiveHaar v) =
      if ‖l‖ * v.step ^ n ≤ 1 then q v ^ n else 0 := by
  split
  next h =>
    have he : Set.EqOn (fun t => phase v χ (l*t)) (fun _ => (1 : ℂ))
        (lattice v n : Set (LocalField v)) := by
      intro t ht
      apply phase_integral
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left ((mem_lattice_iff v n _).mp ht) (norm_nonneg _)).trans h
    rw [setIntegral_congr_fun (lattice_measurable v n) he,setIntegral_const,
      Measure.real,cutoff_mass,ENNReal.toReal_ofReal (by positivity)]
    simp [Complex.real_smul,q]
  next h =>
    obtain ⟨t,ht,hne⟩ := detect_outside v χ (lt_of_not_ge h)
    let θ := ((phase v χ).mulShift l).toMonoidHom.toHomUnits
    have hθ : θ (Multiplicative.ofAdd t) ≠ 1 :=
      fun he => hne (congrArg Units.val he)
    exact additiveHaar_character_integral_eq_zero v θ _ (lattice_measurable v n) ht hθ

end TruthMines.Results.TripleProductBasic
