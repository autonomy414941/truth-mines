/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Local
import TruthMines.Core.NumberTheory.Arith.Thesis.Psi

/-!
# Local orders and the Fourier transform of a band
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Powers of the uniformizer and angular integration

The valuation step in the norm on the completion need not be the
residue cardinal. The two are kept separate throughout.
-/

public lemma scale_exists : Nonempty (Scale v) := by
  obtain ⟨a,ha⟩ := Place.exists_dual_radius v
  exact ⟨a,ha⟩

public lemma q_ne_zero : q v ≠ 0 := by
  have h := NumberField.HeightOneSpectrum.one_lt_absNorm v
  unfold q
  exact_mod_cast (Nat.zero_lt_one.trans h).ne'

public lemma rootQ_pos : 1 < rootQ v := by
  have h : 1 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  simpa only [rootQ,Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one h

public lemma rootQ_sq : (rootQ v : ℂ) ^ 2 = q v :=
  TruthMines.Core.NumberTheory.Automorphic.residueCardSqrt_sq v

public lemma norm_power (n : ℤ) : ‖power v n‖ = v.step ^ (-n) := by
  unfold power
  rw [v.norm_eq,v.ord_zpow,v.ord_uniformizer,mul_one]

public lemma norm_entry (n : ℤ) (a : Angular v) : ‖entry v n a‖ = v.step ^ (-n) := by
  rw [entry,norm_mul,norm_power,(Place.mem_subgroup_fin v a.val).mp a.property,mul_one]

public lemma step_cmp (n m : ℤ) : v.step ^ n ≤ v.step ^ m ↔ n ≤ m :=
  (zpow_right_strictMono₀ v.one_lt_step).le_iff_le

public lemma norm_fiber (x : Base) (w : Angles v) (i : B) :
    ‖fiber v x w i‖ = v.step ^ (-(x.κ i : ℤ)) :=
  norm_entry v _ _

public lemma angle_univ : angles v Set.univ = 1 := by
  exact Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Angular v)))

/-!
## Orthogonality on the additive balls

Use the dual ball of the given arithmetic character. The cutoff
and its transform are computed for the actual additive Haar measure.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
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

end

/-!
## One negative Fourier level

The difference of two normalized additive balls isolates one
multiplicative annulus, for every conductor-zero scaling.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

@[expose] public def disk (n : ℤ) : LocalField v → ℂ :=
  (lattice v n : Set (LocalField v)).indicator fun _ => 1

@[expose] public def band (n : ℤ) (t : LocalField v) : ℂ :=
  q v ^ (-n) * disk v n t - q v ^ (-(n+1)) * disk v (n+1) t

public lemma disk_apply (n : ℤ) (t : LocalField v) :
    disk v n t = if ‖t‖ ≤ v.step ^ n then 1 else 0 := by
  simp only [disk,Set.indicator,SetLike.mem_coe,mem_lattice_iff]

variable (χ : Scale v)

private lemma cut (n : ℤ) (l : LocalField v) :
    (fun t => disk v n t * phase v χ (l*t)) =
      (lattice v n : Set (LocalField v)).indicator (fun t => phase v χ (l*t)) := by
  funext t
  simp [disk,Set.indicator,ite_mul]

public lemma disk_int (n : ℤ) (l : LocalField v) :
    Integrable (fun t => disk v n t * phase v χ (l*t)) (unitAdditiveHaar v) := by
  rw [cut,integrable_indicator_iff (lattice_measurable v n),lattice_eq_ball]
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    ((phase_continuous v χ).comp (continuous_const.mul continuous_id)).continuousOn

public lemma disk_fourier (n p : ℤ) (z : Angular v) :
    (∫ t, disk v n t * phase v χ (entry v p z * t) ∂unitAdditiveHaar v) =
      if n ≤ p then q v ^ n else 0 := by
  rw [cut,integral_indicator (lattice_measurable v n),ball_transform,norm_entry,
    ← zpow_add₀ v.step_pos.ne']
  have he : v.step ^ (-p+n) ≤ 1 ↔ n ≤ p := by
    rw [← zpow_zero v.step,step_cmp]
    omega
  simp only [he]

public lemma band_int (n : ℤ) (l a : LocalField v) :
    Integrable (fun d => band v n (d+a) * phase v χ (l * (d+a))) (unitAdditiveHaar v) := by
  suffices h : Integrable (fun t => band v n t * phase v χ (l*t)) (unitAdditiveHaar v) from
    h.comp_add_right a
  simp only [band,sub_mul,mul_assoc]
  exact ((disk_int v χ n l).const_mul _).sub ((disk_int v χ (n+1) l).const_mul _)

public lemma band_fourier (n p : ℤ) (z : Angular v) (a : LocalField v) :
    (∫ d, band v n (d+a) * phase v χ (entry v p z * (d+a)) ∂unitAdditiveHaar v) =
      if p = n then 1 else 0 := by
  rw [integral_add_right_eq_self (fun t => band v n t * phase v χ (entry v p z * t))]
  simp only [band,sub_mul,mul_assoc]
  rw [integral_sub ((disk_int v χ n _).const_mul _) ((disk_int v χ (n+1) _).const_mul _),
    integral_const_mul,integral_const_mul,disk_fourier,disk_fourier]
  have hu (k : ℤ) : q v ^ (-k) * q v ^ k = 1 := by
    rw [← zpow_add₀ (q_ne_zero v),neg_add_cancel,zpow_zero]
  split_ifs <;> first | omega | simp only [hu,sub_self,sub_zero,mul_zero]

end

end TruthMines.Results.TripleProductBasic
