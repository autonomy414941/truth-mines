module

public import TruthMines.NoSlipInviscidLimit.HoleFilling
public import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Tangency at the wall

A smooth function that vanishes on the boundary has a rotated gradient tangent to it. The derivative
of the wall cutoff along such a field is therefore bounded uniformly in the thickness of the layer.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

section Linear

variable {f g : Plane → ℝ}

theorem pd_sub (i : Fin 2) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  have h := fderiv_sub ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)
  rw [pd, show (fun y => f y - g y) = f - g from rfl, h, sub_apply, pd, pd]

theorem lap_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    lap (fun y => f y + g y) x = lap f x + lap g x := by
  have h : ∀ i, pd i (fun y => f y + g y) = fun y => pd i f y + pd i g y := fun i =>
    funext fun y => pd_add i hf hg y
  rw [lap, h 0, h 1, pd_add 0 (contDiff_pd 0 hf) (contDiff_pd 0 hg),
    pd_add 1 (contDiff_pd 1 hf) (contDiff_pd 1 hg), lap, lap]
  ring

theorem lap_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    lap (fun y => f y - g y) x = lap f x - lap g x := by
  have h : ∀ i, pd i (fun y => f y - g y) = fun y => pd i f y - pd i g y := fun i =>
    funext fun y => pd_sub i hf hg y
  rw [lap, h 0, h 1, pd_sub 0 (contDiff_pd 0 hf) (contDiff_pd 0 hg),
    pd_sub 1 (contDiff_pd 1 hf) (contDiff_pd 1 hg), lap, lap]
  ring

theorem rotGrad_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    rotGrad (fun y => f y - g y) x = rotGrad f x - rotGrad g x := by
  have h := fderiv_sub ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)
  rw [rotGrad_eq, rotGrad_eq, rotGrad_eq, ← map_sub, ← h]
  rfl

theorem norm_rotGrad_le (f : Plane → ℝ) (x : Plane) : ‖rotGrad f x‖ ≤ |pd 0 f x| + |pd 1 f x| := by
  have h := norm_le_abs_add_abs (rotGrad f x)
  rw [rotGrad_apply_zero, rotGrad_apply_one, abs_neg] at h
  linarith

variable (Ω : SmoothDomain)

theorem integral_carrier_add (hf : Continuous f) (hg : Continuous g) :
    ∫ x in Ω.carrier, (f x + g x) = (∫ x in Ω.carrier, f x) + ∫ x in Ω.carrier, g x :=
  integral_add (integrable_carrier_of_continuous Ω hf) (integrable_carrier_of_continuous Ω hg)

theorem integral_carrier_sub (hf : Continuous f) (hg : Continuous g) :
    ∫ x in Ω.carrier, (f x - g x) = (∫ x in Ω.carrier, f x) - ∫ x in Ω.carrier, g x :=
  integral_sub (integrable_carrier_of_continuous Ω hf) (integrable_carrier_of_continuous Ω hg)

end Linear

variable {Ω : SmoothDomain}

/-- **Tangency.** If a smooth function vanishes on the boundary, its rotated gradient is tangent to
the boundary. -/
theorem fderiv_rho_rotGrad_eq_zero {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ z, Ω.ρ z = 0 → f z = 0) {z : Plane} (hz : Ω.ρ z = 0) :
    fderiv ℝ Ω.ρ z (rotGrad f z) = 0 := by
  have hext : IsLocalExtrOn f {x | Ω.ρ x = Ω.ρ z} z := by
    refine Or.inl (eventually_nhdsWithin_of_forall fun x hx => ?_)
    have hx' : Ω.ρ x = 0 := by rw [← hz]; exact hx
    rw [hf0 z hz, hf0 x hx']
  have h1 : HasStrictFDerivAt Ω.ρ (fderiv ℝ Ω.ρ z) z :=
    Ω.smooth.contDiffAt.hasStrictFDerivAt (by simp)
  have h2 : HasStrictFDerivAt f (fderiv ℝ f z) z := hf.contDiffAt.hasStrictFDerivAt (by simp)
  obtain ⟨a, b, hab, h⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d h1 h2
  have e : ∀ i, a * pd i Ω.ρ z + b * pd i f z = 0 := fun i => by
    have h3 := congrArg (fun L : Plane →L[ℝ] ℝ => L (unit i)) h
    simpa [pd] using h3
  have hb : b ≠ 0 := by
    rintro rfl
    have ha : a ≠ 0 := fun ha => hab (by rw [ha]; rfl)
    have h' : a • fderiv ℝ Ω.ρ z = 0 := by simpa using h
    exact Ω.regular z hz ((smul_eq_zero.mp h').resolve_left ha)
  have e0 := e 0
  have e1 := e 1
  rw [fderiv_apply_eq, rotGrad_apply_zero, rotGrad_apply_one]
  refine mul_left_cancel₀ hb ?_
  linear_combination (pd 1 Ω.ρ z) * e0 - (pd 0 Ω.ρ z) * e1

section Profile

/-- The wall cutoff as a function of `ρ`. -/
def cutProfile (h s : ℝ) : ℝ := 1 - Real.smoothTransition (-s / h - 1)

theorem contDiff_cutProfile (h : ℝ) : ContDiff ℝ ∞ (cutProfile h) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_neg.div_const h).sub contDiff_const))

variable (Ω) in
/-- The derivative of the wall cutoff with respect to `ρ`. -/
def cutSlope (h : ℝ) (x : Plane) : ℝ := deriv (cutProfile h) (Ω.ρ x)

theorem contDiff_deriv_cutProfile (h : ℝ) : ContDiff ℝ ∞ (deriv (cutProfile h)) :=
  (contDiff_infty_iff_deriv.mp (contDiff_cutProfile h)).2

variable (Ω) in
theorem contDiff_cutSlope (h : ℝ) : ContDiff ℝ ∞ (cutSlope Ω h) :=
  (contDiff_deriv_cutProfile h).comp Ω.smooth

variable (Ω) in
theorem pd_wallCut (i : Fin 2) (h : ℝ) (x : Plane) :
    pd i (wallCut Ω h) x = cutSlope Ω h x * pd i Ω.ρ x :=
  pd_comp i (contDiff_cutProfile h) Ω.smooth x

variable (Ω) in
theorem fderiv_wallCut_apply (h : ℝ) (x v : Plane) :
    fderiv ℝ (wallCut Ω h) x v = cutSlope Ω h x * fderiv ℝ Ω.ρ x v := by
  rw [fderiv_apply_eq, fderiv_apply_eq, pd_wallCut, pd_wallCut]
  ring

theorem deriv_cutProfile (h s : ℝ) :
    deriv (cutProfile h) s = deriv Real.smoothTransition (-s / h - 1) / h := by
  have h1 : HasDerivAt (fun s : ℝ => -s / h - 1) (-1 / h) s :=
    (((hasDerivAt_id s).neg).div_const h).sub_const 1
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (-s / h - 1))
      (-s / h - 1) := (hsm.differentiable (by simp) _).hasDerivAt
  have h3 := (HasDerivAt.comp (h₂ := Real.smoothTransition) (h := fun s : ℝ => -s / h - 1)
    s h2 h1).const_sub 1
  rw [show cutProfile h = fun s => 1 - (Real.smoothTransition ∘ fun s : ℝ => -s / h - 1) s from rfl,
    h3.deriv]
  ring

theorem deriv_deriv_cutProfile (h s : ℝ) :
    deriv (deriv (cutProfile h)) s =
      -(deriv (deriv Real.smoothTransition) (-s / h - 1) / h ^ 2) := by
  have hsm : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  have h1 : HasDerivAt (fun s : ℝ => -s / h - 1) (-1 / h) s :=
    (((hasDerivAt_id s).neg).div_const h).sub_const 1
  have h2 : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) (-s / h - 1)) (-s / h - 1) :=
    (hsm.differentiable (by simp) _).hasDerivAt
  have h3 := (HasDerivAt.comp (h₂ := deriv Real.smoothTransition) (h := fun s : ℝ => -s / h - 1)
    s h2 h1).div_const h
  rw [show deriv (cutProfile h) =
    fun s => (deriv Real.smoothTransition ∘ fun s : ℝ => -s / h - 1) s / h from
      funext fun s => deriv_cutProfile h s, h3.deriv]
  ring

theorem exists_bound_cutProfile : ∃ C : ℝ, 1 ≤ C ∧ ∀ h, 0 < h → ∀ s,
    |deriv (cutProfile h) s| ≤ C / h ∧ |deriv (deriv (cutProfile h)) s| ≤ C / h ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_bound_smoothTransition 2
  have h1 : ∀ s, |deriv Real.smoothTransition s| ≤ C := fun s => by
    have h2 := hb 1 (by norm_num) s
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, Real.norm_eq_abs] at h2
  have h2 : ∀ s, |deriv (deriv Real.smoothTransition) s| ≤ C := fun s => by
    have h2 := hb 2 le_rfl s
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one,
      Real.norm_eq_abs] at h2
  refine ⟨C, hC, fun h hh s => ⟨?_, ?_⟩⟩
  · rw [deriv_cutProfile, abs_div, abs_of_pos hh]
    gcongr
    exact h1 _
  · rw [deriv_deriv_cutProfile, abs_neg, abs_div, abs_of_pos (by positivity : 0 < h ^ 2)]
    gcongr
    exact h2 _

theorem cutSlope_eventuallyEq_zero {h : ℝ} (hh : 0 < h) {x : Plane} (hx : 2 * h < -(Ω.ρ x)) :
    cutSlope Ω h =ᶠ[𝓝 x] fun _ => 0 := by
  have h1 : {y | 2 * h < -(Ω.ρ y)} ∈ 𝓝 x :=
    (isOpen_lt continuous_const Ω.smooth.continuous.neg).mem_nhds hx
  filter_upwards [h1] with y hy
  have h2 : 1 < -(Ω.ρ y) / h - 1 := by
    have : 2 < -(Ω.ρ y) / h := by rwa [lt_div_iff₀ hh]
    linarith
  have h3 : Real.smoothTransition =ᶠ[𝓝 (-(Ω.ρ y) / h - 1)] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds h2] with r hr using Real.smoothTransition.one_of_one_le (le_of_lt hr)
  rw [cutSlope, deriv_cutProfile, h3.deriv_eq, deriv_const, zero_div]

end Profile

/-- Bounds for the stream function `f` of a frame velocity that is tangent to the boundary. -/
structure FrameBound (Ω : SmoothDomain) (C δ : ℝ) (f : Plane → ℝ) : Prop where
  velocity : ∀ x ∈ Ω.carrier, ‖rotGrad f x‖ ≤ C
  vorticity : ∀ x ∈ Ω.carrier, |lap f x| ≤ C
  gradient : ∀ x ∈ Ω.carrier, ‖fderiv ℝ (rotGrad f) x‖ ≤ C
  viscous : ∀ x ∈ Ω.carrier, ‖rotGrad (lap f) x‖ ≤ C
  stream : ∀ x ∈ Ω.carrier, -(Ω.ρ x) ≤ δ → |f x| ≤ C * (-(Ω.ρ x))
  normal : ∀ x ∈ Ω.carrier, -(Ω.ρ x) ≤ δ → |fderiv ℝ Ω.ρ x (rotGrad f x)| ≤ C * (-(Ω.ρ x))
  normal_deriv : ∀ x ∈ Ω.carrier, ∀ i, |pd i (fun y => fderiv ℝ Ω.ρ y (rotGrad f y)) x| ≤ C
  rho : ∀ x ∈ Ω.carrier, ∀ i, |pd i Ω.ρ x| ≤ C

theorem contDiff_pd_param (i : Fin 2) {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × Plane => pd i (f z.1) z.2 :=
  (contDiff_fderiv_param hf).clm_apply contDiff_const

theorem contDiff_lap_param {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × Plane => lap (f z.1) z.2 :=
  (contDiff_pd_param 0 (f := fun t => pd 0 (f t)) (contDiff_pd_param 0 hf)).add
    (contDiff_pd_param 1 (f := fun t => pd 1 (f t)) (contDiff_pd_param 1 hf))

variable (Ω) in
theorem contDiff_normal_param {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × Plane => fderiv ℝ Ω.ρ z.2 (rotGrad (f z.1) z.2) :=
  ((Ω.smooth.fderiv_right (m := ∞) (by simp)).comp contDiff_snd).clm_apply
    (contDiff_rotGrad_param hf)

variable (Ω) in
theorem exists_bound_continuous {E : Type*} [NormedAddCommGroup E] {F : ℝ × Plane → E}
    (hF : Continuous F) (T : ℝ) : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω.carrier, ‖F (t, x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    Ω.isCompact_closure).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨C, fun t ht x hx => hC (t, x) ⟨ht, subset_closure hx⟩⟩

/-- A smooth family of stream functions that vanish on the boundary has uniform frame bounds. -/
theorem exists_frameBound {f : ℝ → Plane → ℝ} (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2)
    (T : ℝ) (hf0 : ∀ t ∈ Icc 0 T, ∀ z, Ω.ρ z = 0 → f t z = 0) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ t ∈ Icc 0 T, FrameBound Ω C δ (f t) := by
  have hr := contDiff_rotGrad_param hf
  have hl := contDiff_lap_param hf
  have hn := contDiff_normal_param Ω hf
  obtain ⟨C₁, h₁⟩ := exists_bound_continuous Ω hr.continuous T
  obtain ⟨C₂, h₂⟩ := exists_bound_continuous Ω hl.continuous T
  obtain ⟨C₃, h₃⟩ := exists_bound_continuous Ω
    (contDiff_fderiv_param (f := fun t x => rotGrad (f t) x) hr).continuous T
  obtain ⟨C₄, h₄⟩ := exists_bound_continuous Ω
    (contDiff_rotGrad_param (ψ := fun t => lap (f t)) hl).continuous T
  obtain ⟨C₅, δ₅, hC₅, hδ₅, h₅⟩ := exists_bound_of_vanishing Ω hf T
  obtain ⟨C₆, δ₆, hC₆, hδ₆, h₆⟩ := exists_bound_of_vanishing Ω
    (f := fun t x => fderiv ℝ Ω.ρ x (rotGrad (f t) x)) hn T
  have h₇ : ∀ i, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω.carrier,
      ‖pd i (fun y => fderiv ℝ Ω.ρ y (rotGrad (f t) y)) x‖ ≤ C := fun i =>
    exists_bound_continuous Ω (contDiff_pd_param i
      (f := fun t x => fderiv ℝ Ω.ρ x (rotGrad (f t) x)) hn).continuous T
  have h₈ : ∀ i, ∃ C : ℝ, ∀ x ∈ Ω.carrier, ‖pd i Ω.ρ x‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := Ω.isCompact_closure.exists_bound_of_continuousOn
      (contDiff_pd i Ω.smooth).continuous.continuousOn
    exact ⟨C, fun x hx => hC x (subset_closure hx)⟩
  choose C₇ h₇ using h₇
  choose C₈ h₈ using h₈
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = |C₁| + |C₂| + |C₃| + |C₄| + C₅ + C₆ + (|C₇ 0| + |C₇ 1|) +
    (|C₈ 0| + |C₈ 1|) := ⟨_, rfl⟩
  have p1 := abs_nonneg C₁
  have p2 := abs_nonneg C₂
  have p3 := abs_nonneg C₃
  have p4 := abs_nonneg C₄
  have p7 := abs_nonneg (C₇ 0)
  have p7' := abs_nonneg (C₇ 1)
  have p8 := abs_nonneg (C₈ 0)
  have p8' := abs_nonneg (C₈ 1)
  refine ⟨C, min δ₅ δ₆, by linarith, lt_min hδ₅ hδ₆, fun t ht => ?_⟩
  have hρ : ∀ x ∈ Ω.carrier, 0 ≤ -(Ω.ρ x) := fun x hx => by
    have : Ω.ρ x < 0 := hx
    linarith
  constructor
  · intro x hx
    exact (h₁ t ht x hx).trans (by linarith [le_abs_self C₁])
  · intro x hx
    exact (h₂ t ht x hx).trans (by linarith [le_abs_self C₂])
  · intro x hx
    exact (h₃ t ht x hx).trans (by linarith [le_abs_self C₃])
  · intro x hx
    exact (h₄ t ht x hx).trans (by linarith [le_abs_self C₄])
  · intro x hx hxδ
    exact (h₅ t ht (hf0 t ht) x hx (hxδ.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hρ x hx))
  · intro x hx hxδ
    exact (h₆ t ht (fun z hz => fderiv_rho_rotGrad_eq_zero (contDiff_slice hf t) (hf0 t ht) hz) x hx
      (hxδ.trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hρ x hx))
  · intro x hx i
    refine (h₇ i t ht x hx).trans ((le_abs_self _).trans ?_)
    fin_cases i
    · simp only [Fin.zero_eta]
      linarith
    · simp only [Fin.mk_one]
      linarith
  · intro x hx i
    refine (h₈ i x hx).trans ((le_abs_self _).trans ?_)
    fin_cases i
    · simp only [Fin.zero_eta]
      linarith
    · simp only [Fin.mk_one]
      linarith

end TruthMines.NoSlipInviscidLimit
