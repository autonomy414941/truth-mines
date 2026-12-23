module

public import TruthMines.NoSlipInviscidLimit.Vorticity
public import TruthMines.NoSlipInviscidLimit.Truncation

/-!
# Vorticity near the wall is controlled by the acceleration

At a fixed time the momentum equation is tested with the field whose stream function is
`(1 - cutoff) * trunc a φ`. Near the wall this field is the velocity itself, and wherever the cutoff
is constant it is parallel to the velocity, so the vortex force does not contribute. With
`a = σ ν` and `h = σ² ν` every error term is of size `|ω| / σ` and lives between the distances `s ν`
and `2 h`, which has area `O(h)`. Filling the hole and iterating over the scales bounds
`ν ∫ ω²` over the layer of thickness `s ν` by the integral of the acceleration over a thicker layer
`K ν`, up to a small multiple of the total.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

section Elementary

theorem abs_mul_le_of_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [Real.norm_eq_abs] using norm_sub_le a b

theorem norm_le_abs_add_abs (v : Plane) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hv : v = v 0 • unit 0 + v 1 • unit 1 := by
    ext i
    fin_cases i <;> simp
  calc ‖v‖ = ‖v 0 • unit 0 + v 1 • unit 1‖ := by rw [← hv]
    _ ≤ ‖v 0 • unit 0‖ + ‖v 1 • unit 1‖ := norm_add_le _ _
    _ = |v 0| + |v 1| := by simp [norm_smul]

theorem abs_pd_le_norm (i : Fin 2) (f : Plane → ℝ) (x : Plane) : |pd i f x| ≤ ‖rotGrad f x‖ := by
  fin_cases i
  · have h := PiLp.norm_apply_le (rotGrad f x) 1
    rwa [rotGrad_apply_one, Real.norm_eq_abs] at h
  · have h := PiLp.norm_apply_le (rotGrad f x) 0
    rwa [rotGrad_apply_zero, norm_neg, Real.norm_eq_abs] at h

theorem abs_fderiv_apply_le (f : Plane → ℝ) (x v : Plane) :
    |fderiv ℝ f x v| ≤ 2 * ‖rotGrad f x‖ * ‖v‖ := by
  have h : ∀ i : Fin 2, |v i| ≤ ‖v‖ := fun i => by
    have := PiLp.norm_apply_le v i
    rwa [Real.norm_eq_abs] at this
  rw [fderiv_apply_eq]
  calc |v 0 * pd 0 f x + v 1 * pd 1 f x| ≤ ‖v‖ * ‖rotGrad f x‖ + ‖v‖ * ‖rotGrad f x‖ :=
        (abs_add_le _ _).trans (add_le_add (abs_mul_le_of_le (h 0) (abs_pd_le_norm 0 f x))
          (abs_mul_le_of_le (h 1) (abs_pd_le_norm 1 f x)))
    _ = 2 * ‖rotGrad f x‖ * ‖v‖ := by ring

variable {f : Plane → ℝ} {x : Plane} {c : ℝ}

theorem pd_eq_zero_of_eventuallyEq (i : Fin 2) (h : f =ᶠ[𝓝 x] fun _ => c) : pd i f x = 0 := by
  rw [pd, h.fderiv_eq]
  simp

theorem lap_eq_zero_of_eventuallyEq (h : f =ᶠ[𝓝 x] fun _ => c) : lap f x = 0 := by
  have h1 : ∀ i : Fin 2, pd i f =ᶠ[𝓝 x] fun _ => 0 := fun i => by
    filter_upwards [h.eventuallyEq_nhds] with y hy using pd_eq_zero_of_eventuallyEq i hy
  rw [lap, pd_eq_zero_of_eventuallyEq 0 (h1 0), pd_eq_zero_of_eventuallyEq 1 (h1 1), add_zero]

end Elementary

section Product

variable {χ φ : Plane → ℝ} {Γ : ℝ → ℝ}

theorem pd_mul_comp (i : Fin 2) (hχ : ContDiff ℝ ∞ χ) (hΓ : ContDiff ℝ ∞ Γ)
    (hφ : ContDiff ℝ ∞ φ) (x : Plane) :
    pd i (fun y => χ y * Γ (φ y)) x =
      χ x * (deriv Γ (φ x) * pd i φ x) + Γ (φ x) * pd i χ x := by
  have hc : ContDiff ℝ ∞ fun y => Γ (φ y) := hΓ.comp hφ
  rw [pd_mul i hχ hc, pd_comp i hΓ hφ]

theorem pd_pd_mul_comp (i : Fin 2) (hχ : ContDiff ℝ ∞ χ) (hΓ : ContDiff ℝ ∞ Γ)
    (hφ : ContDiff ℝ ∞ φ) (x : Plane) :
    pd i (pd i fun y => χ y * Γ (φ y)) x =
      χ x * (deriv Γ (φ x) * pd i (pd i φ) x + deriv (deriv Γ) (φ x) * pd i φ x ^ 2) +
        2 * (deriv Γ (φ x) * (pd i χ x * pd i φ x)) + Γ (φ x) * pd i (pd i χ) x := by
  have hΓ' : ContDiff ℝ ∞ (deriv Γ) := (contDiff_infty_iff_deriv.mp hΓ).2
  have h1 : (pd i fun y => χ y * Γ (φ y)) =
      fun y => χ y * (deriv Γ (φ y) * pd i φ y) + Γ (φ y) * pd i χ y :=
    funext fun y => pd_mul_comp i hχ hΓ hφ y
  have c1 : ContDiff ℝ ∞ fun y => deriv Γ (φ y) := hΓ'.comp hφ
  have c2 : ContDiff ℝ ∞ fun y => Γ (φ y) := hΓ.comp hφ
  have d1 := contDiff_pd i hφ
  have d2 := contDiff_pd i hχ
  have c3 : ContDiff ℝ ∞ fun y => deriv Γ (φ y) * pd i φ y := c1.mul d1
  have c4 : ContDiff ℝ ∞ fun y => χ y * (deriv Γ (φ y) * pd i φ y) := hχ.mul c3
  have c5 : ContDiff ℝ ∞ fun y => Γ (φ y) * pd i χ y := c2.mul d2
  rw [h1, pd_add i c4 c5, pd_mul i hχ c3, pd_mul i c1 d1, pd_comp i hΓ' hφ, pd_mul i c2 d2,
    pd_comp i hΓ hφ]
  ring

end Product

variable (Ω : SmoothDomain)

/-- The cutoff that equals one near the wall, for `-ρ ≤ h`, and vanishes where `-ρ ≥ 2h`. -/
def wallCut (h : ℝ) (x : Plane) : ℝ := 1 - cutoff Ω h x

theorem contDiff_wallCut (h : ℝ) : ContDiff ℝ ∞ (wallCut Ω h) :=
  contDiff_const.sub (contDiff_cutoff Ω h)

theorem wallCut_nonneg (h : ℝ) (x : Plane) : 0 ≤ wallCut Ω h x :=
  sub_nonneg.mpr (cutoff_le_one Ω h x)

theorem wallCut_le_one (h : ℝ) (x : Plane) : wallCut Ω h x ≤ 1 :=
  sub_le_self _ (cutoff_nonneg Ω h x)

theorem wallCut_eventuallyEq_one {h : ℝ} (hh : 0 < h) {x : Plane} (hx : -(Ω.ρ x) < h) :
    wallCut Ω h =ᶠ[𝓝 x] fun _ => 1 := by
  have h1 : {y | -(Ω.ρ y) < h} ∈ 𝓝 x :=
    (isOpen_lt Ω.smooth.continuous.neg continuous_const).mem_nhds hx
  filter_upwards [h1] with y hy
  rw [wallCut, cutoff_eq_zero Ω hh (le_of_lt hy), sub_zero]

theorem wallCut_eventuallyEq_zero {h : ℝ} (hh : 0 < h) {x : Plane} (hx : 2 * h < -(Ω.ρ x)) :
    wallCut Ω h =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [cutoff_eventuallyEq_one Ω hh hx] with y hy
  rw [wallCut, hy, sub_self]

/-- Derivative bounds for the wall cutoff. -/
theorem exists_bound_wallCut : ∃ L : ℝ, 1 ≤ L ∧ ∀ h, 0 < h → h ≤ 1 → ∀ x ∈ Ω.carrier,
    (∀ i, |pd i (wallCut Ω h) x| ≤ L / h) ∧ |lap (wallCut Ω h) x| ≤ L / h ^ 2 := by
  obtain ⟨C, hC, hcut⟩ := exists_bound_cutoff Ω Ω.isCompact_closure 2
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hC3 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  refine ⟨2 * C ^ 3, by linarith, fun h hh hh1 x hx => ?_⟩
  have hxK : x ∈ closure Ω.carrier := subset_closure hx
  have hζ := contDiff_cutoff Ω h
  have h1 : ∀ i, pd i (wallCut Ω h) = fun y => -pd i (cutoff Ω h) y := by
    intro i
    funext y
    rw [pd, show wallCut Ω h = fun z => 1 - cutoff Ω h z from rfl, fderiv_const_sub, neg_apply, pd]
  constructor
  · intro i
    rw [h1 i, abs_neg]
    have h2 := (fderiv ℝ (cutoff Ω h) x).le_opNorm (unit i)
    have h3 := hcut h hh hh1 1 (by norm_num) x hxK
    rw [norm_iteratedFDeriv_one, pow_one] at h3
    rw [norm_unit, mul_one, Real.norm_eq_abs] at h2
    calc |pd i (cutoff Ω h) x| ≤ C * (C / h) := h2.trans h3
      _ = C ^ 2 / h := by ring
      _ ≤ 2 * C ^ 3 / h := by
          gcongr
          linarith
  · have h2 : ∀ i, |pd i (pd i (cutoff Ω h)) x| ≤ C ^ 3 / h ^ 2 := by
      intro i
      have h3 := hcut h hh hh1 2 le_rfl x hxK
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h3
      have h4 := (fderiv ℝ (fderiv ℝ (cutoff Ω h)) x).le_opNorm₂ (unit i) (unit i)
      rw [norm_unit, mul_one, mul_one, Real.norm_eq_abs] at h4
      rw [pd_pd_eq i i hζ]
      calc |fderiv ℝ (fderiv ℝ (cutoff Ω h)) x (unit i) (unit i)| ≤ C * (C / h) ^ 2 := h4.trans h3
        _ = C ^ 3 / h ^ 2 := by ring
    have h3 : lap (wallCut Ω h) x =
        -(pd 0 (pd 0 (cutoff Ω h)) x + pd 1 (pd 1 (cutoff Ω h)) x) := by
      rw [lap, h1 0, h1 1, pd_neg, pd_neg]
      ring
    rw [h3, abs_neg]
    calc |pd 0 (pd 0 (cutoff Ω h)) x + pd 1 (pd 1 (cutoff Ω h)) x|
        ≤ C ^ 3 / h ^ 2 + C ^ 3 / h ^ 2 := (abs_add_le _ _).trans (add_le_add (h2 0) (h2 1))
      _ = 2 * C ^ 3 / h ^ 2 := by ring

/-- Near the wall, a no-slip stream function is at most a multiple of the velocity bound times
`-ρ`. Only the velocity in the layer enters. -/
theorem exists_stream_bound : ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ φ, IsNoSlipStream Ω φ →
    ∀ M, 0 ≤ M → ∀ r, r ≤ δ → (∀ y ∈ Ω.carrier, -(Ω.ρ y) ≤ r → ‖rotGrad φ y‖ ≤ M) →
      ∀ x ∈ Ω.carrier, -(Ω.ρ x) ≤ r → |φ x| ≤ C * M * (-(Ω.ρ x)) := by
  obtain ⟨C, δ, hC, hδ, hpath⟩ := Ω.exists_path_to_zero
  refine ⟨max 1 (2 * C), δ, le_max_left _ _, hδ, fun φ hφ M hM r hr hb x hx hxr => ?_⟩
  obtain ⟨v, s, hv, hs, hsC, hz, hbetween⟩ := hpath x hx (hxr.trans hr)
  have hρ : 0 ≤ -(Ω.ρ x) := by
    have : Ω.ρ x < 0 := hx
    linarith
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ (x + t • v) v) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((hφ.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1
  have hder : ∀ t ∈ Icc 0 s, ‖fderiv ℝ φ (x + t • v) v‖ ≤ 2 * M := by
    intro t ht
    have h1 := hbetween t ht
    rcases h1.2.lt_or_eq with h2 | h2
    · have h3 := hb (x + t • v) h2 (by linarith [h1.1])
      rw [Real.norm_eq_abs]
      calc |fderiv ℝ φ (x + t • v) v| ≤ 2 * ‖rotGrad φ (x + t • v)‖ * ‖v‖ :=
            abs_fderiv_apply_le _ _ _
        _ ≤ 2 * M * 1 := by gcongr
        _ = 2 * M := mul_one _
    · rw [hφ.grad_zero _ h2, zero_apply, norm_zero]
      positivity
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hline t).hasDerivWithinAt) hder (convex_Icc 0 s) (right_mem_Icc.mpr hs)
    (left_mem_Icc.mpr hs)
  simp only [zero_smul, add_zero, zero_sub, norm_neg, hφ.zero _ hz, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg hs] at hmvt
  calc |φ x| ≤ 2 * M * s := hmvt
    _ ≤ 2 * M * (C * (-(Ω.ρ x))) := by gcongr
    _ = 2 * C * M * (-(Ω.ρ x)) := by ring
    _ ≤ max 1 (2 * C) * M * (-(Ω.ρ x)) := by
        gcongr
        exact le_max_right _ _

/-- The stream function of the test field: the truncated stream function, cut off away from the
wall. -/
def testStream (h a : ℝ) (φ : Plane → ℝ) (x : Plane) : ℝ := wallCut Ω h x * trunc a (φ x)

variable {Ω}

theorem isNoSlipStream_testStream (h a : ℝ) {φ : Plane → ℝ} (hφ : IsNoSlipStream Ω φ) :
    IsNoSlipStream Ω (testStream Ω h a φ) where
  smooth := (contDiff_wallCut Ω h).mul ((contDiff_trunc a).comp hφ.smooth)
  zero z hz := by rw [testStream, hφ.zero z hz, trunc_zero, mul_zero]
  grad_zero z hz := by
    have h1 : ∀ i, pd i (testStream Ω h a φ) z = 0 := by
      intro i
      have h2 := pd_mul_comp i (contDiff_wallCut Ω h) (contDiff_trunc a) hφ.smooth z
      have h3 : pd i φ z = 0 := by
        rw [pd, hφ.grad_zero z hz, zero_apply]
      rw [h3, hφ.zero z hz, trunc_zero, mul_zero, mul_zero, zero_mul, add_zero] at h2
      exact h2
    ext v
    rw [fderiv_apply_eq, h1 0, h1 1]
    simp

variable (Ω) in
/-- The error terms, divided by the vorticity. -/
def layerError (ν h a : ℝ) (φ : Plane → ℝ) (x : Plane) : ℝ :=
  trunc a (φ x) * (pd 1 φ x * pd 0 (wallCut Ω h) x - pd 0 φ x * pd 1 (wallCut Ω h) x) -
    ν * (wallCut Ω h x * (deriv (deriv (trunc a)) (φ x) * (pd 0 φ x ^ 2 + pd 1 φ x ^ 2)) +
      2 * (deriv (trunc a) (φ x) *
        (pd 0 (wallCut Ω h) x * pd 0 φ x + pd 1 (wallCut Ω h) x * pd 1 φ x)) +
      trunc a (φ x) * lap (wallCut Ω h) x)

theorem pairing_eq (ν h a : ℝ) {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Plane) :
    lap φ x * fderiv ℝ φ x (rotGrad (testStream Ω h a φ) x) -
        ν * (lap φ x * lap (testStream Ω h a φ) x) =
      lap φ x * layerError Ω ν h a φ x -
        ν * (wallCut Ω h x * deriv (trunc a) (φ x) * lap φ x ^ 2) := by
  have h1 : ∀ i, pd i (testStream Ω h a φ) x = wallCut Ω h x *
      (deriv (trunc a) (φ x) * pd i φ x) + trunc a (φ x) * pd i (wallCut Ω h) x := fun i =>
    pd_mul_comp i (contDiff_wallCut Ω h) (contDiff_trunc a) hφ x
  have h2 : ∀ i, pd i (pd i (testStream Ω h a φ)) x = wallCut Ω h x *
      (deriv (trunc a) (φ x) * pd i (pd i φ) x +
        deriv (deriv (trunc a)) (φ x) * pd i φ x ^ 2) +
      2 * (deriv (trunc a) (φ x) * (pd i (wallCut Ω h) x * pd i φ x)) +
      trunc a (φ x) * pd i (pd i (wallCut Ω h)) x := fun i =>
    pd_pd_mul_comp i (contDiff_wallCut Ω h) (contDiff_trunc a) hφ x
  rw [fderiv_apply_eq, rotGrad_apply_zero, rotGrad_apply_one, layerError, h1, h1]
  simp only [lap]
  rw [h2, h2]
  ring

theorem continuous_layerError (ν h a : ℝ) {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (layerError Ω ν h a φ) := by
  have hχ := contDiff_wallCut Ω h
  have hΓ := contDiff_trunc a
  have hΓ' : ContDiff ℝ ∞ (deriv (trunc a)) := (contDiff_infty_iff_deriv.mp hΓ).2
  have hΓ'' : ContDiff ℝ ∞ (deriv (deriv (trunc a))) := (contDiff_infty_iff_deriv.mp hΓ').2
  have c0 : Continuous fun x => trunc a (φ x) := hΓ.continuous.comp hφ.continuous
  have c1 : Continuous fun x => deriv (trunc a) (φ x) := hΓ'.continuous.comp hφ.continuous
  have c2 : Continuous fun x => deriv (deriv (trunc a)) (φ x) := hΓ''.continuous.comp hφ.continuous
  have p : ∀ i, Continuous fun x => pd i φ x := fun i => (contDiff_pd i hφ).continuous
  have k : ∀ i, Continuous fun x => pd i (wallCut Ω h) x := fun i => (contDiff_pd i hχ).continuous
  exact (c0.mul (((p 1).mul (k 0)).sub ((p 0).mul (k 1)))).sub (continuous_const.mul
    (((hχ.continuous.mul (c2.mul (((p 0).pow 2).add ((p 1).pow 2)))).add
      (continuous_const.mul (c1.mul (((k 0).mul (p 0)).add ((k 1).mul (p 1)))))).add
      (c0.mul (contDiff_lap hχ).continuous)))

/-- With `a = σ ν` and `h = σ² ν` the error terms are of size `1 / σ`. -/
theorem abs_layerError_le {B L M ν σ : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hM : 1 ≤ M) (hν : 0 < ν)
    (hσ : 1 ≤ σ) {φ : Plane → ℝ} {x : Plane}
    (htr : ∀ s, |trunc (σ * ν) s| ≤ B * (σ * ν) ∧
      |deriv (deriv (trunc (σ * ν))) s| ≤ B / (σ * ν))
    (hφ : ‖rotGrad φ x‖ ≤ M)
    (hcut : (∀ i, |pd i (wallCut Ω (σ ^ 2 * ν)) x| ≤ L / (σ ^ 2 * ν)) ∧
      |lap (wallCut Ω (σ ^ 2 * ν)) x| ≤ L / (σ ^ 2 * ν) ^ 2) :
    |layerError Ω ν (σ ^ 2 * ν) (σ * ν) φ x| ≤ 9 * B * L * M ^ 2 / σ := by
  have hp : ∀ i, |pd i φ x| ≤ M := fun i => (abs_pd_le_norm i φ x).trans hφ
  have hp2 : ∀ i, pd i φ x ^ 2 ≤ M ^ 2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp i) 2
  have hw : |wallCut Ω (σ ^ 2 * ν) x| ≤ 1 := by
    rw [abs_of_nonneg (wallCut_nonneg Ω _ x)]
    exact wallCut_le_one Ω _ x
  have hd : |deriv (trunc (σ * ν)) (φ x)| ≤ 1 := by
    rw [abs_of_nonneg (deriv_trunc_nonneg _ _)]
    exact deriv_trunc_le_one _ _
  have hσ0 : 0 < σ := by linarith
  have ht := (htr (φ x)).1
  have hg := (htr (φ x)).2
  have e1 := abs_mul_le_of_le ht ((abs_sub_le_add _ _).trans
    (add_le_add (abs_mul_le_of_le (hp 1) (hcut.1 0)) (abs_mul_le_of_le (hp 0) (hcut.1 1))))
  have hs : |pd 0 φ x ^ 2 + pd 1 φ x ^ 2| ≤ M ^ 2 + M ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact add_le_add (hp2 0) (hp2 1)
  have e2 := abs_mul_le_of_le hw (abs_mul_le_of_le hg hs)
  have e3 := abs_mul_le_of_le (abs_of_pos (two_pos : (0 : ℝ) < 2)).le (abs_mul_le_of_le hd
    ((abs_add_le _ _).trans (add_le_add (abs_mul_le_of_le (hcut.1 0) (hp 0))
      (abs_mul_le_of_le (hcut.1 1) (hp 1)))))
  have e4 := abs_mul_le_of_le ht hcut.2
  have e5 := (abs_sub_le_add _ _).trans (add_le_add e1 (abs_mul_le_of_le (abs_of_pos hν).le
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e2 e3)) e4))))
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hMM : M ≤ M ^ 2 := le_self_pow₀ hM (by norm_num)
  have f1 : B * L * M ≤ B * L * M ^ 2 := by gcongr
  have f2 : B * M ^ 2 ≤ B * L * M ^ 2 := by
    calc B * M ^ 2 = B * 1 * M ^ 2 := by ring
      _ ≤ B * L * M ^ 2 := by gcongr
  have f3 : L * M / σ ≤ B * L * M ^ 2 := by
    calc L * M / σ ≤ L * M := div_le_self (by positivity) hσ
      _ = 1 * L * M := by ring
      _ ≤ B * L * M ^ 2 := by gcongr
  have f4 : B * L / σ ^ 2 ≤ B * L * M ^ 2 := by
    calc B * L / σ ^ 2 ≤ B * L := div_le_self (by positivity) (one_le_pow₀ hσ)
      _ = B * L * 1 := by ring
      _ ≤ B * L * M ^ 2 := by gcongr
  refine e5.trans ?_
  calc B * (σ * ν) * (M * (L / (σ ^ 2 * ν)) + M * (L / (σ ^ 2 * ν))) +
        ν * (1 * (B / (σ * ν) * (M ^ 2 + M ^ 2)) +
          2 * (1 * (L / (σ ^ 2 * ν) * M + L / (σ ^ 2 * ν) * M)) +
          B * (σ * ν) * (L / (σ ^ 2 * ν) ^ 2))
      = (2 * (B * L * M) + 2 * (B * M ^ 2) + 4 * (L * M / σ) + B * L / σ ^ 2) / σ := by
        field_simp
        ring
    _ ≤ 9 * B * L * M ^ 2 / σ := by
        gcongr
        linarith

/-- The error terms vanish near the wall, where the stream function is not truncated, and away from
the layer. -/
theorem layerError_eq_zero {ν h a r : ℝ} (hh : 0 < h) (ha : 0 < a) (hr : 2 * r < h)
    {φ : Plane → ℝ} {x : Plane} (hx : x ∈ Ω.carrier) (hφ : x ∈ Ω.strip r → |φ x| < a)
    (hxD : x ∉ Ω.strip h \ Ω.strip r) : layerError Ω ν h a φ x = 0 := by
  by_cases hxS : x ∈ Ω.strip h
  · have hxN : x ∈ Ω.strip r := by
      by_contra hcon
      exact hxD ⟨hxS, hcon⟩
    have h1 := wallCut_eventuallyEq_one Ω hh (hxN.2.trans_lt hr)
    rw [layerError, pd_eq_zero_of_eventuallyEq 0 h1, pd_eq_zero_of_eventuallyEq 1 h1,
      lap_eq_zero_of_eventuallyEq h1, deriv_deriv_trunc_eq_zero ha (hφ hxN)]
    ring
  · have h1 : 2 * h < -(Ω.ρ x) := by
      by_contra hcon
      exact hxS ⟨hx, not_lt.mp hcon⟩
    have h2 := wallCut_eventuallyEq_zero Ω hh h1
    rw [layerError, pd_eq_zero_of_eventuallyEq 0 h2, pd_eq_zero_of_eventuallyEq 1 h2,
      lap_eq_zero_of_eventuallyEq h2, h2.eq_of_nhds]
    ring

/-- The test field vanishes away from the layer. -/
theorem rotGrad_testStream_eq_zero {h a : ℝ} (hh : 0 < h) {φ : Plane → ℝ} {x : Plane}
    (hx : x ∈ Ω.carrier) (hxS : x ∉ Ω.strip h) : rotGrad (testStream Ω h a φ) x = 0 := by
  have h1 : 2 * h < -(Ω.ρ x) := by
    by_contra hcon
    exact hxS ⟨hx, not_lt.mp hcon⟩
  have h2 : testStream Ω h a φ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [wallCut_eventuallyEq_zero Ω hh h1] with y hy
    rw [testStream, hy, zero_mul]
  rw [rotGrad_eq, h2.fderiv_eq]
  simp

/-- With `a = σ ν` and `h = σ² ν` the test field is bounded. -/
theorem norm_rotGrad_testStream_le {B L M ν σ : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hν : 0 < ν) (hσ : 1 ≤ σ) {φ : Plane → ℝ} (hφs : ContDiff ℝ ∞ φ) {x : Plane}
    (htr : ∀ s, |trunc (σ * ν) s| ≤ B * (σ * ν)) (hφ : ‖rotGrad φ x‖ ≤ M)
    (hcut : ∀ i, |pd i (wallCut Ω (σ ^ 2 * ν)) x| ≤ L / (σ ^ 2 * ν)) :
    ‖rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x‖ ≤ 9 * B * L * M := by
  have hσ0 : 0 < σ := by linarith
  have hM0 : 0 < M := by linarith
  have hBL : 1 ≤ B * L := one_le_mul_of_one_le_of_one_le hB hL
  have h1 : ∀ i, |pd i (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x| ≤ 2 * (B * L * M) := by
    intro i
    have h2 := pd_mul_comp i (contDiff_wallCut Ω (σ ^ 2 * ν)) (contDiff_trunc (σ * ν)) hφs x
    have hw : |wallCut Ω (σ ^ 2 * ν) x| ≤ 1 := by
      rw [abs_of_nonneg (wallCut_nonneg Ω _ x)]
      exact wallCut_le_one Ω _ x
    have hd : |deriv (trunc (σ * ν)) (φ x)| ≤ 1 := by
      rw [abs_of_nonneg (deriv_trunc_nonneg _ _)]
      exact deriv_trunc_le_one _ _
    have h3 := (abs_add_le _ _).trans (add_le_add
      (abs_mul_le_of_le hw (abs_mul_le_of_le hd ((abs_pd_le_norm i φ x).trans hφ)))
      (abs_mul_le_of_le (htr (φ x)) (hcut i)))
    rw [show testStream Ω (σ ^ 2 * ν) (σ * ν) φ =
      fun y => wallCut Ω (σ ^ 2 * ν) y * trunc (σ * ν) (φ y) from rfl, h2]
    refine h3.trans ?_
    calc 1 * (1 * M) + B * (σ * ν) * (L / (σ ^ 2 * ν)) = M + B * L / σ := by
          field_simp
      _ ≤ M + B * L := by
          gcongr
          exact div_le_self (by positivity) hσ
      _ ≤ B * L * M + B * L * M := add_le_add (le_mul_of_one_le_left hM0.le hBL)
          (le_mul_of_one_le_right (by positivity) hM)
      _ = 2 * (B * L * M) := by ring
  calc ‖rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x‖
      ≤ |rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x 0| +
          |rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x 1| := norm_le_abs_add_abs _
    _ ≤ 2 * (B * L * M) + 2 * (B * L * M) := by
        rw [rotGrad_apply_zero, rotGrad_apply_one, abs_neg]
        exact add_le_add (h1 1) (h1 0)
    _ ≤ 9 * B * L * M := by nlinarith [mul_pos (mul_pos (by linarith : 0 < B)
        (by linarith : 0 < L)) hM0]

variable (Ω)

theorem integrableOn_strip {F : Type*} [NormedAddCommGroup F] {g : Plane → F} (hg : Continuous g)
    (h : ℝ) : IntegrableOn g (Ω.strip h) volume :=
  IntegrableOn.mono_set (integrable_carrier_of_continuous Ω hg) fun _ hx => hx.1

theorem volume_strip_ne_top (h : ℝ) : volume (Ω.strip h) ≠ ⊤ :=
  ((Ω.isBounded_carrier.subset fun _ hx => hx.1).measure_lt_top).ne

theorem strip_mono {h k : ℝ} (hk : h ≤ k) : Ω.strip h ⊆ Ω.strip k := fun _ hx =>
  ⟨hx.1, hx.2.trans (by linarith)⟩

/-- **One scale.** The vorticity below the distance `s ν` is controlled by the acceleration and the
vorticity between `s ν` and a larger multiple of `ν`. -/
theorem exists_hole_step : ∃ C h₀ : ℝ, 9 ≤ C ∧ 0 < h₀ ∧ ∀ M, 1 ≤ M → ∀ s, 1 ≤ s →
    ∀ ν, 0 < ν → ∀ φ q, IsNoSlipStream Ω φ → ContDiff ℝ ∞ q → (C * M * s) ^ 2 * ν ≤ h₀ →
      (∀ x ∈ Ω.strip ((C * M * s) ^ 2 * ν), ‖rotGrad φ x‖ ≤ M) → ∀ lam, 0 < lam →
        ν * (∫ x in Ω.strip (s * ν), lap φ x ^ 2) ≤
          C * M * (∫ x in Ω.strip ((C * M * s) ^ 2 * ν), ‖acceleration ν φ q x‖) +
            C * M ^ 2 * lam * (ν * (∫ x in Ω.strip ((C * M * s) ^ 2 * ν), lap φ x ^ 2) -
              ν * ∫ x in Ω.strip (s * ν), lap φ x ^ 2) + C * M ^ 2 / lam := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, hstream⟩ := exists_stream_bound Ω
  obtain ⟨L, hL, hcut⟩ := exists_bound_wallCut Ω
  obtain ⟨B, hB, htr⟩ := exists_trunc_bounds
  obtain ⟨V, h₁, hV, hh₁, hvol⟩ := Ω.exists_strip_volume
  have hBL : 1 ≤ B * L := one_le_mul_of_one_le_of_one_le hB hL
  obtain ⟨C, hCdef⟩ : ∃ C, C = 9 * C₁ * B * L * (1 + V) := ⟨_, rfl⟩
  have c1 : 9 * C₁ ≤ C := by
    have h1 : 1 ≤ B * L * (1 + V) := one_le_mul_of_one_le_of_one_le hBL (by linarith)
    calc 9 * C₁ = 9 * C₁ * 1 := (mul_one _).symm
      _ ≤ 9 * C₁ * (B * L * (1 + V)) := by gcongr
      _ = C := by
          rw [hCdef]
          ring
  have c2 : 9 * B * L * (1 + V) ≤ C := by
    calc 9 * B * L * (1 + V) = 1 * (9 * B * L * (1 + V)) := (one_mul _).symm
      _ ≤ C₁ * (9 * B * L * (1 + V)) := by gcongr
      _ = C := by
          rw [hCdef]
          ring
  have c3 : 9 * B * L ≤ C := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) c2
  have c4 : 9 * B * L * V ≤ C := le_trans (by gcongr; linarith) c2
  have c9 : 9 ≤ C := by linarith
  refine ⟨C, min 1 (min (δ₁ / 2) h₁), c9, lt_min one_pos (lt_min (by positivity) hh₁),
    fun M hM s hs ν hν φ q hφ hq hle hbd lam hlam => ?_⟩
  have hC0 : 0 < C := by linarith
  have hM0 : 0 < M := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = C * M * s := ⟨_, rfl⟩
  rw [← hσ] at hle hbd ⊢
  have hσ9 : 9 * s ≤ σ := by
    rw [hσ]
    gcongr
    calc (9 : ℝ) = 9 * 1 := (mul_one _).symm
      _ ≤ C * M := by gcongr
  have hσ1 : 1 ≤ σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hσσ : σ ≤ σ ^ 2 := le_self_pow₀ hσ1 (by norm_num)
  have hh : 0 < σ ^ 2 * ν := by positivity
  have ha : 0 < σ * ν := by positivity
  have hh1 : σ ^ 2 * ν ≤ 1 := hle.trans (min_le_left _ _)
  have hh2 : 2 * (σ ^ 2 * ν) ≤ δ₁ := by
    have := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hh3 : σ ^ 2 * ν ≤ h₁ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsσ : 2 * (s * ν) < σ ^ 2 * ν := by
    have : 2 * s < σ ^ 2 := by linarith
    calc 2 * (s * ν) = 2 * s * ν := by ring
      _ < σ ^ 2 * ν := by gcongr
  have hNS : Ω.strip (s * ν) ⊆ Ω.strip (σ ^ 2 * ν) := strip_mono Ω (by linarith [mul_pos hs0 hν])
  have hφN : ∀ x ∈ Ω.strip (s * ν), |φ x| < σ * ν := by
    intro x hx
    have h1 := hstream φ hφ M hM0.le (2 * (σ ^ 2 * ν)) hh2 (fun y hy hy' => hbd y ⟨hy, hy'⟩) x
      hx.1 (hNS hx).2
    calc |φ x| ≤ C₁ * M * (-(Ω.ρ x)) := h1
      _ ≤ C₁ * M * (2 * (s * ν)) := by
          gcongr
          exact hx.2
      _ = 2 * C₁ * (M * s * ν) := by ring
      _ < C * (M * s * ν) := by
          gcongr
          linarith
      _ = σ * ν := by
          rw [hσ]
          ring
  -- the error vanishes near the wall and away from the layer
  have hE0 : ∀ x ∈ Ω.carrier, x ∉ Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν) →
      layerError Ω ν (σ ^ 2 * ν) (σ * ν) φ x = 0 := fun x hx hxD =>
    layerError_eq_zero hh ha hsσ hx (hφN x) hxD
  have hEb : ∀ x ∈ Ω.strip (σ ^ 2 * ν),
      |layerError Ω ν (σ ^ 2 * ν) (σ * ν) φ x| ≤ 9 * B * L * M ^ 2 / σ := fun x hx =>
    abs_layerError_le hB hL hM hν hσ1 (htr _ ha) (hbd x hx) (hcut _ hh hh1 x hx.1)
  -- the test field
  have hΘ := isNoSlipStream_testStream (Ω := Ω) (σ ^ 2 * ν) (σ * ν) hφ
  have hΘ0 : ∀ x ∈ Ω.carrier, x ∉ Ω.strip (σ ^ 2 * ν) →
      rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x = 0 := fun x hx hxS =>
    rotGrad_testStream_eq_zero hh hx hxS
  have hΘb : ∀ x ∈ Ω.strip (σ ^ 2 * ν),
      ‖rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x‖ ≤ C * M := fun x hx =>
    (norm_rotGrad_testStream_le hB hL hM hν hσ1 hφ.smooth (fun r => (htr _ ha r).1) (hbd x hx)
      (hcut _ hh hh1 x hx.1).1).trans (by gcongr)
  -- the identity
  have hω : Continuous (lap φ) := (contDiff_lap hφ.smooth).continuous
  have hEc := continuous_layerError (Ω := Ω) ν (σ ^ 2 * ν) (σ * ν) hφ.smooth
  have hPc : Continuous fun x => wallCut Ω (σ ^ 2 * ν) x * deriv (trunc (σ * ν)) (φ x) *
      lap φ x ^ 2 :=
    ((contDiff_wallCut Ω _).continuous.mul (((contDiff_infty_iff_deriv.mp
      (contDiff_trunc (σ * ν))).2.continuous).comp hφ.smooth.continuous)).mul (hω.pow 2)
  have hid := integral_inner_acceleration Ω ν hφ.smooth hq hΘ
  simp_rw [pairing_eq ν (σ ^ 2 * ν) (σ * ν) hφ.smooth] at hid
  have i1 : Integrable (fun x => lap φ x * layerError Ω ν (σ ^ 2 * ν) (σ * ν) φ x)
      (volume.restrict Ω.carrier) := integrable_carrier_of_continuous Ω (hω.mul hEc)
  have i2 : Integrable (fun x => ν * (wallCut Ω (σ ^ 2 * ν) x * deriv (trunc (σ * ν)) (φ x) *
      lap φ x ^ 2)) (volume.restrict Ω.carrier) :=
    (integrable_carrier_of_continuous Ω hPc).const_mul ν
  rw [integral_sub i1 i2, integral_const_mul] at hid
  have hP0 : ∀ x, 0 ≤ wallCut Ω (σ ^ 2 * ν) x * deriv (trunc (σ * ν)) (φ x) * lap φ x ^ 2 :=
    fun x => mul_nonneg (mul_nonneg (wallCut_nonneg Ω _ x) (deriv_trunc_nonneg _ _)) (sq_nonneg _)
  -- the main term
  have b1 : ∫ x in Ω.strip (s * ν), lap φ x ^ 2 ≤ ∫ x in Ω.carrier,
      wallCut Ω (σ ^ 2 * ν) x * deriv (trunc (σ * ν)) (φ x) * lap φ x ^ 2 := by
    calc ∫ x in Ω.strip (s * ν), lap φ x ^ 2
        = ∫ x in Ω.strip (s * ν),
            wallCut Ω (σ ^ 2 * ν) x * deriv (trunc (σ * ν)) (φ x) * lap φ x ^ 2 := by
          refine setIntegral_congr_fun (Ω.measurableSet_strip _) fun x hx => ?_
          have h1 := (wallCut_eventuallyEq_one Ω hh (hx.2.trans_lt hsσ)).eq_of_nhds
          simp only [h1, deriv_trunc_eq_one ha (hφN x hx).le, one_mul]
      _ ≤ _ := setIntegral_mono_set (integrable_carrier_of_continuous Ω hPc)
          (Eventually.of_forall hP0) (Eventually.of_forall fun x hx => hx.1)
  -- the error terms
  have hD : ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν), lap φ x ^ 2 =
      (∫ x in Ω.strip (σ ^ 2 * ν), lap φ x ^ 2) - ∫ x in Ω.strip (s * ν), lap φ x ^ 2 :=
    setIntegral_sdiff (Ω.measurableSet_strip _) (integrableOn_strip Ω (hω.pow 2) _) hNS
  have hD0 : 0 ≤ ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν), lap φ x ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hDm : MeasurableSet (Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν)) :=
    (Ω.measurableSet_strip _).diff (Ω.measurableSet_strip _)
  have hDvol : volume.real (Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν)) ≤ V * (σ ^ 2 * ν) :=
    (measureReal_mono sdiff_subset (volume_strip_ne_top Ω _)).trans (hvol _ hh hh3)
  have b2 : ∫ x in Ω.carrier, lap φ x * layerError Ω ν (σ ^ 2 * ν) (σ * ν) φ x ≤
      9 * B * L * M ^ 2 * (lam * (ν * ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν), lap φ x ^ 2)) +
        9 * B * L * M ^ 2 * V / (4 * lam) := by
    have hDi : IntegrableOn (fun x => lap φ x ^ 2) (Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν)) volume :=
      (integrableOn_strip Ω (hω.pow 2) _).mono_set sdiff_subset
    have hDc : IntegrableOn (fun _ : Plane => 9 * B * L * M ^ 2 * (1 / (4 * lam * ν * σ ^ 2)))
        (Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν)) volume :=
      integrableOn_const (measure_ne_top_of_subset sdiff_subset (volume_strip_ne_top Ω _))
    have h1 : ∫ x in Ω.carrier, lap φ x * layerError Ω ν (σ ^ 2 * ν) (σ * ν) φ x =
        ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
          lap φ x * layerError Ω ν (σ ^ 2 * ν) (σ * ν) φ x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.measurableSet_carrier
        (fun x hx => hx.1.1) fun x hx => by rw [hE0 x hx.1 hx.2, mul_zero]
    have h2 : ∀ x ∈ Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
        lap φ x * layerError Ω ν (σ ^ 2 * ν) (σ * ν) φ x ≤
          9 * B * L * M ^ 2 * (lam * ν) * lap φ x ^ 2 +
            9 * B * L * M ^ 2 * (1 / (4 * lam * ν * σ ^ 2)) := by
      intro x hx
      have h3 := (le_abs_self _).trans (abs_mul_le_of_le (le_refl |lap φ x|) (hEb x hx.1))
      have h4 : |lap φ x| / σ ≤ lam * ν * lap φ x ^ 2 + 1 / (4 * lam * ν * σ ^ 2) := by
        have h5 : lam * ν * |lap φ x| ^ 2 + 1 / (4 * lam * ν * σ ^ 2) - |lap φ x| / σ =
            (2 * lam * ν * |lap φ x| * σ - 1) ^ 2 / (4 * lam * ν * σ ^ 2) := by
          field_simp
          ring
        have h6 : 0 ≤ (2 * lam * ν * |lap φ x| * σ - 1) ^ 2 / (4 * lam * ν * σ ^ 2) := by
          positivity
        rw [← sq_abs (lap φ x)]
        linarith
      calc lap φ x * layerError Ω ν (σ ^ 2 * ν) (σ * ν) φ x
          ≤ |lap φ x| * (9 * B * L * M ^ 2 / σ) := h3
        _ = 9 * B * L * M ^ 2 * (|lap φ x| / σ) := by ring
        _ ≤ 9 * B * L * M ^ 2 * (lam * ν * lap φ x ^ 2 + 1 / (4 * lam * ν * σ ^ 2)) := by gcongr
        _ = _ := by ring
    rw [h1]
    calc ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
          lap φ x * layerError Ω ν (σ ^ 2 * ν) (σ * ν) φ x
        ≤ ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
            (9 * B * L * M ^ 2 * (lam * ν) * lap φ x ^ 2 +
              9 * B * L * M ^ 2 * (1 / (4 * lam * ν * σ ^ 2))) :=
          setIntegral_mono_on ((integrableOn_strip Ω (hω.mul hEc) _).mono_set sdiff_subset)
            ((hDi.const_mul (9 * B * L * M ^ 2 * (lam * ν))).fun_add hDc) hDm h2
      _ = 9 * B * L * M ^ 2 * (lam * ν) *
            (∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν), lap φ x ^ 2) +
          9 * B * L * M ^ 2 * (1 / (4 * lam * ν * σ ^ 2)) *
            volume.real (Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν)) := by
          rw [integral_add (hDi.const_mul _) hDc, integral_const_mul, setIntegral_const,
            smul_eq_mul]
          ring
      _ ≤ 9 * B * L * M ^ 2 * (lam * ν) *
            (∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν), lap φ x ^ 2) +
          9 * B * L * M ^ 2 * (1 / (4 * lam * ν * σ ^ 2)) * (V * (σ ^ 2 * ν)) := by gcongr
      _ = _ := by
          field_simp
  -- the acceleration
  have hAc := continuous_acceleration ν hφ.smooth hq
  have b3 : -∫ x in Ω.carrier, ⟪acceleration ν φ q x,
      rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x⟫ ≤
        C * M * ∫ x in Ω.strip (σ ^ 2 * ν), ‖acceleration ν φ q x‖ := by
    have hi : IntegrableOn (fun x => C * M * ‖acceleration ν φ q x‖) (Ω.strip (σ ^ 2 * ν)) volume :=
      (integrableOn_strip Ω hAc.norm _).const_mul _
    have h1 : ∫ x in Ω.carrier, ⟪acceleration ν φ q x,
        rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x⟫ =
        ∫ x in Ω.strip (σ ^ 2 * ν), ⟪acceleration ν φ q x,
          rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x⟫ :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.measurableSet_carrier
        (fun x hx => hx.1) fun x hx => by rw [hΘ0 x hx.1 hx.2, inner_zero_right]
    have h2 : ‖∫ x in Ω.strip (σ ^ 2 * ν), ⟪acceleration ν φ q x,
        rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x⟫‖ ≤
        ∫ x in Ω.strip (σ ^ 2 * ν), C * M * ‖acceleration ν φ q x‖ := by
      refine norm_integral_le_of_norm_le hi ?_
      refine ae_restrict_of_forall_mem (Ω.measurableSet_strip _) fun x hx => ?_
      calc ‖⟪acceleration ν φ q x, rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x⟫‖
          ≤ ‖acceleration ν φ q x‖ * ‖rotGrad (testStream Ω (σ ^ 2 * ν) (σ * ν) φ) x‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖acceleration ν φ q x‖ * (C * M) := by
            gcongr
            exact hΘb x hx
        _ = _ := mul_comm _ _
    rw [integral_const_mul, ← h1, Real.norm_eq_abs] at h2
    exact (neg_le_abs _).trans h2
  -- conclusion
  have hQ : 9 * B * L * M ^ 2 ≤ C * M ^ 2 := by gcongr
  have hQV : 9 * B * L * M ^ 2 * V / (4 * lam) ≤ C * M ^ 2 / lam := by
    calc 9 * B * L * M ^ 2 * V / (4 * lam) = 9 * B * L * V * M ^ 2 / lam / 4 := by
          field_simp
      _ ≤ C * M ^ 2 / lam / 4 := by gcongr
      _ ≤ C * M ^ 2 / lam := div_le_self (by positivity) (by norm_num)
  have hfin : 9 * B * L * M ^ 2 *
      (lam * (ν * ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν), lap φ x ^ 2)) ≤
        C * M ^ 2 * lam * (ν * (∫ x in Ω.strip (σ ^ 2 * ν), lap φ x ^ 2) -
          ν * ∫ x in Ω.strip (s * ν), lap φ x ^ 2) := by
    rw [← mul_sub, ← hD]
    calc 9 * B * L * M ^ 2 *
          (lam * (ν * ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν), lap φ x ^ 2))
        ≤ C * M ^ 2 * (lam * (ν * ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν), lap φ x ^ 2)) := by
          gcongr
      _ = _ := by ring
  have b1' := mul_le_mul_of_nonneg_left b1 hν.le
  linarith

/-- **Hole filling over many scales.** The vorticity below the distance `s ν` is controlled by the
acceleration below the distance `K ν`, up to a small multiple of the total dissipation. -/
theorem exists_hole_filling {M : ℝ} (hM : 1 ≤ M) : ∃ C h₀ : ℝ, 1 ≤ C ∧ 0 < h₀ ∧
    ∀ δ > 0, ∀ s, 1 ≤ s → ∃ K, s ≤ K ∧ ∀ ν, 0 < ν → K * ν ≤ h₀ → ∀ φ q, IsNoSlipStream Ω φ →
      ContDiff ℝ ∞ q → (∀ x ∈ Ω.strip (K * ν), ‖rotGrad φ x‖ ≤ M) →
        ν * (∫ x in Ω.strip (s * ν), lap φ x ^ 2) ≤
          C * (∫ x in Ω.strip (K * ν), ‖acceleration ν φ q x‖) +
            δ * (1 + ν * ∫ x in Ω.carrier, lap φ x ^ 2) := by
  obtain ⟨C, h₀, hC, hh₀, hstep⟩ := exists_hole_step Ω
  have hCM : 9 ≤ C * M := by
    calc (9 : ℝ) = 9 * 1 := (mul_one _).symm
      _ ≤ C * M := by gcongr
  refine ⟨C * M, h₀, by linarith, hh₀, fun δ hδ => ?_⟩
  have hQ : 0 < C * M ^ 2 := by positivity
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = C * M ^ 2 / δ := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    positivity
  have hQlam : C * M ^ 2 / lam = δ := by
    rw [hlam]
    field_simp
  obtain ⟨r, hr⟩ : ∃ r, r = C * M ^ 2 * lam := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have hθ0 : 0 ≤ r / (1 + r) := by positivity
  have hθ1 : r / (1 + r) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have key : ∀ n : ℕ, ∀ s, 1 ≤ s → ∃ K, s ≤ K ∧ ∀ ν, 0 < ν → K * ν ≤ h₀ → ∀ φ q,
      IsNoSlipStream Ω φ → ContDiff ℝ ∞ q → (∀ x ∈ Ω.strip (K * ν), ‖rotGrad φ x‖ ≤ M) →
        ν * (∫ x in Ω.strip (s * ν), lap φ x ^ 2) ≤
          C * M * (∫ x in Ω.strip (K * ν), ‖acceleration ν φ q x‖) + δ +
            (r / (1 + r)) ^ n * (ν * ∫ x in Ω.carrier, lap φ x ^ 2) := by
    intro n
    induction n with
    | zero =>
      refine fun s hs => ⟨s, le_rfl, fun ν hν _ φ q hφ hq _ => ?_⟩
      have hω : Continuous (lap φ) := (contDiff_lap hφ.smooth).continuous
      have h1 : ∫ x in Ω.strip (s * ν), lap φ x ^ 2 ≤ ∫ x in Ω.carrier, lap φ x ^ 2 :=
        setIntegral_mono_set (integrable_carrier_of_continuous Ω (hω.pow 2))
          (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall fun x hx => hx.1)
      have h2 : 0 ≤ ∫ x in Ω.strip (s * ν), ‖acceleration ν φ q x‖ :=
        integral_nonneg fun x => norm_nonneg _
      have h3 : 0 ≤ C * M * ∫ x in Ω.strip (s * ν), ‖acceleration ν φ q x‖ := by positivity
      have h4 := mul_le_mul_of_nonneg_left h1 hν.le
      rw [pow_zero, one_mul]
      linarith
    | succ n ih =>
      intro s hs
      have hσ1 : 1 ≤ C * M * s := one_le_mul_of_one_le_of_one_le (by linarith) hs
      have hsσ : s ≤ (C * M * s) ^ 2 := by
        calc s = 1 * s := (one_mul _).symm
          _ ≤ C * M * s := by
              gcongr
              linarith
          _ ≤ (C * M * s) ^ 2 := le_self_pow₀ hσ1 (by norm_num)
      obtain ⟨K, hK, hKb⟩ := ih ((C * M * s) ^ 2) (one_le_pow₀ hσ1)
      refine ⟨K, hsσ.trans hK, fun ν hν hle φ q hφ hq hbd => ?_⟩
      have hKν : (C * M * s) ^ 2 * ν ≤ K * ν := by gcongr
      have hsub := strip_mono Ω hKν
      have h1 := hstep M hM s hs ν hν φ q hφ hq (hKν.trans hle) (fun x hx => hbd x (hsub hx))
        lam hlam0
      have h2 := hKb ν hν hle φ q hφ hq hbd
      have hAc := continuous_acceleration ν hφ.smooth hq
      have h3 : ∫ x in Ω.strip ((C * M * s) ^ 2 * ν), ‖acceleration ν φ q x‖ ≤
          ∫ x in Ω.strip (K * ν), ‖acceleration ν φ q x‖ :=
        setIntegral_mono_set (integrableOn_strip Ω hAc.norm _)
          (Eventually.of_forall fun x => norm_nonneg _) (Eventually.of_forall hsub)
      have h4 : C * M * ∫ x in Ω.strip ((C * M * s) ^ 2 * ν), ‖acceleration ν φ q x‖ ≤
          C * M * ∫ x in Ω.strip (K * ν), ‖acceleration ν φ q x‖ := by gcongr
      rw [hQlam, ← hr] at h1
      have h5 := mul_le_mul_of_nonneg_left h2 hr0.le
      have h6 : r = r / (1 + r) * (1 + r) := by field_simp
      refine le_of_mul_le_mul_left (a := 1 + r) ?_ (by positivity)
      have h7 : (1 + r) * (C * M * (∫ x in Ω.strip (K * ν), ‖acceleration ν φ q x‖) + δ +
          (r / (1 + r)) ^ (n + 1) * (ν * ∫ x in Ω.carrier, lap φ x ^ 2)) =
          (C * M * (∫ x in Ω.strip (K * ν), ‖acceleration ν φ q x‖) + δ) +
            r * (C * M * (∫ x in Ω.strip (K * ν), ‖acceleration ν φ q x‖) + δ +
              (r / (1 + r)) ^ n * (ν * ∫ x in Ω.carrier, lap φ x ^ 2)) := by
        rw [pow_succ]
        field_simp
        ring
      rw [h7]
      linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hθ1
  intro s hs
  obtain ⟨K, hK, hKb⟩ := key n s hs
  refine ⟨K, hK, fun ν hν hle φ q hφ hq hbd => ?_⟩
  have h1 := hKb ν hν hle φ q hφ hq hbd
  have h2 : 0 ≤ ν * ∫ x in Ω.carrier, lap φ x ^ 2 :=
    mul_nonneg hν.le (integral_nonneg fun x => sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right hn.le h2
  linarith

end TruthMines.NoSlipInviscidLimit
