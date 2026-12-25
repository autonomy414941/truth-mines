module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Topology.ContinuousMap.Algebra
public import TruthMines.Core.Analysis.ODE.LocalFlow
public import TruthMines.Core.Analysis.ODE.Nemytskii
import Mathlib.Tactic.NormNum

/-!
# Smooth dependence and variational equations for parameter-dependent ODE flows

Using the implicit function theorem on the Banach space `C([-1, 1], E)` applied to the
time-rescaled Picard integral operator (following Robbin / Lang / Duistermaat–Kolk), we prove:

* Short-time joint `C^n` smoothness (`1 ≤ n ≤ ∞`) of parameter-dependent local ODE flows in
  `(t, t₀, x, p)`, with no finite-dimensionality assumption.
* Propagation to full-domain joint `C^n` smoothness along any open product domain by finite
  time-stepping and uniqueness.
* The linear variational equations for `D_x Φ` and `D_p Φ` (via a unified parametric derivative
  theorem) and local invertibility of the spatial Jacobian `D_x Φ`.
-/

@[expose] public section

open Filter Set Metric
open scoped ContDiff Topology NNReal

noncomputable section

namespace TruthMines.Core.Analysis.ODE

set_option autoImplicit false

section ShortTime

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Short-time joint `C^n` smoothness (`1 ≤ n ≤ ∞`) of the local flow of a parameter-dependent
nonautonomous vector field `v(t, x, p)` around `(t₀, t₀, x₀, p₀)`. Any integral curve staying
in `U` on an open interval containing `t₀'` and `t` agrees with `φ (t, t₀', x, p)` on the ball. -/
theorem exists_shortTime_smooth_flow {n : ℕ∞ω} (hn1 : 1 ≤ n) (hn : n ≤ ∞)
    {v : ℝ × E × P → E} {U : Set (ℝ × E × P)}
    {t₀ : ℝ} {x₀ : E} {p₀ : P}
    (hU : IsOpen U) (hv : ContDiffOn ℝ n v U) (hmem : (t₀, x₀, p₀) ∈ U) :
    ∃ (φ : ℝ × ℝ × E × P → E) (δ : ℝ), 0 < δ ∧
      ContDiffOn ℝ n φ (ball (t₀, t₀, x₀, p₀) δ) ∧
      (∀ {t t₀' a b : ℝ} {x : E} {p : P} {β : ℝ → E},
        (t, t₀', x, p) ∈ ball (t₀, t₀, x₀, p₀) δ →
        t ∈ Ioo a b → t₀' ∈ Ioo a b →
        (∀ u ∈ Ioo a b, HasDerivAt β (v (u, β u, p)) u ∧ (u, β u, p) ∈ U) →
        β t₀' = x →
        β t = φ (t, t₀', x, p)) := by
  let Param := ℝ × ℝ × E × P
  let Path := C(UnitTime, E)
  let embed : Param × Path → C(UnitTime, ℝ × E × P) :=
    fun q => affinePathCLM E P (q.1.1, q.1.2.1, q.1.2.2.2, q.2)
  let F : Param × Path → Path :=
    fun q => q.2 - ContinuousLinearMap.const ℝ UnitTime q.1.2.2.1 -
      q.1.2.1 • volterraCLM E (nemytskii v (embed q))
  let q₀ : Param := (t₀, 0, x₀, p₀)
  let γ₀ : Path := ContinuousLinearMap.const ℝ UnitTime x₀
  let u₀ : Param × Path := (q₀, γ₀)
  have hembed₀ : embed u₀ ∈ pathOpen UnitTime U := by
    intro τ
    change (t₀ + 0 * τ.1, x₀, p₀) ∈ U
    simpa using hmem
  have hembed_cd : ContDiff ℝ n embed := by
    let lin : (Param × Path) →L[ℝ] (ℝ × ℝ × P × Path) :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × E × P)).comp (ContinuousLinearMap.fst ℝ Param Path)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (E × P)).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × E × P)).comp (ContinuousLinearMap.fst ℝ Param Path))).prod
          (((ContinuousLinearMap.snd ℝ E P).comp
              ((ContinuousLinearMap.snd ℝ ℝ (E × P)).comp
                ((ContinuousLinearMap.snd ℝ ℝ (ℝ × E × P)).comp (ContinuousLinearMap.fst ℝ Param Path)))).prod
            (ContinuousLinearMap.snd ℝ Param Path)))
    exact ((affinePathCLM E P).comp lin).contDiff
  have hF_cd_at : ∀ u : Param × Path, embed u ∈ pathOpen UnitTime U → ContDiffAt ℝ n F u := by
    intro u hu
    have hnem : ContDiffAt ℝ n (fun q => nemytskii v (embed q)) u :=
      (contDiffAt_nemytskii hn hU hv hu).comp u hembed_cd.contDiffAt
    have hT : ContDiffAt ℝ n (fun q : Param × Path => q.1.2.1) u :=
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
    have hx : ContDiffAt ℝ n (fun q : Param × Path => ContinuousLinearMap.const ℝ UnitTime q.1.2.2.1) u :=
      (ContinuousLinearMap.const ℝ (M := E) UnitTime).contDiff.contDiffAt.comp u
        (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).contDiffAt
    exact (contDiff_snd.contDiffAt.sub hx).sub
      (hT.smul ((volterraCLM E).contDiff.contDiffAt.comp u hnem))
  have hF_cd : ContDiffAt ℝ n F u₀ := hF_cd_at u₀ hembed₀
  have hF_cd1 : ContDiffAt ℝ 1 F u₀ := hF_cd.of_le hn1
  have hF_zero : F u₀ = 0 := by
    ext τ
    change x₀ - x₀ - (0 : ℝ) • _ = 0
    simp
  have hderiv_γ : HasFDerivAt (fun γ : Path => F (q₀, γ)) (ContinuousLinearMap.id ℝ Path) γ₀ := by
    have hsimp : (fun γ : Path => F (q₀, γ)) = fun γ => γ - ContinuousLinearMap.const ℝ UnitTime x₀ := by
      funext γ
      change γ - ContinuousLinearMap.const ℝ UnitTime x₀ - (0 : ℝ) • _ = γ - ContinuousLinearMap.const ℝ UnitTime x₀
      simp
    rw [hsimp]
    exact (hasFDerivAt_id γ₀).sub_const (ContinuousLinearMap.const ℝ UnitTime x₀)
  have hcomp_eq : fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ Param Path =
      ContinuousLinearMap.id ℝ Path := by
    have h1 : HasFDerivAt (fun γ : Path => F (q₀, γ))
        (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ Param Path) γ₀ :=
      ((hF_cd1.differentiableAt one_ne_zero).hasFDerivAt).comp γ₀ (hasFDerivAt_prodMk_right q₀ γ₀)
    exact h1.unique hderiv_γ
  have hinv : (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ Param Path).IsInvertible := by
    rw [hcomp_eq]
    exact ⟨ContinuousLinearEquiv.refl ℝ Path, rfl⟩
  let ψ : Param → Path := hF_cd1.implicitFunction one_ne_zero hinv
  have hψ_cd1 : ContDiffAt ℝ 1 ψ q₀ := hF_cd1.contDiffAt_implicitFunction one_ne_zero hinv
  have hψ_self : ψ q₀ = γ₀ := hF_cd1.implicitFunction_apply_self one_ne_zero hinv
  have hψ_eq : ∀ᶠ q in 𝓝 q₀, F (q, ψ q) = 0 := by
    simpa [hF_zero] using hF_cd1.eventually_apply_implicitFunction one_ne_zero hinv
  have hψ_mem : ∀ᶠ q in 𝓝 q₀, embed (q, ψ q) ∈ pathOpen UnitTime U := by
    have hcont : ContinuousAt (fun q => embed (q, ψ q)) q₀ :=
      hembed_cd.continuous.continuousAt.comp (continuousAt_id.prodMk hψ_cd1.continuousAt)
    have h0 : embed (q₀, ψ q₀) ∈ pathOpen UnitTime U := by rwa [hψ_self]
    exact hcont.preimage_mem_nhds ((isOpen_pathOpen hU).mem_nhds h0)
  have hψ_inv_ev : ∀ᶠ q in 𝓝 q₀,
      (fderiv ℝ F (q, ψ q) ∘L ContinuousLinearMap.inr ℝ Param Path).IsInvertible := by
    have hcont_fd : ContinuousAt (fun q => fderiv ℝ F (q, ψ q) ∘L ContinuousLinearMap.inr ℝ Param Path) q₀ := by
      have hfd1 : ContinuousAt (fderiv ℝ F) (q₀, ψ q₀) := by
        rw [hψ_self]; exact (hF_cd1.fderiv_right (m := 0) (by simp)).continuousAt
      have hcomp_cont : ContinuousAt (fun q => fderiv ℝ F (q, ψ q)) q₀ :=
        ContinuousAt.comp (g := fderiv ℝ F) (f := fun q => (q, ψ q)) hfd1 (continuousAt_id.prodMk hψ_cd1.continuousAt)
      exact ((ContinuousLinearMap.compL ℝ Path (Param × Path) Path).flip
        (ContinuousLinearMap.inr ℝ Param Path)).continuous.continuousAt.comp hcomp_cont
    have hinv0 : (fderiv ℝ F (q₀, ψ q₀) ∘L ContinuousLinearMap.inr ℝ Param Path).IsInvertible := by
      simpa [hψ_self] using hinv
    exact hcont_fd.tendsto.eventually hinv0.eventually_nhds
  have hψ_cont_ev : ∀ᶠ q in 𝓝 q₀, ContinuousAt ψ q :=
    (hψ_cd1.eventually (by simp : (1 : ℕ∞ω) ≠ ∞)).mono (fun _ h => h.continuousAt)
  have hpn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℕ∞ω) < 1) hn1)
  have hψ_cd_ev : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ n ψ q := by
    filter_upwards [hψ_eq, eventually_eventually_nhds.mpr hψ_eq, hψ_mem, hψ_inv_ev, hψ_cont_ev] with q hqF hqF_ev hqmem hqinv hqcont
    have hFq : ContDiffAt ℝ n F (q, ψ q) := hF_cd_at (q, ψ q) hqmem
    have hq_cd : ContDiffAt ℝ n (hFq.implicitFunction hpn hqinv) q :=
      hFq.contDiffAt_implicitFunction hpn hqinv
    refine hq_cd.congr_of_eventuallyEq ?_
    have hiff := hFq.eventually_apply_eq_iff_implicitFunction hpn hqinv
    have htend : Tendsto (fun q' => (q', ψ q')) (𝓝 q) (𝓝 (q, ψ q)) :=
      continuousAt_id.prodMk hqcont
    have hmem_nhds : ∀ᶠ q' in 𝓝 q, F (q', ψ q') = F (q, ψ q) := by
      rw [hqF]
      exact hqF_ev
    exact (htend.eventually hiff |>.and hmem_nhds).mono fun q' ⟨h1, h2⟩ => (h1.mp h2).symm
  let rescale : ℝ × ℝ × E × P → Param := fun w => (w.2.1, 2 * (w.1 - w.2.1), w.2.2.1, w.2.2.2)
  have hrescale_cd : ContDiff ℝ n rescale := by
    have h1 : ContDiff ℝ n (fun w : ℝ × ℝ × E × P => w.2.1) := contDiff_fst.comp contDiff_snd
    have h2 : ContDiff ℝ n (fun w : ℝ × ℝ × E × P => 2 * (w.1 - w.2.1)) :=
      contDiff_const.mul (contDiff_fst.sub h1)
    have h3 : ContDiff ℝ n (fun w : ℝ × ℝ × E × P => w.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have h4 : ContDiff ℝ n (fun w : ℝ × ℝ × E × P => w.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  let half : UnitTime := ⟨(1 / 2 : ℝ), by norm_num⟩
  let φ : ℝ × ℝ × E × P → E := fun w => ContinuousMap.evalCLM ℝ (M := E) half (ψ (rescale w))
  have hrescale₀ : rescale (t₀, t₀, x₀, p₀) = q₀ := by
    simp [rescale, q₀]
  have hres_tend : Tendsto rescale (𝓝 (t₀, t₀, x₀, p₀)) (𝓝 q₀) := by
    rw [← hrescale₀]
    exact hrescale_cd.continuous.continuousAt.tendsto
  have hcd_ev : ∀ᶠ w in 𝓝 (t₀, t₀, x₀, p₀), ContDiffAt ℝ n φ w := by
    filter_upwards [hres_tend.eventually hψ_cd_ev] with w hw
    exact (ContinuousMap.evalCLM ℝ (M := E) half).contDiff.contDiffAt.comp w (hw.comp w hrescale_cd.contDiffAt)
  have hgood_ev : ∀ᶠ w in 𝓝 (t₀, t₀, x₀, p₀),
      F (rescale w, ψ (rescale w)) = 0 ∧ embed (rescale w, ψ (rescale w)) ∈ pathOpen UnitTime U :=
    hres_tend.eventually (hψ_eq.and hψ_mem)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (hcd_ev.and hgood_ev)
  refine ⟨φ, δ, hδpos, fun w hw => (hδ hw).1.contDiffWithinAt, ?_⟩
  intro t t₀' a b x p β hw ht ht₀' hβ hinit
  have hFeq : F (rescale (t, t₀', x, p), ψ (rescale (t, t₀', x, p))) = 0 := (hδ hw).2.1
  have hmem_path : embed (rescale (t, t₀', x, p), ψ (rescale (t, t₀', x, p))) ∈ pathOpen UnitTime U :=
    (hδ hw).2.2
  set T : ℝ := 2 * (t - t₀')
  set γ : Path := ψ (rescale (t, t₀', x, p))
  have hint_eq : ∀ s : UnitTime,
      γ s = x + T • ∫ τ in (0 : ℝ)..s.1, v (t₀' + T * (clampUnit τ).1, γ (clampUnit τ), p) := by
    intro s
    have hs := congrArg (fun g : Path => g s) hFeq
    change γ s - x - T • (∫ τ in (0 : ℝ)..s.1,
      nemytskii v (embed (rescale (t, t₀', x, p), γ)) (clampUnit τ)) = 0 at hs
    have hsub := sub_eq_zero.mp hs
    have hval : γ s = x + T • ∫ τ in (0 : ℝ)..s.1,
        nemytskii v (embed (rescale (t, t₀', x, p), γ)) (clampUnit τ) := by
      rw [← hsub]
      abel
    rw [hval]
    congr 2
    apply intervalIntegral.integral_congr
    intro τ _
    exact nemytskii_apply hv.continuousOn hmem_path (clampUnit τ)
  by_cases hteq : t = t₀'
  · subst hteq
    have hT0 : T = 0 := by simp [T]
    have hγhalf := hint_eq half
    simp [hT0] at hγhalf
    simpa [φ, γ, hinit] using hγhalf.symm
  · have hTne : T ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hteq)
    have hTabs : 0 < |T| := abs_pos.mpr hTne
    let α : ℝ → E := fun u => γ (clampUnit ((u - t₀') / T))
    let lo : ℝ := max a (t₀' - |T|)
    let hi : ℝ := min b (t₀' + |T|)
    have ht₀'_lo : t₀' ∈ Ioo lo hi :=
      ⟨max_lt ht₀'.1 (by linarith), lt_min ht₀'.2 (by linarith)⟩
    have ht_dist : |t - t₀'| < |T| := by
      have : |T| = 2 * |t - t₀'| := by simp [T, abs_mul]
      linarith [abs_pos.mpr (sub_ne_zero.mpr hteq)]
    have ht_lo : t ∈ Ioo lo hi :=
      ⟨max_lt ht.1 (by linarith [(abs_lt.mp ht_dist).1]),
       lt_min ht.2 (by linarith [(abs_lt.mp ht_dist).2])⟩
    have hparam_mem : ∀ u ∈ Ioo (t₀' - |T|) (t₀' + |T|), (u - t₀') / T ∈ Ioo (-1 : ℝ) 1 := by
      intro u hu
      have habs_u : |u - t₀'| < |T| := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [mem_Ioo, ← abs_lt, abs_div]
      exact (div_lt_one hTabs).mpr habs_u
    have hα_U : ∀ u ∈ Ioo (t₀' - |T|) (t₀' + |T|), (u, α u, p) ∈ U := by
      intro u hu
      have hmem_s := hparam_mem u hu
      have hcl := clampUnit_val_of_mem (Ioo_subset_Icc_self hmem_s)
      have hmp := hmem_path (clampUnit ((u - t₀') / T))
      change (t₀' + T * (clampUnit ((u - t₀') / T)).1, γ (clampUnit ((u - t₀') / T)), p) ∈ U at hmp
      rw [hcl, mul_div_cancel₀ _ hTne, add_sub_cancel] at hmp
      exact hmp
    let integrand : ℝ → E := fun τ => v (t₀' + T * (clampUnit τ).1, γ (clampUnit τ), p)
    have hint_cont : Continuous integrand := by
      have hcomp_cont : Continuous (fun τ : ℝ =>
          (t₀' + T * (clampUnit τ).1, γ (clampUnit τ), p)) :=
        (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp (continuous_projIcc (h := by norm_num))))).prodMk
          ((γ.continuous.comp (continuous_projIcc (h := by norm_num))).prodMk continuous_const)
      exact hv.continuousOn.comp_continuous hcomp_cont (fun τ => hmem_path (clampUnit τ))
    have hα_deriv : ∀ u ∈ Ioo (t₀' - |T|) (t₀' + |T|), HasDerivAt α (v (u, α u, p)) u := by
      intro u hu
      have hmem_s := hparam_mem u hu
      let s0 : ℝ := (u - t₀') / T
      have hs0 : s0 ∈ Ioo (-1 : ℝ) 1 := hmem_s
      let prim : ℝ → E := fun s => x + T • ∫ τ in (0 : ℝ)..s, integrand τ
      have hprim_deriv : HasDerivAt prim (T • integrand s0) s0 := by
        have hi := intervalIntegral.integral_hasDerivAt_right
          (hint_cont.intervalIntegrable 0 s0)
          (hint_cont.stronglyMeasurableAtFilter _ _)
          hint_cont.continuousAt
        exact (hi.const_smul T).const_add x
      have hlin_deriv : HasDerivAt (fun w => (w - t₀') / T) (1 / T) u := by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id u).sub_const t₀').div_const T
      have hcomp_deriv : HasDerivAt (fun w => prim ((w - t₀') / T))
          ((1 / T) • (T • integrand s0)) u := by
        have := hprim_deriv.hasFDerivAt.comp_hasDerivAt u hlin_deriv
        simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using this
      have hsimp_val : (1 / T) • (T • integrand s0) = v (u, α u, p) := by
        rw [smul_smul, one_div_mul_cancel hTne, one_smul]
        have hcl : (clampUnit s0 : ℝ) = s0 := clampUnit_val_of_mem (Ioo_subset_Icc_self hs0)
        change v (t₀' + T * (clampUnit s0).1, γ (clampUnit s0), p) = v (u, α u, p)
        rw [hcl, show s0 = (u - t₀') / T from rfl, mul_div_cancel₀ _ hTne, add_sub_cancel]
      rw [hsimp_val] at hcomp_deriv
      refine hcomp_deriv.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
      change γ (clampUnit ((w - t₀') / T)) = x + T • ∫ τ in (0 : ℝ)..(w - t₀') / T, integrand τ
      rw [hint_eq (clampUnit ((w - t₀') / T)), clampUnit_val_of_mem (Ioo_subset_Icc_self (hparam_mem w hw))]
    have hα_init : α t₀' = x := by
      have h0 := hint_eq ⟨0, by norm_num⟩
      have hcl0 : clampUnit 0 = ⟨0, by norm_num⟩ := by ext; exact clampUnit_val_of_mem (by norm_num)
      simpa [α, hcl0] using h0
    have hα_t : α t = φ (t, t₀', x, p) := by
      have hval : (t - t₀') / T = (1 / 2 : ℝ) := by
        change (t - t₀') / (2 * (t - t₀')) = 1 / 2
        field_simp [sub_ne_zero.mpr hteq]
      have hcl : clampUnit ((t - t₀') / T) = half := by
        ext
        rw [hval, clampUnit_val_of_mem (by norm_num : (1 / 2 : ℝ) ∈ Icc (-1) 1)]
      simp [α, hcl, φ, γ]
    let vp : ℝ × E → E := fun q => v (q.1, q.2, p)
    let Up : Set (ℝ × E) := {q | (q.1, q.2, p) ∈ U}
    have hUp : IsOpen Up := hU.preimage (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have hvp : ContDiffOn ℝ 1 vp Up :=
      (hv.of_le hn1).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn (fun _ h => h)
    have huniq := eqOn_of_hasDerivAt_Ioo hUp hvp ht₀'_lo
      (fun u hu => hβ u ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩)
      (fun u hu =>
        have hu' : u ∈ Ioo (t₀' - |T|) (t₀' + |T|) :=
          ⟨lt_of_le_of_lt (le_max_right _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
        ⟨hα_deriv u hu', hα_U u hu'⟩)
      (hinit.trans hα_init.symm)
    rw [huniq ht_lo, hα_t]

/-- Full-domain joint `C^n` smoothness (`1 ≤ n ≤ ∞`) of any parameter-dependent nonautonomous
flow on an open product domain `Ioo a b × Ioo a b × W_x × W_p`. -/
theorem contDiffOn_flow_of_hasDerivAt {n : ℕ∞ω} (hn1 : 1 ≤ n) (hn : n ≤ ∞)
    {v : ℝ × E × P → E} {U : Set (ℝ × E × P)}
    {a b : ℝ} {W_x : Set E} {W_p : Set P}
    {Φ : ℝ → ℝ → E → P → E}
    (hU : IsOpen U) (hv : ContDiffOn ℝ n v U)
    (hWx : IsOpen W_x) (hWp : IsOpen W_p)
    (hmem : ∀ {t t₀' : ℝ} {x : E} {p : P},
      t ∈ Ioo a b → t₀' ∈ Ioo a b → x ∈ W_x → p ∈ W_p → (t, Φ t t₀' x p, p) ∈ U)
    (hinit : ∀ {t₀' : ℝ} {x : E} {p : P},
      t₀' ∈ Ioo a b → x ∈ W_x → p ∈ W_p → Φ t₀' t₀' x p = x)
    (hderiv : ∀ {t t₀' : ℝ} {x : E} {p : P},
      t ∈ Ioo a b → t₀' ∈ Ioo a b → x ∈ W_x → p ∈ W_p →
      HasDerivAt (fun s => Φ s t₀' x p) (v (t, Φ t t₀' x p, p)) t) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ × E × P => Φ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ioo a b ×ˢ Ioo a b ×ˢ W_x ×ˢ W_p) := by
  let D : Set (ℝ × ℝ × E × P) := Ioo a b ×ˢ Ioo a b ×ˢ W_x ×ˢ W_p
  have hD : IsOpen D := isOpen_Ioo.prod (isOpen_Ioo.prod (hWx.prod hWp))
  refine fun q₀ hq₀ => (ContDiffAt.contDiffWithinAt ?_)
  rcases q₀ with ⟨t₁, t₀', x₀, p₀⟩
  rcases hq₀ with ⟨ht₁, ht₀', hx₀, hp₀⟩
  let τ : ℝ → ℝ := fun s => t₀' + s * (t₁ - t₀')
  let ξ : ℝ → E := fun s => Φ (τ s) t₀' x₀ p₀
  have hτ_mem : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Ioo a b := by
    intro s hs
    have h1 : min t₀' t₁ ≤ τ s := by
      rcases le_total t₀' t₁ with h | h
      · rw [min_eq_left h]; dsimp [τ]; nlinarith [hs.1]
      · rw [min_eq_right h]; dsimp [τ]; nlinarith [hs.2]
    have h2 : τ s ≤ max t₀' t₁ := by
      rcases le_total t₀' t₁ with h | h
      · rw [max_eq_right h]; dsimp [τ]; nlinarith [hs.2]
      · rw [max_eq_left h]; dsimp [τ]; nlinarith [hs.1]
    exact ⟨lt_of_lt_of_le (lt_min ht₀'.1 ht₁.1) h1, lt_of_le_of_lt h2 (max_lt ht₀'.2 ht₁.2)⟩
  have hξ_cont : ContinuousOn (fun s => (τ s, ξ s)) (Icc (0 : ℝ) 1) := by
    intro s hs
    have hτs : ContinuousAt τ s := (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    have hΦs : ContinuousAt (fun u => Φ u t₀' x₀ p₀) (τ s) :=
      (hderiv (hτ_mem s hs) ht₀' hx₀ hp₀).continuousAt
    exact (hτs.prodMk (hΦs.comp hτs)).continuousWithinAt
  have hlocal : ∀ s : Icc (0 : ℝ) 1,
      ∃ (φ : ℝ × ℝ × E × P → E) (δ η : ℝ), 0 < δ ∧ 0 < η ∧
        ContDiffOn ℝ n φ (ball (τ s.1, τ s.1, ξ s.1, p₀) δ) ∧
        (∀ {t t₀'' c d : ℝ} {x : E} {p : P} {β : ℝ → E},
          (t, t₀'', x, p) ∈ ball (τ s.1, τ s.1, ξ s.1, p₀) δ →
          t ∈ Ioo c d → t₀'' ∈ Ioo c d →
          (∀ u ∈ Ioo c d, HasDerivAt β (v (u, β u, p)) u ∧ (u, β u, p) ∈ U) →
          β t₀'' = x → β t = φ (t, t₀'', x, p)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, |u - s.1| < η →
          dist (τ u) (τ s.1) < δ ∧ dist (ξ u) (ξ s.1) < δ) := by
    intro s
    obtain ⟨φ, δ, hδpos, hφ_cd, hφ_uniq⟩ :=
      exists_shortTime_smooth_flow hn1 hn hU hv (hmem (hτ_mem s.1 s.2) ht₀' hx₀ hp₀)
    have hc : ContinuousWithinAt (fun u => (τ u, ξ u)) (Icc (0 : ℝ) 1) s.1 := hξ_cont s.1 s.2
    obtain ⟨η, hηpos, hη⟩ := Metric.continuousWithinAt_iff.mp hc δ hδpos
    refine ⟨φ, δ, η, hδpos, hηpos, hφ_cd, hφ_uniq, ?_⟩
    intro u hu hdist
    have h := hη hu (by simpa [Real.dist_eq] using hdist)
    rw [Prod.dist_eq, max_lt_iff] at h
    exact h
  choose φ δ η hδpos hηpos hφ_cd hφ_uniq hηbound using hlocal
  have hcover : (Icc (0 : ℝ) 1) ⊆ ⋃ s : Icc (0 : ℝ) 1, ball s.1 (η s / 2) := by
    intro s hs
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, mem_ball_self (half_pos (hηpos ⟨s, hs⟩))⟩
  obtain ⟨fin, hfin⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_ball) hcover
  have hfin_ne : fin.Nonempty := by
    have h0 := hfin ⟨le_rfl, zero_le_one⟩
    simp only [mem_iUnion] at h0
    obtain ⟨s, hs, _⟩ := h0
    exact ⟨s, hs⟩
  let ηmin : ℝ := fin.inf' hfin_ne (fun s => η s / 2)
  have hηmin_pos : 0 < ηmin := (Finset.lt_inf'_iff hfin_ne).mpr (fun s _ => half_pos (hηpos s))
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ηmin)
  have hm_pos : 0 < m := by
    by_contra hm0
    push Not at hm0
    have : m = 0 := Nat.eq_zero_of_le_zero hm0
    subst this
    have : (0 : ℝ) < 1 / ηmin := by positivity
    linarith
  have hm_step : (1 : ℝ) / m < ηmin := by
    have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    rw [div_lt_iff₀ hm_r]
    rw [div_lt_iff₀ hηmin_pos] at hm
    linarith
  let σ : ℕ → ℝ × ℝ × E × P → ℝ := fun j q => q.2.1 + ((j : ℝ) / m) * (q.1 - q.2.1)
  have hσ_cd : ∀ j : ℕ, ContDiff ℝ n (σ j) := fun j =>
    (contDiff_fst.comp contDiff_snd).add
      (contDiff_const.mul (contDiff_fst.sub (contDiff_fst.comp contDiff_snd)))
  have hσ_base : ∀ j ≤ m, σ j (t₁, t₀', x₀, p₀) = τ ((j : ℝ) / m) := fun _ _ => rfl
  have hr_mem : ∀ j ≤ m, ((j : ℝ) / m) ∈ Icc (0 : ℝ) 1 := by
    intro j hj
    have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    exact ⟨by positivity, (div_le_one hm_r).mpr (by exact_mod_cast hj)⟩
  have hbuild : ∀ j ≤ m, ∃ g : ℝ × ℝ × E × P → E,
      ContDiffAt ℝ n g (t₁, t₀', x₀, p₀) ∧
      (∀ᶠ q in 𝓝 (t₁, t₀', x₀, p₀), g q = Φ (σ j q) q.2.1 q.2.2.1 q.2.2.2) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun q => q.2.2.1,
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt, ?_⟩
      filter_upwards [hD.mem_nhds ⟨ht₁, ht₀', hx₀, hp₀⟩] with q hq
      simp only [σ, Nat.cast_zero, zero_div, zero_mul, add_zero]
      exact (hinit hq.2.1 hq.2.2.1 hq.2.2.2).symm
    | succ j ih =>
      obtain ⟨g, hg_cd, hg_ev⟩ := ih (Nat.le_of_succ_le hj)
      have hcov := hfin (hr_mem j (Nat.le_of_succ_le hj))
      simp only [mem_iUnion, mem_ball, Real.dist_eq] at hcov
      obtain ⟨s, hs_fin, hs_dist⟩ := hcov
      have hη_s : η s / 2 ≥ ηmin := Finset.inf'_le (fun u => η u / 2) hs_fin
      have hd1 : |(j : ℝ) / m - s.1| < η s := by linarith [hηpos s]
      have hd2 : |((j + 1 : ℕ) : ℝ) / m - s.1| < η s := by
        have hstep_eq : ((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m = (1 : ℝ) / m := by
          push_cast; ring
        have htri : |((j + 1 : ℕ) : ℝ) / m - s.1| ≤ (1 : ℝ) / m + |(j : ℝ) / m - s.1| := by
          calc
            |((j + 1 : ℕ) : ℝ) / m - s.1|
                = |(((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m) + ((j : ℝ) / m - s.1)| := by ring_nf
            _ ≤ |((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m| + |(j : ℝ) / m - s.1| := abs_add_le _ _
            _ = (1 : ℝ) / m + |(j : ℝ) / m - s.1| := by rw [hstep_eq, abs_of_pos (by positivity)]
        linarith [hm_step, hη_s, hs_dist]
      have hb1 := hηbound s ((j : ℝ) / m) (hr_mem j (Nat.le_of_succ_le hj)) hd1
      have hb2 := hηbound s (((j + 1 : ℕ) : ℝ) / m) (hr_mem (j + 1) hj) hd2
      let pack : ℝ × ℝ × E × P → ℝ × ℝ × E × P :=
        fun q => (σ (j + 1) q, σ j q, g q, q.2.2.2)
      have hpack_cd : ContDiffAt ℝ n pack (t₁, t₀', x₀, p₀) :=
        (hσ_cd (j + 1)).contDiffAt.prodMk
          ((hσ_cd j).contDiffAt.prodMk
            (hg_cd.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt))
      have hpack_val : pack (t₁, t₀', x₀, p₀) =
          (τ (((j + 1 : ℕ) : ℝ) / m), τ ((j : ℝ) / m), ξ ((j : ℝ) / m), p₀) := by
        have hgv := hg_ev.self_of_nhds
        simp [pack, hgv, hσ_base j (Nat.le_of_succ_le hj), hσ_base (j + 1) hj, ξ]
      have hpack_mem : pack (t₁, t₀', x₀, p₀) ∈ ball (τ s.1, τ s.1, ξ s.1, p₀) (δ s) := by
        rw [hpack_val, mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨hb2.1, ?_⟩
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hb1.1, ?_⟩
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hb1.2, by simpa using hδpos s⟩
      refine ⟨fun q => φ s (pack q), ?_, ?_⟩
      · exact ((hφ_cd s).contDiffAt (isOpen_ball.mem_nhds hpack_mem)).comp (t₁, t₀', x₀, p₀) hpack_cd
      · have hpack_ev : ∀ᶠ q in 𝓝 (t₁, t₀', x₀, p₀),
            pack q ∈ ball (τ s.1, τ s.1, ξ s.1, p₀) (δ s) :=
          hpack_cd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hpack_mem)
        have hσ_mem_ev : ∀ (k : ℕ), k ≤ m → ∀ᶠ q in 𝓝 (t₁, t₀', x₀, p₀), σ k q ∈ Ioo a b := by
          intro k hk
          exact (hσ_cd k).continuous.continuousAt.preimage_mem_nhds
            (isOpen_Ioo.mem_nhds (by rw [hσ_base k hk]; exact hτ_mem _ (hr_mem k hk)))
        filter_upwards [hpack_ev, hg_ev, hD.mem_nhds ⟨ht₁, ht₀', hx₀, hp₀⟩,
          hσ_mem_ev j (Nat.le_of_succ_le hj), hσ_mem_ev (j + 1) hj] with q hqp hqg hqD hσj hσj1
        exact (hφ_uniq s hqp hσj1 hσj
          (fun u hu => ⟨hderiv hu hqD.2.1 hqD.2.2.1 hqD.2.2.2, hmem hu hqD.2.1 hqD.2.2.1 hqD.2.2.2⟩)
          hqg.symm).symm
  obtain ⟨g, hg_cd, hg_ev⟩ := hbuild m le_rfl
  refine hg_cd.congr_of_eventuallyEq ?_
  filter_upwards [hg_ev] with q hq
  have hσm : σ m q = q.1 := by
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    simp [σ, div_self hm_ne]
  rw [hq, hσm]

/-- Joint `C^n` smoothness of a `LocalFlow` on its open product domain. -/
theorem LocalFlow.contDiffOn_flow {n : ℕ∞ω} (hn1 : 1 ≤ n) (hn : n ≤ ∞)
    {v : ℝ × E × P → E} {U : Set (ℝ × E × P)}
    {t₀ : ℝ} {x₀ : E} {p₀ : P} (Φ : LocalFlow v U t₀ x₀ p₀)
    (hU : IsOpen U) (hv : ContDiffOn ℝ n v U) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ × E × P => Φ.flow q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius) ×ˢ
       Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius) ×ˢ
       ball x₀ Φ.xRadius ×ˢ ball p₀ Φ.pRadius) :=
  contDiffOn_flow_of_hasDerivAt hn1 hn hU hv isOpen_ball isOpen_ball
    Φ.mem_domain Φ.flow_init Φ.hasDerivAt_flow

/-- Joint `C^n` smoothness of an `AutonomousLocalFlow` on its open product domain. -/
theorem AutonomousLocalFlow.contDiffOn_flow {n : ℕ∞ω} (hn1 : 1 ≤ n) (hn : n ≤ ∞)
    {V : E × P → E} {U : Set (E × P)}
    {x₀ : E} {p₀ : P} (Φ : AutonomousLocalFlow V U x₀ p₀)
    (hU : IsOpen U) (hV : ContDiffOn ℝ n V U) :
    ContDiffOn ℝ n (fun q : ℝ × E × P => Φ.flow q.1 q.2.1 q.2.2)
      (Ioo (-Φ.timeRadius) Φ.timeRadius ×ˢ ball x₀ Φ.xRadius ×ˢ ball p₀ Φ.pRadius) := by
  intro q hq
  rcases q with ⟨t, x, p⟩
  rcases hq with ⟨ht, hx, hp⟩
  let R := Φ.timeRadius
  have ht_abs : |t| < R := abs_lt.mpr ht
  let ε : ℝ := (R - |t|) / (4 * (|t| + 1))
  have hεpos : 0 < ε := by positivity
  let Wt : Set ℝ := {t' : ℝ | (1 + 2 * ε) * |t'| < R}
  have hWt_open : IsOpen Wt := isOpen_lt (continuous_const.mul continuous_id.abs) continuous_const
  have ht_Wt : t ∈ Wt := by
    change (1 + 2 * ε) * |t| < R
    have hden : 0 < 4 * (|t| + 1) := by positivity
    have hfrac : |t| / (|t| + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hval : 2 * ε * |t| = ((R - |t|) / 2) * (|t| / (|t| + 1)) := by
      dsimp [ε]; field_simp [hden.ne']; ring
    nlinarith [sub_pos.mpr ht_abs]
  let v_sc : ℝ × E × (ℝ × P) → E := fun w => w.2.2.1 • V (w.2.1, w.2.2.2)
  let U_sc : Set (ℝ × E × (ℝ × P)) := {w | (w.2.1, w.2.2.2) ∈ U}
  have hU_sc : IsOpen U_sc :=
    hU.preimage ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hv_sc : ContDiffOn ℝ n v_sc U_sc := by
    have ht_cd : ContDiff ℝ n (fun w : ℝ × E × (ℝ × P) => w.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have harg_cd : ContDiff ℝ n (fun w : ℝ × E × (ℝ × P) => (w.2.1, w.2.2.2)) :=
      (contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact ht_cd.contDiffOn.smul (hV.comp harg_cd.contDiffOn (fun _ h => h))
  have hscaled_mem : ∀ {s s₀ t' : ℝ},
      s ∈ Ioo (-ε) (1 + ε) → s₀ ∈ Ioo (-ε) (1 + ε) → t' ∈ Wt →
      (s - s₀) * t' ∈ Ioo (-R) R := by
    intro s s₀ t' hs hs₀ ht'
    rw [mem_Ioo, ← abs_lt, abs_mul]
    have hs_diff : |s - s₀| ≤ 1 + 2 * ε := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, hs₀.1, hs₀.2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs_diff (abs_nonneg t')) ht'
  let Ψ : ℝ → ℝ → E → (ℝ × P) → E := fun s s₀ y tp => Φ.flow ((s - s₀) * tp.1) y tp.2
  have hΨ_cd := contDiffOn_flow_of_hasDerivAt (Φ := Ψ) hn1 hn hU_sc hv_sc isOpen_ball
    (hWt_open.prod isOpen_ball)
    (fun hs hs₀ hy htp => Φ.mem_domain (hscaled_mem hs hs₀ htp.1) hy htp.2)
    (fun _ hy htp => by simp [Ψ, Φ.flow_zero hy htp.2])
    (fun {s s₀ y tp} hs hs₀ hy htp => by
      have hd0 := Φ.hasDerivAt_flow (hscaled_mem hs hs₀ htp.1) hy htp.2
      have hlin : HasDerivAt (fun r : ℝ => (r - s₀) * tp.1) (1 * tp.1) s :=
        ((hasDerivAt_id s).sub_const s₀).mul_const tp.1
      have hcomp := hd0.hasFDerivAt.comp_hasDerivAt s hlin
      exact hcomp.congr_deriv (by simp [Ψ, v_sc]))
  let pack : ℝ × E × P → ℝ × ℝ × E × (ℝ × P) := fun w => (1, 0, w.2.1, (w.1, w.2.2))
  have hpack_cd : ContDiff ℝ n pack :=
    contDiff_const.prodMk (contDiff_const.prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
  have hopen_dom : IsOpen (Ioo (-ε) (1 + ε) ×ˢ Ioo (-ε) (1 + ε) ×ˢ
      ball x₀ Φ.xRadius ×ˢ (Wt ×ˢ ball p₀ Φ.pRadius)) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_ball.prod (hWt_open.prod isOpen_ball)))
  have hpack_mem : pack (t, x, p) ∈ Ioo (-ε) (1 + ε) ×ˢ Ioo (-ε) (1 + ε) ×ˢ
      ball x₀ Φ.xRadius ×ˢ (Wt ×ˢ ball p₀ Φ.pRadius) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hx, ht_Wt, hp⟩
  have hcomp_cd : ContDiffAt ℝ n (fun w : ℝ × E × P => Ψ (pack w).1 (pack w).2.1
      (pack w).2.2.1 (pack w).2.2.2) (t, x, p) :=
    (hΨ_cd.contDiffAt (hopen_dom.mem_nhds hpack_mem)).comp (t, x, p) hpack_cd.contDiffAt
  have heq : (fun w : ℝ × E × P => Ψ (pack w).1 (pack w).2.1 (pack w).2.2.1 (pack w).2.2.2) =
      (fun w : ℝ × E × P => Φ.flow w.1 w.2.1 w.2.2) := by
    funext w; simp [Ψ, pack]
  rw [heq] at hcomp_cd
  exact hcomp_cd.contDiffWithinAt

end ShortTime

section Variational

variable {E P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Unified linear variational equation for any `C¹` family of initial states `x_init : Q → E`
and parameters `p_init : Q → P`. -/
theorem hasDerivAt_fderiv_flow_param
    {v : ℝ × E × P → E} {U : Set (ℝ × E × P)}
    {a b t₀' : ℝ} {W_x : Set E} {W_p : Set P} {W_q : Set Q} {q₀ : Q}
    {Φ : ℝ → ℝ → E → P → E} {x_init : Q → E} {p_init : Q → P}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    (hWx : IsOpen W_x) (hWp : IsOpen W_p) (hWq : IsOpen W_q)
    (ht₀' : t₀' ∈ Ioo a b) (hq₀ : q₀ ∈ W_q)
    (hx_cd : ContDiffOn ℝ 1 x_init W_q) (hp_cd : ContDiffOn ℝ 1 p_init W_q)
    (hx_mem : ∀ q ∈ W_q, x_init q ∈ W_x) (hp_mem : ∀ q ∈ W_q, p_init q ∈ W_p)
    (hmem : ∀ {t t₁ : ℝ} {x : E} {p : P},
      t ∈ Ioo a b → t₁ ∈ Ioo a b → x ∈ W_x → p ∈ W_p → (t, Φ t t₁ x p, p) ∈ U)
    (hinit : ∀ {t₁ : ℝ} {x : E} {p : P},
      t₁ ∈ Ioo a b → x ∈ W_x → p ∈ W_p → Φ t₁ t₁ x p = x)
    (hderiv : ∀ {t t₁ : ℝ} {x : E} {p : P},
      t ∈ Ioo a b → t₁ ∈ Ioo a b → x ∈ W_x → p ∈ W_p →
      HasDerivAt (fun s => Φ s t₁ x p) (v (t, Φ t t₁ x p, p)) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    let Ψ : ℝ → Q → E := fun s q => Φ s t₀' (x_init q) (p_init q)
    let Y : ℝ → Q →L[ℝ] E := fun s => fderiv ℝ (Ψ s) q₀
    let DxV : ℝ → E →L[ℝ] E := fun s =>
      (fderiv ℝ v (s, Ψ s q₀, p_init q₀)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × P)).comp (ContinuousLinearMap.inl ℝ E P))
    let DpV : ℝ → P →L[ℝ] E := fun s =>
      (fderiv ℝ v (s, Ψ s q₀, p_init q₀)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × P)).comp (ContinuousLinearMap.inr ℝ E P))
    Y t₀' = fderiv ℝ x_init q₀ ∧
    HasDerivAt Y ((DxV t).comp (Y t) + (DpV t).comp (fderiv ℝ p_init q₀)) t := by
  intro Ψ Y DxV DpV
  have hΦ_cd : ContDiffOn ℝ 1 (fun w : ℝ × ℝ × E × P => Φ w.1 w.2.1 w.2.2.1 w.2.2.2)
      (Ioo a b ×ˢ Ioo a b ×ˢ W_x ×ˢ W_p) :=
    contDiffOn_flow_of_hasDerivAt le_rfl (by simp) hU hv hWx hWp hmem hinit hderiv
  have hΨ_cd : ContDiffOn ℝ 1 (Function.uncurry Ψ) (Ioo a b ×ˢ W_q) :=
    hΦ_cd.comp
      (contDiff_fst.contDiffOn.prodMk (contDiff_const.contDiffOn.prodMk
        ((hx_cd.comp contDiff_snd.contDiffOn (fun _ h => h.2)).prodMk
          (hp_cd.comp contDiff_snd.contDiffOn (fun _ h => h.2)))))
      (fun w hw => ⟨hw.1, ht₀', hx_mem w.2 hw.2, hp_mem w.2 hw.2⟩)
  let H : ℝ × Q → ℝ × E × P := fun w => (w.1, Ψ w.1 w.2, p_init w.2)
  have hH_cd : ContDiffOn ℝ 1 H (Ioo a b ×ˢ W_q) :=
    contDiff_fst.contDiffOn.prodMk (hΨ_cd.prodMk (hp_cd.comp contDiff_snd.contDiffOn (fun _ h => h.2)))
  let G : ℝ × Q → E := fun w => v (H w)
  have hG_cd : ContDiffOn ℝ 1 G (Ioo a b ×ˢ W_q) :=
    hv.comp hH_cd (fun w hw => hmem hw.1 ht₀' (hx_mem w.2 hw.2) (hp_mem w.2 hw.2))
  let G' : ℝ × Q → Q →L[ℝ] E := fun w =>
    (fderiv ℝ G w).comp (ContinuousLinearMap.inr ℝ ℝ Q)
  have hG'_cont : ContinuousOn G' (Ioo a b ×ˢ W_q) := by
    have hfd_cont := hG_cd.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod hWq) le_rfl
    exact ((ContinuousLinearMap.compL ℝ Q (ℝ × Q) E).flip (ContinuousLinearMap.inr ℝ ℝ Q)).continuous.comp_continuousOn hfd_cont
  have hG'_eq : ∀ s ∈ Ioo a b, ∀ q ∈ W_q,
      G' (s, q) =
        ((fderiv ℝ v (s, Ψ s q, p_init q)).comp
          ((ContinuousLinearMap.inr ℝ ℝ (E × P)).comp (ContinuousLinearMap.inl ℝ E P))).comp
          (fderiv ℝ (Ψ s) q) +
        ((fderiv ℝ v (s, Ψ s q, p_init q)).comp
          ((ContinuousLinearMap.inr ℝ ℝ (E × P)).comp (ContinuousLinearMap.inr ℝ E P))).comp
          (fderiv ℝ p_init q) := by
    intro s hs q hq
    have hGd : HasFDerivAt G (fderiv ℝ G (s, q)) (s, q) :=
      ((hG_cd.contDiffAt ((isOpen_Ioo.prod hWq).mem_nhds ⟨hs, hq⟩)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 : HasFDerivAt (fun q' => G (s, q')) (G' (s, q)) q :=
      hGd.comp q (hasFDerivAt_prodMk_right s q)
    have hvd : HasFDerivAt v (fderiv ℝ v (s, Ψ s q, p_init q)) (s, Ψ s q, p_init q) :=
      ((hv.contDiffAt (hU.mem_nhds (hmem hs ht₀' (hx_mem q hq) (hp_mem q hq)))).differentiableAt one_ne_zero).hasFDerivAt
    have hΨd : HasFDerivAt (Ψ s) (fderiv ℝ (Ψ s) q) q :=
      (((hΨ_cd.contDiffAt ((isOpen_Ioo.prod hWq).mem_nhds ⟨hs, hq⟩)).comp q
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero).hasFDerivAt
    have hpd : HasFDerivAt p_init (fderiv ℝ p_init q) q :=
      ((hp_cd.contDiffAt (hWq.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun q' => v (s, Ψ s q', p_init q'))
        ((fderiv ℝ v (s, Ψ s q, p_init q)).comp
          ((0 : Q →L[ℝ] ℝ).prod ((fderiv ℝ (Ψ s) q).prod (fderiv ℝ p_init q)))) q :=
      hvd.comp q ((hasFDerivAt_const s q).prodMk (hΨd.prodMk hpd))
    have heq := h1.unique h2
    ext ξ
    have hξ := congrArg (fun L : Q →L[ℝ] E => L ξ) heq
    rw [hξ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, add_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply]
    have hsplit : ((0 : ℝ), (fderiv ℝ (Ψ s) q ξ, fderiv ℝ p_init q ξ)) =
        (0, (fderiv ℝ (Ψ s) q ξ, 0)) + (0, (0, fderiv ℝ p_init q ξ)) := by
      ext <;> simp
    rw [hsplit, map_add]
  have hY_int : ∀ s ∈ Ioo a b, Y s = fderiv ℝ x_init q₀ + ∫ σ in t₀'..s, G' (σ, q₀) := by
    intro s hs
    have huIcc_sub : uIcc t₀' s ⊆ Ioo a b := fun u hu =>
      ⟨lt_of_lt_of_le (lt_min ht₀'.1 hs.1) hu.1, lt_of_le_of_lt hu.2 (max_lt ht₀'.2 hs.2)⟩
    have hstep : ∀ σ : ℝ, σ ∈ uIcc t₀' s → ∃ r : ℝ, 0 < r ∧ ball σ r ⊆ Ioo a b ∧ ball q₀ r ⊆ W_q ∧
        ∀ u ∈ ball σ r, ∀ q ∈ ball q₀ r, ‖G' (u, q)‖ ≤ ‖G' (σ, q₀)‖ + 1 := by
      intro σ hσ
      have h1 : Ioo a b ×ˢ W_q ∈ 𝓝 (σ, q₀) := (isOpen_Ioo.prod hWq).mem_nhds ⟨huIcc_sub hσ, hq₀⟩
      have h2 : {w : ℝ × Q | ‖G' w‖ ≤ ‖G' (σ, q₀)‖ + 1} ∈ 𝓝 (σ, q₀) :=
        ((hG'_cont.continuousAt h1).norm.tendsto.eventually
          (ge_mem_nhds (by linarith : ‖G' (σ, q₀)‖ < ‖G' (σ, q₀)‖ + 1)))
      obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem h1 h2)
      refine ⟨r, hrpos,
        fun u hu => (hrsub (show (u, q₀) ∈ ball (σ, q₀) r by
          rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hu, mem_ball_self hrpos⟩)).1.1,
        fun q hq => (hrsub (show (σ, q) ∈ ball (σ, q₀) r by
          rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨mem_ball_self hrpos, hq⟩)).1.2,
        fun u hu q hq => (hrsub (show (u, q) ∈ ball (σ, q₀) r by
          rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hu, hq⟩)).2⟩
    choose! r hrpos _hr1 hr2 hr3 using hstep
    have hcov' : uIcc t₀' s ⊆ ⋃ σ : uIcc t₀' s, ball σ.1 (r σ.1) :=
      fun σ hσ => mem_iUnion.mpr ⟨⟨σ, hσ⟩, mem_ball_self (hrpos σ hσ)⟩
    obtain ⟨fin, hfin⟩ := isCompact_uIcc.elim_finite_subcover
      (fun σ : uIcc t₀' s => ball σ.1 (r σ.1)) (fun _ => isOpen_ball) hcov'
    have hfin_ne : fin.Nonempty := by
      have h0 := hfin left_mem_uIcc
      simp only [mem_iUnion] at h0
      obtain ⟨σ, hσ, _⟩ := h0
      exact ⟨σ, hσ⟩
    let ρ : ℝ := fin.inf' hfin_ne (fun σ => r σ.1)
    let M : ℝ := fin.sup' hfin_ne (fun σ => ‖G' (σ.1, q₀)‖ + 1)
    have hρpos : 0 < ρ := (Finset.lt_inf'_iff hfin_ne).mpr (fun σ _ => hrpos σ.1 σ.2)
    have hρW : ball q₀ ρ ⊆ W_q := by
      obtain ⟨σ, hσ⟩ := hfin_ne
      exact (ball_subset_ball (Finset.inf'_le (fun u : uIcc t₀' s => r u.1) hσ)).trans (hr2 σ.1 σ.2)
    have hbound : ∀ u ∈ uIcc t₀' s, ∀ q ∈ ball q₀ ρ, ‖G' (u, q)‖ ≤ M := by
      intro u hu q hq
      have h := hfin hu
      simp only [mem_iUnion] at h
      obtain ⟨σ, hσ, huσ⟩ := h
      have hqσ : q ∈ ball q₀ (r σ.1) :=
        ball_subset_ball (Finset.inf'_le (fun v : uIcc t₀' s => r v.1) hσ) hq
      exact (hr3 σ.1 σ.2 u huσ q hqσ).trans
        (Finset.le_sup' (fun v : uIcc t₀' s => ‖G' (v.1, q₀)‖ + 1) hσ)
    have hftc : ∀ q ∈ W_q, Ψ s q = x_init q + ∫ σ in t₀'..s, G (σ, q) := by
      intro q hq
      have hcont_G : ContinuousOn (fun σ => G (σ, q)) (uIcc t₀' s) :=
        hG_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun σ hσ => ⟨huIcc_sub hσ, hq⟩)
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun σ => Ψ σ q) (f' := fun σ => G (σ, q))
        (fun σ hσ => hderiv (huIcc_sub hσ) ht₀' (hx_mem q hq) (hp_mem q hq))
        (hcont_G.intervalIntegrable)
      dsimp only [Ψ] at hint_eq
      rw [hinit ht₀' (hx_mem q hq) (hp_mem q hq)] at hint_eq
      rw [hint_eq]
      abel
    have hF_meas : ∀ᶠ q in 𝓝 q₀, MeasureTheory.AEStronglyMeasurable (fun σ => G (σ, q)) (MeasureTheory.volume.restrict (uIoc t₀' s)) := by
      filter_upwards [hWq.mem_nhds hq₀] with q hq
      have hcont_G : ContinuousOn (fun σ => G (σ, q)) (uIcc t₀' s) :=
        hG_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun σ hσ => ⟨huIcc_sub hσ, hq⟩)
      exact (hcont_G.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable (fun σ => G (σ, q₀)) MeasureTheory.volume t₀' s :=
      (hG_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun σ hσ => ⟨huIcc_sub hσ, hq₀⟩)).intervalIntegrable
    have hF'_meas : MeasureTheory.AEStronglyMeasurable (fun σ => G' (σ, q₀)) (MeasureTheory.volume.restrict (uIoc t₀' s)) :=
      ((hG'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun σ hσ => ⟨huIcc_sub hσ, hq₀⟩)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_uIoc
    have hdiff_int := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := MeasureTheory.volume) (a := t₀') (b := s) (s := ball q₀ ρ) (bound := fun _ => M)
      (F := fun q σ => G (σ, q)) (F' := fun q σ => G' (σ, q))
      (ball_mem_nhds q₀ hρpos) hF_meas hF_int hF'_meas
      (Filter.Eventually.of_forall fun σ hσ q hq => hbound σ (Ioc_subset_Icc_self (show σ ∈ Ioc (min t₀' s) (max t₀' s) from hσ)) q hq)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun σ hσ q hq =>
        ((hG_cd.contDiffAt ((isOpen_Ioo.prod hWq).mem_nhds ⟨huIcc_sub (Ioc_subset_Icc_self (show σ ∈ Ioc (min t₀' s) (max t₀' s) from hσ)), hρW hq⟩)).differentiableAt one_ne_zero).hasFDerivAt.comp q
          (hasFDerivAt_prodMk_right σ q))
    have hx_d : HasFDerivAt x_init (fderiv ℝ x_init q₀) q₀ :=
      ((hx_cd.contDiffAt (hWq.mem_nhds hq₀)).differentiableAt one_ne_zero).hasFDerivAt
    have hΨ_d : HasFDerivAt (Ψ s) (fderiv ℝ x_init q₀ + ∫ σ in t₀'..s, G' (σ, q₀)) q₀ :=
      (hx_d.add hdiff_int).congr_of_eventuallyEq (by
        filter_upwards [hWq.mem_nhds hq₀] with q hq
        exact hftc q hq)
    exact hΨ_d.fderiv
  refine ⟨by simpa using hY_int t₀' ht₀', ?_⟩
  have hG'_curve_cont : ContinuousOn (fun σ => G' (σ, q₀)) (Ioo a b) :=
    hG'_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun σ hσ => ⟨hσ, hq₀⟩)
  have hint_deriv := intervalIntegral.integral_hasDerivAt_right
    ((hG'_curve_cont.mono (fun u hu => ⟨lt_of_lt_of_le (lt_min ht₀'.1 ht.1) hu.1,
      lt_of_le_of_lt hu.2 (max_lt ht₀'.2 ht.2)⟩)).intervalIntegrable)
    (hG'_curve_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hG'_curve_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hfull : HasDerivAt (fun s => fderiv ℝ x_init q₀ + ∫ σ in t₀'..s, G' (σ, q₀)) (G' (t, q₀)) t :=
    hint_deriv.const_add _
  rw [hG'_eq t ht q₀ hq₀] at hfull
  exact hfull.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hY_int s hs)

/-- Spatial variational equation: `d/dt (D_x Φ(t, t₀', x, p)) = D_x v(t, Φ, p) ∘ D_x Φ(t, t₀', x, p)`. -/
theorem hasDerivAt_fderiv_x_flow
    {v : ℝ × E × P → E} {U : Set (ℝ × E × P)}
    {a b t₀' : ℝ} {W_x : Set E} {W_p : Set P} {x₀ : E} {p₀ : P}
    {Φ : ℝ → ℝ → E → P → E}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    (hWx : IsOpen W_x) (hWp : IsOpen W_p)
    (ht₀' : t₀' ∈ Ioo a b) (hx₀ : x₀ ∈ W_x) (hp₀ : p₀ ∈ W_p)
    (hmem : ∀ {t t₁ : ℝ} {x : E} {p : P},
      t ∈ Ioo a b → t₁ ∈ Ioo a b → x ∈ W_x → p ∈ W_p → (t, Φ t t₁ x p, p) ∈ U)
    (hinit : ∀ {t₁ : ℝ} {x : E} {p : P},
      t₁ ∈ Ioo a b → x ∈ W_x → p ∈ W_p → Φ t₁ t₁ x p = x)
    (hderiv : ∀ {t t₁ : ℝ} {x : E} {p : P},
      t ∈ Ioo a b → t₁ ∈ Ioo a b → x ∈ W_x → p ∈ W_p →
      HasDerivAt (fun s => Φ s t₁ x p) (v (t, Φ t t₁ x p, p)) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    let Y : ℝ → E →L[ℝ] E := fun s => fderiv ℝ (fun x => Φ s t₀' x p₀) x₀
    let DxV : ℝ → E →L[ℝ] E := fun s =>
      (fderiv ℝ v (s, Φ s t₀' x₀ p₀, p₀)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × P)).comp (ContinuousLinearMap.inl ℝ E P))
    Y t₀' = ContinuousLinearMap.id ℝ E ∧
    HasDerivAt Y ((DxV t).comp (Y t)) t := by
  have h := hasDerivAt_fderiv_flow_param (Q := E) (W_q := W_x) (q₀ := x₀)
    (x_init := id) (p_init := fun _ => p₀)
    hU hv hWx hWp hWx ht₀' hx₀ contDiff_id.contDiffOn contDiff_const.contDiffOn
    (fun _ hx => hx) (fun _ _ => hp₀) hmem hinit hderiv ht
  simpa [fderiv_id, fderiv_const_apply] using h

/-- Parameter variational equation:
`d/dt (D_p Φ(t, t₀', x, p)) = D_x v(t, Φ, p) ∘ D_p Φ(t, t₀', x, p) + D_p v(t, Φ, p)`. -/
theorem hasDerivAt_fderiv_p_flow
    {v : ℝ × E × P → E} {U : Set (ℝ × E × P)}
    {a b t₀' : ℝ} {W_x : Set E} {W_p : Set P} {x₀ : E} {p₀ : P}
    {Φ : ℝ → ℝ → E → P → E}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    (hWx : IsOpen W_x) (hWp : IsOpen W_p)
    (ht₀' : t₀' ∈ Ioo a b) (hx₀ : x₀ ∈ W_x) (hp₀ : p₀ ∈ W_p)
    (hmem : ∀ {t t₁ : ℝ} {x : E} {p : P},
      t ∈ Ioo a b → t₁ ∈ Ioo a b → x ∈ W_x → p ∈ W_p → (t, Φ t t₁ x p, p) ∈ U)
    (hinit : ∀ {t₁ : ℝ} {x : E} {p : P},
      t₁ ∈ Ioo a b → x ∈ W_x → p ∈ W_p → Φ t₁ t₁ x p = x)
    (hderiv : ∀ {t t₁ : ℝ} {x : E} {p : P},
      t ∈ Ioo a b → t₁ ∈ Ioo a b → x ∈ W_x → p ∈ W_p →
      HasDerivAt (fun s => Φ s t₁ x p) (v (t, Φ t t₁ x p, p)) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    let Z : ℝ → P →L[ℝ] E := fun s => fderiv ℝ (fun p => Φ s t₀' x₀ p) p₀
    let DxV : ℝ → E →L[ℝ] E := fun s =>
      (fderiv ℝ v (s, Φ s t₀' x₀ p₀, p₀)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × P)).comp (ContinuousLinearMap.inl ℝ E P))
    let DpV : ℝ → P →L[ℝ] E := fun s =>
      (fderiv ℝ v (s, Φ s t₀' x₀ p₀, p₀)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × P)).comp (ContinuousLinearMap.inr ℝ E P))
    Z t₀' = 0 ∧
    HasDerivAt Z ((DxV t).comp (Z t) + DpV t) t := by
  have h := hasDerivAt_fderiv_flow_param (Q := P) (W_q := W_p) (q₀ := p₀)
    (x_init := fun _ => x₀) (p_init := id)
    hU hv hWx hWp hWp ht₀' hp₀ contDiff_const.contDiffOn contDiff_id.contDiffOn
    (fun _ _ => hx₀) (fun _ hp => hp) hmem hinit hderiv ht
  simpa [fderiv_id, fderiv_const_apply] using h

/-- Local invertibility of the spatial Jacobian `D_x Φ(t, t₀', x, p)` of a `C¹` `LocalFlow`,
assuming `Φ.flow t t₀' x p ∈ ball x₀ Φ.xRadius`, with explicit continuous linear inverse
`D_x Φ(t₀', t, Φ(t, t₀', x, p), p)`. -/
theorem LocalFlow.isInvertible_fderiv_x_flow
    {v : ℝ × E × P → E} {U : Set (ℝ × E × P)}
    {t₀ : ℝ} {x₀ : E} {p₀ : P} (Φ : LocalFlow v U t₀ x₀ p₀)
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    {t t₀' : ℝ} {x : E} {p : P}
    (ht : t ∈ Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius))
    (ht₀' : t₀' ∈ Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius))
    (hx : x ∈ ball x₀ Φ.xRadius) (hp : p ∈ ball p₀ Φ.pRadius)
    (hmid : Φ.flow t t₀' x p ∈ ball x₀ Φ.xRadius) :
    ∃ e : E ≃L[ℝ] E,
      (e : E →L[ℝ] E) = fderiv ℝ (fun y => Φ.flow t t₀' y p) x ∧
      (e.symm : E →L[ℝ] E) = fderiv ℝ (fun z => Φ.flow t₀' t z p) (Φ.flow t t₀' x p) := by
  let f₁ : E → E := fun y => Φ.flow t t₀' y p
  let f₂ : E → E := fun z => Φ.flow t₀' t z p
  have hflow_cd := Φ.contDiffOn_flow le_rfl (by simp) hU hv
  have hdom : IsOpen (Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius) ×ˢ
      Ioo (t₀ - Φ.timeRadius) (t₀ + Φ.timeRadius) ×ˢ
      ball x₀ Φ.xRadius ×ˢ ball p₀ Φ.pRadius) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball))
  have hf₁_cd : ContDiffAt ℝ 1 f₁ x :=
    (hflow_cd.contDiffAt (hdom.mem_nhds ⟨ht, ht₀', hx, hp⟩)).comp x
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)))
  have hf₂_cd : ContDiffAt ℝ 1 f₂ (f₁ x) :=
    (hflow_cd.contDiffAt (hdom.mem_nhds ⟨ht₀', ht, hmid, hp⟩)).comp (f₁ x)
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)))
  have hleft_val : f₂ (f₁ x) = x := by
    change Φ.flow t₀' t (Φ.flow t t₀' x p) p = x
    rw [Φ.cocycle hU hv ht₀' ht ht₀' hx hp hmid, Φ.flow_init ht₀' hx hp]
  have hleft_ev : (f₂ ∘ f₁) =ᶠ[𝓝 x] id := by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ ball x₀ Φ.xRadius := isOpen_ball.mem_nhds hx
    have h2 : ∀ᶠ y in 𝓝 x, f₁ y ∈ ball x₀ Φ.xRadius :=
      hf₁_cd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hmid)
    filter_upwards [h1, h2] with y hy hmy
    change Φ.flow t₀' t (Φ.flow t t₀' y p) p = y
    rw [Φ.cocycle hU hv ht₀' ht ht₀' hy hp hmy, Φ.flow_init ht₀' hy hp]
  have hright_ev : (f₁ ∘ f₂) =ᶠ[𝓝 (f₁ x)] id := by
    have h1 : ∀ᶠ z in 𝓝 (f₁ x), z ∈ ball x₀ Φ.xRadius := isOpen_ball.mem_nhds hmid
    have h2 : ∀ᶠ z in 𝓝 (f₁ x), f₂ z ∈ ball x₀ Φ.xRadius :=
      hf₂_cd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [hleft_val]))
    filter_upwards [h1, h2] with z hz hmz
    change Φ.flow t t₀' (Φ.flow t₀' t z p) p = z
    rw [Φ.cocycle hU hv ht ht₀' ht hz hp hmz, Φ.flow_init ht hz hp]
  have hd₁ : HasFDerivAt f₁ (fderiv ℝ f₁ x) x := (hf₁_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hd₂ : HasFDerivAt f₂ (fderiv ℝ f₂ (f₁ x)) (f₁ x) :=
    (hf₂_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hcomp_left : (fderiv ℝ f₂ (f₁ x)).comp (fderiv ℝ f₁ x) = ContinuousLinearMap.id ℝ E :=
    (hd₂.comp x hd₁).unique ((hasFDerivAt_id x).congr_of_eventuallyEq hleft_ev)
  have hd₁' : HasFDerivAt f₁ (fderiv ℝ f₁ x) (f₂ (f₁ x)) := by rwa [hleft_val]
  have hcomp_right : (fderiv ℝ f₁ x).comp (fderiv ℝ f₂ (f₁ x)) = ContinuousLinearMap.id ℝ E :=
    (hd₁'.comp (f₁ x) hd₂).unique ((hasFDerivAt_id (f₁ x)).congr_of_eventuallyEq hright_ev)
  let e : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℝ f₁ x) (fderiv ℝ f₂ (f₁ x))
      (fun u => by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun M => M u) hcomp_left)
      (fun u => by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun M => M u) hcomp_right)
  exact ⟨e, rfl, rfl⟩

/-- Local invertibility of the spatial Jacobian `D_x Φ(t, x, p)` of a `C¹` `AutonomousLocalFlow`,
assuming `Φ.flow t x p ∈ ball x₀ Φ.xRadius`, with explicit continuous linear inverse
`D_x Φ(-t, Φ(t, x, p), p)`. -/
theorem AutonomousLocalFlow.isInvertible_fderiv_x_flow
    {V : E × P → E} {U : Set (E × P)}
    {x₀ : E} {p₀ : P} (Φ : AutonomousLocalFlow V U x₀ p₀)
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U)
    {t : ℝ} {x : E} {p : P}
    (ht : t ∈ Ioo (-Φ.timeRadius) Φ.timeRadius)
    (hx : x ∈ ball x₀ Φ.xRadius) (hp : p ∈ ball p₀ Φ.pRadius)
    (hmid : Φ.flow t x p ∈ ball x₀ Φ.xRadius) :
    ∃ e : E ≃L[ℝ] E,
      (e : E →L[ℝ] E) = fderiv ℝ (fun y => Φ.flow t y p) x ∧
      (e.symm : E →L[ℝ] E) = fderiv ℝ (fun z => Φ.flow (-t) z p) (Φ.flow t x p) := by
  let f₁ : E → E := fun y => Φ.flow t y p
  let f₂ : E → E := fun z => Φ.flow (-t) z p
  have hnt : -t ∈ Ioo (-Φ.timeRadius) Φ.timeRadius := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h0t : (0 : ℝ) ∈ Ioo (-Φ.timeRadius) Φ.timeRadius :=
    ⟨by linarith [Φ.timeRadius_pos], Φ.timeRadius_pos⟩
  have hflow_cd := Φ.contDiffOn_flow le_rfl (by simp) hU hV
  have hdom : IsOpen (Ioo (-Φ.timeRadius) Φ.timeRadius ×ˢ ball x₀ Φ.xRadius ×ˢ ball p₀ Φ.pRadius) :=
    isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)
  have hf₁_cd : ContDiffAt ℝ 1 f₁ x :=
    (hflow_cd.contDiffAt (hdom.mem_nhds ⟨ht, hx, hp⟩)).comp x
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have hf₂_cd : ContDiffAt ℝ 1 f₂ (f₁ x) :=
    (hflow_cd.contDiffAt (hdom.mem_nhds ⟨hnt, hmid, hp⟩)).comp (f₁ x)
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have hleft_val : f₂ (f₁ x) = x := by
    change Φ.flow (-t) (Φ.flow t x p) p = x
    have hadd := Φ.flow_add hU hV ht hnt (by simpa using h0t) hx hp hmid
    rw [← hadd, neg_add_cancel, Φ.flow_zero hx hp]
  have hleft_ev : (f₂ ∘ f₁) =ᶠ[𝓝 x] id := by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ ball x₀ Φ.xRadius := isOpen_ball.mem_nhds hx
    have h2 : ∀ᶠ y in 𝓝 x, f₁ y ∈ ball x₀ Φ.xRadius :=
      hf₁_cd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hmid)
    filter_upwards [h1, h2] with y hy hmy
    change Φ.flow (-t) (Φ.flow t y p) p = y
    have hadd := Φ.flow_add hU hV ht hnt (by simpa using h0t) hy hp hmy
    rw [← hadd, neg_add_cancel, Φ.flow_zero hy hp]
  have hright_ev : (f₁ ∘ f₂) =ᶠ[𝓝 (f₁ x)] id := by
    have h1 : ∀ᶠ z in 𝓝 (f₁ x), z ∈ ball x₀ Φ.xRadius := isOpen_ball.mem_nhds hmid
    have h2 : ∀ᶠ z in 𝓝 (f₁ x), f₂ z ∈ ball x₀ Φ.xRadius :=
      hf₂_cd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [hleft_val]))
    filter_upwards [h1, h2] with z hz hmz
    change Φ.flow t (Φ.flow (-t) z p) p = z
    have hadd := Φ.flow_add hU hV hnt ht (by simpa using h0t) hz hp hmz
    rw [← hadd, add_neg_cancel, Φ.flow_zero hz hp]
  have hd₁ : HasFDerivAt f₁ (fderiv ℝ f₁ x) x := (hf₁_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hd₂ : HasFDerivAt f₂ (fderiv ℝ f₂ (f₁ x)) (f₁ x) :=
    (hf₂_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hcomp_left : (fderiv ℝ f₂ (f₁ x)).comp (fderiv ℝ f₁ x) = ContinuousLinearMap.id ℝ E :=
    (hd₂.comp x hd₁).unique ((hasFDerivAt_id x).congr_of_eventuallyEq hleft_ev)
  have hd₁' : HasFDerivAt f₁ (fderiv ℝ f₁ x) (f₂ (f₁ x)) := by rwa [hleft_val]
  have hcomp_right : (fderiv ℝ f₁ x).comp (fderiv ℝ f₂ (f₁ x)) = ContinuousLinearMap.id ℝ E :=
    (hd₁'.comp (f₁ x) hd₂).unique ((hasFDerivAt_id (f₁ x)).congr_of_eventuallyEq hright_ev)
  let e : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℝ f₁ x) (fderiv ℝ f₂ (f₁ x))
      (fun u => by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun M => M u) hcomp_left)
      (fun u => by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun M => M u) hcomp_right)
  exact ⟨e, rfl, rfl⟩

end Variational

section AutonomousConvenience

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Autonomous parameter-free `C^n` local flow on a real Banach space, packaged directly with
its group law `Φ(t + s, x) = Φ(t, Φ(s, x))` and joint `C^n` smoothness on an open box. -/
theorem exists_autonomous_smooth_flow {n : ℕ∞ω} (hn1 : 1 ≤ n) (hn : n ≤ ∞)
    {V : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hV : ContDiffOn ℝ n V U) (hx₀ : x₀ ∈ U) :
    ∃ (φ : ℝ → E → E) (δ r : ℝ), 0 < δ ∧ 0 < r ∧
      ball x₀ r ⊆ U ∧
      (∀ {t : ℝ} {x : E}, t ∈ Ioo (-δ) δ → x ∈ ball x₀ r → φ t x ∈ U) ∧
      (∀ {x : E}, x ∈ ball x₀ r → φ 0 x = x) ∧
      (∀ {t : ℝ} {x : E}, t ∈ Ioo (-δ) δ → x ∈ ball x₀ r →
        HasDerivAt (fun s => φ s x) (V (φ t x)) t) ∧
      (∀ {t s : ℝ} {x : E}, t ∈ Ioo (-δ) δ → s ∈ Ioo (-δ) δ → t + s ∈ Ioo (-δ) δ →
        x ∈ ball x₀ r → φ s x ∈ ball x₀ r → φ (t + s) x = φ t (φ s x)) ∧
      (∀ {t s : ℝ} {x : E}, t ∈ Ioo (-(δ / 2)) (δ / 2) → s ∈ Ioo (-(δ / 2)) (δ / 2) →
        x ∈ ball x₀ (r / 2) → φ (t + s) x = φ t (φ s x)) ∧
      ContDiffOn ℝ n (fun q : ℝ × E => φ q.1 q.2) (Ioo (-δ) δ ×ˢ ball x₀ r) := by
  let Vp : E × ℝ → E := fun q => V q.1
  let Up : Set (E × ℝ) := U ×ˢ Set.univ
  have hUp : IsOpen Up := hU.prod isOpen_univ
  have hVp : ContDiffOn ℝ n Vp Up := hV.comp contDiff_fst.contDiffOn (fun _ h => h.1)
  obtain ⟨Φ, hsemi⟩ := exists_autonomousLocalFlow (P := ℝ) (p₀ := 0) hUp (hVp.of_le hn1) ⟨hx₀, trivial⟩
  have hsmooth := Φ.contDiffOn_flow hn1 hn hUp hVp
  refine ⟨fun t x => Φ.flow t x 0, Φ.timeRadius, Φ.xRadius,
    Φ.timeRadius_pos, Φ.xRadius_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have := Φ.mem_domain (t := 0) ⟨by linarith [Φ.timeRadius_pos], Φ.timeRadius_pos⟩ hx
      (mem_ball_self Φ.pRadius_pos)
    rw [Φ.flow_zero hx (mem_ball_self Φ.pRadius_pos)] at this
    exact this.1
  · intro t x ht hx
    exact (Φ.mem_domain ht hx (mem_ball_self Φ.pRadius_pos)).1
  · intro x hx
    exact Φ.flow_zero hx (mem_ball_self Φ.pRadius_pos)
  · intro t x ht hx
    exact Φ.hasDerivAt_flow ht hx (mem_ball_self Φ.pRadius_pos)
  · intro t s x ht hs hts hx hmid
    exact Φ.flow_add hUp (hVp.of_le hn1) hs ht hts hx (mem_ball_self Φ.pRadius_pos) hmid
  · intro t s x ht hs hx
    exact hsemi ht hs hx (mem_ball_self Φ.pRadius_pos)
  · exact hsmooth.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun q hq => ⟨hq.1, hq.2, mem_ball_self Φ.pRadius_pos⟩)

end AutonomousConvenience

end TruthMines.Core.Analysis.ODE
