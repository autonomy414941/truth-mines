/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeLimitVanishing5

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

private lemma sigma_deriv_zero_left5 {t : ℝ} (ht : t<0) :
    deriv Real.smoothTransition t=0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _=>0) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos hs.le
  rw [he.deriv_eq,deriv_const]

private lemma sigma_deriv_zero_right5 {t : ℝ} (ht : 1<t) :
    deriv Real.smoothTransition t=0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _=>1) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le hs.le
  rw [he.deriv_eq,deriv_const]

private lemma sigma_deriv_zero_off5 {t : ℝ} (ht : t∉Icc (0:ℝ) 1) :
    deriv Real.smoothTransition t=0 ∧ deriv (deriv Real.smoothTransition) t=0 := by
  by_cases hl : t<0
  · refine ⟨sigma_deriv_zero_left5 hl,?_⟩
    have he : deriv Real.smoothTransition =ᶠ[𝓝 t] (fun _=>0) := by
      filter_upwards [isOpen_Iio.mem_nhds hl] with s hs
      exact sigma_deriv_zero_left5 hs
    rw [he.deriv_eq,deriv_const]
  · have hr : 1<t := lt_of_not_ge fun h=>ht ⟨le_of_not_gt hl,h⟩
    refine ⟨sigma_deriv_zero_right5 hr,?_⟩
    have he : deriv Real.smoothTransition =ᶠ[𝓝 t] (fun _=>0) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      exact sigma_deriv_zero_right5 hs
    rw [he.deriv_eq,deriv_const]

private lemma sigma_deriv_smooth5 : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2

private lemma sigma_deriv2_smooth5 : ContDiff ℝ ∞ (deriv (deriv Real.smoothTransition)) :=
  (contDiff_infty_iff_deriv.mp sigma_deriv_smooth5).2

private theorem sigma_deriv_uniform5 :
    ∃ M≥0, ∀ t : ℝ, |deriv Real.smoothTransition t|≤M ∧
      |deriv (deriv Real.smoothTransition) t|≤M := by
  obtain ⟨B₁,h₁⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    sigma_deriv_smooth5.continuous.continuousOn
  obtain ⟨B₂,h₂⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    sigma_deriv2_smooth5.continuous.continuousOn
  let M := |B₁|+|B₂|
  have hM : 0≤M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨M,hM,fun t=>?_⟩
  by_cases ht : t∈Icc (0:ℝ) 1
  · have h₁' := h₁ t ht
    have h₂' := h₂ t ht
    rw [Real.norm_eq_abs] at h₁' h₂'
    exact ⟨h₁'.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))),
      h₂'.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
  · obtain ⟨h₁',h₂'⟩ := sigma_deriv_zero_off5 ht
    simp [h₁',h₂',hM]

/-- Exact first derivative of the two literal smooth transitions. -/
theorem nativeLogCutoff_deriv5 (a : ℝ) (N : ℕ) (t : ℝ) :
    deriv (nativeLogCutoff5 a N) t =
      deriv Real.smoothTransition (t+(N:ℝ))*(1-Real.smoothTransition (t-a)) -
      Real.smoothTransition (t+(N:ℝ))*deriv Real.smoothTransition (t-a) := by
  have h₁ := ((Real.smoothTransition.contDiffAt (x:=t+(N:ℝ)) (n:=1)).differentiableAt (by simp)).hasDerivAt
  have h₂ := ((Real.smoothTransition.contDiffAt (x:=t-a) (n:=1)).differentiableAt (by simp)).hasDerivAt
  have hA := h₁.comp t ((hasDerivAt_id t).add_const (N:ℝ))
  have hB := h₂.comp t ((hasDerivAt_id t).sub_const a)
  have hc := hA.mul (hB.const_sub 1)
  change HasDerivAt (nativeLogCutoff5 a N) _ t at hc
  simpa only [Function.comp_apply,id_eq,mul_one,sub_eq_add_neg,mul_neg] using hc.deriv

/-- Exact second derivative, with no derivative-loss from the cutoff. -/
theorem nativeLogCutoff_deriv2_5 (a : ℝ) (N : ℕ) (t : ℝ) :
    deriv (deriv (nativeLogCutoff5 a N)) t =
      deriv (deriv Real.smoothTransition) (t+(N:ℝ))*(1-Real.smoothTransition (t-a)) -
      2*deriv Real.smoothTransition (t+(N:ℝ))*deriv Real.smoothTransition (t-a) -
      Real.smoothTransition (t+(N:ℝ))*deriv (deriv Real.smoothTransition) (t-a) := by
  have he : deriv (nativeLogCutoff5 a N) = fun s=>
    deriv Real.smoothTransition (s+(N:ℝ))*(1-Real.smoothTransition (s-a)) -
      Real.smoothTransition (s+(N:ℝ))*deriv Real.smoothTransition (s-a) :=
    funext (nativeLogCutoff_deriv5 a N)
  rw [he]
  have h₁ := ((Real.smoothTransition.contDiffAt (x:=t+(N:ℝ)) (n:=1)).differentiableAt (by simp)).hasDerivAt
  have h₂ := ((Real.smoothTransition.contDiffAt (x:=t-a) (n:=1)).differentiableAt (by simp)).hasDerivAt
  have hd₁ := ((sigma_deriv_smooth5.contDiffAt (x:=t+(N:ℝ))).differentiableAt (by simp)).hasDerivAt
  have hd₂ := ((sigma_deriv_smooth5.contDiffAt (x:=t-a)).differentiableAt (by simp)).hasDerivAt
  have hA := h₁.comp t ((hasDerivAt_id t).add_const (N:ℝ))
  have hB := h₂.comp t ((hasDerivAt_id t).sub_const a)
  have hdA := hd₁.comp t ((hasDerivAt_id t).add_const (N:ℝ))
  have hdB := hd₂.comp t ((hasDerivAt_id t).sub_const a)
  have hc := (hdA.mul (hB.const_sub 1)).sub (hA.mul hdB)
  change HasDerivAt (fun s=>
    deriv Real.smoothTransition (s+(N:ℝ))*(1-Real.smoothTransition (s-a)) -
      Real.smoothTransition (s+(N:ℝ))*deriv Real.smoothTransition (s-a)) _ t at hc
  rw [hc.deriv]
  simp only [Function.comp_apply,id_eq,mul_one]
  ring

/-- Both logarithmic cutoff derivative bounds are independent of the
inner cutoff index and of the radial location of the outer cutoff. -/
theorem nativeLogCutoff_deriv_uniform5 :
    ∃ C≥0, ∀ (a : ℝ) (N : ℕ) (t : ℝ),
      |deriv (nativeLogCutoff5 a N) t|≤C ∧
      |deriv (deriv (nativeLogCutoff5 a N)) t|≤C := by
  obtain ⟨M,hM,hb⟩ := sigma_deriv_uniform5
  let C := 2*M+2*M^2
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,fun a N t=>?_⟩
  let s := t+(N:ℝ)
  let u := t-a
  have hσ₁ : |Real.smoothTransition s|≤1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hσ₂ : |1-Real.smoothTransition u|≤1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    linarith only [Real.smoothTransition.nonneg u]
  have hL : |deriv Real.smoothTransition s*(1-Real.smoothTransition u)|≤M := by
    rw [abs_mul]
    exact (mul_le_mul (hb s).1 hσ₂ (abs_nonneg _) hM).trans_eq (mul_one M)
  have hR : |Real.smoothTransition s*deriv Real.smoothTransition u|≤M := by
    rw [abs_mul]
    exact (mul_le_mul hσ₁ (hb u).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hL2 : |deriv (deriv Real.smoothTransition) s*(1-Real.smoothTransition u)|≤M := by
    rw [abs_mul]
    exact (mul_le_mul (hb s).2 hσ₂ (abs_nonneg _) hM).trans_eq (mul_one M)
  have hR2 : |Real.smoothTransition s*deriv (deriv Real.smoothTransition) u|≤M := by
    rw [abs_mul]
    exact (mul_le_mul hσ₁ (hb u).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hmid : |2*deriv Real.smoothTransition s*deriv Real.smoothTransition u|≤2*M^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      _ ≤ 2*M*M := mul_le_mul (mul_le_mul_of_nonneg_left (hb s).1 (by norm_num)) (hb u).1
        (abs_nonneg _) (by positivity)
      _ = _ := by ring
  constructor
  · rw [nativeLogCutoff_deriv5]
    exact (abs_sub _ _).trans ((add_le_add hL hR).trans (by unfold C; nlinarith only [sq_nonneg M]))
  · rw [nativeLogCutoff_deriv2_5]
    exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hL2 hmid)) hR2).trans
      (by unfold C; ring_nf; exact le_rfl))

/-- The actual first and second logarithmic derivatives vanish outside
the two transition annuli. -/
theorem nativeLogCutoff_deriv_support5 (a : ℝ) (N : ℕ) (t : ℝ)
    (h : t∉ Icc (-(N:ℝ)) (1-(N:ℝ)) ∪ Icc a (a+1)) :
    deriv (nativeLogCutoff5 a N) t=0 ∧ deriv (deriv (nativeLogCutoff5 a N)) t=0 := by
  have hs : t+(N:ℝ)∉Icc (0:ℝ) 1 := by
    intro ht
    exact h (Or.inl ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hu : t-a∉Icc (0:ℝ) 1 := by
    intro ht
    exact h (Or.inr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  obtain ⟨hs₁,hs₂⟩ := sigma_deriv_zero_off5 hs
  obtain ⟨hu₁,hu₂⟩ := sigma_deriv_zero_off5 hu
  rw [nativeLogCutoff_deriv5,nativeLogCutoff_deriv2_5,hs₁,hs₂,hu₁,hu₂]
  simp

/-- Extend the actual signed logarithmic cutoff by zero outside the
signed shell. No coordinate chart around an axis is necessary. -/
def nativeLimitCutoff4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a : ℝ) (N : ℕ) (X : Vec4) : ℝ := by
  classical
  exact if X∈nativeSignedShell4 S then nativeLogCutoff5 a N (nativeCalibratedLog4 S g X) else 0

theorem nativeLimitCutoff4_support5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X| ≤Real.exp (a+1) → X∈compactNativeShell S) :
    tsupport (nativeLimitCutoff4 S g a N) ⊆ nativeLimitBand5 S g (-(N:ℝ)) (a+1) := by
  apply closure_minimal _ (nativeLimitBand_compact5 D _ _).isClosed
  intro X hx
  by_cases hs : X∈nativeSignedShell4 S
  · have hχ : nativeLogCutoff5 a N (nativeCalibratedLog4 S g X)≠0 := by
      simpa [Function.mem_support,nativeLimitCutoff4,hs] using hx
    have hLo : -(N:ℝ)<nativeCalibratedLog4 S g X :=
      lt_of_not_ge fun h=>hχ (nativeLogCutoff_zero_inner5 h)
    have hHi : nativeCalibratedLog4 S g X<a+1 :=
      lt_of_not_ge fun h=>hχ (nativeLogCutoff_zero_outer5 h)
    have hρ : 0 < |calR4 S g X| := abs_pos.mpr (div_ne_zero hs.2 (collingFactor4_pos S g X).ne')
    have hb : |calR4 S g X|≤Real.exp (a+1) := by
      have h := hHi.le
      unfold nativeCalibratedLog4 at h
      rw [←Real.log_abs] at h
      exact (Real.log_le_iff_le_exp hρ).1 h
    exact (nativeLimitBand_mem_iff5 S g _ _ X).2 ⟨hsmall X hs.1 hb,hs,hLo.le,hHi.le⟩
  · exfalso
    exact hx (by simp [nativeLimitCutoff4,hs])

theorem nativeLimitCutoff4_smooth_compact5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S) :
    ContDiff ℝ ∞ (nativeLimitCutoff4 S g a N) ∧ HasCompactSupport (nativeLimitCutoff4 S g a N) := by
  have hsupp := nativeLimitCutoff4_support5 D a N hsmall
  have hbc := nativeLimitBand_compact5 D (-(N:ℝ)) (a+1)
  refine ⟨?_,hbc.of_isClosed_subset (isClosed_tsupport _) hsupp⟩
  rw [contDiff_iff_contDiffAt]
  intro X
  by_cases hx : X∈nativeSignedShell4 S
  · have hN := (nativeSignedShell_open4 S).mem_nhds hx
    have he : nativeLimitCutoff4 S g a N =ᶠ[𝓝 X] (fun Y=>nativeLogCutoff5 a N (nativeCalibratedLog4 S g Y)) := by
      filter_upwards [hN] with Y hY
      simp [nativeLimitCutoff4,hY]
    exact (((nativeLogCutoff_smooth5 a N).comp_contDiffOn
      (nativeCalibratedLog_smooth4 D)).contDiffAt hN).congr_of_eventuallyEq he
  · have hnt : X∉tsupport (nativeLimitCutoff4 S g a N) :=
      fun hh=>hx (nativeLimitBand_signed5 S g _ _ (hsupp hh))
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnt)

/-- The spatial cutoff has the complete two-circle invariance. -/
theorem nativeLimitCutoff4_rotation5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a : ℝ) (N : ℕ) (b c : ℝ) {X : Vec4} (hx : X∈S.U_shell) :
    nativeLimitCutoff4 S g a N (rotT2_4 b c X)=nativeLimitCutoff4 S g a N X := by
  have hr := S.rot_invariant_r b c X hx
  have hs : rotT2_4 b c X∈nativeSignedShell4 S ↔ X∈nativeSignedShell4 S := by
    constructor
    · intro h; exact ⟨hx,fun h0=>h.2 (hr.trans h0)⟩
    · intro h; exact ⟨S.rot_invariant_shell b c hx,fun h0=>h.2 (hr.symm.trans h0)⟩
  have hρ : calR4 S g (rotT2_4 b c X)=calR4 S g X := by
    unfold calR4
    rw [hr,collingFactor4_rotation5 S g b c hx]
  unfold nativeLimitCutoff4 nativeCalibratedLog4
  rw [hρ,hs]

/-- A sufficiently small outer calibrated annulus is contained in
the true compact shell, by the uniform positive calibration factor
on the complete horizon section and its normal rays. -/
theorem nativeLimit_outer_small_exists5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (t₀ : ℝ) :
    ∃ a : ℝ,a≤t₀ ∧ ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1) →
      X∈compactNativeShell S := by
  obtain ⟨M,hM⟩ := (compact_crossSection S).exists_bound_of_continuousOn
    ((contDiffOn_collingFactor4 D).continuousOn.mono (fun _ hx=>hx.1))
  let A := |M|+1
  have hA : 0<A := by unfold A; positivity
  let a := min t₀ (Real.log (S.r₀/(4*A))-1)
  have hsmall : Real.exp (a+1)≤S.r₀/(4*A) := by
    have h := min_le_right t₀ (Real.log (S.r₀/(4*A))-1)
    have hp : 0<S.r₀/(4*A) := div_pos S.hr₀ (by positivity)
    rw [←Real.exp_log hp]
    exact Real.exp_le_exp.mpr (by unfold a; linarith only [h])
  refine ⟨a,min_le_left _ _,fun X hX hρ=>?_⟩
  have hΓ := collingFactor4_pos S g X
  have hΓA : collingFactor4 S g X≤A := by
    have h := hM (retractSection S X) (retractSection_mem S hX)
    rw [Real.norm_eq_abs,abs_of_pos (collingFactor4_pos S g _),collingFactor4_retract5 S g hX] at h
    unfold A
    linarith only [h,le_abs_self M]
  have he : |S.r_fn X|=collingFactor4 S g X*|calR4 S g X| := by
    unfold calR4
    rw [abs_div,abs_of_pos hΓ]
    field_simp [hΓ.ne']
  have hr : |S.r_fn X|≤S.r₀/4 := by
    rw [he]
    calc
      _ ≤ A*(S.r₀/(4*A)) := mul_le_mul hΓA (hρ.trans hsmall) (abs_nonneg _) hA.le
      _ = _ := by field_simp [hA.ne']
  apply smallerNativeShell_subset_compact S
  exact ⟨hX,⟨by linarith [neg_abs_le (S.r_fn X),S.hr₀],by linarith [le_abs_self (S.r_fn X),S.hr₀]⟩⟩

/-- Change between a compact band and the corresponding signed-shell
annulus. This is exact under the small-outer-radius condition. -/
theorem nativeLimitBand_eq_signed_annulus5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {a l u : ℝ}
    (hu : u≤a+1)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S) :
    nativeLimitBand5 S g l u =
      nativeSignedShell4 S ∩ (fun X=>nativeCalibratedLog4 S g X) ⁻¹' Icc l u := by
  ext X
  rw [nativeLimitBand_mem_iff5]
  constructor
  · rintro ⟨_,hs,hl,hu'⟩
    exact ⟨hs,hl,hu'⟩
  · rintro ⟨hs,hl,hu'⟩
    have hρ : 0 < |calR4 S g X| := abs_pos.mpr (div_ne_zero hs.2 (collingFactor4_pos S g X).ne')
    have hh : nativeCalibratedLog4 S g X≤a+1 := hu'.trans hu
    unfold nativeCalibratedLog4 at hh
    rw [←Real.log_abs] at hh
    exact ⟨hsmall X hs.1 ((Real.log_le_iff_le_exp hρ).1 hh),hs,hl,hu'⟩

/-- The full signed-shell integral of the actual spatial cutoff is
exactly the compact-band integral used in the limit theorem. -/
theorem nativeLimitCutoff_integral_eq_band5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (F : Vec4→ℝ)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S) :
    (∫ X in nativeSignedShell4 S, nativeLimitWeighted5 S g δ η τ t₀
      (fun Y=>nativeLimitCutoff4 S g a N Y^2*F Y) X) =
    ∫ X in nativeLimitBand5 S g (-(N:ℝ)) (a+1),nativeLimitCutoffEnergy5 S g δ η τ t₀ a N F X := by
  let I := nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  let f := nativeLimitWeighted5 S g δ η τ t₀ (fun Y=>nativeLimitCutoff4 S g a N Y^2*F Y)
  have hI := nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1)
  have hs := nativeLimitCutoff4_support5 D a N hsmall
  have he : (∫ X in nativeSignedShell4 S,f X)=∫ X in I,f X := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (nativeSignedShell_open4 S).measurableSet hI
    intro X hx
    have hz : nativeLimitCutoff4 S g a N X=0 := by
      by_contra hne
      exact hx.2 (hs (subset_tsupport _ hne))
    simp [f,nativeLimitWeighted5,hz]
  change (∫ X in nativeSignedShell4 S,f X)=_
  rw [he]
  apply setIntegral_congr_fun (nativeLimitBand_compact5 D _ _).measurableSet
  intro X hx
  have hh : nativeLimitCutoff4 S g a N X=nativeLogCutoff5 a N (nativeCalibratedLog4 S g X) := by simp [nativeLimitCutoff4,hI hx]
  simp only [f,nativeLimitCutoffEnergy5,nativeLimitWeighted5,hh]

lemma nativeLimitCalibratedLog_euler5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    fderiv ℝ (nativeCalibratedLog4 S g) X (nativeEulerRadial4 S X)=1 := by
  have hr : calR4 S g X≠0:=div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  have hρ:=((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hd : HasFDerivAt (nativeCalibratedLog4 S g) _ X :=
    (Real.hasDerivAt_log hr).comp_hasFDerivAt X hρ.hasFDerivAt
  rw [hd.fderiv,_root_.smul_apply,smul_eq_mul,nativeCalR_euler_deriv4 D hx.1]
  exact inv_mul_cancel₀ hr

private lemma nativeLimitCutoff4_eventuallyEq5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {X : Vec4} (hx : X∈nativeSignedShell4 S)
    (a : ℝ) (N : ℕ) :
    nativeLimitCutoff4 S g a N =ᶠ[𝓝 X] (fun Y=>nativeLogCutoff5 a N (nativeCalibratedLog4 S g Y)) := by
  filter_upwards [(nativeSignedShell_open4 S).mem_nhds hx] with Y hY
  simp [nativeLimitCutoff4,hY]

/-- The first and second true Euler radial derivatives are precisely
the logarithmic derivatives of the literal cutoff, with uniform
constants and annular supports inherited from the previous theorems. -/
theorem nativeLimitCutoff4_euler_deriv5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (a : ℝ) (N : ℕ) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    nativeEulerDerivative4 S (nativeLimitCutoff4 S g a N) X=
      deriv (nativeLogCutoff5 a N) (nativeCalibratedLog4 S g X) := by
  unfold nativeEulerDerivative4
  rw [(nativeLimitCutoff4_eventuallyEq5 hx a N).fderiv_eq]
  have hχ := ((nativeLogCutoff_smooth5 a N).contDiffAt (x:=nativeCalibratedLog4 S g X)).differentiableAt (by simp)
  have h := hχ.hasDerivAt.comp_hasFDerivAt X (nativeCalibratedLog_diff4 D hx).hasFDerivAt
  change HasFDerivAt (fun Y=>nativeLogCutoff5 a N (nativeCalibratedLog4 S g Y)) _ X at h
  rw [h.fderiv,_root_.smul_apply,smul_eq_mul,nativeLimitCalibratedLog_euler5 D hx,mul_one]

theorem nativeLimitCutoff4_euler_deriv2_5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (a : ℝ) (N : ℕ) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    nativeEulerDerivative4 S (nativeEulerDerivative4 S (nativeLimitCutoff4 S g a N)) X=
      deriv (deriv (nativeLogCutoff5 a N)) (nativeCalibratedLog4 S g X) := by
  have he : nativeEulerDerivative4 S (nativeLimitCutoff4 S g a N) =ᶠ[𝓝 X]
      (fun Y=>deriv (nativeLogCutoff5 a N) (nativeCalibratedLog4 S g Y)) := by
    filter_upwards [(nativeSignedShell_open4 S).mem_nhds hx] with Y hY
    exact nativeLimitCutoff4_euler_deriv5 D a N hY
  unfold nativeEulerDerivative4
  have hχ : ContDiff ℝ ∞ (deriv (nativeLogCutoff5 a N)) :=
    (contDiff_infty_iff_deriv.mp (nativeLogCutoff_smooth5 a N)).2
  have h := ((hχ.contDiffAt (x:=nativeCalibratedLog4 S g X)).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt X
    (nativeCalibratedLog_diff4 D hx).hasFDerivAt
  change fderiv ℝ (nativeEulerDerivative4 S (nativeLimitCutoff4 S g a N)) X (nativeEulerRadial4 S X)=_
  change HasFDerivAt (fun Y=>deriv (nativeLogCutoff5 a N) (nativeCalibratedLog4 S g Y)) _ X at h
  rw [he.fderiv_eq,h.fderiv,_root_.smul_apply,smul_eq_mul,nativeLimitCalibratedLog_euler5 D hx,mul_one]

/-- Exact derivative in each genuine reference direction. -/
theorem nativeLimitCutoff4_reference_deriv5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (a : ℝ) (N : ℕ) {X : Vec4} (hx : X∈nativeSignedShell4 S) (i : Fin 5) :
    fderiv ℝ (nativeLimitCutoff4 S g a N) X (nativeReferenceBase4 S g Ω₁ Ω₂ i X)=
      deriv (nativeLogCutoff5 a N) (nativeCalibratedLog4 S g X)*nativeReferenceNormal4 S i X := by
  rw [(nativeLimitCutoff4_eventuallyEq5 hx a N).fderiv_eq]
  have hχ := ((nativeLogCutoff_smooth5 a N).contDiffAt (x:=nativeCalibratedLog4 S g X)).differentiableAt (by simp)
  have h := hχ.hasDerivAt.comp_hasFDerivAt X (nativeCalibratedLog_diff4 D hx).hasFDerivAt
  change HasFDerivAt (fun Y=>nativeLogCutoff5 a N (nativeCalibratedLog4 S g Y)) _ X at h
  rw [h.fderiv,_root_.smul_apply,smul_eq_mul,nativeCalibratedLog_deriv4 D hx]

/-- Axial cutoff derivatives vanish exactly, not by a smallness
estimate. This holds on the full signed shell including both axes. -/
theorem nativeLimitCutoff4_torus_deriv_zero5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (a b c : ℝ) (N : ℕ) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    fderiv ℝ (nativeLimitCutoff4 S g a N) X (stationaryTorusGen4 b c X)=0 := by
  rw [(nativeLimitCutoff4_eventuallyEq5 hx a N).fderiv_eq]
  have hχ := ((nativeLogCutoff_smooth5 a N).contDiffAt (x:=nativeCalibratedLog4 S g X)).differentiableAt (by simp)
  have h := hχ.hasDerivAt.comp_hasFDerivAt X (nativeCalibratedLog_diff4 D hx).hasFDerivAt
  have hr : calR4 S g X≠0:=div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  have hρ:=((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hd : HasFDerivAt (nativeCalibratedLog4 S g) _ X :=
    (Real.hasDerivAt_log hr).comp_hasFDerivAt X hρ.hasFDerivAt
  change HasFDerivAt (fun Y=>nativeLogCutoff5 a N (nativeCalibratedLog4 S g Y)) _ X at h
  rw [h.fderiv,_root_.smul_apply,smul_eq_mul,hd.fderiv,_root_.smul_apply,smul_eq_mul,
    calR4_drift_zero5 D b c hx.1,mul_zero,mul_zero]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
