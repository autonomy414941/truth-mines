module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.ProlateRegularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vacuum Ernst uniqueness with rod boundary data

The logarithmic cutoff compares the real Mazur deviation on compact
truncations without prescribing its value on the axis or assuming vanishing
flux there. It uses the actual axial factors and normalized twists,
and passes to infinity using their separate asymptotic estimates.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian.Ernst

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem deriv2_nonpos_of_localMax {g : ℝ → ℝ} {s : ℝ}
    (hs : ContDiffAt ℝ 2 g s) (hm : IsLocalMax g s) :
    deriv (deriv g) s ≤ 0 := by
  by_contra! hp
  have hc : ContinuousAt (deriv (deriv g)) s :=
    ((hs.derivWithin (m := 1) le_rfl).derivWithin (m := 0) le_rfl).continuousAt
  have hpnear : ∀ᶠ x in 𝓝 s, 0 < deriv (deriv g) x := hc (Ioi_mem_nhds hp)
  have he : ∀ᶠ x in 𝓝 s, ContDiffAt ℝ 2 g x ∧ 0 < deriv (deriv g) x ∧ g x ≤ g s :=
    (hs.eventually (by simp)).and (hpnear.and hm)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp he
  have hlocal : ∀ x ∈ Ioo (s - δ) (s + δ),
      ContDiffAt ℝ 2 g x ∧ 0 < deriv (deriv g) x ∧ g x ≤ g s := by
    intro x hx
    have heq : Metric.ball s δ = Ioo (s - δ) (s + δ) := Real.ball_eq_Ioo _ _
    exact hball (Metric.mem_ball.mp (heq.symm ▸ hx))
  have hcv : StrictConvexOn ℝ (Ioo (s - δ) (s + δ)) g := by
    apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    · intro x hx
      exact (hlocal x hx).1.continuousAt.continuousWithinAt
    · intro x hx
      exact (hlocal x hx).2.1
  have hl : s - δ / 2 ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hr : s + δ / 2 ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hn : s - δ / 2 ≠ s + δ / 2 := by linarith
  have ha : 0 < (1 : ℝ) / 2 := by norm_num
  have hab : (1 : ℝ) / 2 + 1 / 2 = 1 := by ring
  have hmid := hcv.2 hl hr hn ha ha hab
  simp only [smul_eq_mul] at hmid
  rw [show 1 / 2 * (s - δ / 2) + 1 / 2 * (s + δ / 2) = s by ring] at hmid
  linarith [(hlocal _ hl).2.2, (hlocal _ hr).2.2]

private theorem deriv_along {F : E → ℝ} (x v : E) {t : ℝ}
    (hf : DifferentiableAt ℝ F (x + t • v)) :
    deriv (fun s : ℝ => F (x + s • v)) t = directional v F (x + t • v) := by
  have ha : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact (hf.hasFDerivAt.comp_hasDerivAt t ha).deriv

private theorem directional_nonpos_of_localMax {F : E → ℝ} {x : E} (v : E)
    (hF : ContDiffAt ℝ 2 F x) (hm : IsLocalMax (fun t : ℝ => F (x + t • v)) 0) :
    directional v F x = 0 ∧ directional v (directional v F) x ≤ 0 := by
  let L : ℝ → E := fun t => x + t • v
  have hL : ContDiff ℝ 2 L := by unfold L; fun_prop
  have hL0 : L 0 = x := by simp [L]
  have hfL : ContDiffAt ℝ 2 F (L 0) := hL0.symm ▸ hF
  have hc : ContDiffAt ℝ 2 (F ∘ L) 0 := hfL.comp 0 hL.contDiffAt
  have hd : deriv (F ∘ L) =ᶠ[𝓝 0] (directional v F ∘ L) := by
    have hnear : ∀ᶠ y in 𝓝 (L 0), ContDiffAt ℝ 2 F y := hfL.eventually (by simp)
    filter_upwards [hL.continuous.continuousAt hnear] with t ht
    change ContDiffAt ℝ 2 F (L t) at ht
    exact deriv_along x v (ht.differentiableAt (by simp))
  have hD : ContDiffAt ℝ 1 (directional v F) (L 0) :=
    directional_contDiffAt v hfL
  have heq :
      deriv (deriv (F ∘ L)) 0 = directional v (directional v F) x := by
    calc
      _ = deriv (directional v F ∘ L) 0 := hd.deriv_eq
      _ = directional v (directional v F) (L 0) :=
        deriv_along x v (hD.differentiableAt (by simp))
      _ = _ := by rw [hL0]
  constructor
  · calc
      directional v F x = deriv (F ∘ L) 0 := by
        rw [← hL0]
        exact (deriv_along x v (hfL.differentiableAt (by simp))).symm
      _ = 0 := hm.deriv_eq_zero
  · rw [← heq]
    exact deriv2_nonpos_of_localMax hc hm

private theorem weightedLaplacian_nonpos_of_line_max {ι : Type*} [Fintype ι]
    (e : ι → E) (w : ι → E → ℝ) {F : E → ℝ} {x : E}
    (h : ContDiffAt ℝ 2 F x) (hw : ∀ i, DifferentiableAt ℝ (w i) x)
    (hwpos : ∀ i, 0 ≤ w i x)
    (hmax : ∀ i, IsLocalMax (fun t : ℝ => F (x + t • e i)) 0) :
    weightedLaplacian e w F x ≤ 0 := by
  classical
  unfold weightedLaplacian weightedDivergence
  apply Finset.sum_nonpos
  intro i _
  obtain ⟨hzero, hsecond⟩ := directional_nonpos_of_localMax (e i) h (hmax i)
  change directional (e i) (fun p => w i p * directional (e i) F p) x ≤ 0
  rw [directional_mul_real (e i) (hw i)
    ((directional_contDiffAt (n := 1) (e i) h).differentiableAt (by simp)), hzero,
    mul_zero, zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (hwpos i) hsecond

private theorem abs_axis_difference_le {H : ℝ → ℝ} {D y : ℝ}
    (hc : ContinuousOn H (Icc (-1) 1)) (hd : DifferentiableOn ℝ H (Ioo (-1) 1))
    (hL : H (-1) = 0) (hR : H 1 = 0) (hD : 0 ≤ D)
    (hb : ∀ t ∈ Ioo (-1) 1, |deriv H t| ≤ D) (hy : y ∈ Ioo (-1) 1) :
    |H y| ≤ D * (1-y^2) := by
  have hright : |H y| ≤ D * (1-y) := by
    have hc' : ContinuousOn H (Icc y 1) :=
      hc.mono (fun _ hu => ⟨hy.1.le.trans hu.1, hu.2⟩)
    have hd' : DifferentiableOn ℝ H (Ioo y 1) :=
      hd.mono (fun _ hu => ⟨hy.1.trans hu.1, hu.2⟩)
    obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope H hy.2 hc' hd'
    have hm := hb t ⟨hy.1.trans ht.1, ht.2⟩
    rw [he, hR, zero_sub, abs_div, abs_neg, abs_of_pos (sub_pos.mpr hy.2)] at hm
    exact (div_le_iff₀ (sub_pos.mpr hy.2)).mp hm
  have hleft : |H y| ≤ D * (1+y) := by
    have hc' : ContinuousOn H (Icc (-1) y) :=
      hc.mono (fun _ hu => ⟨hu.1, hu.2.trans hy.2.le⟩)
    have hd' : DifferentiableOn ℝ H (Ioo (-1) y) :=
      hd.mono (fun _ hu => ⟨hu.1, hu.2.trans hy.2⟩)
    obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope H hy.1 hc' hd'
    have hm := hb t ⟨ht.1, ht.2.trans hy.2⟩
    rw [he, hL, sub_zero, abs_div, abs_of_pos (sub_pos.mpr hy.1)] at hm
    exact ((div_le_iff₀ (sub_pos.mpr hy.1)).mp hm).trans (by ring_nf; exact le_rfl)
  rcases le_total 0 y with h | h
  · exact hright.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h (sub_nonneg.mpr hy.2.le)]) hD)
  · have h1 : 0 ≤ 1 + y := by linarith [hy.1]
    exact hleft.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (neg_nonneg.mpr h) h1]) hD)

private def truncatedDomain (c R δ : ℝ) : Set OrbitPoint :=
  (Icc c R ×ˢ Icc (-1) 1) ∩ {p | δ ≤ densitySq c p}

private theorem compact_truncated (c R δ : ℝ) : IsCompact (truncatedDomain c R δ) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const (continuous_densitySq c))

private theorem truncated_subset_physical {c R δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    truncatedDomain c R δ ⊆ domain c := by
  intro p hp
  have hr : c ≤ p.1 := hp.1.1.1
  have hy₁ : -1 ≤ p.2 := hp.1.2.1
  have hy₂ : p.2 ≤ 1 := hp.1.2.2
  have hq : 0 < radialWeight c p * polarWeight p := lt_of_lt_of_le hδ hp.2
  have ha : 0 ≤ radialWeight c p := by
    unfold radialWeight
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ p.1+c by linarith)]
  have hb : 0 ≤ polarWeight p := by
    unfold polarWeight
    nlinarith [mul_nonneg (sub_nonneg.mpr hy₂) (show 0 ≤ 1+p.2 by linarith)]
  have hpa : 0 < radialWeight c p := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hb)) hq
  have hpb : 0 < polarWeight p := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha h)) hq
  refine ⟨lt_of_le_of_ne hr ?_, lt_of_le_of_ne hy₁ ?_, lt_of_le_of_ne hy₂ ?_⟩
  · intro heq
    simp [radialWeight, ← heq] at hpa
  · intro heq
    norm_num [polarWeight, ← heq] at hpb
  · intro heq
    norm_num [polarWeight, heq] at hpb


private theorem comparison_truncated {σ : OrbitPoint → ℝ} {c R M η : ℝ}
    (hc : 0 ≤ c)
    (hs : ∀ p ∈ domain c, ContDiffAt ℝ 2 σ p)
    (hsub : ∀ p ∈ domain c, 0 ≤ weightedLaplacian directions (weights c) σ p)
    (hM : ∀ p ∈ domain c, p.1 ≤ R → σ p ≤ M)
    (hη : ∀ p ∈ domain c, p.1 = R → σ p ≤ η)
    {x : OrbitPoint} (hx : x ∈ domain c) (hxR : x.1 < R) :
    σ x ≤ η := by
  by_contra! hbad
  let K : ℝ := 1 + R^2
  have hR : 0 ≤ R := le_trans (le_trans hc hx.1.le) hxR.le
  have hrad (p : OrbitPoint) (hp : p ∈ domain c) (hpR : p.1 ≤ R) : radiusSq p ≤ R^2 := by
    have h₁ : 0 ≤ p.1 := hc.trans hp.1.le
    unfold radiusSq
    nlinarith [mul_nonneg (sub_nonneg.mpr hpR) (add_nonneg hR h₁)]
  have hQpos (p : OrbitPoint) (hp : p ∈ domain c) : 0 < densitySq c p :=
    mul_pos (radialWeight_pos hc hp) (polarWeight_pos hp)
  have hK (p : OrbitPoint) (hp : p ∈ domain c) (hpR : p.1 ≤ R) : densitySq c p ≤ K := by
    have hB : polarWeight p ≤ 1 := sub_le_self _ (sq_nonneg _)
    have hA : radialWeight c p ≤ radiusSq p := sub_le_self _ (sq_nonneg _)
    have h := (mul_le_mul_of_nonneg_left hB (radialWeight_pos hc hp).le)
    have hq : densitySq c p ≤ radialWeight c p := by
      change radialWeight c p * polarWeight p ≤ radialWeight c p
      simpa only [mul_one] using h
    dsimp [K]
    linarith [hrad p hp hpR]
  have hlog (p : OrbitPoint) (hp : p ∈ domain c) : Real.log (densitySq c p) = logDensity c p :=
    Real.log_mul (ne_of_gt (radialWeight_pos hc hp)) (ne_of_gt (polarWeight_pos hp))
  let G (p : OrbitPoint) := Real.log K - logDensity c p
  have hG (p : OrbitPoint) (hp : p ∈ domain c) (hpR : p.1 ≤ R) : 0 ≤ G p := by
    have hh := Real.log_le_log (hQpos p hp) (hK p hp hpR)
    rw [hlog p hp] at hh
    exact sub_nonneg.mpr hh
  let d : ℝ := |G x| + |R^2 - radiusSq x| + 1
  have hd : 0 < d := by dsimp [d]; linarith [abs_nonneg (G x), abs_nonneg (R^2-radiusSq x)]
  let a : ℝ := (σ x - η) / (2*d)
  have ha : 0 < a := div_pos (sub_pos.mpr hbad) (mul_pos (by norm_num) hd)
  let cap : ℝ := (|M| + |η| + 1) / a
  let δ : ℝ := min (densitySq c x/2) (Real.exp (Real.log K-cap))
  have hδ : 0 < δ := lt_min (div_pos (hQpos x hx) (by norm_num)) (Real.exp_pos _)
  let F (p : OrbitPoint) := σ p - η - a * G p + a * (radiusSq p-R^2)
  have hFx : 0 < F x := by
    have heq : a*d = (σ x-η)/2 := by dsimp [a]; field_simp [ne_of_gt hd]
    have hlt : G x + (R^2-radiusSq x) < d := by
      dsimp [d]
      linarith [le_abs_self (G x), le_abs_self (R^2-radiusSq x)]
    have h := mul_lt_mul_of_pos_left hlt ha
    dsimp [F]
    nlinarith
  have hF_eq : F = (fun p => σ p + a*(logDensity c p + radiusSq p) + (-η-a*(Real.log K+R^2))) := by
    funext p
    dsimp [F, G]
    ring
  have hrc (p : OrbitPoint) : ContDiffAt ℝ 2 radiusSq p := by unfold radiusSq; fun_prop
  have hLc (p : OrbitPoint) (hp : p ∈ domain c) : ContDiffAt ℝ 2 (logDensity c) p :=
    logDensity_smooth (radialWeight_pos hc hp) (polarWeight_pos hp)
  have hFc (p : OrbitPoint) (hp : p ∈ domain c) : ContDiffAt ℝ 2 F p := by
    rw [hF_eq]
    exact ((hs p hp).add (contDiffAt_const.mul ((hLc p hp).add (hrc p)))).add contDiffAt_const
  have hxs : x ∈ truncatedDomain c R δ := by
    refine ⟨⟨⟨hx.1.le, hxR.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩, ?_⟩
    change min (densitySq c x/2) (Real.exp (Real.log K-cap)) ≤ densitySq c x
    have hh : densitySq c x/2 ≤ densitySq c x := by linarith [hQpos x hx]
    exact (min_le_left _ _).trans hh
  have hsubset := truncated_subset_physical (R := R) hc hδ
  have hcont : ContinuousOn F (truncatedDomain c R δ) :=
    fun p hp => (hFc p (hsubset hp)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hmax⟩ := (compact_truncated c R δ).exists_isMaxOn ⟨x, hxs⟩ hcont
  have hphys := hsubset hz
  have hzR : z.1 ≤ R := hz.1.1.2
  have hFpos : 0 < F z := hFx.trans_le (hmax hxs)
  have hRstrict : z.1 < R := by
    refine lt_of_le_of_ne hzR ?_
    intro he
    have h0 := hη z hphys he
    have h₁ := mul_nonneg ha.le (hG z hphys hzR)
    have h₂ := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (hrad z hphys hzR))
    dsimp [F] at hFpos
    linarith
  have hqstrict : δ < densitySq c z := by
    refine lt_of_le_of_ne hz.2 ?_
    intro he
    have hqle : densitySq c z ≤ Real.exp (Real.log K-cap) := he ▸ min_le_right _ _
    have hl := Real.log_le_log (hQpos z hphys) hqle
    rw [hlog z hphys, Real.log_exp] at hl
    have hglo : cap ≤ G z := by dsimp [G]; linarith
    have hprod := mul_le_mul_of_nonneg_left hglo ha.le
    have hmulk : a*cap = |M| + |η| + 1 := by dsimp [cap]; field_simp [ne_of_gt ha]
    rw [hmulk] at hprod
    have h₀ := hM z hphys hzR
    have h₁ := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (hrad z hphys hzR))
    dsimp [F] at hFpos
    linarith [le_abs_self M, neg_le_abs η]
  have hneR : ∀ᶠ p in 𝓝 z, p ∈ Ioo c R ×ˢ Ioo (-1) 1 :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hphys.1, hRstrict⟩, hphys.2⟩
  have hneQ : ∀ᶠ p in 𝓝 z, δ < densitySq c p := (continuous_densitySq c).continuousAt (Ioi_mem_nhds hqstrict)
  have hn : truncatedDomain c R δ ∈ 𝓝 z := by
    filter_upwards [hneR, hneQ] with p hp hq
    exact ⟨⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩, hq.le⟩
  have hlocal : ∀ᶠ p in 𝓝 z, F p ≤ F z := hmax.isLocalMax hn
  have hlmax (i : Fin 2) : IsLocalMax (fun t : ℝ => F (z+t • directions i)) 0 := by
    have hline : ContinuousAt (fun t : ℝ => z+t • directions i) 0 := by fun_prop
    have ht : ∀ᶠ p in 𝓝 (z+(0:ℝ) • directions i), F p ≤ F z := by simpa using hlocal
    have hh : ∀ᶠ t in 𝓝 (0:ℝ), F (z+t • directions i) ≤ F z := hline ht
    show ∀ᶠ t in 𝓝 (0:ℝ), F (z+t • directions i) ≤ F (z+(0:ℝ) • directions i)
    simpa using hh
  have hwpos (i : Fin 2) : 0 ≤ weights c i z := by
    fin_cases i
    · exact (radialWeight_pos hc hphys).le
    · exact (polarWeight_pos hphys).le
  have hneg := weightedLaplacian_nonpos_of_line_max directions (weights c) (hFc z hphys)
    (fun i => differentiableAt_weight c i z) hwpos hlmax
  have hLG : weightedLaplacian directions (weights c) (fun p => logDensity c p + radiusSq p) z =
      6*z.1^2 - 2*c^2 := by
    have hh := weightedLaplacian_affine directions (weights c) (hLc z hphys) (hrc z) (fun i => differentiableAt_weight c i z) 1 0
    simpa [log_harmonic (radialWeight_pos hc hphys) (polarWeight_pos hphys),
      weightedLaplacian_radiusSq] using hh
  rw [hF_eq, weightedLaplacian_affine directions (weights c) (hs z hphys) ((hLc z hphys).add (hrc z))
    (fun i => differentiableAt_weight c i z), hLG] at hneg
  have h2 : 0 < 6*z.1^2 - 2*c^2 := by
    have hp := radialWeight_pos hc hphys
    dsimp [radialWeight] at hp
    nlinarith [sq_nonneg z.1]
  linarith [mul_pos ha h2, hsub z hphys]

/-- Cutoff comparison on the prolate orbit strip, with no boundary flux hypothesis. -/
theorem comparison_at_infinity {σ : OrbitPoint → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hs : ∀ p ∈ domain c, ContDiffAt ℝ 2 σ p)
    (hsub : ∀ p ∈ domain c, 0 ≤ weightedLaplacian directions (weights c) σ p)
    (hb : ∀ R, c < R → ∃ M, ∀ p ∈ domain c, p.1 ≤ R → σ p ≤ M)
    (hfar : ∀ η > 0, ∃ R, ∀ p ∈ domain c, R ≤ p.1 → σ p ≤ η)
    {x : OrbitPoint} (hx : x ∈ domain c) :
    σ x ≤ 0 := by
  by_contra! hp
  obtain ⟨R₀, hR₀⟩ := hfar (σ x/2) (by linarith)
  let R := max R₀ (x.1+1)
  have hxR : x.1 < R := (show x.1 < x.1+1 by linarith).trans_le (le_max_right _ _)
  obtain ⟨M, hM⟩ := hb R (hx.1.trans hxR)
  have hη (p : OrbitPoint) (h : p ∈ domain c) (hR : p.1 = R) : σ p ≤ σ x/2 :=
    hR₀ p h (hR.symm ▸ le_max_left _ _)
  have hcmp := comparison_truncated hc hs hsub hM hη hx hxR
  linarith


open Matrix

private theorem deviation_eq {X₁ Y₁ X₂ Y₂ : OrbitPoint → ℝ} (p : OrbitPoint)
    (h₁ : X₁ p ≠ 0) (h₂ : X₂ p ≠ 0) :
    deviation X₁ Y₁ X₂ Y₂ p =
      ((X₂ p - X₁ p)^2+(Y₂ p-Y₁ p)^2)/(X₁ p*X₂ p) :=
  relative_trace_eq h₁ h₂ _ _

private theorem deviation_eq_normalized {X₁ Y₁ X₂ Y₂ : OrbitPoint → ℝ} (p : OrbitPoint) {d : ℝ}
    (h₁ : X₁ p ≠ 0) (h₂ : X₂ p ≠ 0) (hd : d ≠ 0) :
    deviation X₁ Y₁ X₂ Y₂ p =
      ((X₂ p/d-X₁ p/d)^2+((Y₂ p-Y₁ p)/d)^2)/((X₁ p/d)*(X₂ p/d)) := by
  rw [deviation_eq p h₁ h₂]
  field_simp

private theorem sq_le_of_abs_le {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := by
  have h₀ := abs_nonneg x
  have h₁ := h₀.trans h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg h₁ h₀), sq_abs x]

private theorem relative_box_bound {m p q v D K : ℝ}
    (hm : 0 < m) (hp : m ≤ p) (hq : m ≤ q) (hD : |q-p| ≤ D) (hK : |v| ≤ K) :
    ((q-p)^2+v^2)/(p*q) ≤ (D^2+K^2)/m^2 := by
  have hn : (q-p)^2+v^2 ≤ D^2+K^2 := add_le_add (sq_le_of_abs_le hD) (sq_le_of_abs_le hK)
  have hmul : m^2 ≤ p*q := by
    rw [pow_two]
    exact mul_le_mul hp hq hm.le (hm.le.trans hp)
  have hd : 0 < m^2 := pow_pos hm _
  exact (div_le_div_of_nonneg_right hn (hd.le.trans hmul)).trans
    (div_le_div_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hd hmul)

/-- Separate quantitative rod and asymptotic bounds on the axial factors and the
difference of normalized twists. No comparison function, its boundary value, or
boundary flux is supplied as a field. -/
structure MatchedRodData (c : ℝ) (X₁ Y₁ X₂ Y₂ : OrbitPoint → ℝ) : Prop where
  localScale : ∀ R, c < R → ∃ m M, 0 < m ∧ 0 ≤ M ∧
    ∀ p ∈ domain c, p.1 ≤ R →
      m ≤ X₁ p / polarWeight p ∧ X₁ p / polarWeight p ≤ M ∧
      m ≤ X₂ p / polarWeight p ∧ X₂ p / polarWeight p ≤ M ∧
      |(Y₂ p-Y₁ p) / polarWeight p| ≤ M
  infinityScale : ∀ ε > 0, ∃ R, ∀ p ∈ domain c, R ≤ p.1 →
    |X₁ p / (radiusSq p * polarWeight p) - 1| ≤ ε ∧
    |X₂ p / (radiusSq p * polarWeight p) - 1| ≤ ε ∧
    |(Y₂ p-Y₁ p) / (radiusSq p * polarWeight p)| ≤ ε

private theorem MatchedRodData.trace_locally_bounded {c : ℝ} {X₁ Y₁ X₂ Y₂ : OrbitPoint → ℝ}
    (h : MatchedRodData c X₁ Y₁ X₂ Y₂)
    (hp₁ : ∀ p ∈ domain c, 0 < X₁ p) (hp₂ : ∀ p ∈ domain c, 0 < X₂ p) :
    ∀ R, c < R → ∃ M, ∀ p ∈ domain c, p.1 ≤ R → deviation X₁ Y₁ X₂ Y₂ p ≤ M := by
  intro R hR
  obtain ⟨m,M,hm,hM,hbounds⟩ := h.localScale R hR
  refine ⟨((2*M)^2+M^2)/m^2, ?_⟩
  intro p hp hpR
  obtain ⟨hl₁,hu₁,hl₂,hu₂,ht⟩ := hbounds p hp hpR
  have hs : |X₂ p/polarWeight p-X₁ p/polarWeight p| ≤ 2*M := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [deviation_eq_normalized p (ne_of_gt (hp₁ p hp)) (ne_of_gt (hp₂ p hp))
    (ne_of_gt (polarWeight_pos hp))]
  exact relative_box_bound hm hl₁ hl₂ hs ht

private theorem MatchedRodData.trace_small_at_infinity {c : ℝ} {X₁ Y₁ X₂ Y₂ : OrbitPoint → ℝ}
    (hc : 0 ≤ c) (h : MatchedRodData c X₁ Y₁ X₂ Y₂)
    (hp₁ : ∀ p ∈ domain c, 0 < X₁ p) (hp₂ : ∀ p ∈ domain c, 0 < X₂ p) :
    ∀ η > 0, ∃ R, ∀ p ∈ domain c, R ≤ p.1 → deviation X₁ Y₁ X₂ Y₂ p ≤ η := by
  intro η hη
  let ε : ℝ := min (1/2) (η/20)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1/2 := min_le_left _ _
  have hε₂ : ε ≤ η/20 := min_le_right _ _
  obtain ⟨R,hR⟩ := h.infinityScale ε hε
  refine ⟨R, ?_⟩
  intro p hp hpR
  obtain ⟨h₁,h₂,hT⟩ := hR p hp hpR
  let s := radiusSq p * polarWeight p
  have hl₁ : (1/2 : ℝ) ≤ X₁ p/s := by
    have hh := (abs_le.mp h₁).1
    change -ε ≤ X₁ p/s - 1 at hh
    linarith
  have hl₂ : (1/2 : ℝ) ≤ X₂ p/s := by
    have hh := (abs_le.mp h₂).1
    change -ε ≤ X₂ p/s - 1 at hh
    linarith
  have ht : |X₂ p/s-X₁ p/s| ≤ 2*ε := by
    have hh₁ : |X₁ p/s - 1| ≤ ε := h₁
    have hh₂ : |X₂ p/s - 1| ≤ ε := h₂
    obtain ⟨h₁l,h₁u⟩ := abs_le.mp hh₁
    obtain ⟨h₂l,h₂u⟩ := abs_le.mp hh₂
    apply abs_le.mpr
    constructor <;> linarith
  have hps : 0 < p.1 := hc.trans_lt hp.1
  have hs : 0 < s := mul_pos (pow_pos hps _) (polarWeight_pos hp)
  rw [deviation_eq_normalized p (ne_of_gt (hp₁ p hp)) (ne_of_gt (hp₂ p hp)) (ne_of_gt hs)]
  refine (relative_box_bound (by norm_num) hl₁ hl₂ ht hT).trans ?_
  norm_num
  nlinarith [mul_nonneg hε.le (show 0 ≤ 1-ε by linarith)]

theorem deviation_contDiffAt_of_pos {X₁ Y₁ X₂ Y₂ : E → ℝ} {x : E}
    (hX₁ : ContDiffAt ℝ 2 X₁ x) (hY₁ : ContDiffAt ℝ 2 Y₁ x)
    (hX₂ : ContDiffAt ℝ 2 X₂ x) (hY₂ : ContDiffAt ℝ 2 Y₂ x)
    (h₁ : 0 < X₁ x) (h₂ : 0 < X₂ x) :
    ContDiffAt ℝ 2 (deviation X₁ Y₁ X₂ Y₂) x := by
  have hl : ∀ᶠ p in 𝓝 x, 0 < X₁ p := hX₁.continuousAt (Ioi_mem_nhds h₁)
  have hr : ∀ᶠ p in 𝓝 x, 0 < X₂ p := hX₂.continuousAt (Ioi_mem_nhds h₂)
  have he : deviation X₁ Y₁ X₂ Y₂ =ᶠ[𝓝 x]
      (fun p => ((X₂ p-X₁ p)^2+(Y₂ p-Y₁ p)^2)/(X₁ p*X₂ p)) := by
    filter_upwards [hl,hr] with p hp hq
    exact relative_trace_eq (ne_of_gt hp) (ne_of_gt hq) _ _
  exact ((((hX₂.sub hX₁).pow 2).add ((hY₂.sub hY₁).pow 2)).div (hX₁.mul hX₂)
      (mul_ne_zero (ne_of_gt h₁) (ne_of_gt h₂))).congr_of_eventuallyEq he

theorem matchedRod_eq_of_subharmonic_deviation {c : ℝ} {X₁ Y₁ X₂ Y₂ : OrbitPoint → ℝ}
    (hc : 0 ≤ c) (hpos₁ : ∀ p ∈ domain c, 0 < X₁ p) (hpos₂ : ∀ p ∈ domain c, 0 < X₂ p)
    (hsmooth : ∀ p ∈ domain c, ContDiffAt ℝ 2 (deviation X₁ Y₁ X₂ Y₂) p)
    (hsub : ∀ p ∈ domain c, 0 ≤ weightedLaplacian directions (weights c) (deviation X₁ Y₁ X₂ Y₂) p)
    (hrod : MatchedRodData c X₁ Y₁ X₂ Y₂) :
    EqOn X₁ X₂ (domain c) ∧ EqOn Y₁ Y₂ (domain c) := by
  have heq (p : OrbitPoint) (hp : p ∈ domain c) : X₁ p = X₂ p ∧ Y₁ p = Y₂ p := by
    have h := comparison_at_infinity hc hsmooth hsub (hrod.trace_locally_bounded hpos₁ hpos₂)
      (hrod.trace_small_at_infinity hc hpos₁ hpos₂) hp
    rw [deviation_eq p (ne_of_gt (hpos₁ p hp)) (ne_of_gt (hpos₂ p hp))] at h
    have hn : (X₂ p-X₁ p)^2+(Y₂ p-Y₁ p)^2 ≤ 0 :=
      by simpa using (div_le_iff₀ (mul_pos (hpos₁ p hp) (hpos₂ p hp))).mp h
    constructor
    · by_contra hf
      exact (not_lt_of_ge hn)
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hf))) (sq_nonneg _))
    · by_contra hu
      exact (not_lt_of_ge hn)
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hu))))
  exact ⟨fun p hp => (heq p hp).1, fun p hp => (heq p hp).2⟩

/-- Comparison uniqueness for the genuine vacuum Ernst current on a prolate orbit strip
with matched rod and common asymptotic data. -/
theorem vacuum_ernst_boundary_unique {c : ℝ} {X₁ Y₁ X₂ Y₂ : OrbitPoint → ℝ}
    (hc : 0 ≤ c)
    (hX₁ : ContDiffOn ℝ 2 X₁ (domain c)) (hY₁ : ContDiffOn ℝ 2 Y₁ (domain c))
    (hX₂ : ContDiffOn ℝ 2 X₂ (domain c)) (hY₂ : ContDiffOn ℝ 2 Y₂ (domain c))
    (hpos₁ : ∀ p ∈ domain c, 0 < X₁ p) (hpos₂ : ∀ p ∈ domain c, 0 < X₂ p)
    (hC₁ : ∀ p ∈ domain c, weightedDivergence directions (weights c) (current directions X₁ Y₁) p = 0)
    (hC₂ : ∀ p ∈ domain c, weightedDivergence directions (weights c) (current directions X₂ Y₂) p = 0)
    (hrod : MatchedRodData c X₁ Y₁ X₂ Y₂) :
    EqOn X₁ X₂ (domain c) ∧ EqOn Y₁ Y₂ (domain c) := by
  have hO : IsOpen (domain c) := isOpen_Ioi.prod isOpen_Ioo
  have hW (i : Fin 2) : DifferentiableOn ℝ (weights c i) (domain c) :=
    fun p _ => (differentiableAt_weight c i p).differentiableWithinAt
  have hμ (p : OrbitPoint) (hp : p ∈ domain c) (i : Fin 2) : 0 ≤ weights c i p := by
    fin_cases i
    · exact (radialWeight_pos hc hp).le
    · exact (polarWeight_pos hp).le
  have hσ (p : OrbitPoint) (hp : p ∈ domain c) : ContDiffAt ℝ 2 (deviation X₁ Y₁ X₂ Y₂) p :=
    deviation_contDiffAt_of_pos (hX₁.contDiffAt (hO.mem_nhds hp)) (hY₁.contDiffAt (hO.mem_nhds hp))
      (hX₂.contDiffAt (hO.mem_nhds hp)) (hY₂.contDiffAt (hO.mem_nhds hp))
      (hpos₁ p hp) (hpos₂ p hp)
  have hs (p : OrbitPoint) (hp : p ∈ domain c) :
      0 ≤ weightedLaplacian directions (weights c) (deviation X₁ Y₁ X₂ Y₂) p :=
    mazur_subharmonic_on directions (weights c) hO X₁ Y₁ X₂ Y₂ hX₁ hY₁ hX₂ hY₂ hpos₁ hpos₂ hW hC₁ hC₂ hp (hμ p hp)
  exact matchedRod_eq_of_subharmonic_deviation hc hpos₁ hpos₂ hσ hs hrod

def closedDomain (c : ℝ) : Set OrbitPoint := Ici c ×ˢ Icc (-1) 1

/-- Build the scale data from positive extended axial factors and matched normalized
twists on the exterior axes. Angular derivative bounds are required only on each
finite strip; the asymptotic twist estimate is a separate input. -/
theorem MatchedRodData.of_regular_axis {c : ℝ} {X₁ Y₁ X₂ Y₂ P₁ P₂ : OrbitPoint → ℝ}
    (hP₁ : ContinuousOn P₁ (closedDomain c)) (hP₂ : ContinuousOn P₂ (closedDomain c))
    (hpos₁ : ∀ p ∈ closedDomain c, 0 < P₁ p) (hpos₂ : ∀ p ∈ closedDomain c, 0 < P₂ p)
    (hX₁ : ∀ p ∈ domain c, X₁ p = polarWeight p * P₁ p)
    (hX₂ : ∀ p ∈ domain c, X₂ p = polarWeight p * P₂ p)
    (hTW : ∀ r > c, ContinuousOn (fun y => Y₂ (r,y)-Y₁ (r,y)) (Icc (-1) 1))
    (hTD : ∀ r > c, DifferentiableOn ℝ (fun y => Y₂ (r,y)-Y₁ (r,y)) (Ioo (-1) 1))
    (hEnds : ∀ r > c, Y₁ (r,-1) = Y₂ (r,-1) ∧ Y₁ (r,1) = Y₂ (r,1))
    (hBound : ∀ R, c < R → ∃ D, 0 ≤ D ∧
      ∀ r ∈ Ioc c R, ∀ y ∈ Ioo (-1) 1, |deriv (fun t => Y₂ (r,t)-Y₁ (r,t)) y| ≤ D)
    (hFar : ∀ ε > 0, ∃ R, ∀ p ∈ domain c, R ≤ p.1 →
      |P₁ p / radiusSq p - 1| ≤ ε ∧ |P₂ p / radiusSq p - 1| ≤ ε)
    (hFarTwist : ∀ ε > 0, ∃ R, ∀ p ∈ domain c, R ≤ p.1 →
      |(Y₂ p-Y₁ p) / (radiusSq p*polarWeight p)| ≤ ε) :
    MatchedRodData c X₁ Y₁ X₂ Y₂ := by
  have hq₁ (p : OrbitPoint) (hp : p ∈ domain c) : X₁ p/polarWeight p = P₁ p := by
    rw [hX₁ p hp]
    exact mul_div_cancel_left₀ _ (ne_of_gt (polarWeight_pos hp))
  have hq₂ (p : OrbitPoint) (hp : p ∈ domain c) : X₂ p/polarWeight p = P₂ p := by
    rw [hX₂ p hp]
    exact mul_div_cancel_left₀ _ (ne_of_gt (polarWeight_pos hp))
  have hY (p : OrbitPoint) (hp : p ∈ domain c) {D : ℝ} (hD : 0 ≤ D)
      (hder : ∀ y ∈ Ioo (-1) 1, |deriv (fun t => Y₂ (p.1,t)-Y₁ (p.1,t)) y| ≤ D) :
      |(Y₂ p-Y₁ p)/polarWeight p| ≤ D := by
    have hL := sub_eq_zero.mpr (hEnds p.1 hp.1).1.symm
    have hR := sub_eq_zero.mpr (hEnds p.1 hp.1).2.symm
    have hh := abs_axis_difference_le (hTW p.1 hp.1) (hTD p.1 hp.1) hL hR hD hder hp.2
    rw [abs_div, abs_of_pos (polarWeight_pos hp)]
    exact (div_le_iff₀ (polarWeight_pos hp)).mpr hh
  constructor
  · intro R hR
    obtain ⟨D,hD,hder⟩ := hBound R hR
    let K := Icc c R ×ˢ Icc (-1:ℝ) 1
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hn : K.Nonempty := ⟨(c,0), ⟨⟨le_rfl,hR.le⟩, by norm_num⟩⟩
    have hi : K ⊆ closedDomain c := fun p hp => ⟨hp.1.1,hp.2⟩
    obtain ⟨l₁,hl₁,hmin₁⟩ := hK.exists_isMinOn hn (hP₁.mono hi)
    obtain ⟨l₂,hl₂,hmin₂⟩ := hK.exists_isMinOn hn (hP₂.mono hi)
    obtain ⟨u₁,hu₁,hmax₁⟩ := hK.exists_isMaxOn hn (hP₁.mono hi)
    obtain ⟨u₂,hu₂,hmax₂⟩ := hK.exists_isMaxOn hn (hP₂.mono hi)
    refine ⟨min (P₁ l₁) (P₂ l₂), max D (max (P₁ u₁) (P₂ u₂)),
      lt_min (hpos₁ l₁ (hi hl₁)) (hpos₂ l₂ (hi hl₂)), hD.trans (le_max_left _ _), ?_⟩
    intro p hp hpR
    have hk : p ∈ K := ⟨⟨hp.1.le,hpR⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩
    rw [hq₁ p hp, hq₂ p hp]
    exact ⟨(min_le_left _ _).trans (hmin₁ hk), (hmax₁ hk).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (min_le_right _ _).trans (hmin₂ hk), (hmax₂ hk).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (hY p hp hD (hder p.1 ⟨hp.1,hpR⟩)).trans (le_max_left _ _)⟩
  · intro ε hε
    obtain ⟨Rn, hn⟩ := hFar ε hε
    obtain ⟨Rt, ht⟩ := hFarTwist ε hε
    refine ⟨max 1 (max Rn Rt), ?_⟩
    intro p hp hr
    have hRn : Rn ≤ p.1 := ((le_max_left Rn Rt).trans (le_max_right 1 _)).trans hr
    have hRt : Rt ≤ p.1 := ((le_max_right Rn Rt).trans (le_max_right 1 _)).trans hr
    have hrpos : 0 < p.1 := zero_lt_one.trans_le ((le_max_left 1 _).trans hr)
    have hsq : 0 < radiusSq p := pow_pos hrpos _
    have hB := ne_of_gt (polarWeight_pos hp)
    have he₁ : X₁ p/(radiusSq p*polarWeight p) = P₁ p/radiusSq p := by
      rw [hX₁ p hp]; field_simp [hB, ne_of_gt hsq]
    have he₂ : X₂ p/(radiusSq p*polarWeight p) = P₂ p/radiusSq p := by
      rw [hX₂ p hp]; field_simp [hB, ne_of_gt hsq]
    exact ⟨he₁.symm ▸ (hn p hp hRn).1, he₂.symm ▸ (hn p hp hRn).2, ht p hp hRt⟩

private def schwarzschildAxisFactor (m : ℝ) (p : OrbitPoint) : ℝ := (p.1+m)^2
private def schwarzschildAxialNorm (m : ℝ) (p : OrbitPoint) : ℝ := polarWeight p * schwarzschildAxisFactor m p
private def schwarzschildTwist : OrbitPoint → ℝ := fun _ => 0

/-- The positive-length Schwarzschild axial scales instantiate the regular-axis
constructor. This checks the boundary data, not a derivation of vacuum curvature. -/
example (m : ℝ) (hm : 0 < m) :
    MatchedRodData m (schwarzschildAxialNorm m) schwarzschildTwist (schwarzschildAxialNorm m) schwarzschildTwist := by
  have hP : ContinuousOn (schwarzschildAxisFactor m) (closedDomain m) := by unfold schwarzschildAxisFactor; fun_prop
  have hp (p : OrbitPoint) (h : p ∈ closedDomain m) : 0 < schwarzschildAxisFactor m p := by
    have hr : m ≤ p.1 := h.1
    exact pow_pos (by linarith) _
  refine MatchedRodData.of_regular_axis hP hP hp hp (fun _ _ => rfl) (fun _ _ => rfl)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simpa only [schwarzschildTwist, sub_self] using
      (continuousOn_const (c := (0:ℝ)) : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc (-1) 1))
  · intro r hr
    simpa only [schwarzschildTwist, sub_self] using
      (differentiableOn_const (c := (0:ℝ)) : DifferentiableOn ℝ (fun _ : ℝ => (0:ℝ)) (Ioo (-1) 1))
  · intro r hr
    exact ⟨rfl,rfl⟩
  · intro R hR
    refine ⟨0,le_rfl,?_⟩
    intro r hr y hy
    simp [schwarzschildTwist]
  · intro ε he
    refine ⟨max 1 ((2*m+m^2)/ε), ?_⟩
    intro p hpr hR
    have hr : 1 ≤ p.1 := (le_max_left _ _).trans hR
    have hp0 : 0 < p.1 := zero_lt_one.trans_le hr
    have hrε : (2*m+m^2)/ε ≤ p.1 := (le_max_right _ _).trans hR
    have he₂ := (div_le_iff₀ he).mp hrε
    have hn : 0 ≤ 2*m*p.1 + m^2 := by positivity
    have h1 : 2*m*p.1+m^2 ≤ p.1*(2*m+m^2) := by nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hr)]
    have h2 := mul_le_mul_of_nonneg_left he₂ hp0.le
    have hD : 0 < radiusSq p := pow_pos hp0 _
    have heq : schwarzschildAxisFactor m p/radiusSq p-1 = (2*m*p.1+m^2)/radiusSq p := by
      unfold schwarzschildAxisFactor radiusSq
      field_simp [ne_of_gt hp0]
      ring
    have hh : |schwarzschildAxisFactor m p/radiusSq p-1| ≤ ε := by
      rw [heq, abs_of_nonneg (div_nonneg hn hD.le)]
      apply (div_le_iff₀ hD).mpr
      unfold radiusSq
      nlinarith only [h1,h2]
    exact ⟨hh,hh⟩
  · intro ε he
    exact ⟨0, by intro p hp hr; simpa [schwarzschildTwist] using he.le⟩

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
