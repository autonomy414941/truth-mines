module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.AxisBoundary
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylConjugate
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degenerate Horizon Boundary Extension (`S.κ = 0`)

Consumes `c1.degCollar hκ : Nonempty (DegenerateCollarData S c1.vL_hor c1.vR_hor c1.horizonMeridian)`
to construct `CollarHarmonicData`, connect the normalized Gaussian-null collar `(col.y, col.x)`
to `orbitMapRaw raw`, and establish:
1. Single-point horizon collapse: every `q : S.H` tends to `(0, x_H)` along `S.exterior`.
2. Coupled raw horizon-pole axis germs (`End.left.germ x_H` / `End.right.germ x_H`) along
   `S.sliceCollar.map (ρ, hm.γ 0)` and `S.sliceCollar.map (ρ, hm.γ L_H)` together with adjacent
   non-corner open-axis points on both sides of `x_H` stabilized by `{c1.vL_hor, c1.vR_hor}`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## 1. Locally Smooth Functions on a Closed Rectangle `[0, r₀] × [0, L]` -/

/-- A function `f : Plane → ℝ` is locally smooth on `[0, r₀] × [0, L]` if near every point of the
closed rectangle it agrees on the rectangle with a `C^∞` function defined on an open neighborhood. -/
private def LocallySmoothOnRect (r₀ L : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ p₀ ∈ Icc 0 r₀ ×ˢ Icc 0 L,
    ∃ W : Set Plane, IsOpen W ∧ p₀ ∈ W ∧
      ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g W ∧ EqOn f g ((Icc 0 r₀ ×ˢ Icc 0 L) ∩ W)

private lemma LocallySmoothOnRect.of_contDiffOn {r₀ L : ℝ} {W : Set Plane} (hW : IsOpen W)
    (hsub : Icc 0 r₀ ×ˢ Icc 0 L ⊆ W) {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f W) :
    LocallySmoothOnRect r₀ L f := fun _ hp₀ =>
  ⟨W, hW, hsub hp₀, f, hf, fun _ _ => rfl⟩

private lemma LocallySmoothOnRect.continuousOn {r₀ L : ℝ} {f : Plane → ℝ}
    (hf : LocallySmoothOnRect r₀ L f) :
    ContinuousOn f (Icc 0 r₀ ×ˢ Icc 0 L) := by
  intro p₀ hp₀
  obtain ⟨W, hW_open, hp₀_W, g, hg_sm, hfg⟩ := hf p₀ hp₀
  have hg_cont : ContinuousWithinAt g (Icc 0 r₀ ×ˢ Icc 0 L) p₀ :=
    (hg_sm.contDiffAt (hW_open.mem_nhds hp₀_W)).continuousAt.continuousWithinAt
  refine hg_cont.congr_of_eventuallyEq ?_ (hfg ⟨hp₀, hp₀_W⟩)
  filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds hp₀_W), self_mem_nhdsWithin] with p hpW hpR
  exact hfg ⟨hpR, hpW⟩

private lemma LocallySmoothOnRect.add {r₀ L : ℝ} {f₁ f₂ : Plane → ℝ}
    (h₁ : LocallySmoothOnRect r₀ L f₁) (h₂ : LocallySmoothOnRect r₀ L f₂) :
    LocallySmoothOnRect r₀ L (fun p => f₁ p + f₂ p) := by
  intro p₀ hp₀
  obtain ⟨W₁, hW₁, hp₁, g₁, hg₁, heq₁⟩ := h₁ p₀ hp₀
  obtain ⟨W₂, hW₂, hp₂, g₂, hg₂, heq₂⟩ := h₂ p₀ hp₀
  refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hp₁, hp₂⟩, fun p => g₁ p + g₂ p,
    (hg₁.mono inter_subset_left).add (hg₂.mono inter_subset_right), fun p hp => ?_⟩
  simp only [heq₁ ⟨hp.1, hp.2.1⟩, heq₂ ⟨hp.1, hp.2.2⟩]

private lemma LocallySmoothOnRect.sub {r₀ L : ℝ} {f₁ f₂ : Plane → ℝ}
    (h₁ : LocallySmoothOnRect r₀ L f₁) (h₂ : LocallySmoothOnRect r₀ L f₂) :
    LocallySmoothOnRect r₀ L (fun p => f₁ p - f₂ p) := by
  intro p₀ hp₀
  obtain ⟨W₁, hW₁, hp₁, g₁, hg₁, heq₁⟩ := h₁ p₀ hp₀
  obtain ⟨W₂, hW₂, hp₂, g₂, hg₂, heq₂⟩ := h₂ p₀ hp₀
  refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hp₁, hp₂⟩, fun p => g₁ p - g₂ p,
    (hg₁.mono inter_subset_left).sub (hg₂.mono inter_subset_right), fun p hp => ?_⟩
  simp only [heq₁ ⟨hp.1, hp.2.1⟩, heq₂ ⟨hp.1, hp.2.2⟩]

private lemma LocallySmoothOnRect.mul {r₀ L : ℝ} {f₁ f₂ : Plane → ℝ}
    (h₁ : LocallySmoothOnRect r₀ L f₁) (h₂ : LocallySmoothOnRect r₀ L f₂) :
    LocallySmoothOnRect r₀ L (fun p => f₁ p * f₂ p) := by
  intro p₀ hp₀
  obtain ⟨W₁, hW₁, hp₁, g₁, hg₁, heq₁⟩ := h₁ p₀ hp₀
  obtain ⟨W₂, hW₂, hp₂, g₂, hg₂, heq₂⟩ := h₂ p₀ hp₀
  refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hp₁, hp₂⟩, fun p => g₁ p * g₂ p,
    (hg₁.mono inter_subset_left).mul (hg₂.mono inter_subset_right), fun p hp => ?_⟩
  simp only [heq₁ ⟨hp.1, hp.2.1⟩, heq₂ ⟨hp.1, hp.2.2⟩]

private lemma LocallySmoothOnRect.div {r₀ L : ℝ} {f₁ f₂ : Plane → ℝ}
    (h₁ : LocallySmoothOnRect r₀ L f₁) (h₂ : LocallySmoothOnRect r₀ L f₂)
    (hne : ∀ p ∈ Icc 0 r₀ ×ˢ Icc 0 L, f₂ p ≠ 0) :
    LocallySmoothOnRect r₀ L (fun p => f₁ p / f₂ p) := by
  intro p₀ hp₀
  obtain ⟨W₁, hW₁, hp₁, g₁, hg₁, heq₁⟩ := h₁ p₀ hp₀
  obtain ⟨W₂, hW₂, hp₂, g₂, hg₂, heq₂⟩ := h₂ p₀ hp₀
  have hg₂_ne : g₂ p₀ ≠ 0 := by rw [← heq₂ ⟨hp₀, hp₂⟩]; exact hne p₀ hp₀
  let W₃ : Set Plane := (W₁ ∩ W₂) ∩ g₂ ⁻¹' ({0}ᶜ)
  have hW₃_open : IsOpen W₃ :=
    (hg₂.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (hW₁.inter hW₂) isClosed_singleton.isOpen_compl
  refine ⟨W₃, hW₃_open, ⟨⟨hp₁, hp₂⟩, hg₂_ne⟩, fun p => g₁ p / g₂ p,
    (hg₁.mono (inter_subset_left.trans inter_subset_left)).div
      (hg₂.mono (inter_subset_left.trans inter_subset_right)) (fun p hp => hp.2),
    fun p hp => ?_⟩
  simp only [heq₁ ⟨hp.1, hp.2.1.1⟩, heq₂ ⟨hp.1, hp.2.1.2⟩]

private def rectDerivR (r₀ : ℝ) (f : Plane → ℝ) (p : Plane) : ℝ :=
  derivWithin (fun u => f (u, p.2)) (Icc 0 r₀) p.1

private def rectDerivS (L : ℝ) (f : Plane → ℝ) (p : Plane) : ℝ :=
  derivWithin (fun t => f (p.1, t)) (Icc 0 L) p.2

private lemma hasDerivAt_fst_eq_partialP0 {g : Plane → ℝ} {W : Set Plane} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) {p : Plane} (hp : p ∈ W) :
    HasDerivAt (fun u => g (u, p.2)) (WeylMap.partialP 0 g p) p.1 := by
  have hfd : HasFDerivAt g (fderiv ℝ g p) p :=
    ((hg.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hpair : HasDerivAt (fun u : ℝ => (u, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hfd.comp_hasDerivAt p.1 hpair

private lemma hasDerivAt_snd_eq_partialP1 {g : Plane → ℝ} {W : Set Plane} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) {p : Plane} (hp : p ∈ W) :
    HasDerivAt (fun t => g (p.1, t)) (WeylMap.partialP 1 g p) p.2 := by
  have hfd : HasFDerivAt g (fderiv ℝ g p) p :=
    ((hg.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hpair : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact hfd.comp_hasDerivAt p.2 hpair

private lemma LocallySmoothOnRect.hasDerivWithinAt_r {r₀ L : ℝ} (hr₀ : 0 < r₀)
    {f : Plane → ℝ} (hf : LocallySmoothOnRect r₀ L f) :
    (∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 L,
      HasDerivWithinAt (fun u => f (u, s)) (rectDerivR r₀ f (r, s)) (Icc 0 r₀) r) ∧
    LocallySmoothOnRect r₀ L (rectDerivR r₀ f) := by
  have hloc : ∀ p₀ ∈ Icc 0 r₀ ×ˢ Icc 0 L,
      ∃ W : Set Plane, IsOpen W ∧ p₀ ∈ W ∧
        ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g W ∧
          EqOn f g ((Icc 0 r₀ ×ˢ Icc 0 L) ∩ W) ∧
          (∀ p ∈ (Icc 0 r₀ ×ˢ Icc 0 L) ∩ W,
            HasDerivWithinAt (fun u => f (u, p.2)) (WeylMap.partialP 0 g p) (Icc 0 r₀) p.1 ∧
            rectDerivR r₀ f p = WeylMap.partialP 0 g p) := by
    intro p₀ hp₀
    obtain ⟨W, hW_open, hp₀_W, g, hg_sm, hfg⟩ := hf p₀ hp₀
    refine ⟨W, hW_open, hp₀_W, g, hg_sm, hfg, fun p hp => ?_⟩
    have hg_d : HasDerivWithinAt (fun u => g (u, p.2)) (WeylMap.partialP 0 g p) (Icc 0 r₀) p.1 :=
      (hasDerivAt_fst_eq_partialP0 hW_open hg_sm hp.2).hasDerivWithinAt
    have hev : (fun u => f (u, p.2)) =ᶠ[𝓝[Icc 0 r₀] p.1] fun u => g (u, p.2) := by
      have hpre : {u : ℝ | (u, p.2) ∈ W} ∈ 𝓝 p.1 :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hW_open.mem_nhds hp.2)
      filter_upwards [nhdsWithin_le_nhds hpre, self_mem_nhdsWithin] with u huW huI
      exact hfg ⟨⟨huI, hp.1.2⟩, huW⟩
    have hf_d : HasDerivWithinAt (fun u => f (u, p.2)) (WeylMap.partialP 0 g p) (Icc 0 r₀) p.1 :=
      hg_d.congr_of_eventuallyEq hev (hfg hp)
    exact ⟨hf_d, hf_d.derivWithin (uniqueDiffOn_Icc hr₀ p.1 hp.1.1)⟩
  constructor
  · intro r hr s hs
    obtain ⟨W, _, hpW, g, _, _, hstep⟩ := hloc (r, s) ⟨hr, hs⟩
    obtain ⟨hd, heq⟩ := hstep (r, s) ⟨⟨hr, hs⟩, hpW⟩
    rwa [heq]
  · intro p₀ hp₀
    obtain ⟨W, hW_open, hp₀_W, g, hg_sm, _, hstep⟩ := hloc p₀ hp₀
    have hg0_sm : ContDiffOn ℝ ∞ (WeylMap.partialP 0 g) W := fun p hp =>
      (((hg_sm.contDiffAt (hW_open.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).contDiffWithinAt
    exact ⟨W, hW_open, hp₀_W, WeylMap.partialP 0 g, hg0_sm, fun p hp => (hstep p hp).2⟩

private lemma LocallySmoothOnRect.hasDerivWithinAt_s {r₀ L : ℝ} (hL : 0 < L)
    {f : Plane → ℝ} (hf : LocallySmoothOnRect r₀ L f) :
    (∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 L,
      HasDerivWithinAt (fun t => f (r, t)) (rectDerivS L f (r, s)) (Icc 0 L) s) ∧
    LocallySmoothOnRect r₀ L (rectDerivS L f) := by
  have hloc : ∀ p₀ ∈ Icc 0 r₀ ×ˢ Icc 0 L,
      ∃ W : Set Plane, IsOpen W ∧ p₀ ∈ W ∧
        ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g W ∧
          EqOn f g ((Icc 0 r₀ ×ˢ Icc 0 L) ∩ W) ∧
          (∀ p ∈ (Icc 0 r₀ ×ˢ Icc 0 L) ∩ W,
            HasDerivWithinAt (fun t => f (p.1, t)) (WeylMap.partialP 1 g p) (Icc 0 L) p.2 ∧
            rectDerivS L f p = WeylMap.partialP 1 g p) := by
    intro p₀ hp₀
    obtain ⟨W, hW_open, hp₀_W, g, hg_sm, hfg⟩ := hf p₀ hp₀
    refine ⟨W, hW_open, hp₀_W, g, hg_sm, hfg, fun p hp => ?_⟩
    have hg_d : HasDerivWithinAt (fun t => g (p.1, t)) (WeylMap.partialP 1 g p) (Icc 0 L) p.2 :=
      (hasDerivAt_snd_eq_partialP1 hW_open hg_sm hp.2).hasDerivWithinAt
    have hev : (fun t => f (p.1, t)) =ᶠ[𝓝[Icc 0 L] p.2] fun t => g (p.1, t) := by
      have hpre : {t : ℝ | (p.1, t) ∈ W} ∈ 𝓝 p.2 :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hW_open.mem_nhds hp.2)
      filter_upwards [nhdsWithin_le_nhds hpre, self_mem_nhdsWithin] with t htW htI
      exact hfg ⟨⟨hp.1.1, htI⟩, htW⟩
    have hf_d : HasDerivWithinAt (fun t => f (p.1, t)) (WeylMap.partialP 1 g p) (Icc 0 L) p.2 :=
      hg_d.congr_of_eventuallyEq hev (hfg hp)
    exact ⟨hf_d, hf_d.derivWithin (uniqueDiffOn_Icc hL p.2 hp.1.2)⟩
  constructor
  · intro r hr s hs
    obtain ⟨W, _, hpW, g, _, _, hstep⟩ := hloc (r, s) ⟨hr, hs⟩
    obtain ⟨hd, heq⟩ := hstep (r, s) ⟨⟨hr, hs⟩, hpW⟩
    rwa [heq]
  · intro p₀ hp₀
    obtain ⟨W, hW_open, hp₀_W, g, hg_sm, _, hstep⟩ := hloc p₀ hp₀
    have hg1_sm : ContDiffOn ℝ ∞ (WeylMap.partialP 1 g) W := fun p hp =>
      (((hg_sm.contDiffAt (hW_open.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).contDiffWithinAt
    exact ⟨W, hW_open, hp₀_W, WeylMap.partialP 1 g, hg1_sm, fun p hp => (hstep p hp).2⟩

/-! ## 2. Smoothness of `gn.Γ`, `gn.D`, `gn.orbitEta`, and `Y` on `[0, r₀] × [0, L]` -/

/-- `gn.Γ s = exp(-∫₀ˢ gn.hs 0 u du)` is `C^∞` on `(-hm.ε, hm.L_H + hm.ε)` with exact derivative
`Γ'(s) = -gn.hs 0 s * Γ(s)`. -/
private theorem degCollar_Γ_smooth {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm) :
    ContDiffOn ℝ ∞ dc.gn.Γ (Ioo (-hm.ε) (hm.L_H + hm.ε)) ∧
    ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε), HasDerivAt dc.gn.Γ (-dc.gn.hs 0 s * dc.gn.Γ s) s := by
  let I : Set ℝ := Ioo (-hm.ε) (hm.L_H + hm.ε)
  have hI_open : IsOpen I := isOpen_Ioo
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith [hm.ε_pos], by linarith [hm.L_H_pos, hm.ε_pos]⟩
  have hhs0_sm : ContDiffOn ℝ ∞ (fun s => dc.gn.hs 0 s) I :=
    dc.hs_smooth.comp ((contDiffOn_const (c := (0 : ℝ))).prodMk contDiffOn_id)
      (fun s hs => ⟨⟨by linarith [dc.ε_l_pos], by linarith [dc.gn.l₀_pos, dc.ε_l_pos]⟩, hs⟩)
  have hint_deriv : ∀ s ∈ I, HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, dc.gn.hs 0 u) (dc.gn.hs 0 s) s := by
    intro s hs
    have hIcc_sub : uIcc 0 s ⊆ I := fun x hx => by
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le h0I.1 h1, lt_of_le_of_lt h2 hs.2⟩
      · exact ⟨lt_of_lt_of_le hs.1 h1, lt_of_le_of_lt h2 h0I.2⟩
    have hint : IntervalIntegrable (fun u => dc.gn.hs 0 u) volume 0 s :=
      (hhs0_sm.continuousOn.mono hIcc_sub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      ⟨I, hI_open.mem_nhds hs, hhs0_sm.continuousOn.aestronglyMeasurable measurableSet_Ioo⟩
      (hhs0_sm.continuousOn.continuousAt (hI_open.mem_nhds hs))
  have hint_sm : ContDiffOn ℝ ∞ (fun s => ∫ u in (0 : ℝ)..s, dc.gn.hs 0 u) I := by
    intro s₀ hs₀
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hI_open s₀ hs₀
    let U : Set Plane := Ioo (s₀ - δ / 2) (s₀ + δ / 2) ×ˢ univ
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
    let φ : ℝ × Plane → ℝ := fun q => s₀ + q.1 * (q.2.1 - s₀)
    have hφ_sm : ContDiff ℝ ∞ φ :=
      contDiff_const.add (contDiff_fst.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const))
    have hφ_maps : MapsTo φ (Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ U) I := by
      rintro ⟨t, s, _⟩ ⟨ht, hs, _⟩
      apply hδ_ball
      rw [Metric.mem_ball, Real.dist_eq]
      change |s₀ + t * (s - s₀) - s₀| < δ
      rw [add_sub_cancel_left, abs_mul]
      have ht_abs : |t| < 3 / 2 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
      have hs_abs : |s - s₀| < δ / 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      calc |t| * |s - s₀| ≤ (3 / 2) * (δ / 2) :=
            mul_le_mul ht_abs.le hs_abs.le (abs_nonneg _) (by norm_num)
        _ < δ := by linarith
    have hparam_sm : ContDiffOn ℝ ∞ (fun w : Plane => ∫ t in (0 : ℝ)..1, dc.gn.hs 0 (s₀ + t * (w.1 - s₀))) U :=
      contDiffOn_paramIntegral hU_open (hhs0_sm.comp hφ_sm.contDiffOn hφ_maps)
    have h1d_sm : ContDiffOn ℝ ∞
        (fun s : ℝ => (∫ u in (0 : ℝ)..s₀, dc.gn.hs 0 u) +
          (s - s₀) * ∫ t in (0 : ℝ)..1, dc.gn.hs 0 (s₀ + t * (s - s₀)))
        (Ioo (s₀ - δ / 2) (s₀ + δ / 2)) :=
      contDiffOn_const.add ((contDiffOn_id.sub contDiffOn_const).mul
        (hparam_sm.comp (contDiffOn_id.prodMk (contDiffOn_const (c := (0 : ℝ))))
          (fun s hs => ⟨hs, trivial⟩)))
    have hev : (fun s => ∫ u in (0 : ℝ)..s, dc.gn.hs 0 u) =ᶠ[𝓝 s₀]
        fun s => (∫ u in (0 : ℝ)..s₀, dc.gn.hs 0 u) +
          (s - s₀) * ∫ t in (0 : ℝ)..1, dc.gn.hs 0 (s₀ + t * (s - s₀)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show s₀ ∈ Ioo (s₀ - δ / 2) (s₀ + δ / 2) by
        exact ⟨by linarith, by linarith⟩)] with s hs
      have hsI : s ∈ I := hδ_ball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hsub1 : uIcc 0 s₀ ⊆ I := fun x hx => by
        rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le h0I.1 h1, lt_of_le_of_lt h2 hs₀.2⟩
        · exact ⟨lt_of_lt_of_le hs₀.1 h1, lt_of_le_of_lt h2 h0I.2⟩
      have hsub2 : uIcc s₀ s ⊆ I := fun x hx => by
        rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hs₀.1 h1, lt_of_le_of_lt h2 hsI.2⟩
        · exact ⟨lt_of_lt_of_le hsI.1 h1, lt_of_le_of_lt h2 hs₀.2⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hhs0_sm.continuousOn.mono hsub1).intervalIntegrable (μ := volume))
        ((hhs0_sm.continuousOn.mono hsub2).intervalIntegrable (μ := volume))
      rw [← hadd]
      congr 1
      by_cases hss : s - s₀ = 0
      · have heq : s = s₀ := sub_eq_zero.mp hss; subst heq; simp
      · have hcomp := intervalIntegral.integral_comp_mul_right
          (fun y => dc.gn.hs 0 (s₀ + y)) hss (a := (0 : ℝ)) (b := 1)
        simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
        have hshift := intervalIntegral.integral_comp_add_left
          (fun u => dc.gn.hs 0 u) s₀ (a := (0 : ℝ)) (b := s - s₀)
        simp only [add_zero, add_sub_cancel] at hshift
        rw [hshift] at hcomp
        rw [hcomp]; field_simp [hss]
    exact ((h1d_sm.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).congr_of_eventuallyEq
      hev).contDiffWithinAt
  refine ⟨Real.contDiff_exp.comp_contDiffOn hint_sm.neg, fun s hs => ?_⟩
  have h1 := (hint_deriv s hs).neg.exp
  have hmul : Real.exp (-(∫ u in (0 : ℝ)..s, dc.gn.hs 0 u)) * -dc.gn.hs 0 s =
      -dc.gn.hs 0 s * dc.gn.Γ s := by
    unfold SmoothGaussianNullCollar.Γ; ring
  rw [← hmul]
  exact h1

/-- Smoothness of `gn.f 0 0 ≠ 0` and `gn.f 0 L ≠ 0` from simple-zero pole regularity of
`√(det f(0, s))` and vanishing first derivative `f'(0, 0) = f'(0, L) = 0`. -/
private lemma degCollar_f_nonzero_poles {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm) :
    dc.gn.f 0 0 ≠ 0 ∧ dc.gn.f 0 hm.L_H ≠ 0 := by
  have hL_eq : dc.gn.L = hm.L_H := dc.gn_L
  constructor
  · intro h0
    have hij0 : ∀ i j : Fin 2, dc.gn.f 0 0 i j = 0 := fun i j => by rw [h0]; rfl
    have hslope : ∀ i j : Fin 2,
        Tendsto (fun t => dc.gn.f 0 t i j / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro i j
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp
        (dc.gn.f0_deriv i j 0 ⟨le_rfl, dc.gn.L_pos.le⟩)
      rw [dc.gn.f0'_left i j] at hd
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 dc.gn.L \ {0}] 0 :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsGT dc.gn.L_pos] with t ht
          exact ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩))
      refine (hd.mono_left hle).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      simp [slope_def_field, hij0 i j]
    have hdet_zero : Tendsto (fun t => (dc.gn.f 0 t).det / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcomb := ((hslope 0 0).mul (hslope 1 1)).sub ((hslope 0 1).mul (hslope 1 0))
      simp only [mul_zero, sub_self] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [Matrix.det_fin_two]; field_simp [ht.ne']
    have hsq_pos : Tendsto (fun t => (dc.gn.f 0 t).det / t ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (dc.gn.sqrtDetf0' 0 ^ 2)) := by
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp
        (dc.gn.sqrtDetf0_deriv 0 ⟨le_rfl, dc.gn.L_pos.le⟩)
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 dc.gn.L \ {0}] 0 :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsGT dc.gn.L_pos] with t ht
          exact ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩))
      have hsq := ((hd.mono_left hle).pow 2)
      refine hsq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT dc.gn.L_pos] with t ht
      have hdet0 : (dc.gn.f 0 0).det = 0 := dc.gn.detf_axis_left 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩
      have hdetp : 0 ≤ (dc.gn.f 0 t).det := (dc.gn.detf_pos_open 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩ t ht).le
      simp only [slope_def_field, hdet0, Real.sqrt_zero, sub_zero, div_pow, Real.sq_sqrt hdetp]
    have heq := tendsto_nhds_unique hdet_zero hsq_pos
    nlinarith [dc.gn.sqrtDetf0'_left_pos]
  · intro h0
    rw [← hL_eq] at h0
    have hij0 : ∀ i j : Fin 2, dc.gn.f 0 dc.gn.L i j = 0 := fun i j => by rw [h0]; rfl
    have hslope : ∀ i j : Fin 2,
        Tendsto (fun t => dc.gn.f 0 t i j / (t - dc.gn.L)) (𝓝[<] dc.gn.L) (𝓝 0) := by
      intro i j
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp
        (dc.gn.f0_deriv i j dc.gn.L ⟨dc.gn.L_pos.le, le_rfl⟩)
      rw [dc.gn.f0'_right i j] at hd
      have hle : 𝓝[<] dc.gn.L ≤ 𝓝[Icc 0 dc.gn.L \ {dc.gn.L}] dc.gn.L :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsLT dc.gn.L_pos] with t ht
          exact ⟨Ioo_subset_Icc_self ht, ht.2.ne⟩))
      refine (hd.mono_left hle).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : t < dc.gn.L)
      simp [slope_def_field, hij0 i j]
    have hdet_zero : Tendsto (fun t => (dc.gn.f 0 t).det / (t - dc.gn.L) ^ 2)
        (𝓝[<] dc.gn.L) (𝓝 0) := by
      have hcomb := ((hslope 0 0).mul (hslope 1 1)).sub ((hslope 0 1).mul (hslope 1 0))
      simp only [mul_zero, sub_self] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < dc.gn.L)
      have hne : t - dc.gn.L ≠ 0 := sub_ne_zero.mpr ht.ne
      rw [Matrix.det_fin_two]; field_simp [hne]
    have hsq_pos : Tendsto (fun t => (dc.gn.f 0 t).det / (t - dc.gn.L) ^ 2)
        (𝓝[<] dc.gn.L) (𝓝 (dc.gn.sqrtDetf0' dc.gn.L ^ 2)) := by
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp
        (dc.gn.sqrtDetf0_deriv dc.gn.L ⟨dc.gn.L_pos.le, le_rfl⟩)
      have hle : 𝓝[<] dc.gn.L ≤ 𝓝[Icc 0 dc.gn.L \ {dc.gn.L}] dc.gn.L :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsLT dc.gn.L_pos] with t ht
          exact ⟨Ioo_subset_Icc_self ht, ht.2.ne⟩))
      have hsq := ((hd.mono_left hle).pow 2)
      refine hsq.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT dc.gn.L_pos] with t ht
      have hdetL : (dc.gn.f 0 dc.gn.L).det = 0 := dc.gn.detf_axis_right 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩
      have hdetp : 0 ≤ (dc.gn.f 0 t).det := (dc.gn.detf_pos_open 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩ t ht).le
      simp only [slope_def_field, hdetL, Real.sqrt_zero, sub_zero, div_pow, Real.sq_sqrt hdetp]
    have heq := tendsto_nhds_unique hdet_zero hsq_pos
    nlinarith [dc.gn.sqrtDetf0'_right_neg]

/-- Left-pole Hadamard factorization `det f(l, s) - det f(l, 0) = s² * g_L(s, l)` with `g_L(0, 0) > 0`. -/
private lemma degCollar_detf_hadamard_left {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ_εl : δ₀ ≤ dc.ε_l) (hδ_l0 : δ₀ ≤ dc.gn.l₀)
    (hδ_ε : δ₀ ≤ hm.ε) (hδ_L : δ₀ ≤ dc.gn.L / 2) :
    ∃ g_L : Plane → ℝ,
      ContDiffOn ℝ ∞ g_L (Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4)) ∧
      (∀ q ∈ Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4),
        (dc.gn.f q.2 q.1).det - (dc.gn.f q.2 0).det = q.1 ^ 2 * g_L q) ∧
      0 < g_L (0, 0) := by
  have hL_eq : dc.gn.L = hm.L_H := dc.gn_L
  have hL_pos : 0 < dc.gn.L := dc.gn.L_pos
  let R_ls : Set Plane := Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l) ×ˢ Ioo (-hm.ε) (dc.gn.L + hm.ε)
  have hf_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p : Plane => dc.gn.f p.1 p.2 i j) R_ls := fun i j => by
    simpa [R_ls, hL_eq] using dc.f_smooth i j
  let detf : Plane → ℝ := fun p =>
    dc.gn.f p.1 p.2 0 0 * dc.gn.f p.1 p.2 1 1 - dc.gn.f p.1 p.2 0 1 * dc.gn.f p.1 p.2 1 0
  have hdetf_eq : ∀ l s, detf (l, s) = (dc.gn.f l s).det := fun l s => (Matrix.det_fin_two _).symm
  have hdetf_sm : ContDiffOn ℝ ∞ detf R_ls :=
    ((hf_sm 0 0).mul (hf_sm 1 1)).sub ((hf_sm 0 1).mul (hf_sm 1 0))
  let W_L : Set Plane := Ioo (-δ₀) δ₀ ×ˢ Ioo (0 - δ₀) (0 + δ₀)
  have hWL_open : IsOpen W_L := isOpen_Ioo.prod isOpen_Ioo
  let H_L : Plane → ℝ := fun q => detf (q.2, q.1) - detf (q.2, 0)
  have hHL_sm : ContDiffOn ℝ ∞ H_L W_L := by
    have hm1 : MapsTo (fun q : Plane => (q.2, q.1)) W_L R_ls := by
      rintro ⟨s, l⟩ ⟨hs, hl⟩
      exact ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    have hm2 : MapsTo (fun q : Plane => (q.2, (0 : ℝ))) W_L R_ls := by
      rintro ⟨s, l⟩ ⟨_, hl⟩
      exact ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, ⟨by linarith [hm.ε_pos], by linarith [hL_pos, hm.ε_pos]⟩⟩
    exact (hdetf_sm.comp (contDiffOn_snd.prodMk contDiffOn_fst) hm1).sub
      (hdetf_sm.comp (contDiffOn_snd.prodMk contDiffOn_const) hm2)
  have hHL_0 : ∀ l ∈ Ioo (0 - δ₀) (0 + δ₀), H_L (0, l) = 0 := fun l _ => sub_self _
  have hHL_d0 : ∀ l ∈ Ioo (0 - δ₀) (0 + δ₀), WeylMap.partialP 0 H_L (0, l) = 0 := by
    intro l hl
    have hl_in : l ∈ Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l) := ⟨by linarith [hl.1], by linarith [hl.2]⟩
    have hmem : ((0 : ℝ), l) ∈ W_L := ⟨⟨by linarith, by linarith⟩, hl⟩
    have hd : HasDerivAt (fun u => H_L (u, l)) (WeylMap.partialP 0 H_L (0, l)) 0 :=
      hasDerivAt_fst_eq_partialP0 (g := H_L) hWL_open hHL_sm hmem
    have hev : (fun s => H_L (-s, l)) =ᶠ[𝓝 (0 : ℝ)] fun s => H_L (s, l) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-hm.ε) hm.ε from
        ⟨by linarith [hm.ε_pos], hm.ε_pos⟩)] with s hs
      have hpar := (dc.gn_parity_left l hl_in s (abs_lt.mpr hs)).2.2.2.2.2
      simp only [H_L, detf, hpar]
    have hd_neg : HasDerivAt (fun s => H_L (-s, l)) (-WeylMap.partialP 0 H_L (0, l)) 0 := by
      have hd0 : HasDerivAt (fun u => H_L (u, l)) (WeylMap.partialP 0 H_L (0, l)) (-(0 : ℝ)) := by
        simpa using hd
      have h := hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simp only [mul_neg_one] at h
      exact h
    have heq := (hd_neg.congr_of_eventuallyEq hev.symm).unique hd
    linarith
  obtain ⟨g_L, hgL_sm, hgL_eq⟩ := hadamard_div_fst_sq_smooth hδ₀_pos hHL_sm hHL_0 hHL_d0
  have hgL_eq' : ∀ q ∈ Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4),
      (dc.gn.f q.2 q.1).det - (dc.gn.f q.2 0).det = q.1 ^ 2 * g_L q := fun q hq => by
    rw [← hdetf_eq, ← hdetf_eq]; exact hgL_eq q hq
  have hgL_00_pos : 0 < g_L (0, 0) := by
    have hgL_cont : ContinuousAt (fun s => g_L (s, 0)) 0 := by
      have h1 := (hgL_sm.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show ((0 : ℝ), (0 : ℝ)) ∈ Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4) from
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))).continuousAt
      exact ContinuousAt.comp (f := fun s : ℝ => (s, (0 : ℝ))) h1
        (continuous_id.prodMk continuous_const).continuousAt
    have ht1 : Tendsto (fun s => (dc.gn.f 0 s).det / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (g_L (0, 0))) := by
      refine (hgL_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ₀ / 4 by linarith)] with s hs
      have hmem : (s, (0 : ℝ)) ∈ Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4) :=
        ⟨⟨by linarith [hs.1], hs.2⟩, ⟨by linarith, by linarith⟩⟩
      have hEq := hgL_eq' (s, 0) hmem
      have hdet0 : (dc.gn.f 0 0).det = 0 := dc.gn.detf_axis_left 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩
      simp only [hdet0, sub_zero] at hEq
      rw [hEq]; field_simp [hs.1.ne']
    have ht2 : Tendsto (fun s => (dc.gn.f 0 s).det / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (dc.gn.sqrtDetf0' 0 ^ 2)) := by
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp
        (dc.gn.sqrtDetf0_deriv 0 ⟨le_rfl, hL_pos.le⟩)
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 dc.gn.L \ {0}] 0 :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsGT hL_pos] with t ht
          exact ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩))
      refine ((hd.mono_left hle).pow 2).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hL_pos] with t ht
      have hdet0 : (dc.gn.f 0 0).det = 0 := dc.gn.detf_axis_left 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩
      have hdetp : 0 ≤ (dc.gn.f 0 t).det := (dc.gn.detf_pos_open 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩ t ht).le
      simp only [slope_def_field, hdet0, Real.sqrt_zero, sub_zero, div_pow, Real.sq_sqrt hdetp]
    rw [tendsto_nhds_unique ht1 ht2]
    exact sq_pos_of_pos dc.gn.sqrtDetf0'_left_pos
  exact ⟨g_L, hgL_sm, hgL_eq', hgL_00_pos⟩

/-- Right-pole Hadamard factorization `det f(l, L - t) - det f(l, L) = t² * g_R(t, l)` with `g_R(0, 0) > 0`. -/
private lemma degCollar_detf_hadamard_right {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ_εl : δ₀ ≤ dc.ε_l) (hδ_l0 : δ₀ ≤ dc.gn.l₀)
    (hδ_ε : δ₀ ≤ hm.ε) (hδ_L : δ₀ ≤ dc.gn.L / 2) :
    ∃ g_R : Plane → ℝ,
      ContDiffOn ℝ ∞ g_R (Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4)) ∧
      (∀ q ∈ Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4),
        (dc.gn.f q.2 (dc.gn.L - q.1)).det - (dc.gn.f q.2 dc.gn.L).det = q.1 ^ 2 * g_R q) ∧
      0 < g_R (0, 0) := by
  have hL_eq : dc.gn.L = hm.L_H := dc.gn_L
  have hL_pos : 0 < dc.gn.L := dc.gn.L_pos
  let R_ls : Set Plane := Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l) ×ˢ Ioo (-hm.ε) (dc.gn.L + hm.ε)
  have hf_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p : Plane => dc.gn.f p.1 p.2 i j) R_ls := fun i j => by
    simpa [R_ls, hL_eq] using dc.f_smooth i j
  let detf : Plane → ℝ := fun p =>
    dc.gn.f p.1 p.2 0 0 * dc.gn.f p.1 p.2 1 1 - dc.gn.f p.1 p.2 0 1 * dc.gn.f p.1 p.2 1 0
  have hdetf_eq : ∀ l s, detf (l, s) = (dc.gn.f l s).det := fun l s => (Matrix.det_fin_two _).symm
  have hdetf_sm : ContDiffOn ℝ ∞ detf R_ls :=
    ((hf_sm 0 0).mul (hf_sm 1 1)).sub ((hf_sm 0 1).mul (hf_sm 1 0))
  let W_R : Set Plane := Ioo (-δ₀) δ₀ ×ˢ Ioo (0 - δ₀) (0 + δ₀)
  have hWR_open : IsOpen W_R := isOpen_Ioo.prod isOpen_Ioo
  let H_R : Plane → ℝ := fun q => detf (q.2, dc.gn.L - q.1) - detf (q.2, dc.gn.L)
  have hHR_sm : ContDiffOn ℝ ∞ H_R W_R := by
    have hm1 : MapsTo (fun q : Plane => (q.2, dc.gn.L - q.1)) W_R R_ls := by
      rintro ⟨t, l⟩ ⟨ht, hl⟩
      exact ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    have hm2 : MapsTo (fun q : Plane => (q.2, dc.gn.L)) W_R R_ls := by
      rintro ⟨t, l⟩ ⟨_, hl⟩
      exact ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, ⟨by linarith [hL_pos, hm.ε_pos], by linarith [hm.ε_pos]⟩⟩
    exact (hdetf_sm.comp (contDiffOn_snd.prodMk (contDiffOn_const.sub contDiffOn_fst)) hm1).sub
      (hdetf_sm.comp (contDiffOn_snd.prodMk contDiffOn_const) hm2)
  have hHR_0 : ∀ l ∈ Ioo (0 - δ₀) (0 + δ₀), H_R (0, l) = 0 := fun l _ => by
    simp only [H_R, sub_zero, sub_self]
  have hHR_d0 : ∀ l ∈ Ioo (0 - δ₀) (0 + δ₀), WeylMap.partialP 0 H_R (0, l) = 0 := by
    intro l hl
    have hl_in : l ∈ Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l) := ⟨by linarith [hl.1], by linarith [hl.2]⟩
    have hmem : ((0 : ℝ), l) ∈ W_R := ⟨⟨by linarith, by linarith⟩, hl⟩
    have hd : HasDerivAt (fun u => H_R (u, l)) (WeylMap.partialP 0 H_R (0, l)) 0 :=
      hasDerivAt_fst_eq_partialP0 (g := H_R) hWR_open hHR_sm hmem
    have hev : (fun t => H_R (-t, l)) =ᶠ[𝓝 (0 : ℝ)] fun t => H_R (t, l) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-hm.ε) hm.ε from
        ⟨by linarith [hm.ε_pos], hm.ε_pos⟩)] with t ht
      have hpar := (dc.gn_parity_right l hl_in t (abs_lt.mpr ht)).2.2.2.2.2
      rw [← hL_eq] at hpar
      simp only [H_R, detf, sub_neg_eq_add, hpar]
    have hd_neg : HasDerivAt (fun t => H_R (-t, l)) (-WeylMap.partialP 0 H_R (0, l)) 0 := by
      have hd0 : HasDerivAt (fun u => H_R (u, l)) (WeylMap.partialP 0 H_R (0, l)) (-(0 : ℝ)) := by
        simpa using hd
      have h := hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simp only [mul_neg_one] at h
      exact h
    have heq := (hd_neg.congr_of_eventuallyEq hev.symm).unique hd
    linarith
  obtain ⟨g_R, hgR_sm, hgR_eq⟩ := hadamard_div_fst_sq_smooth hδ₀_pos hHR_sm hHR_0 hHR_d0
  have hgR_eq' : ∀ q ∈ Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4),
      (dc.gn.f q.2 (dc.gn.L - q.1)).det - (dc.gn.f q.2 dc.gn.L).det = q.1 ^ 2 * g_R q := fun q hq => by
    rw [← hdetf_eq, ← hdetf_eq]; exact hgR_eq q hq
  have hgR_00_pos : 0 < g_R (0, 0) := by
    have hgR_cont : ContinuousAt (fun t => g_R (t, 0)) 0 := by
      have h1 := (hgR_sm.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show ((0 : ℝ), (0 : ℝ)) ∈ Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4) from
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))).continuousAt
      exact ContinuousAt.comp (f := fun t : ℝ => (t, (0 : ℝ))) h1
        (continuous_id.prodMk continuous_const).continuousAt
    have ht1 : Tendsto (fun t => (dc.gn.f 0 (dc.gn.L - t)).det / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (g_R (0, 0))) := by
      refine (hgR_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ₀ / 4 by linarith)] with t ht
      have hmem : (t, (0 : ℝ)) ∈ Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4) :=
        ⟨⟨by linarith [ht.1], ht.2⟩, ⟨by linarith, by linarith⟩⟩
      have hEq := hgR_eq' (t, 0) hmem
      have hdetL : (dc.gn.f 0 dc.gn.L).det = 0 := dc.gn.detf_axis_right 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩
      simp only [hdetL, sub_zero] at hEq
      rw [hEq]; field_simp [ht.1.ne']
    have ht2 : Tendsto (fun t => (dc.gn.f 0 (dc.gn.L - t)).det / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (dc.gn.sqrtDetf0' dc.gn.L ^ 2)) := by
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp
        (dc.gn.sqrtDetf0_deriv dc.gn.L ⟨hL_pos.le, le_rfl⟩)
      have hlim : Tendsto (fun t : ℝ => dc.gn.L - t) (𝓝[>] (0 : ℝ)) (𝓝 dc.gn.L) := by
        have h0 : Tendsto (fun t : ℝ => dc.gn.L - t) (𝓝 (0 : ℝ)) (𝓝 (dc.gn.L - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hcomp : Tendsto (fun t : ℝ => dc.gn.L - t) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 dc.gn.L \ {dc.gn.L}] dc.gn.L) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
        filter_upwards [Ioo_mem_nhdsGT hL_pos] with t ht
        exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ne_of_lt (by linarith [ht.1])⟩
      refine ((hd.comp hcomp).pow 2).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hL_pos] with t ht
      have hdetL : (dc.gn.f 0 dc.gn.L).det = 0 := dc.gn.detf_axis_right 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩
      have hdetp : 0 ≤ (dc.gn.f 0 (dc.gn.L - t)).det :=
        (dc.gn.detf_pos_open 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩ (dc.gn.L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).le
      simp only [Function.comp_def, slope_def_field, hdetL, Real.sqrt_zero, sub_zero, sub_sub_cancel_left,
        div_pow, neg_sq, Real.sq_sqrt hdetp]
    rw [tendsto_nhds_unique ht1 ht2]
    exact sq_pos_of_neg dc.gn.sqrtDetf0'_right_neg
  exact ⟨g_R, hgR_sm, hgR_eq', hgR_00_pos⟩

/-- Three-patch local `C^∞` smoothness of `Y(r, s) = 2 Γ(s) √(D(Γ(s) r, s) det f(Γ(s) r, s))`,
`B(r, s) = √(β D)`, and `η(r, s) = gn.orbitEta r s` on a shrunk closed collar `[0, r₀] × [0, L]`. -/
private theorem degCollar_Y_B_eta_locallySmooth {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm) :
    ∃ r₀ > 0,
      (∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 dc.gn.L,
        dc.gn.Γ s * r ≤ dc.gn.l₀ ∧ 0 < dc.gn.D (dc.gn.Γ s * r) s) ∧
      LocallySmoothOnRect r₀ dc.gn.L (fun p =>
        2 * dc.gn.Γ p.2 * Real.sqrt (dc.gn.D (dc.gn.Γ p.2 * p.1) p.2 *
          (dc.gn.f (dc.gn.Γ p.2 * p.1) p.2).det)) ∧
      LocallySmoothOnRect r₀ dc.gn.L (fun p =>
        Real.sqrt (dc.gn.β (dc.gn.Γ p.2 * p.1) p.2 * dc.gn.D (dc.gn.Γ p.2 * p.1) p.2)) ∧
      LocallySmoothOnRect r₀ dc.gn.L (fun p => dc.gn.orbitEta p.1 p.2) := by
  let gn := dc.gn
  let L := gn.L
  have hL_eq : L = hm.L_H := dc.gn_L
  have hL_pos : 0 < L := gn.L_pos
  have hΓ_sm := (degCollar_Γ_smooth dc).1
  rw [← hL_eq] at hΓ_sm
  let R_ls : Set Plane := Ioo (-dc.ε_l) (gn.l₀ + dc.ε_l) ×ˢ Ioo (-hm.ε) (L + hm.ε)
  have hR_ls_open : IsOpen R_ls := isOpen_Ioo.prod isOpen_Ioo
  have hF_sm : ContDiffOn ℝ ∞ (fun p : Plane => gn.F p.1 p.2) R_ls := by
    simpa [R_ls, hL_eq] using dc.F_smooth
  have hhs_sm : ContDiffOn ℝ ∞ (fun p : Plane => gn.hs p.1 p.2) R_ls := by
    simpa [R_ls, hL_eq] using dc.hs_smooth
  have ha_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : Plane => gn.a p.1 p.2 i) R_ls := fun i => by
    simpa [R_ls, hL_eq] using dc.a_smooth i
  have hβ_sm : ContDiffOn ℝ ∞ (fun p : Plane => gn.β p.1 p.2) R_ls := by
    simpa [R_ls, hL_eq] using dc.β_smooth
  have hC_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : Plane => gn.C p.1 p.2 i) R_ls := fun i => by
    simpa [R_ls, hL_eq] using dc.C_smooth i
  have hf_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p : Plane => gn.f p.1 p.2 i j) R_ls := fun i j => by
    simpa [R_ls, hL_eq] using dc.f_smooth i j
  have hdetf_sm : ContDiffOn ℝ ∞ (fun p : Plane => (gn.f p.1 p.2).det) R_ls := by
    have h : (fun p : Plane => (gn.f p.1 p.2).det) =
        fun p => gn.f p.1 p.2 0 0 * gn.f p.1 p.2 1 1 - gn.f p.1 p.2 0 1 * gn.f p.1 p.2 1 0 := by
      funext p; exact Matrix.det_fin_two _
    rw [h]; exact ((hf_sm 0 0).mul (hf_sm 1 1)).sub ((hf_sm 0 1).mul (hf_sm 1 0))
  have hD_sm : ContDiffOn ℝ ∞ (fun p : Plane => gn.D p.1 p.2) R_ls := by
    unfold SmoothGaussianNullCollar.D
    exact (((ha_sm 0).mul (((hf_sm 0 0).mul (ha_sm 0)).add ((hf_sm 0 1).mul (ha_sm 1)))).add
      ((ha_sm 1).mul (((hf_sm 1 0).mul (ha_sm 0)).add ((hf_sm 1 1).mul (ha_sm 1))))).sub hF_sm
  let δ₀ : ℝ := min dc.ε_l (min gn.l₀ (min hm.ε (L / 2)))
  have hδ₀_pos : 0 < δ₀ := lt_min dc.ε_l_pos (lt_min gn.l₀_pos (lt_min hm.ε_pos (half_pos hL_pos)))
  have hδ_εl : δ₀ ≤ dc.ε_l := min_le_left _ _
  have hδ_l0 : δ₀ ≤ dc.gn.l₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_ε : δ₀ ≤ hm.ε := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_L : δ₀ ≤ dc.gn.L / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨g_L, hgL_sm, hgL_eq, hgL_00_pos⟩ :=
    degCollar_detf_hadamard_left dc hδ₀_pos hδ_εl hδ_l0 hδ_ε hδ_L
  obtain ⟨g_R, hgR_sm, hgR_eq, hgR_00_pos⟩ :=
    degCollar_detf_hadamard_right dc hδ₀_pos hδ_εl hδ_l0 hδ_ε hδ_L
  -- Shrink neighborhoods around `(0, 0)` and `(0, L)` where `g_L > 0` and `g_R > 0`
  have hQ4_open : IsOpen (Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have h00_Q4 : ((0 : ℝ), (0 : ℝ)) ∈ Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨ρ_L, hρL_pos, hρL⟩ := Metric.eventually_nhds_iff.mp
    ((hgL_sm.contDiffAt (hQ4_open.mem_nhds h00_Q4)).continuousAt.eventually (Ioi_mem_nhds hgL_00_pos))
  obtain ⟨ρ_R, hρR_pos, hρR⟩ := Metric.eventually_nhds_iff.mp
    ((hgR_sm.contDiffAt (hQ4_open.mem_nhds h00_Q4)).continuousAt.eventually (Ioi_mem_nhds hgR_00_pos))
  let δ_p : ℝ := min (min (ρ_L / 2) (ρ_R / 2)) (min (δ₀ / 8) (L / 4))
  have hδp_pos : 0 < δ_p :=
    lt_min (lt_min (half_pos hρL_pos) (half_pos hρR_pos)) (lt_min (by linarith) (by linarith))
  -- Middle strip `s ∈ [δ_p / 2, L - δ_p / 2]`: compactness gives `l_M > 0` with `det f > 0`
  let K_mid : Set Plane := {(0 : ℝ)} ×ˢ Icc (δ_p / 2) (L - δ_p / 2)
  have hK_mid_sub : K_mid ⊆ R_ls ∩ (fun p : Plane => (gn.f p.1 p.2).det) ⁻¹' Ioi 0 := by
    rintro ⟨l, s⟩ ⟨rfl, hs⟩
    have hδp_L : δ_p ≤ L / 4 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨⟨⟨by linarith [dc.ε_l_pos], by linarith [gn.l₀_pos, dc.ε_l_pos]⟩,
      ⟨by linarith [hm.ε_pos, hs.1], by linarith [hm.ε_pos, hs.2]⟩⟩,
      gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hdet_pos_open : IsOpen (R_ls ∩ (fun p : Plane => (gn.f p.1 p.2).det) ⁻¹' Ioi 0) :=
    hdetf_sm.continuousOn.isOpen_inter_preimage hR_ls_open isOpen_Ioi
  obtain ⟨l_M, hlM_pos, hlM⟩ : ∃ l_M > 0,
      Ioo (-l_M) l_M ×ˢ Ioo (δ_p / 2) (L - δ_p / 2) ⊆
        R_ls ∩ (fun p : Plane => (gn.f p.1 p.2).det) ⁻¹' Ioi 0 := by
    have hcov : ∀ s ∈ Icc (δ_p / 2) (L - δ_p / 2), ∃ ε > 0,
        Ioo (-ε) ε ×ˢ Ioo (s - ε) (s + ε) ⊆ R_ls ∩ (fun p : Plane => (gn.f p.1 p.2).det) ⁻¹' Ioi 0 := by
      intro s hs
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hdet_pos_open (0, s) (hK_mid_sub ⟨rfl, hs⟩)
      refine ⟨r / 2, half_pos hr, fun p hp => hball ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simp only [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        by simp only [Real.dist_eq, abs_lt]; exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    choose ε hε_pos hε using hcov
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
      (fun s : Icc (δ_p / 2) (L - δ_p / 2) => Ioo (s.1 - ε s.1 s.2) (s.1 + ε s.1 s.2))
      (fun s => isOpen_Ioo)
      (fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, ⟨by linarith [hε_pos s hs], by linarith [hε_pos s hs]⟩⟩)
    have hne_t : t.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hδp_L : δ_p ≤ L / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hmem : L / 2 ∈ Icc (δ_p / 2) (L - δ_p / 2) := ⟨by linarith, by linarith⟩
      have := ht hmem
      simp [hempty] at this
    let l_M : ℝ := t.inf' hne_t (fun s => ε s.1 s.2)
    have hlM_pos : 0 < l_M := (Finset.lt_inf'_iff hne_t).mpr fun s _ => hε_pos s.1 s.2
    refine ⟨l_M, hlM_pos, fun ⟨l, s⟩ ⟨hl, hs⟩ => ?_⟩
    obtain ⟨s₀, hs₀_t, hs_in⟩ := Set.mem_iUnion₂.mp (ht ⟨hs.1.le, hs.2.le⟩)
    have hle : l_M ≤ ε s₀.1 s₀.2 := Finset.inf'_le (fun s => ε s.1 s.2) hs₀_t
    exact hε s₀.1 s₀.2 ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, hs_in⟩
  -- Pick `r₀ > 0` via `gn.exists_D_pos_radius`, shrunk so `Γ(s) * r < min δ_p l_M` on `[0, r₀] × [0, L]`
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := gn.exists_D_pos_radius
  obtain ⟨MΓ, hMΓ⟩ := isCompact_Icc.exists_bound_of_continuousOn gn.Γ_cont
  have hMΓ_pos : 0 < max MΓ 1 := lt_max_of_lt_right zero_lt_one
  let l_cap : ℝ := min (min δ_p l_M) gn.l₀
  have hl_cap_pos : 0 < l_cap := lt_min (lt_min hδp_pos hlM_pos) gn.l₀_pos
  let r₀ : ℝ := min r₁ ((l_cap / 2) / max MΓ 1)
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (div_pos (half_pos hl_cap_pos) hMΓ_pos)
  have hr₀_spec : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 L,
      gn.Γ s * r ≤ gn.l₀ ∧ 0 < gn.D (gn.Γ s * r) s := fun r hr s hs =>
    hr₁ r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ s hs
  have hΓr_lt_cap : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 L, gn.Γ s * r < l_cap := fun r hr s hs => by
    have hleΓ : gn.Γ s ≤ max MΓ 1 := by
      have hb := hMΓ s hs
      rw [Real.norm_eq_abs, abs_of_pos (gn.Γ_pos s)] at hb
      exact hb.trans (le_max_left _ _)
    calc gn.Γ s * r ≤ max MΓ 1 * ((l_cap / 2) / max MΓ 1) :=
          mul_le_mul hleΓ (hr.2.trans (min_le_right _ _)) hr.1 hMΓ_pos.le
      _ = l_cap / 2 := mul_div_cancel₀ _ hMΓ_pos.ne'
      _ < l_cap := half_lt_self hl_cap_pos
  -- Common open neighborhood `W_base` of `[0, r₀] × [0, L]` where `(Γ(s) * r, s) ∈ R_ls`, `|Γ(s) * r| < l_cap`,
  -- `D > 0`, and `β > 0`.
  let mapLS : Plane → Plane := fun p => (gn.Γ p.2 * p.1, p.2)
  let W_dom : Set Plane := (univ ×ˢ Ioo (-hm.ε) (L + hm.ε)) ∩ mapLS ⁻¹' (Ioo (-l_cap) l_cap ×ˢ Ioo (-hm.ε) (L + hm.ε))
  have hmapLS_sm : ContDiffOn ℝ ∞ mapLS (univ ×ˢ Ioo (-hm.ε) (L + hm.ε)) :=
    ((hΓ_sm.comp contDiffOn_snd (fun p hp => hp.2)).mul contDiffOn_fst).prodMk contDiffOn_snd
  have hW_dom_open : IsOpen W_dom :=
    hmapLS_sm.continuousOn.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) (isOpen_Ioo.prod isOpen_Ioo)
  have hW_dom_maps : MapsTo mapLS W_dom R_ls := fun p hp => by
    have hcap_l0 : l_cap ≤ gn.l₀ := min_le_right _ _
    have hcap_εl : l_cap ≤ dc.ε_l :=
      (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (by
          have h1 : δ₀ ≤ dc.ε_l := min_le_left _ _
          linarith [dc.ε_l_pos]))))
    exact ⟨⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, hp.2.2⟩
  have hD_rs_sm : ContDiffOn ℝ ∞ (fun p : Plane => gn.D (gn.Γ p.2 * p.1) p.2) W_dom :=
    hD_sm.comp (hmapLS_sm.mono inter_subset_left) hW_dom_maps
  have hβ_rs_sm : ContDiffOn ℝ ∞ (fun p : Plane => gn.β (gn.Γ p.2 * p.1) p.2) W_dom :=
    hβ_sm.comp (hmapLS_sm.mono inter_subset_left) hW_dom_maps
  let W_base : Set Plane :=
    W_dom ∩ (fun p : Plane => gn.D (gn.Γ p.2 * p.1) p.2) ⁻¹' Ioi 0 ∩
      (fun p : Plane => gn.β (gn.Γ p.2 * p.1) p.2) ⁻¹' Ioi 0
  have hW_base_open : IsOpen W_base :=
    (hβ_rs_sm.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hD_rs_sm.continuousOn.isOpen_inter_preimage hW_dom_open isOpen_Ioi) isOpen_Ioi
  have hR_sub_base : Icc 0 r₀ ×ˢ Icc 0 L ⊆ W_base := by
    rintro ⟨r, s⟩ ⟨hr, hs⟩
    have hlt := hΓr_lt_cap r hr s hs
    have hnn : 0 ≤ gn.Γ s * r := mul_nonneg (gn.Γ_pos s).le hr.1
    have hmem_dom : (r, s) ∈ W_dom :=
      ⟨⟨trivial, ⟨by linarith [hm.ε_pos, hs.1], by linarith [hm.ε_pos, hs.2]⟩⟩,
        ⟨⟨by linarith, hlt⟩, ⟨by linarith [hm.ε_pos, hs.1], by linarith [hm.ε_pos, hs.2]⟩⟩⟩
    exact ⟨⟨hmem_dom, (hr₀_spec r hr s hs).2⟩,
      gn.β_pos _ ⟨hnn, (hr₀_spec r hr s hs).1⟩ s hs⟩
  -- `B` and `η` are `C^∞` on `W_base`
  have hB_sm : ContDiffOn ℝ ∞ (fun p : Plane =>
      Real.sqrt (gn.β (gn.Γ p.2 * p.1) p.2 * gn.D (gn.Γ p.2 * p.1) p.2)) W_base := by
    intro p hp
    have h1 := ((hβ_rs_sm.mono (inter_subset_left.trans inter_subset_left)).mul
      (hD_rs_sm.mono (inter_subset_left.trans inter_subset_left))).contDiffAt (hW_base_open.mem_nhds hp)
    exact ((Real.contDiffAt_sqrt (mul_pos hp.2 hp.1.2).ne').comp p h1).contDiffWithinAt
  have hη_sm : ContDiffOn ℝ ∞ (fun p : Plane => gn.orbitEta p.1 p.2) W_base := by
    have hhs0_sm : ContDiffOn ℝ ∞ (fun p : Plane => gn.hs 0 p.2) W_base :=
      hhs_sm.comp (contDiffOn_const.prodMk contDiffOn_snd) fun p hp =>
        ⟨⟨by linarith [dc.ε_l_pos], by linarith [gn.l₀_pos, dc.ε_l_pos]⟩, hp.1.1.1.2⟩
    have hm_base : ContDiffOn ℝ ∞ mapLS W_base :=
      hmapLS_sm.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))
    have hmaps_base : MapsTo mapLS W_base R_ls :=
      hW_dom_maps.mono_left (inter_subset_left.trans inter_subset_left)
    have haFC_sm : ContDiffOn ℝ ∞ (fun q : Plane =>
        gn.a q.1 q.2 0 * (gn.f q.1 q.2 0 0 * gn.C q.1 q.2 0 + gn.f q.1 q.2 0 1 * gn.C q.1 q.2 1) +
        gn.a q.1 q.2 1 * (gn.f q.1 q.2 1 0 * gn.C q.1 q.2 0 + gn.f q.1 q.2 1 1 * gn.C q.1 q.2 1)) R_ls :=
      ((ha_sm 0).mul (((hf_sm 0 0).mul (hC_sm 0)).add ((hf_sm 0 1).mul (hC_sm 1)))).add
        ((ha_sm 1).mul (((hf_sm 1 0).mul (hC_sm 0)).add ((hf_sm 1 1).mul (hC_sm 1))))
    unfold SmoothGaussianNullCollar.orbitEta
    exact ((hhs_sm.comp hm_base hmaps_base).sub hhs0_sm).sub (haFC_sm.comp hm_base hmaps_base)
  -- Three-patch `LocallySmoothOnRect` for `Y`
  have hY_loc : LocallySmoothOnRect r₀ L (fun p =>
      2 * gn.Γ p.2 * Real.sqrt (gn.D (gn.Γ p.2 * p.1) p.2 * (gn.f (gn.Γ p.2 * p.1) p.2).det)) := by
    rintro ⟨r, s⟩ ⟨hr, hs⟩
    by_cases hsL : s < δ_p
    · -- Patch 1: `s ∈ (-δ_p, δ_p)` using `g_L`
      let W₁ : Set Plane := W_base ∩ (univ ×ˢ Ioo (-δ_p) δ_p)
      have hW₁_open : IsOpen W₁ := hW_base_open.inter (isOpen_univ.prod isOpen_Ioo)
      have hp_W₁ : (r, s) ∈ W₁ := ⟨hR_sub_base ⟨hr, hs⟩, ⟨trivial, ⟨by linarith [hs.1], hsL⟩⟩⟩
      let g₁ : Plane → ℝ := fun p =>
        2 * gn.Γ p.2 * p.2 * Real.sqrt (gn.D (gn.Γ p.2 * p.1) p.2 * g_L (p.2, gn.Γ p.2 * p.1))
      have hmaps_gL : MapsTo (fun p : Plane => (p.2, gn.Γ p.2 * p.1)) W₁
          (Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4)) := by
        intro p hp
        have hδp_8 : δ_p ≤ δ₀ / 8 := (min_le_right _ _).trans (min_le_left _ _)
        have hl_lt : |gn.Γ p.2 * p.1| < l_cap := abs_lt.mpr hp.1.1.1.2.1
        have hcap_δp : l_cap ≤ δ_p := (min_le_left _ _).trans (min_le_left _ _)
        have hl_abs := abs_lt.mp (lt_of_lt_of_le hl_lt (hcap_δp.trans hδp_8))
        exact ⟨⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩,
          ⟨by linarith [hl_abs.1], by linarith [hl_abs.2]⟩⟩
      have hgL_pos_W₁ : ∀ p ∈ W₁, 0 < g_L (p.2, gn.Γ p.2 * p.1) := by
        intro p hp
        apply hρL
        rw [Prod.dist_eq, max_lt_iff]
        have hδp_ρL : δ_p ≤ ρ_L / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hcap_δp : l_cap ≤ δ_p := (min_le_left _ _).trans (min_le_left _ _)
        have hl_lt : |gn.Γ p.2 * p.1| < δ_p := lt_of_lt_of_le (abs_lt.mpr hp.1.1.1.2.1) hcap_δp
        exact ⟨by simp only [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩,
          by simp only [Real.dist_eq, sub_zero]; linarith⟩
      have hg₁_sm : ContDiffOn ℝ ∞ g₁ W₁ := by
        have hΓ_W₁ : ContDiffOn ℝ ∞ (fun p : Plane => gn.Γ p.2) W₁ :=
          hΓ_sm.comp contDiffOn_snd (fun p hp => hp.1.1.1.1.2)
        have hD_W₁ : ContDiffOn ℝ ∞ (fun p : Plane => gn.D (gn.Γ p.2 * p.1) p.2) W₁ :=
          hD_rs_sm.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))
        have hgL_W₁ : ContDiffOn ℝ ∞ (fun p : Plane => g_L (p.2, gn.Γ p.2 * p.1)) W₁ :=
          hgL_sm.comp (contDiffOn_snd.prodMk (hΓ_W₁.mul contDiffOn_fst)) hmaps_gL
        refine ((contDiffOn_const.mul hΓ_W₁).mul contDiffOn_snd).mul fun p hp => ?_
        have hprod_at := (hD_W₁.mul hgL_W₁).contDiffAt (hW₁_open.mem_nhds hp)
        exact ((Real.contDiffAt_sqrt (mul_pos hp.1.1.2 (hgL_pos_W₁ p hp)).ne').comp p hprod_at).contDiffWithinAt
      refine ⟨W₁, hW₁_open, hp_W₁, g₁, hg₁_sm, fun p hp => ?_⟩
      have hdet0 : (gn.f (gn.Γ p.2 * p.1) 0).det = 0 :=
        gn.detf_axis_left _ ⟨mul_nonneg (gn.Γ_pos p.2).le hp.1.1.1, (hr₀_spec p.1 hp.1.1 p.2 hp.1.2).1⟩
      have hEq : (gn.f (gn.Γ p.2 * p.1) p.2).det - (gn.f (gn.Γ p.2 * p.1) 0).det =
          p.2 ^ 2 * g_L (p.2, gn.Γ p.2 * p.1) := hgL_eq (p.2, gn.Γ p.2 * p.1) (hmaps_gL hp.2)
      rw [hdet0, sub_zero] at hEq
      dsimp only [g₁]
      rw [hEq, show gn.D (gn.Γ p.2 * p.1) p.2 * (p.2 ^ 2 * g_L (p.2, gn.Γ p.2 * p.1)) =
        p.2 ^ 2 * (gn.D (gn.Γ p.2 * p.1) p.2 * g_L (p.2, gn.Γ p.2 * p.1)) by ring,
        Real.sqrt_mul (sq_nonneg p.2), Real.sqrt_sq hp.1.2.1]
      ring
    · by_cases hsR : L - δ_p < s
      · -- Patch 3: `s ∈ (L - δ_p, L + δ_p)` using `g_R`
        let W₃ : Set Plane := W_base ∩ (univ ×ˢ Ioo (L - δ_p) (L + δ_p))
        have hW₃_open : IsOpen W₃ := hW_base_open.inter (isOpen_univ.prod isOpen_Ioo)
        have hp_W₃ : (r, s) ∈ W₃ := ⟨hR_sub_base ⟨hr, hs⟩, ⟨trivial, ⟨hsR, by linarith [hs.2]⟩⟩⟩
        let g₃ : Plane → ℝ := fun p =>
          2 * gn.Γ p.2 * (L - p.2) * Real.sqrt (gn.D (gn.Γ p.2 * p.1) p.2 * g_R (L - p.2, gn.Γ p.2 * p.1))
        have hmaps_gR : MapsTo (fun p : Plane => (L - p.2, gn.Γ p.2 * p.1)) W₃
            (Ioo (-(δ₀ / 4)) (δ₀ / 4) ×ˢ Ioo (0 - δ₀ / 4) (0 + δ₀ / 4)) := by
          intro p hp
          have hδp_8 : δ_p ≤ δ₀ / 8 := (min_le_right _ _).trans (min_le_left _ _)
          have hl_lt : |gn.Γ p.2 * p.1| < l_cap := abs_lt.mpr hp.1.1.1.2.1
          have hcap_δp : l_cap ≤ δ_p := (min_le_left _ _).trans (min_le_left _ _)
          have hl_abs := abs_lt.mp (lt_of_lt_of_le hl_lt (hcap_δp.trans hδp_8))
          exact ⟨⟨by linarith [hp.2.2.2], by linarith [hp.2.2.1]⟩,
            ⟨by linarith [hl_abs.1], by linarith [hl_abs.2]⟩⟩
        have hgR_pos_W₃ : ∀ p ∈ W₃, 0 < g_R (L - p.2, gn.Γ p.2 * p.1) := by
          intro p hp
          apply hρR
          rw [Prod.dist_eq, max_lt_iff]
          have hδp_ρR : δ_p ≤ ρ_R / 2 := (min_le_left _ _).trans (min_le_right _ _)
          have hcap_δp : l_cap ≤ δ_p := (min_le_left _ _).trans (min_le_left _ _)
          have hl_lt : |gn.Γ p.2 * p.1| < δ_p := lt_of_lt_of_le (abs_lt.mpr hp.1.1.1.2.1) hcap_δp
          exact ⟨by simp only [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hp.2.2.2], by linarith [hp.2.2.1]⟩,
            by simp only [Real.dist_eq, sub_zero]; linarith⟩
        have hg₃_sm : ContDiffOn ℝ ∞ g₃ W₃ := by
          have hΓ_W₃ : ContDiffOn ℝ ∞ (fun p : Plane => gn.Γ p.2) W₃ :=
            hΓ_sm.comp contDiffOn_snd (fun p hp => hp.1.1.1.1.2)
          have hD_W₃ : ContDiffOn ℝ ∞ (fun p : Plane => gn.D (gn.Γ p.2 * p.1) p.2) W₃ :=
            hD_rs_sm.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))
          have hgR_W₃ : ContDiffOn ℝ ∞ (fun p : Plane => g_R (L - p.2, gn.Γ p.2 * p.1)) W₃ :=
            hgR_sm.comp ((contDiffOn_const.sub contDiffOn_snd).prodMk (hΓ_W₃.mul contDiffOn_fst)) hmaps_gR
          refine ((contDiffOn_const.mul hΓ_W₃).mul (contDiffOn_const.sub contDiffOn_snd)).mul fun p hp => ?_
          have hprod_at := (hD_W₃.mul hgR_W₃).contDiffAt (hW₃_open.mem_nhds hp)
          exact ((Real.contDiffAt_sqrt (mul_pos hp.1.1.2 (hgR_pos_W₃ p hp)).ne').comp p hprod_at).contDiffWithinAt
        refine ⟨W₃, hW₃_open, hp_W₃, g₃, hg₃_sm, fun p hp => ?_⟩
        have hdetL : (gn.f (gn.Γ p.2 * p.1) L).det = 0 :=
          gn.detf_axis_right _ ⟨mul_nonneg (gn.Γ_pos p.2).le hp.1.1.1, (hr₀_spec p.1 hp.1.1 p.2 hp.1.2).1⟩
        have hEq : (gn.f (gn.Γ p.2 * p.1) (L - (L - p.2))).det - (gn.f (gn.Γ p.2 * p.1) L).det =
            (L - p.2) ^ 2 * g_R (L - p.2, gn.Γ p.2 * p.1) :=
          hgR_eq (L - p.2, gn.Γ p.2 * p.1) (hmaps_gR hp.2)
        rw [sub_sub_cancel, hdetL, sub_zero] at hEq
        dsimp only [g₃]
        rw [hEq, show gn.D (gn.Γ p.2 * p.1) p.2 * ((L - p.2) ^ 2 * g_R (L - p.2, gn.Γ p.2 * p.1)) =
          (L - p.2) ^ 2 * (gn.D (gn.Γ p.2 * p.1) p.2 * g_R (L - p.2, gn.Γ p.2 * p.1)) by ring,
          Real.sqrt_mul (sq_nonneg (L - p.2)), Real.sqrt_sq (sub_nonneg.mpr hp.1.2.2)]
        ring
      · -- Patch 2: middle strip `s ∈ (δ_p / 2, L - δ_p / 2)` where `det f > 0`
        let W₂ : Set Plane := W_base ∩ (univ ×ˢ Ioo (δ_p / 2) (L - δ_p / 2))
        have hW₂_open : IsOpen W₂ := hW_base_open.inter (isOpen_univ.prod isOpen_Ioo)
        have hp_W₂ : (r, s) ∈ W₂ :=
          ⟨hR_sub_base ⟨hr, hs⟩, ⟨trivial, ⟨by linarith, by linarith⟩⟩⟩
        have hdet_pos_W₂ : ∀ p ∈ W₂, 0 < (gn.f (gn.Γ p.2 * p.1) p.2).det := by
          intro p hp
          have hcap_lM : l_cap ≤ l_M := (min_le_left _ _).trans (min_le_right _ _)
          have hl1 : -l_cap < gn.Γ p.2 * p.1 := hp.1.1.1.2.1.1
          have hl2 : gn.Γ p.2 * p.1 < l_cap := hp.1.1.1.2.1.2
          exact (hlM (a := (gn.Γ p.2 * p.1, p.2)) ⟨⟨by linarith, by linarith⟩, hp.2.2⟩).2
        have hg₂_sm : ContDiffOn ℝ ∞ (fun p : Plane =>
            2 * gn.Γ p.2 * Real.sqrt (gn.D (gn.Γ p.2 * p.1) p.2 * (gn.f (gn.Γ p.2 * p.1) p.2).det)) W₂ := by
          have hΓ_W₂ : ContDiffOn ℝ ∞ (fun p : Plane => gn.Γ p.2) W₂ :=
            hΓ_sm.comp contDiffOn_snd (fun p hp => hp.1.1.1.1.2)
          have hD_W₂ : ContDiffOn ℝ ∞ (fun p : Plane => gn.D (gn.Γ p.2 * p.1) p.2) W₂ :=
            hD_rs_sm.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))
          have hdet_W₂ : ContDiffOn ℝ ∞ (fun p : Plane => (gn.f (gn.Γ p.2 * p.1) p.2).det) W₂ :=
            hdetf_sm.comp (hmapLS_sm.mono (inter_subset_left.trans (inter_subset_left.trans
              (inter_subset_left.trans inter_subset_left))))
              (hW_dom_maps.mono_left (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)))
          refine (contDiffOn_const.mul hΓ_W₂).mul fun p hp => ?_
          have hprod_at := (hD_W₂.mul hdet_W₂).contDiffAt (hW₂_open.mem_nhds hp)
          exact ((Real.contDiffAt_sqrt (mul_pos hp.1.1.2 (hdet_pos_W₂ p hp)).ne').comp p hprod_at).contDiffWithinAt
        exact ⟨W₂, hW₂_open, hp_W₂, _, hg₂_sm, fun _ _ => rfl⟩
  exact ⟨r₀, hr₀_pos, hr₀_spec, hY_loc,
    LocallySmoothOnRect.of_contDiffOn hW_base_open hR_sub_base hB_sm,
    LocallySmoothOnRect.of_contDiffOn hW_base_open hR_sub_base hη_sm⟩

/-! ## 3. Gaussian-Null Schur Complement, `CollarHarmonicData`, and Raw Orbit Matching -/

/-- Exact 2×2 Schur-complement orbit metric `q_GN(r, s) = D⁻¹ ((dr/r + η ds)² + β D ds²)` on the
open normalized collar `(0, r₀) × (0, L)`. -/
private def qGN (gn : SmoothGaussianNullCollar) (p : Plane) : WeylMap.BaseMat :=
  let D := gn.D (gn.Γ p.2 * p.1) p.2
  let η := gn.orbitEta p.1 p.2
  let β := gn.β (gn.Γ p.2 * p.1) p.2
  !![1 / (D * p.1 ^ 2), η / (D * p.1);
     η / (D * p.1), (η ^ 2 + β * D) / D]

private lemma qGN_isPosDef2 (gn : SmoothGaussianNullCollar) {r s : ℝ}
    (hr : 0 < r) (hD : 0 < gn.D (gn.Γ s * r) s) (hβ : 0 < gn.β (gn.Γ s * r) s) :
    WeylMap.IsPosDef2 (qGN gn (r, s)) := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [qGN],
    by simp only [qGN, Matrix.of_apply, Matrix.cons_val_zero]
       positivity, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [qGN, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have heq : 1 / (gn.D (gn.Γ s * r) s * r ^ 2) *
        ((gn.orbitEta r s ^ 2 + gn.β (gn.Γ s * r) s * gn.D (gn.Γ s * r) s) / gn.D (gn.Γ s * r) s) -
      gn.orbitEta r s / (gn.D (gn.Γ s * r) s * r) *
        (gn.orbitEta r s / (gn.D (gn.Γ s * r) s * r)) =
      gn.β (gn.Γ s * r) s / (gn.D (gn.Γ s * r) s * r ^ 2) := by
    field_simp [hr.ne', hD.ne']; ring
  rw [heq]; positivity

/-- Exact formula for `WeylMap.hodgeStar (qGN gn)` in terms of `Q` and `Sform` (via
`orbit_harmonic_flux_identity`). -/
private lemma hodgeStar_qGN_eq (gn : SmoothGaussianNullCollar) {y : Plane → ℝ}
    {r s Y Yr Ys : ℝ} (hr : 0 < r) (hD : 0 < gn.D (gn.Γ s * r) s)
    (hβ : 0 < gn.β (gn.Γ s * r) s)
    (hdy0 : WeylMap.partialP 0 y (r, s) = Y + r * Yr)
    (hdy1 : WeylMap.partialP 1 y (r, s) = r * Ys) :
    let D := gn.D (gn.Γ s * r) s
    let B := Real.sqrt (gn.β (gn.Γ s * r) s * D)
    let η := gn.orbitEta r s
    let P := Y + r * Yr
    let Q := (Ys - η * P) / B
    let Sform := r * (η * Q - B * P)
    WeylMap.hodgeStar (qGN gn) y (r, s) 0 = -Q ∧
    WeylMap.hodgeStar (qGN gn) y (r, s) 1 = -Sform := by
  intro D B η P Q Sform
  have hB : 0 < B := Real.sqrt_pos.mpr (mul_pos hβ hD)
  have hBsq : B ^ 2 = gn.β (gn.Γ s * r) s * D := Real.sq_sqrt (mul_pos hβ hD).le
  have hdet : (qGN gn (r, s)).det = B ^ 2 / (r * D) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [qGN, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hBsq]; dsimp only [D]; field_simp [hr.ne', hD.ne']; ring
  have hsqrt : Real.sqrt (qGN gn (r, s)).det = B / (r * D) := by
    rw [hdet, Real.sqrt_div (sq_nonneg B), Real.sqrt_sq hB.le, Real.sqrt_sq (mul_pos hr hD).le]
  have hinv_eq : (qGN gn (r, s))⁻¹ =
      !![D * r ^ 2 * (1 + η ^ 2 / B ^ 2), -D * r * η / B ^ 2;
         -D * r * η / B ^ 2, D / B ^ 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    set D0 : ℝ := gn.D (gn.Γ s * r) s with hD0_def
    have hD0_ne : D0 ≠ 0 := hD.ne'
    have hβD : gn.β (gn.Γ s * r) s * D0 = B ^ 2 := hBsq.symm
    fin_cases i <;> fin_cases j <;>
      simp only [qGN, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, ↓reduceIte] <;>
      (try simp) <;>
      (change _ = _; dsimp only [D, η]; rw [← hD0_def]; (try rw [hβD]);
        field_simp [hr.ne', hD0_ne, hB.ne']; ring)
  have hflux := orbit_harmonic_flux_identity (r := r) (D := D) (B := B) (η := η)
    (Y := Y) (Yr := Yr) (Ys := Ys) hr.ne' hD.ne' hB.ne'
  constructor
  · change -Real.sqrt (qGN gn (r, s)).det *
      ((qGN gn (r, s))⁻¹ 1 0 * WeylMap.partialP 0 y (r, s) +
        (qGN gn (r, s))⁻¹ 1 1 * WeylMap.partialP 1 y (r, s)) = -Q
    rw [hsqrt, hinv_eq, hdy0, hdy1]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : B / (r * D) * (-D * r * η / B ^ 2 * (Y + r * Yr) + D / B ^ 2 * (r * Ys)) = Q := hflux.2
    linarith
  · change Real.sqrt (qGN gn (r, s)).det *
      ((qGN gn (r, s))⁻¹ 0 0 * WeylMap.partialP 0 y (r, s) +
        (qGN gn (r, s))⁻¹ 0 1 * WeylMap.partialP 1 y (r, s)) = -Sform
    rw [hsqrt, hinv_eq, hdy0, hdy1]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hflux.1

private def degCollarPhi (gn : SmoothGaussianNullCollar) (z : Coord5) : Coord5 :=
  ![z 0, gn.Γ (z 2) * z 1, z 2, z 3, z 4]

private def degCollarPsi {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm) (z : Coord5) : S.M :=
  gaussianNullMap S dc.collarSec (degCollarPhi dc.gn z)

/-- Helper 1a for `degCollar_schur_eq_qGN`: differentiability of `gaussianNullMap` and `degCollarPhi`. -/
private lemma degCollar_Psi_diff {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm)
    {r s : ℝ} (hl_in : dc.gn.Γ s * r ∈ Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l))
    (hs_hm : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)) :
    let gn := dc.gn
    let z₀ : Coord5 := ![0, r, s, 0, 0]
    let pr : Fin 5 → (Coord5 →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k
    MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) (degCollarPhi gn z₀) ∧
    HasFDerivAt (degCollarPhi gn)
      (ContinuousLinearMap.pi fun i : Fin 5 => match i with
        | 0 => pr 0
        | 1 => gn.Γ s • pr 1 - (gn.Γ s * gn.hs 0 s * r) • pr 2
        | 2 => pr 2
        | 3 => pr 3
        | 4 => pr 4) z₀ := by
  intro gn z₀ pr
  let Φ := degCollarPhi gn
  let x₀ : Coord5 := Φ z₀
  let U_gn : Set Coord5 := {x : Coord5 | x 1 ∈ Ioo (-dc.ε_l) (gn.l₀ + dc.ε_l) ∧
    x 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)}
  have hU_gn_open : IsOpen U_gn :=
    (isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2))
  have hx₀_U : x₀ ∈ U_gn := ⟨hl_in, hs_hm⟩
  have hcoord_sm : ∀ k : Fin 5, ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x k) U_gn :=
    fun k => (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) k).contMDiff.contMDiffOn
  have hgnMap_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (gaussianNullMap S dc.collarSec) U_gn := by
    have hpair12 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ (fun x : Coord5 => (x 1, x 2)) U_gn :=
      ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (2 : Fin 5))).contMDiff.contMDiffOn
    have hsec : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
        (fun x : Coord5 => dc.collarSec (x 1) (x 2)) U_gn :=
      dc.collarSec_smooth.comp hpair12 (fun (x : Coord5) (hx : x ∈ U_gn) => ⟨hx.1, hx.2⟩)
    have hax1 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => S.Ω₁ * x 0 + x 3) U_gn :=
      ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5))).add
        (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (3 : Fin 5))).contMDiff.contMDiffOn
    have hax2 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => S.Ω₂ * x 0 + x 4) U_gn :=
      ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5))).add
        (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (4 : Fin 5))).contMDiff.contMDiffOn
    exact S.station_smooth.comp_contMDiffOn
      ((hcoord_sm 0).prodMk (S.axial_smooth.comp_contMDiffOn ((hax1.prodMk hax2).prodMk hsec)))
  have hgnMap_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) x₀ :=
    (hgnMap_sm.contMDiffAt (hU_gn_open.mem_nhds hx₀_U)).mdifferentiableAt (by simp)
  have hΓ_d := (degCollar_Γ_smooth dc).2 s hs_hm
  have hΦ_fderiv : HasFDerivAt Φ
      (ContinuousLinearMap.pi fun i : Fin 5 => match i with
        | 0 => pr 0
        | 1 => gn.Γ s • pr 1 - (gn.Γ s * gn.hs 0 s * r) • pr 2
        | 2 => pr 2
        | 3 => pr 3
        | 4 => pr 4) z₀ := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact (pr 0).hasFDerivAt
    · have h1 : HasFDerivAt (fun z : Coord5 => dc.gn.Γ (z 2))
          ((-dc.gn.hs 0 s * dc.gn.Γ s) • pr 2) z₀ := by
        have hcomp := hΓ_d.hasFDerivAt.comp z₀ (pr 2).hasFDerivAt
        refine hcomp.congr_fderiv ?_
        ext u; simp [pr]; ring
      have h2 : HasFDerivAt (fun z : Coord5 => z 1) (pr 1) z₀ := (pr 1).hasFDerivAt
      have hmul : HasFDerivAt (fun z : Coord5 => dc.gn.Γ (z 2) * z 1)
          (dc.gn.Γ s • pr 1 - (dc.gn.Γ s * dc.gn.hs 0 s * r) • pr 2) z₀ := by
        refine (h1.mul h2).congr_fderiv ?_
        ext u; simp [pr, z₀]; ring
      exact hmul
    · exact (pr 2).hasFDerivAt
    · exact (pr 3).hasFDerivAt
    · exact (pr 4).hasFDerivAt
  exact ⟨hgnMap_diff, hΦ_fderiv⟩

/-- Product rule for composing a smooth 1-parameter family of maps `F : ℝ → S.M → S.M`
with `F 0 q = q` along a smooth curve `γ : ℝ → S.M` with `γ 0 = p`:
`(t ↦ F t (γ t))'(0) = (t ↦ F t p)'(0) + γ'(0)`.
Computed purely via Euclidean `fderiv` in `chartAt Coord5 p` (zero product-manifold `mfderiv`). -/
private lemma mfderiv_flow_comp_curve_deg {S : SmoothVacuumBlackHoleExterior}
    (F : ℝ → S.M → S.M) (p : S.M) (γ : ℝ → S.M)
    (hF_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun y : ℝ × S.M => F y.1 y.2) (0, p))
    (hF_zero : ∀ q, F 0 q = q)
    (hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ 0)
    (hγ_0 : γ 0 = p) :
    ∀ i : Fin 5,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F t (γ t)) 0 (1 : ℝ) i =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F t p) 0 (1 : ℝ) i +
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) i := by
  let v0 : TangentSpace 𝓘(ℝ, Coord5) p := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F t (γ t)) 0 (1 : ℝ)
  let v1 : TangentSpace 𝓘(ℝ, Coord5) p := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F t p) 0 (1 : ℝ)
  let v2 : TangentSpace 𝓘(ℝ, Coord5) p := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)
  suffices hvec : v0 = v1 + v2 by
    intro i; exact congrFun hvec i
  let c := chartAt Coord5 p
  have hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp_src : p ∈ c.source := mem_chart_source Coord5 p
  have hc_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c p :=
    contMDiffAt_of_mem_maximalAtlas hc_atlas hp_src
  let g : ℝ × Coord5 → Coord5 := fun y => c (F y.1 (c.symm y.2))
  have hg_sm : ContDiffAt ℝ ∞ g (0, c p) := by
    have hcsymm : ContMDiffAt 𝓘(ℝ, ℝ × Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) ∞
        (fun y : ℝ × Coord5 => (y.1, c.symm y.2)) (0, c p) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((contMDiffAt_symm_of_mem_maximalAtlas hc_atlas (c.map_source hp_src)).comp
          (0, c p) contDiff_snd.contMDiff.contMDiffAt)
    have hF_c : ContMDiffAt 𝓘(ℝ, ℝ × Coord5) 𝓘(ℝ, Coord5) ∞
        (fun y : ℝ × Coord5 => F y.1 (c.symm y.2)) (0, c p) :=
      (by simpa [c.left_inv hp_src] using hF_sm :
        ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
          (fun y : ℝ × S.M => F y.1 y.2) (0, c.symm (c p))).comp (0, c p) hcsymm
    have hg_m : ContMDiffAt 𝓘(ℝ, ℝ × Coord5) 𝓘(ℝ, Coord5) ∞ g (0, c p) :=
      (by simpa [c.left_inv hp_src, hF_zero] using hc_at :
        ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (F 0 (c.symm (c p)))).comp (0, c p) hF_c
    exact hg_m.contDiffAt
  have hg_diff : HasFDerivAt g (fderiv ℝ g (0, c p)) (0, c p) :=
    (hg_sm.differentiableAt (by simp)).hasFDerivAt
  have hpush : ∀ (α : ℝ → S.M),
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ α 0 → α 0 = p →
      HasDerivAt (fun t => c (α t))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ))) 0 := fun α hα hα0 => by
    have hc_α0 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (α 0) := by rw [hα0]; exact hc_at
    have hcα : ContDiffAt ℝ ∞ (fun t => c (α t)) 0 := (hc_α0.comp (0 : ℝ) hα).contDiffAt
    have hd : HasDerivAt (fun t => c (α t)) (fderiv ℝ (fun t => c (α t)) 0 (1 : ℝ)) 0 :=
      (hcα.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
    have hm := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ) (hc_α0.mdifferentiableAt (by simp)) (hα.mdifferentiableAt (by simp))) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => c (α t)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (α 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ)) at hm
    rw [mfderiv_eq_fderiv] at hm
    have htr : ∀ (q : S.M) (_ : q = p) (v : Coord5),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c q v = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v := by
      rintro _ rfl _; rfl
    change fderiv ℝ (fun t => c (α t)) 0 (1 : ℝ) = _ at hm
    rw [htr (α 0) hα0] at hm
    rwa [hm] at hd
  have hγ_d := hpush γ hγ_sm hγ_0
  have hFp_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun t => F t p) 0 :=
    hF_sm.comp (0 : ℝ) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hFp_d := hpush (fun t => F t p) hFp_sm (hF_zero p)
  have hF_γ0 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun y : ℝ × S.M => F y.1 y.2) (0, γ 0) := by rw [hγ_0]; exact hF_sm
  have hFγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun t => F t (γ t)) 0 :=
    hF_γ0.comp (0 : ℝ) (contMDiffAt_id.prodMk hγ_sm)
  have hFγ_d := hpush (fun t => F t (γ t)) hFγ_sm (by rw [hγ_0, hF_zero])
  have h10 : fderiv ℝ g (0, c p) ((1 : ℝ), (0 : Coord5)) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v1 := by
    have h1 : HasDerivAt (g ∘ fun t : ℝ => (t, c p)) (fderiv ℝ g (0, c p) ((1 : ℝ), (0 : Coord5))) 0 := by
      simpa using (hg_diff.comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).hasFDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (c p)).hasFDerivAt)).hasDerivAt
    have hfun : (g ∘ fun t : ℝ => (t, c p)) = fun t => c (F t p) := by
      funext t; simp [g, c.left_inv hp_src]
    rw [hfun] at h1
    exact h1.unique hFp_d
  have h0w : ∀ w : Coord5, fderiv ℝ g (0, c p) ((0 : ℝ), w) = w := fun w => by
    have hw_line : HasDerivAt (fun t : ℝ => c p + t • w) w 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (c p)).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
      simpa using h
    have hg0 : HasFDerivAt g (fderiv ℝ g (0, c p)) ((0 : ℝ), c p + (0 : ℝ) • w) := by
      simpa using hg_diff
    have h1 : HasDerivAt (g ∘ fun t : ℝ => ((0 : ℝ), c p + t • w)) (fderiv ℝ g (0, c p) ((0 : ℝ), w)) 0 := by
      simpa using (hg0.comp (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivAt.prodMk hw_line.hasFDerivAt)).hasDerivAt
    have hev : (fun t : ℝ => c p + t • w) =ᶠ[𝓝 (0 : ℝ)] (g ∘ fun t : ℝ => ((0 : ℝ), c p + t • w)) := by
      have hcont : ContinuousAt (fun t : ℝ => c p + t • w) 0 := by fun_prop
      filter_upwards [hcont.preimage_mem_nhds
        (by simpa using c.open_target.mem_nhds (c.map_source hp_src))] with t ht
      simp [g, hF_zero, c.right_inv ht]
    exact (h1.congr_of_eventuallyEq hev).unique hw_line
  have hev_Fγ : (fun t => c (F t (γ t))) =ᶠ[𝓝 (0 : ℝ)] (g ∘ fun t => (t, c (γ t))) := by
    filter_upwards [hγ_sm.continuousAt.preimage_mem_nhds
      (by rw [hγ_0]; exact c.open_source.mem_nhds hp_src)] with t ht
    simp [g, c.left_inv ht]
  have hg_γ0 : HasFDerivAt g (fderiv ℝ g (0, c p)) (0, c (γ 0)) := by rw [hγ_0]; exact hg_diff
  have hcomp : HasDerivAt (g ∘ fun t => (t, c (γ t)))
      (fderiv ℝ g (0, c p) ((1 : ℝ), mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v2)) 0 := by
    simpa using (hg_γ0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).hasFDerivAt.prodMk hγ_d.hasFDerivAt)).hasDerivAt
  have heq_c : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v0 =
      fderiv ℝ g (0, c p) ((1 : ℝ), mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v2) :=
    hFγ_d.unique (hcomp.congr_of_eventuallyEq hev_Fγ)
  apply (AtlasChart.deriv_invertible c hc_atlas hp_src).injective
  rw [map_add, heq_c]
  let wγ : Coord5 := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v2
  have hsp : ((1 : ℝ), wγ) = ((1 : ℝ), (0 : Coord5)) + ((0 : ℝ), wγ) := by ext <;> simp
  change fderiv ℝ g (0, c p) ((1 : ℝ), wγ) = _
  rw [hsp, map_add, h10, h0w wγ]

/-- Velocity of the horizon-generator orbit `t ↦ stationFlow t (axialFlow (Ω₁ t) (Ω₂ t) p)` at `0`. -/
private lemma mfderiv_curve_station_axial {S : SmoothVacuumBlackHoleExterior} (p : S.M) :
    ∀ i : Fin 5,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (fun t => S.stationFlow t (S.axialFlow (S.Ω₁ * t) (S.Ω₂ * t) p)) 0 (1 : ℝ) i =
        (S.T p : Coord5) i + S.Ω₁ * (S.Φ₁ p : Coord5) i + S.Ω₂ * (S.Φ₂ p : Coord5) i := by
  let γ_ax : ℝ → S.M := fun t => S.axialFlow (S.Ω₁ * t) (S.Ω₂ * t) p
  have hγ_ax_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ_ax 0 := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => S.Ω₁ * t) :=
      (contDiff_const.mul contDiff_id).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => S.Ω₂ * t) :=
      (contDiff_const.mul contDiff_id).contMDiff
    exact (S.axial_smooth.comp ((h1.prodMk h2).prodMk (contMDiff_const (c := p)))) 0
  have hγ_ax0 : γ_ax 0 = p := by simp [γ_ax, S.axial_zero]
  have hres := mfderiv_flow_comp_curve_deg S.stationFlow p γ_ax
    (S.station_smooth (0, p)) S.station_zero hγ_ax_sm hγ_ax0
  have hT_vec : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p) 0 (1 : ℝ) = S.T p :=
    (S.T_gen p).symm
  have hA_vec : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ_ax 0 (1 : ℝ) =
      S.Ω₁ • S.Φ₁ p + S.Ω₂ • S.Φ₂ p :=
    mfderiv_axialFlow_lin S S.Ω₁ S.Ω₂ p
  intro i
  have hi := hres i
  rw [congrFun hT_vec i, congrFun hA_vec i] at hi
  exact hi.trans (by
    change (S.T p : Coord5) i + (S.Ω₁ * (S.Φ₁ p : Coord5) i + S.Ω₂ * (S.Φ₂ p : Coord5) i) =
      (S.T p : Coord5) i + S.Ω₁ * (S.Φ₁ p : Coord5) i + S.Ω₂ * (S.Φ₂ p : Coord5) i
    ring)

/-- Helper 1b: pushforward of `e₀` under `degCollarPsi`. -/
private lemma degCollar_Psi_e0 {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm)
    {r s : ℝ} (hΨ_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) ![0, r, s, 0, 0]) :
    let σ : Plane → S.M := fun u => dc.collarSec (dc.gn.Γ u.2 * u.1) u.2
    ∀ i : Fin 5,
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) ![0, r, s, 0, 0] (Pi.single 0 1) : Coord5) i =
        (S.T (σ (r, s)) : Coord5) i + S.Ω₁ * (S.Φ₁ (σ (r, s)) : Coord5) i +
          S.Ω₂ * (S.Φ₂ (σ (r, s)) : Coord5) i := by
  intro σ
  let z₀ : Coord5 := ![0, r, s, 0, 0]
  let Ψ := degCollarPsi dc
  let c : ℝ → Coord5 := fun t => ![t, r, s, 0, 0]
  have hc_d : HasDerivAt c (Pi.single 0 1) 0 := hasDerivAt_coord5 fun i => by
    fin_cases i
    · exact hasDerivAt_id (0 : ℝ)
    · simpa [c] using hasDerivAt_const (0 : ℝ) r
    · simpa [c] using hasDerivAt_const (0 : ℝ) s
    · simpa [c] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [c] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hc0 : c 0 = z₀ := by ext i; fin_cases i <;> rfl
  have hc := DFunLike.congr_fun
    (mfderiv_comp (0 : ℝ) (by rw [hc0]; exact hΨ_diff) hc_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Ψ ∘ c) 0 (1 : ℝ) =
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ (c 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) c 0 (1 : ℝ)) at hc
  have hcd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) c 0 (1 : ℝ) = Pi.single 0 1 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ c 0 (1 : ℝ) = Pi.single 0 1
    rw [hc_d.hasFDerivAt.fderiv]
    simp
  have hfun : Ψ ∘ c = fun t => S.stationFlow t (S.axialFlow (S.Ω₁ * t) (S.Ω₂ * t) (σ (r, s))) := by
    funext t
    simp [Ψ, degCollarPsi, degCollarPhi, c, σ, gaussianNullMap]
  rw [hfun, hc0, hcd] at hc
  intro i
  exact (congrFun hc.symm i).trans (mfderiv_curve_station_axial (σ (r, s)) i)

/-- Helper 1c: pushforwards of `e₁, e₂, e₃, e₄` under `degCollarPsi`. -/
private lemma degCollar_Psi_e1234 {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm)
    {r s : ℝ} (hΨ_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) ![0, r, s, 0, 0]) :
    let σ : Plane → S.M := fun u => dc.collarSec (dc.gn.Γ u.2 * u.1) u.2
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) ![0, r, s, 0, 0] (Pi.single 1 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 0) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) ![0, r, s, 0, 0] (Pi.single 2 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 1) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) ![0, r, s, 0, 0] (Pi.single 3 1) = S.Φ₁ (σ (r, s)) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) ![0, r, s, 0, 0] (Pi.single 4 1) = S.Φ₂ (σ (r, s)) := by
  intro σ
  let z₀ : Coord5 := ![0, r, s, 0, 0]
  let Ψ := degCollarPsi dc
  let emb : Plane → Coord5 := fun u => ![0, u.1, u.2, 0, 0]
  have hemb_d : HasFDerivAt emb
      (ContinuousLinearMap.pi fun i : Fin 5 => match i with
        | 0 => 0 | 1 => ContinuousLinearMap.fst ℝ ℝ ℝ | 2 => ContinuousLinearMap.snd ℝ ℝ ℝ | 3 => 0 | 4 => 0)
      (r, s) := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hasFDerivAt_const _ _
    · exact hasFDerivAt_fst
    · exact hasFDerivAt_snd
    · exact hasFDerivAt_const _ _
    · exact hasFDerivAt_const _ _
  have hemb_fun : Ψ ∘ emb = σ := by
    funext u; simp [Ψ, degCollarPsi, degCollarPhi, emb, σ, gaussianNullMap, S.station_zero, S.axial_zero]
  have hΨ_e1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (Pi.single 1 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 0) := by
    have hc := DFunLike.congr_fun (mfderiv_comp (r, s) hΨ_diff hemb_d.differentiableAt.mdifferentiableAt)
      (planeBasis 0)
    rw [hemb_fun] at hc
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 0) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ (emb (r, s))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) emb (r, s) (planeBasis 0)) at hc
    have hd0 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) emb (r, s) (planeBasis 0) = Pi.single 1 1 := by
      rw [mfderiv_eq_fderiv, hemb_d.fderiv]
      change ((ContinuousLinearMap.pi _ (planeBasis 0)) : Coord5) = Pi.single 1 1
      ext i; fin_cases i <;> simp [planeBasis]
    rw [hd0] at hc; exact hc.symm
  have hΨ_e2 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (Pi.single 2 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 1) := by
    have hc := DFunLike.congr_fun (mfderiv_comp (r, s) hΨ_diff hemb_d.differentiableAt.mdifferentiableAt)
      (planeBasis 1)
    rw [hemb_fun] at hc
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 1) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ (emb (r, s))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) emb (r, s) (planeBasis 1)) at hc
    have hd1 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) emb (r, s) (planeBasis 1) = Pi.single 2 1 := by
      rw [mfderiv_eq_fderiv, hemb_d.fderiv]
      change ((ContinuousLinearMap.pi _ (planeBasis 1)) : Coord5) = Pi.single 2 1
      ext i; fin_cases i <;> simp [planeBasis]
    rw [hd1] at hc; exact hc.symm
  have hΨ_e3 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (Pi.single 3 1) = S.Φ₁ (σ (r, s)) := by
    let c : ℝ → Coord5 := fun t => ![0, r, s, t, 0]
    have hc_d : HasDerivAt c (Pi.single 3 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [c] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [c] using hasDerivAt_const (0 : ℝ) r
      · simpa [c] using hasDerivAt_const (0 : ℝ) s
      · exact hasDerivAt_id (0 : ℝ)
      · simpa [c] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hc0 : c 0 = z₀ := by ext i; fin_cases i <;> rfl
    have hc := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) (by rw [hc0]; exact hΨ_diff)
      hc_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Ψ ∘ c) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ (c 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) c 0 (1 : ℝ)) at hc
    have hcd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) c 0 (1 : ℝ) = Pi.single 3 1 := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ c 0 (1 : ℝ) = Pi.single 3 1
      rw [hc_d.hasFDerivAt.fderiv]
      simp
    have hfun : Ψ ∘ c = fun t => S.axialFlow t 0 (σ (r, s)) := by
      funext t; simp [Ψ, degCollarPsi, degCollarPhi, c, σ, gaussianNullMap, S.station_zero]
    rw [hfun, hc0, hcd, ← S.Φ₁_gen] at hc; exact hc.symm
  have hΨ_e4 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (Pi.single 4 1) = S.Φ₂ (σ (r, s)) := by
    let c : ℝ → Coord5 := fun t => ![0, r, s, 0, t]
    have hc_d : HasDerivAt c (Pi.single 4 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [c] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [c] using hasDerivAt_const (0 : ℝ) r
      · simpa [c] using hasDerivAt_const (0 : ℝ) s
      · simpa [c] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · exact hasDerivAt_id (0 : ℝ)
    have hc0 : c 0 = z₀ := by ext i; fin_cases i <;> rfl
    have hc := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) (by rw [hc0]; exact hΨ_diff)
      hc_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Ψ ∘ c) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ (c 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) c 0 (1 : ℝ)) at hc
    have hcd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) c 0 (1 : ℝ) = Pi.single 4 1 := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ c 0 (1 : ℝ) = Pi.single 4 1
      rw [hc_d.hasFDerivAt.fderiv]
      simp
    have hfun : Ψ ∘ c = fun t => S.axialFlow 0 t (σ (r, s)) := by
      funext t; simp [Ψ, degCollarPsi, degCollarPhi, c, σ, gaussianNullMap, S.station_zero]
    rw [hfun, hc0, hcd, ← S.Φ₂_gen] at hc; exact hc.symm
  exact ⟨hΨ_e1, hΨ_e2, hΨ_e3, hΨ_e4⟩

/-- Helper 1 for `degCollar_schur_eq_qGN`: smoothness and 5D basis pushforwards of `degCollarPsi`. -/
private lemma degCollar_Psi_derivs {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm)
    {r s : ℝ} (hl_in : dc.gn.Γ s * r ∈ Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l))
    (hs_hm : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)) :
    let gn := dc.gn
    let σ : Plane → S.M := fun u => dc.collarSec (gn.Γ u.2 * u.1) u.2
    let z₀ : Coord5 := ![0, r, s, 0, 0]
    let pr : Fin 5 → (Coord5 →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k
    MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) (degCollarPhi gn z₀) ∧
    HasFDerivAt (degCollarPhi gn)
      (ContinuousLinearMap.pi fun i : Fin 5 => match i with
        | 0 => pr 0
        | 1 => gn.Γ s • pr 1 - (gn.Γ s * gn.hs 0 s * r) • pr 2
        | 2 => pr 2
        | 3 => pr 3
        | 4 => pr 4) z₀ ∧
    (∀ i : Fin 5,
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) z₀ (Pi.single 0 1) : Coord5) i =
        (S.T (σ (r, s)) : Coord5) i + S.Ω₁ * (S.Φ₁ (σ (r, s)) : Coord5) i +
          S.Ω₂ * (S.Φ₂ (σ (r, s)) : Coord5) i) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) z₀ (Pi.single 1 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 0) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) z₀ (Pi.single 2 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 1) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) z₀ (Pi.single 3 1) = S.Φ₁ (σ (r, s)) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) z₀ (Pi.single 4 1) = S.Φ₂ (σ (r, s)) := by
  obtain ⟨hgnMap_diff, hΦ_fderiv⟩ := degCollar_Psi_diff dc hl_in hs_hm
  have hΨ_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) ![0, r, s, 0, 0] :=
    hgnMap_diff.comp (![0, r, s, 0, 0] : Coord5) hΦ_fderiv.differentiableAt.mdifferentiableAt
  obtain ⟨h1, h2, h3, h4⟩ := degCollar_Psi_e1234 dc hΨ_diff
  exact ⟨hgnMap_diff, hΦ_fderiv, degCollar_Psi_e0 dc hΨ_diff, h1, h2, h3, h4⟩

/-- Helper 2 for `degCollar_schur_eq_qGN`: quadratic form of `degCollarPsi` via
`dc.collar_metric` and `gn.metricGN_schur_orbitEta`. -/
private lemma degCollar_Psi_quad {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm)
    {r s : ℝ} (hr_ne : r ≠ 0) (hD_ne : dc.gn.D (dc.gn.Γ s * r) s ≠ 0)
    (hl_in : dc.gn.Γ s * r ∈ Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l))
    (hs_hm : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε))
    (dv dr ds dφ0 dφ1 : ℝ) :
    let gn := dc.gn
    let σ : Plane → S.M := fun u => dc.collarSec (gn.Γ u.2 * u.1) u.2
    let z₀ : Coord5 := ![0, r, s, 0, 0]
    let u : Coord5 := ![dv, dr, ds, dφ0, dφ1]
    let l := gn.Γ s * r
    let ψ0 := dφ0 + l * gn.a l s 0 * dv + gn.C l s 0 * ds
    let ψ1 := dφ1 + l * gn.a l s 1 * dv + gn.C l s 1 * ds
    let ωv := dv - (dr / r + gn.orbitEta r s * ds) / (l * gn.D l s)
    S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) z₀ u)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPsi dc) z₀ u) =
      (ψ0 * (gn.f l s 0 0 * ψ0 + gn.f l s 0 1 * ψ1) +
        ψ1 * (gn.f l s 1 0 * ψ0 + gn.f l s 1 1 * ψ1)) -
      l ^ 2 * gn.D l s * ωv ^ 2 +
      (1 / gn.D l s) * ((dr / r + gn.orbitEta r s * ds) ^ 2 +
        (gn.β l s * gn.D l s) * ds ^ 2) := by
  intro gn σ z₀ u l ψ0 ψ1 ωv
  obtain ⟨hgnMap_diff, hΦ_fderiv, _, _, _, _, _⟩ := degCollar_Psi_derivs dc hl_in hs_hm
  let x₀ : Coord5 := degCollarPhi gn z₀
  have hΨ_z0 : degCollarPsi dc z₀ = σ (r, s) := by
    simp [degCollarPsi, degCollarPhi, z₀, σ, gn, gaussianNullMap, S.station_zero, S.axial_zero]
  have hcomp_u := DFunLike.congr_fun
    (mfderiv_comp z₀ hgnMap_diff hΦ_fderiv.differentiableAt.mdifferentiableAt) u
  change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec ∘ degCollarPhi gn) z₀ u =
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) (degCollarPhi gn z₀)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPhi gn) z₀ u) at hcomp_u
  let w : Coord5 := ![dv, gn.Γ s * (dr - gn.hs 0 s * r * ds), ds, dφ0, dφ1]
  have hw_eq : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (degCollarPhi gn) z₀ u = w := by
    rw [mfderiv_eq_fderiv, hΦ_fderiv.fderiv]
    change ((ContinuousLinearMap.pi _ u) : Coord5) = w
    ext i; fin_cases i <;> simp [w, u]; ring
  have hw_sum : w = ∑ i : Fin 5, w i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have htr_g : ∀ (pt : S.M) (_ : pt = σ (r, s)) (v₁ v₂ : Coord5),
      S.g.form (σ (r, s)) v₁ v₂ = S.g.form pt v₁ v₂ := by rintro _ rfl _ _; rfl
  have hmet : ∀ i j : Fin 5,
      S.g.form (gaussianNullMap S dc.collarSec x₀)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) x₀ (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) x₀ (Pi.single j 1)) =
      gn.metricGN (gn.Γ s * r, s) i j := fun i j =>
    dc.collar_metric (gn.Γ s * r) hl_in s hs_hm 0 0 0 i j
  have hpush_sum :
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) x₀ w =
      ∑ i : Fin 5, w i • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) x₀ (Pi.single i 1) := by
    have hw_t : (w : TangentSpace 𝓘(ℝ, Coord5) x₀) = ∑ i : Fin 5, w i • (Pi.single i (1 : ℝ) : TangentSpace 𝓘(ℝ, Coord5) x₀) := hw_sum
    conv_lhs => rw [hw_t]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hbilin_sum :
      S.g.form (gaussianNullMap S dc.collarSec x₀)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) x₀ w)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) x₀ w) =
      w ⬝ᵥ (gn.metricGN (gn.Γ s * r, s) *ᵥ w) := by
    rw [hpush_sum, S.g.symmetric, map_sum]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, S.g.symmetric, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, hmet i j]; ring
  change S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec ∘ degCollarPhi gn) z₀ u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec ∘ degCollarPhi gn) z₀ u) = _
  rw [hcomp_u, hw_eq, htr_g (gaussianNullMap S dc.collarSec x₀) hΨ_z0, hbilin_sum]
  exact gn.metricGN_schur_orbitEta hr_ne hD_ne dv dr ds dφ0 dφ1

/-- Pushforward of the 5D coordinate basis under the normalized Gaussian-null map
`degCollarPsi dc` at `![0, r, s, 0, 0]`, and proof that the 5D Schur complement along
`σ_GN (r, s) := dc.collarSec (Γ(s) r) s` equals `qGN dc.gn (r, s)`. -/
private theorem degCollar_schur_eq_qGN {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm)
    {r₀ : ℝ} (hr₀_spec : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 dc.gn.L,
      dc.gn.Γ s * r ≤ dc.gn.l₀ ∧ 0 < dc.gn.D (dc.gn.Γ s * r) s)
    {r s : ℝ} (hr : r ∈ Ioo 0 r₀) (hs : s ∈ Ioo 0 dc.gn.L) :
    let σ : Plane → S.M := fun u => dc.collarSec (dc.gn.Γ u.2 * u.1) u.2
    qGN dc.gn (r, s) =
      (Matrix.of fun a b =>
        S.g.form (σ (r, s))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis a))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis b))) -
      (Matrix.of fun i a =>
        S.g.form (σ (r, s)) (killingVec S i (σ (r, s)))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis a)))ᵀ *
        (S.killingGram (σ (r, s)))⁻¹ *
        (Matrix.of fun i a =>
          S.g.form (σ (r, s)) (killingVec S i (σ (r, s)))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis a))) := by
  intro σ
  let gn := dc.gn
  have hL_eq : gn.L = hm.L_H := dc.gn_L
  have hr_cc := Ioo_subset_Icc_self hr
  have hs_cc := Ioo_subset_Icc_self hs
  have hl_pos : 0 < gn.Γ s * r := mul_pos (gn.Γ_pos s) hr.1
  have hl_le : gn.Γ s * r ≤ gn.l₀ := (hr₀_spec r hr_cc s hs_cc).1
  have hD_pos : 0 < gn.D (gn.Γ s * r) s := (hr₀_spec r hr_cc s hs_cc).2
  have hs_hm : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) :=
    ⟨by linarith [hm.ε_pos, hs.1], by linarith [hm.ε_pos, hs.2, hL_eq]⟩
  have hl_in : gn.Γ s * r ∈ Ioo (-dc.ε_l) (gn.l₀ + dc.ε_l) :=
    ⟨by linarith [dc.ε_l_pos], by linarith [dc.ε_l_pos]⟩
  let Ψ := degCollarPsi dc
  let z₀ : Coord5 := ![0, r, s, 0, 0]
  obtain ⟨_, _, hΨ_e0, hΨ_e1, hΨ_e2, hΨ_e3, hΨ_e4⟩ := degCollar_Psi_derivs dc hl_in hs_hm
  have hquad := degCollar_Psi_quad dc hr.1.ne' hD_pos.ne' hl_in hs_hm
  -- Construct horizontal lifts `W_hor (dr, ds)` orthogonal to all 3 Killing fields!
  let l := gn.Γ s * r
  let dv_h : ℝ → ℝ → ℝ := fun dr ds => (dr / r + gn.orbitEta r s * ds) / (l * gn.D l s)
  let dφ0_h : ℝ → ℝ → ℝ := fun dr ds => -(l * gn.a l s 0 * dv_h dr ds + gn.C l s 0 * ds)
  let dφ1_h : ℝ → ℝ → ℝ := fun dr ds => -(l * gn.a l s 1 * dv_h dr ds + gn.C l s 1 * ds)
  let u_h : ℝ → ℝ → Coord5 := fun dr ds => ![dv_h dr ds, dr, ds, dφ0_h dr ds, dφ1_h dr ds]
  have hu_h_norm : ∀ dr ds : ℝ,
      S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h dr ds))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h dr ds)) =
      (1 / gn.D l s) * ((dr / r + gn.orbitEta r s * ds) ^ 2 + (gn.β l s * gn.D l s) * ds ^ 2) := by
    intro dr ds
    have hq := hquad (dv_h dr ds) dr ds (dφ0_h dr ds) (dφ1_h dr ds)
    dsimp only at hq
    have hψ0 : dφ0_h dr ds + l * gn.a l s 0 * dv_h dr ds + gn.C l s 0 * ds = 0 := by dsimp [dφ0_h]; ring
    have hψ1 : dφ1_h dr ds + l * gn.a l s 1 * dv_h dr ds + gn.C l s 1 * ds = 0 := by dsimp [dφ1_h]; ring
    have hωv : dv_h dr ds - (dr / r + gn.orbitEta r s * ds) / (l * gn.D l s) = 0 := by dsimp [dv_h]; ring
    change S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h dr ds))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h dr ds)) = _ at hq
    rw [hψ0, hψ1, hωv] at hq
    linarith
  have hu_h_orth : ∀ dr ds c0 c3 c4 : ℝ,
      S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ ![c0, 0, 0, c3, c4])
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h dr ds)) = 0 := by
    intro dr ds c0 c3 c4
    let vK : Coord5 := ![c0, 0, 0, c3, c4]
    let vH : Coord5 := u_h dr ds
    have hplus : u_h dr ds + vK = ![dv_h dr ds + c0, dr, ds, dφ0_h dr ds + c3, dφ1_h dr ds + c4] := by
      ext i; fin_cases i <;> simp [u_h, vK]
    have hminus : u_h dr ds - vK = ![dv_h dr ds - c0, dr, ds, dφ0_h dr ds - c3, dφ1_h dr ds - c4] := by
      ext i; fin_cases i <;> simp [u_h, vK]
    have hqp := hquad (dv_h dr ds + c0) dr ds (dφ0_h dr ds + c3) (dφ1_h dr ds + c4)
    have hqm := hquad (dv_h dr ds - c0) dr ds (dφ0_h dr ds - c3) (dφ1_h dr ds - c4)
    rw [← hplus] at hqp; rw [← hminus] at hqm
    have hqp_val : S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (vH + vK))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (vH + vK)) =
      S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (vH - vK))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (vH - vK)) := by
      dsimp only [vH]
      rw [hqp, hqm]
      have h1 : dφ0_h dr ds + c3 + l * gn.a l s 0 * (dv_h dr ds + c0) + gn.C l s 0 * ds =
          c3 + l * gn.a l s 0 * c0 := by dsimp [dφ0_h]; ring
      have h2 : dφ1_h dr ds + c4 + l * gn.a l s 1 * (dv_h dr ds + c0) + gn.C l s 1 * ds =
          c4 + l * gn.a l s 1 * c0 := by dsimp [dφ1_h]; ring
      have h3 : dv_h dr ds + c0 - (dr / r + gn.orbitEta r s * ds) / (l * gn.D l s) = c0 := by
        dsimp [dv_h]; ring
      have h1' : dφ0_h dr ds - c3 + l * gn.a l s 0 * (dv_h dr ds - c0) + gn.C l s 0 * ds =
          -(c3 + l * gn.a l s 0 * c0) := by dsimp [dφ0_h]; ring
      have h2' : dφ1_h dr ds - c4 + l * gn.a l s 1 * (dv_h dr ds - c0) + gn.C l s 1 * ds =
          -(c4 + l * gn.a l s 1 * c0) := by dsimp [dφ1_h]; ring
      have h3' : dv_h dr ds - c0 - (dr / r + gn.orbitEta r s * ds) / (l * gn.D l s) = -c0 := by
        dsimp [dv_h]; ring
      rw [h1, h2, h3, h1', h2', h3']; ring
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply] at hqp_val
    have hsym := S.g.symmetric (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ vH)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ vK)
    linarith
  -- Express `mfderiv Ψ z₀ (u_h dr ds)` in the `(T, Φ₁, Φ₂, ∂_r σ, ∂_s σ)` frame
  have hΨ_expand : ∀ dv dr ds dφ0 dφ1 : ℝ,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ ![dv, dr, ds, dφ0, dφ1] =
      dv • S.T (σ (r, s)) + (dv * S.Ω₁ + dφ0) • S.Φ₁ (σ (r, s)) +
        (dv * S.Ω₂ + dφ1) • S.Φ₂ (σ (r, s)) +
      dr • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 0) +
      ds • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 1) := by
    intro dv dr ds dφ0 dφ1
    have hvec : (![dv, dr, ds, dφ0, dφ1] : Coord5) =
        dv • Pi.single 0 1 + dr • Pi.single 1 1 + ds • Pi.single 2 1 +
          dφ0 • Pi.single 3 1 + dφ1 • Pi.single 4 1 := by
      ext i; fin_cases i <;> simp
    rw [hvec, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul]
    funext i
    change dv * (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (Pi.single 0 1) : Coord5) i +
        dr * (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (Pi.single 1 1) : Coord5) i +
        ds * (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (Pi.single 2 1) : Coord5) i +
        dφ0 * (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (Pi.single 3 1) : Coord5) i +
        dφ1 * (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (Pi.single 4 1) : Coord5) i =
      dv * (S.T (σ (r, s)) : Coord5) i + (dv * S.Ω₁ + dφ0) * (S.Φ₁ (σ (r, s)) : Coord5) i +
        (dv * S.Ω₂ + dφ1) * (S.Φ₂ (σ (r, s)) : Coord5) i +
        dr * (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 0) : Coord5) i +
        ds * (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 1) : Coord5) i
    rw [hΨ_e0 i, congrFun hΨ_e1 i, congrFun hΨ_e2 i, congrFun hΨ_e3 i, congrFun hΨ_e4 i]
    ring
  let g_base : WeylMap.BaseMat := Matrix.of fun a b =>
    S.g.form (σ (r, s))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis a))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis b))
  let g_mix : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i a =>
    S.g.form (σ (r, s)) (killingVec S i (σ (r, s)))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis a))
  let G : Mat := S.killingGram (σ (r, s))
  let M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i a =>
    let dr := if a = 0 then (1 : ℝ) else 0
    let ds := if a = 1 then (1 : ℝ) else 0
    match i with
    | 0 => dv_h dr ds
    | 1 => dv_h dr ds * S.Ω₁ + dφ0_h dr ds
    | 2 => dv_h dr ds * S.Ω₂ + dφ1_h dr ds
  have hW_a : ∀ a : Fin 2,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h (if a = 0 then 1 else 0) (if a = 1 then 1 else 0)) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis a) +
        ∑ i : Fin 3, M i a • killingVec S i (σ (r, s)) := by
    intro a; fin_cases a
    · simp only [u_h, Fin.sum_univ_three, M, Matrix.of_apply, killingVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, hΨ_expand]
      change dv_h 1 0 • S.T (σ (r, s)) + (dv_h 1 0 * S.Ω₁ + dφ0_h 1 0) • S.Φ₁ (σ (r, s)) +
          (dv_h 1 0 * S.Ω₂ + dφ1_h 1 0) • S.Φ₂ (σ (r, s)) +
          (1 : ℝ) • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 0) +
          (0 : ℝ) • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 1) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 0) +
          (dv_h 1 0 • S.T (σ (r, s)) + (dv_h 1 0 * S.Ω₁ + dφ0_h 1 0) • S.Φ₁ (σ (r, s)) +
            (dv_h 1 0 * S.Ω₂ + dφ1_h 1 0) • S.Φ₂ (σ (r, s)))
      module
    · simp only [u_h, Fin.sum_univ_three, M, Matrix.of_apply, killingVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, hΨ_expand]
      change dv_h 0 1 • S.T (σ (r, s)) + (dv_h 0 1 * S.Ω₁ + dφ0_h 0 1) • S.Φ₁ (σ (r, s)) +
          (dv_h 0 1 * S.Ω₂ + dφ1_h 0 1) • S.Φ₂ (σ (r, s)) +
          (0 : ℝ) • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 0) +
          (1 : ℝ) • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 1) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis 1) +
          (dv_h 0 1 • S.T (σ (r, s)) + (dv_h 0 1 * S.Ω₁ + dφ0_h 0 1) • S.Φ₁ (σ (r, s)) +
            (dv_h 0 1 * S.Ω₂ + dφ1_h 0 1) • S.Φ₂ (σ (r, s)))
      module
  have hGM_eq : g_mix + G * M = 0 := by
    ext i a
    have hKi : killingVec S i (σ (r, s)) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀
          (match i with
            | 0 => ![1, 0, 0, -S.Ω₁, -S.Ω₂]
            | 1 => ![0, 0, 0, 1, 0]
            | 2 => ![0, 0, 0, 0, 1]) := by
      fin_cases i
      · simp [killingVec, hΨ_expand]
      · simp [killingVec, hΨ_expand]
      · simp [killingVec, hΨ_expand]
    have horth : S.g.form (σ (r, s)) (killingVec S i (σ (r, s)))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis a) +
          ∑ j : Fin 3, M j a • killingVec S j (σ (r, s))) = 0 := by
      rw [← hW_a a, hKi]
      fin_cases i
      · exact hu_h_orth _ _ 1 (-S.Ω₁) (-S.Ω₂)
      · exact hu_h_orth _ _ 0 1 0
      · exact hu_h_orth _ _ 0 0 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, g_mix, G, Matrix.of_apply,
      killingGram_apply]
    rw [map_add, map_sum] at horth
    simp only [map_smul, smul_eq_mul] at horth
    rw [← horth]; congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hσ_reg : σ (r, s) ∈ regularExterior S :=
    (dc.collarSec_regular_iff (gn.Γ s * r) ⟨hl_pos, hl_le⟩ s (by rwa [← hL_eq])).mpr (by rwa [← hL_eq])
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr (killingGram_det_neg_of_regular S hσ_reg).ne
  have hM_eq : M = -G⁻¹ * g_mix := by
    have h1 : G * M = -g_mix := eq_neg_of_add_eq_zero_right hGM_eq
    calc M = G⁻¹ * (G * M) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG_unit, Matrix.one_mul]
      _ = -G⁻¹ * g_mix := by rw [h1, Matrix.mul_neg, Matrix.neg_mul]
  -- Pairwise inner product of `W_hor` matches `g_base - g_mixᵀ * G⁻¹ * g_mix` and `qGN`!
  have hW_pair : ∀ a b : Fin 2,
      S.g.form (σ (r, s))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h (if a = 0 then 1 else 0) (if a = 1 then 1 else 0)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h (if b = 0 then 1 else 0) (if b = 1 then 1 else 0))) =
      (g_base - g_mixᵀ * G⁻¹ * g_mix) a b := by
    intro a b
    rw [hW_a a, hW_a b]
    have hsum_orth : S.g.form (σ (r, s)) (∑ i : Fin 3, M i a • killingVec S i (σ (r, s)))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis b) +
          ∑ j : Fin 3, M j b • killingVec S j (σ (r, s))) = 0 := by
      rw [map_sum]; simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : S.g.form (σ (r, s)) (killingVec S i (σ (r, s)))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis b) +
            ∑ j : Fin 3, M j b • killingVec S j (σ (r, s))) = 0 := by
        have := congrFun (congrFun hGM_eq i) b
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, g_mix, G, Matrix.of_apply,
          killingGram_apply] at this
        rw [map_add, map_sum]; simp only [map_smul, smul_eq_mul]
        rw [← this]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h0, mul_zero]
    have hleft_add : ∀ x y z, S.g.form (σ (r, s)) (x + y) z =
        S.g.form (σ (r, s)) x z + S.g.form (σ (r, s)) y z := fun x y z => by
      rw [map_add, _root_.add_apply]
    rw [hleft_add, hsum_orth, add_zero, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    have h1 : S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis a))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis b)) = g_base a b := rfl
    have h2 : ∑ i : Fin 3, M i b * S.g.form (σ (r, s))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, s) (planeBasis a)) (killingVec S i (σ (r, s))) =
        (g_mixᵀ * M) a b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, g_mix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => by
        rw [S.g.symmetric]; ring
    rw [h1, h2, hM_eq, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    simp only [Matrix.sub_apply, Matrix.neg_apply, sub_eq_add_neg]
  have hq_pair : ∀ a b : Fin 2,
      S.g.form (σ (r, s))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h (if a = 0 then 1 else 0) (if a = 1 then 1 else 0)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h (if b = 0 then 1 else 0) (if b = 1 then 1 else 0))) =
      qGN gn (r, s) a b := by
    have h00 := hu_h_norm 1 0
    have h11 := hu_h_norm 0 1
    have h12 := hu_h_norm 1 1
    have hu_add : u_h 1 1 = u_h 1 0 + u_h 0 1 := by
      ext i; fin_cases i <;> simp [u_h, dv_h, dφ0_h, dφ1_h] <;> ring
    have hbilin : ∀ x y, S.g.form (σ (r, s)) (x + y) (x + y) =
        S.g.form (σ (r, s)) x x + 2 * S.g.form (σ (r, s)) x y + S.g.form (σ (r, s)) y y := fun x y => by
      have hL : S.g.form (σ (r, s)) (x + y) (x + y) =
          S.g.form (σ (r, s)) x (x + y) + S.g.form (σ (r, s)) y (x + y) := by
        rw [S.g.symmetric (σ (r, s)) (x + y) (x + y), map_add,
          S.g.symmetric (σ (r, s)) (x + y) x, S.g.symmetric (σ (r, s)) (x + y) y]
      rw [hL, map_add, map_add, S.g.symmetric (σ (r, s)) y x]; ring
    rw [hu_add, map_add, hbilin] at h12
    have h01 : S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h 1 0))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h 0 1)) = gn.orbitEta r s / (gn.D l s * r) := by
      have heq : 2 * S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h 1 0))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h 0 1)) =
        (1 / gn.D l s) * ((1 / r + gn.orbitEta r s * 1) ^ 2 + gn.β l s * gn.D l s * 1 ^ 2) -
        (1 / gn.D l s) * ((1 / r + gn.orbitEta r s * 0) ^ 2 + gn.β l s * gn.D l s * 0 ^ 2) -
        (1 / gn.D l s) * ((0 / r + gn.orbitEta r s * 1) ^ 2 + gn.β l s * gn.D l s * 1 ^ 2) := by
        linarith
      have halg : (1 / gn.D l s) * ((1 / r + gn.orbitEta r s * 1) ^ 2 + gn.β l s * gn.D l s * 1 ^ 2) -
          (1 / gn.D l s) * ((1 / r + gn.orbitEta r s * 0) ^ 2 + gn.β l s * gn.D l s * 0 ^ 2) -
          (1 / gn.D l s) * ((0 / r + gn.orbitEta r s * 1) ^ 2 + gn.β l s * gn.D l s * 1 ^ 2) =
          2 * (gn.orbitEta r s / (gn.D l s * r)) := by
        field_simp [hr.1.ne', hD_pos.ne']; ring
      linarith
    intro a b; fin_cases a <;> fin_cases b
    · dsimp only [qGN, l]
      change S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h 1 0))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h 1 0)) = 1 / (gn.D (gn.Γ s * r) s * r ^ 2)
      rw [h00]; dsimp only [l]; field_simp [hr.1.ne', hD_pos.ne']; ring
    · simpa [qGN, l] using h01
    · rw [S.g.symmetric]; simpa [qGN, l] using h01
    · dsimp only [qGN, l]
      change S.g.form (σ (r, s)) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h 0 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z₀ (u_h 0 1)) =
        (gn.orbitEta r s ^ 2 + gn.β (gn.Γ s * r) s * gn.D (gn.Γ s * r) s) / gn.D (gn.Γ s * r) s
      rw [h11]; dsimp only [l]; field_simp [hD_pos.ne']; ring
  ext a b
  exact (hq_pair a b).symm.trans (hW_pair a b)

/-- Uniform continuity of `col.x` on `[0, col.r₀] × [0, col.L]`. -/
private lemma normalizedCollar_x_cont (col : NormalizedCollar) :
    ContinuousOn (fun p : Plane => col.x p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 col.L) := by
  have hK : IsCompact (Icc 0 col.r₀ ×ˢ Icc 0 col.L) := isCompact_Icc.prod isCompact_Icc
  have hQ_uc : UniformContinuousOn (fun p : Plane => col.Q p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 col.L) :=
    hK.uniformContinuousOn_of_continuous col.Q_cont
  have hX_cont : ContinuousOn (fun p : Plane => col.X p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 col.L) := by
    intro p₀ hp₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hQ_uc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun p hp hdist => ?_⟩
    rw [Real.dist_eq]
    have hint : ∀ q ∈ Icc 0 col.r₀ ×ˢ Icc 0 col.L,
        IntervalIntegrable (fun u => col.Q (u * q.1) q.2) volume 0 1 := fun q hq => by
      have hc : ContinuousOn (fun u => col.Q (u * q.1) q.2) (Icc 0 1) :=
        col.Q_cont.comp ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun u hu => ⟨⟨mul_nonneg hu.1 hq.1.1, (mul_le_of_le_one_left hq.1.1 hu.2).trans hq.1.2⟩, hq.2⟩)
      exact hc.intervalIntegrable_of_Icc zero_le_one
    have hdiff : col.X p.1 p.2 - col.X p₀.1 p₀.2 =
        ∫ u in (0 : ℝ)..1, (col.Q (u * p.1) p.2 - col.Q (u * p₀.1) p₀.2) := by
      unfold NormalizedCollar.X
      rw [← intervalIntegral.integral_sub (hint p hp) (hint p₀ hp₀)]
    rw [hdiff]
    have hle : |∫ u in (0 : ℝ)..1, (col.Q (u * p.1) p.2 - col.Q (u * p₀.1) p₀.2)| ≤
        (ε / 2) * |(1 : ℝ) - 0| := by
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u => col.Q (u * p.1) p.2 - col.Q (u * p₀.1) p₀.2)
        (C := ε / 2) (a := (0 : ℝ)) (b := 1) fun u hu => by
          rw [uIoc_of_le zero_le_one] at hu
          have hmem1 : (u * p.1, p.2) ∈ Icc 0 col.r₀ ×ˢ Icc 0 col.L :=
            ⟨⟨mul_nonneg hu.1.le hp.1.1, (mul_le_of_le_one_left hp.1.1 hu.2).trans hp.1.2⟩, hp.2⟩
          have hmem2 : (u * p₀.1, p₀.2) ∈ Icc 0 col.r₀ ×ˢ Icc 0 col.L :=
            ⟨⟨mul_nonneg hu.1.le hp₀.1.1, (mul_le_of_le_one_left hp₀.1.1 hu.2).trans hp₀.1.2⟩, hp₀.2⟩
          have hd_u : dist (u * p.1, p.2) (u * p₀.1, p₀.2) < δ := by
            rw [Prod.dist_eq, max_lt_iff]
            have h1 : dist p.1 p₀.1 < δ := lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq] using hdist)
            have h2 : dist p.2 p₀.2 < δ := lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq] using hdist)
            refine ⟨?_, h2⟩
            rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hu.1]
            calc u * |p.1 - p₀.1| ≤ 1 * |p.1 - p₀.1| := mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
              _ = dist p.1 p₀.1 := by rw [one_mul, Real.dist_eq]
              _ < δ := h1
          simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ _ hmem1 _ hmem2 hd_u).le
      simpa [Real.norm_eq_abs] using hnb
    rw [sub_zero, abs_one, mul_one] at hle
    linarith
  exact continuousOn_fst.mul hX_cont

/-! ## 4. Main Degenerate Horizon Boundary Theorem -/

/-- **Degenerate horizon (`S.κ = 0`) raw boundary package**:
yields a single Weyl puncture height `x_H : ℝ` such that every horizon point `S.horizonEmb q`
tends to `(0, x_H)` from `S.exterior`, together with the coupled raw pole axis germs along
`S.sliceCollar.map (ρ, hm.γ 0)` and `S.sliceCollar.map (ρ, hm.γ L_H)` and adjacent open-axis
stabilizers `{c1.vL_hor, c1.vR_hor}`. -/
theorem degenerate_horizon_boundary_data {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (raw : RawGlobalWeylDiffeo S c1) (hκ : S.κ = 0) :
    ∃ x_H : ℝ,
      (∀ q : S.H, Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_H))) ∧
      ((Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0))).2)
          (𝓝[>] 0) (End.left.germ x_H) ∧
        Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H))).2)
          (𝓝[>] 0) (End.right.germ x_H) ∧
        (∀ η > 0, ∃ pL pR : S.M,
          pL ∈ S.exterior ∧ pR ∈ S.exterior ∧
          (orbitMapRaw raw pL).1 = 0 ∧ (orbitMapRaw raw pL).2 ∈ Ioo (x_H - η) x_H ∧
          (orbitMapRaw raw pR).1 = 0 ∧ (orbitMapRaw raw pR).2 ∈ Ioo x_H (x_H + η) ∧
          pL ∉ regularExterior S ∧ pR ∉ regularExterior S ∧
          ¬(S.Φ₁ pL = 0 ∧ S.Φ₂ pL = 0) ∧ ¬(S.Φ₁ pR = 0 ∧ S.Φ₂ pR = 0) ∧
          (c1.vL_hor.1 : ℝ) • S.Φ₁ pL + (c1.vL_hor.2 : ℝ) • S.Φ₂ pL = 0 ∧
          (c1.vR_hor.1 : ℝ) • S.Φ₁ pR + (c1.vR_hor.2 : ℝ) • S.Φ₂ pR = 0)) ∨
       (Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0))).2)
          (𝓝[>] 0) (End.right.germ x_H) ∧
        Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H))).2)
          (𝓝[>] 0) (End.left.germ x_H) ∧
        (∀ η > 0, ∃ pL pR : S.M,
          pL ∈ S.exterior ∧ pR ∈ S.exterior ∧
          (orbitMapRaw raw pL).1 = 0 ∧ (orbitMapRaw raw pL).2 ∈ Ioo (x_H - η) x_H ∧
          (orbitMapRaw raw pR).1 = 0 ∧ (orbitMapRaw raw pR).2 ∈ Ioo x_H (x_H + η) ∧
          pL ∉ regularExterior S ∧ pR ∉ regularExterior S ∧
          ¬(S.Φ₁ pL = 0 ∧ S.Φ₂ pL = 0) ∧ ¬(S.Φ₁ pR = 0 ∧ S.Φ₂ pR = 0) ∧
          (c1.vR_hor.1 : ℝ) • S.Φ₁ pL + (c1.vR_hor.2 : ℝ) • S.Φ₂ pL = 0 ∧
          (c1.vL_hor.1 : ℝ) • S.Φ₁ pR + (c1.vL_hor.2 : ℝ) • S.Φ₂ pR = 0))) := by
  obtain ⟨dc⟩ := c1.degCollar hκ
  let hm := c1.horizonMeridian
  let gn := dc.gn
  let L := gn.L
  have hL_eq : L = hm.L_H := dc.gn_L
  have hL_pos : 0 < L := gn.L_pos
  obtain ⟨r₀, hr₀_pos, hr₀_spec, hY_loc, hB_loc, hη_loc⟩ := degCollar_Y_B_eta_locallySmooth dc
  let Yfn : Plane → ℝ := fun p =>
    2 * gn.Γ p.2 * Real.sqrt (gn.D (gn.Γ p.2 * p.1) p.2 * (gn.f (gn.Γ p.2 * p.1) p.2).det)
  let Bfn : Plane → ℝ := fun p =>
    Real.sqrt (gn.β (gn.Γ p.2 * p.1) p.2 * gn.D (gn.Γ p.2 * p.1) p.2)
  let ηfn : Plane → ℝ := fun p => gn.orbitEta p.1 p.2
  have hB_pos : ∀ p ∈ Icc 0 r₀ ×ˢ Icc 0 L, 0 < Bfn p := fun p hp =>
    Real.sqrt_pos.mpr (mul_pos
      (gn.β_pos _ ⟨mul_nonneg (gn.Γ_pos p.2).le hp.1.1, (hr₀_spec p.1 hp.1 p.2 hp.2).1⟩ p.2 hp.2)
      (hr₀_spec p.1 hp.1 p.2 hp.2).2)
  -- Local smoothness of `Yr, Ys, P, Q, Qs, Sform, Sform_r` on `[0, r₀] × [0, L]`
  obtain ⟨hY_dr, hYr_loc⟩ := hY_loc.hasDerivWithinAt_r hr₀_pos
  obtain ⟨hY_ds, hYs_loc⟩ := hY_loc.hasDerivWithinAt_s hL_pos
  let Yr_fn : Plane → ℝ := rectDerivR r₀ Yfn
  let Ys_fn : Plane → ℝ := rectDerivS L Yfn
  let P_fn : Plane → ℝ := fun p => Yfn p + p.1 * Yr_fn p
  have hP_loc : LocallySmoothOnRect r₀ L P_fn :=
    hY_loc.add ((LocallySmoothOnRect.of_contDiffOn isOpen_univ (subset_univ _) contDiffOn_fst).mul hYr_loc)
  let Q_fn : Plane → ℝ := fun p => (Ys_fn p - ηfn p * P_fn p) / Bfn p
  have hQ_loc : LocallySmoothOnRect r₀ L Q_fn :=
    (hYs_loc.sub (hη_loc.mul hP_loc)).div hB_loc (fun p hp => (hB_pos p hp).ne')
  obtain ⟨hQ_ds, hQs_loc⟩ := hQ_loc.hasDerivWithinAt_s hL_pos
  let Qs_fn : Plane → ℝ := rectDerivS L Q_fn
  let Sform_fn : Plane → ℝ := fun p => p.1 * (ηfn p * Q_fn p - Bfn p * P_fn p)
  have hSform_loc : LocallySmoothOnRect r₀ L Sform_fn :=
    (LocallySmoothOnRect.of_contDiffOn isOpen_univ (subset_univ _) contDiffOn_fst).mul
      ((hη_loc.mul hQ_loc).sub (hB_loc.mul hP_loc))
  obtain ⟨hSform_dr, hSform_r_loc⟩ := hSform_loc.hasDerivWithinAt_r hr₀_pos
  let Sform_r_fn : Plane → ℝ := rectDerivR r₀ Sform_fn
  -- Normalized collar section `σ_GN (r, s) = dc.collarSec (Γ(s) r) s` on open interior `V_reg`
  let V_reg : Set Plane := Ioo 0 r₀ ×ˢ Ioo 0 L
  have hV_open : IsOpen V_reg := isOpen_Ioo.prod isOpen_Ioo
  have hV_conn : IsConnected V_reg := (isConnected_Ioo hr₀_pos).prod (isConnected_Ioo hL_pos)
  let σ : Plane → S.M := fun u => dc.collarSec (gn.Γ u.2 * u.1) u.2
  have hΓ_sm := (degCollar_Γ_smooth dc).1
  rw [← hL_eq] at hΓ_sm
  have hσ_sm_cc : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ (Ioo 0 r₀ ×ˢ Icc 0 L) := by
    have hmap_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (fun u : Plane => (gn.Γ u.2 * u.1, u.2))
        (Ioo 0 r₀ ×ˢ Icc 0 L) :=
      (((hΓ_sm.comp contDiffOn_snd (fun u hu => ⟨by linarith [hm.ε_pos, hu.2.1],
        by linarith [hm.ε_pos, hu.2.2]⟩)).mul contDiffOn_fst).prodMk contDiffOn_snd).contMDiffOn
    refine dc.collarSec_smooth.comp hmap_sm fun u hu => ?_
    have h1 := (hr₀_spec u.1 (Ioo_subset_Icc_self hu.1) u.2 hu.2).1
    have hpos : 0 < gn.Γ u.2 * u.1 := mul_pos (gn.Γ_pos u.2) hu.1.1
    exact ⟨⟨by linarith [dc.ε_l_pos], by linarith [dc.ε_l_pos]⟩,
      ⟨by linarith [hm.ε_pos, hu.2.1], by linarith [hm.ε_pos, hu.2.2, hL_eq]⟩⟩
  have hσ_sm_V : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ V_reg :=
    hσ_sm_cc.mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hσ_ext_cc : ∀ u ∈ Ioo 0 r₀ ×ˢ Icc 0 L, σ u ∈ S.exterior := fun u hu =>
    dc.collarSec_mem_exterior _ ⟨mul_pos (gn.Γ_pos u.2) hu.1.1,
      (hr₀_spec u.1 (Ioo_subset_Icc_self hu.1) u.2 hu.2).1⟩ u.2 (by rw [← hL_eq]; exact hu.2)
  have hσ_reg : ∀ u ∈ V_reg, σ u ∈ regularExterior S := fun u hu =>
    (dc.collarSec_regular_iff _ ⟨mul_pos (gn.Γ_pos u.2) hu.1.1,
      (hr₀_spec u.1 (Ioo_subset_Icc_self hu.1) u.2 (Ioo_subset_Icc_self hu.2)).1⟩
      u.2 (by rw [← hL_eq]; exact Ioo_subset_Icc_self hu.2)).mpr (by rw [← hL_eq]; exact hu.2)
  -- `yB (c1.proj (σ u)) = u.1 * Yfn u` on `V_reg` via `dc.collar_gram` and `corotatingGram_det`
  have hyσ_eq : ∀ u ∈ V_reg, yB S c1 (c1.proj (σ u)) = u.1 * Yfn u := by
    intro u hu
    rw [← yM_eq_yB S c1 (hσ_reg u hu)]
    unfold yM Yfn
    have hr_cc := Ioo_subset_Icc_self hu.1
    have hs_cc := Ioo_subset_Icc_self hu.2
    have hl_cc : gn.Γ u.2 * u.1 ∈ Icc 0 gn.l₀ :=
      ⟨mul_nonneg (gn.Γ_pos u.2).le hr_cc.1, (hr₀_spec u.1 hr_cc u.2 hs_cc).1⟩
    have hgram := dc.collar_gram (gn.Γ u.2 * u.1) hl_cc u.2 (by rw [← hL_eq]; exact hs_cc)
    dsimp only at hgram
    have hBΩ_det : (!![1, 0, 0; S.Ω₁, 1, 0; S.Ω₂, 0, 1] : Mat).det = 1 := by
      rw [Matrix.det_fin_three]; simp
    have hdet_eq : (S.killingGram (σ u)).det =
        -((gn.Γ u.2 * u.1) ^ 2 * gn.D (gn.Γ u.2 * u.1) u.2) * (gn.f (gn.Γ u.2 * u.1) u.2).det := by
      have h1 := congrArg Matrix.det hgram
      simp only [Matrix.det_mul, Matrix.det_transpose, hBΩ_det, one_mul, mul_one] at h1
      dsimp only [σ]
      rw [h1, corotatingGram_det _ _ _ (gn.f_symm _ _)]
    change 2 * Real.sqrt (-(S.killingGram (σ u)).det) = _
    rw [hdet_eq, show -(-((gn.Γ u.2 * u.1) ^ 2 * gn.D (gn.Γ u.2 * u.1) u.2) *
        (gn.f (gn.Γ u.2 * u.1) u.2).det) =
      (gn.Γ u.2 * u.1) ^ 2 * (gn.D (gn.Γ u.2 * u.1) u.2 * (gn.f (gn.Γ u.2 * u.1) u.2).det) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos (gn.Γ_pos u.2) hu.1.1).le]
    ring
  -- Smoothness and positive definiteness of `qGN gn` on `V_reg`
  have hD_V_sm : ContDiffOn ℝ ∞ (fun u : Plane => gn.D (gn.Γ u.2 * u.1) u.2) V_reg := by
    let R_ls : Set Plane := Ioo (-dc.ε_l) (gn.l₀ + dc.ε_l) ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)
    have hF_sm := dc.F_smooth; have ha_sm := dc.a_smooth; have hf_sm := dc.f_smooth
    have hD_ls : ContDiffOn ℝ ∞ (fun p : Plane => gn.D p.1 p.2) R_ls := by
      unfold SmoothGaussianNullCollar.D
      exact (((ha_sm 0).mul (((hf_sm 0 0).mul (ha_sm 0)).add ((hf_sm 0 1).mul (ha_sm 1)))).add
        ((ha_sm 1).mul (((hf_sm 1 0).mul (ha_sm 0)).add ((hf_sm 1 1).mul (ha_sm 1))))).sub hF_sm
    refine hD_ls.comp (((hΓ_sm.comp contDiffOn_snd (fun u (hu : u ∈ V_reg) =>
      ⟨by linarith [hm.ε_pos, hu.2.1], by linarith [hm.ε_pos, hu.2.2, hL_eq]⟩)).mul contDiffOn_fst).prodMk contDiffOn_snd) fun u hu => ?_
    have h1 : dc.gn.Γ u.2 * u.1 ≤ dc.gn.l₀ := (hr₀_spec u.1 (Ioo_subset_Icc_self hu.1) u.2 (Ioo_subset_Icc_self hu.2)).1
    have hpos : 0 < dc.gn.Γ u.2 * u.1 := mul_pos (dc.gn.Γ_pos u.2) hu.1.1
    dsimp only [Function.comp_apply]
    exact ⟨⟨by linarith [dc.ε_l_pos], by linarith [dc.ε_l_pos]⟩,
      ⟨by linarith [hm.ε_pos, hu.2.1], by linarith [hm.ε_pos, hu.2.2, hL_eq]⟩⟩
  have hβ_V_sm : ContDiffOn ℝ ∞ (fun u : Plane => gn.β (gn.Γ u.2 * u.1) u.2) V_reg := by
    refine dc.β_smooth.comp (((hΓ_sm.comp contDiffOn_snd (fun u (hu : u ∈ V_reg) =>
      ⟨by linarith [hm.ε_pos, hu.2.1], by linarith [hm.ε_pos, hu.2.2, hL_eq]⟩)).mul contDiffOn_fst).prodMk contDiffOn_snd) fun u hu => ?_
    have h1 : dc.gn.Γ u.2 * u.1 ≤ dc.gn.l₀ := (hr₀_spec u.1 (Ioo_subset_Icc_self hu.1) u.2 (Ioo_subset_Icc_self hu.2)).1
    have hpos : 0 < dc.gn.Γ u.2 * u.1 := mul_pos (dc.gn.Γ_pos u.2) hu.1.1
    dsimp only [Function.comp_apply]
    exact ⟨⟨by linarith [dc.ε_l_pos], by linarith [dc.ε_l_pos]⟩,
      ⟨by linarith [hm.ε_pos, hu.2.1], by linarith [hm.ε_pos, hu.2.2, hL_eq]⟩⟩
  have hη_V_sm : ContDiffOn ℝ ∞ (fun u : Plane => gn.orbitEta u.1 u.2) V_reg := by
    intro u hu
    obtain ⟨W, hW_open, huW, g, hg_sm, hfg⟩ := hη_loc u ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
    have hev : (fun p : Plane => gn.orbitEta p.1 p.2) =ᶠ[𝓝 u] g := by
      filter_upwards [(hV_open.inter hW_open).mem_nhds ⟨hu, huW⟩] with p hp
      exact hfg ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩, hp.2⟩
    exact ((hg_sm.contDiffAt (hW_open.mem_nhds huW)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hqGN_sm : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun u => qGN gn u a b) V_reg := by
    intro a b
    have hD_ne : ∀ u ∈ V_reg, gn.D (gn.Γ u.2 * u.1) u.2 ≠ 0 := fun u hu =>
      (hr₀_spec u.1 (Ioo_subset_Icc_self hu.1) u.2 (Ioo_subset_Icc_self hu.2)).2.ne'
    have hr_ne : ∀ u ∈ V_reg, u.1 ≠ 0 := fun u hu => hu.1.1.ne'
    fin_cases a <;> fin_cases b <;>
      simp only [qGN, Matrix.of_apply]
    · exact contDiffOn_const.div (hD_V_sm.mul (contDiffOn_fst.pow 2))
        (fun u hu => mul_ne_zero (hD_ne u hu) (pow_ne_zero 2 (hr_ne u hu)))
    · exact hη_V_sm.div (hD_V_sm.mul contDiffOn_fst)
        (fun u hu => mul_ne_zero (hD_ne u hu) (hr_ne u hu))
    · exact hη_V_sm.div (hD_V_sm.mul contDiffOn_fst)
        (fun u hu => mul_ne_zero (hD_ne u hu) (hr_ne u hu))
    · exact ((hη_V_sm.pow 2).add (hβ_V_sm.mul hD_V_sm)).div hD_V_sm hD_ne
  have hqGN_pos : ∀ u ∈ V_reg, WeylMap.IsPosDef2 (qGN gn u) := fun u hu =>
    qGN_isPosDef2 gn hu.1.1
      (hr₀_spec u.1 (Ioo_subset_Icc_self hu.1) u.2 (Ioo_subset_Icc_self hu.2)).2
      (gn.β_pos _ ⟨mul_nonneg (gn.Γ_pos u.2).le hu.1.1.le,
        (hr₀_spec u.1 (Ioo_subset_Icc_self hu.1) u.2 (Ioo_subset_Icc_self hu.2)).1⟩
        u.2 (Ioo_subset_Icc_self hu.2))
  -- Apply `section_hodge_const_sign` on `V_reg`!
  obtain ⟨_, hxσ_sm, τ_h, hτ_h, hxσ_hodge, hclosed⟩ :=
    section_hodge_const_sign raw hV_open hV_conn hσ_sm_V hσ_reg hqGN_sm hqGN_pos
      (fun u hu => degCollar_schur_eq_qGN dc hr₀_spec hu.1 hu.2)
  let yσ : Plane → ℝ := fun u => yB S c1 (c1.proj (σ u))
  let xσ : Plane → ℝ := fun u => raw.nhc.xB (c1.proj (σ u))
  -- Identify `partialP 0 yσ`, `partialP 1 yσ`, and `hodgeStar (qGN gn) yσ` on `V_reg`
  have hdyσ_eq : ∀ u ∈ V_reg,
      WeylMap.partialP 0 yσ u = P_fn u ∧ WeylMap.partialP 1 yσ u = u.1 * Ys_fn u := by
    rintro ⟨r, s⟩ ⟨hr, hs⟩
    have hr_cc := Ioo_subset_Icc_self hr
    have hs_cc := Ioo_subset_Icc_self hs
    constructor
    · have h1 := (hasDerivAt_fst_eq_partialP0 hV_open
        (contMDiffOn_iff_contDiffOn.mp ((yB_smooth S c1).comp_contMDiffOn (c1.proj_smooth.comp hσ_sm_V hσ_reg)))
        ⟨hr, hs⟩)
      have h2 : HasDerivAt (fun u => u * Yfn (u, s)) (P_fn (r, s)) r := by
        have hY_d : HasDerivAt (fun u => Yfn (u, s)) (Yr_fn (r, s)) r :=
          (hY_dr r hr_cc s hs_cc).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
        have hm := (hasDerivAt_id r).mul hY_d
        simpa [P_fn, Pi.mul_def] using hm
      have hev : (fun u => yσ (u, s)) =ᶠ[𝓝 r] fun u => u * Yfn (u, s) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
        exact hyσ_eq (u, s) ⟨hu, hs⟩
      exact (h1.congr_of_eventuallyEq hev.symm).unique h2
    · have h1 := (hasDerivAt_snd_eq_partialP1 hV_open
        (contMDiffOn_iff_contDiffOn.mp ((yB_smooth S c1).comp_contMDiffOn (c1.proj_smooth.comp hσ_sm_V hσ_reg)))
        ⟨hr, hs⟩)
      have h2 : HasDerivAt (fun t => r * Yfn (r, t)) (r * Ys_fn (r, s)) s := by
        have hY_d : HasDerivAt (fun t => Yfn (r, t)) (Ys_fn (r, s)) s :=
          (hY_ds r hr_cc s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        exact hY_d.const_mul r
      have hev : (fun t => yσ (r, t)) =ᶠ[𝓝 s] fun t => r * Yfn (r, t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        exact hyσ_eq (r, t) ⟨hr, ht⟩
      exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  have hhodge_eq : ∀ u ∈ V_reg,
      WeylMap.hodgeStar (qGN gn) yσ u 0 = -Q_fn u ∧
      WeylMap.hodgeStar (qGN gn) yσ u 1 = -Sform_fn u := fun u hu => by
    have hr_cc := Ioo_subset_Icc_self hu.1
    have hs_cc := Ioo_subset_Icc_self hu.2
    have hD_pos := (hr₀_spec u.1 hr_cc u.2 hs_cc).2
    have hβ_pos := gn.β_pos _ ⟨mul_nonneg (gn.Γ_pos u.2).le hr_cc.1, (hr₀_spec u.1 hr_cc u.2 hs_cc).1⟩ u.2 hs_cc
    exact hodgeStar_qGN_eq gn hu.1.1 hD_pos hβ_pos (hdyσ_eq u hu).1 (hdyσ_eq u hu).2
  -- Build `hd : gn.CollarHarmonicData`, discharging `y_harmonic` from `hclosed`!
  let hd : gn.CollarHarmonicData :=
    { r₀ := r₀
      r₀_pos := hr₀_pos
      Γr_le := fun r hr s hs => (hr₀_spec r hr s hs).1
      D_pos := fun r hr s hs => (hr₀_spec r hr s hs).2
      Yr := fun r s => Yr_fn (r, s)
      Ys := fun r s => Ys_fn (r, s)
      Yr_cont := hYr_loc.continuousOn
      Ys_cont := hYs_loc.continuousOn
      Y_hasDeriv_r := hY_dr
      Y_hasDeriv_s := hY_ds
      Qs := fun r s => Qs_fn (r, s)
      Sform_r := fun r s => Sform_r_fn (r, s)
      Qs_cont := hQs_loc.continuousOn
      Sform_r_cont := hSform_r_loc.continuousOn
      Q_hasDeriv_s := hQ_ds
      Sform_hasDeriv_r := hSform_dr
      y_harmonic := by
        intro r hr s hs
        have hr_cc := Ioo_subset_Icc_self hr
        have hs_cc := Ioo_subset_Icc_self hs
        have hcl := hclosed (r, s) ⟨hr, hs⟩
        -- Express `partialP 0 (hodgeStar 1)` and `partialP 1 (hodgeStar 0)` via `Sform_r_fn` and `Qs_fn`
        have hSform_at : HasDerivAt (fun u => -Sform_fn (u, s)) (-Sform_r_fn (r, s)) r :=
          ((hSform_dr r hr_cc s hs_cc).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).neg
        have hQ_at : HasDerivAt (fun t => -Q_fn (r, t)) (-Qs_fn (r, s)) s :=
          ((hQ_ds r hr_cc s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).neg
        have hp0_eq : WeylMap.partialP 0 (fun w => WeylMap.hodgeStar (qGN gn) yσ w 1) (r, s) =
            -Sform_r_fn (r, s) := by
          have hev_w : (fun w => WeylMap.hodgeStar (qGN gn) yσ w 1) =ᶠ[𝓝 (r, s)] fun w => -Sform_fn w :=
            Filter.eventually_of_mem (hV_open.mem_nhds ⟨hr, hs⟩) fun w hw => (hhodge_eq w hw).2
          have h1 : WeylMap.partialP 0 (fun w => -Sform_fn w) (r, s) = -Sform_r_fn (r, s) := by
            obtain ⟨W, hW_open, hpW, g, hg_sm, hfg⟩ := hSform_loc (r, s) ⟨hr_cc, hs_cc⟩
            have hev_g : (fun w => -Sform_fn w) =ᶠ[𝓝 (r, s)] fun w => -g w :=
              Filter.eventually_of_mem ((hV_open.inter hW_open).mem_nhds ⟨⟨hr, hs⟩, hpW⟩) fun w hw =>
                congrArg Neg.neg (hfg ⟨⟨Ioo_subset_Icc_self hw.1.1, Ioo_subset_Icc_self hw.1.2⟩, hw.2⟩)
            rw [WeylMap.partialP_congr hev_g]
            have hdg := hasDerivAt_fst_eq_partialP0 hW_open hg_sm.neg hpW
            have hev_r : (fun u => -g (u, s)) =ᶠ[𝓝 r] fun u => -Sform_fn (u, s) := by
              have hpre : {u : ℝ | (u, s) ∈ V_reg ∩ W} ∈ 𝓝 r :=
                (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
                  ((hV_open.inter hW_open).mem_nhds ⟨⟨hr, hs⟩, hpW⟩)
              filter_upwards [hpre] with u hu
              exact congrArg Neg.neg (hfg ⟨⟨Ioo_subset_Icc_self hu.1.1, Ioo_subset_Icc_self hu.1.2⟩, hu.2⟩).symm
            exact (hdg.congr_of_eventuallyEq hev_r.symm).unique hSform_at
          rw [WeylMap.partialP_congr hev_w, h1]
        have hp1_eq : WeylMap.partialP 1 (fun w => WeylMap.hodgeStar (qGN gn) yσ w 0) (r, s) =
            -Qs_fn (r, s) := by
          have hev_w : (fun w => WeylMap.hodgeStar (qGN gn) yσ w 0) =ᶠ[𝓝 (r, s)] fun w => -Q_fn w :=
            Filter.eventually_of_mem (hV_open.mem_nhds ⟨hr, hs⟩) fun w hw => (hhodge_eq w hw).1
          have h1 : WeylMap.partialP 1 (fun w => -Q_fn w) (r, s) = -Qs_fn (r, s) := by
            obtain ⟨W, hW_open, hpW, g, hg_sm, hfg⟩ := hQ_loc (r, s) ⟨hr_cc, hs_cc⟩
            have hev_g : (fun w => -Q_fn w) =ᶠ[𝓝 (r, s)] fun w => -g w :=
              Filter.eventually_of_mem ((hV_open.inter hW_open).mem_nhds ⟨⟨hr, hs⟩, hpW⟩) fun w hw =>
                congrArg Neg.neg (hfg ⟨⟨Ioo_subset_Icc_self hw.1.1, Ioo_subset_Icc_self hw.1.2⟩, hw.2⟩)
            rw [WeylMap.partialP_congr hev_g]
            have hdg := hasDerivAt_snd_eq_partialP1 hW_open hg_sm.neg hpW
            have hev_s : (fun t => -g (r, t)) =ᶠ[𝓝 s] fun t => -Q_fn (r, t) := by
              have hpre : {t : ℝ | (r, t) ∈ V_reg ∩ W} ∈ 𝓝 s :=
                (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
                  ((hV_open.inter hW_open).mem_nhds ⟨⟨hr, hs⟩, hpW⟩)
              filter_upwards [hpre] with t ht
              exact congrArg Neg.neg (hfg ⟨⟨Ioo_subset_Icc_self ht.1.1, Ioo_subset_Icc_self ht.1.2⟩, ht.2⟩).symm
            exact (hdg.congr_of_eventuallyEq hev_s.symm).unique hQ_at
          rw [WeylMap.partialP_congr hev_w, h1]
        have hSform_eq_Qs : Sform_r_fn (r, s) = Qs_fn (r, s) := by linarith
        -- Rewrite the divergence terms via `orbit_harmonic_flux_identity`!
        have hJr_ev :
            (fun u =>
              (Bfn (u, s) / (u * gn.D (gn.Γ s * u) s)) *
                ((gn.D (gn.Γ s * u) s * u ^ 2 * (1 + ηfn (u, s) ^ 2 / Bfn (u, s) ^ 2)) *
                    (Yfn (u, s) + u * Yr_fn (u, s)) +
                  (-gn.D (gn.Γ s * u) s * u * ηfn (u, s) / Bfn (u, s) ^ 2) * (u * Ys_fn (u, s)))) =ᶠ[𝓝 r]
            fun u => -Sform_fn (u, s) := by
          filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
          have hu_cc := Ioo_subset_Icc_self hu
          exact (orbit_harmonic_flux_identity hu.1.ne' (hr₀_spec u hu_cc s hs_cc).2.ne'
            (hB_pos (u, s) ⟨hu_cc, hs_cc⟩).ne').1
        have hJs_ev :
            (fun t =>
              (Bfn (r, t) / (r * gn.D (gn.Γ t * r) t)) *
                ((-gn.D (gn.Γ t * r) t * r * ηfn (r, t) / Bfn (r, t) ^ 2) *
                    (Yfn (r, t) + r * Yr_fn (r, t)) +
                  (gn.D (gn.Γ t * r) t / Bfn (r, t) ^ 2) * (r * Ys_fn (r, t)))) =ᶠ[𝓝 s]
            fun t => Q_fn (r, t) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
          have ht_cc := Ioo_subset_Icc_self ht
          exact (orbit_harmonic_flux_identity hr.1.ne' (hr₀_spec r hr_cc t ht_cc).2.ne'
            (hB_pos (r, t) ⟨hr_cc, ht_cc⟩).ne').2
        dsimp only
        change deriv (fun u =>
          (Bfn (u, s) / (u * gn.D (gn.Γ s * u) s)) *
            ((gn.D (gn.Γ s * u) s * u ^ 2 * (1 + ηfn (u, s) ^ 2 / Bfn (u, s) ^ 2)) *
                (Yfn (u, s) + u * Yr_fn (u, s)) +
              (-gn.D (gn.Γ s * u) s * u * ηfn (u, s) / Bfn (u, s) ^ 2) * (u * Ys_fn (u, s)))) r +
          deriv (fun t =>
            (Bfn (r, t) / (r * gn.D (gn.Γ t * r) t)) *
              ((-gn.D (gn.Γ t * r) t * r * ηfn (r, t) / Bfn (r, t) ^ 2) *
                  (Yfn (r, t) + r * Yr_fn (r, t)) +
                (gn.D (gn.Γ t * r) t / Bfn (r, t) ^ 2) * (r * Ys_fn (r, t)))) s = 0
        rw [hJr_ev.deriv_eq, hJs_ev.deriv_eq, hSform_at.deriv,
          ((hQ_ds r hr_cc s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
        linarith }
  let col : NormalizedCollar := gn.toNormalizedCollar hd
  let hharm : col.Harmonic := gn.toNormalizedCollar_harmonic hd
  -- Identify `xσ = x_H + τ * col.x` on `V_reg` (where `τ = -τ_h ∈ {1, -1}`), then extend to `(0, r₀) × [0, L]`
  let τ : ℝ := -τ_h
  have hτ : τ = 1 ∨ τ = -1 := by rcases hτ_h with h | h <;> simp [τ, h]
  let diffX : Plane → ℝ := fun u => xσ u - τ * col.x u.1 u.2
  have hdiff_r : ∀ r ∈ Ioo 0 r₀, ∀ s ∈ Ioo 0 L, HasDerivAt (fun u => diffX (u, s)) 0 r := by
    intro r hr s hs
    have hxσ_d := hasDerivAt_fst_eq_partialP0 hV_open hxσ_sm (show (r, s) ∈ V_reg from ⟨hr, hs⟩)
    have hcol_d := col.x_hasDeriv_r hr (Ioo_subset_Icc_self hs)
    have hval : WeylMap.partialP 0 xσ (r, s) = τ * col.Q r s := by
      rw [hxσ_hodge (r, s) ⟨hr, hs⟩ 0, (hhodge_eq (r, s) ⟨hr, hs⟩).1]
      change τ_h * -Q_fn (r, s) = -τ_h * Q_fn (r, s); ring
    convert hxσ_d.sub (hcol_d.const_mul τ) using 1
    linarith
  have hdiff_s : ∀ r ∈ Ioo 0 r₀, ∀ s ∈ Ioo 0 L, HasDerivAt (fun t => diffX (r, t)) 0 s := by
    intro r hr s hs
    have hxσ_d := hasDerivAt_snd_eq_partialP1 hV_open hxσ_sm (show (r, s) ∈ V_reg from ⟨hr, hs⟩)
    have hcol_d := NormalizedCollar.x_hasDeriv_s hharm (Ioo_subset_Icc_self hr) hs
    have hval : WeylMap.partialP 1 xσ (r, s) = τ * col.Sform r s := by
      rw [hxσ_hodge (r, s) ⟨hr, hs⟩ 1, (hhodge_eq (r, s) ⟨hr, hs⟩).2]
      change τ_h * -Sform_fn (r, s) = -τ_h * Sform_fn (r, s); ring
    convert hxσ_d.sub (hcol_d.const_mul τ) using 1
    linarith
  let x_H : ℝ := diffX (r₀ / 2, L / 2)
  have hdiff_const : ∀ u ∈ V_reg, diffX u = x_H := by
    rintro ⟨r, s⟩ ⟨hr, hs⟩
    have hconst_r : ∀ r₁ ∈ Ioo 0 r₀, ∀ r₂ ∈ Ioo 0 r₀, diffX (r₁, s) = diffX (r₂, s) := by
      obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun u hu => (hdiff_r u hu s hs).differentiableAt.differentiableWithinAt)
        (fun u hu => (hdiff_r u hu s hs).deriv)
      intro r₁ hr₁ r₂ hr₂; exact (hc r₁ hr₁).trans (hc r₂ hr₂).symm
    have hconst_s : ∀ s₁ ∈ Ioo 0 L, ∀ s₂ ∈ Ioo 0 L, diffX (r₀ / 2, s₁) = diffX (r₀ / 2, s₂) := by
      obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht => (hdiff_s (r₀ / 2) ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩ t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hdiff_s (r₀ / 2) ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩ t ht).deriv)
      intro s₁ hs₁ s₂ hs₂; exact (hc s₁ hs₁).trans (hc s₂ hs₂).symm
    exact (hconst_r r hr (r₀ / 2) ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩).trans
      (hconst_s s hs (L / 2) ⟨half_pos hL_pos, half_lt_self hL_pos⟩)
  let F_col : Plane → Plane := fun u => (col.y u.1 u.2, x_H + τ * col.x u.1 u.2)
  have hF_col_cont : ContinuousOn F_col (Icc 0 r₀ ×ˢ Icc 0 L) :=
    col.y_cont.prodMk (continuousOn_const.add (continuousOn_const.mul (normalizedCollar_x_cont col)))
  have horb_eq_cc : EqOn (fun u => orbitMapRaw raw (σ u)) F_col (Ioo 0 r₀ ×ˢ Icc 0 L) := by
    have heq_V : EqOn (fun u => orbitMapRaw raw (σ u)) F_col V_reg := fun u hu => by
      dsimp only
      rw [orbitMapRaw_eq_on_regular raw (hσ_reg u hu)]
      refine Prod.ext (hyσ_eq u hu) ?_
      change xσ u = x_H + τ * col.x u.1 u.2
      have h1 := hdiff_const u hu
      dsimp only [diffX] at h1
      linarith
    have hlhs_cont : ContinuousOn (fun u => orbitMapRaw raw (σ u)) (Ioo 0 r₀ ×ˢ Icc 0 L) :=
      (orbitMapRaw_continuousOn raw).comp hσ_sm_cc.continuousOn hσ_ext_cc
    have hrhs_cont : ContinuousOn F_col (Ioo 0 r₀ ×ˢ Icc 0 L) :=
      hF_col_cont.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
    refine Set.EqOn.of_subset_closure heq_V hlhs_cont hrhs_cont
      (prod_mono Subset.rfl Ioo_subset_Icc_self) ?_
    rw [closure_prod_eq, closure_Ioo hL_pos.ne]
    exact prod_mono subset_closure Subset.rfl
  -- 1. Horizon limit: every `q : S.H` approaches `(0, x_H)` along `S.exterior`
  have hhorizon_lim : ∀ q : S.H,
      Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_H)) := by
    intro q
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- Compactness on `{0} × [0, L]` yields `δ_r ∈ (0, r₀)` with `dist (F_col (r, s)) (0, x_H) < ε`
    have hF0 : ∀ s ∈ Icc 0 L, F_col (0, s) = (0, x_H) := fun s _ => by
      simp [F_col, NormalizedCollar.y, NormalizedCollar.x]
    have hF_uc : UniformContinuousOn F_col (Icc 0 r₀ ×ˢ Icc 0 L) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_col_cont
    obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp hF_uc ε hε
    let δ_r : ℝ := min (δ_u / 2) (r₀ / 2)
    have hδr_pos : 0 < δ_r := lt_min (half_pos hδu_pos) (half_pos hr₀_pos)
    have hF_near : ∀ r ∈ Ioo 0 δ_r, ∀ s ∈ Icc 0 L, dist (F_col (r, s)) (0, x_H) < ε := by
      intro r hr s hs
      rw [← hF0 s hs]
      refine hδu (r, s) ⟨⟨hr.1.le, hr.2.le.trans ((min_le_right _ _).trans (half_lt_self hr₀_pos).le)⟩, hs⟩
        (0, s) ⟨⟨le_rfl, hr₀_pos.le⟩, hs⟩ ?_
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simp only [Real.dist_eq, sub_zero, abs_of_pos hr.1]
                calc r < δ_r := hr.2
                  _ ≤ δ_u / 2 := min_le_left _ _
                  _ < δ_u := half_lt_self hδu_pos,
        by simp [hδu_pos]⟩
    -- Positive lower bound `m_Γ` for `gn.Γ` on `[0, L]`
    obtain ⟨s_min, hs_min, hmin_Γ⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, ⟨le_rfl, hL_pos.le⟩⟩ gn.Γ_cont
    let m_Γ : ℝ := gn.Γ s_min
    have hmΓ_pos : 0 < m_Γ := gn.Γ_pos s_min
    let δ_l : ℝ := m_Γ * δ_r / 2
    have hδl_pos : 0 < δ_l := half_pos (mul_pos hmΓ_pos hδr_pos)
    obtain ⟨U, hU_open, hqU, hU_cov⟩ := dc.collar_nhds q δ_l hδl_pos 1 one_pos
    refine Filter.eventually_of_mem
      (inter_mem (nhdsWithin_le_nhds (hU_open.mem_nhds hqU)) self_mem_nhdsWithin) ?_
    rintro p ⟨hpU, hp_ext⟩
    obtain ⟨l, hl, s, hs, _, t, θ₁, θ₂, hp_eq⟩ := hU_cov p ⟨hpU, hp_ext⟩
    have hs_L : s ∈ Icc 0 L := by rwa [hL_eq]
    let r : ℝ := l / gn.Γ s
    have hr_pos : 0 < r := div_pos hl.1 (gn.Γ_pos s)
    have hr_lt : r < δ_r := by
      have hΓ_ge : m_Γ ≤ gn.Γ s := hmin_Γ hs_L
      have hl_lt : l < δ_l := lt_of_lt_of_le hl.2 (min_le_left _ _)
      rw [div_lt_iff₀ (gn.Γ_pos s)]
      calc l < m_Γ * δ_r / 2 := hl_lt
        _ < m_Γ * δ_r := half_lt_self (mul_pos hmΓ_pos hδr_pos)
        _ ≤ gn.Γ s * δ_r := mul_le_mul_of_nonneg_right hΓ_ge hδr_pos.le
        _ = δ_r * gn.Γ s := mul_comm _ _
    have hr_lt_r0 : r < r₀ := hr_lt.trans_le ((min_le_right _ _).trans (half_lt_self hr₀_pos).le)
    have hσ_eq : dc.collarSec l s = σ (r, s) := by
      dsimp only [σ, r]; rw [mul_div_cancel₀ l (gn.Γ_pos s).ne']
    have hcol_ext : σ (r, s) ∈ S.exterior := hσ_ext_cc (r, s) ⟨⟨hr_pos, hr_lt_r0⟩, hs_L⟩
    have horb_p : orbitMapRaw raw p = F_col (r, s) := by
      rw [← hp_eq, hσ_eq, orbitMapRaw_station raw t (axialFlow_mem_exterior S θ₁ θ₂ hcol_ext),
        orbitMapRaw_axial raw θ₁ θ₂ hcol_ext]
      exact horb_eq_cc ⟨⟨hr_pos, hr_lt_r0⟩, hs_L⟩
    rw [horb_p]
    exact hF_near r ⟨hr_pos, hr_lt⟩ s hs_L
  -- 2. Non-corner and stabilizer properties along `dc.collarSec l 0` and `dc.collarSec l L` for small `l > 0`
  obtain ⟨hf00_ne, hf0L_ne⟩ := degCollar_f_nonzero_poles dc
  have hcol_f_nz : ∃ l_nz > 0, l_nz ≤ gn.l₀ ∧
      ∀ l ∈ Ioo 0 l_nz, gn.f l 0 ≠ 0 ∧ gn.f l L ≠ 0 := by
    have hf0_cont : ContinuousAt (fun l => gn.f l 0) 0 :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
        ContinuousAt.comp (f := fun l : ℝ => (l, (0 : ℝ)))
          ((dc.f_smooth i j).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
            (show ((0 : ℝ), (0 : ℝ)) ∈ Ioo (-dc.ε_l) (gn.l₀ + dc.ε_l) ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε) from
              ⟨⟨by linarith [dc.ε_l_pos], by linarith [gn.l₀_pos, dc.ε_l_pos]⟩,
               ⟨by linarith [hm.ε_pos], by linarith [hm.L_H_pos, hm.ε_pos]⟩⟩))).continuousAt
          (continuous_id.prodMk continuous_const).continuousAt
    have hfL_cont : ContinuousAt (fun l => gn.f l L) 0 :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
        ContinuousAt.comp (f := fun l : ℝ => (l, L))
          ((dc.f_smooth i j).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
            (show ((0 : ℝ), L) ∈ Ioo (-dc.ε_l) (gn.l₀ + dc.ε_l) ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε) from
              ⟨⟨by linarith [dc.ε_l_pos], by linarith [gn.l₀_pos, dc.ε_l_pos]⟩,
               ⟨by linarith [hm.ε_pos, hL_pos], by linarith [hm.ε_pos, hL_eq]⟩⟩))).continuousAt
          (continuous_id.prodMk continuous_const).continuousAt
    have hev0 := hf0_cont.eventually_ne hf00_ne
    have hevL := hfL_cont.eventually_ne (by rwa [hL_eq])
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev0.and hevL)
    refine ⟨min (δ / 2) gn.l₀, lt_min (half_pos hδ_pos) gn.l₀_pos, min_le_right _ _, fun l hl => ?_⟩
    exact hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hl.1]
      exact hl.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le) |> fun _ =>
        (hl.2.trans_le (min_le_left _ _)).trans (half_lt_self hδ_pos))
  obtain ⟨l_nz, hl_nz_pos, hl_nz_le, hl_nz⟩ := hcol_f_nz
  -- Helper: from `gn.f l s ≠ 0` and `gn.f l s *ᵥ ![v.1, v.2] = 0` at `s ∈ {0, L}` (`l ∈ (0, gn.l₀]`),
  -- deduce `¬(Φ₁ = 0 ∧ Φ₂ = 0)` and `(v.1 : ℝ) • Φ₁ + (v.2 : ℝ) • Φ₂ = 0`.
  have haxis_props : ∀ (l : ℝ), l ∈ Ioc 0 gn.l₀ → ∀ (s : ℝ), s ∈ Icc 0 L →
      ∀ (v : ℤ × ℤ), gn.f l s ≠ 0 → gn.f l s *ᵥ ![(v.1 : ℝ), (v.2 : ℝ)] = 0 →
      ¬(S.Φ₁ (dc.collarSec l s) = 0 ∧ S.Φ₂ (dc.collarSec l s) = 0) ∧
      (v.1 : ℝ) • S.Φ₁ (dc.collarSec l s) + (v.2 : ℝ) • S.Φ₂ (dc.collarSec l s) = 0 := by
    intro l hl s hs v hf_ne hker
    let p := dc.collarSec l s
    have hp_ext : p ∈ S.exterior := dc.collarSec_mem_exterior l hl s (by rwa [← hL_eq])
    have hgram := dc.collar_gram l ⟨hl.1.le, hl.2⟩ s (by rwa [← hL_eq])
    dsimp only at hgram
    -- Lower-right 2×2 block of `BΩᵀ * G * BΩ` equals lower-right 2×2 block of `G` and equals `gn.f l s`!
    have hf_eq_G : ∀ i j : Fin 2, gn.f l s i j = S.killingGram p i.succ j.succ := by
      intro i j
      fin_cases i <;> fin_cases j
      · have h1 := congrFun (congrFun hgram 1) 1
        simp [corotatingGram, Matrix.mul_apply, Fin.sum_univ_three] at h1
        exact h1.symm
      · have h1 := congrFun (congrFun hgram 1) 2
        simp [corotatingGram, Matrix.mul_apply, Fin.sum_univ_three] at h1
        exact h1.symm
      · have h1 := congrFun (congrFun hgram 2) 1
        simp [corotatingGram, Matrix.mul_apply, Fin.sum_univ_three] at h1
        exact h1.symm
      · have h1 := congrFun (congrFun hgram 2) 2
        simp [corotatingGram, Matrix.mul_apply, Fin.sum_univ_three] at h1
        exact h1.symm
    constructor
    · rintro ⟨h1, h2⟩
      apply hf_ne
      ext i j
      rw [hf_eq_G i j]
      fin_cases i <;> fin_cases j
      · change S.g.form p (S.Φ₁ p) (S.Φ₁ p) = 0; dsimp only [p]; rw [h1, map_zero]
      · change S.g.form p (S.Φ₁ p) (S.Φ₂ p) = 0; dsimp only [p]; rw [h1, S.g.symmetric, map_zero]
      · change S.g.form p (S.Φ₂ p) (S.Φ₁ p) = 0; dsimp only [p]; rw [h2, S.g.symmetric, map_zero]
      · change S.g.form p (S.Φ₂ p) (S.Φ₂ p) = 0; dsimp only [p]; rw [h2, map_zero]
    · by_contra hV_ne
      obtain ⟨t, ht_sl, _⟩ := S.slice_meets_orbits p hp_ext
      let p' := S.stationFlow t p
      have hp'_ext : p' ∈ S.exterior := stationFlow_mem_exterior S t hp_ext
      have hV'_ne : (v.1 : ℝ) • S.Φ₁ p' + (v.2 : ℝ) • S.Φ₂ p' ≠ 0 := by
        intro h0
        apply hV_ne
        have hpush := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (-t)) p') h0
        rw [map_add, map_smul, map_smul, map_zero] at hpush
        have h1 := mfderiv_stationFlow_killingVec S (-t) p' 1
        have h2 := mfderiv_stationFlow_killingVec S (-t) p' 2
        have hp_back : S.stationFlow (-t) p' = p := by
          dsimp only [p']; rw [← S.station_add, neg_add_cancel, S.station_zero]
        change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (-t)) p' (S.Φ₁ p') = S.Φ₁ (S.stationFlow (-t) p') at h1
        change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (-t)) p' (S.Φ₂ p') = S.Φ₂ (S.stationFlow (-t) p') at h2
        rw [h1, h2, hp_back] at hpush
        exact hpush
      have hpos := axial_tangent_spacelike_on_slice S ht_sl hp'_ext (v.1 : ℝ) (v.2 : ℝ) hV'_ne
      -- Compute `S.g.form p' (...) (...) = S.g.form p (...) (...) = ![v.1, v.2] ⬝ᵥ (gn.f l s *ᵥ ![v.1, v.2]) = 0`
      have hnorm_eq : S.g.form p' ((v.1 : ℝ) • S.Φ₁ p' + (v.2 : ℝ) • S.Φ₂ p')
          ((v.1 : ℝ) • S.Φ₁ p' + (v.2 : ℝ) • S.Φ₂ p') =
          (![(v.1 : ℝ), (v.2 : ℝ)] : Fin 2 → ℝ) ⬝ᵥ (gn.f l s *ᵥ ![(v.1 : ℝ), (v.2 : ℝ)]) := by
        have hG_eq : S.killingGram p' = S.killingGram p := killingGram_station S t p
        have h11 : S.g.form p' (S.Φ₁ p') (S.Φ₁ p') = gn.f l s 0 0 := by
          rw [hf_eq_G 0 0, ← hG_eq]; rfl
        have h12 : S.g.form p' (S.Φ₁ p') (S.Φ₂ p') = gn.f l s 0 1 := by
          rw [hf_eq_G 0 1, ← hG_eq]; rfl
        have h21 : S.g.form p' (S.Φ₂ p') (S.Φ₁ p') = gn.f l s 1 0 := by
          rw [hf_eq_G 1 0, ← hG_eq]; rfl
        have h22 : S.g.form p' (S.Φ₂ p') (S.Φ₂ p') = gn.f l s 1 1 := by
          rw [hf_eq_G 1 1, ← hG_eq]; rfl
        have hlin : S.g.form p' ((v.1 : ℝ) • S.Φ₁ p' + (v.2 : ℝ) • S.Φ₂ p')
            ((v.1 : ℝ) • S.Φ₁ p' + (v.2 : ℝ) • S.Φ₂ p') =
            (v.1 : ℝ) * ((v.1 : ℝ) * S.g.form p' (S.Φ₁ p') (S.Φ₁ p') +
              (v.2 : ℝ) * S.g.form p' (S.Φ₁ p') (S.Φ₂ p')) +
            (v.2 : ℝ) * ((v.1 : ℝ) * S.g.form p' (S.Φ₂ p') (S.Φ₁ p') +
              (v.2 : ℝ) * S.g.form p' (S.Φ₂ p') (S.Φ₂ p')) := by
          have hL : ∀ w, S.g.form p' ((v.1 : ℝ) • S.Φ₁ p' + (v.2 : ℝ) • S.Φ₂ p') w =
              (v.1 : ℝ) * S.g.form p' (S.Φ₁ p') w + (v.2 : ℝ) * S.g.form p' (S.Φ₂ p') w := fun w => by
            rw [S.g.symmetric, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
              S.g.symmetric p' w (S.Φ₁ p'), S.g.symmetric p' w (S.Φ₂ p')]
          rw [hL, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
          simp only [smul_eq_mul]
        rw [hlin, h11, h12, h21, h22]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hnorm_eq, hker, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
  -- 3. Axis germs and adjacent non-corner rod points via `col.horizon_collapse_and_axes hharm`
  obtain ⟨_, _, ⟨rR, hrR, _, _, _, hxR_pos, _, _⟩, ⟨rL, hrL, _, _, _, hxL_neg, _, _⟩⟩ :=
    NormalizedCollar.horizon_collapse_and_axes hharm
  -- Pole limit of `S.sliceCollar.map (ρ, hm.γ 0)` and `S.sliceCollar.map (ρ, hm.γ L_H)` as `ρ → 0⁺`
  have hcol_tend_0 : Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2)
      (𝓝[>] (0 : ℝ)) (𝓝 x_H) := by
    have hmap_tend : Tendsto (fun ρ => S.sliceCollar.map (ρ, hm.γ 0))
        (𝓝[>] (0 : ℝ)) (nhdsWithin (S.horizonEmb (hm.γ 0)) S.exterior) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun ρ => S.sliceCollar.map (ρ, hm.γ 0)) 0 :=
          (S.sliceCollar.embedded.isEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
        simpa [S.sliceCollar_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        exact S.sliceCollar_pos_mem_exterior ρ (hm.γ 0) hρ
    exact (continuous_snd.continuousAt.tendsto.comp (hhorizon_lim (hm.γ 0))).comp hmap_tend
  have hcol_tend_L : Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ hm.L_H))).2)
      (𝓝[>] (0 : ℝ)) (𝓝 x_H) := by
    have hmap_tend : Tendsto (fun ρ => S.sliceCollar.map (ρ, hm.γ hm.L_H))
        (𝓝[>] (0 : ℝ)) (nhdsWithin (S.horizonEmb (hm.γ hm.L_H)) S.exterior) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun ρ => S.sliceCollar.map (ρ, hm.γ hm.L_H)) 0 :=
          (S.sliceCollar.embedded.isEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
        simpa [S.sliceCollar_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        exact S.sliceCollar_pos_mem_exterior ρ (hm.γ hm.L_H) hρ
    exact (continuous_snd.continuousAt.tendsto.comp (hhorizon_lim (hm.γ hm.L_H))).comp hmap_tend
  -- Sign of `(orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2 - x_H` for small `ρ > 0`
  have hpole_sign_0 : ∃ ρ₀ > 0, ∀ ρ ∈ Ioo 0 ρ₀,
      0 < τ * ((orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2 - x_H) := by
    let δ₀ : ℝ := gn.Γ 0 * rR / 2
    have hδ₀_pos : 0 < δ₀ := half_pos (mul_pos (gn.Γ_pos 0) hrR.1)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := dc.sliceCollar_pole_left δ₀ hδ₀_pos
    refine ⟨ρ₀, hρ₀_pos, fun ρ hρ => ?_⟩
    obtain ⟨l, hl, t, θ₁, θ₂, hEq⟩ := hρ₀ ρ hρ
    let r := l / gn.Γ 0
    have hr_pos : 0 < r := div_pos hl.1 (gn.Γ_pos 0)
    have hr_lt_rR : r < rR := by
      rw [div_lt_iff₀ (gn.Γ_pos 0)]
      have h1 : l < gn.Γ 0 * rR / 2 := lt_of_lt_of_le hl.2 (min_le_left _ _)
      linarith [half_lt_self (mul_pos (gn.Γ_pos 0) hrR.1)]
    have hr_lt_r0 : r < r₀ := hr_lt_rR.trans_le hrR.2
    have hσ_eq : dc.collarSec l 0 = σ (r, 0) := by
      dsimp only [σ, r]; rw [mul_div_cancel₀ l (gn.Γ_pos 0).ne']
    have hcol_ext : σ (r, 0) ∈ S.exterior := hσ_ext_cc (r, 0) ⟨⟨hr_pos, hr_lt_r0⟩, ⟨le_rfl, hL_pos.le⟩⟩
    have horb : orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0)) = F_col (r, 0) := by
      rw [← hEq, hσ_eq, orbitMapRaw_station raw t (axialFlow_mem_exterior S θ₁ θ₂ hcol_ext),
        orbitMapRaw_axial raw θ₁ θ₂ hcol_ext]
      exact horb_eq_cc ⟨⟨hr_pos, hr_lt_r0⟩, ⟨le_rfl, hL_pos.le⟩⟩
    rw [horb]
    change 0 < τ * ((x_H + τ * col.x r 0) - x_H)
    have hτ_sq : τ * τ = 1 := by rcases hτ with h | h <;> simp [h]
    have hsimp : τ * ((x_H + τ * col.x r 0) - x_H) = col.x r 0 := by
      calc τ * ((x_H + τ * col.x r 0) - x_H) = (τ * τ) * col.x r 0 := by ring
        _ = col.x r 0 := by rw [hτ_sq, one_mul]
    rw [hsimp]
    exact hxR_pos r ⟨hr_pos, hr_lt_rR⟩
  have hpole_sign_L : ∃ ρ₀ > 0, ∀ ρ ∈ Ioo 0 ρ₀,
      τ * ((orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ hm.L_H))).2 - x_H) < 0 := by
    let δ₀ : ℝ := gn.Γ L * rL / 2
    have hδ₀_pos : 0 < δ₀ := half_pos (mul_pos (gn.Γ_pos L) hrL.1)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := dc.sliceCollar_pole_right δ₀ hδ₀_pos
    refine ⟨ρ₀, hρ₀_pos, fun ρ hρ => ?_⟩
    obtain ⟨l, hl, t, θ₁, θ₂, hEq⟩ := hρ₀ ρ hρ
    let r := l / gn.Γ L
    have hr_pos : 0 < r := div_pos hl.1 (gn.Γ_pos L)
    have hr_lt_rL : r < rL := by
      rw [div_lt_iff₀ (gn.Γ_pos L)]
      have h1 : l < gn.Γ L * rL / 2 := lt_of_lt_of_le hl.2 (min_le_left _ _)
      linarith [half_lt_self (mul_pos (gn.Γ_pos L) hrL.1)]
    have hr_lt_r0 : r < r₀ := hr_lt_rL.trans_le hrL.2
    have hσ_eq : dc.collarSec l hm.L_H = σ (r, L) := by
      dsimp only [σ, r]; rw [← hL_eq, mul_div_cancel₀ l (gn.Γ_pos L).ne']
    have hcol_ext : σ (r, L) ∈ S.exterior := hσ_ext_cc (r, L) ⟨⟨hr_pos, hr_lt_r0⟩, ⟨hL_pos.le, le_rfl⟩⟩
    have horb : orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ hm.L_H)) = F_col (r, L) := by
      rw [← hEq, hσ_eq, orbitMapRaw_station raw t (axialFlow_mem_exterior S θ₁ θ₂ hcol_ext),
        orbitMapRaw_axial raw θ₁ θ₂ hcol_ext]
      exact horb_eq_cc ⟨⟨hr_pos, hr_lt_r0⟩, ⟨hL_pos.le, le_rfl⟩⟩
    rw [horb]
    change τ * ((x_H + τ * col.x r L) - x_H) < 0
    have hτ_sq : τ * τ = 1 := by rcases hτ with h | h <;> simp [h]
    have hsimp : τ * ((x_H + τ * col.x r L) - x_H) = col.x r L := by
      calc τ * ((x_H + τ * col.x r L) - x_H) = (τ * τ) * col.x r L := by ring
        _ = col.x r L := by rw [hτ_sq, one_mul]
    rw [hsimp]
    exact hxL_neg r ⟨hr_pos, hr_lt_rL⟩
  -- For any `η > 0`, pick a small `r_s > 0` yielding `p0 = σ (r_s, 0)` and `p1 = σ (r_s, L)`
  have hadj_pts : ∀ η > 0, ∃ r_s ∈ Ioo 0 r₀,
      r_s < rR ∧ r_s < rL ∧
      gn.Γ 0 * r_s < l_nz ∧ gn.Γ L * r_s < l_nz ∧
      0 < col.x r_s 0 ∧ col.x r_s 0 < η ∧
      -η < col.x r_s L ∧ col.x r_s L < 0 := by
    intro η hη
    have hc0 : ContinuousWithinAt (fun u => col.x u 0) (Icc 0 r₀) 0 :=
      (col.x_cont_r ⟨le_rfl, hL_pos.le⟩) 0 ⟨le_rfl, hr₀_pos.le⟩
    have hcL : ContinuousWithinAt (fun u => col.x u L) (Icc 0 r₀) 0 :=
      (col.x_cont_r ⟨hL_pos.le, le_rfl⟩) 0 ⟨le_rfl, hr₀_pos.le⟩
    have hx00 : col.x 0 0 = 0 := by simp [NormalizedCollar.x]
    have hx0L : col.x 0 L = 0 := by simp [NormalizedCollar.x]
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hc0 η hη
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hcL η hη
    let r_s : ℝ := min (min (min (rR / 2) (rL / 2)) (min (δ₁ / 2) (δ₂ / 2)))
      (min (l_nz / (2 * gn.Γ 0)) (l_nz / (2 * gn.Γ L)))
    have hrs_pos : 0 < r_s :=
      lt_min (lt_min (lt_min (half_pos hrR.1) (half_pos hrL.1)) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)))
        (lt_min (div_pos hl_nz_pos (mul_pos two_pos (gn.Γ_pos 0)))
          (div_pos hl_nz_pos (mul_pos two_pos (gn.Γ_pos L))))
    have hrs_lt_rR : r_s < rR :=
      lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) (half_lt_self hrR.1)
    have hrs_lt_rL : r_s < rL :=
      lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) (half_lt_self hrL.1)
    have hrs_lt_r0 : r_s < r₀ := hrs_lt_rR.trans_le hrR.2
    have hrs_lt_δ₁ : r_s < δ₁ :=
      lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hδ₁_pos)
    have hrs_lt_δ₂ : r_s < δ₂ :=
      lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hδ₂_pos)
    have hΓ0_lt : gn.Γ 0 * r_s < l_nz := by
      have hle : r_s ≤ l_nz / (2 * gn.Γ 0) := (min_le_right _ _).trans (min_le_left _ _)
      calc gn.Γ 0 * r_s ≤ gn.Γ 0 * (l_nz / (2 * gn.Γ 0)) := mul_le_mul_of_nonneg_left hle (gn.Γ_pos 0).le
        _ = l_nz / 2 := by field_simp [(gn.Γ_pos 0).ne']
        _ < l_nz := half_lt_self hl_nz_pos
    have hΓL_lt : gn.Γ L * r_s < l_nz := by
      have hle : r_s ≤ l_nz / (2 * gn.Γ L) := (min_le_right _ _).trans (min_le_right _ _)
      calc gn.Γ L * r_s ≤ gn.Γ L * (l_nz / (2 * gn.Γ L)) := mul_le_mul_of_nonneg_left hle (gn.Γ_pos L).le
        _ = l_nz / 2 := by field_simp [(gn.Γ_pos L).ne']
        _ < l_nz := half_lt_self hl_nz_pos
    have h1 := hδ₁ ⟨hrs_pos.le, hrs_lt_r0.le⟩ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hrs_pos])
    have h2 := hδ₂ ⟨hrs_pos.le, hrs_lt_r0.le⟩ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hrs_pos])
    rw [Real.dist_eq, hx00, sub_zero] at h1
    rw [Real.dist_eq, hx0L, sub_zero] at h2
    exact ⟨r_s, ⟨hrs_pos, hrs_lt_r0⟩, hrs_lt_rR, hrs_lt_rL, hΓ0_lt, hΓL_lt,
      hxR_pos r_s ⟨hrs_pos, hrs_lt_rR⟩, (abs_lt.mp h1).2, (abs_lt.mp h2).1, hxL_neg r_s ⟨hrs_pos, hrs_lt_rL⟩⟩
  -- Assemble the coupled disjunction on `τ = -1` (Branch 1) vs `τ = 1` (Branch 2)
  refine ⟨x_H, hhorizon_lim, ?_⟩
  rcases hτ with hτ1 | hτm1
  · -- `τ = 1`: `s = 0` goes to `End.right.germ x_H` (stabilizer `vL_hor`), `s = L_H` goes to `End.left.germ x_H` (`vR_hor`)
    refine Or.inr ⟨?_, ?_, ?_⟩
    · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcol_tend_0 ?_
      obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := hpole_sign_0
      filter_upwards [Ioo_mem_nhdsGT hρ₀_pos] with ρ hρ
      have h := hρ₀ ρ hρ; rw [hτ1, one_mul] at h
      show x_H < (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2; linarith
    · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcol_tend_L ?_
      obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := hpole_sign_L
      filter_upwards [Ioo_mem_nhdsGT hρ₀_pos] with ρ hρ
      have h := hρ₀ ρ hρ; rw [hτ1, one_mul] at h
      show (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ hm.L_H))).2 < x_H; linarith
    · intro η hη
      obtain ⟨r_s, hrs, _, _, hΓ0_lt, hΓL_lt, hx0_pos, hx0_lt, hxL_gt, hxL_neg⟩ := hadj_pts η hη
      let pR := σ (r_s, 0)
      let pL := σ (r_s, L)
      have hpR_ext : pR ∈ S.exterior := hσ_ext_cc (r_s, 0) ⟨hrs, ⟨le_rfl, hL_pos.le⟩⟩
      have hpL_ext : pL ∈ S.exterior := hσ_ext_cc (r_s, L) ⟨hrs, ⟨hL_pos.le, le_rfl⟩⟩
      have horbR : orbitMapRaw raw pR = (0, x_H + col.x r_s 0) := by
        have h : orbitMapRaw raw pR = F_col (r_s, 0) :=
          horb_eq_cc (show (r_s, (0 : ℝ)) ∈ Ioo 0 r₀ ×ˢ Icc 0 L from ⟨hrs, ⟨le_rfl, hL_pos.le⟩⟩)
        rw [h]
        exact Prod.ext (col.y_axis_left (Ioo_subset_Icc_self hrs)) (by dsimp only [F_col]; rw [hτ1, one_mul])
      have horbL : orbitMapRaw raw pL = (0, x_H + col.x r_s L) := by
        have h : orbitMapRaw raw pL = F_col (r_s, L) :=
          horb_eq_cc (show (r_s, L) ∈ Ioo 0 r₀ ×ˢ Icc 0 L from ⟨hrs, ⟨hL_pos.le, le_rfl⟩⟩)
        rw [h]
        exact Prod.ext (col.y_axis_right (Ioo_subset_Icc_self hrs)) (by dsimp only [F_col]; rw [hτ1, one_mul])
      have hl0_mem : gn.Γ 0 * r_s ∈ Ioc 0 gn.l₀ := ⟨mul_pos (gn.Γ_pos 0) hrs.1, hΓ0_lt.le.trans hl_nz_le⟩
      have hlL_mem : gn.Γ L * r_s ∈ Ioc 0 gn.l₀ := ⟨mul_pos (gn.Γ_pos L) hrs.1, hΓL_lt.le.trans hl_nz_le⟩
      have hpR_notreg : pR ∉ regularExterior S := by
        intro hr
        have h := (dc.collarSec_regular_iff _ hl0_mem 0 ⟨le_rfl, hm.L_H_pos.le⟩).mp hr
        exact lt_irrefl 0 h.1
      have hpL_notreg : pL ∉ regularExterior S := by
        intro hr
        have h := (dc.collarSec_regular_iff _ hlL_mem hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩).mp (by rwa [← hL_eq])
        exact lt_irrefl hm.L_H h.2
      obtain ⟨hpR_notc, hpR_stab⟩ := haxis_props _ hl0_mem 0 ⟨le_rfl, hL_pos.le⟩ c1.vL_hor
        (hl_nz _ ⟨hl0_mem.1, hΓ0_lt⟩).1 (dc.f_kernel_left _ ⟨hl0_mem.1.le, hl0_mem.2⟩)
      have hkerL : gn.f (gn.Γ L * r_s) L *ᵥ ![(c1.vR_hor.1 : ℝ), (c1.vR_hor.2 : ℝ)] = 0 := by
        have hk := dc.f_kernel_right (gn.Γ L * r_s) ⟨hlL_mem.1.le, hlL_mem.2⟩
        rwa [← hL_eq] at hk
      obtain ⟨hpL_notc, hpL_stab⟩ := haxis_props _ hlL_mem L ⟨hL_pos.le, le_rfl⟩ c1.vR_hor
        (hl_nz _ ⟨hlL_mem.1, hΓL_lt⟩).2 hkerL
      exact ⟨pL, pR, hpL_ext, hpR_ext, by rw [horbL],
        ⟨by rw [horbL]; dsimp only; linarith, by rw [horbL]; dsimp only; linarith⟩,
        by rw [horbR],
        ⟨by rw [horbR]; dsimp only; linarith, by rw [horbR]; dsimp only; linarith⟩,
        hpL_notreg, hpR_notreg, hpL_notc, hpR_notc, hpL_stab, hpR_stab⟩
  · -- `τ = -1`: `s = 0` goes to `End.left.germ x_H` (`vL_hor`), `s = L_H` goes to `End.right.germ x_H` (`vR_hor`)
    refine Or.inl ⟨?_, ?_, ?_⟩
    · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcol_tend_0 ?_
      obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := hpole_sign_0
      filter_upwards [Ioo_mem_nhdsGT hρ₀_pos] with ρ hρ
      have h := hρ₀ ρ hρ; rw [hτm1] at h
      show (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2 < x_H; linarith
    · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcol_tend_L ?_
      obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := hpole_sign_L
      filter_upwards [Ioo_mem_nhdsGT hρ₀_pos] with ρ hρ
      have h := hρ₀ ρ hρ; rw [hτm1] at h
      show x_H < (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ hm.L_H))).2; linarith
    · intro η hη
      obtain ⟨r_s, hrs, _, _, hΓ0_lt, hΓL_lt, hx0_pos, hx0_lt, hxL_gt, hxL_neg⟩ := hadj_pts η hη
      let pL := σ (r_s, 0)
      let pR := σ (r_s, L)
      have hpL_ext : pL ∈ S.exterior := hσ_ext_cc (r_s, 0) ⟨hrs, ⟨le_rfl, hL_pos.le⟩⟩
      have hpR_ext : pR ∈ S.exterior := hσ_ext_cc (r_s, L) ⟨hrs, ⟨hL_pos.le, le_rfl⟩⟩
      have horbL : orbitMapRaw raw pL = (0, x_H - col.x r_s 0) := by
        have h : orbitMapRaw raw pL = F_col (r_s, 0) :=
          horb_eq_cc (show (r_s, (0 : ℝ)) ∈ Ioo 0 r₀ ×ˢ Icc 0 L from ⟨hrs, ⟨le_rfl, hL_pos.le⟩⟩)
        rw [h]; refine Prod.ext (col.y_axis_left (Ioo_subset_Icc_self hrs)) (by dsimp only [F_col]; rw [hτm1]; ring)
      have horbR : orbitMapRaw raw pR = (0, x_H - col.x r_s L) := by
        have h : orbitMapRaw raw pR = F_col (r_s, L) :=
          horb_eq_cc (show (r_s, L) ∈ Ioo 0 r₀ ×ˢ Icc 0 L from ⟨hrs, ⟨hL_pos.le, le_rfl⟩⟩)
        rw [h]; refine Prod.ext (col.y_axis_right (Ioo_subset_Icc_self hrs)) (by dsimp only [F_col]; rw [hτm1]; ring)
      have hl0_mem : gn.Γ 0 * r_s ∈ Ioc 0 gn.l₀ := ⟨mul_pos (gn.Γ_pos 0) hrs.1, hΓ0_lt.le.trans hl_nz_le⟩
      have hlL_mem : gn.Γ L * r_s ∈ Ioc 0 gn.l₀ := ⟨mul_pos (gn.Γ_pos L) hrs.1, hΓL_lt.le.trans hl_nz_le⟩
      have hpL_notreg : pL ∉ regularExterior S := by
        intro hr
        have h := (dc.collarSec_regular_iff _ hl0_mem 0 ⟨le_rfl, hm.L_H_pos.le⟩).mp hr
        exact lt_irrefl 0 h.1
      have hpR_notreg : pR ∉ regularExterior S := by
        intro hr
        have h := (dc.collarSec_regular_iff _ hlL_mem hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩).mp (by rwa [← hL_eq])
        exact lt_irrefl hm.L_H h.2
      obtain ⟨hpL_notc, hpL_stab⟩ := haxis_props _ hl0_mem 0 ⟨le_rfl, hL_pos.le⟩ c1.vL_hor
        (hl_nz _ ⟨hl0_mem.1, hΓ0_lt⟩).1 (dc.f_kernel_left _ ⟨hl0_mem.1.le, hl0_mem.2⟩)
      have hkerL : gn.f (gn.Γ L * r_s) L *ᵥ ![(c1.vR_hor.1 : ℝ), (c1.vR_hor.2 : ℝ)] = 0 := by
        have hk := dc.f_kernel_right (gn.Γ L * r_s) ⟨hlL_mem.1.le, hlL_mem.2⟩
        rwa [← hL_eq] at hk
      obtain ⟨hpR_notc, hpR_stab⟩ := haxis_props _ hlL_mem L ⟨hL_pos.le, le_rfl⟩ c1.vR_hor
        (hl_nz _ ⟨hlL_mem.1, hΓL_lt⟩).2 hkerL
      exact ⟨pL, pR, hpL_ext, hpR_ext, by rw [horbL],
        ⟨by rw [horbL]; dsimp only; linarith, by rw [horbL]; dsimp only; linarith⟩,
        by rw [horbR],
        ⟨by rw [horbR]; dsimp only; linarith, by rw [horbR]; dsimp only; linarith⟩,
        hpL_notreg, hpR_notreg, hpL_notc, hpR_notc, hpL_stab, hpR_stab⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
