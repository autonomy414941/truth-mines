module

public import TruthMines.Results.VacuumBlackLensNonexistence.PolarBounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge 2(c): Overlapping pole-even collar inversion and end-to-end B2 closure

This module closes Bridge 2(c) (`SmoothGaussianNullCollar` + `CollarHarmonicData` →
`ResolvedDegenerateCollar`) and connects Bridges 2(a)–2(d) into a single unconditional
end-to-end B2 theorem yielding both `Weyl.PolarBounds` and `VacuumExterior.puncture`:

1. **1D `C¹` parametric inversion (`exists_c1_param_inv`)** and **compactness strip shrinking
   (`exists_pos_strip_of_edge_pos`)**:
   Elementary, self-contained `C¹` inversion on `[a, b] × [c, d]` with `F_u > 0`, giving
   Lipschitz joint continuity on the closed box and exact continuous partials
   `∂_y u = 1 / F_u`, `∂_p u = -F_p / F_u`.
2. **Smooth radial difference quotient (`smooth_div_by_R_closed`)**:
   FTC division `g(R, t) - g(0, t) = R * ∫₀¹ g_R(u R, t) du` with continuity on the closed
   rectangle `[0, R₀] × [-1, 1]`, producing `ratioSlope` without real analyticity.
3. **Overlapping squared-pole collar inversion (`CollarPoleRegularity.toResolvedCollar`)**:
   - Near the right pole `s = 0` (`u = s² ∈ [0, s_R²]`), two calls to `exists_c1_param_inv`
     invert `(r, u) ↦ (R = r P_*(r, u), τ = 1 - t = u ψ_R(r, u))` smoothly on
     `[0, R₀] × [-δ_t, 1]`, with `u_R(R, t) = (1 - t) / ψ_R`.
   - Near the left pole `s = L` (`w = (L - s)² ∈ [0, (L - s_L)²]`), two calls invert
     `(r, w) ↦ (R = r P_*(r, w), σ = 1 + t = w ψ_L(r, w))` smoothly on `[0, R₀] × [-1, δ_t]`,
     with `w_L(R, t) = (1 + t) / ψ_L`.
   - On the overlap `[-δ_t, δ_t]`, uniqueness of the two 1D inversions proves exact agreement
     `(r_L, L - √w_L) = (r_R, √u_R)`, so all glued functions (`d, c, f`) and their partial
     derivatives are globally `C¹` across `t = 0`.
   - From Bridge 2(a) (`Γ a₀ = kConst`, `D₀ > 0`) and Bridge 2(b) (`X₀² + Y₀² = c_*²`), we
     derive `b = kConst / c_*`, `d = Γ² D / P_*² > 0`, `4 d det f = 1 - t²`, `TwoChartAxialBlock`
     (supporting arbitrary `index(v_L, v_R) ≥ 0`: rings, spheres `S³`, black lenses `L(p, q)`),
     and ALL 8 derivative-compatibility fields of `ResolvedDegenerateCollar`.
4. **End-to-end B2 theorem (`end_to_end_B2_polarBounds_and_puncture`)**:
   Combines Bridges 2(a)–2(d) to derive both `Weyl.PolarBounds w (horizonGenerator Ω) col.profile`
   and `∀ d : End, ∃ G, Tendsto (fun z => w.g (0, z)) (d.germ 0) (𝓝 G)` directly from
   `SmoothGaussianNullCollar`, `CollarHarmonicData`, `CollarPoleRegularity`, and `Weyl.Chart S`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumLens

/-! ## Section 1: Compactness strip shrinking and 1D `C¹` parametric inversion -/

/-- If `g : ℝ → ℝ → ℝ` is continuous on `[0, r₁] × [a, b]` (`0 < r₁, a ≤ b`) and strictly
positive along the edge `{0} × [a, b]`, then there exists `r₂ ∈ (0, r₁]` such that `g > 0`
on the entire closed strip `[0, r₂] × [a, b]`. -/
theorem exists_pos_strip_of_edge_pos {r₁ a b : ℝ} (hr₁ : 0 < r₁) (hab : a ≤ b)
    {g : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 r₁ ×ˢ Icc a b))
    (hg_pos : ∀ s ∈ Icc a b, 0 < g 0 s) :
    ∃ r₂ ∈ Ioc 0 r₁, ∀ r ∈ Icc 0 r₂, ∀ s ∈ Icc a b, 0 < g r s := by
  have hcomp_ab : IsCompact (Icc a b) := isCompact_Icc
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  have h0_cont : ContinuousOn (fun s => g 0 s) (Icc a b) :=
    hg_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨⟨le_rfl, hr₁.le⟩, hs⟩)
  obtain ⟨s₀, hs₀, hmin⟩ := hcomp_ab.exists_isMinOn hne h0_cont
  have hm_pos : 0 < g 0 s₀ := hg_pos s₀ hs₀
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (g 0 s₀ / 2) (half_pos hm_pos)
  set r₂ := min (δ / 2) r₁
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hδ_pos) hr₁
  refine ⟨r₂, ⟨hr₂_pos, min_le_right _ _⟩, fun r hr s hs => ?_⟩
  have hr_le : r ≤ r₁ := hr.2.trans (min_le_right _ _)
  have hdist : dist (r, s) (0, s) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hr.1, max_eq_left hr.1]
    exact hr.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  have hlt := hδ (r, s) ⟨⟨hr.1, hr_le⟩, hs⟩ (0, s) ⟨⟨le_rfl, hr₁.le⟩, hs⟩ hdist
  rw [Real.dist_eq] at hlt
  have hge : g 0 s₀ ≤ g 0 s := hmin hs
  linarith [(abs_lt.mp hlt).1]

/-- Elementary 1D `C¹` parametric inverse theorem on a closed rectangle `[a, b] × [c, d]`:
if `F` is `C¹` with `F_u > 0` everywhere on `[a, b] × [c, d]` and `F(a, p) ≤ y₀ < y₁ ≤ F(b, p)`,
then there exists a unique inverse `u(y, p)` on `[y₀, y₁] × [c, d]` which is jointly continuous
on the closed rectangle and has exact partials `∂_y u = 1 / F_u`, `∂_p u = -F_p / F_u`. -/
theorem exists_c1_param_inv {a b c d y₀ y₁ : ℝ} (hab : a < b) (hcd : c ≤ d) (_hy : y₀ < y₁)
    {F Fu Fp : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) (Icc a b ×ˢ Icc c d))
    (hFu_cont : ContinuousOn (fun z : ℝ × ℝ => Fu z.1 z.2) (Icc a b ×ˢ Icc c d))
    (hFp_cont : ContinuousOn (fun z : ℝ × ℝ => Fp z.1 z.2) (Icc a b ×ˢ Icc c d))
    (hFu_pos : ∀ u ∈ Icc a b, ∀ p ∈ Icc c d, 0 < Fu u p)
    (hF_du : ∀ u ∈ Ioo a b, ∀ p ∈ Icc c d, HasDerivAt (fun s => F s p) (Fu u p) u)
    (hF_dp : ∀ u ∈ Icc a b, ∀ p ∈ Ioo c d, HasDerivAt (fun q => F u q) (Fp u p) p)
    (hleft : ∀ p ∈ Icc c d, F a p ≤ y₀)
    (hright : ∀ p ∈ Icc c d, y₁ ≤ F b p) :
    ∃ u : ℝ → ℝ → ℝ,
      (∀ y ∈ Icc y₀ y₁, ∀ p ∈ Icc c d, u y p ∈ Icc a b ∧ F (u y p) p = y) ∧
      (∀ y ∈ Ioo y₀ y₁, ∀ p ∈ Icc c d, u y p ∈ Ioo a b) ∧
      (∀ y ∈ Icc y₀ y₁, ∀ p ∈ Icc c d, ∀ u' ∈ Icc a b, F u' p = y → u' = u y p) ∧
      ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (Icc y₀ y₁ ×ˢ Icc c d) ∧
      (∀ y ∈ Ioo y₀ y₁, ∀ p ∈ Icc c d,
        HasDerivAt (fun z => u z p) (1 / Fu (u y p) p) y) ∧
      (∀ y ∈ Ioo y₀ y₁, ∀ p ∈ Ioo c d,
        HasDerivAt (fun q => u y q) (-Fp (u y p) p / Fu (u y p) p) p) := by
  -- For each `p ∈ [c, d]`, `s ↦ F s p` is strictly increasing on `[a, b]`.
  have hmono : ∀ p ∈ Icc c d, StrictMonoOn (fun s => F s p) (Icc a b) := fun p hp =>
    strictMonoOn_of_deriv_pos (convex_Icc a b)
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hp⟩))
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hF_du s hs p hp).deriv]
        exact hFu_pos s (Ioo_subset_Icc_self hs) p hp)
  -- Pointwise inverse via `exists_strictMono_inv`.
  have hex : ∀ p : ℝ, p ∈ Icc c d → ∃ g : ℝ → ℝ,
      (∀ y ∈ Icc y₀ y₁, g y ∈ Icc a b ∧ F (g y) p = y) := fun p hp => by
    have hcont_p : ContinuousOn (fun s => F s p) (Icc a b) :=
      hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hp⟩)
    obtain ⟨g, _, _, hmap, _, _, _, hinv⟩ := exists_strictMono_inv hab hcont_p (hmono p hp)
    exact ⟨g, fun y hy =>
      let hy' : y ∈ Icc (F a p) (F b p) := ⟨(hleft p hp).trans hy.1, hy.2.trans (hright p hp)⟩
      ⟨hmap hy', hinv y hy'⟩⟩
  let u : ℝ → ℝ → ℝ := fun y p => if hp : p ∈ Icc c d then Classical.choose (hex p hp) y else a
  have hu_spec : ∀ y ∈ Icc y₀ y₁, ∀ p ∈ Icc c d, u y p ∈ Icc a b ∧ F (u y p) p = y := by
    intro y hy p hp
    simp only [u, hp, ↓reduceDIte]
    exact Classical.choose_spec (hex p hp) y hy
  have hu_uniq : ∀ y ∈ Icc y₀ y₁, ∀ p ∈ Icc c d, ∀ u' ∈ Icc a b, F u' p = y → u' = u y p := by
    intro y hy p hp u' hu' hFu'
    have hmem := (hu_spec y hy p hp).1
    have heq : F u' p = F (u y p) p := hFu'.trans (hu_spec y hy p hp).2.symm
    exact (hmono p hp).injOn hu' hmem heq
  have hu_oo : ∀ y ∈ Ioo y₀ y₁, ∀ p ∈ Icc c d, u y p ∈ Ioo a b := by
    intro y hy p hp
    have hmem := (hu_spec y (Ioo_subset_Icc_self hy) p hp).1
    have hFy := (hu_spec y (Ioo_subset_Icc_self hy) p hp).2
    refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
    · intro h0; rw [← h0] at hFy; linarith [hleft p hp, hy.1]
    · intro h1; rw [h1] at hFy; linarith [hright p hp, hy.2]
  -- Quantitative Lipschitz continuity on `Icc y₀ y₁ ×ˢ Icc c d`.
  have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨zmin, hzmin, hFu_min⟩ := hcomp.exists_isMinOn
    ⟨(a, c), ⟨le_rfl, hab.le⟩, ⟨le_rfl, hcd⟩⟩ hFu_cont
  set m := Fu zmin.1 zmin.2
  have hm_pos : 0 < m := hFu_pos zmin.1 hzmin.1 zmin.2 hzmin.2
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hFp_cont
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM (a, c) ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hcd⟩⟩)
  have hlip : ∀ y ∈ Icc y₀ y₁, ∀ p ∈ Icc c d, ∀ y' ∈ Icc y₀ y₁, ∀ p' ∈ Icc c d,
      |u y' p' - u y p| ≤ (|y' - y| + M * |p' - p|) / m := by
    intro y hy p hp y' hy' p' hp'
    set u1 := u y p
    set u2 := u y' p'
    have hu1 : u1 ∈ Icc a b := (hu_spec y hy p hp).1
    have hu2 : u2 ∈ Icc a b := (hu_spec y' hy' p' hp').1
    have hF1 : F u1 p = y := (hu_spec y hy p hp).2
    have hF2 : F u2 p' = y' := (hu_spec y' hy' p' hp').2
    -- Lower bound `m * |u2 - u1| ≤ |F u2 p - F u1 p|` via MVT.
    have hlow : m * |u2 - u1| ≤ |F u2 p - F u1 p| := by
      rcases lt_trichotomy u1 u2 with hlt | heq | hlt
      · have hcont_u : ContinuousOn (fun s => F s p) (Icc u1 u2) :=
          (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hp⟩)).mono
            (Icc_subset_Icc hu1.1 hu2.2)
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => F s p) (fun s => Fu s p) hlt
          hcont_u (fun s hs => hF_du s ⟨hu1.1.trans_lt hs.1, hs.2.trans_le hu2.2⟩ p hp)
        have hξ_mem : (ξ, p) ∈ Icc a b ×ˢ Icc c d :=
          ⟨⟨hu1.1.trans hξ.1.le, hξ.2.le.trans hu2.2⟩, hp⟩
        have hdiff : F u2 p - F u1 p = Fu ξ p * (u2 - u1) := by
          have hne : u2 - u1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
          exact ((eq_div_iff hne).mp hslope).symm
        rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt),
          abs_of_pos (hFu_pos ξ hξ_mem.1 p hp)]
        exact mul_le_mul_of_nonneg_right (hFu_min hξ_mem) (sub_pos.mpr hlt).le
      · simp [heq]
      · have hcont_u : ContinuousOn (fun s => F s p) (Icc u2 u1) :=
          (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hp⟩)).mono
            (Icc_subset_Icc hu2.1 hu1.2)
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => F s p) (fun s => Fu s p) hlt
          hcont_u (fun s hs => hF_du s ⟨hu2.1.trans_lt hs.1, hs.2.trans_le hu1.2⟩ p hp)
        have hξ_mem : (ξ, p) ∈ Icc a b ×ˢ Icc c d :=
          ⟨⟨hu2.1.trans hξ.1.le, hξ.2.le.trans hu1.2⟩, hp⟩
        have hdiff : F u1 p - F u2 p = Fu ξ p * (u1 - u2) := by
          have hne : u1 - u2 ≠ 0 := sub_ne_zero.mpr hlt.ne'
          exact ((eq_div_iff hne).mp hslope).symm
        rw [abs_sub_comm (F u2 p), abs_sub_comm u2, hdiff, abs_mul,
          abs_of_pos (sub_pos.mpr hlt), abs_of_pos (hFu_pos ξ hξ_mem.1 p hp)]
        exact mul_le_mul_of_nonneg_right (hFu_min hξ_mem) (sub_pos.mpr hlt).le
    -- Upper bound `|F u2 p' - F u2 p| ≤ M * |p' - p|` via MVT.
    have hup : |F u2 p' - F u2 p| ≤ M * |p' - p| := by
      rcases lt_trichotomy p p' with hlt | heq | hlt
      · have hcont_p : ContinuousOn (fun q => F u2 q) (Icc p p') :=
          (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun q hq => ⟨hu2, hq⟩)).mono
            (Icc_subset_Icc hp.1 hp'.2)
        obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun q => F u2 q) (fun q => Fp u2 q) hlt
          hcont_p (fun q hq => hF_dp u2 hu2 q ⟨hp.1.trans_lt hq.1, hq.2.trans_le hp'.2⟩)
        have hη_mem : (u2, η) ∈ Icc a b ×ˢ Icc c d :=
          ⟨hu2, ⟨hp.1.trans hη.1.le, hη.2.le.trans hp'.2⟩⟩
        have hdiff : F u2 p' - F u2 p = Fp u2 η * (p' - p) := by
          have hne : p' - p ≠ 0 := sub_ne_zero.mpr hlt.ne'
          exact ((eq_div_iff hne).mp hslope).symm
        rw [hdiff, abs_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM (u2, η) hη_mem)
          (abs_nonneg _)
      · simp [heq]
      · have hcont_p : ContinuousOn (fun q => F u2 q) (Icc p' p) :=
          (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun q hq => ⟨hu2, hq⟩)).mono
            (Icc_subset_Icc hp'.1 hp.2)
        obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun q => F u2 q) (fun q => Fp u2 q) hlt
          hcont_p (fun q hq => hF_dp u2 hu2 q ⟨hp'.1.trans_lt hq.1, hq.2.trans_le hp.2⟩)
        have hη_mem : (u2, η) ∈ Icc a b ×ˢ Icc c d :=
          ⟨hu2, ⟨hp'.1.trans hη.1.le, hη.2.le.trans hp.2⟩⟩
        have hdiff : F u2 p - F u2 p' = Fp u2 η * (p - p') := by
          have hne : p - p' ≠ 0 := sub_ne_zero.mpr hlt.ne'
          exact ((eq_div_iff hne).mp hslope).symm
        rw [abs_sub_comm (F u2 p'), abs_sub_comm p', hdiff, abs_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM (u2, η) hη_mem)
          (abs_nonneg _)
    have htri : |F u2 p - F u1 p| ≤ |y' - y| + M * |p' - p| := by
      have hsplit : F u2 p - F u1 p = (y' - y) - (F u2 p' - F u2 p) := by rw [hF1, hF2]; ring
      rw [hsplit]
      exact (abs_sub _ _).trans (add_le_add le_rfl hup)
    rw [le_div_iff₀ hm_pos, mul_comm]
    exact hlow.trans htri
  have hu_cont : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (Icc y₀ y₁ ×ˢ Icc c d) := by
    intro ⟨y, p⟩ ⟨hy, hp⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    set K := (1 + M) / m
    have hK_pos : 0 < K := div_pos (by linarith) hm_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨ε / K, div_pos hε hK_pos, fun ⟨y', p'⟩ hdist hmem => ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    rw [Real.dist_eq]
    have h1 := hlip y hy p hp y' hmem.1 p' hmem.2
    have h2 : |y' - y| + M * |p' - p| ≤ (1 + M) * max |y' - y| |p' - p| := by
      have ha : |y' - y| ≤ max |y' - y| |p' - p| := le_max_left _ _
      have hb : |p' - p| ≤ max |y' - y| |p' - p| := le_max_right _ _
      nlinarith
    have h3 : (|y' - y| + M * |p' - p|) / m ≤ K * max |y' - y| |p' - p| := by
      calc (|y' - y| + M * |p' - p|) / m
          ≤ ((1 + M) * max |y' - y| |p' - p|) / m := div_le_div_of_nonneg_right h2 hm_pos.le
        _ = K * max |y' - y| |p' - p| := by dsimp [K]; ring
    have h4 : K * max |y' - y| |p' - p| < ε := by
      have := mul_lt_mul_of_pos_left hdist hK_pos
      rwa [mul_div_cancel₀ _ hK_pos.ne'] at this
    exact h1.trans_lt (h3.trans_lt h4)
  refine ⟨u, hu_spec, hu_oo, hu_uniq, hu_cont, ?_, ?_⟩
  · -- Partial derivative in `y` via `HasDerivAt.of_local_left_inverse`.
    intro y hy p hp
    have hu_in := hu_oo y hy p hp
    have hcont_at : ContinuousAt (fun z => u z p) y :=
      (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun z hz => ⟨hz, hp⟩)).continuousAt (Icc_mem_nhds hy.1 hy.2)
    have hev : ∀ᶠ z in 𝓝 y, F (u z p) p = z := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact (hu_spec z (Ioo_subset_Icc_self hz) p hp).2
    have hd := (hF_du (u y p) hu_in p hp).of_local_left_inverse hcont_at
      (hFu_pos (u y p) (Ioo_subset_Icc_self hu_in) p hp).ne' hev
    simpa [one_div] using hd
  · -- Partial derivative in `p` via MVT difference quotient.
    intro y hy p hp
    have hy_cc := Ioo_subset_Icc_self hy
    have hp_cc := Ioo_subset_Icc_self hp
    set u₀ := u y p
    have hu₀ : u₀ ∈ Ioo a b := hu_oo y hy p hp_cc
    have hFu_at : ContinuousAt (fun z : ℝ × ℝ => Fu z.1 z.2) (u₀, p) :=
      hFu_cont.continuousAt (Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hu₀, hp⟩)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    have hFp_at : ContinuousAt (fun z : ℝ × ℝ => Fp z.1 z.2) (u₀, p) :=
      hFp_cont.continuousAt (Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hu₀, hp⟩)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    have hu_cont_p : ContinuousAt (fun q => u y q) p :=
      (hu_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun q hq => ⟨hy_cc, hq⟩)).continuousAt (Icc_mem_nhds hp.1 hp.2)
    -- Show the difference quotient `(u y q - u₀) / (q - p)` tends to `-Fp u₀ p / Fu u₀ p`.
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    have h1_at : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => -Fp z.1.1 z.1.2) ((u₀, p), (u₀, p)) :=
      (hFp_at.comp (f := Prod.fst) (x := ((u₀, p), (u₀, p))) continuousAt_fst).neg
    have h2_at : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => Fu z.2.1 z.2.2) ((u₀, p), (u₀, p)) :=
      hFu_at.comp (f := Prod.snd) (x := ((u₀, p), (u₀, p))) continuousAt_snd
    have hratio_cont : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => -Fp z.1.1 z.1.2 / Fu z.2.1 z.2.2)
        ((u₀, p), (u₀, p)) :=
      h1_at.div h2_at (hFu_pos u₀ (Ioo_subset_Icc_self hu₀) p hp_cc).ne'
    have hrat_ev := Metric.continuousAt_iff.mp hratio_cont ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hrat_ev
    have hu_ev := Metric.continuousAt_iff.mp hu_cont_p δ₁ hδ₁_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hu_ev
    have hmem_Ioo : Ioo c d ∈ 𝓝 p := isOpen_Ioo.mem_nhds hp
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.mem_nhds_iff.mp hmem_Ioo
    set δ := min δ₁ (min δ₂ δ₃)
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun q hq_dist hq_ne => ?_⟩
    have hq_Ioo : q ∈ Ioo c d := hδ₃ (hq_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hq_cc : q ∈ Icc c d := Ioo_subset_Icc_self hq_Ioo
    have hq_lt1 : dist q p < δ₁ := hq_dist.trans_le (min_le_left _ _)
    have huq_lt1 : dist (u y q) u₀ < δ₁ :=
      hδ₂ (hq_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    set uq := u y q
    have huq_oo : uq ∈ Ioo a b := hu_oo y hy q hq_cc
    have huq_cc : uq ∈ Icc a b := Ioo_subset_Icc_self huq_oo
    have hu₀_cc : u₀ ∈ Icc a b := Ioo_subset_Icc_self hu₀
    have hF_eq : F uq p - F u₀ p = -(F uq q - F uq p) := by
      rw [(hu_spec y hy_cc q hq_cc).2, (hu_spec y hy_cc p hp_cc).2]; ring
    -- Apply MVT in `u` between `u₀` and `uq` (at fixed `p`).
    have hex_ξ : ∃ ξ ∈ Icc a b, dist ξ u₀ < δ₁ ∧ F uq p - F u₀ p = Fu ξ p * (uq - u₀) := by
      rcases lt_trichotomy u₀ uq with hlt | heq | hlt
      · have hcu : ContinuousOn (fun s => F s p) (Icc u₀ uq) :=
          (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hp_cc⟩)).mono
            (Icc_subset_Icc hu₀_cc.1 huq_cc.2)
        obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun s => F s p) (fun s => Fu s p) hlt
          hcu (fun s hs => hF_du s ⟨hu₀_cc.1.trans_lt hs.1, hs.2.trans_le huq_cc.2⟩ p hp_cc)
        refine ⟨ξ, ⟨hu₀_cc.1.trans hξ.1.le, hξ.2.le.trans huq_cc.2⟩, ?_,
          ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl).symm⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)] at huq_lt1
        linarith [hξ.2]
      · exact ⟨u₀, hu₀_cc, by simpa using hδ₁_pos, by simp [heq]⟩
      · have hcu : ContinuousOn (fun s => F s p) (Icc uq u₀) :=
          (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hp_cc⟩)).mono
            (Icc_subset_Icc huq_cc.1 hu₀_cc.2)
        obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun s => F s p) (fun s => Fu s p) hlt
          hcu (fun s hs => hF_du s ⟨huq_cc.1.trans_lt hs.1, hs.2.trans_le hu₀_cc.2⟩ p hp_cc)
        refine ⟨ξ, ⟨huq_cc.1.trans hξ.1.le, hξ.2.le.trans hu₀_cc.2⟩, ?_, ?_⟩
        · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at huq_lt1
          linarith [hξ.1]
        · have h1 := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl
          linarith
    -- Apply MVT in `p` between `p` and `q` (at fixed `uq`).
    have hex_η : ∃ η ∈ Icc c d, dist η p < δ₁ ∧ F uq q - F uq p = Fp uq η * (q - p) := by
      have hne : q ≠ p := hq_ne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hcp : ContinuousOn (fun r => F uq r) (Icc q p) :=
          (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun r hr => ⟨huq_cc, hr⟩)).mono
            (Icc_subset_Icc hq_cc.1 hp_cc.2)
        obtain ⟨η, hη, hsl⟩ := exists_hasDerivAt_eq_slope (fun r => F uq r) (fun r => Fp uq r) hlt
          hcp (fun r hr => hF_dp uq huq_cc r ⟨hq_cc.1.trans_lt hr.1, hr.2.trans_le hp_cc.2⟩)
        refine ⟨η, ⟨hq_cc.1.trans hη.1.le, hη.2.le.trans hp_cc.2⟩, ?_, ?_⟩
        · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hη.2)]
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hq_lt1
          linarith [hη.1]
        · have h1 := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl
          linarith
      · have hcp : ContinuousOn (fun r => F uq r) (Icc p q) :=
          (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun r hr => ⟨huq_cc, hr⟩)).mono
            (Icc_subset_Icc hp_cc.1 hq_cc.2)
        obtain ⟨η, hη, hsl⟩ := exists_hasDerivAt_eq_slope (fun r => F uq r) (fun r => Fp uq r) hlt
          hcp (fun r hr => hF_dp uq huq_cc r ⟨hp_cc.1.trans_lt hr.1, hr.2.trans_le hq_cc.2⟩)
        refine ⟨η, ⟨hp_cc.1.trans hη.1.le, hη.2.le.trans hq_cc.2⟩, ?_,
          ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl).symm⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hη.1)]
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)] at hq_lt1
        linarith [hη.2]
    obtain ⟨ξ, hξ_cc, hξ_dist, hξ_eq⟩ := hex_ξ
    obtain ⟨η, hη_cc, hη_dist, hη_eq⟩ := hex_η
    have hFuξ : Fu ξ p ≠ 0 := (hFu_pos ξ hξ_cc p hp_cc).ne'
    have hqp_ne : q - p ≠ 0 := sub_ne_zero.mpr hq_ne
    have hsl_eq : slope (fun r => u y r) p q = -Fp uq η / Fu ξ p := by
      rw [slope_def_field]
      have hmul : Fu ξ p * (uq - u₀) = -(Fp uq η * (q - p)) := by
        rw [← hξ_eq, hF_eq, hη_eq]
      rw [eq_div_iff hFuξ, div_mul_eq_mul_div, mul_comm _ (Fu ξ p), hmul]
      field_simp [hqp_ne]
    rw [hsl_eq]
    have hdist_pair : dist ((uq, η), (ξ, p)) ((u₀, p), (u₀, p)) < δ₁ := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self]
      exact max_lt (max_lt huq_lt1 hη_dist) (max_lt hξ_dist hδ₁_pos)
    simpa only [] using hδ₁ hdist_pair

/-! ## Section 2: Smooth radial division by `R` on a closed collar rectangle -/

/-- Parametric FTC division by `R` on a closed collar `[0, R₀] × [a, b]`:
if `g, gR` are continuous on `[0, R₀] × [a, b]` and `∂_R g = gR` on `(0, R₀) × (a, b)`, then
`q(R, t) = ∫₀¹ gR(u R, t) du` is continuous on `[0, R₀] × [a, b]` and satisfies
`g R t - g 0 t = R * q R t` everywhere on `[0, R₀] × [a, b]`. -/
theorem smooth_div_by_R_closed {R₀ a b : ℝ} (hR₀ : 0 < R₀) (hab : a < b)
    {g gR : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 R₀ ×ˢ Icc a b))
    (hgR_cont : ContinuousOn (fun p : ℝ × ℝ => gR p.1 p.2) (Icc 0 R₀ ×ˢ Icc a b))
    (hg_deriv : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo a b, HasDerivAt (fun u => g u t) (gR R t) R) :
    let q : ℝ → ℝ → ℝ := fun R t => ∫ u in (0 : ℝ)..1, gR (u * R) t
    ContinuousOn (fun p : ℝ × ℝ => q p.1 p.2) (Icc 0 R₀ ×ˢ Icc a b) ∧
    (∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc a b, g R t - g 0 t = R * q R t) := by
  intro q
  have hq_cont : ContinuousOn (fun p : ℝ × ℝ => q p.1 p.2) (Icc 0 R₀ ×ˢ Icc a b) := by
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hgR_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    intro ⟨R, t⟩ ⟨hR, ht⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun ⟨R', t'⟩ hdist ⟨hR', ht'⟩ => ?_⟩
    dsimp only at hR ht hR' ht'
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    have hint1 : IntervalIntegrable (fun u => gR (u * R') t') MeasureTheory.volume 0 1 :=
      (hgR_cont.comp ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
        (fun u hu => ⟨⟨mul_nonneg hu.1 hR'.1, by dsimp only [Pi.mul_apply, id_eq]; nlinarith [hu.1, hu.2, hR'.1, hR'.2]⟩, ht'⟩)).intervalIntegrable_of_Icc
        zero_le_one
    have hint2 : IntervalIntegrable (fun u => gR (u * R) t) MeasureTheory.volume 0 1 :=
      (hgR_cont.comp ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
        (fun u hu => ⟨⟨mul_nonneg hu.1 hR.1, by dsimp only [Pi.mul_apply, id_eq]; nlinarith [hu.1, hu.2, hR.1, hR.2]⟩, ht⟩)).intervalIntegrable_of_Icc
        zero_le_one
    have hsub : q R' t' - q R t = ∫ u in (0 : ℝ)..1, (gR (u * R') t' - gR (u * R) t) :=
      (intervalIntegral.integral_sub hint1 hint2).symm
    rw [Real.dist_eq, hsub]
    have hle : |∫ u in (0 : ℝ)..1, (gR (u * R') t' - gR (u * R) t)| ≤ (ε / 2) * |(1 : ℝ) - 0| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u => gR (u * R') t' - gR (u * R) t) (C := ε / 2) (a := (0 : ℝ)) (b := 1)
        fun u hu => by
          rw [uIoc_of_le zero_le_one] at hu
          have hu_nn : 0 ≤ u := hu.1.le
          have hu_le : u ≤ 1 := hu.2
          have hd_u : dist (u * R', t') (u * R, t) < δ := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hu_nn]
            have hmul : u * |R' - R| ≤ |R' - R| := by nlinarith [abs_nonneg (R' - R)]
            exact max_lt (hmul.trans_lt (lt_of_le_of_lt (le_max_left _ _) hdist))
              (lt_of_le_of_lt (le_max_right _ _) hdist)
          have h1 := hδ (u * R', t') ⟨⟨mul_nonneg hu_nn hR'.1, by nlinarith [hR'.2]⟩, ht'⟩
            (u * R, t) ⟨⟨mul_nonneg hu_nn hR.1, by nlinarith [hR.2]⟩, ht⟩ hd_u
          simpa [Real.dist_eq, Real.norm_eq_abs] using h1.le
    simp only [sub_zero, abs_one, mul_one] at hle
    linarith
  -- Prove the identity on `Icc 0 R₀ ×ˢ Ioo a b`, then extend to `Icc 0 R₀ ×ˢ Icc a b` by continuity.
  have heq_open : EqOn (fun p : ℝ × ℝ => g p.1 p.2 - g 0 p.2)
      (fun p : ℝ × ℝ => p.1 * q p.1 p.2) (Icc 0 R₀ ×ˢ Ioo a b) := by
    rintro ⟨R, t⟩ ⟨hR, ht⟩
    rcases eq_or_lt_of_le hR.1 with rfl | hR_pos
    · simp
    · have hc := intervalIntegral.integral_comp_mul_right (fun u => gR u t) hR_pos.ne'
        (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at hc
      have hcont_g : ContinuousOn (fun u => g u t) (Icc 0 R) :=
        hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun u hu => ⟨⟨hu.1, hu.2.trans hR.2⟩, Ioo_subset_Icc_self ht⟩)
      have hint_gR : IntervalIntegrable (fun u => gR u t) MeasureTheory.volume 0 R :=
        (hgR_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun u hu => ⟨⟨hu.1, hu.2.trans hR.2⟩, Ioo_subset_Icc_self ht⟩)).intervalIntegrable_of_Icc
          hR_pos.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_pos.le hcont_g
        (fun u hu => hg_deriv u ⟨hu.1, hu.2.trans_le hR.2⟩ t ht) hint_gR
      dsimp only [q]
      rw [hc, hftc]
      field_simp [hR_pos.ne']
  have hcl : EqOn (fun p : ℝ × ℝ => g p.1 p.2 - g 0 p.2)
      (fun p : ℝ × ℝ => p.1 * q p.1 p.2) (Icc 0 R₀ ×ˢ Icc a b) :=
    Set.EqOn.of_subset_closure heq_open
      (hg_cont.sub (hg_cont.comp (continuousOn_const.prodMk continuousOn_snd)
        (fun p hp => ⟨⟨le_rfl, hR₀.le⟩, hp.2⟩)))
      (continuousOn_fst.mul hq_cont)
      (prod_mono Subset.rfl Ioo_subset_Icc_self)
      (by rw [closure_prod_eq, closure_Icc, closure_Ioo hab.ne])
  exact ⟨hq_cont, fun R hR t ht => @hcl (R, t) ⟨hR, ht⟩⟩

/-! ## Section 3: Pole-even `C¹` collar regularity and Bridge 2(c) inversion -/

/-- Smooth pole-even `C¹` chart data on two overlapping meridian intervals `[0, sR]` (`u = s²`)
and `[sL, L]` (`w = (L - s)²`) covering the entire horizon `[0, L]` of a smooth circular 5D
vacuum Gaussian-null collar `gn` with `hd : gn.CollarHarmonicData`:
- even-in-`s` (resp. even-in-`(L - s)`) `C¹` representatives of `X`, `Y / s` (resp. `Y / (L - s)`),
  `Γ² D`, `q₂ = (Γ a - kConst) / r`, and the `O(r)` quotients `X₁, Y₁` (from `C²` smoothness),
- pole-adapted `2 × 2` axial blocks in constant invertible bases `PR` (at `s = 0`) and `PL`
  (at `s = L`), supporting arbitrary horizon topologies (`index(v_L, v_R) ≥ 0`: rings, `S³`,
  black lenses `L(p, q)`). -/
structure CollarPoleRegularity (gn : SmoothGaussianNullCollar) (hd : gn.CollarHarmonicData) where
  sL : ℝ
  sR : ℝ
  sL_pos : 0 < sL
  sL_lt_sR : sL < sR
  sR_lt_L : sR < gn.L
  -- Overlap straddles the equator `X₀ = 0` (`t(0, sR) < 0 < t(0, sL)`).
  X0_sL_pos : 0 < (gn.toNormalizedCollar hd).X 0 sL
  X0_sR_neg : (gn.toNormalizedCollar hd).X 0 sR < 0
  -- Right-pole chart on `[0, r₀] × [0, sR²]` (`u = s²`):
  XR : ℝ → ℝ → ℝ
  XRr : ℝ → ℝ → ℝ
  XRu : ℝ → ℝ → ℝ
  YR : ℝ → ℝ → ℝ
  YRr : ℝ → ℝ → ℝ
  YRu : ℝ → ℝ → ℝ
  X1R : ℝ → ℝ → ℝ
  X1Rr : ℝ → ℝ → ℝ
  X1Ru : ℝ → ℝ → ℝ
  Y1R : ℝ → ℝ → ℝ
  Y1Rr : ℝ → ℝ → ℝ
  Y1Ru : ℝ → ℝ → ℝ
  DR : ℝ → ℝ → ℝ
  DRr : ℝ → ℝ → ℝ
  DRu : ℝ → ℝ → ℝ
  q2R : ℝ → ℝ → Fin 2 → ℝ
  q2Rr : ℝ → ℝ → Fin 2 → ℝ
  q2Ru : ℝ → ℝ → Fin 2 → ℝ
  PR : Matrix (Fin 2) (Fin 2) ℝ
  PRinv : Matrix (Fin 2) (Fin 2) ℝ
  PR_mul : PR * PRinv = 1
  AR : ℝ → ℝ → ℝ
  ARr : ℝ → ℝ → ℝ
  ARu : ℝ → ℝ → ℝ
  BR : ℝ → ℝ → ℝ
  BRr : ℝ → ℝ → ℝ
  BRu : ℝ → ℝ → ℝ
  CR : ℝ → ℝ → ℝ
  CRr : ℝ → ℝ → ℝ
  CRu : ℝ → ℝ → ℝ
  -- Left-pole chart on `[0, r₀] × [0, (L - sL)²]` (`w = (L - s)²`):
  XL : ℝ → ℝ → ℝ
  XLr : ℝ → ℝ → ℝ
  XLw : ℝ → ℝ → ℝ
  YL : ℝ → ℝ → ℝ
  YLr : ℝ → ℝ → ℝ
  YLw : ℝ → ℝ → ℝ
  X1L : ℝ → ℝ → ℝ
  X1Lr : ℝ → ℝ → ℝ
  X1Lw : ℝ → ℝ → ℝ
  Y1L : ℝ → ℝ → ℝ
  Y1Lr : ℝ → ℝ → ℝ
  Y1Lw : ℝ → ℝ → ℝ
  DL : ℝ → ℝ → ℝ
  DLr : ℝ → ℝ → ℝ
  DLw : ℝ → ℝ → ℝ
  q2L : ℝ → ℝ → Fin 2 → ℝ
  q2Lr : ℝ → ℝ → Fin 2 → ℝ
  q2Lw : ℝ → ℝ → Fin 2 → ℝ
  PL : Matrix (Fin 2) (Fin 2) ℝ
  PLinv : Matrix (Fin 2) (Fin 2) ℝ
  PL_mul : PL * PLinv = 1
  AL : ℝ → ℝ → ℝ
  ALr : ℝ → ℝ → ℝ
  ALw : ℝ → ℝ → ℝ
  BL : ℝ → ℝ → ℝ
  BLr : ℝ → ℝ → ℝ
  BLw : ℝ → ℝ → ℝ
  CL : ℝ → ℝ → ℝ
  CLr : ℝ → ℝ → ℝ
  CLw : ℝ → ℝ → ℝ
  -- Identities matching the collar fields on `[0, r₀] × [0, sR]` and `[0, r₀] × [sL, L]`:
  XR_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc 0 sR, (gn.toNormalizedCollar hd).X r s = XR r (s ^ 2)
  YR_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc 0 sR, (gn.toNormalizedCollar hd).Y r s = s * YR r (s ^ 2)
  X1R_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ u ∈ Icc 0 (sR ^ 2), XR r u - XR 0 u = r * X1R r u
  Y1R_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ u ∈ Icc 0 (sR ^ 2), YR r u - YR 0 u = r * Y1R r u
  DR_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc 0 sR,
    gn.Γ s ^ 2 * gn.D (gn.Γ s * r) s = DR r (s ^ 2)
  q2R_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc 0 sR, ∀ i : Fin 2,
    gn.Γ s * gn.a (gn.Γ s * r) s i - gn.kConst i = r * q2R r (s ^ 2) i
  fR_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc 0 sR,
    gn.f (gn.Γ s * r) s =
      PRᵀ * !![s ^ 2 * AR r (s ^ 2), s ^ 2 * BR r (s ^ 2);
               s ^ 2 * BR r (s ^ 2), CR r (s ^ 2)] * PR
  XL_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc sL gn.L,
    (gn.toNormalizedCollar hd).X r s = XL r ((gn.L - s) ^ 2)
  YL_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc sL gn.L,
    (gn.toNormalizedCollar hd).Y r s = (gn.L - s) * YL r ((gn.L - s) ^ 2)
  X1L_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ w ∈ Icc 0 ((gn.L - sL) ^ 2), XL r w - XL 0 w = r * X1L r w
  Y1L_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ w ∈ Icc 0 ((gn.L - sL) ^ 2), YL r w - YL 0 w = r * Y1L r w
  DL_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc sL gn.L,
    gn.Γ s ^ 2 * gn.D (gn.Γ s * r) s = DL r ((gn.L - s) ^ 2)
  q2L_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc sL gn.L, ∀ i : Fin 2,
    gn.Γ s * gn.a (gn.Γ s * r) s i - gn.kConst i = r * q2L r ((gn.L - s) ^ 2) i
  fL_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc sL gn.L,
    gn.f (gn.Γ s * r) s =
      PLᵀ * !![(gn.L - s) ^ 2 * AL r ((gn.L - s) ^ 2), (gn.L - s) ^ 2 * BL r ((gn.L - s) ^ 2);
               (gn.L - s) ^ 2 * BL r ((gn.L - s) ^ 2), CL r ((gn.L - s) ^ 2)] * PL
  -- `C¹` continuity and partial derivatives on right chart `[0, r₀] × [0, sR²]`:
  XR_cont : ContinuousOn (fun p : ℝ × ℝ => XR p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  XRr_cont : ContinuousOn (fun p : ℝ × ℝ => XRr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  XRu_cont : ContinuousOn (fun p : ℝ × ℝ => XRu p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  XR_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Icc 0 (sR ^ 2), HasDerivAt (fun x => XR x u) (XRr r u) r
  XR_du : ∀ r ∈ Icc 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun y => XR r y) (XRu r u) u
  YR_cont : ContinuousOn (fun p : ℝ × ℝ => YR p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  YRr_cont : ContinuousOn (fun p : ℝ × ℝ => YRr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  YRu_cont : ContinuousOn (fun p : ℝ × ℝ => YRu p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  YR_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Icc 0 (sR ^ 2), HasDerivAt (fun x => YR x u) (YRr r u) r
  YR_du : ∀ r ∈ Icc 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun y => YR r y) (YRu r u) u
  X1R_cont : ContinuousOn (fun p : ℝ × ℝ => X1R p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  X1Rr_cont : ContinuousOn (fun p : ℝ × ℝ => X1Rr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  X1Ru_cont : ContinuousOn (fun p : ℝ × ℝ => X1Ru p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  X1R_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun x => X1R x u) (X1Rr r u) r
  X1R_du : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun y => X1R r y) (X1Ru r u) u
  Y1R_cont : ContinuousOn (fun p : ℝ × ℝ => Y1R p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  Y1Rr_cont : ContinuousOn (fun p : ℝ × ℝ => Y1Rr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  Y1Ru_cont : ContinuousOn (fun p : ℝ × ℝ => Y1Ru p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  Y1R_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun x => Y1R x u) (Y1Rr r u) r
  Y1R_du : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun y => Y1R r y) (Y1Ru r u) u
  DR_cont : ContinuousOn (fun p : ℝ × ℝ => DR p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  DRr_cont : ContinuousOn (fun p : ℝ × ℝ => DRr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  DRu_cont : ContinuousOn (fun p : ℝ × ℝ => DRu p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  DR_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun x => DR x u) (DRr r u) r
  DR_du : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun y => DR r y) (DRu r u) u
  q2R_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ => q2R p.1 p.2 i) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  q2Rr_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ => q2Rr p.1 p.2 i) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  q2Ru_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ => q2Ru p.1 p.2 i) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  q2R_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), ∀ i,
    HasDerivAt (fun x => q2R x u i) (q2Rr r u i) r
  q2R_du : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), ∀ i,
    HasDerivAt (fun y => q2R r y i) (q2Ru r u i) u
  AR_cont : ContinuousOn (fun p : ℝ × ℝ => AR p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  ARr_cont : ContinuousOn (fun p : ℝ × ℝ => ARr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  ARu_cont : ContinuousOn (fun p : ℝ × ℝ => ARu p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  AR_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun x => AR x u) (ARr r u) r
  AR_du : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun y => AR r y) (ARu r u) u
  BR_cont : ContinuousOn (fun p : ℝ × ℝ => BR p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  BRr_cont : ContinuousOn (fun p : ℝ × ℝ => BRr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  BRu_cont : ContinuousOn (fun p : ℝ × ℝ => BRu p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  BR_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun x => BR x u) (BRr r u) r
  BR_du : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun y => BR r y) (BRu r u) u
  CR_cont : ContinuousOn (fun p : ℝ × ℝ => CR p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  CRr_cont : ContinuousOn (fun p : ℝ × ℝ => CRr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  CRu_cont : ContinuousOn (fun p : ℝ × ℝ => CRu p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 (sR ^ 2))
  CR_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun x => CR x u) (CRr r u) r
  CR_du : ∀ r ∈ Ioo 0 hd.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun y => CR r y) (CRu r u) u
  -- `C¹` continuity and partial derivatives on left chart `[0, r₀] × [0, (L - sL)²]`:
  XL_cont : ContinuousOn (fun p : ℝ × ℝ => XL p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  XLr_cont : ContinuousOn (fun p : ℝ × ℝ => XLr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  XLw_cont : ContinuousOn (fun p : ℝ × ℝ => XLw p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  XL_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Icc 0 ((gn.L - sL) ^ 2), HasDerivAt (fun x => XL x w) (XLr r w) r
  XL_dw : ∀ r ∈ Icc 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun y => XL r y) (XLw r w) w
  YL_cont : ContinuousOn (fun p : ℝ × ℝ => YL p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  YLr_cont : ContinuousOn (fun p : ℝ × ℝ => YLr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  YLw_cont : ContinuousOn (fun p : ℝ × ℝ => YLw p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  YL_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Icc 0 ((gn.L - sL) ^ 2), HasDerivAt (fun x => YL x w) (YLr r w) r
  YL_dw : ∀ r ∈ Icc 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun y => YL r y) (YLw r w) w
  X1L_cont : ContinuousOn (fun p : ℝ × ℝ => X1L p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  X1Lr_cont : ContinuousOn (fun p : ℝ × ℝ => X1Lr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  X1Lw_cont : ContinuousOn (fun p : ℝ × ℝ => X1Lw p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  X1L_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun x => X1L x w) (X1Lr r w) r
  X1L_dw : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun y => X1L r y) (X1Lw r w) w
  Y1L_cont : ContinuousOn (fun p : ℝ × ℝ => Y1L p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  Y1Lr_cont : ContinuousOn (fun p : ℝ × ℝ => Y1Lr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  Y1Lw_cont : ContinuousOn (fun p : ℝ × ℝ => Y1Lw p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  Y1L_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun x => Y1L x w) (Y1Lr r w) r
  Y1L_dw : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun y => Y1L r y) (Y1Lw r w) w
  DL_cont : ContinuousOn (fun p : ℝ × ℝ => DL p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  DLr_cont : ContinuousOn (fun p : ℝ × ℝ => DLr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  DLw_cont : ContinuousOn (fun p : ℝ × ℝ => DLw p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  DL_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun x => DL x w) (DLr r w) r
  DL_dw : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun y => DL r y) (DLw r w) w
  q2L_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ => q2L p.1 p.2 i) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  q2Lr_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ => q2Lr p.1 p.2 i) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  q2Lw_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ => q2Lw p.1 p.2 i) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  q2L_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), ∀ i,
    HasDerivAt (fun x => q2L x w i) (q2Lr r w i) r
  q2L_dw : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), ∀ i,
    HasDerivAt (fun y => q2L r y i) (q2Lw r w i) w
  AL_cont : ContinuousOn (fun p : ℝ × ℝ => AL p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  ALr_cont : ContinuousOn (fun p : ℝ × ℝ => ALr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  ALw_cont : ContinuousOn (fun p : ℝ × ℝ => ALw p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  AL_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun x => AL x w) (ALr r w) r
  AL_dw : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun y => AL r y) (ALw r w) w
  BL_cont : ContinuousOn (fun p : ℝ × ℝ => BL p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  BLr_cont : ContinuousOn (fun p : ℝ × ℝ => BLr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  BLw_cont : ContinuousOn (fun p : ℝ × ℝ => BLw p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  BL_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun x => BL x w) (BLr r w) r
  BL_dw : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun y => BL r y) (BLw r w) w
  CL_cont : ContinuousOn (fun p : ℝ × ℝ => CL p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  CLr_cont : ContinuousOn (fun p : ℝ × ℝ => CLr p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  CLw_cont : ContinuousOn (fun p : ℝ × ℝ => CLw p.1 p.2) (Icc 0 hd.r₀ ×ˢ Icc 0 ((gn.L - sL) ^ 2))
  CL_dr : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun x => CL x w) (CLr r w) r
  CL_dw : ∀ r ∈ Ioo 0 hd.r₀, ∀ w ∈ Ioo 0 ((gn.L - sL) ^ 2), HasDerivAt (fun y => CL r y) (CLw r w) w

namespace CollarPoleRegularity

variable {gn : SmoothGaussianNullCollar} {hd : gn.CollarHarmonicData}

/-- Abstract single-pole even-chart inversion:
given a `C¹` even-in-squared-coordinate pair `(X, Y)` on `[0, r₀] × [0, uMax]` representing a
signed semicircle near `u = 0` (`X² + u Y² = c_*²` at `r = 0`, `sgn * X(0, 0) = c_*`,
`sgn * X(0, u) > -c_*`, `Y(0, u) > 0`, and `∂_u (u * ψ(0, u)) > 0` on `[0, uMax]`),
with `τ_target > 0` strictly below `1 - sgn * X(0, uMax) / c_*`,
returns `r₁ ∈ (0, r₀]`, `R_max > 0`, and `C¹` inverse maps `rInv(R, τ), uInv(R, τ)` on
`[0, R_max] × [0, τ_target]` with exact continuous partial derivatives, positivity of
`P_*, Y, ψ`, and `uInv(R, τ) = τ / ψ(rInv(R, τ), uInv(R, τ))`. -/
private structure PoleChartInv (r₀ uMax τMax cStar sgn : ℝ)
    (X Y : ℝ → ℝ → ℝ) where
  r₁ : ℝ
  Rmax : ℝ
  r₁_pos : 0 < r₁
  r₁_le : r₁ ≤ r₀
  Rmax_pos : 0 < Rmax
  rInv : ℝ → ℝ → ℝ
  uInv : ℝ → ℝ → ℝ
  rInvR : ℝ → ℝ → ℝ
  rInvτ : ℝ → ℝ → ℝ
  uInvR : ℝ → ℝ → ℝ
  uInvτ : ℝ → ℝ → ℝ
  -- Range & positivity
  rInv_mem : ∀ R ∈ Icc 0 Rmax, ∀ τ ∈ Icc 0 τMax, rInv R τ ∈ Icc 0 r₁
  uInv_mem : ∀ R ∈ Icc 0 Rmax, ∀ τ ∈ Icc 0 τMax, uInv R τ ∈ Icc 0 uMax
  rInv_oo : ∀ R ∈ Ioo 0 Rmax, ∀ τ ∈ Ioo 0 τMax, rInv R τ ∈ Ioo 0 r₁
  uInv_oo : ∀ R ∈ Ioo 0 Rmax, ∀ τ ∈ Ioo 0 τMax, uInv R τ ∈ Ioo 0 uMax
  P_pos : ∀ r ∈ Icc 0 r₁, ∀ u ∈ Icc 0 uMax, 0 < Real.sqrt (X r u ^ 2 + u * Y r u ^ 2)
  P_sgn_pos : ∀ r ∈ Icc 0 r₁, ∀ u ∈ Icc 0 uMax,
    0 < Real.sqrt (X r u ^ 2 + u * Y r u ^ 2) + sgn * X r u
  Y_pos : ∀ r ∈ Icc 0 r₁, ∀ u ∈ Icc 0 uMax, 0 < Y r u
  -- Exact inversion equations
  R_eq : ∀ R ∈ Icc 0 Rmax, ∀ τ ∈ Icc 0 τMax,
    rInv R τ * Real.sqrt (X (rInv R τ) (uInv R τ) ^ 2 + uInv R τ * Y (rInv R τ) (uInv R τ) ^ 2) = R
  τ_eq : ∀ R ∈ Icc 0 Rmax, ∀ τ ∈ Icc 0 τMax,
    1 - sgn * X (rInv R τ) (uInv R τ) /
      Real.sqrt (X (rInv R τ) (uInv R τ) ^ 2 + uInv R τ * Y (rInv R τ) (uInv R τ) ^ 2) = τ
  -- Uniqueness: any `(r, u) ∈ [0, r₁] × [0, uMax]` mapping to `(R, τ)` equals `(rInv R τ, uInv R τ)`.
  uniq : ∀ R ∈ Icc 0 Rmax, ∀ τ ∈ Icc 0 τMax, ∀ r ∈ Icc 0 r₁, ∀ u ∈ Icc 0 uMax,
    r * Real.sqrt (X r u ^ 2 + u * Y r u ^ 2) = R →
    1 - sgn * X r u / Real.sqrt (X r u ^ 2 + u * Y r u ^ 2) = τ →
    r = rInv R τ ∧ u = uInv R τ
  -- Continuity and partial derivatives on `[0, Rmax] × [0, τMax]`
  rInv_cont : ContinuousOn (fun p : ℝ × ℝ => rInv p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax)
  uInv_cont : ContinuousOn (fun p : ℝ × ℝ => uInv p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax)
  rInvR_cont : ContinuousOn (fun p : ℝ × ℝ => rInvR p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax)
  rInvτ_cont : ContinuousOn (fun p : ℝ × ℝ => rInvτ p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax)
  uInvR_cont : ContinuousOn (fun p : ℝ × ℝ => uInvR p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax)
  uInvτ_cont : ContinuousOn (fun p : ℝ × ℝ => uInvτ p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax)
  rInv_dR : ∀ R ∈ Ioo 0 Rmax, ∀ τ ∈ Ioo 0 τMax, HasDerivAt (fun x => rInv x τ) (rInvR R τ) R
  rInv_dτ : ∀ R ∈ Ioo 0 Rmax, ∀ τ ∈ Ioo 0 τMax, HasDerivAt (fun y => rInv R y) (rInvτ R τ) τ
  uInv_dR : ∀ R ∈ Ioo 0 Rmax, ∀ τ ∈ Ioo 0 τMax, HasDerivAt (fun x => uInv x τ) (uInvR R τ) R
  uInv_dτ : ∀ R ∈ Ioo 0 Rmax, ∀ τ ∈ Ioo 0 τMax, HasDerivAt (fun y => uInv R y) (uInvτ R τ) τ
  -- Horizon edge bound: `uInv(R, τ)` stays strictly above a threshold `uLow` whenever `τ` stays above `τLow`.
  uInv_gt : ∀ uLow ∈ Ioo 0 uMax, ∀ τLow ∈ Ioo 0 τMax,
    1 - sgn * X 0 uLow / cStar < τLow →
    ∃ R' ∈ Ioc 0 Rmax, ∀ R ∈ Icc 0 R', ∀ τ ∈ Icc τLow τMax, uLow < uInv R τ

/-- 2D chain rule along a differentiable curve `t ↦ (f t, g t)` from continuous `Hr` and partial `Hu`. -/
private lemma hasDerivAt_comp_prod {a b c d x : ℝ} {H Hr Hu : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    {f' g' : ℝ}
    (hfx : f x ∈ Ioo a b) (hgx : g x ∈ Ioo c d)
    (hH_dr : ∀ r ∈ Ioo a b, ∀ u ∈ Ioo c d, HasDerivAt (fun s => H s u) (Hr r u) r)
    (hH_du : HasDerivAt (fun u => H (f x) u) (Hu (f x) (g x)) (g x))
    (hHr_cont : ContinuousAt (fun z : ℝ × ℝ => Hr z.1 z.2) (f x, g x))
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => H (f t) (g t)) (Hr (f x) (g x) * f' + Hu (f x) (g x) * g') x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h2 : Tendsto (slope (fun t => H (f x) (g t)) x) (𝓝[≠] x) (𝓝 (Hu (f x) (g x) * g')) :=
    hasDerivAt_iff_tendsto_slope.mp (hH_du.comp x hg)
  have h1 : Tendsto (fun t => (H (f t) (g t) - H (f x) (g t)) / (t - x)) (𝓝[≠] x)
      (𝓝 (Hr (f x) (g x) * f')) := by
    have hsf : Tendsto (slope f x) (𝓝[≠] x) (𝓝 f') := hasDerivAt_iff_tendsto_slope.mp hf
    have hmul : Tendsto (fun t => Hr (f x) (g x) * slope f x t) (𝓝[≠] x) (𝓝 (Hr (f x) (g x) * f')) :=
      tendsto_const_nhds.mul hsf
    have hdiff : Tendsto (fun t => (H (f t) (g t) - H (f x) (g t)) / (t - x) -
        Hr (f x) (g x) * slope f x t) (𝓝[≠] x) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hM_pos : 0 < |f'| + 1 := by positivity
      have hε1 : 0 < ε / (|f'| + 1) := div_pos hε hM_pos
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hHr_cont (ε / (|f'| + 1)) hε1
      have hsf_bdd : ∀ᶠ t in 𝓝[≠] x, |slope f x t| < |f'| + 1 := by
        have hlt := (Metric.tendsto_nhds.mp hsf) 1 zero_lt_one
        filter_upwards [hlt] with t ht
        rw [Real.dist_eq] at ht
        have htri : |slope f x t| - |f'| ≤ |slope f x t - f'| := abs_sub_abs_le_abs_sub _ _
        linarith
      have hopen_f : ∀ᶠ t in 𝓝[≠] x, f t ∈ Ioo a b :=
        nhdsWithin_le_nhds (hf.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hfx))
      have hopen_g : ∀ᶠ t in 𝓝[≠] x, g t ∈ Ioo c d :=
        nhdsWithin_le_nhds (hg.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hgx))
      have hnear_f : ∀ᶠ t in 𝓝[≠] x, dist (f t) (f x) < δ₁ :=
        nhdsWithin_le_nhds (Metric.tendsto_nhds.mp hf.continuousAt.tendsto δ₁ hδ₁_pos)
      have hnear_g : ∀ᶠ t in 𝓝[≠] x, dist (g t) (g x) < δ₁ :=
        nhdsWithin_le_nhds (Metric.tendsto_nhds.mp hg.continuousAt.tendsto δ₁ hδ₁_pos)
      filter_upwards [hsf_bdd, hopen_f, hopen_g, hnear_f, hnear_g]
        with t hsb hft hgt hnf hng
      have hex_ξ : ∃ ξ ∈ Ioo a b, dist ξ (f x) < δ₁ ∧
          H (f t) (g t) - H (f x) (g t) = Hr ξ (g t) * (f t - f x) := by
        rcases lt_trichotomy (f x) (f t) with hlt | heq | hlt
        · have hcu : ContinuousOn (fun s => H s (g t)) (Icc (f x) (f t)) :=
            fun s hs => (hH_dr s ⟨lt_of_lt_of_le hfx.1 hs.1, lt_of_le_of_lt hs.2 hft.2⟩ (g t) hgt).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun s => H s (g t))
            (fun s => Hr s (g t)) hlt hcu
            (fun s hs => hH_dr s ⟨lt_trans hfx.1 hs.1, lt_trans hs.2 hft.2⟩ (g t) hgt)
          refine ⟨ξ, ⟨lt_trans hfx.1 hξ.1, lt_trans hξ.2 hft.2⟩, ?_,
            ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl).symm⟩
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)] at hnf
          linarith [hξ.2]
        · exact ⟨f x, hfx, by simpa using hδ₁_pos, by simp [heq]⟩
        · have hcu : ContinuousOn (fun s => H s (g t)) (Icc (f t) (f x)) :=
            fun s hs => (hH_dr s ⟨lt_of_lt_of_le hft.1 hs.1, lt_of_le_of_lt hs.2 hfx.2⟩ (g t) hgt).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun s => H s (g t))
            (fun s => Hr s (g t)) hlt hcu
            (fun s hs => hH_dr s ⟨lt_trans hft.1 hs.1, lt_trans hs.2 hfx.2⟩ (g t) hgt)
          refine ⟨ξ, ⟨lt_trans hft.1 hξ.1, lt_trans hξ.2 hfx.2⟩, ?_, ?_⟩
          · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hnf
            linarith [hξ.1]
          · have h1 := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl
            linarith
      obtain ⟨ξ, _, hξ_dist, hξ_eq⟩ := hex_ξ
      have hdist_pair : dist (ξ, g t) (f x, g x) < δ₁ := by
        rw [Prod.dist_eq]; exact max_lt hξ_dist hng
      have hHr_lt : |Hr ξ (g t) - Hr (f x) (g x)| < ε / (|f'| + 1) := by
        simpa [Real.dist_eq] using hδ₁ hdist_pair
      have hrew : (H (f t) (g t) - H (f x) (g t)) / (t - x) - Hr (f x) (g x) * slope f x t =
          (Hr ξ (g t) - Hr (f x) (g x)) * slope f x t := by
        rw [hξ_eq, slope_def_field]; ring
      rw [Real.dist_eq, sub_zero, hrew, abs_mul]
      calc |Hr ξ (g t) - Hr (f x) (g x)| * |slope f x t|
          ≤ (ε / (|f'| + 1)) * |slope f x t| := by gcongr
        _ < (ε / (|f'| + 1)) * (|f'| + 1) := mul_lt_mul_of_pos_left hsb hε1
        _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    have hsum := hdiff.add hmul
    rw [zero_add] at hsum
    exact hsum.congr fun t => by ring
  refine (h1.add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [slope_def_field]; ring

/-- Step 1 of `PoleChartInv`: invert `r ↦ r * √(X² + u Y²)` on `[0, r₁] × [0, uMax]` to obtain
`rOf(R, u)` and the reduced angle map `τtilde(R, u) = τ(rOf R u, u)` on `[0, R₁] × [0, uMax]`. -/
private structure PoleRadiusInv (r₀ uMax cStar sgn : ℝ) (X Y : ℝ → ℝ → ℝ) where
  r₁ : ℝ
  R₁ : ℝ
  r₁_pos : 0 < r₁
  r₁_le : r₁ ≤ r₀
  R₁_pos : 0 < R₁
  rOf : ℝ → ℝ → ℝ
  rOf_R : ℝ → ℝ → ℝ
  rOf_u : ℝ → ℝ → ℝ
  τtilde : ℝ → ℝ → ℝ
  τtilde_R : ℝ → ℝ → ℝ
  τtilde_u : ℝ → ℝ → ℝ
  P_pos : ∀ r ∈ Icc 0 r₁, ∀ u ∈ Icc 0 uMax, 0 < Real.sqrt (X r u ^ 2 + u * Y r u ^ 2)
  P_sgn_pos : ∀ r ∈ Icc 0 r₁, ∀ u ∈ Icc 0 uMax,
    0 < Real.sqrt (X r u ^ 2 + u * Y r u ^ 2) + sgn * X r u
  Y_pos : ∀ r ∈ Icc 0 r₁, ∀ u ∈ Icc 0 uMax, 0 < Y r u
  rOf_spec : ∀ R ∈ Icc 0 R₁, ∀ u ∈ Icc 0 uMax,
    rOf R u ∈ Icc 0 r₁ ∧
    rOf R u * Real.sqrt (X (rOf R u) u ^ 2 + u * Y (rOf R u) u ^ 2) = R
  rOf_oo : ∀ R ∈ Ioo 0 R₁, ∀ u ∈ Icc 0 uMax, rOf R u ∈ Ioo 0 r₁
  rOf_uniq : ∀ R ∈ Icc 0 R₁, ∀ u ∈ Icc 0 uMax, ∀ r ∈ Icc 0 r₁,
    r * Real.sqrt (X r u ^ 2 + u * Y r u ^ 2) = R → r = rOf R u
  rOf_cont : ContinuousOn (fun p : ℝ × ℝ => rOf p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax)
  rOf_R_cont : ContinuousOn (fun p : ℝ × ℝ => rOf_R p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax)
  rOf_u_cont : ContinuousOn (fun p : ℝ × ℝ => rOf_u p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax)
  rOf_dR : ∀ R ∈ Ioo 0 R₁, ∀ u ∈ Icc 0 uMax, HasDerivAt (fun x => rOf x u) (rOf_R R u) R
  rOf_du : ∀ R ∈ Ioo 0 R₁, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => rOf R y) (rOf_u R u) u
  τt_eq : ∀ R u, τtilde R u =
    1 - sgn * X (rOf R u) u / Real.sqrt (X (rOf R u) u ^ 2 + u * Y (rOf R u) u ^ 2)
  τt_cont : ContinuousOn (fun p : ℝ × ℝ => τtilde p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax)
  τtR_cont : ContinuousOn (fun p : ℝ × ℝ => τtilde_R p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax)
  τtu_cont : ContinuousOn (fun p : ℝ × ℝ => τtilde_u p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax)
  τt_dR : ∀ R ∈ Ioo 0 R₁, ∀ u ∈ Icc 0 uMax, HasDerivAt (fun x => τtilde x u) (τtilde_R R u) R
  τt_du : ∀ R ∈ Ico 0 R₁, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => τtilde R y) (τtilde_u R u) u
  τtu0_pos : ∀ u ∈ Icc 0 uMax, 0 < τtilde_u 0 u
  τt_zero_u : ∀ R ∈ Icc 0 R₁, τtilde R 0 = 0
  τt_zero_R : ∀ u ∈ Icc 0 uMax, τtilde 0 u = 1 - sgn * X 0 u / cStar

private theorem build_poleRadiusInv {r₀ uMax cStar sgn : ℝ}
    (hr₀ : 0 < r₀) (huMax : 0 < uMax) (hc : 0 < cStar) (hsgn : sgn ^ 2 = 1)
    {X Xr Xu Y Yr Yu : ℝ → ℝ → ℝ}
    (hX_cont : ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hXr_cont : ContinuousOn (fun p : ℝ × ℝ => Xr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hXu_cont : ContinuousOn (fun p : ℝ × ℝ => Xu p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hX_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Icc 0 uMax, HasDerivAt (fun x => X x u) (Xr r u) r)
    (hX_du : ∀ r ∈ Icc 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => X r y) (Xu r u) u)
    (hY_cont : ContinuousOn (fun p : ℝ × ℝ => Y p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hYr_cont : ContinuousOn (fun p : ℝ × ℝ => Yr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hYu_cont : ContinuousOn (fun p : ℝ × ℝ => Yu p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hY_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Icc 0 uMax, HasDerivAt (fun x => Y x u) (Yr r u) r)
    (hY_du : ∀ r ∈ Icc 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => Y r y) (Yu r u) u)
    (hsemi : ∀ u ∈ Icc 0 uMax, X 0 u ^ 2 + u * Y 0 u ^ 2 = cStar ^ 2)
    (hX0_sgn : ∀ u ∈ Icc 0 uMax, 0 < cStar + sgn * X 0 u)
    (hY0_pos : ∀ u ∈ Icc 0 uMax, 0 < Y 0 u)
    (hXu0_neg : ∀ u ∈ Icc 0 uMax, sgn * Xu 0 u < 0) :
    Nonempty (PoleRadiusInv r₀ uMax cStar sgn X Y) := by
  let P (r u : ℝ) : ℝ := Real.sqrt (X r u ^ 2 + u * Y r u ^ 2)
  have hP0 : ∀ u ∈ Icc 0 uMax, P 0 u = cStar := fun u hu => by
    dsimp only [P]; rw [hsemi u hu, Real.sqrt_sq hc.le]
  have hP_cont0 : ContinuousOn (fun p : ℝ × ℝ => P p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax) :=
    Real.continuous_sqrt.comp_continuousOn ((hX_cont.pow 2).add (continuousOn_snd.mul (hY_cont.pow 2)))
  obtain ⟨r_a1, hr_a1, hP_pos1⟩ := exists_pos_strip_of_edge_pos hr₀ huMax.le hP_cont0
    (fun u hu => by rw [hP0 u hu]; exact hc)
  have hPs_cont0 : ContinuousOn (fun p : ℝ × ℝ => P p.1 p.2 + sgn * X p.1 p.2)
      (Icc 0 r₀ ×ˢ Icc 0 uMax) :=
    hP_cont0.add ((continuousOn_const (c := sgn)).mul hX_cont)
  obtain ⟨r_a2, hr_a2, hPs_pos1⟩ := exists_pos_strip_of_edge_pos
    (g := fun r u => P r u + sgn * X r u) hr₀ huMax.le hPs_cont0
    (fun u hu => by rw [hP0 u hu]; exact hX0_sgn u hu)
  obtain ⟨r_a3, hr_a3, hY_pos1⟩ := exists_pos_strip_of_edge_pos hr₀ huMax.le hY_cont hY0_pos
  set r_a := min r_a1 (min r_a2 r_a3)
  have hr_a_pos : 0 < r_a := lt_min hr_a1.1 (lt_min hr_a2.1 hr_a3.1)
  have hr_a_le : r_a ≤ r₀ := (min_le_left _ _).trans hr_a1.2
  have hP_pos_a : ∀ r ∈ Icc 0 r_a, ∀ u ∈ Icc 0 uMax, 0 < P r u := fun r hr u hu =>
    hP_pos1 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ u hu
  have hPs_pos_a : ∀ r ∈ Icc 0 r_a, ∀ u ∈ Icc 0 uMax, 0 < P r u + sgn * X r u := fun r hr u hu =>
    hPs_pos1 r ⟨hr.1, hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ u hu
  have hY_pos_a : ∀ r ∈ Icc 0 r_a, ∀ u ∈ Icc 0 uMax, 0 < Y r u := fun r hr u hu =>
    hY_pos1 r ⟨hr.1, hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ u hu
  let Pr (r u : ℝ) : ℝ := (X r u * Xr r u + u * Y r u * Yr r u) / P r u
  let Pu (r u : ℝ) : ℝ := (2 * X r u * Xu r u + Y r u ^ 2 + 2 * u * Y r u * Yu r u) / (2 * P r u)
  let Rmap (r u : ℝ) : ℝ := r * P r u
  let Rmap_r (r u : ℝ) : ℝ := P r u + r * Pr r u
  let Rmap_u (r u : ℝ) : ℝ := r * Pu r u
  have hsub_a : Icc 0 r_a ×ˢ Icc 0 uMax ⊆ Icc 0 r₀ ×ˢ Icc 0 uMax :=
    prod_mono (Icc_subset_Icc_right hr_a_le) Subset.rfl
  have hP_cont_a : ContinuousOn (fun p : ℝ × ℝ => P p.1 p.2) (Icc 0 r_a ×ˢ Icc 0 uMax) :=
    hP_cont0.mono hsub_a
  have hPr_cont_a : ContinuousOn (fun p : ℝ × ℝ => Pr p.1 p.2) (Icc 0 r_a ×ˢ Icc 0 uMax) :=
    (((hX_cont.mono hsub_a).mul (hXr_cont.mono hsub_a)).add
      ((continuousOn_snd.mul (hY_cont.mono hsub_a)).mul (hYr_cont.mono hsub_a))).div
      hP_cont_a (fun p hp => (hP_pos_a p.1 hp.1 p.2 hp.2).ne')
  have hPu_cont_a : ContinuousOn (fun p : ℝ × ℝ => Pu p.1 p.2) (Icc 0 r_a ×ˢ Icc 0 uMax) :=
    ((((continuousOn_const.mul (hX_cont.mono hsub_a)).mul (hXu_cont.mono hsub_a)).add
      ((hY_cont.mono hsub_a).pow 2)).add
      (((continuousOn_const.mul continuousOn_snd).mul (hY_cont.mono hsub_a)).mul
        (hYu_cont.mono hsub_a))).div
      (continuousOn_const.mul hP_cont_a)
      (fun p hp => mul_ne_zero two_ne_zero (hP_pos_a p.1 hp.1 p.2 hp.2).ne')
  have hRmap_r_cont_a : ContinuousOn (fun p : ℝ × ℝ => Rmap_r p.1 p.2) (Icc 0 r_a ×ˢ Icc 0 uMax) :=
    hP_cont_a.add (continuousOn_fst.mul hPr_cont_a)
  have hRmap_u_cont_a : ContinuousOn (fun p : ℝ × ℝ => Rmap_u p.1 p.2) (Icc 0 r_a ×ˢ Icc 0 uMax) :=
    continuousOn_fst.mul hPu_cont_a
  obtain ⟨r₁, hr₁, hRr_pos⟩ := exists_pos_strip_of_edge_pos hr_a_pos huMax.le hRmap_r_cont_a
    (fun u hu => by dsimp only [Rmap_r]; rw [zero_mul, add_zero, hP0 u hu]; exact hc)
  have hr₁_le_r0 : r₁ ≤ r₀ := hr₁.2.trans hr_a_le
  have hsub_1 : Icc 0 r₁ ×ˢ Icc 0 uMax ⊆ Icc 0 r_a ×ˢ Icc 0 uMax :=
    prod_mono (Icc_subset_Icc_right hr₁.2) Subset.rfl
  have hsub_10 : Icc 0 r₁ ×ˢ Icc 0 uMax ⊆ Icc 0 r₀ ×ˢ Icc 0 uMax := hsub_1.trans hsub_a
  have hP_dr : ∀ r ∈ Ioo 0 r₁, ∀ u ∈ Icc 0 uMax, HasDerivAt (fun x => P x u) (Pr r u) r := by
    intro r hr u hu
    have hPpos := hP_pos_a r ⟨hr.1.le, hr.2.le.trans hr₁.2⟩ u hu
    have hsum_ne : X r u ^ 2 + u * Y r u ^ 2 ≠ 0 := by
      intro h0; dsimp only [P] at hPpos; rw [h0, Real.sqrt_zero] at hPpos; exact lt_irrefl 0 hPpos
    have hx := (hX_dr r ⟨hr.1, hr.2.trans_le hr₁_le_r0⟩ u hu).pow 2
    have hy := ((hY_dr r ⟨hr.1, hr.2.trans_le hr₁_le_r0⟩ u hu).pow 2).const_mul u
    have h2 := (Real.hasDerivAt_sqrt hsum_ne).comp r (hx.add hy)
    dsimp only [P]
    rw [show Pr r u = 1 / (2 * Real.sqrt (X r u ^ 2 + u * Y r u ^ 2)) *
        (↑(2 : ℕ) * X r u ^ (2 - 1) * Xr r u + u * (↑(2 : ℕ) * Y r u ^ (2 - 1) * Yr r u)) by
      dsimp only [Pr, P]; norm_num; field_simp [hPpos.ne']]
    exact h2
  have hP_du : ∀ r ∈ Icc 0 r₁, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => P r y) (Pu r u) u := by
    intro r hr u hu
    have hPpos := hP_pos_a r ⟨hr.1, hr.2.trans hr₁.2⟩ u (Ioo_subset_Icc_self hu)
    have hsum_ne : X r u ^ 2 + u * Y r u ^ 2 ≠ 0 := by
      intro h0; dsimp only [P] at hPpos; rw [h0, Real.sqrt_zero] at hPpos; exact lt_irrefl 0 hPpos
    have hx := (hX_du r ⟨hr.1, hr.2.trans hr₁_le_r0⟩ u hu).pow 2
    have hy := (hasDerivAt_id' u).mul ((hY_du r ⟨hr.1, hr.2.trans hr₁_le_r0⟩ u hu).pow 2)
    have h2 := (Real.hasDerivAt_sqrt hsum_ne).comp u (hx.add hy)
    dsimp only [P]
    rw [show Pu r u = 1 / (2 * Real.sqrt (X r u ^ 2 + u * Y r u ^ 2)) *
        (↑(2 : ℕ) * X r u ^ (2 - 1) * Xu r u +
          (1 * Y r u ^ 2 + u * (↑(2 : ℕ) * Y r u ^ (2 - 1) * Yu r u))) by
      dsimp only [Pu, P]; norm_num; field_simp [hPpos.ne']; ring]
    exact h2
  have hR_dr : ∀ r ∈ Ioo 0 r₁, ∀ u ∈ Icc 0 uMax, HasDerivAt (fun x => Rmap x u) (Rmap_r r u) r := by
    intro r hr u hu
    dsimp only [Rmap]
    rw [show Rmap_r r u = 1 * P r u + r * Pr r u by dsimp only [Rmap_r]; ring]
    exact (hasDerivAt_id' r).mul (hP_dr r hr u hu)
  have hR_du : ∀ r ∈ Icc 0 r₁, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => Rmap r y) (Rmap_u r u) u := by
    intro r hr u hu
    exact (hP_du r hr u hu).const_mul r
  have hR_top_cont : ContinuousOn (fun u => Rmap r₁ u) (Icc 0 uMax) :=
    (continuousOn_fst.mul hP_cont_a).comp (continuousOn_const.prodMk continuousOn_id)
      (fun u hu => ⟨⟨hr₁.1.le, hr₁.2⟩, hu⟩)
  obtain ⟨u_m, hu_m, hR_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, huMax.le⟩ hR_top_cont
  set R₁ := Rmap r₁ u_m
  have hR₁_pos : 0 < R₁ :=
    mul_pos hr₁.1 (hP_pos_a r₁ ⟨hr₁.1.le, hr₁.2⟩ u_m hu_m)
  obtain ⟨rOf, hrOf_spec, hrOf_oo, hrOf_uniq, hrOf_cont, hrOf_dR, hrOf_du⟩ :=
    exists_c1_param_inv hr₁.1 huMax.le hR₁_pos
      ((continuousOn_fst.mul hP_cont_a).mono hsub_1)
      (hRmap_r_cont_a.mono hsub_1) (hRmap_u_cont_a.mono hsub_1)
      hRr_pos hR_dr hR_du
      (fun u _ => by simp [Rmap])
      (fun u hu => hR_min hu)
  have hrOf_zero : ∀ u ∈ Icc 0 uMax, rOf 0 u = 0 := fun u hu =>
    (hrOf_uniq 0 ⟨le_rfl, hR₁_pos.le⟩ u hu 0 ⟨le_rfl, hr₁.1.le⟩ (by simp [Rmap])).symm
  let τ (r u : ℝ) : ℝ := 1 - sgn * X r u / P r u
  let τr (r u : ℝ) : ℝ := -sgn * (Xr r u * P r u - X r u * Pr r u) / P r u ^ 2
  let τu (r u : ℝ) : ℝ := -sgn * (Xu r u * P r u - X r u * Pu r u) / P r u ^ 2
  have hτ_cont : ContinuousOn (fun p : ℝ × ℝ => τ p.1 p.2) (Icc 0 r₁ ×ˢ Icc 0 uMax) :=
    continuousOn_const.sub ((continuousOn_const.mul (hX_cont.mono hsub_10)).div
      (hP_cont_a.mono hsub_1) (fun p hp => (hP_pos_a p.1 ⟨hp.1.1, hp.1.2.trans hr₁.2⟩ p.2 hp.2).ne'))
  have hτr_cont : ContinuousOn (fun p : ℝ × ℝ => τr p.1 p.2) (Icc 0 r₁ ×ˢ Icc 0 uMax) :=
    (continuousOn_const.mul
      (((hXr_cont.mono hsub_10).mul (hP_cont_a.mono hsub_1)).sub
        ((hX_cont.mono hsub_10).mul (hPr_cont_a.mono hsub_1)))).div
      ((hP_cont_a.mono hsub_1).pow 2)
      (fun p hp => pow_ne_zero 2 (hP_pos_a p.1 ⟨hp.1.1, hp.1.2.trans hr₁.2⟩ p.2 hp.2).ne')
  have hτu_cont : ContinuousOn (fun p : ℝ × ℝ => τu p.1 p.2) (Icc 0 r₁ ×ˢ Icc 0 uMax) :=
    (continuousOn_const.mul
      (((hXu_cont.mono hsub_10).mul (hP_cont_a.mono hsub_1)).sub
        ((hX_cont.mono hsub_10).mul (hPu_cont_a.mono hsub_1)))).div
      ((hP_cont_a.mono hsub_1).pow 2)
      (fun p hp => pow_ne_zero 2 (hP_pos_a p.1 ⟨hp.1.1, hp.1.2.trans hr₁.2⟩ p.2 hp.2).ne')
  have hτ_dr : ∀ r ∈ Ioo 0 r₁, ∀ u ∈ Icc 0 uMax, HasDerivAt (fun x => τ x u) (τr r u) r := by
    intro r hr u hu
    have hPp := hP_pos_a r ⟨hr.1.le, hr.2.le.trans hr₁.2⟩ u hu
    have h1 := ((hX_dr r ⟨hr.1, hr.2.trans_le hr₁_le_r0⟩ u hu).const_mul sgn).div
      (hP_dr r hr u hu) hPp.ne'
    have h2 := (hasDerivAt_const r (1 : ℝ)).sub h1
    dsimp only [τ]
    rw [show τr r u = 0 - (sgn * Xr r u * P r u - sgn * X r u * Pr r u) / P r u ^ 2 by
      dsimp only [τr]; ring]
    exact h2
  have hτ_du : ∀ r ∈ Icc 0 r₁, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => τ r y) (τu r u) u := by
    intro r hr u hu
    have hPp := hP_pos_a r ⟨hr.1, hr.2.trans hr₁.2⟩ u (Ioo_subset_Icc_self hu)
    have h1 := ((hX_du r ⟨hr.1, hr.2.trans hr₁_le_r0⟩ u hu).const_mul sgn).div
      (hP_du r hr u hu) hPp.ne'
    have h2 := (hasDerivAt_const u (1 : ℝ)).sub h1
    dsimp only [τ]
    rw [show τu r u = 0 - (sgn * Xu r u * P r u - sgn * X r u * Pu r u) / P r u ^ 2 by
      dsimp only [τu]; ring]
    exact h2
  have hPu0 : ∀ u ∈ Icc 0 uMax, Pu 0 u = 0 := by
    have hopen : EqOn (fun u => Pu 0 u) (fun _ => 0) (Ioo 0 uMax) := by
      intro u hu
      have h1 := hP_du 0 ⟨le_rfl, hr₁.1.le⟩ u hu
      have hev : (fun y => P 0 y) =ᶠ[𝓝 u] fun _ => cStar := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
        exact hP0 y (Ioo_subset_Icc_self hy)
      have h2 := (hasDerivAt_const u cStar).congr_of_eventuallyEq hev
      exact h1.unique h2
    exact Set.EqOn.of_subset_closure hopen
      (hPu_cont_a.comp (continuousOn_const.prodMk continuousOn_id)
        (fun u hu => ⟨⟨le_rfl, hr_a_pos.le⟩, hu⟩))
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo huMax.ne])
  have hτu0_pos : ∀ u ∈ Icc 0 uMax, 0 < τu 0 u := fun u hu => by
    dsimp only [τu]
    rw [hP0 u hu, hPu0 u hu, mul_zero, sub_zero]
    have hneg : 0 < -(sgn * Xu 0 u) := neg_pos.mpr (hXu0_neg u hu)
    have heq : -sgn * (Xu 0 u * cStar) / cStar ^ 2 = -(sgn * Xu 0 u) / cStar := by
      field_simp [hc.ne']
    rw [heq]
    exact div_pos hneg hc
  let rOf_R (R u : ℝ) : ℝ := 1 / Rmap_r (rOf R u) u
  let rOf_u (R u : ℝ) : ℝ := -Rmap_u (rOf R u) u / Rmap_r (rOf R u) u
  let τtilde (R u : ℝ) : ℝ := τ (rOf R u) u
  let τtilde_R (R u : ℝ) : ℝ := τr (rOf R u) u * rOf_R R u
  let τtilde_u (R u : ℝ) : ℝ := τr (rOf R u) u * rOf_u R u + τu (rOf R u) u
  have hmap_rOf : MapsTo (fun p : ℝ × ℝ => (rOf p.1 p.2, p.2))
      (Icc 0 R₁ ×ˢ Icc 0 uMax) (Icc 0 r₁ ×ˢ Icc 0 uMax) :=
    fun p hp => ⟨(hrOf_spec p.1 hp.1 p.2 hp.2).1, hp.2⟩
  have hpair_cont : ContinuousOn (fun p : ℝ × ℝ => (rOf p.1 p.2, p.2)) (Icc 0 R₁ ×ˢ Icc 0 uMax) :=
    hrOf_cont.prodMk continuousOn_snd
  have hrOf_R_cont : ContinuousOn (fun p : ℝ × ℝ => rOf_R p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax) :=
    continuousOn_const.div ((hRmap_r_cont_a.mono hsub_1).comp hpair_cont hmap_rOf)
      (fun p hp => (hRr_pos _ (hmap_rOf hp).1 _ hp.2).ne')
  have hrOf_u_cont : ContinuousOn (fun p : ℝ × ℝ => rOf_u p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax) :=
    ((hRmap_u_cont_a.mono hsub_1).comp hpair_cont hmap_rOf).neg.div
      ((hRmap_r_cont_a.mono hsub_1).comp hpair_cont hmap_rOf)
      (fun p hp => (hRr_pos _ (hmap_rOf hp).1 _ hp.2).ne')
  have hτt_cont : ContinuousOn (fun p : ℝ × ℝ => τtilde p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax) :=
    hτ_cont.comp hpair_cont hmap_rOf
  have hτtR_cont : ContinuousOn (fun p : ℝ × ℝ => τtilde_R p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax) :=
    (hτr_cont.comp hpair_cont hmap_rOf).mul hrOf_R_cont
  have hτtu_cont : ContinuousOn (fun p : ℝ × ℝ => τtilde_u p.1 p.2) (Icc 0 R₁ ×ˢ Icc 0 uMax) :=
    ((hτr_cont.comp hpair_cont hmap_rOf).mul hrOf_u_cont).add (hτu_cont.comp hpair_cont hmap_rOf)
  have hτt_dR : ∀ R ∈ Ioo 0 R₁, ∀ u ∈ Icc 0 uMax,
      HasDerivAt (fun x => τtilde x u) (τtilde_R R u) R := fun R hR u hu =>
    HasDerivAt.comp (h₂ := fun x => τ x u) R
      (hτ_dr (rOf R u) (hrOf_oo R hR u hu) u hu) (hrOf_dR R hR u hu)
  have hτt_du : ∀ R ∈ Ico 0 R₁, ∀ u ∈ Ioo 0 uMax,
      HasDerivAt (fun y => τtilde R y) (τtilde_u R u) u := by
    intro R hR u hu
    rcases eq_or_lt_of_le hR.1 with rfl | hR_pos
    · have heq : (fun s => τtilde 0 s) =ᶠ[𝓝 u] fun s => τ 0 s := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
        dsimp only [τtilde]; rw [hrOf_zero s (Ioo_subset_Icc_self hs)]
      have h1 := (hτ_du 0 ⟨le_rfl, hr₁.1.le⟩ u hu).congr_of_eventuallyEq heq
      rw [show τtilde_u 0 u = τu 0 u by
        dsimp only [τtilde_u, rOf_u, Rmap_u]
        rw [hrOf_zero u (Ioo_subset_Icc_self hu), zero_mul, neg_zero, zero_div, mul_zero, zero_add]]
      exact h1
    · have hru := hrOf_oo R ⟨hR_pos, hR.2⟩ u (Ioo_subset_Icc_self hu)
      have hc := hasDerivAt_comp_prod (H := τ) (Hr := τr) (Hu := τu) hru hu
        (fun x hx y hy => hτ_dr x hx y (Ioo_subset_Icc_self hy))
        (hτ_du (rOf R u) (Ioo_subset_Icc_self hru) u hu)
        (hτr_cont.continuousAt (Filter.mem_of_superset
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hru, hu⟩)
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
        (hrOf_du R ⟨hR_pos, hR.2⟩ u hu) (hasDerivAt_id u)
      simpa [τtilde, τtilde_u, rOf_u] using hc
  have hτ_zero : ∀ r ∈ Icc 0 r₁, τ r 0 = 0 := fun r hr => by
    have hPpos := hP_pos_a r ⟨hr.1, hr.2.trans hr₁.2⟩ 0 ⟨le_rfl, huMax.le⟩
    have hPs := hPs_pos_a r ⟨hr.1, hr.2.trans hr₁.2⟩ 0 ⟨le_rfl, huMax.le⟩
    have hsq : (sgn * X r 0) ^ 2 = P r 0 ^ 2 := by
      dsimp only [P]
      rw [zero_mul, add_zero, Real.sq_sqrt (sq_nonneg _), mul_pow, hsgn, one_mul]
    have heq : sgn * X r 0 = P r 0 := by nlinarith
    dsimp only [τ]
    rw [heq, div_self hPpos.ne', sub_self]
  exact ⟨{
    r₁ := r₁
    R₁ := R₁
    r₁_pos := hr₁.1
    r₁_le := hr₁_le_r0
    R₁_pos := hR₁_pos
    rOf := rOf
    rOf_R := rOf_R
    rOf_u := rOf_u
    τtilde := τtilde
    τtilde_R := τtilde_R
    τtilde_u := τtilde_u
    P_pos := fun r hr u hu => hP_pos_a r ⟨hr.1, hr.2.trans hr₁.2⟩ u hu
    P_sgn_pos := fun r hr u hu => hPs_pos_a r ⟨hr.1, hr.2.trans hr₁.2⟩ u hu
    Y_pos := fun r hr u hu => hY_pos_a r ⟨hr.1, hr.2.trans hr₁.2⟩ u hu
    rOf_spec := hrOf_spec
    rOf_oo := hrOf_oo
    rOf_uniq := hrOf_uniq
    rOf_cont := hrOf_cont
    rOf_R_cont := hrOf_R_cont
    rOf_u_cont := hrOf_u_cont
    rOf_dR := hrOf_dR
    rOf_du := hrOf_du
    τt_eq := fun _ _ => rfl
    τt_cont := hτt_cont
    τtR_cont := hτtR_cont
    τtu_cont := hτtu_cont
    τt_dR := hτt_dR
    τt_du := hτt_du
    τtu0_pos := fun u hu => by
      dsimp only [τtilde_u, rOf_u, Rmap_u]
      rw [hrOf_zero u hu, zero_mul, neg_zero, zero_div, mul_zero, zero_add]
      exact hτu0_pos u hu
    τt_zero_u := fun R hR => hτ_zero (rOf R 0) (hrOf_spec R hR 0 ⟨le_rfl, huMax.le⟩).1
    τt_zero_R := fun u hu => by
      dsimp only [τtilde, τ]
      rw [hrOf_zero u hu, hP0 u hu] }⟩

/-- Construct `PoleChartInv` via two applications of `exists_c1_param_inv`. -/
private theorem build_poleChartInv {r₀ uMax τMax cStar sgn : ℝ}
    (hr₀ : 0 < r₀) (huMax : 0 < uMax) (hτMax : 0 < τMax) (hc : 0 < cStar)
    (hsgn : sgn ^ 2 = 1)
    {X Xr Xu Y Yr Yu : ℝ → ℝ → ℝ}
    (hX_cont : ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hXr_cont : ContinuousOn (fun p : ℝ × ℝ => Xr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hXu_cont : ContinuousOn (fun p : ℝ × ℝ => Xu p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hX_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Icc 0 uMax, HasDerivAt (fun x => X x u) (Xr r u) r)
    (hX_du : ∀ r ∈ Icc 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => X r y) (Xu r u) u)
    (hY_cont : ContinuousOn (fun p : ℝ × ℝ => Y p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hYr_cont : ContinuousOn (fun p : ℝ × ℝ => Yr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hYu_cont : ContinuousOn (fun p : ℝ × ℝ => Yu p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hY_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Icc 0 uMax, HasDerivAt (fun x => Y x u) (Yr r u) r)
    (hY_du : ∀ r ∈ Icc 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => Y r y) (Yu r u) u)
    (hsemi : ∀ u ∈ Icc 0 uMax, X 0 u ^ 2 + u * Y 0 u ^ 2 = cStar ^ 2)
    (hX0_sgn : ∀ u ∈ Icc 0 uMax, 0 < cStar + sgn * X 0 u)
    (hY0_pos : ∀ u ∈ Icc 0 uMax, 0 < Y 0 u)
    (hXu0_neg : ∀ u ∈ Icc 0 uMax, sgn * Xu 0 u < 0)
    (hτ_top : τMax < 1 - sgn * X 0 uMax / cStar) :
    Nonempty (PoleChartInv r₀ uMax τMax cStar sgn X Y) := by
  obtain ⟨rad⟩ := build_poleRadiusInv hr₀ huMax hc hsgn
    hX_cont hXr_cont hXu_cont hX_dr hX_du
    hY_cont hYr_cont hYu_cont hY_dr hY_du
    hsemi hX0_sgn hY0_pos hXu0_neg
  obtain ⟨R_b1, hR_b1, hτtu_pos⟩ :=
    exists_pos_strip_of_edge_pos rad.R₁_pos huMax.le rad.τtu_cont rad.τtu0_pos
  have htop_cont : ContinuousOn (fun R => rad.τtilde R uMax - τMax) (Icc 0 rad.R₁) :=
    (rad.τt_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun R hR => ⟨hR, ⟨huMax.le, le_rfl⟩⟩)).sub continuousOn_const
  have htop_pos0 : 0 < rad.τtilde 0 uMax - τMax := by
    rw [rad.τt_zero_R uMax ⟨huMax.le, le_rfl⟩]; linarith
  have hev_top := (htop_cont 0 ⟨le_rfl, rad.R₁_pos.le⟩).tendsto.eventually (Ioi_mem_nhds htop_pos0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_top
  obtain ⟨δ_top, hδ_top_pos, hδ_top⟩ := hev_top
  set Rmax := min (R_b1 / 2) (min (δ_top / 2) (rad.R₁ / 2))
  have hRmax_pos : 0 < Rmax :=
    lt_min (half_pos hR_b1.1) (lt_min (half_pos hδ_top_pos) (half_pos rad.R₁_pos))
  have hRmax_lt_R1 : Rmax < rad.R₁ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self rad.R₁_pos)
  have hRmax_le_Rb1 : Rmax ≤ R_b1 := (min_le_left _ _).trans (half_lt_self hR_b1.1).le
  have hτtop_ge : ∀ R ∈ Icc 0 Rmax, τMax ≤ rad.τtilde R uMax := fun R hR => by
    have hdist : dist R 0 < δ_top := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hR.1]
      exact hR.2.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt
        (half_lt_self hδ_top_pos))
    have hgt : 0 < rad.τtilde R uMax - τMax := hδ_top hdist ⟨hR.1, hR.2.trans hRmax_lt_R1.le⟩
    linarith
  let swapF (u R : ℝ) : ℝ := rad.τtilde R u
  let swapFu (u R : ℝ) : ℝ := rad.τtilde_u R u
  let swapFR (u R : ℝ) : ℝ := rad.τtilde_R R u
  have hswap_sub : MapsTo (fun z : ℝ × ℝ => (z.2, z.1))
      (Icc 0 uMax ×ˢ Icc 0 Rmax) (Icc 0 rad.R₁ ×ˢ Icc 0 uMax) :=
    fun z hz => ⟨⟨hz.2.1, hz.2.2.trans hRmax_lt_R1.le⟩, hz.1⟩
  have hswap_cont : ContinuousOn (fun z : ℝ × ℝ => swapF z.1 z.2) (Icc 0 uMax ×ˢ Icc 0 Rmax) :=
    rad.τt_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap_sub
  have hswapFu_cont : ContinuousOn (fun z : ℝ × ℝ => swapFu z.1 z.2) (Icc 0 uMax ×ˢ Icc 0 Rmax) :=
    rad.τtu_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap_sub
  have hswapFR_cont : ContinuousOn (fun z : ℝ × ℝ => swapFR z.1 z.2) (Icc 0 uMax ×ˢ Icc 0 Rmax) :=
    rad.τtR_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap_sub
  have hswap_du : ∀ u ∈ Ioo 0 uMax, ∀ R ∈ Icc 0 Rmax,
      HasDerivAt (fun s => swapF s R) (swapFu u R) u := fun u hu R hR =>
    rad.τt_du R ⟨hR.1, hR.2.trans_lt hRmax_lt_R1⟩ u hu
  have hswap_dR : ∀ u ∈ Icc 0 uMax, ∀ R ∈ Ioo 0 Rmax,
      HasDerivAt (fun q => swapF u q) (swapFR u R) R := fun u hu R hR =>
    rad.τt_dR R ⟨hR.1, hR.2.trans hRmax_lt_R1⟩ u hu
  obtain ⟨uOf, huOf_spec, huOf_oo, huOf_uniq, huOf_cont, huOf_dτ, huOf_dR⟩ :=
    exists_c1_param_inv huMax hRmax_pos.le hτMax hswap_cont hswapFu_cont hswapFR_cont
      (fun u hu R hR => hτtu_pos R ⟨hR.1, hR.2.trans hRmax_le_Rb1⟩ u hu)
      hswap_du hswap_dR
      (fun R hR => le_of_eq (rad.τt_zero_u R ⟨hR.1, hR.2.trans hRmax_lt_R1.le⟩))
      hτtop_ge
  let uInv (R τ : ℝ) : ℝ := uOf τ R
  let rInv (R τ : ℝ) : ℝ := rad.rOf R (uInv R τ)
  let uInvτ (R τ : ℝ) : ℝ := 1 / rad.τtilde_u R (uInv R τ)
  let uInvR (R τ : ℝ) : ℝ := -rad.τtilde_R R (uInv R τ) / rad.τtilde_u R (uInv R τ)
  let rInvR (R τ : ℝ) : ℝ := rad.rOf_R R (uInv R τ) + rad.rOf_u R (uInv R τ) * uInvR R τ
  let rInvτ (R τ : ℝ) : ℝ := rad.rOf_u R (uInv R τ) * uInvτ R τ
  have huInv_cont : ContinuousOn (fun p : ℝ × ℝ => uInv p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax) :=
    huOf_cont.comp (continuousOn_snd.prodMk continuousOn_fst) (fun p hp => ⟨hp.2, hp.1⟩)
  have hmap_Ru : MapsTo (fun p : ℝ × ℝ => (p.1, uInv p.1 p.2))
      (Icc 0 Rmax ×ˢ Icc 0 τMax) (Icc 0 rad.R₁ ×ˢ Icc 0 uMax) :=
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans hRmax_lt_R1.le⟩, (huOf_spec p.2 hp.2 p.1 hp.1).1⟩
  have hRu_cont : ContinuousOn (fun p : ℝ × ℝ => (p.1, uInv p.1 p.2))
      (Icc 0 Rmax ×ˢ Icc 0 τMax) := continuousOn_fst.prodMk huInv_cont
  have hrInv_cont : ContinuousOn (fun p : ℝ × ℝ => rInv p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax) :=
    rad.rOf_cont.comp hRu_cont hmap_Ru
  have huInvτ_cont : ContinuousOn (fun p : ℝ × ℝ => uInvτ p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax) :=
    continuousOn_const.div (rad.τtu_cont.comp hRu_cont hmap_Ru)
      (fun p hp => (hτtu_pos p.1 ⟨hp.1.1, hp.1.2.trans hRmax_le_Rb1⟩ _
        (huOf_spec p.2 hp.2 p.1 hp.1).1).ne')
  have huInvR_cont : ContinuousOn (fun p : ℝ × ℝ => uInvR p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax) :=
    (rad.τtR_cont.comp hRu_cont hmap_Ru).neg.div (rad.τtu_cont.comp hRu_cont hmap_Ru)
      (fun p hp => (hτtu_pos p.1 ⟨hp.1.1, hp.1.2.trans hRmax_le_Rb1⟩ _
        (huOf_spec p.2 hp.2 p.1 hp.1).1).ne')
  have hrInvR_cont : ContinuousOn (fun p : ℝ × ℝ => rInvR p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax) :=
    (rad.rOf_R_cont.comp hRu_cont hmap_Ru).add ((rad.rOf_u_cont.comp hRu_cont hmap_Ru).mul huInvR_cont)
  have hrInvτ_cont : ContinuousOn (fun p : ℝ × ℝ => rInvτ p.1 p.2) (Icc 0 Rmax ×ˢ Icc 0 τMax) :=
    (rad.rOf_u_cont.comp hRu_cont hmap_Ru).mul huInvτ_cont
  refine ⟨{
    r₁ := rad.r₁
    Rmax := Rmax
    r₁_pos := rad.r₁_pos
    r₁_le := rad.r₁_le
    Rmax_pos := hRmax_pos
    rInv := rInv
    uInv := uInv
    rInvR := rInvR
    rInvτ := rInvτ
    uInvR := uInvR
    uInvτ := uInvτ
    rInv_mem := fun R hR τ hτ =>
      (rad.rOf_spec R ⟨hR.1, hR.2.trans hRmax_lt_R1.le⟩ (uInv R τ) (huOf_spec τ hτ R hR).1).1
    uInv_mem := fun R hR τ hτ => (huOf_spec τ hτ R hR).1
    rInv_oo := fun R hR τ hτ =>
      rad.rOf_oo R ⟨hR.1, hR.2.trans hRmax_lt_R1⟩ (uInv R τ)
        (Ioo_subset_Icc_self (huOf_oo τ hτ R (Ioo_subset_Icc_self hR)))
    uInv_oo := fun R hR τ hτ => huOf_oo τ hτ R (Ioo_subset_Icc_self hR)
    P_pos := rad.P_pos
    P_sgn_pos := rad.P_sgn_pos
    Y_pos := rad.Y_pos
    R_eq := fun R hR τ hτ =>
      (rad.rOf_spec R ⟨hR.1, hR.2.trans hRmax_lt_R1.le⟩ (uInv R τ) (huOf_spec τ hτ R hR).1).2
    τ_eq := fun R hR τ hτ => by
      have h1 := (huOf_spec τ hτ R hR).2
      dsimp only [swapF] at h1
      rw [rad.τt_eq] at h1
      exact h1
    uniq := fun R hR τ hτ r hr u hu hReq hτeq => by
      have hr_eq : r = rad.rOf R u :=
        rad.rOf_uniq R ⟨hR.1, hR.2.trans hRmax_lt_R1.le⟩ u hu r hr hReq
      have hu_eq : u = uOf τ R :=
        huOf_uniq τ hτ R hR u hu (by dsimp only [swapF]; rw [rad.τt_eq, ← hr_eq]; exact hτeq)
      exact ⟨by rw [hr_eq, hu_eq], hu_eq⟩
    rInv_cont := hrInv_cont
    uInv_cont := huInv_cont
    rInvR_cont := hrInvR_cont
    rInvτ_cont := hrInvτ_cont
    uInvR_cont := huInvR_cont
    uInvτ_cont := huInvτ_cont
    rInv_dR := fun R hR τ hτ => by
      have hR1 : R ∈ Ioo 0 rad.R₁ := ⟨hR.1, hR.2.trans hRmax_lt_R1⟩
      have hu_in : uInv R τ ∈ Ioo 0 uMax := huOf_oo τ hτ R (Ioo_subset_Icc_self hR)
      have hc := hasDerivAt_comp_prod (H := rad.rOf) (Hr := rad.rOf_R) (Hu := rad.rOf_u)
        (f := id) (g := fun q => uOf τ q) (x := R) hR1 hu_in
        (fun x hx y hy => rad.rOf_dR x hx y (Ioo_subset_Icc_self hy))
        (rad.rOf_du R hR1 (uInv R τ) hu_in)
        (rad.rOf_R_cont.continuousAt (Filter.mem_of_superset
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hR1, hu_in⟩)
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
        (hasDerivAt_id R) (huOf_dR τ hτ R hR)
      simpa [rInv, rInvR, uInv, uInvR, swapFR, swapFu] using hc
    rInv_dτ := fun R hR τ hτ => by
      have hR1 : R ∈ Ioo 0 rad.R₁ := ⟨hR.1, hR.2.trans hRmax_lt_R1⟩
      have hu_in : uInv R τ ∈ Ioo 0 uMax := huOf_oo τ hτ R (Ioo_subset_Icc_self hR)
      exact (rad.rOf_du R hR1 (uInv R τ) hu_in).comp τ (huOf_dτ τ hτ R (Ioo_subset_Icc_self hR))
    uInv_dR := fun R hR τ hτ => huOf_dR τ hτ R hR
    uInv_dτ := fun R hR τ hτ => huOf_dτ τ hτ R (Ioo_subset_Icc_self hR)
    uInv_gt := fun uLow huLow τLow hτLow hlt => by
      have hc0 : ContinuousOn (fun R => τLow - rad.τtilde R uLow) (Icc 0 Rmax) :=
        continuousOn_const.sub (rad.τt_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun R hR => ⟨⟨hR.1, hR.2.trans hRmax_lt_R1.le⟩, Ioo_subset_Icc_self huLow⟩))
      have hpos0 : 0 < τLow - rad.τtilde 0 uLow := by
        rw [rad.τt_zero_R uLow (Ioo_subset_Icc_self huLow)]
        linarith
      have hev := (hc0 0 ⟨le_rfl, hRmax_pos.le⟩).tendsto.eventually (Ioi_mem_nhds hpos0)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      set R' := min (δ / 2) Rmax
      have hR'_pos : 0 < R' := lt_min (half_pos hδ_pos) hRmax_pos
      refine ⟨R', ⟨hR'_pos, min_le_right _ _⟩, fun R hR τ hτ => ?_⟩
      have hR_m : R ∈ Icc 0 Rmax := ⟨hR.1, hR.2.trans (min_le_right _ _)⟩
      have hdist : dist R 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hR.1]
        exact hR.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      have hlt_R : rad.τtilde R uLow < τLow := by linarith [hδ hdist hR_m]
      have hmono_R : StrictMonoOn (fun s => swapF s R) (Icc 0 uMax) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 uMax)
          (hswap_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hR_m⟩))
          (fun s hs => by
            rw [interior_Icc] at hs
            rw [(hswap_du s hs R hR_m).deriv]
            exact hτtu_pos R ⟨hR_m.1, hR_m.2.trans hRmax_le_Rb1⟩ s (Ioo_subset_Icc_self hs))
      have hτ_le : swapF uLow R < swapF (uInv R τ) R := by
        have h1 : swapF (uInv R τ) R = τ :=
          (huOf_spec τ ⟨hτLow.1.le.trans hτ.1, hτ.2⟩ R hR_m).2
        rw [h1]; exact hlt_R.trans_le hτ.1
      by_contra hle
      push Not at hle
      have hge := hmono_R.monotoneOn
        (huOf_spec τ ⟨hτLow.1.le.trans hτ.1, hτ.2⟩ R hR_m).1 (Ioo_subset_Icc_self huLow) hle
      linarith }⟩

private def RectC1 (R₀ t0 t1 : ℝ) (f fR ft : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 R₀ ×ˢ Icc t0 t1) ∧
  ContinuousOn (fun p : ℝ × ℝ => fR p.1 p.2) (Icc 0 R₀ ×ˢ Icc t0 t1) ∧
  ContinuousOn (fun p : ℝ × ℝ => ft p.1 p.2) (Icc 0 R₀ ×ˢ Icc t0 t1) ∧
  (∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo t0 t1, HasDerivAt (fun x => f x t) (fR R t) R) ∧
  (∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo t0 t1, HasDerivAt (fun y => f R y) (ft R t) t)

private lemma rect_c1_opaque {R₀ t0 t1 : ℝ} {f fR ft : ℝ → ℝ → ℝ}
    (h : RectC1 R₀ t0 t1 f fR ft) :
    ∃ fR' ft', RectC1 R₀ t0 t1 f fR' ft' := ⟨fR, ft, h⟩

private lemma rect_c1_congr {R₀ t0 t1 : ℝ} {f g fR ft : ℝ → ℝ → ℝ}
    (h : RectC1 R₀ t0 t1 f fR ft) (hfg : ∀ R t, f R t = g R t) :
    ∃ gR gt, RectC1 R₀ t0 t1 g gR gt := by
  have heq : f = g := funext fun R => funext fun t => hfg R t
  exact ⟨fR, ft, heq ▸ h⟩

private lemma rect_c1_add {R₀ t0 t1 : ℝ} {a aR at' b bR bt : ℝ → ℝ → ℝ}
    (ha : RectC1 R₀ t0 t1 a aR at') (hb : RectC1 R₀ t0 t1 b bR bt) :
    RectC1 R₀ t0 t1 (fun R t => a R t + b R t) (fun R t => aR R t + bR R t)
      (fun R t => at' R t + bt R t) :=
  ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, ha.2.2.1.add hb.2.2.1,
   fun R hR t ht => (ha.2.2.2.1 R hR t ht).add (hb.2.2.2.1 R hR t ht),
   fun R hR t ht => (ha.2.2.2.2 R hR t ht).add (hb.2.2.2.2 R hR t ht)⟩

private lemma rect_c1_sub {R₀ t0 t1 : ℝ} {a aR at' b bR bt : ℝ → ℝ → ℝ}
    (ha : RectC1 R₀ t0 t1 a aR at') (hb : RectC1 R₀ t0 t1 b bR bt) :
    RectC1 R₀ t0 t1 (fun R t => a R t - b R t) (fun R t => aR R t - bR R t)
      (fun R t => at' R t - bt R t) :=
  ⟨ha.1.sub hb.1, ha.2.1.sub hb.2.1, ha.2.2.1.sub hb.2.2.1,
   fun R hR t ht => (ha.2.2.2.1 R hR t ht).sub (hb.2.2.2.1 R hR t ht),
   fun R hR t ht => (ha.2.2.2.2 R hR t ht).sub (hb.2.2.2.2 R hR t ht)⟩

private lemma rect_c1_mul {R₀ t0 t1 : ℝ} {a aR at' b bR bt : ℝ → ℝ → ℝ}
    (ha : RectC1 R₀ t0 t1 a aR at') (hb : RectC1 R₀ t0 t1 b bR bt) :
    RectC1 R₀ t0 t1 (fun R t => a R t * b R t)
      (fun R t => aR R t * b R t + a R t * bR R t)
      (fun R t => at' R t * b R t + a R t * bt R t) :=
  ⟨ha.1.mul hb.1, (ha.2.1.mul hb.1).add (ha.1.mul hb.2.1),
   (ha.2.2.1.mul hb.1).add (ha.1.mul hb.2.2.1),
   fun R hR t ht => (ha.2.2.2.1 R hR t ht).mul (hb.2.2.2.1 R hR t ht),
   fun R hR t ht => (ha.2.2.2.2 R hR t ht).mul (hb.2.2.2.2 R hR t ht)⟩

private lemma rect_c1_div {R₀ t0 t1 : ℝ} {a aR at' b bR bt : ℝ → ℝ → ℝ}
    (ha : RectC1 R₀ t0 t1 a aR at') (hb : RectC1 R₀ t0 t1 b bR bt)
    (hne : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc t0 t1, b R t ≠ 0) :
    RectC1 R₀ t0 t1 (fun R t => a R t / b R t)
      (fun R t => (aR R t * b R t - a R t * bR R t) / b R t ^ 2)
      (fun R t => (at' R t * b R t - a R t * bt R t) / b R t ^ 2) :=
  ⟨ha.1.div hb.1 (fun p hp => hne p.1 hp.1 p.2 hp.2),
   ((ha.2.1.mul hb.1).sub (ha.1.mul hb.2.1)).div (hb.1.pow 2)
     (fun p hp => pow_ne_zero 2 (hne p.1 hp.1 p.2 hp.2)),
   ((ha.2.2.1.mul hb.1).sub (ha.1.mul hb.2.2.1)).div (hb.1.pow 2)
     (fun p hp => pow_ne_zero 2 (hne p.1 hp.1 p.2 hp.2)),
   fun R hR t ht => (ha.2.2.2.1 R hR t ht).div (hb.2.2.2.1 R hR t ht)
     (hne R (Ioo_subset_Icc_self hR) t (Ioo_subset_Icc_self ht)),
   fun R hR t ht => (ha.2.2.2.2 R hR t ht).div (hb.2.2.2.2 R hR t ht)
     (hne R (Ioo_subset_Icc_self hR) t (Ioo_subset_Icc_self ht))⟩

private lemma rect_c1_sqrt {R₀ t0 t1 : ℝ} {a aR at' : ℝ → ℝ → ℝ}
    (ha : RectC1 R₀ t0 t1 a aR at')
    (hpos : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc t0 t1, 0 < a R t) :
    RectC1 R₀ t0 t1 (fun R t => Real.sqrt (a R t))
      (fun R t => aR R t / (2 * Real.sqrt (a R t)))
      (fun R t => at' R t / (2 * Real.sqrt (a R t))) :=
  ⟨Real.continuous_sqrt.comp_continuousOn ha.1,
   ha.2.1.div (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn ha.1))
     (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hpos p.1 hp.1 p.2 hp.2)).ne'),
   ha.2.2.1.div (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn ha.1))
     (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hpos p.1 hp.1 p.2 hp.2)).ne'),
   fun R hR t ht => by
     have h1 := (Real.hasDerivAt_sqrt
       (hpos R (Ioo_subset_Icc_self hR) t (Ioo_subset_Icc_self ht)).ne').comp R (ha.2.2.2.1 R hR t ht)
     dsimp only
     rw [show aR R t / (2 * Real.sqrt (a R t)) = 1 / (2 * Real.sqrt (a R t)) * aR R t by ring]
     exact h1,
   fun R hR t ht => by
     have h1 := (Real.hasDerivAt_sqrt
       (hpos R (Ioo_subset_Icc_self hR) t (Ioo_subset_Icc_self ht)).ne').comp t (ha.2.2.2.2 R hR t ht)
     dsimp only
     rw [show at' R t / (2 * Real.sqrt (a R t)) = 1 / (2 * Real.sqrt (a R t)) * at' R t by ring]
     exact h1⟩

private lemma rect_c1_const {R₀ t0 t1 : ℝ} (k : ℝ) :
    RectC1 R₀ t0 t1 (fun _ _ => k) (fun _ _ => 0) (fun _ _ => 0) :=
  ⟨continuousOn_const, continuousOn_const, continuousOn_const,
   fun R _ _ _ => hasDerivAt_const R k, fun _ _ t _ => hasDerivAt_const t k⟩

private lemma rect_c1_neg {R₀ t0 t1 : ℝ} {a aR at' : ℝ → ℝ → ℝ}
    (ha : RectC1 R₀ t0 t1 a aR at') :
    RectC1 R₀ t0 t1 (fun R t => -a R t) (fun R t => -aR R t) (fun R t => -at' R t) :=
  ⟨ha.1.neg, ha.2.1.neg, ha.2.2.1.neg,
   fun R hR t ht => (ha.2.2.2.1 R hR t ht).neg,
   fun R hR t ht => (ha.2.2.2.2 R hR t ht).neg⟩

private lemma rect_pullC1 {r₀ δ_t cStar R₀ uMax sgn : ℝ} {X Y : ℝ → ℝ → ℝ}
    (inv : PoleChartInv r₀ uMax (1 + δ_t) cStar sgn X Y)
    (hRmax_gt : R₀ < inv.Rmax)
    (t0 t1 : ℝ) (st : ℝ) (ht_map : ∀ t ∈ Icc t0 t1, 1 + st * t ∈ Icc 0 (1 + δ_t))
    (ht_oo : ∀ t ∈ Ioo t0 t1, 1 + st * t ∈ Ioo 0 (1 + δ_t))
    (H Hr Hu : ℝ → ℝ → ℝ)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hHr : ContinuousOn (fun p : ℝ × ℝ => Hr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hHu : ContinuousOn (fun p : ℝ × ℝ => Hu p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hH_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun x => H x u) (Hr r u) r)
    (hH_du : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => H r y) (Hu r u) u) :
    RectC1 R₀ t0 t1
      (fun R t => H (inv.rInv R (1 + st * t)) (inv.uInv R (1 + st * t)))
      (fun R t =>
        Hr (inv.rInv R (1 + st * t)) (inv.uInv R (1 + st * t)) * inv.rInvR R (1 + st * t) +
        Hu (inv.rInv R (1 + st * t)) (inv.uInv R (1 + st * t)) * inv.uInvR R (1 + st * t))
      (fun R t =>
        st * (Hr (inv.rInv R (1 + st * t)) (inv.uInv R (1 + st * t)) * inv.rInvτ R (1 + st * t) +
              Hu (inv.rInv R (1 + st * t)) (inv.uInv R (1 + st * t)) * inv.uInvτ R (1 + st * t))) := by
  let Φ (p : ℝ × ℝ) : ℝ × ℝ := (inv.rInv p.1 (1 + st * p.2), inv.uInv p.1 (1 + st * p.2))
  have hτ_cont : ContinuousOn (fun p : ℝ × ℝ => (p.1, 1 + st * p.2)) (Icc 0 R₀ ×ˢ Icc t0 t1) :=
    continuousOn_fst.prodMk (continuousOn_const.add (continuousOn_const.mul continuousOn_snd))
  have hτ_maps : MapsTo (fun p : ℝ × ℝ => (p.1, 1 + st * p.2))
      (Icc 0 R₀ ×ˢ Icc t0 t1) (Icc 0 inv.Rmax ×ˢ Icc 0 (1 + δ_t)) :=
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans hRmax_gt.le⟩, ht_map p.2 hp.2⟩
  have hΦ_cont : ContinuousOn Φ (Icc 0 R₀ ×ˢ Icc t0 t1) :=
    (inv.rInv_cont.comp hτ_cont hτ_maps).prodMk (inv.uInv_cont.comp hτ_cont hτ_maps)
  have hΦ_maps : MapsTo Φ (Icc 0 R₀ ×ˢ Icc t0 t1) (Icc 0 r₀ ×ˢ Icc 0 uMax) := fun p hp =>
    let h := hτ_maps hp
    ⟨⟨(inv.rInv_mem _ h.1 _ h.2).1, (inv.rInv_mem _ h.1 _ h.2).2.trans inv.r₁_le⟩,
     inv.uInv_mem _ h.1 _ h.2⟩
  refine ⟨hH.comp hΦ_cont hΦ_maps,
    ((hHr.comp hΦ_cont hΦ_maps).mul (inv.rInvR_cont.comp hτ_cont hτ_maps)).add
      ((hHu.comp hΦ_cont hΦ_maps).mul (inv.uInvR_cont.comp hτ_cont hτ_maps)),
    continuousOn_const.mul (((hHr.comp hΦ_cont hΦ_maps).mul (inv.rInvτ_cont.comp hτ_cont hτ_maps)).add
      ((hHu.comp hΦ_cont hΦ_maps).mul (inv.uInvτ_cont.comp hτ_cont hτ_maps))), ?_, ?_⟩
  · intro R hR t ht
    have hR' : R ∈ Ioo 0 inv.Rmax := ⟨hR.1, hR.2.trans hRmax_gt⟩
    have hτ' : 1 + st * t ∈ Ioo 0 (1 + δ_t) := ht_oo t ht
    have hr_oo : inv.rInv R (1 + st * t) ∈ Ioo 0 r₀ :=
      ⟨(inv.rInv_oo R hR' _ hτ').1, (inv.rInv_oo R hR' _ hτ').2.trans_le inv.r₁_le⟩
    have hu_oo : inv.uInv R (1 + st * t) ∈ Ioo 0 uMax := inv.uInv_oo R hR' _ hτ'
    exact hasDerivAt_comp_prod (H := H) (Hr := Hr) (Hu := Hu) hr_oo hu_oo hH_dr (hH_du _ hr_oo _ hu_oo)
      (hHr.continuousAt (Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hr_oo, hu_oo⟩)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
      (inv.rInv_dR R hR' _ hτ') (inv.uInv_dR R hR' _ hτ')
  · intro R hR t ht
    have hR' : R ∈ Ioo 0 inv.Rmax := ⟨hR.1, hR.2.trans hRmax_gt⟩
    have hτ' : 1 + st * t ∈ Ioo 0 (1 + δ_t) := ht_oo t ht
    have hr_oo : inv.rInv R (1 + st * t) ∈ Ioo 0 r₀ :=
      ⟨(inv.rInv_oo R hR' _ hτ').1, (inv.rInv_oo R hR' _ hτ').2.trans_le inv.r₁_le⟩
    have hu_oo : inv.uInv R (1 + st * t) ∈ Ioo 0 uMax := inv.uInv_oo R hR' _ hτ'
    have hlin : HasDerivAt (fun y : ℝ => 1 + st * y) st t := by
      simpa using ((hasDerivAt_id' t).const_mul st).const_add (1 : ℝ)
    have hr_t : HasDerivAt (fun y => inv.rInv R (1 + st * y))
        (inv.rInvτ R (1 + st * t) * st) t := (inv.rInv_dτ R hR' _ hτ').comp t hlin
    have hu_t : HasDerivAt (fun y => inv.uInv R (1 + st * y))
        (inv.uInvτ R (1 + st * t) * st) t := (inv.uInv_dτ R hR' _ hτ').comp t hlin
    have hc := hasDerivAt_comp_prod (H := H) (Hr := Hr) (Hu := Hu)
      (f := fun y => inv.rInv R (1 + st * y)) (g := fun y => inv.uInv R (1 + st * y)) (x := t)
      hr_oo hu_oo hH_dr (hH_du _ hr_oo _ hu_oo)
      (hHr.continuousAt (Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hr_oo, hu_oo⟩)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
      hr_t hu_t
    dsimp only
    rw [show st * (Hr (inv.rInv R (1 + st * t)) (inv.uInv R (1 + st * t)) * inv.rInvτ R (1 + st * t) +
          Hu (inv.rInv R (1 + st * t)) (inv.uInv R (1 + st * t)) * inv.uInvτ R (1 + st * t)) =
        Hr (inv.rInv R (1 + st * t)) (inv.uInv R (1 + st * t)) * (inv.rInvτ R (1 + st * t) * st) +
          Hu (inv.rInv R (1 + st * t)) (inv.uInv R (1 + st * t)) * (inv.uInvτ R (1 + st * t) * st) by ring]
    exact hc

private lemma rect_pullC1_sub {r₀ δ_t cStar R₀ uMax sgn : ℝ} {X Y : ℝ → ℝ → ℝ}
    (inv : PoleChartInv r₀ uMax (1 + δ_t) cStar sgn X Y)
    (hRmax_gt : R₀ < inv.Rmax)
    (H Hr Hu : ℝ → ℝ → ℝ)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hHr : ContinuousOn (fun p : ℝ × ℝ => Hr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hHu : ContinuousOn (fun p : ℝ × ℝ => Hu p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hH_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun x => H x u) (Hr r u) r)
    (hH_du : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => H r y) (Hu r u) u) :
    ∃ gR gt, RectC1 R₀ (-δ_t) 1 (fun R t => H (inv.rInv R (1 - t)) (inv.uInv R (1 - t))) gR gt :=
  rect_c1_congr (rect_pullC1 inv hRmax_gt (-δ_t) 1 (-1)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    H Hr Hu hH hHr hHu hH_dr hH_du)
    (fun R t => by rw [show (1 + (-1 : ℝ) * t : ℝ) = 1 - t by ring])

private lemma rect_pullC1_add {r₀ δ_t cStar R₀ uMax sgn : ℝ} {X Y : ℝ → ℝ → ℝ}
    (inv : PoleChartInv r₀ uMax (1 + δ_t) cStar sgn X Y)
    (hRmax_gt : R₀ < inv.Rmax)
    (H Hr Hu : ℝ → ℝ → ℝ)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hHr : ContinuousOn (fun p : ℝ × ℝ => Hr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hHu : ContinuousOn (fun p : ℝ × ℝ => Hu p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax))
    (hH_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun x => H x u) (Hr r u) r)
    (hH_du : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => H r y) (Hu r u) u) :
    ∃ gR gt, RectC1 R₀ (-1) δ_t (fun R t => H (inv.rInv R (1 + t)) (inv.uInv R (1 + t))) gR gt :=
  rect_c1_congr (rect_pullC1 inv hRmax_gt (-1) δ_t 1
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    H Hr Hu hH hHr hHu hH_dr hH_du)
    (fun R t => by rw [show (1 + (1 : ℝ) * t : ℝ) = 1 + t by ring])

private lemma rect_glueC1 {R₀ δ_t : ℝ} (hR₀_pos : 0 < R₀) (hδ_t_pos : 0 < δ_t)
    (gL gLR gLt gR gRR gRt : ℝ → ℝ → ℝ)
    (hgL : ContinuousOn (fun p : ℝ × ℝ => gL p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) δ_t))
    (hgLR : ContinuousOn (fun p : ℝ × ℝ => gLR p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) δ_t))
    (hgLt : ContinuousOn (fun p : ℝ × ℝ => gLt p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) δ_t))
    (hgL_dR : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) δ_t, HasDerivAt (fun x => gL x t) (gLR R t) R)
    (hgL_dt : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) δ_t, HasDerivAt (fun y => gL R y) (gLt R t) t)
    (hgR : ContinuousOn (fun p : ℝ × ℝ => gR p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-δ_t) 1))
    (hgRR : ContinuousOn (fun p : ℝ × ℝ => gRR p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-δ_t) 1))
    (hgRt : ContinuousOn (fun p : ℝ × ℝ => gRt p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-δ_t) 1))
    (hgR_dR : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-δ_t) 1, HasDerivAt (fun x => gR x t) (gRR R t) R)
    (hgR_dt : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-δ_t) 1, HasDerivAt (fun y => gR R y) (gRt R t) t)
    (hag : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-δ_t) δ_t, gL R t = gR R t) :
    let g (R t : ℝ) := if t ≤ 0 then gL R t else gR R t
    let gR_glued (R t : ℝ) := if t ≤ 0 then gLR R t else gRR R t
    let gt_glued (R t : ℝ) := if t ≤ 0 then gLt R t else gRt R t
    ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => gR_glued p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => gt_glued p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1) ∧
    (∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-1 : ℝ) δ_t, g R t = gL R t) ∧
    (∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-δ_t) 1, g R t = gR R t) ∧
    (∀ R ∈ Icc 0 R₀, gLR R 0 = gRR R 0 ∧ gLt R 0 = gRt R 0) ∧
    (∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x => g x t) (gR_glued R t) R) ∧
    (∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun y => g R y) (gt_glued R t) t) := by
  dsimp only
  have hg_eqL : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-1 : ℝ) δ_t, (if t ≤ 0 then gL R t else gR R t) = gL R t := by
    intro R hR t ht
    split_ifs with h0
    · rfl
    · exact (hag R hR t ⟨by linarith [hδ_t_pos], ht.2⟩).symm
  have hg_eqR : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-δ_t) 1, (if t ≤ 0 then gL R t else gR R t) = gR R t := by
    intro R hR t ht
    split_ifs with h0
    · exact hag R hR t ⟨ht.1, h0.trans hδ_t_pos.le⟩
    · rfl
  have hderiv_agree_oo : ∀ R ∈ Ioo 0 R₀, gLR R 0 = gRR R 0 ∧ gLt R 0 = gRt R 0 := by
    intro R hR
    have h0L : (0 : ℝ) ∈ Ioo (-1 : ℝ) δ_t := ⟨by norm_num, hδ_t_pos⟩
    have h0R : (0 : ℝ) ∈ Ioo (-δ_t) 1 := ⟨neg_lt_zero.mpr hδ_t_pos, zero_lt_one⟩
    have hLR := hgL_dR R hR 0 h0L
    have hRR := hgR_dR R hR 0 h0R
    have hevR : (fun x => gL x 0) =ᶠ[𝓝 R] fun x => gR x 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hR] with x hx
      exact hag x (Ioo_subset_Icc_self hx) 0 ⟨neg_nonpos.mpr hδ_t_pos.le, hδ_t_pos.le⟩
    have hLt := hgL_dt R hR 0 h0L
    have hRt := hgR_dt R hR 0 h0R
    have hevt : (fun y => gL R y) =ᶠ[𝓝 (0 : ℝ)] fun y => gR R y := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.mpr hδ_t_pos, hδ_t_pos⟩ : (0 : ℝ) ∈ Ioo (-δ_t) δ_t)] with y hy
      exact hag R (Ioo_subset_Icc_self hR) y (Ioo_subset_Icc_self hy)
    exact ⟨(hLR.congr_of_eventuallyEq hevR.symm).unique hRR,
           (hLt.congr_of_eventuallyEq hevt.symm).unique hRt⟩
  have hderiv_agree : ∀ R ∈ Icc 0 R₀, gLR R 0 = gRR R 0 ∧ gLt R 0 = gRt R 0 := by
    have hclR : EqOn (fun R => gLR R 0) (fun R => gRR R 0) (Icc 0 R₀) :=
      Set.EqOn.of_subset_closure (fun R hR => (hderiv_agree_oo R hR).1)
        (hgLR.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : ℝ))))
          (fun R hR => ⟨hR, ⟨by norm_num, hδ_t_pos.le⟩⟩))
        (hgRR.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : ℝ))))
          (fun R hR => ⟨hR, ⟨neg_nonpos.mpr hδ_t_pos.le, zero_le_one⟩⟩))
        Ioo_subset_Icc_self (by rw [closure_Ioo hR₀_pos.ne])
    have hclt : EqOn (fun R => gLt R 0) (fun R => gRt R 0) (Icc 0 R₀) :=
      Set.EqOn.of_subset_closure (fun R hR => (hderiv_agree_oo R hR).2)
        (hgLt.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : ℝ))))
          (fun R hR => ⟨hR, ⟨by norm_num, hδ_t_pos.le⟩⟩))
        (hgRt.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : ℝ))))
          (fun R hR => ⟨hR, ⟨neg_nonpos.mpr hδ_t_pos.le, zero_le_one⟩⟩))
        Ioo_subset_Icc_self (by rw [closure_Ioo hR₀_pos.ne])
    exact fun R hR => ⟨hclR hR, hclt hR⟩
  have hunion : Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1 =
      (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 0) ∪ (Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨R, t⟩; simp only [mem_prod, mem_Icc, mem_union]
    constructor
    · rintro ⟨hR, ht1, ht2⟩
      by_cases h0 : t ≤ 0
      · exact Or.inl ⟨hR, ht1, h0⟩
      · exact Or.inr ⟨hR, le_of_not_ge h0, ht2⟩
    · rintro (⟨hR, ht1, ht2⟩ | ⟨hR, ht1, ht2⟩) <;> exact ⟨hR, by linarith, by linarith⟩
  have hcont_glued : ∀ (aL aR : ℝ → ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ => aL p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) δ_t) →
      ContinuousOn (fun p : ℝ × ℝ => aR p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-δ_t) 1) →
      (∀ R ∈ Icc 0 R₀, aL R 0 = aR R 0) →
      ContinuousOn (fun p : ℝ × ℝ => if p.2 ≤ 0 then aL p.1 p.2 else aR p.1 p.2)
        (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1) := by
    intro aL aR haL haR ha0
    rw [hunion]
    refine continuousOn_union_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc) ?_ ?_
    · exact (haL.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hδ_t_pos.le))).congr
        fun p hp => by simp [hp.2.2]
    · exact (haR.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr hδ_t_pos.le)))).congr
        fun p hp => by
          split_ifs with h0
          · have ht0 : p.2 = 0 := le_antisymm h0 hp.2.1
            dsimp only; rw [ht0]; exact ha0 p.1 hp.1
          · rfl
  refine ⟨hcont_glued gL gR hgL hgR (fun R hR => hag R hR 0 ⟨neg_nonpos.mpr hδ_t_pos.le, hδ_t_pos.le⟩),
    hcont_glued gLR gRR hgLR hgRR (fun R hR => (hderiv_agree R hR).1),
    hcont_glued gLt gRt hgLt hgRt (fun R hR => (hderiv_agree R hR).2),
    hg_eqL, hg_eqR, hderiv_agree, ?_, ?_⟩
  · intro R hR t ht
    by_cases h0 : t ≤ 0
    · have htL : t ∈ Ioo (-1 : ℝ) δ_t := ⟨ht.1, h0.trans_lt hδ_t_pos⟩
      have hev : (fun x => if t ≤ 0 then gL x t else gR x t) =ᶠ[𝓝 R] fun x => gL x t :=
        Filter.Eventually.of_forall fun x => by simp [h0]
      simpa [h0] using (hgL_dR R hR t htL).congr_of_eventuallyEq hev
    · push Not at h0
      have htR : t ∈ Ioo (-δ_t) 1 := ⟨(neg_lt_zero.mpr hδ_t_pos).trans h0, ht.2⟩
      have hev : (fun x => if t ≤ 0 then gL x t else gR x t) =ᶠ[𝓝 R] fun x => gR x t :=
        Filter.Eventually.of_forall fun x => by simp [not_le.mpr h0]
      simpa [not_le.mpr h0] using (hgR_dR R hR t htR).congr_of_eventuallyEq hev
  · intro R hR t ht
    by_cases h0 : t ≤ 0
    · have htL : t ∈ Ioo (-1 : ℝ) δ_t := ⟨ht.1, h0.trans_lt hδ_t_pos⟩
      have hev : (fun y => if y ≤ 0 then gL R y else gR R y) =ᶠ[𝓝 t] fun y => gL R y := by
        filter_upwards [isOpen_Ioo.mem_nhds htL] with y hy
        exact hg_eqL R (Ioo_subset_Icc_self hR) y (Ioo_subset_Icc_self hy)
      simpa [h0] using (hgL_dt R hR t htL).congr_of_eventuallyEq hev
    · push Not at h0
      have htR : t ∈ Ioo (-δ_t) 1 := ⟨(neg_lt_zero.mpr hδ_t_pos).trans h0, ht.2⟩
      have hev : (fun y => if y ≤ 0 then gL R y else gR R y) =ᶠ[𝓝 t] fun y => gR R y := by
        filter_upwards [isOpen_Ioo.mem_nhds htR] with y hy
        exact hg_eqR R (Ioo_subset_Icc_self hR) y (Ioo_subset_Icc_self hy)
      simpa [not_le.mpr h0] using (hgR_dt R hR t htR).congr_of_eventuallyEq hev

private lemma pole_horizon_semicircle_R (col : NormalizedCollar) (h : col.Harmonic)
    {sR : ℝ} (hsR_pos : 0 < sR) (hsR_lt_L : sR < col.L)
    {XR YR : ℝ → ℝ → ℝ}
    (hXR_eq : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc 0 sR, col.X r s = XR r (s ^ 2))
    (hYR_eq : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc 0 sR, col.Y r s = s * YR r (s ^ 2)) :
    ∀ u ∈ Icc 0 (sR ^ 2), XR 0 u ^ 2 + u * YR 0 u ^ 2 = col.cStar ^ 2 := by
  intro u hu
  set s := Real.sqrt u
  have hs_mem : s ∈ Icc 0 sR := ⟨Real.sqrt_nonneg u, by
    rw [← Real.sqrt_sq hsR_pos.le]; exact Real.sqrt_le_sqrt hu.2⟩
  have hs_sq : s ^ 2 = u := Real.sq_sqrt hu.1
  have hX := hXR_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs_mem
  have hY := hYR_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs_mem
  rw [hs_sq] at hX hY
  have hrad := NormalizedCollar.horizon_semicircle_radius h ⟨hs_mem.1, hs_mem.2.trans hsR_lt_L.le⟩
  rw [hX, hY, mul_pow, hs_sq] at hrad
  exact hrad

private lemma pole_horizon_semicircle_L (col : NormalizedCollar) (h : col.Harmonic)
    {sL : ℝ} (hsL_pos : 0 < sL) (hsL_lt_L : sL < col.L)
    {XL YL : ℝ → ℝ → ℝ}
    (hXL_eq : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc sL col.L, col.X r s = XL r ((col.L - s) ^ 2))
    (hYL_eq : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc sL col.L, col.Y r s = (col.L - s) * YL r ((col.L - s) ^ 2)) :
    ∀ w ∈ Icc 0 ((col.L - sL) ^ 2), XL 0 w ^ 2 + w * YL 0 w ^ 2 = col.cStar ^ 2 := by
  have hLsL_pos : 0 < col.L - sL := sub_pos.mpr hsL_lt_L
  intro w hw
  set s := col.L - Real.sqrt w
  have hrt_le : Real.sqrt w ≤ col.L - sL := by
    rw [← Real.sqrt_sq hLsL_pos.le]; exact Real.sqrt_le_sqrt hw.2
  have hs_mem : s ∈ Icc sL col.L := ⟨by linarith, by linarith [Real.sqrt_nonneg w]⟩
  have hLs_sq : (col.L - s) ^ 2 = w := by dsimp [s]; rw [sub_sub_cancel]; exact Real.sq_sqrt hw.1
  have hX := hXL_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs_mem
  have hY := hYL_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs_mem
  rw [hLs_sq] at hX hY
  have hrad := NormalizedCollar.horizon_semicircle_radius h ⟨hsL_pos.le.trans hs_mem.1, hs_mem.2⟩
  rw [hX, hY, mul_pow, hLs_sq] at hrad
  exact hrad

private lemma build_right_poleChartInv (col : NormalizedCollar) (h : col.Harmonic)
    {sR δ_t : ℝ} (hsR_pos : 0 < sR) (hsR_lt_L : sR < col.L)
    (hδ_t_pos : 0 < δ_t) (hδ_le : δ_t ≤ -col.X 0 sR / (2 * col.cStar))
    (hX0_sR_neg : col.X 0 sR < 0)
    {XR XRr XRu YR YRr YRu : ℝ → ℝ → ℝ}
    (hXR_eq : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc 0 sR, col.X r s = XR r (s ^ 2))
    (hYR_eq : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc 0 sR, col.Y r s = s * YR r (s ^ 2))
    (hXR_cont : ContinuousOn (fun p : ℝ × ℝ => XR p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 (sR ^ 2)))
    (hXRr_cont : ContinuousOn (fun p : ℝ × ℝ => XRr p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 (sR ^ 2)))
    (hXRu_cont : ContinuousOn (fun p : ℝ × ℝ => XRu p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 (sR ^ 2)))
    (hXR_dr : ∀ r ∈ Ioo 0 col.r₀, ∀ u ∈ Icc 0 (sR ^ 2), HasDerivAt (fun x => XR x u) (XRr r u) r)
    (hXR_du : ∀ r ∈ Icc 0 col.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun y => XR r y) (XRu r u) u)
    (hYR_cont : ContinuousOn (fun p : ℝ × ℝ => YR p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 (sR ^ 2)))
    (hYRr_cont : ContinuousOn (fun p : ℝ × ℝ => YRr p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 (sR ^ 2)))
    (hYRu_cont : ContinuousOn (fun p : ℝ × ℝ => YRu p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 (sR ^ 2)))
    (hYR_dr : ∀ r ∈ Ioo 0 col.r₀, ∀ u ∈ Icc 0 (sR ^ 2), HasDerivAt (fun x => YR x u) (YRr r u) r)
    (hYR_du : ∀ r ∈ Icc 0 col.r₀, ∀ u ∈ Ioo 0 (sR ^ 2), HasDerivAt (fun y => YR r y) (YRu r u) u) :
    Nonempty (PoleChartInv col.r₀ (sR ^ 2) (1 + δ_t) col.cStar 1 XR YR) := by
  have hc_pos : 0 < col.cStar := col.cStar_pos
  have huMax_pos : 0 < sR ^ 2 := sq_pos_of_pos hsR_pos
  have hτMax_pos : 0 < 1 + δ_t := by linarith
  have hsemiR : ∀ u ∈ Icc 0 (sR ^ 2), XR 0 u ^ 2 + u * YR 0 u ^ 2 = col.cStar ^ 2 :=
    pole_horizon_semicircle_R col h hsR_pos hsR_lt_L hXR_eq hYR_eq
  have hYR0_pos : ∀ u ∈ Icc 0 (sR ^ 2), 0 < YR 0 u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · have h1 := col.Y_hasDeriv_s 0 ⟨le_rfl, col.r₀_pos.le⟩ 0 ⟨le_rfl, col.L_pos.le⟩
      have h2 : HasDerivWithinAt (fun s => s * YR 0 (s ^ 2)) (YR 0 0) (Icc 0 sR) 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope]
        have hcont_Y0 : ContinuousOn (fun s => YR 0 (s ^ 2)) (Icc 0 sR) :=
          hYR_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk (continuousOn_id.pow 2))
            (fun s hs => ⟨⟨le_rfl, col.r₀_pos.le⟩,
              ⟨sq_nonneg s, by dsimp only [Pi.pow_apply, id_eq]; nlinarith [hs.1, hs.2]⟩⟩)
        have ht := (hcont_Y0 0 ⟨le_rfl, hsR_pos.le⟩).tendsto.mono_left
          (nhdsWithin_mono 0 (sdiff_subset (t := {0})))
        have ht' : Tendsto (fun s => YR 0 (s ^ 2)) (𝓝[Icc 0 sR \ {0}] 0) (𝓝 (YR 0 0)) := by
          simpa using ht
        refine ht'.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs0 : s ≠ 0 := hs.2
        simp [slope_def_field, hs0]
      have h1' : HasDerivWithinAt (fun s => s * YR 0 (s ^ 2)) (col.Ys 0 0) (Icc 0 sR) 0 :=
        (h1.mono (Icc_subset_Icc_right hsR_lt_L.le)).congr
          (fun s hs => (hYR_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs).symm)
          (by simpa using (hYR_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ 0 ⟨le_rfl, hsR_pos.le⟩).symm)
      have hu := uniqueDiffOn_Icc hsR_pos 0 ⟨le_rfl, hsR_pos.le⟩
      have heq : YR 0 0 = col.Ys 0 0 := (h2.derivWithin hu).symm.trans (h1'.derivWithin hu)
      rw [heq]; exact col.Ys_horizon_pos_left
    · set s := Real.sqrt u
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
      have hs_le : s ≤ sR := by
        rw [← Real.sqrt_sq hsR_pos.le]; exact Real.sqrt_le_sqrt hu.2
      have hY := hYR_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s ⟨hs_pos.le, hs_le⟩
      rw [Real.sq_sqrt hu.1] at hY
      have hYpos := col.Y_horizon_pos s ⟨hs_pos, hs_le.trans_lt hsR_lt_L⟩
      rw [hY] at hYpos
      exact (mul_pos_iff_of_pos_left hs_pos).mp hYpos
  have hX0R_sgn : ∀ u ∈ Icc 0 (sR ^ 2), 0 < col.cStar + 1 * XR 0 u := by
    intro u hu
    set s := Real.sqrt u
    have hs_mem : s ∈ Icc 0 sR := ⟨Real.sqrt_nonneg u, by
      rw [← Real.sqrt_sq hsR_pos.le]; exact Real.sqrt_le_sqrt hu.2⟩
    have hX := hXR_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs_mem
    rw [Real.sq_sqrt hu.1] at hX
    rw [one_mul, ← hX]
    have hrad := NormalizedCollar.horizon_semicircle_radius h ⟨hs_mem.1, hs_mem.2.trans hsR_lt_L.le⟩
    rcases eq_or_lt_of_le hs_mem.1 with h0 | hs_pos
    · rw [← h0, col.X_horizon_left]; linarith
    · have hYp := col.Y_horizon_pos s ⟨hs_pos, hs_mem.2.trans_lt hsR_lt_L⟩
      nlinarith [sq_pos_of_pos hYp]
  have hXuR_neg : ∀ u ∈ Icc 0 (sR ^ 2), 1 * XRu 0 u < 0 := by
    have heq_oo : EqOn (fun u => XRu 0 u)
        (fun u => -(col.B 0 (Real.sqrt u) * YR 0 u) / 2) (Ioo 0 (sR ^ 2)) := by
      intro u hu
      set s := Real.sqrt u
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu.1
      have hs_lt : s < sR := by
        rw [← Real.sqrt_sq hsR_pos.le]; exact Real.sqrt_lt_sqrt hu.1.le hu.2
      have hX_s := (NormalizedCollar.horizon_semicircle_ode h
        ⟨hs_pos.le, hs_lt.le.trans hsR_lt_L.le⟩).2.hasDerivAt
          (Icc_mem_nhds hs_pos (hs_lt.trans hsR_lt_L))
      have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * s)) u := Real.hasDerivAt_sqrt hu.1.ne'
      have hcomp := hX_s.comp u hsqrt_d
      have hev : (fun v => col.X 0 (Real.sqrt v)) =ᶠ[𝓝 u] fun v => XR 0 v := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
        have hsv : Real.sqrt v ∈ Icc 0 sR := ⟨Real.sqrt_nonneg v, by
          rw [← Real.sqrt_sq hsR_pos.le]; exact Real.sqrt_le_sqrt hv.2.le⟩
        have hx := hXR_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ (Real.sqrt v) hsv
        rwa [Real.sq_sqrt hv.1.le] at hx
      have h1 := (hXR_du 0 ⟨le_rfl, col.r₀_pos.le⟩ u hu).unique (hcomp.congr_of_eventuallyEq hev.symm)
      have hY := hYR_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s ⟨hs_pos.le, hs_lt.le⟩
      rw [Real.sq_sqrt hu.1.le] at hY
      dsimp only
      rw [h1, hY]; field_simp [hs_pos.ne']; ring
    have hcont_rhs : ContinuousOn (fun u => -(col.B 0 (Real.sqrt u) * YR 0 u) / 2)
        (Icc 0 (sR ^ 2)) := by
      have hB : ContinuousOn (fun u => col.B 0 (Real.sqrt u)) (Icc 0 (sR ^ 2)) :=
        col.B_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk Real.continuous_sqrt.continuousOn)
          (fun u hu => ⟨⟨le_rfl, col.r₀_pos.le⟩, Real.sqrt_nonneg u,
            (by rw [← Real.sqrt_sq hsR_pos.le]; exact Real.sqrt_le_sqrt hu.2 :
              Real.sqrt u ≤ sR).trans hsR_lt_L.le⟩)
      have hY0 : ContinuousOn (fun u => YR 0 u) (Icc 0 (sR ^ 2)) :=
        hYR_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
          (fun u hu => ⟨⟨le_rfl, col.r₀_pos.le⟩, hu⟩)
      exact (hB.mul hY0).neg.div_const 2
    have hcl := Set.EqOn.of_subset_closure heq_oo
      (hXRu_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
        (fun u hu => ⟨⟨le_rfl, col.r₀_pos.le⟩, hu⟩))
      hcont_rhs Ioo_subset_Icc_self (by rw [closure_Ioo huMax_pos.ne])
    intro u hu
    have hcl_u : XRu 0 u = -(col.B 0 (Real.sqrt u) * YR 0 u) / 2 := hcl hu
    rw [one_mul, hcl_u]
    have hBp := col.B_pos 0 ⟨le_rfl, col.r₀_pos.le⟩ (Real.sqrt u) ⟨Real.sqrt_nonneg u,
      (by rw [← Real.sqrt_sq hsR_pos.le]; exact Real.sqrt_le_sqrt hu.2 :
        Real.sqrt u ≤ sR).trans hsR_lt_L.le⟩
    have hYp := hYR0_pos u hu
    nlinarith [mul_pos hBp hYp]
  have hτtopR : 1 + δ_t < 1 - 1 * XR 0 (sR ^ 2) / col.cStar := by
    rw [one_mul, ← hXR_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ sR ⟨hsR_pos.le, le_rfl⟩]
    have h2 : 0 < -col.X 0 sR / (2 * col.cStar) := div_pos (neg_pos.mpr hX0_sR_neg) (by positivity)
    have h3 : -col.X 0 sR / col.cStar = 2 * (-col.X 0 sR / (2 * col.cStar)) := by
      field_simp [hc_pos.ne']
    linarith [neg_div col.cStar (col.X 0 sR)]
  exact build_poleChartInv col.r₀_pos huMax_pos hτMax_pos hc_pos (by norm_num : (1 : ℝ) ^ 2 = 1)
    hXR_cont hXRr_cont hXRu_cont hXR_dr hXR_du
    hYR_cont hYRr_cont hYRu_cont hYR_dr hYR_du
    hsemiR hX0R_sgn hYR0_pos hXuR_neg hτtopR

private lemma build_left_poleChartInv (col : NormalizedCollar) (h : col.Harmonic)
    {sL δ_t : ℝ} (hsL_pos : 0 < sL) (hsL_lt_L : sL < col.L)
    (hδ_t_pos : 0 < δ_t) (hδ_le : δ_t ≤ col.X 0 sL / (2 * col.cStar))
    (hX0_sL_pos : 0 < col.X 0 sL)
    {XL XLr XLw YL YLr YLw : ℝ → ℝ → ℝ}
    (hXL_eq : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc sL col.L, col.X r s = XL r ((col.L - s) ^ 2))
    (hYL_eq : ∀ r ∈ Icc 0 col.r₀, ∀ s ∈ Icc sL col.L, col.Y r s = (col.L - s) * YL r ((col.L - s) ^ 2))
    (hXL_cont : ContinuousOn (fun p : ℝ × ℝ => XL p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 ((col.L - sL) ^ 2)))
    (hXLr_cont : ContinuousOn (fun p : ℝ × ℝ => XLr p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 ((col.L - sL) ^ 2)))
    (hXLw_cont : ContinuousOn (fun p : ℝ × ℝ => XLw p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 ((col.L - sL) ^ 2)))
    (hXL_dr : ∀ r ∈ Ioo 0 col.r₀, ∀ w ∈ Icc 0 ((col.L - sL) ^ 2), HasDerivAt (fun x => XL x w) (XLr r w) r)
    (hXL_dw : ∀ r ∈ Icc 0 col.r₀, ∀ w ∈ Ioo 0 ((col.L - sL) ^ 2), HasDerivAt (fun y => XL r y) (XLw r w) w)
    (hYL_cont : ContinuousOn (fun p : ℝ × ℝ => YL p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 ((col.L - sL) ^ 2)))
    (hYLr_cont : ContinuousOn (fun p : ℝ × ℝ => YLr p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 ((col.L - sL) ^ 2)))
    (hYLw_cont : ContinuousOn (fun p : ℝ × ℝ => YLw p.1 p.2) (Icc 0 col.r₀ ×ˢ Icc 0 ((col.L - sL) ^ 2)))
    (hYL_dr : ∀ r ∈ Ioo 0 col.r₀, ∀ w ∈ Icc 0 ((col.L - sL) ^ 2), HasDerivAt (fun x => YL x w) (YLr r w) r)
    (hYL_dw : ∀ r ∈ Icc 0 col.r₀, ∀ w ∈ Ioo 0 ((col.L - sL) ^ 2), HasDerivAt (fun y => YL r y) (YLw r w) w) :
    Nonempty (PoleChartInv col.r₀ ((col.L - sL) ^ 2) (1 + δ_t) col.cStar (-1) XL YL) := by
  have hc_pos : 0 < col.cStar := col.cStar_pos
  have hLsL_pos : 0 < col.L - sL := sub_pos.mpr hsL_lt_L
  have hwMax_pos : 0 < (col.L - sL) ^ 2 := sq_pos_of_pos hLsL_pos
  have hτMax_pos : 0 < 1 + δ_t := by linarith
  have hsemiL : ∀ w ∈ Icc 0 ((col.L - sL) ^ 2),
      XL 0 w ^ 2 + w * YL 0 w ^ 2 = col.cStar ^ 2 :=
    pole_horizon_semicircle_L col h hsL_pos hsL_lt_L hXL_eq hYL_eq
  have hYL0_pos : ∀ w ∈ Icc 0 ((col.L - sL) ^ 2), 0 < YL 0 w := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
    · have h1 := (NormalizedCollar.horizon_semicircle_ode h ⟨col.L_pos.le, le_rfl⟩).1
      rw [(NormalizedCollar.horizon_semicircle_endpoint h).2] at h1
      have h2 : HasDerivWithinAt (fun s => (col.L - s) * YL 0 ((col.L - s) ^ 2))
          (-YL 0 0) (Icc sL col.L) col.L := by
        rw [hasDerivWithinAt_iff_tendsto_slope]
        have hcont_Y0 : ContinuousOn (fun s => -YL 0 ((col.L - s) ^ 2)) (Icc sL col.L) :=
          (hYL_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk
              (((continuousOn_const (c := col.L)).sub continuousOn_id).pow 2))
            (fun s hs => ⟨⟨le_rfl, col.r₀_pos.le⟩,
              ⟨sq_nonneg _, by dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]; nlinarith [hs.1, hs.2]⟩⟩)).neg
        have ht := (hcont_Y0 col.L ⟨hsL_lt_L.le, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_mono col.L (sdiff_subset (t := {col.L})))
        have ht' : Tendsto (fun s => -YL 0 ((col.L - s) ^ 2))
            (𝓝[Icc sL col.L \ {col.L}] col.L) (𝓝 (-YL 0 0)) := by
          simpa using ht
        refine ht'.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hne : s - col.L ≠ 0 := sub_ne_zero.mpr hs.2
        simp only [slope_def_field, sub_self, zero_mul, sub_zero]
        field_simp [hne]; ring
      have h1' : HasDerivWithinAt (fun s => (col.L - s) * YL 0 ((col.L - s) ^ 2))
          (col.B 0 col.L * -col.cStar) (Icc sL col.L) col.L :=
        (h1.mono (Icc_subset_Icc_left hsL_pos.le)).congr
          (fun s hs => (hYL_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs).symm)
          (by simpa using (hYL_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ col.L ⟨hsL_lt_L.le, le_rfl⟩).symm)
      have hu := uniqueDiffOn_Icc hsL_lt_L col.L ⟨hsL_lt_L.le, le_rfl⟩
      have heq : -YL 0 0 = col.B 0 col.L * -col.cStar :=
        (h2.derivWithin hu).symm.trans (h1'.derivWithin hu)
      have hBp := col.B_pos 0 ⟨le_rfl, col.r₀_pos.le⟩ col.L ⟨col.L_pos.le, le_rfl⟩
      nlinarith [mul_pos hBp hc_pos]
    · set s := col.L - Real.sqrt w
      have hrt_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
      have hrt_le : Real.sqrt w ≤ col.L - sL := by
        rw [← Real.sqrt_sq hLsL_pos.le]; exact Real.sqrt_le_sqrt hw.2
      have hs_mem : s ∈ Icc sL col.L := ⟨by linarith, by linarith⟩
      have hY := hYL_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs_mem
      have hLs : col.L - s = Real.sqrt w := by dsimp [s]; ring
      rw [hLs, Real.sq_sqrt hw.1] at hY
      have hYpos := col.Y_horizon_pos s ⟨hsL_pos.trans_le hs_mem.1, by linarith⟩
      rw [hY] at hYpos
      exact (mul_pos_iff_of_pos_left hrt_pos).mp hYpos
  have hX0L_sgn : ∀ w ∈ Icc 0 ((col.L - sL) ^ 2), 0 < col.cStar + (-1) * XL 0 w := by
    intro w hw
    set s := col.L - Real.sqrt w
    have hrt_le : Real.sqrt w ≤ col.L - sL := by
      rw [← Real.sqrt_sq hLsL_pos.le]; exact Real.sqrt_le_sqrt hw.2
    have hs_mem : s ∈ Icc sL col.L := ⟨by linarith, by linarith [Real.sqrt_nonneg w]⟩
    have hLs_sq : (col.L - s) ^ 2 = w := by dsimp [s]; rw [sub_sub_cancel]; exact Real.sq_sqrt hw.1
    have hX := hXL_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s hs_mem
    rw [hLs_sq] at hX
    rw [neg_one_mul, ← hX]
    have hrad := NormalizedCollar.horizon_semicircle_radius h ⟨hsL_pos.le.trans hs_mem.1, hs_mem.2⟩
    rcases eq_or_lt_of_le hs_mem.2 with hL | hs_lt
    · rw [hL, (NormalizedCollar.horizon_semicircle_endpoint h).2]; linarith
    · have hYp := col.Y_horizon_pos s ⟨hsL_pos.trans_le hs_mem.1, hs_lt⟩
      nlinarith [sq_pos_of_pos hYp]
  have hXwL_neg : ∀ w ∈ Icc 0 ((col.L - sL) ^ 2), (-1) * XLw 0 w < 0 := by
    have heq_oo : EqOn (fun w => XLw 0 w)
        (fun w => (col.B 0 (col.L - Real.sqrt w) * YL 0 w) / 2) (Ioo 0 ((col.L - sL) ^ 2)) := by
      intro w hw
      set s := col.L - Real.sqrt w
      have hrt_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw.1
      have hrt_lt : Real.sqrt w < col.L - sL := by
        rw [← Real.sqrt_sq hLsL_pos.le]; exact Real.sqrt_lt_sqrt hw.1.le hw.2
      have hs_oo : s ∈ Ioo 0 col.L := ⟨by linarith [hsL_pos], by linarith⟩
      have hX_s := (NormalizedCollar.horizon_semicircle_ode h (Ioo_subset_Icc_self hs_oo)).2.hasDerivAt
        (Icc_mem_nhds hs_oo.1 hs_oo.2)
      have hsub_d : HasDerivAt (fun v => col.L - Real.sqrt v) (-(1 / (2 * Real.sqrt w))) w :=
        (Real.hasDerivAt_sqrt hw.1.ne').const_sub col.L
      have hcomp := hX_s.comp w hsub_d
      have hev : (fun v => col.X 0 (col.L - Real.sqrt v)) =ᶠ[𝓝 w] fun v => XL 0 v := by
        filter_upwards [isOpen_Ioo.mem_nhds hw] with v hv
        have hrtv : Real.sqrt v ≤ col.L - sL := by
          rw [← Real.sqrt_sq hLsL_pos.le]; exact Real.sqrt_le_sqrt hv.2.le
        have hx := hXL_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ (col.L - Real.sqrt v)
          ⟨by linarith, by linarith [Real.sqrt_nonneg v]⟩
        simpa [sub_sub_cancel, Real.sq_sqrt hv.1.le] using hx
      have h1 := (hXL_dw 0 ⟨le_rfl, col.r₀_pos.le⟩ w hw).unique (hcomp.congr_of_eventuallyEq hev.symm)
      have hY := hYL_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ s ⟨by linarith, by linarith⟩
      have hLs : col.L - s = Real.sqrt w := by dsimp [s]; ring
      rw [hLs, Real.sq_sqrt hw.1.le] at hY
      dsimp only
      rw [h1, hY]; field_simp [hrt_pos.ne']; ring
    have hcont_rhs : ContinuousOn (fun w => (col.B 0 (col.L - Real.sqrt w) * YL 0 w) / 2)
        (Icc 0 ((col.L - sL) ^ 2)) := by
      have hB : ContinuousOn (fun w => col.B 0 (col.L - Real.sqrt w)) (Icc 0 ((col.L - sL) ^ 2)) :=
        col.B_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk
            ((continuousOn_const (c := col.L)).sub Real.continuous_sqrt.continuousOn))
          (fun w hw => ⟨⟨le_rfl, col.r₀_pos.le⟩,
            by dsimp only [Pi.sub_apply]
               have : Real.sqrt w ≤ col.L - sL := by
                 rw [← Real.sqrt_sq hLsL_pos.le]; exact Real.sqrt_le_sqrt hw.2
               linarith [hsL_pos],
            by dsimp only [Pi.sub_apply]; linarith [Real.sqrt_nonneg w]⟩)
      have hY0 : ContinuousOn (fun w => YL 0 w) (Icc 0 ((col.L - sL) ^ 2)) :=
        hYL_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
          (fun w hw => ⟨⟨le_rfl, col.r₀_pos.le⟩, hw⟩)
      exact (hB.mul hY0).div_const 2
    have hcl := Set.EqOn.of_subset_closure heq_oo
      (hXLw_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
        (fun w hw => ⟨⟨le_rfl, col.r₀_pos.le⟩, hw⟩))
      hcont_rhs Ioo_subset_Icc_self (by rw [closure_Ioo hwMax_pos.ne])
    intro w hw
    have hcl_w : XLw 0 w = (col.B 0 (col.L - Real.sqrt w) * YL 0 w) / 2 := hcl hw
    rw [neg_one_mul, hcl_w]
    have hrt_le : Real.sqrt w ≤ col.L - sL := by
      rw [← Real.sqrt_sq hLsL_pos.le]; exact Real.sqrt_le_sqrt hw.2
    have hBp := col.B_pos 0 ⟨le_rfl, col.r₀_pos.le⟩ (col.L - Real.sqrt w)
      ⟨by linarith [hsL_pos], by linarith [Real.sqrt_nonneg w]⟩
    have hYp := hYL0_pos w hw
    nlinarith [mul_pos hBp hYp]
  have hτtopL : 1 + δ_t < 1 - (-1) * XL 0 ((col.L - sL) ^ 2) / col.cStar := by
    rw [neg_one_mul, neg_div, sub_neg_eq_add, ← hXL_eq 0 ⟨le_rfl, col.r₀_pos.le⟩ sL ⟨le_rfl, hsL_lt_L.le⟩]
    have h2 : 0 < col.X 0 sL / (2 * col.cStar) := div_pos hX0_sL_pos (by positivity)
    have h3 : col.X 0 sL / col.cStar = 2 * (col.X 0 sL / (2 * col.cStar)) := by
      field_simp [hc_pos.ne']
    linarith
  exact build_poleChartInv col.r₀_pos hwMax_pos hτMax_pos hc_pos (by norm_num : (-1 : ℝ) ^ 2 = 1)
    hXL_cont hXLr_cont hXLw_cont hXL_dr hXL_dw
    hYL_cont hYLr_cont hYLw_cont hYL_dr hYL_dw
    hsemiL hX0L_sgn hYL0_pos hXwL_neg hτtopL

private lemma shift_algebra_id {R r u P X X0 X1 Y Y0 Y1 cStar k q2 Γa : ℝ}
    (hc : cStar ≠ 0) (hP : P ≠ 0) (hsum : P + cStar ≠ 0)
    (hReq : r * P = R) (hPsq : P ^ 2 = X ^ 2 + u * Y ^ 2)
    (hsemi : X0 ^ 2 + u * Y0 ^ 2 = cStar ^ 2)
    (hX1 : X - X0 = r * X1) (hY1 : Y - Y0 = r * Y1)
    (hq2 : Γa - k = r * q2) :
    R * (k / cStar) +
      R ^ 2 * (-(((X + X0) * X1 + u * ((Y + Y0) * Y1)) / (P + cStar)) /
        (cStar * (P * P)) * k + q2 / (P * P)) = r * Γa := by
  have hN : r * ((X + X0) * X1 + u * ((Y + Y0) * Y1)) = (P - cStar) * (P + cStar) := by
    linear_combination -(X + X0) * hX1 - u * (Y + Y0) * hY1 - hPsq - hsemi
  rw [← hReq]
  have h1 : (r * P) ^ 2 * (-(((X + X0) * X1 + u * ((Y + Y0) * Y1)) / (P + cStar)) /
      (cStar * (P * P)) * k + q2 / (P * P)) =
      -r * (r * ((X + X0) * X1 + u * ((Y + Y0) * Y1))) * k / (cStar * (P + cStar)) + r ^ 2 * q2 := by
    field_simp [hc, hP, hsum]
  rw [h1, hN]
  have h2 : r * P * (k / cStar) +
      (-r * ((P - cStar) * (P + cStar)) * k / (cStar * (P + cStar)) + r ^ 2 * q2) =
      r * (k + r * q2) := by
    field_simp [hc, hsum]; ring
  rw [h2, ← hq2]; ring

/-- Symmetric matrix conjugation `Pᵀ * !![a, b; b, c] * P` preserves `RectC1` entrywise. -/
private lemma rect_c1_symm_conj {R₀ t0 t1 : ℝ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    {a aR at' b bR bt c cR ct : ℝ → ℝ → ℝ}
    (ha : RectC1 R₀ t0 t1 a aR at')
    (hb : RectC1 R₀ t0 t1 b bR bt)
    (hc : RectC1 R₀ t0 t1 c cR ct) (i j : Fin 2) :
    RectC1 R₀ t0 t1
      (fun R t => (Pᵀ * !![a R t, b R t; b R t, c R t] * P) i j)
      (fun R t => (Pᵀ * !![aR R t, bR R t; bR R t, cR R t] * P) i j)
      (fun R t => (Pᵀ * !![at' R t, bt R t; bt R t, ct R t] * P) i j) := by
  let c00 : ℝ := P 0 i * P 0 j
  let c01 : ℝ := P 0 i * P 1 j + P 1 i * P 0 j
  let c11 : ℝ := P 1 i * P 1 j
  have hlin : ∀ u v w : ℝ,
      (Pᵀ * !![u, v; v, w] * P) i j = c00 * u + c01 * v + c11 * w := fun u v w => by
    dsimp only [c00, c01, c11]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hcomb := rect_c1_add (rect_c1_add (rect_c1_mul (rect_c1_const c00) ha)
    (rect_c1_mul (rect_c1_const c01) hb)) (rect_c1_mul (rect_c1_const c11) hc)
  have hf_eq : (fun R t => c00 * a R t + c01 * b R t + c11 * c R t) =
      (fun R t => (Pᵀ * !![a R t, b R t; b R t, c R t] * P) i j) := by
    funext R t; exact (hlin _ _ _).symm
  have hR_eq : (fun R t => (0 * a R t + c00 * aR R t) + (0 * b R t + c01 * bR R t) +
      (0 * c R t + c11 * cR R t)) =
      (fun R t => (Pᵀ * !![aR R t, bR R t; bR R t, cR R t] * P) i j) := by
    funext R t; rw [hlin]; ring
  have ht_eq : (fun R t => (0 * a R t + c00 * at' R t) + (0 * b R t + c01 * bt R t) +
      (0 * c R t + c11 * ct R t)) =
      (fun R t => (Pᵀ * !![at' R t, bt R t; bt R t, ct R t] * P) i j) := by
    funext R t; rw [hlin]; ring
  simpa only [hf_eq, hR_eq, ht_eq] using hcomb

/-- Overlapping right/left pole-chart inverses with opaque `cStar`, `δ_t`, `R₀`, and overlap agreement. -/
private structure OverlapCharts (reg : CollarPoleRegularity gn hd) where
  cStar : ℝ
  cStar_eq : cStar = (gn.toNormalizedCollar hd).cStar
  cStar_pos : 0 < cStar
  δ_t : ℝ
  δ_t_pos : 0 < δ_t
  δ_t_lt1 : δ_t < 1
  R₀ : ℝ
  R₀_pos : 0 < R₀
  invR : PoleChartInv hd.r₀ (reg.sR ^ 2) (1 + δ_t) cStar 1 reg.XR reg.YR
  invL : PoleChartInv hd.r₀ ((gn.L - reg.sL) ^ 2) (1 + δ_t) cStar (-1) reg.XL reg.YL
  R₀_lt_RmaxR : R₀ < invR.Rmax
  R₀_lt_RmaxL : R₀ < invL.Rmax
  hsemiR : ∀ u ∈ Icc 0 (reg.sR ^ 2), reg.XR 0 u ^ 2 + u * reg.YR 0 u ^ 2 = cStar ^ 2
  hsemiL : ∀ w ∈ Icc 0 ((gn.L - reg.sL) ^ 2), reg.XL 0 w ^ 2 + w * reg.YL 0 w ^ 2 = cStar ^ 2
  hoverlap : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-δ_t) δ_t,
    invL.rInv R (1 + t) = invR.rInv R (1 - t) ∧
    gn.L - Real.sqrt (invL.uInv R (1 + t)) = Real.sqrt (invR.uInv R (1 - t))

namespace OverlapCharts

private def uR {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  oc.invR.uInv R (1 - t)
private def rR {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  oc.invR.rInv R (1 - t)
private def sR_of {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  Real.sqrt (oc.uR R t)
private def wL {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  oc.invL.uInv R (1 + t)
private def rL {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  oc.invL.rInv R (1 + t)
private def sL_of {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  gn.L - Real.sqrt (oc.wL R t)
private def XR_t {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  reg.XR (oc.rR R t) (oc.uR R t)
private def YR_t {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  reg.YR (oc.rR R t) (oc.uR R t)
private def PR_t {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  Real.sqrt (oc.XR_t R t ^ 2 + oc.uR R t * oc.YR_t R t ^ 2)
private def XL_t {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  reg.XL (oc.rL R t) (oc.wL R t)
private def YL_t {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  reg.YL (oc.rL R t) (oc.wL R t)
private def PL_t {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) (R t : ℝ) : ℝ :=
  Real.sqrt (oc.XL_t R t ^ 2 + oc.wL R t * oc.YL_t R t ^ 2)

private lemma hsR_pos {reg : CollarPoleRegularity gn hd} (_oc : OverlapCharts reg) : 0 < reg.sR :=
  reg.sL_pos.trans reg.sL_lt_sR
private lemma hLsL_pos {reg : CollarPoleRegularity gn hd} (_oc : OverlapCharts reg) :
    0 < gn.L - reg.sL := sub_pos.mpr (reg.sL_lt_sR.trans reg.sR_lt_L)
private lemma hmapR_sub {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ t ∈ Icc (-oc.δ_t) 1, 1 - t ∈ Icc 0 (1 + oc.δ_t) := fun t ht =>
  ⟨by linarith [ht.2], by linarith [ht.1]⟩
private lemma hooR_sub {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ t ∈ Ioo (-oc.δ_t) 1, 1 - t ∈ Ioo 0 (1 + oc.δ_t) := fun t ht =>
  ⟨by linarith [ht.2], by linarith [ht.1]⟩
private lemma hmapL_add {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ t ∈ Icc (-1 : ℝ) oc.δ_t, 1 + t ∈ Icc 0 (1 + oc.δ_t) := fun t ht =>
  ⟨by linarith [ht.1], by linarith [ht.2]⟩
private lemma hooL_add {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ t ∈ Ioo (-1 : ℝ) oc.δ_t, 1 + t ∈ Ioo 0 (1 + oc.δ_t) := fun t ht =>
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma hPR_pos {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1, 0 < oc.PR_t R t := fun R hR t ht =>
  oc.invR.P_pos _ (oc.invR.rInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) (oc.hmapR_sub t ht))
    _ (oc.invR.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) (oc.hmapR_sub t ht))

private lemma hPL_pos {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t, 0 < oc.PL_t R t := fun R hR t ht =>
  oc.invL.P_pos _ (oc.invL.rInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) (oc.hmapL_add t ht))
    _ (oc.invL.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) (oc.hmapL_add t ht))

private lemma hPR_sgn_pos {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1, 0 < oc.PR_t R t + oc.XR_t R t :=
  fun R hR t ht => by
    simpa [one_mul, PR_t, XR_t, YR_t, rR, uR] using
      oc.invR.P_sgn_pos _ (oc.invR.rInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) (oc.hmapR_sub t ht))
        _ (oc.invR.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) (oc.hmapR_sub t ht))

private lemma hPL_sgn_pos {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t, 0 < oc.PL_t R t - oc.XL_t R t :=
  fun R hR t ht => by
    have h1 := oc.invL.P_sgn_pos _
      (oc.invL.rInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) (oc.hmapL_add t ht))
      _ (oc.invL.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) (oc.hmapL_add t ht))
    dsimp only [PL_t, XL_t, YL_t, rL, wL]; linarith

private lemma hYR_t_pos {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1, 0 < oc.YR_t R t := fun R hR t ht =>
  oc.invR.Y_pos _ (oc.invR.rInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) (oc.hmapR_sub t ht))
    _ (oc.invR.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) (oc.hmapR_sub t ht))

private lemma hYL_t_pos {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t, 0 < oc.YL_t R t := fun R hR t ht =>
  oc.invL.Y_pos _ (oc.invL.rInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) (oc.hmapL_add t ht))
    _ (oc.invL.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) (oc.hmapL_add t ht))

private lemma hoverlap_rs {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg)
    {R t : ℝ} (hR : R ∈ Icc 0 oc.R₀) (ht : t ∈ Icc (-oc.δ_t) oc.δ_t) :
    oc.rL R t = oc.rR R t ∧ oc.sL_of R t = oc.sR_of R t :=
  oc.hoverlap R hR t ht

private lemma hP_overlap {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) oc.δ_t, oc.PL_t R t = oc.PR_t R t := by
  intro R hR t ht
  obtain ⟨hreq, hseq⟩ := oc.hoverlap_rs hR ht
  have h1mt : 1 - t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapR_sub t ⟨ht.1, ht.2.trans oc.δ_t_lt1.le⟩
  have h1pt : 1 + t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapL_add t ⟨by linarith [oc.δ_t_lt1, ht.1], ht.2⟩
  have hrR_r0 : oc.rR R t ∈ Icc 0 hd.r₀ :=
    ⟨(oc.invR.rInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) h1mt).1,
     (oc.invR.rInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) h1mt).2.trans oc.invR.r₁_le⟩
  have hs_mem_R : oc.sR_of R t ∈ Icc 0 reg.sR :=
    ⟨Real.sqrt_nonneg _, by
      rw [← Real.sqrt_sq oc.hsR_pos.le]
      exact Real.sqrt_le_sqrt (oc.invR.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) h1mt).2⟩
  have hs_mem_L : oc.sL_of R t ∈ Icc reg.sL gn.L :=
    ⟨by
      have hle : Real.sqrt (oc.wL R t) ≤ gn.L - reg.sL := by
        rw [← Real.sqrt_sq oc.hLsL_pos.le]
        exact Real.sqrt_le_sqrt (oc.invL.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) h1pt).2
      dsimp [sL_of]; linarith,
     by dsimp [sL_of]; linarith [Real.sqrt_nonneg (oc.wL R t)]⟩
  have hu_sq : oc.sR_of R t ^ 2 = oc.uR R t :=
    Real.sq_sqrt (oc.invR.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) h1mt).1
  have hw_sq : (gn.L - oc.sL_of R t) ^ 2 = oc.wL R t := by
    dsimp [sL_of]; rw [sub_sub_cancel]
    exact Real.sq_sqrt (oc.invL.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) h1pt).1
  have hX : oc.XL_t R t = oc.XR_t R t := by
    dsimp only [XL_t, XR_t]
    rw [hreq, ← hw_sq, ← reg.XL_eq _ hrR_r0 _ hs_mem_L, hseq, reg.XR_eq _ hrR_r0 _ hs_mem_R, hu_sq]
  have hY2 : oc.wL R t * oc.YL_t R t ^ 2 = oc.uR R t * oc.YR_t R t ^ 2 := by
    have h3 : (gn.L - oc.sL_of R t) * reg.YL (oc.rR R t) (oc.wL R t) =
        oc.sR_of R t * reg.YR (oc.rR R t) (oc.uR R t) := by
      rw [← hw_sq, ← hu_sq, ← reg.YL_eq _ hrR_r0 _ hs_mem_L, ← reg.YR_eq _ hrR_r0 _ hs_mem_R, hseq]
    have h4 := congrArg (· ^ 2) h3
    rw [mul_pow, mul_pow, hw_sq, hu_sq] at h4
    simpa [YL_t, YR_t, hreq] using h4
  dsimp only [PL_t, PR_t]; rw [hX, hY2]

end OverlapCharts

/-- Construct `OverlapCharts` by instantiating the two pole inverses and shrinking `R₀` into the overlap. -/
private theorem build_overlapCharts (reg : CollarPoleRegularity gn hd) :
    Nonempty (OverlapCharts reg) := by
  let col := gn.toNormalizedCollar hd
  let h : col.Harmonic := gn.toNormalizedCollar_harmonic hd
  have hc_pos : 0 < col.cStar := col.cStar_pos
  have hsR_pos : 0 < reg.sR := reg.sL_pos.trans reg.sL_lt_sR
  have hLsL_pos : 0 < gn.L - reg.sL := sub_pos.mpr (reg.sL_lt_sR.trans reg.sR_lt_L)
  set δ_t := min (1 / 2 : ℝ)
    (min (-col.X 0 reg.sR / (2 * col.cStar)) (col.X 0 reg.sL / (2 * col.cStar)))
  have hδ_t_pos : 0 < δ_t :=
    lt_min (by norm_num) (lt_min (div_pos (neg_pos.mpr reg.X0_sR_neg) (by positivity))
      (div_pos reg.X0_sL_pos (by positivity)))
  have hδ_t_lt1 : δ_t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hτMax_pos : 0 < 1 + δ_t := by linarith
  obtain ⟨invR⟩ := build_right_poleChartInv col h hsR_pos reg.sR_lt_L hδ_t_pos
    ((min_le_right _ _).trans (min_le_left _ _)) reg.X0_sR_neg
    reg.XR_eq reg.YR_eq reg.XR_cont reg.XRr_cont reg.XRu_cont reg.XR_dr reg.XR_du
    reg.YR_cont reg.YRr_cont reg.YRu_cont reg.YR_dr reg.YR_du
  obtain ⟨invL⟩ := build_left_poleChartInv col h reg.sL_pos (reg.sL_lt_sR.trans reg.sR_lt_L) hδ_t_pos
    ((min_le_right _ _).trans (min_le_right _ _)) reg.X0_sL_pos
    reg.XL_eq reg.YL_eq reg.XL_cont reg.XLr_cont reg.XLw_cont reg.XL_dr reg.XL_dw
    reg.YL_cont reg.YLr_cont reg.YLw_cont reg.YL_dr reg.YL_dw
  have huLow_oo : reg.sL ^ 2 ∈ Ioo 0 (reg.sR ^ 2) :=
    ⟨sq_pos_of_pos reg.sL_pos, by nlinarith [reg.sL_pos, reg.sL_lt_sR]⟩
  have hwLow_oo : (gn.L - reg.sR) ^ 2 ∈ Ioo 0 ((gn.L - reg.sL) ^ 2) :=
    ⟨sq_pos_of_pos (sub_pos.mpr reg.sR_lt_L), by nlinarith [reg.sL_lt_sR, reg.sR_lt_L]⟩
  have hτLow_oo : 1 - δ_t ∈ Ioo 0 (1 + δ_t) := ⟨by linarith, by linarith⟩
  have hlowR_lt : 1 - 1 * reg.XR 0 (reg.sL ^ 2) / col.cStar < 1 - δ_t := by
    rw [one_mul, ← reg.XR_eq 0 ⟨le_rfl, hd.r₀_pos.le⟩ reg.sL ⟨reg.sL_pos.le, reg.sL_lt_sR.le⟩]
    have h1 : δ_t ≤ col.X 0 reg.sL / (2 * col.cStar) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < col.X 0 reg.sL / (2 * col.cStar) := div_pos reg.X0_sL_pos (by positivity)
    have h3 : col.X 0 reg.sL / col.cStar = 2 * (col.X 0 reg.sL / (2 * col.cStar)) := by
      field_simp [hc_pos.ne']
    linarith
  have hlowL_lt : 1 - (-1) * reg.XL 0 ((gn.L - reg.sR) ^ 2) / col.cStar < 1 - δ_t := by
    rw [neg_one_mul, neg_div, sub_neg_eq_add,
      ← reg.XL_eq 0 ⟨le_rfl, hd.r₀_pos.le⟩ reg.sR ⟨reg.sL_lt_sR.le, reg.sR_lt_L.le⟩]
    have h1 : δ_t ≤ -col.X 0 reg.sR / (2 * col.cStar) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 0 < -col.X 0 reg.sR / (2 * col.cStar) := div_pos (neg_pos.mpr reg.X0_sR_neg) (by positivity)
    have h3 : -col.X 0 reg.sR / col.cStar = 2 * (-col.X 0 reg.sR / (2 * col.cStar)) := by
      field_simp [hc_pos.ne']
    linarith [neg_div col.cStar (col.X 0 reg.sR)]
  obtain ⟨R_ovR, hR_ovR, _⟩ := invR.uInv_gt (reg.sL ^ 2) huLow_oo (1 - δ_t) hτLow_oo hlowR_lt
  obtain ⟨R_ovL, hR_ovL, hwL_gt⟩ := invL.uInv_gt ((gn.L - reg.sR) ^ 2) hwLow_oo (1 - δ_t) hτLow_oo hlowL_lt
  have hr_small_R : ∃ R' ∈ Ioc 0 invR.Rmax, ∀ R ∈ Icc 0 R', ∀ τ ∈ Icc 0 (1 + δ_t), invR.rInv R τ < invL.r₁ := by
    have hsub_c : ContinuousOn (fun p : ℝ × ℝ => invL.r₁ - invR.rInv p.1 p.2)
        (Icc 0 invR.Rmax ×ˢ Icc 0 (1 + δ_t)) :=
      (continuousOn_const (c := invL.r₁)).sub invR.rInv_cont
    obtain ⟨R', hR', hpos⟩ := exists_pos_strip_of_edge_pos
      (g := fun R τ => invL.r₁ - invR.rInv R τ) invR.Rmax_pos hτMax_pos.le hsub_c
      (fun τ hτ => by
        have hReq := invR.R_eq 0 ⟨le_rfl, invR.Rmax_pos.le⟩ τ hτ
        have hPp := invR.P_pos _ (invR.rInv_mem 0 ⟨le_rfl, invR.Rmax_pos.le⟩ τ hτ)
          _ (invR.uInv_mem 0 ⟨le_rfl, invR.Rmax_pos.le⟩ τ hτ)
        have hr0 : invR.rInv 0 τ = 0 := (mul_eq_zero.mp hReq).resolve_right hPp.ne'
        rw [hr0, sub_zero]; exact invL.r₁_pos)
    exact ⟨R', hR', fun R hR τ hτ => sub_pos.mp (hpos R hR τ hτ)⟩
  have hr_small_L : ∃ R' ∈ Ioc 0 invL.Rmax, ∀ R ∈ Icc 0 R', ∀ τ ∈ Icc 0 (1 + δ_t), invL.rInv R τ < invR.r₁ := by
    have hsub_c : ContinuousOn (fun p : ℝ × ℝ => invR.r₁ - invL.rInv p.1 p.2)
        (Icc 0 invL.Rmax ×ˢ Icc 0 (1 + δ_t)) :=
      (continuousOn_const (c := invR.r₁)).sub invL.rInv_cont
    obtain ⟨R', hR', hpos⟩ := exists_pos_strip_of_edge_pos
      (g := fun R τ => invR.r₁ - invL.rInv R τ) invL.Rmax_pos hτMax_pos.le hsub_c
      (fun τ hτ => by
        have hReq := invL.R_eq 0 ⟨le_rfl, invL.Rmax_pos.le⟩ τ hτ
        have hPp := invL.P_pos _ (invL.rInv_mem 0 ⟨le_rfl, invL.Rmax_pos.le⟩ τ hτ)
          _ (invL.uInv_mem 0 ⟨le_rfl, invL.Rmax_pos.le⟩ τ hτ)
        have hr0 : invL.rInv 0 τ = 0 := (mul_eq_zero.mp hReq).resolve_right hPp.ne'
        rw [hr0, sub_zero]; exact invR.r₁_pos)
    exact ⟨R', hR', fun R hR τ hτ => sub_pos.mp (hpos R hR τ hτ)⟩
  obtain ⟨R_sr, hR_sr, _⟩ := hr_small_R
  obtain ⟨R_sl, hR_sl, hrL_lt_rR⟩ := hr_small_L
  set R₀ := min (min (R_ovR / 2) (R_ovL / 2)) (min (R_sr / 2) (R_sl / 2))
  have hR₀_pos : 0 < R₀ :=
    lt_min (lt_min (half_pos hR_ovR.1) (half_pos hR_ovL.1))
      (lt_min (half_pos hR_sr.1) (half_pos hR_sl.1))
  have hR₀_le_ovL : R₀ ≤ R_ovL := ((min_le_left _ _).trans (min_le_right _ _)).trans (half_lt_self hR_ovL.1).le
  have hR₀_le_sl : R₀ ≤ R_sl := ((min_le_right _ _).trans (min_le_right _ _)).trans (half_lt_self hR_sl.1).le
  have hR₀_lt_RmaxR : R₀ < invR.Rmax :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt ((half_lt_self hR_ovR.1).trans_le hR_ovR.2)
  have hR₀_lt_RmaxL : R₀ < invL.Rmax :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt ((half_lt_self hR_ovL.1).trans_le hR_ovL.2)
  have hoverlap : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-δ_t) δ_t,
      invL.rInv R (1 + t) = invR.rInv R (1 - t) ∧
      gn.L - Real.sqrt (invL.uInv R (1 + t)) = Real.sqrt (invR.uInv R (1 - t)) := by
    intro R hR t ht
    let w := invL.uInv R (1 + t)
    let r := invL.rInv R (1 + t)
    let s := gn.L - Real.sqrt w
    have h1mt : 1 - t ∈ Icc (1 - δ_t) (1 + δ_t) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1pt : 1 + t ∈ Icc (1 - δ_t) (1 + δ_t) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1mt_full : 1 - t ∈ Icc 0 (1 + δ_t) := ⟨by linarith [ht.2, hδ_t_lt1], h1mt.2⟩
    have h1pt_full : 1 + t ∈ Icc 0 (1 + δ_t) := ⟨by linarith [ht.1, hδ_t_lt1], h1pt.2⟩
    have hR_mR : R ∈ Icc 0 invR.Rmax := ⟨hR.1, hR.2.trans hR₀_lt_RmaxR.le⟩
    have hR_mL : R ∈ Icc 0 invL.Rmax := ⟨hR.1, hR.2.trans hR₀_lt_RmaxL.le⟩
    have hw_gt : (gn.L - reg.sR) ^ 2 < w := hwL_gt R ⟨hR.1, hR.2.trans hR₀_le_ovL⟩ (1 + t) h1pt
    have hw_le : w ≤ (gn.L - reg.sL) ^ 2 := (invL.uInv_mem R hR_mL (1 + t) h1pt_full).2
    have hrt_gt : gn.L - reg.sR < Real.sqrt w := by
      rw [← Real.sqrt_sq (sub_pos.mpr reg.sR_lt_L).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hw_gt
    have hrt_le : Real.sqrt w ≤ gn.L - reg.sL := by
      rw [← Real.sqrt_sq hLsL_pos.le]; exact Real.sqrt_le_sqrt hw_le
    have hs_mem_ov : s ∈ Icc reg.sL reg.sR := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hs_mem_R : s ∈ Icc 0 reg.sR := ⟨reg.sL_pos.le.trans hs_mem_ov.1, hs_mem_ov.2⟩
    have hs_mem_L : s ∈ Icc reg.sL gn.L := ⟨hs_mem_ov.1, hs_mem_ov.2.trans reg.sR_lt_L.le⟩
    have hr_mem_rR : r ∈ Icc 0 invR.r₁ :=
      ⟨(invL.rInv_mem R hR_mL (1 + t) h1pt_full).1,
       (hrL_lt_rR R ⟨hR.1, hR.2.trans hR₀_le_sl⟩ (1 + t) h1pt_full).le⟩
    have hr_r0 : r ∈ Icc 0 hd.r₀ := ⟨hr_mem_rR.1, hr_mem_rR.2.trans invR.r₁_le⟩
    have hu2_mem : s ^ 2 ∈ Icc 0 (reg.sR ^ 2) :=
      ⟨sq_nonneg _, by nlinarith [hs_mem_R.1, hs_mem_R.2]⟩
    have hLs_sq : (gn.L - s) ^ 2 = w := by
      dsimp [s]; rw [sub_sub_cancel]; exact Real.sq_sqrt (invL.uInv_mem R hR_mL (1 + t) h1pt_full).1
    have hX_eq : reg.XR r (s ^ 2) = reg.XL r w := by
      rw [← reg.XR_eq _ hr_r0 _ hs_mem_R, reg.XL_eq _ hr_r0 _ hs_mem_L, hLs_sq]
    have hY_sq_eq : s ^ 2 * reg.YR r (s ^ 2) ^ 2 = w * reg.YL r w ^ 2 := by
      have h1 := reg.YR_eq _ hr_r0 _ hs_mem_R
      have h2 := reg.YL_eq _ hr_r0 _ hs_mem_L
      rw [hLs_sq] at h2
      have h3 : s * reg.YR r (s ^ 2) = (gn.L - s) * reg.YL r w := h1.symm.trans h2
      have h4 := congrArg (· ^ 2) h3
      rw [mul_pow, mul_pow, hLs_sq] at h4
      exact h4
    have hR_sol : r * Real.sqrt (reg.XR r (s ^ 2) ^ 2 + s ^ 2 * reg.YR r (s ^ 2) ^ 2) = R := by
      rw [hX_eq, hY_sq_eq]; exact invL.R_eq R hR_mL (1 + t) h1pt_full
    have hτ_sol : 1 - 1 * reg.XR r (s ^ 2) /
        Real.sqrt (reg.XR r (s ^ 2) ^ 2 + s ^ 2 * reg.YR r (s ^ 2) ^ 2) = 1 - t := by
      rw [hX_eq, hY_sq_eq]
      have hLτ := invL.τ_eq R hR_mL (1 + t) h1pt_full
      dsimp only [r, w] at *
      simp only [one_mul, neg_one_mul, neg_div, sub_neg_eq_add] at hLτ ⊢
      linarith
    obtain ⟨hr_eq, hu_eq⟩ := invR.uniq R hR_mR (1 - t) h1mt_full r hr_mem_rR
      (s ^ 2) hu2_mem hR_sol hτ_sol
    exact ⟨hr_eq, by rw [← hu_eq, Real.sqrt_sq hs_mem_R.1]⟩
  exact ⟨{
    cStar := col.cStar
    cStar_eq := rfl
    cStar_pos := hc_pos
    δ_t := δ_t
    δ_t_pos := hδ_t_pos
    δ_t_lt1 := hδ_t_lt1
    R₀ := R₀
    R₀_pos := hR₀_pos
    invR := invR
    invL := invL
    R₀_lt_RmaxR := hR₀_lt_RmaxR
    R₀_lt_RmaxL := hR₀_lt_RmaxL
    hsemiR := pole_horizon_semicircle_R col h hsR_pos reg.sR_lt_L reg.XR_eq reg.YR_eq
    hsemiL := pole_horizon_semicircle_L col h reg.sL_pos (reg.sL_lt_sR.trans reg.sR_lt_L) reg.XL_eq reg.YL_eq
    hoverlap := hoverlap }⟩

/-- Shared opaque `RectC1` bundles for the base coordinate pullbacks `(XR, YR, uR, PR)` and `(XL, YL, wL, PL)`. -/
private structure OverlapChartsC1 {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) where
  XR_dR : ℝ → ℝ → ℝ
  XR_dt : ℝ → ℝ → ℝ
  hXR_c1 : RectC1 oc.R₀ (-oc.δ_t) 1 oc.XR_t XR_dR XR_dt
  YR_dR : ℝ → ℝ → ℝ
  YR_dt : ℝ → ℝ → ℝ
  hYR_c1 : RectC1 oc.R₀ (-oc.δ_t) 1 oc.YR_t YR_dR YR_dt
  uR_dR : ℝ → ℝ → ℝ
  uR_dt : ℝ → ℝ → ℝ
  huR_c1 : RectC1 oc.R₀ (-oc.δ_t) 1 oc.uR uR_dR uR_dt
  PR_dR : ℝ → ℝ → ℝ
  PR_dt : ℝ → ℝ → ℝ
  hPR_c1 : RectC1 oc.R₀ (-oc.δ_t) 1 oc.PR_t PR_dR PR_dt
  XL_dR : ℝ → ℝ → ℝ
  XL_dt : ℝ → ℝ → ℝ
  hXL_c1 : RectC1 oc.R₀ (-1) oc.δ_t oc.XL_t XL_dR XL_dt
  YL_dR : ℝ → ℝ → ℝ
  YL_dt : ℝ → ℝ → ℝ
  hYL_c1 : RectC1 oc.R₀ (-1) oc.δ_t oc.YL_t YL_dR YL_dt
  wL_dR : ℝ → ℝ → ℝ
  wL_dt : ℝ → ℝ → ℝ
  hwL_c1 : RectC1 oc.R₀ (-1) oc.δ_t oc.wL wL_dR wL_dt
  PL_dR : ℝ → ℝ → ℝ
  PL_dt : ℝ → ℝ → ℝ
  hPL_c1 : RectC1 oc.R₀ (-1) oc.δ_t oc.PL_t PL_dR PL_dt

private theorem build_overlapChartsC1 {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) :
    Nonempty (OverlapChartsC1 oc) := by
  obtain ⟨XR_dR, XR_dt, hXR_c1⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    reg.XR reg.XRr reg.XRu reg.XR_cont reg.XRr_cont reg.XRu_cont
    (fun r hr u hu => reg.XR_dr r hr u (Ioo_subset_Icc_self hu))
    (fun r hr u hu => reg.XR_du r (Ioo_subset_Icc_self hr) u hu)
  obtain ⟨YR_dR, YR_dt, hYR_c1⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    reg.YR reg.YRr reg.YRu reg.YR_cont reg.YRr_cont reg.YRu_cont
    (fun r hr u hu => reg.YR_dr r hr u (Ioo_subset_Icc_self hu))
    (fun r hr u hu => reg.YR_du r (Ioo_subset_Icc_self hr) u hu)
  obtain ⟨uR_dR, uR_dt, huR_c1⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    (fun _ u => u) (fun _ _ => 0) (fun _ _ => 1)
    continuousOn_snd continuousOn_const continuousOn_const
    (fun r _ u _ => hasDerivAt_const r u) (fun _ _ u _ => hasDerivAt_id u)
  obtain ⟨PR_dR, PR_dt, hPR_c1⟩ := rect_c1_congr (g := oc.PR_t)
    (rect_c1_sqrt (rect_c1_add (rect_c1_mul hXR_c1 hXR_c1) (rect_c1_mul huR_c1 (rect_c1_mul hYR_c1 hYR_c1)))
      (fun R hR t ht => by
        have hPp := oc.hPR_pos R hR t ht
        have hsq : oc.PR_t R t ^ 2 = oc.XR_t R t ^ 2 + oc.uR R t * oc.YR_t R t ^ 2 :=
          Real.sq_sqrt (by
            have hu_nn : 0 ≤ oc.uR R t :=
              (oc.invR.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) (oc.hmapR_sub t ht)).1
            positivity)
        have heq : oc.XR_t R t * oc.XR_t R t + oc.uR R t * (oc.YR_t R t * oc.YR_t R t) = oc.PR_t R t ^ 2 := by
          rw [hsq]; ring
        exact heq.symm ▸ sq_pos_of_pos hPp))
    (fun R t => by dsimp only [OverlapCharts.PR_t, OverlapCharts.XR_t, OverlapCharts.YR_t, OverlapCharts.rR, OverlapCharts.uR]; congr 1; ring)
  obtain ⟨XL_dR, XL_dt, hXL_c1⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    reg.XL reg.XLr reg.XLw reg.XL_cont reg.XLr_cont reg.XLw_cont
    (fun r hr w hw => reg.XL_dr r hr w (Ioo_subset_Icc_self hw))
    (fun r hr w hw => reg.XL_dw r (Ioo_subset_Icc_self hr) w hw)
  obtain ⟨YL_dR, YL_dt, hYL_c1⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    reg.YL reg.YLr reg.YLw reg.YL_cont reg.YLr_cont reg.YLw_cont
    (fun r hr w hw => reg.YL_dr r hr w (Ioo_subset_Icc_self hw))
    (fun r hr w hw => reg.YL_dw r (Ioo_subset_Icc_self hr) w hw)
  obtain ⟨wL_dR, wL_dt, hwL_c1⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    (fun _ w => w) (fun _ _ => 0) (fun _ _ => 1)
    continuousOn_snd continuousOn_const continuousOn_const
    (fun r _ w _ => hasDerivAt_const r w) (fun _ _ w _ => hasDerivAt_id w)
  obtain ⟨PL_dR, PL_dt, hPL_c1⟩ := rect_c1_congr (g := oc.PL_t)
    (rect_c1_sqrt (rect_c1_add (rect_c1_mul hXL_c1 hXL_c1) (rect_c1_mul hwL_c1 (rect_c1_mul hYL_c1 hYL_c1)))
      (fun R hR t ht => by
        have hPp := oc.hPL_pos R hR t ht
        have hsq : oc.PL_t R t ^ 2 = oc.XL_t R t ^ 2 + oc.wL R t * oc.YL_t R t ^ 2 :=
          Real.sq_sqrt (by
            have hw_nn : 0 ≤ oc.wL R t :=
              (oc.invL.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) (oc.hmapL_add t ht)).1
            positivity)
        have heq : oc.XL_t R t * oc.XL_t R t + oc.wL R t * (oc.YL_t R t * oc.YL_t R t) = oc.PL_t R t ^ 2 := by
          rw [hsq]; ring
        exact heq.symm ▸ sq_pos_of_pos hPp))
    (fun R t => by dsimp only [OverlapCharts.PL_t, OverlapCharts.XL_t, OverlapCharts.YL_t, OverlapCharts.rL, OverlapCharts.wL]; congr 1; ring)
  exact ⟨{
    XR_dR := XR_dR, XR_dt := XR_dt, hXR_c1 := hXR_c1
    YR_dR := YR_dR, YR_dt := YR_dt, hYR_c1 := hYR_c1
    uR_dR := uR_dR, uR_dt := uR_dt, huR_c1 := huR_c1
    PR_dR := PR_dR, PR_dt := PR_dt, hPR_c1 := hPR_c1
    XL_dR := XL_dR, XL_dt := XL_dt, hXL_c1 := hXL_c1
    YL_dR := YL_dR, YL_dt := YL_dt, hYL_c1 := hYL_c1
    wL_dR := wL_dR, wL_dt := wL_dt, hwL_c1 := hwL_c1
    PL_dR := PL_dR, PL_dt := PL_dt, hPL_c1 := hPL_c1 }⟩

/-- Glued global `C¹` lapse coefficient `d(R, t)` on `[0, R₀] × [-1, 1]`. -/
private structure GluedD {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) where
  d : ℝ → ℝ → ℝ
  dR : ℝ → ℝ → ℝ
  dt : ℝ → ℝ → ℝ
  d_cont : ContinuousOn (fun p : ℝ × ℝ => d p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  dR_cont : ContinuousOn (fun p : ℝ × ℝ => dR p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  dt_cont : ContinuousOn (fun p : ℝ × ℝ => dt p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  d_pos : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < d R t
  d_dR : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x => d x t) (dR R t) R
  d_dt : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun y => d R y) (dt R t) t
  d_eqL : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t,
    d R t = reg.DL (oc.rL R t) (oc.wL R t) / (oc.PL_t R t * oc.PL_t R t)
  d_eqR : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1,
    d R t = reg.DR (oc.rR R t) (oc.uR R t) / (oc.PR_t R t * oc.PR_t R t)

private theorem build_gluedD {reg : CollarPoleRegularity gn hd}
    (oc : OverlapCharts reg) (bc : OverlapChartsC1 oc) :
    Nonempty (GluedD oc) := by
  obtain ⟨DR_dR, DR_dt, hDR_p⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    reg.DR reg.DRr reg.DRu reg.DR_cont reg.DRr_cont reg.DRu_cont reg.DR_dr reg.DR_du
  obtain ⟨DL_dR, DL_dt, hDL_p⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    reg.DL reg.DLr reg.DLw reg.DL_cont reg.DLr_cont reg.DLw_cont reg.DL_dr reg.DL_dw
  let dR_ch (R t : ℝ) := reg.DR (oc.rR R t) (oc.uR R t) / (oc.PR_t R t * oc.PR_t R t)
  let dL_ch (R t : ℝ) := reg.DL (oc.rL R t) (oc.wL R t) / (oc.PL_t R t * oc.PL_t R t)
  obtain ⟨dR_dR, dR_dt, hdR_c1⟩ := rect_c1_congr (g := dR_ch)
    (rect_c1_div hDR_p (rect_c1_mul bc.hPR_c1 bc.hPR_c1) (fun R hR t ht =>
      mul_ne_zero (oc.hPR_pos R hR t ht).ne' (oc.hPR_pos R hR t ht).ne'))
    (fun _ _ => rfl)
  obtain ⟨dL_dR, dL_dt, hdL_c1⟩ := rect_c1_congr (g := dL_ch)
    (rect_c1_div hDL_p (rect_c1_mul bc.hPL_c1 bc.hPL_c1) (fun R hR t ht =>
      mul_ne_zero (oc.hPL_pos R hR t ht).ne' (oc.hPL_pos R hR t ht).ne'))
    (fun _ _ => rfl)
  have hd_overlap : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) oc.δ_t, dL_ch R t = dR_ch R t := by
    intro R hR t ht
    obtain ⟨hreq, hseq⟩ := oc.hoverlap_rs hR ht
    have h1mt : 1 - t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapR_sub t ⟨ht.1, ht.2.trans oc.δ_t_lt1.le⟩
    have h1pt : 1 + t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapL_add t ⟨by linarith [oc.δ_t_lt1, ht.1], ht.2⟩
    have hrR_r0 : oc.rR R t ∈ Icc 0 hd.r₀ :=
      ⟨(oc.invR.rInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) h1mt).1,
       (oc.invR.rInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) h1mt).2.trans oc.invR.r₁_le⟩
    have hs_mem_R : oc.sR_of R t ∈ Icc 0 reg.sR :=
      ⟨Real.sqrt_nonneg _, by
        rw [← Real.sqrt_sq oc.hsR_pos.le]
        exact Real.sqrt_le_sqrt (oc.invR.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) h1mt).2⟩
    have hs_mem_L : oc.sL_of R t ∈ Icc reg.sL gn.L :=
      ⟨by
        have hle : Real.sqrt (oc.wL R t) ≤ gn.L - reg.sL := by
          rw [← Real.sqrt_sq oc.hLsL_pos.le]
          exact Real.sqrt_le_sqrt (oc.invL.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) h1pt).2
        dsimp [OverlapCharts.sL_of]; linarith,
       by dsimp [OverlapCharts.sL_of]; linarith [Real.sqrt_nonneg (oc.wL R t)]⟩
    have hu_sq : oc.sR_of R t ^ 2 = oc.uR R t :=
      Real.sq_sqrt (oc.invR.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) h1mt).1
    have hw_sq : (gn.L - oc.sL_of R t) ^ 2 = oc.wL R t := by
      dsimp [OverlapCharts.sL_of]; rw [sub_sub_cancel]
      exact Real.sq_sqrt (oc.invL.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) h1pt).1
    have hD_eq : reg.DL (oc.rL R t) (oc.wL R t) = reg.DR (oc.rR R t) (oc.uR R t) := by
      rw [hreq, ← hw_sq, ← reg.DL_eq _ hrR_r0 _ hs_mem_L, hseq, reg.DR_eq _ hrR_r0 _ hs_mem_R, hu_sq]
    dsimp only [dL_ch, dR_ch]
    rw [hD_eq, oc.hP_overlap R hR t ht]
  have hd_glued := rect_glueC1 oc.R₀_pos oc.δ_t_pos dL_ch dL_dR dL_dt dR_ch dR_dR dR_dt
    hdL_c1.1 hdL_c1.2.1 hdL_c1.2.2.1 hdL_c1.2.2.2.1 hdL_c1.2.2.2.2
    hdR_c1.1 hdR_c1.2.1 hdR_c1.2.2.1 hdR_c1.2.2.2.1 hdR_c1.2.2.2.2 hd_overlap
  let d_glob (R t : ℝ) := if t ≤ 0 then dL_ch R t else dR_ch R t
  have hd_pos : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < d_glob R t := by
    intro R hR t ht
    by_cases h0 : t ≤ 0
    · have htL : t ∈ Icc (-1 : ℝ) oc.δ_t := ⟨ht.1, h0.trans oc.δ_t_pos.le⟩
      have h1pt : 1 + t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapL_add t htL
      have hRm : R ∈ Icc 0 oc.invL.Rmax := ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩
      have hr_r0 : oc.rL R t ∈ Icc 0 hd.r₀ :=
        ⟨(oc.invL.rInv_mem R hRm (1 + t) h1pt).1, (oc.invL.rInv_mem R hRm (1 + t) h1pt).2.trans oc.invL.r₁_le⟩
      have hs_mem : oc.sL_of R t ∈ Icc reg.sL gn.L :=
        ⟨by have hle : Real.sqrt (oc.wL R t) ≤ gn.L - reg.sL := by
              rw [← Real.sqrt_sq oc.hLsL_pos.le]
              exact Real.sqrt_le_sqrt (oc.invL.uInv_mem R hRm (1 + t) h1pt).2
            dsimp [OverlapCharts.sL_of]; linarith,
         by dsimp [OverlapCharts.sL_of]; linarith [Real.sqrt_nonneg (oc.wL R t)]⟩
      have hw_sq : (gn.L - oc.sL_of R t) ^ 2 = oc.wL R t := by
        dsimp [OverlapCharts.sL_of]; rw [sub_sub_cancel]
        exact Real.sq_sqrt (oc.invL.uInv_mem R hRm (1 + t) h1pt).1
      have hd_eq : d_glob R t = dL_ch R t := hd_glued.2.2.2.1 R hR t htL
      rw [hd_eq]; dsimp only [dL_ch]
      rw [← hw_sq, ← reg.DL_eq (oc.rL R t) hr_r0 (oc.sL_of R t) hs_mem]
      have hDp := hd.D_pos (oc.rL R t) hr_r0 (oc.sL_of R t) ⟨reg.sL_pos.le.trans hs_mem.1, hs_mem.2⟩
      have hΓp := gn.Γ_pos (oc.sL_of R t)
      have hPp := oc.hPL_pos R hR t htL
      positivity
    · push Not at h0
      have htR : t ∈ Icc (-oc.δ_t) 1 := ⟨(neg_lt_zero.mpr oc.δ_t_pos).le.trans h0.le, ht.2⟩
      have h1mt : 1 - t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapR_sub t htR
      have hRm : R ∈ Icc 0 oc.invR.Rmax := ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩
      have hr_r0 : oc.rR R t ∈ Icc 0 hd.r₀ :=
        ⟨(oc.invR.rInv_mem R hRm (1 - t) h1mt).1, (oc.invR.rInv_mem R hRm (1 - t) h1mt).2.trans oc.invR.r₁_le⟩
      have hs_mem : oc.sR_of R t ∈ Icc 0 reg.sR :=
        ⟨Real.sqrt_nonneg _, by
          rw [← Real.sqrt_sq oc.hsR_pos.le]
          exact Real.sqrt_le_sqrt (oc.invR.uInv_mem R hRm (1 - t) h1mt).2⟩
      have hu_sq : oc.sR_of R t ^ 2 = oc.uR R t :=
        Real.sq_sqrt (oc.invR.uInv_mem R hRm (1 - t) h1mt).1
      have hd_eq : d_glob R t = dR_ch R t := hd_glued.2.2.2.2.1 R hR t htR
      rw [hd_eq]; dsimp only [dR_ch]
      rw [← hu_sq, ← reg.DR_eq (oc.rR R t) hr_r0 (oc.sR_of R t) hs_mem]
      have hDp := hd.D_pos (oc.rR R t) hr_r0 (oc.sR_of R t) ⟨hs_mem.1, hs_mem.2.trans reg.sR_lt_L.le⟩
      have hΓp := gn.Γ_pos (oc.sR_of R t)
      have hPp := oc.hPR_pos R hR t htR
      positivity
  exact ⟨{
    d := d_glob
    dR := fun R t => if t ≤ 0 then dL_dR R t else dR_dR R t
    dt := fun R t => if t ≤ 0 then dL_dt R t else dR_dt R t
    d_cont := hd_glued.1
    dR_cont := hd_glued.2.1
    dt_cont := hd_glued.2.2.1
    d_pos := hd_pos
    d_dR := hd_glued.2.2.2.2.2.2.1
    d_dt := hd_glued.2.2.2.2.2.2.2
    d_eqL := hd_glued.2.2.2.1
    d_eqR := hd_glued.2.2.2.2.1 }⟩

/-- Opaque `C¹` radial second-order remainder `r₂(R, t)` on each pole chart. -/
private structure ChartR2 {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) where
  r2R : ℝ → ℝ → ℝ
  r2R_dR : ℝ → ℝ → ℝ
  r2R_dt : ℝ → ℝ → ℝ
  hr2R_c1 : RectC1 oc.R₀ (-oc.δ_t) 1 r2R r2R_dR r2R_dt
  r2L : ℝ → ℝ → ℝ
  r2L_dR : ℝ → ℝ → ℝ
  r2L_dt : ℝ → ℝ → ℝ
  hr2L_c1 : RectC1 oc.R₀ (-1) oc.δ_t r2L r2L_dR r2L_dt
  r2R_eq : ∀ R t, r2R R t =
    -(((oc.XR_t R t + reg.XR 0 (oc.uR R t)) * reg.X1R (oc.rR R t) (oc.uR R t) +
        oc.uR R t * ((oc.YR_t R t + reg.YR 0 (oc.uR R t)) * reg.Y1R (oc.rR R t) (oc.uR R t))) /
      (oc.PR_t R t + oc.cStar)) / (oc.cStar * (oc.PR_t R t * oc.PR_t R t))
  r2L_eq : ∀ R t, r2L R t =
    -(((oc.XL_t R t + reg.XL 0 (oc.wL R t)) * reg.X1L (oc.rL R t) (oc.wL R t) +
        oc.wL R t * ((oc.YL_t R t + reg.YL 0 (oc.wL R t)) * reg.Y1L (oc.rL R t) (oc.wL R t))) /
      (oc.PL_t R t + oc.cStar)) / (oc.cStar * (oc.PL_t R t * oc.PL_t R t))

private theorem build_chartR2 {reg : CollarPoleRegularity gn hd}
    (oc : OverlapCharts reg) (bc : OverlapChartsC1 oc) :
    Nonempty (ChartR2 oc) := by
  obtain ⟨X1R_dR, X1R_dt, hX1R_p⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    reg.X1R reg.X1Rr reg.X1Ru reg.X1R_cont reg.X1Rr_cont reg.X1Ru_cont reg.X1R_dr reg.X1R_du
  obtain ⟨Y1R_dR, Y1R_dt, hY1R_p⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    reg.Y1R reg.Y1Rr reg.Y1Ru reg.Y1R_cont reg.Y1Rr_cont reg.Y1Ru_cont reg.Y1R_dr reg.Y1R_du
  obtain ⟨X1L_dR, X1L_dt, hX1L_p⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    reg.X1L reg.X1Lr reg.X1Lw reg.X1L_cont reg.X1Lr_cont reg.X1Lw_cont reg.X1L_dr reg.X1L_dw
  obtain ⟨Y1L_dR, Y1L_dt, hY1L_p⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    reg.Y1L reg.Y1Lr reg.Y1Lw reg.Y1L_cont reg.Y1Lr_cont reg.Y1Lw_cont reg.Y1L_dr reg.Y1L_dw
  obtain ⟨XR0_dR, XR0_dt, hXR0_c1⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    (fun _ u => reg.XR 0 u) (fun _ _ => 0) (fun _ u => reg.XRu 0 u)
    (reg.XR_cont.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨le_rfl, hd.r₀_pos.le⟩, hp.2⟩))
    continuousOn_const
    (reg.XRu_cont.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨le_rfl, hd.r₀_pos.le⟩, hp.2⟩))
    (fun r _ u _ => hasDerivAt_const r _) (fun _ _ u hu => reg.XR_du 0 ⟨le_rfl, hd.r₀_pos.le⟩ u hu)
  obtain ⟨YR0_dR, YR0_dt, hYR0_c1⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    (fun _ u => reg.YR 0 u) (fun _ _ => 0) (fun _ u => reg.YRu 0 u)
    (reg.YR_cont.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨le_rfl, hd.r₀_pos.le⟩, hp.2⟩))
    continuousOn_const
    (reg.YRu_cont.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨le_rfl, hd.r₀_pos.le⟩, hp.2⟩))
    (fun r _ u _ => hasDerivAt_const r _) (fun _ _ u hu => reg.YR_du 0 ⟨le_rfl, hd.r₀_pos.le⟩ u hu)
  obtain ⟨XL0_dR, XL0_dt, hXL0_c1⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    (fun _ w => reg.XL 0 w) (fun _ _ => 0) (fun _ w => reg.XLw 0 w)
    (reg.XL_cont.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨le_rfl, hd.r₀_pos.le⟩, hp.2⟩))
    continuousOn_const
    (reg.XLw_cont.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨le_rfl, hd.r₀_pos.le⟩, hp.2⟩))
    (fun r _ w _ => hasDerivAt_const r _) (fun _ _ w hw => reg.XL_dw 0 ⟨le_rfl, hd.r₀_pos.le⟩ w hw)
  obtain ⟨YL0_dR, YL0_dt, hYL0_c1⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    (fun _ w => reg.YL 0 w) (fun _ _ => 0) (fun _ w => reg.YLw 0 w)
    (reg.YL_cont.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨le_rfl, hd.r₀_pos.le⟩, hp.2⟩))
    continuousOn_const
    (reg.YLw_cont.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨le_rfl, hd.r₀_pos.le⟩, hp.2⟩))
    (fun r _ w _ => hasDerivAt_const r _) (fun _ _ w hw => reg.YL_dw 0 ⟨le_rfl, hd.r₀_pos.le⟩ w hw)
  let P1R_ch (R t : ℝ) :=
    ((oc.XR_t R t + reg.XR 0 (oc.uR R t)) * reg.X1R (oc.rR R t) (oc.uR R t) +
      oc.uR R t * ((oc.YR_t R t + reg.YR 0 (oc.uR R t)) * reg.Y1R (oc.rR R t) (oc.uR R t))) /
      (oc.PR_t R t + oc.cStar)
  let r2R_ch (R t : ℝ) := -P1R_ch R t / (oc.cStar * (oc.PR_t R t * oc.PR_t R t))
  let P1L_ch (R t : ℝ) :=
    ((oc.XL_t R t + reg.XL 0 (oc.wL R t)) * reg.X1L (oc.rL R t) (oc.wL R t) +
      oc.wL R t * ((oc.YL_t R t + reg.YL 0 (oc.wL R t)) * reg.Y1L (oc.rL R t) (oc.wL R t))) /
      (oc.PL_t R t + oc.cStar)
  let r2L_ch (R t : ℝ) := -P1L_ch R t / (oc.cStar * (oc.PL_t R t * oc.PL_t R t))
  obtain ⟨P1R_dR, P1R_dt, hP1R_c1⟩ := rect_c1_congr (g := P1R_ch)
    (rect_c1_div
      (rect_c1_add (rect_c1_mul (rect_c1_add bc.hXR_c1 hXR0_c1) hX1R_p)
        (rect_c1_mul bc.huR_c1 (rect_c1_mul (rect_c1_add bc.hYR_c1 hYR0_c1) hY1R_p)))
      (rect_c1_add bc.hPR_c1 (rect_c1_const oc.cStar))
      (fun R hR t ht => by linarith [oc.hPR_pos R hR t ht, oc.cStar_pos]))
    (fun _ _ => rfl)
  obtain ⟨r2R_dR, r2R_dt, hr2R_c1⟩ := rect_c1_congr (g := r2R_ch)
    (rect_c1_div (rect_c1_neg hP1R_c1)
      (rect_c1_mul (rect_c1_const oc.cStar) (rect_c1_mul bc.hPR_c1 bc.hPR_c1))
      (fun R hR t ht => mul_ne_zero oc.cStar_pos.ne'
        (mul_ne_zero (oc.hPR_pos R hR t ht).ne' (oc.hPR_pos R hR t ht).ne')))
    (fun _ _ => rfl)
  obtain ⟨P1L_dR, P1L_dt, hP1L_c1⟩ := rect_c1_congr (g := P1L_ch)
    (rect_c1_div
      (rect_c1_add (rect_c1_mul (rect_c1_add bc.hXL_c1 hXL0_c1) hX1L_p)
        (rect_c1_mul bc.hwL_c1 (rect_c1_mul (rect_c1_add bc.hYL_c1 hYL0_c1) hY1L_p)))
      (rect_c1_add bc.hPL_c1 (rect_c1_const oc.cStar))
      (fun R hR t ht => by linarith [oc.hPL_pos R hR t ht, oc.cStar_pos]))
    (fun _ _ => rfl)
  obtain ⟨r2L_dR, r2L_dt, hr2L_c1⟩ := rect_c1_congr (g := r2L_ch)
    (rect_c1_div (rect_c1_neg hP1L_c1)
      (rect_c1_mul (rect_c1_const oc.cStar) (rect_c1_mul bc.hPL_c1 bc.hPL_c1))
      (fun R hR t ht => mul_ne_zero oc.cStar_pos.ne'
        (mul_ne_zero (oc.hPL_pos R hR t ht).ne' (oc.hPL_pos R hR t ht).ne')))
    (fun _ _ => rfl)
  exact ⟨{
    r2R := r2R_ch, r2R_dR := r2R_dR, r2R_dt := r2R_dt, hr2R_c1 := hr2R_c1
    r2L := r2L_ch, r2L_dR := r2L_dR, r2L_dt := r2L_dt, hr2L_c1 := hr2L_c1
    r2R_eq := fun _ _ => rfl
    r2L_eq := fun _ _ => rfl }⟩

/-- Glued global `C¹` shift remainder `c(R, t)` on `[0, R₀] × [-1, 1]`. -/
private structure GluedC {reg : CollarPoleRegularity gn hd} (oc : OverlapCharts reg) where
  c : ℝ → ℝ → Fin 2 → ℝ
  cR : ℝ → ℝ → Fin 2 → ℝ
  ct : ℝ → ℝ → Fin 2 → ℝ
  c_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2 i) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  cR_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ => cR p.1 p.2 i) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  ct_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ => ct p.1 p.2 i) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  c_dR : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i, HasDerivAt (fun x => c x t i) (cR R t i) R
  c_dt : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i, HasDerivAt (fun y => c R y i) (ct R t i) t
  shift_L : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t, ∀ i,
    R * (gn.kConst i / oc.cStar) + R ^ 2 * c R t i =
      gn.Γ (oc.sL_of R t) * oc.rL R t * gn.a (gn.Γ (oc.sL_of R t) * oc.rL R t) (oc.sL_of R t) i
  shift_R : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1, ∀ i,
    R * (gn.kConst i / oc.cStar) + R ^ 2 * c R t i =
      gn.Γ (oc.sR_of R t) * oc.rR R t * gn.a (gn.Γ (oc.sR_of R t) * oc.rR R t) (oc.sR_of R t) i

private theorem build_gluedC_coord {reg : CollarPoleRegularity gn hd}
    (oc : OverlapCharts reg) (bc : OverlapChartsC1 oc) (r2 : ChartR2 oc) (i : Fin 2) :
    ∃ c_g cR_g ct_g : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => c_g p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => cR_g p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => ct_g p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x => c_g x t) (cR_g R t) R) ∧
      (∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun y => c_g R y) (ct_g R t) t) ∧
      (∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t,
        R * (gn.kConst i / oc.cStar) + R ^ 2 * c_g R t =
          gn.Γ (oc.sL_of R t) * oc.rL R t * gn.a (gn.Γ (oc.sL_of R t) * oc.rL R t) (oc.sL_of R t) i) ∧
      (∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1,
        R * (gn.kConst i / oc.cStar) + R ^ 2 * c_g R t =
          gn.Γ (oc.sR_of R t) * oc.rR R t * gn.a (gn.Γ (oc.sR_of R t) * oc.rR R t) (oc.sR_of R t) i) := by
  obtain ⟨q2R_dR, q2R_dt, hq2R_p⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    (fun r u => reg.q2R r u i) (fun r u => reg.q2Rr r u i) (fun r u => reg.q2Ru r u i)
    (reg.q2R_cont i) (reg.q2Rr_cont i) (reg.q2Ru_cont i)
    (fun r hr u hu => reg.q2R_dr r hr u hu i) (fun r hr u hu => reg.q2R_du r hr u hu i)
  obtain ⟨q2L_dR, q2L_dt, hq2L_p⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    (fun r w => reg.q2L r w i) (fun r w => reg.q2Lr r w i) (fun r w => reg.q2Lw r w i)
    (reg.q2L_cont i) (reg.q2Lr_cont i) (reg.q2Lw_cont i)
    (fun r hr w hw => reg.q2L_dr r hr w hw i) (fun r hr w hw => reg.q2L_dw r hr w hw i)
  let cR_ch (R t : ℝ) := r2.r2R R t * gn.kConst i + reg.q2R (oc.rR R t) (oc.uR R t) i / (oc.PR_t R t * oc.PR_t R t)
  let cL_ch (R t : ℝ) := r2.r2L R t * gn.kConst i + reg.q2L (oc.rL R t) (oc.wL R t) i / (oc.PL_t R t * oc.PL_t R t)
  obtain ⟨cR_dR, cR_dt, hcR_c1⟩ := rect_c1_congr (g := cR_ch)
    (rect_c1_add (rect_c1_mul r2.hr2R_c1 (rect_c1_const (gn.kConst i)))
      (rect_c1_div hq2R_p (rect_c1_mul bc.hPR_c1 bc.hPR_c1) (fun R hR t ht =>
        mul_ne_zero (oc.hPR_pos R hR t ht).ne' (oc.hPR_pos R hR t ht).ne')))
    (fun _ _ => rfl)
  obtain ⟨cL_dR, cL_dt, hcL_c1⟩ := rect_c1_congr (g := cL_ch)
    (rect_c1_add (rect_c1_mul r2.hr2L_c1 (rect_c1_const (gn.kConst i)))
      (rect_c1_div hq2L_p (rect_c1_mul bc.hPL_c1 bc.hPL_c1) (fun R hR t ht =>
        mul_ne_zero (oc.hPL_pos R hR t ht).ne' (oc.hPL_pos R hR t ht).ne')))
    (fun _ _ => rfl)
  have hshift_R : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1,
      R * (gn.kConst i / oc.cStar) + R ^ 2 * cR_ch R t =
      gn.Γ (oc.sR_of R t) * oc.rR R t * gn.a (gn.Γ (oc.sR_of R t) * oc.rR R t) (oc.sR_of R t) i := by
    intro R hR t ht
    have h1mt : 1 - t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapR_sub t ht
    have hRm : R ∈ Icc 0 oc.invR.Rmax := ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩
    have hr_mem := oc.invR.rInv_mem R hRm (1 - t) h1mt
    have hu_mem := oc.invR.uInv_mem R hRm (1 - t) h1mt
    have hr_r0 : oc.rR R t ∈ Icc 0 hd.r₀ := ⟨hr_mem.1, hr_mem.2.trans oc.invR.r₁_le⟩
    have hs_mem : oc.sR_of R t ∈ Icc 0 reg.sR :=
      ⟨Real.sqrt_nonneg _, by rw [← Real.sqrt_sq oc.hsR_pos.le]; exact Real.sqrt_le_sqrt hu_mem.2⟩
    have hu_sq : oc.sR_of R t ^ 2 = oc.uR R t := Real.sq_sqrt hu_mem.1
    have hReq : oc.rR R t * oc.PR_t R t = R := oc.invR.R_eq R hRm (1 - t) h1mt
    have hPp := oc.hPR_pos R hR t ht
    have hPsq : oc.PR_t R t ^ 2 = oc.XR_t R t ^ 2 + oc.uR R t * oc.YR_t R t ^ 2 :=
      Real.sq_sqrt (by have hu_nn : 0 ≤ oc.uR R t := hu_mem.1; positivity)
    have hsemi := oc.hsemiR (oc.uR R t) hu_mem
    have hX1 := reg.X1R_eq (oc.rR R t) hr_r0 (oc.uR R t) hu_mem
    have hY1 := reg.Y1R_eq (oc.rR R t) hr_r0 (oc.uR R t) hu_mem
    have hq2 := reg.q2R_eq (oc.rR R t) hr_r0 (oc.sR_of R t) hs_mem i
    rw [hu_sq] at hq2
    have hsum_ne : oc.PR_t R t + oc.cStar ≠ 0 := (add_pos hPp oc.cStar_pos).ne'
    have hid := shift_algebra_id oc.cStar_pos.ne' hPp.ne' hsum_ne hReq hPsq hsemi hX1 hY1 hq2
    dsimp only [cR_ch]
    rw [r2.r2R_eq R t, hid]; ring
  have hshift_L : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t,
      R * (gn.kConst i / oc.cStar) + R ^ 2 * cL_ch R t =
      gn.Γ (oc.sL_of R t) * oc.rL R t * gn.a (gn.Γ (oc.sL_of R t) * oc.rL R t) (oc.sL_of R t) i := by
    intro R hR t ht
    have h1pt : 1 + t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapL_add t ht
    have hRm : R ∈ Icc 0 oc.invL.Rmax := ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩
    have hr_mem := oc.invL.rInv_mem R hRm (1 + t) h1pt
    have hw_mem := oc.invL.uInv_mem R hRm (1 + t) h1pt
    have hr_r0 : oc.rL R t ∈ Icc 0 hd.r₀ := ⟨hr_mem.1, hr_mem.2.trans oc.invL.r₁_le⟩
    have hs_mem : oc.sL_of R t ∈ Icc reg.sL gn.L :=
      ⟨by have hle : Real.sqrt (oc.wL R t) ≤ gn.L - reg.sL := by
            rw [← Real.sqrt_sq oc.hLsL_pos.le]; exact Real.sqrt_le_sqrt hw_mem.2
          dsimp [OverlapCharts.sL_of]; linarith,
       by dsimp [OverlapCharts.sL_of]; linarith [Real.sqrt_nonneg (oc.wL R t)]⟩
    have hw_sq : (gn.L - oc.sL_of R t) ^ 2 = oc.wL R t := by
      dsimp [OverlapCharts.sL_of]; rw [sub_sub_cancel]; exact Real.sq_sqrt hw_mem.1
    have hReq : oc.rL R t * oc.PL_t R t = R := oc.invL.R_eq R hRm (1 + t) h1pt
    have hPp := oc.hPL_pos R hR t ht
    have hPsq : oc.PL_t R t ^ 2 = oc.XL_t R t ^ 2 + oc.wL R t * oc.YL_t R t ^ 2 :=
      Real.sq_sqrt (by have hw_nn : 0 ≤ oc.wL R t := hw_mem.1; positivity)
    have hsemi := oc.hsemiL (oc.wL R t) hw_mem
    have hX1 := reg.X1L_eq (oc.rL R t) hr_r0 (oc.wL R t) hw_mem
    have hY1 := reg.Y1L_eq (oc.rL R t) hr_r0 (oc.wL R t) hw_mem
    have hq2 := reg.q2L_eq (oc.rL R t) hr_r0 (oc.sL_of R t) hs_mem i
    rw [hw_sq] at hq2
    have hsum_ne : oc.PL_t R t + oc.cStar ≠ 0 := (add_pos hPp oc.cStar_pos).ne'
    have hid := shift_algebra_id oc.cStar_pos.ne' hPp.ne' hsum_ne hReq hPsq hsemi hX1 hY1 hq2
    dsimp only [cL_ch]
    rw [r2.r2L_eq R t, hid]; ring
  have hc_overlap : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) oc.δ_t, cL_ch R t = cR_ch R t := by
    have hopen : EqOn (fun p : ℝ × ℝ => cL_ch p.1 p.2) (fun p : ℝ × ℝ => cR_ch p.1 p.2)
        (Ioo 0 oc.R₀ ×ˢ Icc (-oc.δ_t) oc.δ_t) := by
      rintro ⟨R, t⟩ ⟨hR, ht⟩
      have h1 := hshift_L R (Ioo_subset_Icc_self hR) t ⟨by linarith [oc.δ_t_lt1, ht.1], ht.2⟩
      have h2 := hshift_R R (Ioo_subset_Icc_self hR) t ⟨ht.1, ht.2.trans oc.δ_t_lt1.le⟩
      obtain ⟨hreq, hseq⟩ := oc.hoverlap_rs (Ioo_subset_Icc_self hR) ht
      rw [hreq, hseq] at h1
      have h3 : R ^ 2 * cL_ch R t = R ^ 2 * cR_ch R t := by linarith
      exact mul_left_cancel₀ (pow_ne_zero 2 hR.1.ne') h3
    have hcl := Set.EqOn.of_subset_closure hopen
      (hcL_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (by linarith [oc.δ_t_lt1]))))
      (hcR_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_lt1.le)))
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
      (by rw [closure_prod_eq, closure_Ioo oc.R₀_pos.ne, closure_Icc])
    exact fun R hR t ht => hcl (x := (R, t)) ⟨hR, ht⟩
  have hgl := rect_glueC1 oc.R₀_pos oc.δ_t_pos cL_ch cL_dR cL_dt cR_ch cR_dR cR_dt
    hcL_c1.1 hcL_c1.2.1 hcL_c1.2.2.1 hcL_c1.2.2.2.1 hcL_c1.2.2.2.2
    hcR_c1.1 hcR_c1.2.1 hcR_c1.2.2.1 hcR_c1.2.2.2.1 hcR_c1.2.2.2.2 hc_overlap
  refine ⟨_, _, _, hgl.1, hgl.2.1, hgl.2.2.1, hgl.2.2.2.2.2.2.1, hgl.2.2.2.2.2.2.2, ?_, ?_⟩
  · intro R hR t ht
    have h : (if t ≤ 0 then cL_ch R t else cR_ch R t) = cL_ch R t := hgl.2.2.2.1 R hR t ht
    rw [h]; exact hshift_L R hR t ht
  · intro R hR t ht
    have h : (if t ≤ 0 then cL_ch R t else cR_ch R t) = cR_ch R t := hgl.2.2.2.2.1 R hR t ht
    rw [h]; exact hshift_R R hR t ht

private theorem build_gluedC {reg : CollarPoleRegularity gn hd}
    (oc : OverlapCharts reg) (bc : OverlapChartsC1 oc) :
    Nonempty (GluedC oc) := by
  obtain ⟨r2⟩ := build_chartR2 oc bc
  have hex := fun i : Fin 2 => build_gluedC_coord oc bc r2 i
  choose c_f cR_f ct_f hspec using hex
  exact ⟨{
    c := fun R t i => c_f i R t
    cR := fun R t i => cR_f i R t
    ct := fun R t i => ct_f i R t
    c_cont := fun i => (hspec i).1
    cR_cont := fun i => (hspec i).2.1
    ct_cont := fun i => (hspec i).2.2.1
    c_dR := fun R hR t ht i => (hspec i).2.2.2.1 R hR t ht
    c_dt := fun R hR t ht i => (hspec i).2.2.2.2.1 R hR t ht
    shift_L := fun R hR t ht i => (hspec i).2.2.2.2.2.1 R hR t ht
    shift_R := fun R hR t ht i => (hspec i).2.2.2.2.2.2 R hR t ht }⟩

/-- Glued global `C¹` axial block `f(R, t)` with `TwoChartAxialBlock` logarithmic derivatives and `area_id`. -/
private structure GluedFBlock {reg : CollarPoleRegularity gn hd}
    (oc : OverlapCharts reg) (gd : GluedD oc) where
  f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  fR : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  ft : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  fLogR : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  fLogt : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  f_symm : ∀ R t, f R t 1 0 = f R t 0 1
  area_id : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) 1, 4 * gd.d R t * (f R t).det = 1 - t ^ 2
  f_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  fR_cont : ContinuousOn (fun p : ℝ × ℝ => fR p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  ft_cont : ContinuousOn (fun p : ℝ × ℝ => ft p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  fLogR_cont : ContinuousOn (fun p : ℝ × ℝ => fLogR p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  fLogt_cont : ContinuousOn (fun p : ℝ × ℝ => fLogt p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1)
  f_dR : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i j : Fin 2,
    HasDerivAt (fun x => f x t i j) (fR R t i j) R
  f_dt : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i j : Fin 2,
    HasDerivAt (fun y => f R y i j) (ft R t i j) t
  fLogR_mul : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, fLogR R t * f R t = R • fR R t
  fLogt_mul : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, fLogt R t * f R t = (1 - t ^ 2) • ft R t
  f_eqL_gn : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t,
    f R t = gn.f (gn.Γ (oc.sL_of R t) * oc.rL R t) (oc.sL_of R t)
  f_eqR_gn : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1,
    f R t = gn.f (gn.Γ (oc.sR_of R t) * oc.rR R t) (oc.sR_of R t)

private theorem build_gluedFBlock {reg : CollarPoleRegularity gn hd}
    (oc : OverlapCharts reg) (bc : OverlapChartsC1 oc) (gd : GluedD oc) :
    Nonempty (GluedFBlock oc gd) := by
  let glueC1 := @rect_glueC1 oc.R₀ oc.δ_t oc.R₀_pos oc.δ_t_pos
  obtain ⟨AR_dR, AR_dt, hAR_p⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    reg.AR reg.ARr reg.ARu reg.AR_cont reg.ARr_cont reg.ARu_cont reg.AR_dr reg.AR_du
  obtain ⟨BR_dR, BR_dt, hBR_p⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    reg.BR reg.BRr reg.BRu reg.BR_cont reg.BRr_cont reg.BRu_cont reg.BR_dr reg.BR_du
  obtain ⟨CRr_f, CRt_f, hCR_c1⟩ := rect_pullC1_sub oc.invR oc.R₀_lt_RmaxR
    reg.CR reg.CRr reg.CRu reg.CR_cont reg.CRr_cont reg.CRu_cont reg.CR_dr reg.CR_du
  obtain ⟨AL_dR, AL_dt, hAL_p⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    reg.AL reg.ALr reg.ALw reg.AL_cont reg.ALr_cont reg.ALw_cont reg.AL_dr reg.AL_dw
  obtain ⟨BL_dR, BL_dt, hBL_p⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    reg.BL reg.BLr reg.BLw reg.BL_cont reg.BLr_cont reg.BLw_cont reg.BL_dr reg.BL_dw
  obtain ⟨CLr_f, CLt_f, hCL_c1⟩ := rect_pullC1_add oc.invL oc.R₀_lt_RmaxL
    reg.CL reg.CLr reg.CLw reg.CL_cont reg.CLr_cont reg.CLw_cont reg.CL_dr reg.CL_dw
  let ψR_t (R t : ℝ) := oc.YR_t R t ^ 2 / (oc.PR_t R t * (oc.PR_t R t + oc.XR_t R t))
  let ψL_t (R t : ℝ) := oc.YL_t R t ^ 2 / (oc.PL_t R t * (oc.PL_t R t - oc.XL_t R t))
  have hψR_pos : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1, 0 < ψR_t R t := fun R hR t ht =>
    div_pos (sq_pos_of_pos (oc.hYR_t_pos R hR t ht)) (mul_pos (oc.hPR_pos R hR t ht) (oc.hPR_sgn_pos R hR t ht))
  have hψL_pos : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t, 0 < ψL_t R t := fun R hR t ht =>
    div_pos (sq_pos_of_pos (oc.hYL_t_pos R hR t ht)) (mul_pos (oc.hPL_pos R hR t ht) (oc.hPL_sgn_pos R hR t ht))
  have huR_eq_div : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1, oc.uR R t = (1 - t) / ψR_t R t := by
    intro R hR t ht
    have hτ := oc.invR.τ_eq R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) (oc.hmapR_sub t ht)
    have hPp := oc.hPR_pos R hR t ht
    have hPs := oc.hPR_sgn_pos R hR t ht
    have hψp := hψR_pos R hR t ht
    have hsq : oc.PR_t R t ^ 2 = oc.XR_t R t ^ 2 + oc.uR R t * oc.YR_t R t ^ 2 :=
      Real.sq_sqrt (by
        have hu_nn : 0 ≤ oc.uR R t :=
          (oc.invR.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩ (1 - t) (oc.hmapR_sub t ht)).1
        positivity)
    have h1mt : 1 - t = 1 - oc.XR_t R t / oc.PR_t R t := by
      simpa [OverlapCharts.XR_t, OverlapCharts.YR_t, OverlapCharts.PR_t,
        OverlapCharts.rR, OverlapCharts.uR] using hτ.symm
    rw [eq_div_iff hψp.ne', h1mt]
    dsimp only [ψR_t]
    field_simp [hPp.ne', hPs.ne']
    nlinarith [hsq]
  have hwL_eq_div : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t, oc.wL R t = (1 + t) / ψL_t R t := by
    intro R hR t ht
    have hτ := oc.invL.τ_eq R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) (oc.hmapL_add t ht)
    have hPp := oc.hPL_pos R hR t ht
    have hPs := oc.hPL_sgn_pos R hR t ht
    have hψp := hψL_pos R hR t ht
    have hsq : oc.PL_t R t ^ 2 = oc.XL_t R t ^ 2 + oc.wL R t * oc.YL_t R t ^ 2 :=
      Real.sq_sqrt (by
        have hw_nn : 0 ≤ oc.wL R t :=
          (oc.invL.uInv_mem R ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩ (1 + t) (oc.hmapL_add t ht)).1
        positivity)
    have h1pt : 1 + t = 1 + oc.XL_t R t / oc.PL_t R t := by
      have : 1 - (-1) * oc.XL_t R t / oc.PL_t R t = 1 + t := hτ
      simp only [neg_one_mul, neg_div, sub_neg_eq_add] at this
      exact this.symm
    rw [eq_div_iff hψp.ne', h1pt]
    dsimp only [ψL_t]
    field_simp [hPp.ne', hPs.ne']
    nlinarith [hsq]
  obtain ⟨ψR_dR, ψR_dt, hψR_c1⟩ := rect_c1_congr (g := ψR_t)
    (rect_c1_div (rect_c1_mul bc.hYR_c1 bc.hYR_c1) (rect_c1_mul bc.hPR_c1 (rect_c1_add bc.hPR_c1 bc.hXR_c1))
      (fun R hR t ht => mul_ne_zero (oc.hPR_pos R hR t ht).ne' (oc.hPR_sgn_pos R hR t ht).ne'))
    (fun R t => by simp only [ψR_t, sq])
  obtain ⟨ψL_dR, ψL_dt, hψL_c1⟩ := rect_c1_congr (g := ψL_t)
    (rect_c1_div (rect_c1_mul bc.hYL_c1 bc.hYL_c1) (rect_c1_mul bc.hPL_c1 (rect_c1_sub bc.hPL_c1 bc.hXL_c1))
      (fun R hR t ht => mul_ne_zero (oc.hPL_pos R hR t ht).ne' (oc.hPL_sgn_pos R hR t ht).ne'))
    (fun R t => by simp only [ψL_t, sq])
  let AR_ch (R t : ℝ) := reg.AR (oc.rR R t) (oc.uR R t) / ψR_t R t
  let BR_ch (R t : ℝ) := reg.BR (oc.rR R t) (oc.uR R t) / ψR_t R t
  let CR_ch (R t : ℝ) := reg.CR (oc.rR R t) (oc.uR R t)
  let AL_ch (R t : ℝ) := reg.AL (oc.rL R t) (oc.wL R t) / ψL_t R t
  let BL_ch (R t : ℝ) := reg.BL (oc.rL R t) (oc.wL R t) / ψL_t R t
  let CL_ch (R t : ℝ) := reg.CL (oc.rL R t) (oc.wL R t)
  obtain ⟨ARr_f, ARt_f, hAR_c1⟩ := rect_c1_congr (g := AR_ch)
    (rect_c1_div hAR_p hψR_c1 (fun R hR t ht => (hψR_pos R hR t ht).ne')) (fun _ _ => rfl)
  obtain ⟨BRr_f, BRt_f, hBR_c1⟩ := rect_c1_congr (g := BR_ch)
    (rect_c1_div hBR_p hψR_c1 (fun R hR t ht => (hψR_pos R hR t ht).ne')) (fun _ _ => rfl)
  obtain ⟨ALr_f, ALt_f, hAL_c1⟩ := rect_c1_congr (g := AL_ch)
    (rect_c1_div hAL_p hψL_c1 (fun R hR t ht => (hψL_pos R hR t ht).ne')) (fun _ _ => rfl)
  obtain ⟨BLr_f, BLt_f, hBL_c1⟩ := rect_c1_congr (g := BL_ch)
    (rect_c1_div hBL_p hψL_c1 (fun R hR t ht => (hψL_pos R hR t ht).ne')) (fun _ _ => rfl)
  let fR_mat (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    reg.PRᵀ * !![(1 - t) * AR_ch R t, (1 - t) * BR_ch R t;
                 (1 - t) * BR_ch R t, CR_ch R t] * reg.PR
  let fL_mat (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    reg.PLᵀ * !![(1 + t) * AL_ch R t, (1 + t) * BL_ch R t;
                 (1 + t) * BL_ch R t, CL_ch R t] * reg.PL
  have hfR_eq_gn : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1,
      fR_mat R t = gn.f (gn.Γ (oc.sR_of R t) * oc.rR R t) (oc.sR_of R t) := by
    intro R hR t ht
    have h1mt : 1 - t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapR_sub t ht
    have hRm : R ∈ Icc 0 oc.invR.Rmax := ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩
    have hr_r0 : oc.rR R t ∈ Icc 0 hd.r₀ :=
      ⟨(oc.invR.rInv_mem R hRm (1 - t) h1mt).1, (oc.invR.rInv_mem R hRm (1 - t) h1mt).2.trans oc.invR.r₁_le⟩
    have hs_mem : oc.sR_of R t ∈ Icc 0 reg.sR :=
      ⟨Real.sqrt_nonneg _, by
        rw [← Real.sqrt_sq oc.hsR_pos.le]
        exact Real.sqrt_le_sqrt (oc.invR.uInv_mem R hRm (1 - t) h1mt).2⟩
    have hu_sq : oc.sR_of R t ^ 2 = oc.uR R t := Real.sq_sqrt (oc.invR.uInv_mem R hRm (1 - t) h1mt).1
    rw [reg.fR_eq (oc.rR R t) hr_r0 (oc.sR_of R t) hs_mem, hu_sq]
    dsimp only [fR_mat, AR_ch, BR_ch, CR_ch]
    have hu_div := huR_eq_div R hR t ht
    have hψne := (hψR_pos R hR t ht).ne'
    have h1 : (1 - t) * (reg.AR (oc.rR R t) (oc.uR R t) / ψR_t R t) =
        oc.uR R t * reg.AR (oc.rR R t) (oc.uR R t) := by rw [hu_div]; field_simp [hψne]
    have h2 : (1 - t) * (reg.BR (oc.rR R t) (oc.uR R t) / ψR_t R t) =
        oc.uR R t * reg.BR (oc.rR R t) (oc.uR R t) := by rw [hu_div]; field_simp [hψne]
    rw [h1, h2]
  have hfL_eq_gn : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t,
      fL_mat R t = gn.f (gn.Γ (oc.sL_of R t) * oc.rL R t) (oc.sL_of R t) := by
    intro R hR t ht
    have h1pt : 1 + t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapL_add t ht
    have hRm : R ∈ Icc 0 oc.invL.Rmax := ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩
    have hr_r0 : oc.rL R t ∈ Icc 0 hd.r₀ :=
      ⟨(oc.invL.rInv_mem R hRm (1 + t) h1pt).1, (oc.invL.rInv_mem R hRm (1 + t) h1pt).2.trans oc.invL.r₁_le⟩
    have hs_mem : oc.sL_of R t ∈ Icc reg.sL gn.L :=
      ⟨by have hle : Real.sqrt (oc.wL R t) ≤ gn.L - reg.sL := by
            rw [← Real.sqrt_sq oc.hLsL_pos.le]
            exact Real.sqrt_le_sqrt (oc.invL.uInv_mem R hRm (1 + t) h1pt).2
          dsimp [OverlapCharts.sL_of]; linarith,
       by dsimp [OverlapCharts.sL_of]; linarith [Real.sqrt_nonneg (oc.wL R t)]⟩
    have hw_sq : (gn.L - oc.sL_of R t) ^ 2 = oc.wL R t := by
      dsimp [OverlapCharts.sL_of]; rw [sub_sub_cancel]
      exact Real.sq_sqrt (oc.invL.uInv_mem R hRm (1 + t) h1pt).1
    rw [reg.fL_eq (oc.rL R t) hr_r0 (oc.sL_of R t) hs_mem, hw_sq]
    dsimp only [fL_mat, AL_ch, BL_ch, CL_ch]
    have hw_div := hwL_eq_div R hR t ht
    have hψne := (hψL_pos R hR t ht).ne'
    have h1 : (1 + t) * (reg.AL (oc.rL R t) (oc.wL R t) / ψL_t R t) =
        oc.wL R t * reg.AL (oc.rL R t) (oc.wL R t) := by rw [hw_div]; field_simp [hψne]
    have h2 : (1 + t) * (reg.BL (oc.rL R t) (oc.wL R t) / ψL_t R t) =
        oc.wL R t * reg.BL (oc.rL R t) (oc.wL R t) := by rw [hw_div]; field_simp [hψne]
    rw [h1, h2]
  have h1mt_c1 : RectC1 oc.R₀ (-oc.δ_t) 1 (fun _ t => 1 - t) (fun _ _ => 0) (fun _ _ => -1) :=
    ⟨continuousOn_const.sub continuousOn_snd, continuousOn_const, continuousOn_const,
     fun R _ t _ => hasDerivAt_const R (1 - t),
     fun _ _ t _ => (hasDerivAt_id' t).const_sub (1 : ℝ)⟩
  have h1pt_c1 : RectC1 oc.R₀ (-1) oc.δ_t (fun _ t => 1 + t) (fun _ _ => 0) (fun _ _ => 1) :=
    ⟨continuousOn_const.add continuousOn_snd, continuousOn_const, continuousOn_const,
     fun R _ t _ => hasDerivAt_const R (1 + t),
     fun _ _ t _ => (hasDerivAt_id' t).const_add (1 : ℝ)⟩
  let fRr_mat (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    reg.PRᵀ * !![(1 - t) * ARr_f R t, (1 - t) * BRr_f R t;
                 (1 - t) * BRr_f R t, CRr_f R t] * reg.PR
  let fRt_mat (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    reg.PRᵀ * !![(1 - t) * ARt_f R t + (-1) * AR_ch R t, (1 - t) * BRt_f R t + (-1) * BR_ch R t;
                 (1 - t) * BRt_f R t + (-1) * BR_ch R t, CRt_f R t] * reg.PR
  let fLr_mat (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    reg.PLᵀ * !![(1 + t) * ALr_f R t, (1 + t) * BLr_f R t;
                 (1 + t) * BLr_f R t, CLr_f R t] * reg.PL
  let fLt_mat (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    reg.PLᵀ * !![(1 + t) * ALt_f R t + 1 * AL_ch R t, (1 + t) * BLt_f R t + 1 * BL_ch R t;
                 (1 + t) * BLt_f R t + 1 * BL_ch R t, CLt_f R t] * reg.PL
  have hmR00 : RectC1 oc.R₀ (-oc.δ_t) 1
      (fun R t => (1 - t) * AR_ch R t)
      (fun R t => (1 - t) * ARr_f R t)
      (fun R t => (1 - t) * ARt_f R t + (-1) * AR_ch R t) := by
    have h1 := rect_c1_mul h1mt_c1 hAR_c1
    have hR_eq : (fun R t => 0 * AR_ch R t + (1 - t) * ARr_f R t) =
        fun R t => (1 - t) * ARr_f R t := by funext R t; ring
    have ht_eq : (fun R t => (-1) * AR_ch R t + (1 - t) * ARt_f R t) =
        fun R t => (1 - t) * ARt_f R t + (-1) * AR_ch R t := by funext R t; ring
    simpa only [hR_eq, ht_eq] using h1
  have hmR01 : RectC1 oc.R₀ (-oc.δ_t) 1
      (fun R t => (1 - t) * BR_ch R t)
      (fun R t => (1 - t) * BRr_f R t)
      (fun R t => (1 - t) * BRt_f R t + (-1) * BR_ch R t) := by
    have h1 := rect_c1_mul h1mt_c1 hBR_c1
    have hR_eq : (fun R t => 0 * BR_ch R t + (1 - t) * BRr_f R t) =
        fun R t => (1 - t) * BRr_f R t := by funext R t; ring
    have ht_eq : (fun R t => (-1) * BR_ch R t + (1 - t) * BRt_f R t) =
        fun R t => (1 - t) * BRt_f R t + (-1) * BR_ch R t := by funext R t; ring
    simpa only [hR_eq, ht_eq] using h1
  have hmL00 : RectC1 oc.R₀ (-1) oc.δ_t
      (fun R t => (1 + t) * AL_ch R t)
      (fun R t => (1 + t) * ALr_f R t)
      (fun R t => (1 + t) * ALt_f R t + 1 * AL_ch R t) := by
    have h1 := rect_c1_mul h1pt_c1 hAL_c1
    have hR_eq : (fun R t => 0 * AL_ch R t + (1 + t) * ALr_f R t) =
        fun R t => (1 + t) * ALr_f R t := by funext R t; ring
    have ht_eq : (fun R t => 1 * AL_ch R t + (1 + t) * ALt_f R t) =
        fun R t => (1 + t) * ALt_f R t + 1 * AL_ch R t := by funext R t; ring
    simpa only [hR_eq, ht_eq] using h1
  have hmL01 : RectC1 oc.R₀ (-1) oc.δ_t
      (fun R t => (1 + t) * BL_ch R t)
      (fun R t => (1 + t) * BLr_f R t)
      (fun R t => (1 + t) * BLt_f R t + 1 * BL_ch R t) := by
    have h1 := rect_c1_mul h1pt_c1 hBL_c1
    have hR_eq : (fun R t => 0 * BL_ch R t + (1 + t) * BLr_f R t) =
        fun R t => (1 + t) * BLr_f R t := by funext R t; ring
    have ht_eq : (fun R t => 1 * BL_ch R t + (1 + t) * BLt_f R t) =
        fun R t => (1 + t) * BLt_f R t + 1 * BL_ch R t := by funext R t; ring
    simpa only [hR_eq, ht_eq] using h1
  have hfR_c1_entry : ∀ i j : Fin 2,
      RectC1 oc.R₀ (-oc.δ_t) 1 (fun R t => fR_mat R t i j)
        (fun R t => fRr_mat R t i j) (fun R t => fRt_mat R t i j) :=
    rect_c1_symm_conj reg.PR hmR00 hmR01 hCR_c1
  have hfL_c1_entry : ∀ i j : Fin 2,
      RectC1 oc.R₀ (-1) oc.δ_t (fun R t => fL_mat R t i j)
        (fun R t => fLr_mat R t i j) (fun R t => fLt_mat R t i j) :=
    rect_c1_symm_conj reg.PL hmL00 hmL01 hCL_c1
  have hf_overlap : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) oc.δ_t, fL_mat R t = fR_mat R t := by
    intro R hR t ht
    rw [hfL_eq_gn R hR t ⟨by linarith [oc.δ_t_lt1, ht.1], ht.2⟩,
      hfR_eq_gn R hR t ⟨ht.1, ht.2.trans oc.δ_t_lt1.le⟩]
    obtain ⟨hreq, hseq⟩ := oc.hoverlap_rs hR ht
    rw [hreq, hseq]
  have hf_glued := fun i j : Fin 2 =>
    glueC1 _ _ _ _ _ _
      (hfL_c1_entry i j).1 (hfL_c1_entry i j).2.1 (hfL_c1_entry i j).2.2.1
      (hfL_c1_entry i j).2.2.2.1 (hfL_c1_entry i j).2.2.2.2
      (hfR_c1_entry i j).1 (hfR_c1_entry i j).2.1 (hfR_c1_entry i j).2.2.1
      (hfR_c1_entry i j).2.2.2.1 (hfR_c1_entry i j).2.2.2.2
      (fun R hR t ht => congrFun (congrFun (hf_overlap R hR t ht) i) j)
  let f_glob (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := if t ≤ 0 then fL_mat R t else fR_mat R t
  let fR_glob (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := if t ≤ 0 then fLr_mat R t else fRr_mat R t
  let ft_glob (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := if t ≤ 0 then fLt_mat R t else fRt_mat R t
  have hf_glob_apply : ∀ R t i j, f_glob R t i j = if t ≤ 0 then fL_mat R t i j else fR_mat R t i j :=
    fun R t i j => by dsimp only [f_glob]; split_ifs <;> rfl
  have hfR_glob_apply : ∀ R t i j, fR_glob R t i j = if t ≤ 0 then fLr_mat R t i j else fRr_mat R t i j :=
    fun R t i j => by dsimp only [fR_glob]; split_ifs <;> rfl
  have hft_glob_apply : ∀ R t i j, ft_glob R t i j = if t ≤ 0 then fLt_mat R t i j else fRt_mat R t i j :=
    fun R t i j => by dsimp only [ft_glob]; split_ifs <;> rfl
  have hf_glob_symm : ∀ R t, f_glob R t 1 0 = f_glob R t 0 1 := fun R t => by
    dsimp only [f_glob]
    split_ifs <;> (simp [fL_mat, fR_mat, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  have hf_glob_cont : ContinuousOn (fun p : ℝ × ℝ => f_glob p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (hf_glued i j).1.congr fun p _ => hf_glob_apply p.1 p.2 i j
  have hfR_glob_cont : ContinuousOn (fun p : ℝ × ℝ => fR_glob p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (hf_glued i j).2.1.congr fun p _ => hfR_glob_apply p.1 p.2 i j
  have hft_glob_cont : ContinuousOn (fun p : ℝ × ℝ => ft_glob p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (hf_glued i j).2.2.1.congr fun p _ => hft_glob_apply p.1 p.2 i j
  have hf_glob_dR : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i j : Fin 2,
      HasDerivAt (fun x => f_glob x t i j) (fR_glob R t i j) R := fun R hR t ht i j => by
    simpa only [hf_glob_apply, hfR_glob_apply] using (hf_glued i j).2.2.2.2.2.2.1 R hR t ht
  have hf_glob_dt : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i j : Fin 2,
      HasDerivAt (fun y => f_glob R y i j) (ft_glob R t i j) t := fun R hR t ht i j => by
    simpa only [hf_glob_apply, hft_glob_apply] using (hf_glued i j).2.2.2.2.2.2.2 R hR t ht
  have hf_eqL : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) oc.δ_t, f_glob R t = fL_mat R t := fun R hR t ht => by
    ext i j; rw [hf_glob_apply]; exact (hf_glued i j).2.2.2.1 R hR t ht
  have hf_eqR : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-oc.δ_t) 1, f_glob R t = fR_mat R t := fun R hR t ht => by
    ext i j; rw [hf_glob_apply]; exact (hf_glued i j).2.2.2.2.1 R hR t ht
  have hfR_eq_left : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) 0, fR_glob R t = fLr_mat R t := fun R _ t ht => by
    simp [fR_glob, ht.2]
  have hft_eq_left : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) 0, ft_glob R t = fLt_mat R t := fun R _ t ht => by
    simp [ft_glob, ht.2]
  have hfR_eq_right : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (0 : ℝ) 1, fR_glob R t = fRr_mat R t := fun R hR t ht => by
    dsimp only [fR_glob]
    split_ifs with h0
    · have ht0 : t = 0 := le_antisymm h0 ht.1
      subst ht0
      ext i j; exact ((hf_glued i j).2.2.2.2.2.1 R hR).1
    · rfl
  have hft_eq_right : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (0 : ℝ) 1, ft_glob R t = fRt_mat R t := fun R hR t ht => by
    dsimp only [ft_glob]
    split_ifs with h0
    · have ht0 : t = 0 := le_antisymm h0 ht.1
      subst ht0
      ext i j; exact ((hf_glued i j).2.2.2.2.2.1 R hR).2
    · rfl
  have harea_id : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) 1, 4 * gd.d R t * (f_glob R t).det = 1 - t ^ 2 := by
    intro R hR t ht
    by_cases h0 : t ≤ 0
    · have htL : t ∈ Icc (-1 : ℝ) oc.δ_t := ⟨ht.1, h0.trans oc.δ_t_pos.le⟩
      have h1pt : 1 + t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapL_add t htL
      have hRm : R ∈ Icc 0 oc.invL.Rmax := ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxL.le⟩
      have hr_r0 : oc.rL R t ∈ Icc 0 hd.r₀ :=
        ⟨(oc.invL.rInv_mem R hRm (1 + t) h1pt).1, (oc.invL.rInv_mem R hRm (1 + t) h1pt).2.trans oc.invL.r₁_le⟩
      have hw_mem := oc.invL.uInv_mem R hRm (1 + t) h1pt
      have hs_mem : oc.sL_of R t ∈ Icc reg.sL gn.L :=
        ⟨by have hle : Real.sqrt (oc.wL R t) ≤ gn.L - reg.sL := by
              rw [← Real.sqrt_sq oc.hLsL_pos.le]; exact Real.sqrt_le_sqrt hw_mem.2
            dsimp [OverlapCharts.sL_of]; linarith,
         by dsimp [OverlapCharts.sL_of]; linarith [Real.sqrt_nonneg (oc.wL R t)]⟩
      have hs_L : oc.sL_of R t ∈ Icc 0 gn.L := ⟨reg.sL_pos.le.trans hs_mem.1, hs_mem.2⟩
      have hw_sq : (gn.L - oc.sL_of R t) ^ 2 = oc.wL R t := by
        dsimp [OverlapCharts.sL_of]; rw [sub_sub_cancel]; exact Real.sq_sqrt hw_mem.1
      have hY_def : (gn.toNormalizedCollar hd).Y (oc.rL R t) (oc.sL_of R t) =
          2 * gn.Γ (oc.sL_of R t) * Real.sqrt (gn.D (gn.Γ (oc.sL_of R t) * oc.rL R t) (oc.sL_of R t) *
            (gn.f (gn.Γ (oc.sL_of R t) * oc.rL R t) (oc.sL_of R t)).det) := rfl
      have hD_pos := hd.D_pos (oc.rL R t) hr_r0 (oc.sL_of R t) hs_L
      have hdet_nn : 0 ≤ (gn.f (gn.Γ (oc.sL_of R t) * oc.rL R t) (oc.sL_of R t)).det := by
        have hl_mem : gn.Γ (oc.sL_of R t) * oc.rL R t ∈ Icc 0 gn.l₀ :=
          ⟨mul_nonneg (gn.Γ_pos _).le hr_r0.1, hd.Γr_le _ hr_r0 _ hs_L⟩
        rcases eq_or_lt_of_le hs_L.1 with h0s | hs_gt0
        · rw [← h0s] at hl_mem ⊢; rw [gn.detf_axis_left _ hl_mem]
        · rcases eq_or_lt_of_le hs_L.2 with hLs | hs_ltL
          · rw [hLs] at hl_mem ⊢; rw [gn.detf_axis_right _ hl_mem]
          · exact (gn.detf_pos_open _ hl_mem _ ⟨hs_gt0, hs_ltL⟩).le
      have hY_sq : (gn.toNormalizedCollar hd).Y (oc.rL R t) (oc.sL_of R t) ^ 2 =
          4 * reg.DL (oc.rL R t) (oc.wL R t) * (fL_mat R t).det := by
        rw [hY_def, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hD_pos.le hdet_nn),
          hfL_eq_gn R hR t htL, ← hw_sq, ← reg.DL_eq (oc.rL R t) hr_r0 (oc.sL_of R t) hs_mem]
        ring
      have hY_eqL : (gn.toNormalizedCollar hd).Y (oc.rL R t) (oc.sL_of R t) ^ 2 =
          oc.wL R t * oc.YL_t R t ^ 2 := by
        rw [reg.YL_eq (oc.rL R t) hr_r0 (oc.sL_of R t) hs_mem, mul_pow, hw_sq]; rfl
      have hPsq : oc.PL_t R t ^ 2 = oc.XL_t R t ^ 2 + oc.wL R t * oc.YL_t R t ^ 2 :=
        Real.sq_sqrt (by have hw_nn : 0 ≤ oc.wL R t := hw_mem.1; positivity)
      have hPp := oc.hPL_pos R hR t htL
      have hX_div : oc.XL_t R t = t * oc.PL_t R t := by
        have hτ := oc.invL.τ_eq R hRm (1 + t) h1pt
        have h1 : 1 - (-1) * oc.XL_t R t / oc.PL_t R t = 1 + t := hτ
        simp only [neg_one_mul, neg_div, sub_neg_eq_add] at h1
        have h2 : oc.XL_t R t / oc.PL_t R t = t := by linarith
        exact (div_eq_iff hPp.ne').mp h2
      rw [gd.d_eqL R hR t htL, hf_eqL R hR t htL]
      have hnum : 4 * reg.DL (oc.rL R t) (oc.wL R t) * (fL_mat R t).det = oc.wL R t * oc.YL_t R t ^ 2 :=
        hY_sq.symm.trans hY_eqL
      have h1 : 4 * (reg.DL (oc.rL R t) (oc.wL R t) / (oc.PL_t R t * oc.PL_t R t)) * (fL_mat R t).det =
          (4 * reg.DL (oc.rL R t) (oc.wL R t) * (fL_mat R t).det) / (oc.PL_t R t ^ 2) := by
        field_simp [hPp.ne']
      rw [h1, hnum, show oc.wL R t * oc.YL_t R t ^ 2 = oc.PL_t R t ^ 2 * (1 - t ^ 2) by
        rw [hX_div] at hPsq; linear_combination -hPsq]
      exact mul_div_cancel_left₀ (1 - t ^ 2) (pow_ne_zero 2 hPp.ne')
    · push Not at h0
      have htR : t ∈ Icc (-oc.δ_t) 1 := ⟨(neg_lt_zero.mpr oc.δ_t_pos).le.trans h0.le, ht.2⟩
      have h1mt : 1 - t ∈ Icc 0 (1 + oc.δ_t) := oc.hmapR_sub t htR
      have hRm : R ∈ Icc 0 oc.invR.Rmax := ⟨hR.1, hR.2.trans oc.R₀_lt_RmaxR.le⟩
      have hr_r0 : oc.rR R t ∈ Icc 0 hd.r₀ :=
        ⟨(oc.invR.rInv_mem R hRm (1 - t) h1mt).1, (oc.invR.rInv_mem R hRm (1 - t) h1mt).2.trans oc.invR.r₁_le⟩
      have hu_mem := oc.invR.uInv_mem R hRm (1 - t) h1mt
      have hs_mem : oc.sR_of R t ∈ Icc 0 reg.sR :=
        ⟨Real.sqrt_nonneg _, by rw [← Real.sqrt_sq oc.hsR_pos.le]; exact Real.sqrt_le_sqrt hu_mem.2⟩
      have hs_L : oc.sR_of R t ∈ Icc 0 gn.L := ⟨hs_mem.1, hs_mem.2.trans reg.sR_lt_L.le⟩
      have hu_sq : oc.sR_of R t ^ 2 = oc.uR R t := Real.sq_sqrt hu_mem.1
      have hY_def : (gn.toNormalizedCollar hd).Y (oc.rR R t) (oc.sR_of R t) =
          2 * gn.Γ (oc.sR_of R t) * Real.sqrt (gn.D (gn.Γ (oc.sR_of R t) * oc.rR R t) (oc.sR_of R t) *
            (gn.f (gn.Γ (oc.sR_of R t) * oc.rR R t) (oc.sR_of R t)).det) := rfl
      have hD_pos := hd.D_pos (oc.rR R t) hr_r0 (oc.sR_of R t) hs_L
      have hdet_nn : 0 ≤ (gn.f (gn.Γ (oc.sR_of R t) * oc.rR R t) (oc.sR_of R t)).det := by
        have hl_mem : gn.Γ (oc.sR_of R t) * oc.rR R t ∈ Icc 0 gn.l₀ :=
          ⟨mul_nonneg (gn.Γ_pos _).le hr_r0.1, hd.Γr_le _ hr_r0 _ hs_L⟩
        rcases eq_or_lt_of_le hs_L.1 with h0s | hs_gt0
        · rw [← h0s] at hl_mem ⊢; rw [gn.detf_axis_left _ hl_mem]
        · rcases eq_or_lt_of_le hs_L.2 with hLs | hs_ltL
          · rw [hLs] at hl_mem ⊢; rw [gn.detf_axis_right _ hl_mem]
          · exact (gn.detf_pos_open _ hl_mem _ ⟨hs_gt0, hs_ltL⟩).le
      have hY_sq : (gn.toNormalizedCollar hd).Y (oc.rR R t) (oc.sR_of R t) ^ 2 =
          4 * reg.DR (oc.rR R t) (oc.uR R t) * (fR_mat R t).det := by
        rw [hY_def, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hD_pos.le hdet_nn),
          hfR_eq_gn R hR t htR, ← hu_sq, ← reg.DR_eq (oc.rR R t) hr_r0 (oc.sR_of R t) hs_mem]
        ring
      have hY_eqR : (gn.toNormalizedCollar hd).Y (oc.rR R t) (oc.sR_of R t) ^ 2 =
          oc.uR R t * oc.YR_t R t ^ 2 := by
        rw [reg.YR_eq (oc.rR R t) hr_r0 (oc.sR_of R t) hs_mem, mul_pow, hu_sq]; rfl
      have hPsq : oc.PR_t R t ^ 2 = oc.XR_t R t ^ 2 + oc.uR R t * oc.YR_t R t ^ 2 :=
        Real.sq_sqrt (by have hu_nn : 0 ≤ oc.uR R t := hu_mem.1; positivity)
      have hPp := oc.hPR_pos R hR t htR
      have hX_div : oc.XR_t R t = t * oc.PR_t R t := by
        have hτ := oc.invR.τ_eq R hRm (1 - t) h1mt
        have h1 : 1 - 1 * oc.XR_t R t / oc.PR_t R t = 1 - t := hτ
        simp only [one_mul] at h1
        have h2 : oc.XR_t R t / oc.PR_t R t = t := by linarith
        exact (div_eq_iff hPp.ne').mp h2
      rw [gd.d_eqR R hR t htR, hf_eqR R hR t htR]
      have hnum : 4 * reg.DR (oc.rR R t) (oc.uR R t) * (fR_mat R t).det = oc.uR R t * oc.YR_t R t ^ 2 :=
        hY_sq.symm.trans hY_eqR
      have h1 : 4 * (reg.DR (oc.rR R t) (oc.uR R t) / (oc.PR_t R t * oc.PR_t R t)) * (fR_mat R t).det =
          (4 * reg.DR (oc.rR R t) (oc.uR R t) * (fR_mat R t).det) / (oc.PR_t R t ^ 2) := by
        field_simp [hPp.ne']
      rw [h1, hnum, show oc.uR R t * oc.YR_t R t ^ 2 = oc.PR_t R t ^ 2 * (1 - t ^ 2) by
        rw [hX_div] at hPsq; linear_combination -hPsq]
      exact mul_div_cancel_left₀ (1 - t ^ 2) (pow_ne_zero 2 hPp.ne')
  have hΔL_ne : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) 0,
      AL_ch R t * CL_ch R t - (1 + t) * BL_ch R t ^ 2 ≠ 0 := by
    have hopen : EqOn
        (fun p : ℝ × ℝ => 4 * gd.d p.1 p.2 * reg.PL.det ^ 2 *
          (AL_ch p.1 p.2 * CL_ch p.1 p.2 - (1 + p.2) * BL_ch p.1 p.2 ^ 2))
        (fun p : ℝ × ℝ => 1 - p.2) (Icc 0 oc.R₀ ×ˢ Ioc (-1 : ℝ) 0) := by
      rintro ⟨R, t⟩ ⟨hR, ht⟩
      have ha := harea_id R hR t ⟨ht.1.le, ht.2.trans zero_le_one⟩
      rw [hf_eqL R hR t ⟨ht.1.le, ht.2.trans oc.δ_t_pos.le⟩] at ha
      have hdetL : (fL_mat R t).det = reg.PL.det ^ 2 * (1 + t) *
          (AL_ch R t * CL_ch R t - (1 + t) * BL_ch R t ^ 2) := by
        dsimp only [fL_mat]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two]
        simp; ring
      rw [hdetL] at ha
      have h1pt_ne : 1 + t ≠ 0 := by linarith [ht.1]
      apply mul_right_cancel₀ h1pt_ne
      linarith [ha]
    have hcont_lhs : ContinuousOn
        (fun p : ℝ × ℝ => 4 * gd.d p.1 p.2 * reg.PL.det ^ 2 *
          (AL_ch p.1 p.2 * CL_ch p.1 p.2 - (1 + p.2) * BL_ch p.1 p.2 ^ 2))
        (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 0) :=
      ((continuousOn_const.mul (gd.d_cont.mono (prod_mono Subset.rfl (Icc_subset_Icc_right zero_le_one)))).mul
        continuousOn_const).mul
        (((hAL_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))).mul
          (hCL_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le)))).sub
          ((continuousOn_const.add continuousOn_snd).mul
            ((hBL_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))).pow 2)))
    have hcl := Set.EqOn.of_subset_closure hopen hcont_lhs
      (continuousOn_const.sub continuousOn_snd) (prod_mono Subset.rfl Ioc_subset_Icc_self)
      (by rw [closure_prod_eq, closure_Icc, closure_Ioc (by norm_num : (-1 : ℝ) ≠ 0)])
    intro R hR t ht h0
    have heq := hcl (x := (R, t)) ⟨hR, ht⟩
    dsimp only at heq
    rw [h0, mul_zero] at heq
    linarith [ht.2]
  have hΔR_ne : ∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (0 : ℝ) 1,
      AR_ch R t * CR_ch R t - (1 - t) * BR_ch R t ^ 2 ≠ 0 := by
    have hopen : EqOn
        (fun p : ℝ × ℝ => 4 * gd.d p.1 p.2 * reg.PR.det ^ 2 *
          (AR_ch p.1 p.2 * CR_ch p.1 p.2 - (1 - p.2) * BR_ch p.1 p.2 ^ 2))
        (fun p : ℝ × ℝ => 1 + p.2) (Icc 0 oc.R₀ ×ˢ Ico (0 : ℝ) 1) := by
      rintro ⟨R, t⟩ ⟨hR, ht⟩
      have ha := harea_id R hR t ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans ht.1, ht.2.le⟩
      rw [hf_eqR R hR t ⟨(neg_nonpos.mpr oc.δ_t_pos.le).trans ht.1, ht.2.le⟩] at ha
      have hdetR : (fR_mat R t).det = reg.PR.det ^ 2 * (1 - t) *
          (AR_ch R t * CR_ch R t - (1 - t) * BR_ch R t ^ 2) := by
        dsimp only [fR_mat]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two]
        simp; ring
      rw [hdetR] at ha
      have h1mt_ne : 1 - t ≠ 0 := by linarith [ht.2]
      apply mul_right_cancel₀ h1mt_ne
      linarith [ha]
    have hcont_lhs : ContinuousOn
        (fun p : ℝ × ℝ => 4 * gd.d p.1 p.2 * reg.PR.det ^ 2 *
          (AR_ch p.1 p.2 * CR_ch p.1 p.2 - (1 - p.2) * BR_ch p.1 p.2 ^ 2))
        (Icc 0 oc.R₀ ×ˢ Icc (0 : ℝ) 1) :=
      ((continuousOn_const.mul (gd.d_cont.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (by norm_num))))).mul
        continuousOn_const).mul
        (((hAR_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))).mul
          (hCR_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le))))).sub
          ((continuousOn_const.sub continuousOn_snd).mul
            ((hBR_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))).pow 2)))
    have hcl := Set.EqOn.of_subset_closure hopen hcont_lhs
      (continuousOn_const.add continuousOn_snd) (prod_mono Subset.rfl Ico_subset_Icc_self)
      (by rw [closure_prod_eq, closure_Icc, closure_Ico (by norm_num : (0 : ℝ) ≠ 1)])
    intro R hR t ht h0
    have heq := hcl (x := (R, t)) ⟨hR, ht⟩
    dsimp only at heq
    rw [h0, mul_zero] at heq
    linarith [ht.1]
  let B : TwoChartAxialBlock :=
    { R₀ := oc.R₀
      R₀_pos := oc.R₀_pos
      f := f_glob
      fR := fR_glob
      ft := ft_glob
      PL := reg.PL
      PLinv := reg.PLinv
      PL_mul := reg.PL_mul
      PR := reg.PR
      PRinv := reg.PRinv
      PR_mul := reg.PR_mul
      AL := AL_ch
      BL := BL_ch
      CL := CL_ch
      ALr := ALr_f
      BLr := BLr_f
      CLr := CLr_f
      ALt := ALt_f
      BLt := BLt_f
      CLt := CLt_f
      AR := AR_ch
      BR := BR_ch
      CR := CR_ch
      ARr := ARr_f
      BRr := BRr_f
      CRr := CRr_f
      ARt := ARt_f
      BRt := BRt_f
      CRt := CRt_f
      AL_cont := hAL_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))
      BL_cont := hBL_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))
      CL_cont := hCL_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))
      ALr_cont := hAL_c1.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))
      BLr_cont := hBL_c1.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))
      CLr_cont := hCL_c1.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))
      ALt_cont := hAL_c1.2.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))
      BLt_cont := hBL_c1.2.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))
      CLt_cont := hCL_c1.2.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_right oc.δ_t_pos.le))
      AR_cont := hAR_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))
      BR_cont := hBR_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))
      CR_cont := hCR_c1.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))
      ARr_cont := hAR_c1.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))
      BRr_cont := hBR_c1.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))
      CRr_cont := hCR_c1.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))
      ARt_cont := hAR_c1.2.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))
      BRt_cont := hBR_c1.2.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))
      CRt_cont := hCR_c1.2.2.1.mono (prod_mono Subset.rfl (Icc_subset_Icc_left (neg_nonpos.mpr oc.δ_t_pos.le)))
      ΔL_ne := hΔL_ne
      ΔR_ne := hΔR_ne
      f_eq_left := fun R hR t ht => hf_eqL R hR t ⟨ht.1, ht.2.trans oc.δ_t_pos.le⟩
      fR_eq_left := hfR_eq_left
      ft_eq_left := hft_eq_left
      f_eq_right := fun R hR t ht => hf_eqR R hR t ⟨(neg_nonpos.mpr oc.δ_t_pos.le).trans ht.1, ht.2⟩
      fR_eq_right := hfR_eq_right
      ft_eq_right := hft_eq_right }
  exact ⟨{
    f := f_glob
    fR := fR_glob
    ft := ft_glob
    fLogR := B.fLogR
    fLogt := B.fLogt
    f_symm := hf_glob_symm
    area_id := harea_id
    f_cont := hf_glob_cont
    fR_cont := hfR_glob_cont
    ft_cont := hft_glob_cont
    fLogR_cont := B.fLogR_cont
    fLogt_cont := B.fLogt_cont
    f_dR := hf_glob_dR
    f_dt := hf_glob_dt
    fLogR_mul := fun R hR t ht => B.fLogR_mul (Ioo_subset_Icc_self hR) (Ioo_subset_Icc_self ht)
    fLogt_mul := fun R hR t ht => B.fLogt_mul (Ioo_subset_Icc_self hR) (Ioo_subset_Icc_self ht)
    f_eqL_gn := fun R hR t ht => (hf_eqL R hR t ht).trans (hfL_eq_gn R hR t ht)
    f_eqR_gn := fun R hR t ht => (hf_eqR R hR t ht).trans (hfR_eq_gn R hR t ht) }⟩

/-- **Bridge 2(c) Main Construction**:
From `gn : SmoothGaussianNullCollar`, `hd : gn.CollarHarmonicData`, `reg : CollarPoleRegularity gn hd`,
and horizon angular velocities `Ω : Fin 2 → ℝ`, unconditionally constructs a
`ResolvedDegenerateCollar` with `b = kConst / cStar`, all 8 derivative-compatibility fields
proved, and an explicit collar inverse `(r, s)` realizing `w.g p = col_res.gram (rad 0 p) (cs 0 p)`
from collar-coordinate Gram agreement. -/
theorem exists_resolvedCollar (reg : CollarPoleRegularity gn hd) (Ω : Fin 2 → ℝ) :
    ∃ col_res : ResolvedDegenerateCollar,
      col_res.Ω = Ω ∧
      col_res.b = (fun i => gn.kConst i / (gn.toNormalizedCollar hd).cStar) ∧
      (∀ p : Plane, 0 < p.1 → rad 0 p < col_res.R₀ →
        ∃ r ∈ Ioo 0 hd.r₀, ∃ s ∈ Ioo 0 gn.L,
          (gn.toNormalizedCollar hd).y r s = p.1 ∧
          (gn.toNormalizedCollar hd).x r s = p.2 ∧
          col_res.gram (rad 0 p) (cs 0 p) =
            stationaryGram Ω (gn.Γ s ^ 2 * r ^ 2 * gn.D (gn.Γ s * r) s)
              (fun i => gn.Γ s * r * gn.a (gn.Γ s * r) s i) (gn.f (gn.Γ s * r) s)) := by
  obtain ⟨oc⟩ := build_overlapCharts reg
  obtain ⟨bc⟩ := build_overlapChartsC1 oc
  obtain ⟨gd⟩ := build_gluedD oc bc
  obtain ⟨gc⟩ := build_gluedC oc bc
  obtain ⟨fb⟩ := build_gluedFBlock oc bc gd
  let bVec : Fin 2 → ℝ := fun i => gn.kConst i / oc.cStar
  have hbVec_eq : bVec = fun i => gn.kConst i / (gn.toNormalizedCollar hd).cStar := by
    funext i; dsimp only [bVec]; rw [oc.cStar_eq]
  have hratio_ex : ∀ i : Fin 2,
      ∃ q : ℝ → ℝ → ℝ,
        ContinuousOn (fun p : ℝ × ℝ => q p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) ∧
        (∀ R ∈ Icc 0 oc.R₀, ∀ t ∈ Icc (-1 : ℝ) 1,
          (fb.f R t *ᵥ bVec) i / gd.d R t - (fb.f 0 t *ᵥ bVec) i / gd.d 0 t = R * q R t) := by
    intro i
    let g (R t : ℝ) : ℝ := (fb.f R t *ᵥ bVec) i / gd.d R t
    let gR (R t : ℝ) : ℝ :=
      ((fb.fR R t *ᵥ bVec) i * gd.d R t - (fb.f R t *ᵥ bVec) i * gd.dR R t) / gd.d R t ^ 2
    have hfb_cont : ContinuousOn (fun p : ℝ × ℝ => (fb.f p.1 p.2 *ᵥ bVec) i)
        (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((continuousOn_pi.mp (continuousOn_pi.mp fb.f_cont i) 0).mul continuousOn_const).add
        ((continuousOn_pi.mp (continuousOn_pi.mp fb.f_cont i) 1).mul continuousOn_const)
    have hfRb_cont : ContinuousOn (fun p : ℝ × ℝ => (fb.fR p.1 p.2 *ᵥ bVec) i)
        (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((continuousOn_pi.mp (continuousOn_pi.mp fb.fR_cont i) 0).mul continuousOn_const).add
        ((continuousOn_pi.mp (continuousOn_pi.mp fb.fR_cont i) 1).mul continuousOn_const)
    have hg_cont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) :=
      hfb_cont.div gd.d_cont (fun p hp => (gd.d_pos p.1 hp.1 p.2 hp.2).ne')
    have hgR_cont : ContinuousOn (fun p : ℝ × ℝ => gR p.1 p.2) (Icc 0 oc.R₀ ×ˢ Icc (-1 : ℝ) 1) :=
      ((hfRb_cont.mul gd.d_cont).sub (hfb_cont.mul gd.dR_cont)).div (gd.d_cont.pow 2)
        (fun p hp => pow_ne_zero 2 (gd.d_pos p.1 hp.1 p.2 hp.2).ne')
    have hg_deriv : ∀ R ∈ Ioo 0 oc.R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun u => g u t) (gR R t) R := by
      intro R hR t ht
      have hfb_d : HasDerivAt (fun u => (fb.f u t *ᵥ bVec) i) ((fb.fR R t *ᵥ bVec) i) R := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact ((fb.f_dR R hR t ht i 0).mul_const _).add ((fb.f_dR R hR t ht i 1).mul_const _)
      exact hfb_d.div (gd.d_dR R hR t ht)
        (gd.d_pos R (Ioo_subset_Icc_self hR) t (Ioo_subset_Icc_self ht)).ne'
    obtain ⟨hq_cont, hq_eq⟩ :=
      smooth_div_by_R_closed oc.R₀_pos (by norm_num : (-1 : ℝ) < 1) hg_cont hgR_cont hg_deriv
    exact ⟨_, hq_cont, hq_eq⟩
  choose rs_f hrs_cont hrs_eq using hratio_ex
  let col_res : ResolvedDegenerateCollar :=
    { R₀ := oc.R₀
      R₀_pos := oc.R₀_pos
      Ω := Ω
      b := bVec
      f := fb.f
      fR := fb.fR
      ft := fb.ft
      fLogR := fb.fLogR
      fLogt := fb.fLogt
      d := gd.d
      dR := gd.dR
      dt := gd.dt
      c := gc.c
      cR := gc.cR
      ct := gc.ct
      ratioSlope := fun R t i => rs_f i R t
      f_symm := fb.f_symm
      d_pos := gd.d_pos
      area_id := fb.area_id
      ratioSlope_eq := fun R hR t ht i => hrs_eq i R hR t ht
      f_cont := fb.f_cont
      fR_cont := fb.fR_cont
      ft_cont := fb.ft_cont
      fLogR_cont := fb.fLogR_cont
      fLogt_cont := fb.fLogt_cont
      d_cont := gd.d_cont
      dR_cont := gd.dR_cont
      dt_cont := gd.dt_cont
      c_cont := gc.c_cont
      cR_cont := gc.cR_cont
      ct_cont := gc.ct_cont
      ratioSlope_cont := fun i => hrs_cont i
      d_hasDeriv_R := gd.d_dR
      d_hasDeriv_t := gd.d_dt
      c_hasDeriv_R := gc.c_dR
      c_hasDeriv_t := gc.c_dt
      f_hasDeriv_R := fb.f_dR
      f_hasDeriv_t := fb.f_dt
      fLogR_mul := fb.fLogR_mul
      fLogt_mul := fb.fLogt_mul }
  refine ⟨col_res, rfl, hbVec_eq, fun p hp1 hrad_lt => ?_⟩
  set R := rad 0 p
  set t := cs 0 p
  have hR_pos : 0 < R := by
    dsimp only [R]; unfold rad; rw [sub_zero]
    exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hp1, sq_nonneg p.2])
  have hR_sq : R ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    dsimp only [R]; unfold rad; rw [sub_zero, Real.sq_sqrt (by positivity)]
  have hR_oo : R ∈ Ioo 0 oc.R₀ := ⟨hR_pos, hrad_lt⟩
  have hR_cc : R ∈ Icc 0 oc.R₀ := Ioo_subset_Icc_self hR_oo
  have ht_oo : t ∈ Ioo (-1 : ℝ) 1 := by
    have hp2_lt : |p.2| < R := by
      rw [← Real.sqrt_sq_eq_abs]
      have h1 : p.2 ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_pos_of_pos hp1]
      calc Real.sqrt (p.2 ^ 2) < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) h1
        _ = R := by simp [R, rad]
    have habs : |t| < 1 := by
      dsimp only [t]; unfold cs; rw [sub_zero, abs_div, abs_of_pos hR_pos, div_lt_one hR_pos]
      exact hp2_lt
    exact abs_lt.mp habs
  have hRt_eq : R * t = p.2 := by
    dsimp only [t]; unfold cs; rw [sub_zero, mul_div_cancel₀ _ hR_pos.ne']
  have hR2_1mt2 : R ^ 2 * (1 - t ^ 2) = p.1 ^ 2 := by
    have h1 : (R * t) ^ 2 = p.2 ^ 2 := by rw [hRt_eq]
    rw [mul_pow] at h1
    linarith [hR_sq]
  by_cases h0 : t ≤ 0
  · have htL_oo : t ∈ Ioo (-1 : ℝ) oc.δ_t := ⟨ht_oo.1, h0.trans_lt oc.δ_t_pos⟩
    have htL_cc : t ∈ Icc (-1 : ℝ) oc.δ_t := Ioo_subset_Icc_self htL_oo
    have h1pt_oo : 1 + t ∈ Ioo 0 (1 + oc.δ_t) := oc.hooL_add t htL_oo
    have h1pt_cc : 1 + t ∈ Icc 0 (1 + oc.δ_t) := Ioo_subset_Icc_self h1pt_oo
    have hRm_oo : R ∈ Ioo 0 oc.invL.Rmax := ⟨hR_pos, hrad_lt.trans oc.R₀_lt_RmaxL⟩
    have hRm_cc : R ∈ Icc 0 oc.invL.Rmax := Ioo_subset_Icc_self hRm_oo
    have hr_oo : oc.rL R t ∈ Ioo 0 hd.r₀ :=
      ⟨(oc.invL.rInv_oo R hRm_oo (1 + t) h1pt_oo).1,
       (oc.invL.rInv_oo R hRm_oo (1 + t) h1pt_oo).2.trans_le oc.invL.r₁_le⟩
    have hw_oo : oc.wL R t ∈ Ioo 0 ((gn.L - reg.sL) ^ 2) := oc.invL.uInv_oo R hRm_oo (1 + t) h1pt_oo
    have hrt_pos : 0 < Real.sqrt (oc.wL R t) := Real.sqrt_pos.mpr hw_oo.1
    have hrt_lt : Real.sqrt (oc.wL R t) < gn.L - reg.sL := by
      rw [← Real.sqrt_sq oc.hLsL_pos.le]; exact Real.sqrt_lt_sqrt hw_oo.1.le hw_oo.2
    have hs_oo : oc.sL_of R t ∈ Ioo 0 gn.L :=
      ⟨by dsimp [OverlapCharts.sL_of]; linarith [reg.sL_pos], by dsimp [OverlapCharts.sL_of]; linarith⟩
    have hs_mem : oc.sL_of R t ∈ Icc reg.sL gn.L :=
      ⟨by dsimp [OverlapCharts.sL_of]; linarith, hs_oo.2.le⟩
    have hw_sq : (gn.L - oc.sL_of R t) ^ 2 = oc.wL R t := by
      dsimp [OverlapCharts.sL_of]; rw [sub_sub_cancel]; exact Real.sq_sqrt hw_oo.1.le
    have hReq : oc.rL R t * oc.PL_t R t = R := oc.invL.R_eq R hRm_cc (1 + t) h1pt_cc
    have hPp := oc.hPL_pos R hR_cc t htL_cc
    have hX_div : oc.XL_t R t = t * oc.PL_t R t := by
      have hτ := oc.invL.τ_eq R hRm_cc (1 + t) h1pt_cc
      have h1 : 1 - (-1) * oc.XL_t R t / oc.PL_t R t = 1 + t := hτ
      simp only [neg_one_mul, neg_div, sub_neg_eq_add] at h1
      have h2 : oc.XL_t R t / oc.PL_t R t = t := by linarith
      exact (div_eq_iff hPp.ne').mp h2
    have hx_eq : (gn.toNormalizedCollar hd).x (oc.rL R t) (oc.sL_of R t) = p.2 := by
      dsimp only [NormalizedCollar.x]
      rw [reg.XL_eq _ (Ioo_subset_Icc_self hr_oo) _ hs_mem, hw_sq]
      change oc.rL R t * oc.XL_t R t = p.2
      rw [hX_div]; linear_combination t * hReq + hRt_eq
    have hy_eq : (gn.toNormalizedCollar hd).y (oc.rL R t) (oc.sL_of R t) = p.1 := by
      have hy_nn : 0 ≤ (gn.toNormalizedCollar hd).y (oc.rL R t) (oc.sL_of R t) := by
        dsimp only [NormalizedCollar.y]
        rw [reg.YL_eq _ (Ioo_subset_Icc_self hr_oo) _ hs_mem, hw_sq]
        have hYp := oc.hYL_t_pos R hR_cc t htL_cc
        have hLs_nn : 0 ≤ gn.L - oc.sL_of R t := by linarith [hs_oo.2]
        exact mul_nonneg hr_oo.1.le (mul_nonneg hLs_nn hYp.le)
      have hPsq : oc.PL_t R t ^ 2 = oc.XL_t R t ^ 2 + oc.wL R t * oc.YL_t R t ^ 2 :=
        Real.sq_sqrt (by have := hw_oo.1.le; positivity)
      have hy_sq : (gn.toNormalizedCollar hd).y (oc.rL R t) (oc.sL_of R t) ^ 2 = p.1 ^ 2 := by
        dsimp only [NormalizedCollar.y]
        rw [reg.YL_eq _ (Ioo_subset_Icc_self hr_oo) _ hs_mem, hw_sq]
        have h1 : (oc.rL R t * ((gn.L - oc.sL_of R t) * oc.YL_t R t)) ^ 2 =
            oc.rL R t ^ 2 * (oc.wL R t * oc.YL_t R t ^ 2) := by
          rw [mul_pow, mul_pow, hw_sq]
        have h2 : oc.rL R t ^ 2 * oc.PL_t R t ^ 2 = R ^ 2 := by rw [← mul_pow, hReq]
        change (oc.rL R t * ((gn.L - oc.sL_of R t) * oc.YL_t R t)) ^ 2 = p.1 ^ 2
        rw [h1]
        have h3 : oc.wL R t * oc.YL_t R t ^ 2 = oc.PL_t R t ^ 2 * (1 - t ^ 2) := by
          rw [hX_div] at hPsq; nlinarith
        rw [h3]; linear_combination (1 - t ^ 2) * h2 + hR2_1mt2
      nlinarith [hy_nn, hp1]
    refine ⟨oc.rL R t, hr_oo, oc.sL_of R t, hs_oo, hy_eq, hx_eq, ?_⟩
    have hL_eq : R ^ 2 * gd.d R t =
        gn.Γ (oc.sL_of R t) ^ 2 * oc.rL R t ^ 2 * gn.D (gn.Γ (oc.sL_of R t) * oc.rL R t) (oc.sL_of R t) := by
      have hR2 : R ^ 2 = (oc.rL R t * oc.PL_t R t) ^ 2 := by rw [hReq]
      rw [gd.d_eqL R hR_cc t htL_cc, hR2, ← hw_sq, ← reg.DL_eq _ (Ioo_subset_Icc_self hr_oo) _ hs_mem]
      field_simp [hPp.ne']
    have hq_eq : (fun i => R * bVec i + R ^ 2 * gc.c R t i) =
        fun i => gn.Γ (oc.sL_of R t) * oc.rL R t *
          gn.a (gn.Γ (oc.sL_of R t) * oc.rL R t) (oc.sL_of R t) i :=
      funext fun i => gc.shift_L R hR_cc t htL_cc i
    change stationaryGram Ω (R ^ 2 * gd.d R t) (fun i => R * bVec i + R ^ 2 * gc.c R t i) (fb.f R t) = _
    rw [hL_eq, hq_eq, fb.f_eqL_gn R hR_cc t htL_cc]
  · push Not at h0
    have htR_oo : t ∈ Ioo (-oc.δ_t) 1 := ⟨(neg_lt_zero.mpr oc.δ_t_pos).trans h0, ht_oo.2⟩
    have htR_cc : t ∈ Icc (-oc.δ_t) 1 := Ioo_subset_Icc_self htR_oo
    have h1mt_oo : 1 - t ∈ Ioo 0 (1 + oc.δ_t) := oc.hooR_sub t htR_oo
    have h1mt_cc : 1 - t ∈ Icc 0 (1 + oc.δ_t) := Ioo_subset_Icc_self h1mt_oo
    have hRm_oo : R ∈ Ioo 0 oc.invR.Rmax := ⟨hR_pos, hrad_lt.trans oc.R₀_lt_RmaxR⟩
    have hRm_cc : R ∈ Icc 0 oc.invR.Rmax := Ioo_subset_Icc_self hRm_oo
    have hr_oo : oc.rR R t ∈ Ioo 0 hd.r₀ :=
      ⟨(oc.invR.rInv_oo R hRm_oo (1 - t) h1mt_oo).1,
       (oc.invR.rInv_oo R hRm_oo (1 - t) h1mt_oo).2.trans_le oc.invR.r₁_le⟩
    have hu_oo : oc.uR R t ∈ Ioo 0 (reg.sR ^ 2) := oc.invR.uInv_oo R hRm_oo (1 - t) h1mt_oo
    have hrt_pos : 0 < Real.sqrt (oc.uR R t) := Real.sqrt_pos.mpr hu_oo.1
    have hrt_lt : Real.sqrt (oc.uR R t) < reg.sR := by
      rw [← Real.sqrt_sq oc.hsR_pos.le]; exact Real.sqrt_lt_sqrt hu_oo.1.le hu_oo.2
    have hs_oo : oc.sR_of R t ∈ Ioo 0 gn.L := ⟨hrt_pos, hrt_lt.trans reg.sR_lt_L⟩
    have hs_mem : oc.sR_of R t ∈ Icc 0 reg.sR := ⟨hrt_pos.le, hrt_lt.le⟩
    have hu_sq : oc.sR_of R t ^ 2 = oc.uR R t := Real.sq_sqrt hu_oo.1.le
    have hReq : oc.rR R t * oc.PR_t R t = R := oc.invR.R_eq R hRm_cc (1 - t) h1mt_cc
    have hPp := oc.hPR_pos R hR_cc t htR_cc
    have hX_div : oc.XR_t R t = t * oc.PR_t R t := by
      have hτ := oc.invR.τ_eq R hRm_cc (1 - t) h1mt_cc
      have h1 : 1 - 1 * oc.XR_t R t / oc.PR_t R t = 1 - t := hτ
      simp only [one_mul] at h1
      have h2 : oc.XR_t R t / oc.PR_t R t = t := by linarith
      exact (div_eq_iff hPp.ne').mp h2
    have hx_eq : (gn.toNormalizedCollar hd).x (oc.rR R t) (oc.sR_of R t) = p.2 := by
      dsimp only [NormalizedCollar.x]
      rw [reg.XR_eq _ (Ioo_subset_Icc_self hr_oo) _ hs_mem, hu_sq]
      change oc.rR R t * oc.XR_t R t = p.2
      rw [hX_div]; linear_combination t * hReq + hRt_eq
    have hy_eq : (gn.toNormalizedCollar hd).y (oc.rR R t) (oc.sR_of R t) = p.1 := by
      have hy_nn : 0 ≤ (gn.toNormalizedCollar hd).y (oc.rR R t) (oc.sR_of R t) := by
        dsimp only [NormalizedCollar.y]
        rw [reg.YR_eq _ (Ioo_subset_Icc_self hr_oo) _ hs_mem, hu_sq]
        have hYp := oc.hYR_t_pos R hR_cc t htR_cc
        exact mul_nonneg hr_oo.1.le (mul_nonneg hrt_pos.le hYp.le)
      have hPsq : oc.PR_t R t ^ 2 = oc.XR_t R t ^ 2 + oc.uR R t * oc.YR_t R t ^ 2 :=
        Real.sq_sqrt (by have := hu_oo.1.le; positivity)
      have hy_sq : (gn.toNormalizedCollar hd).y (oc.rR R t) (oc.sR_of R t) ^ 2 = p.1 ^ 2 := by
        dsimp only [NormalizedCollar.y]
        rw [reg.YR_eq _ (Ioo_subset_Icc_self hr_oo) _ hs_mem, hu_sq]
        have h1 : (oc.rR R t * (oc.sR_of R t * oc.YR_t R t)) ^ 2 =
            oc.rR R t ^ 2 * (oc.uR R t * oc.YR_t R t ^ 2) := by
          rw [mul_pow, mul_pow, hu_sq]
        have h2 : oc.rR R t ^ 2 * oc.PR_t R t ^ 2 = R ^ 2 := by rw [← mul_pow, hReq]
        change (oc.rR R t * (oc.sR_of R t * oc.YR_t R t)) ^ 2 = p.1 ^ 2
        rw [h1]
        have h3 : oc.uR R t * oc.YR_t R t ^ 2 = oc.PR_t R t ^ 2 * (1 - t ^ 2) := by
          rw [hX_div] at hPsq; nlinarith
        rw [h3]; linear_combination (1 - t ^ 2) * h2 + hR2_1mt2
      nlinarith [hy_nn, hp1]
    refine ⟨oc.rR R t, hr_oo, oc.sR_of R t, hs_oo, hy_eq, hx_eq, ?_⟩
    have hL_eq : R ^ 2 * gd.d R t =
        gn.Γ (oc.sR_of R t) ^ 2 * oc.rR R t ^ 2 * gn.D (gn.Γ (oc.sR_of R t) * oc.rR R t) (oc.sR_of R t) := by
      have hR2 : R ^ 2 = (oc.rR R t * oc.PR_t R t) ^ 2 := by rw [hReq]
      rw [gd.d_eqR R hR_cc t htR_cc, hR2, ← hu_sq, ← reg.DR_eq _ (Ioo_subset_Icc_self hr_oo) _ hs_mem]
      field_simp [hPp.ne']
    have hq_eq : (fun i => R * bVec i + R ^ 2 * gc.c R t i) =
        fun i => gn.Γ (oc.sR_of R t) * oc.rR R t *
          gn.a (gn.Γ (oc.sR_of R t) * oc.rR R t) (oc.sR_of R t) i :=
      funext fun i => gc.shift_R R hR_cc t htR_cc i
    change stationaryGram Ω (R ^ 2 * gd.d R t) (fun i => R * bVec i + R ^ 2 * gc.c R t i) (fb.f R t) = _
    rw [hL_eq, hq_eq, fb.f_eqR_gn R hR_cc t htR_cc]

/-- Restrict a `ResolvedDegenerateCollar` to any smaller positive radius `R₁ ≤ col.R₀`. -/
def shrinkCollar (col : ResolvedDegenerateCollar) {R₁ : ℝ} (hR₁_pos : 0 < R₁) (hR₁_le : R₁ ≤ col.R₀) :
    ResolvedDegenerateCollar where
  R₀ := R₁
  R₀_pos := hR₁_pos
  Ω := col.Ω
  b := col.b
  f := col.f
  fR := col.fR
  ft := col.ft
  fLogR := col.fLogR
  fLogt := col.fLogt
  d := col.d
  dR := col.dR
  dt := col.dt
  c := col.c
  cR := col.cR
  ct := col.ct
  ratioSlope := col.ratioSlope
  f_symm := col.f_symm
  d_pos := fun R hR t ht => col.d_pos R ⟨hR.1, hR.2.trans hR₁_le⟩ t ht
  area_id := fun R hR t ht => col.area_id R ⟨hR.1, hR.2.trans hR₁_le⟩ t ht
  ratioSlope_eq := fun R hR t ht i => col.ratioSlope_eq R ⟨hR.1, hR.2.trans hR₁_le⟩ t ht i
  f_cont := col.f_cont.mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  fR_cont := col.fR_cont.mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  ft_cont := col.ft_cont.mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  fLogR_cont := col.fLogR_cont.mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  fLogt_cont := col.fLogt_cont.mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  d_cont := col.d_cont.mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  dR_cont := col.dR_cont.mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  dt_cont := col.dt_cont.mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  c_cont := fun i => (col.c_cont i).mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  cR_cont := fun i => (col.cR_cont i).mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  ct_cont := fun i => (col.ct_cont i).mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  ratioSlope_cont := fun i => (col.ratioSlope_cont i).mono (prod_mono (Icc_subset_Icc_right hR₁_le) Subset.rfl)
  d_hasDeriv_R := fun R hR t ht => col.d_hasDeriv_R R ⟨hR.1, hR.2.trans_le hR₁_le⟩ t ht
  d_hasDeriv_t := fun R hR t ht => col.d_hasDeriv_t R ⟨hR.1, hR.2.trans_le hR₁_le⟩ t ht
  c_hasDeriv_R := fun R hR t ht i => col.c_hasDeriv_R R ⟨hR.1, hR.2.trans_le hR₁_le⟩ t ht i
  c_hasDeriv_t := fun R hR t ht i => col.c_hasDeriv_t R ⟨hR.1, hR.2.trans_le hR₁_le⟩ t ht i
  f_hasDeriv_R := fun R hR t ht i j => col.f_hasDeriv_R R ⟨hR.1, hR.2.trans_le hR₁_le⟩ t ht i j
  f_hasDeriv_t := fun R hR t ht i j => col.f_hasDeriv_t R ⟨hR.1, hR.2.trans_le hR₁_le⟩ t ht i j
  fLogR_mul := fun R hR t ht => col.fLogR_mul R ⟨hR.1, hR.2.trans_le hR₁_le⟩ t ht
  fLogt_mul := fun R hR t ht => col.fLogt_mul R ⟨hR.1, hR.2.trans_le hR₁_le⟩ t ht

/-- **End-to-End B2 Theorem (`SmoothGaussianNullCollar` → `Weyl.PolarBounds` + `VacuumExterior.puncture`)**:
Combining Bridges 2(a) (`DegenerateHorizonLimit`), 2(b) (`WeylConjugate`), 2(c) (`exists_resolvedCollar`),
and 2(d) (`PolarBounds.polarBounds_of_collar_chart`), a smooth circular 5D vacuum Gaussian-null
collar around a degenerate horizon with harmonic orbit coordinates and pole-even regularity
unconditionally discharges BOTH:
1. `(P3)` `w.PolarBounds (horizonGenerator Ω) K` for a globally continuous transverse profile `K`, and
2. `(P1)+(P2)` finite one-sided Gram limits at `0` matching `VacuumExterior.puncture`,
assuming only `w.Chart S`, collar Gram agreement `hg_col`, and exterior boundedness of `(w.U, w.V)`
away from `0`. -/
theorem end_to_end_B2_polarBounds_and_puncture (reg : CollarPoleRegularity gn hd)
    (Ω : Fin 2 → ℝ) (w : Weyl) (S : Finset ℝ) (hchart : w.Chart S)
    (hg_col : ∀ r ∈ Ioo 0 hd.r₀, ∀ s ∈ Icc 0 gn.L,
      w.g ((gn.toNormalizedCollar hd).y r s, (gn.toNormalizedCollar hd).x r s) =
        stationaryGram Ω (gn.Γ s ^ 2 * r ^ 2 * gn.D (gn.Γ s * r) s)
          (fun i => gn.Γ s * r * gn.a (gn.Γ s * r) s i) (gn.f (gn.Γ s * r) s))
    (hbound_away : ∀ r_ext > 0, ∀ C : ℝ, ∃ M : ℝ, ∀ p : Plane,
      0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C → r_ext < rad 0 p →
      ‖w.U p‖ ≤ M ∧ ‖w.V p‖ ≤ M) :
    ∃ K : ℝ → Vec,
      w.PolarBounds (horizonGenerator Ω) K ∧
      (∀ d : End, ∃ G, Tendsto (fun z => w.g (0, z)) (d.germ 0) (𝓝 G)) := by
  obtain ⟨col_res, hΩ, _, hinv⟩ := reg.exists_resolvedCollar Ω
  -- Shrink `col_res.R₀` strictly below every nonzero singular endpoint in `S`.
  have hS_sep : ∀ T : Finset ℝ, ∃ R_S > 0, ∀ x ∈ T, x = 0 ∨ R_S < |x| := fun T => by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert a s _ ih =>
      obtain ⟨R_S, hR_S, hs⟩ := ih
      by_cases ha : a = 0
      · refine ⟨R_S, hR_S, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inl ha
        · exact hs x hx'
      · refine ⟨min R_S (|a| / 2), lt_min hR_S (half_pos (abs_pos.mpr ha)), fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inr ((min_le_right _ _).trans_lt (half_lt_self (abs_pos.mpr ha)))
        · rcases hs x hx' with h0 | hgt
          · exact Or.inl h0
          · exact Or.inr ((min_le_left _ _).trans_lt hgt)
  obtain ⟨R_S, hR_S_pos, hS_gt⟩ := hS_sep S
  set R₁ := min col_res.R₀ R_S
  have hR₁_pos : 0 < R₁ := lt_min col_res.R₀_pos hR_S_pos
  have hR₁_le : R₁ ≤ col_res.R₀ := min_le_left _ _
  let col_s : ResolvedDegenerateCollar := shrinkCollar col_res hR₁_pos hR₁_le
  have hgen : col_s.generator = horizonGenerator Ω := by
    dsimp only [ResolvedDegenerateCollar.generator, col_s, shrinkCollar]; rw [hΩ]
  -- 1. Prove `w.PolarBounds (horizonGenerator Ω) col_s.profile`.
  have hPB : w.PolarBounds col_s.generator col_s.profile := by
    refine col_s.polarBounds_of_collar_chart w S hchart
      (fun x hx => by
        rcases hS_gt x hx with h0 | hgt
        · exact Or.inl h0
        · exact Or.inr ((min_le_right _ _).trans_lt hgt))
      (fun p hp1 hrad => ?_)
      (fun C => ?_)
    · obtain ⟨r, hr, s, hs, hy, hx, hgram⟩ := hinv p hp1 (hrad.trans_le hR₁_le)
      have h1 := hg_col r hr s (Ioo_subset_Icc_self hs)
      rw [hy, hx] at h1
      have h2 : col_s.gram (rad 0 p) (cs 0 p) = col_res.gram (rad 0 p) (cs 0 p) := rfl
      rw [h1, h2, hgram]
    · obtain ⟨M0, hM0⟩ := hbound_away R₁ hR₁_pos C
      -- Bound `‖vecMulVec (col_s.profile t) col_s.generator‖` uniformly for `t ∈ ℝ` (via `[-1, 1]` clamp).
      have hP_cont : Continuous (fun t : ℝ => Matrix.vecMulVec (col_s.profile t) col_s.generator) :=
        continuous_pi_iff.mpr fun i => continuous_pi_iff.mpr fun j =>
          ((continuous_apply i).comp col_s.profile_continuous).mul continuous_const
      obtain ⟨MP, hMP⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-1 : ℝ) 1) hP_cont.continuousOn
      have hMP_all : ∀ t : ℝ, ‖Matrix.vecMulVec (col_s.profile t) col_s.generator‖ ≤ max MP 0 := by
        intro t
        let u := max (-1 : ℝ) (min 1 t)
        have hu : u ∈ Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        have hprof_eq : col_s.profile t = col_s.profile u := by
          dsimp only [ResolvedDegenerateCollar.profile, u]
          have hclamp : max (-1 : ℝ) (min 1 (max (-1 : ℝ) (min 1 t))) = max (-1 : ℝ) (min 1 t) := by
            rw [min_eq_right (max_le (by norm_num) (min_le_left _ _)), max_eq_right (le_max_left _ _)]
          rw [hclamp]
        rw [hprof_eq]
        exact (hMP u hu).trans (le_max_left _ _)
      let M_extra : ℝ := (2 * C ^ 2 / R₁ ^ 3) * max MP 0
      refine ⟨M0 + M_extra, fun p hp1 hp1C hp2C hgt => ?_⟩
      obtain ⟨hU, hV⟩ := hM0 p hp1 hp1C hp2C hgt
      have hrad_pos : 0 < rad 0 p := hR₁_pos.trans hgt
      have hC_nn : 0 ≤ C := hp1.trans hp1C
      have hR3_le : R₁ ^ 3 ≤ rad 0 p ^ 3 := pow_le_pow_left₀ hR₁_pos.le hgt.le 3
      have hR3_pos : 0 < R₁ ^ 3 := pow_pos hR₁_pos 3
      have hcU : |2 * p.1 ^ 2 / rad 0 p ^ 3| ≤ 2 * C ^ 2 / R₁ ^ 3 := by
        rw [abs_of_nonneg (by positivity)]
        have hnum : 2 * p.1 ^ 2 ≤ 2 * C ^ 2 := by nlinarith
        calc 2 * p.1 ^ 2 / rad 0 p ^ 3 ≤ 2 * C ^ 2 / rad 0 p ^ 3 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ 2 * C ^ 2 / R₁ ^ 3 := div_le_div_of_nonneg_left (by positivity) hR3_pos hR3_le
      have hcV : |2 * p.2 * p.1 / rad 0 p ^ 3| ≤ 2 * C ^ 2 / R₁ ^ 3 := by
        rw [abs_div, abs_of_pos (pow_pos hrad_pos 3), abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_nonneg hp1]
        have hnum : 2 * |p.2| * p.1 ≤ 2 * C ^ 2 := by nlinarith [abs_nonneg p.2]
        calc 2 * |p.2| * p.1 / rad 0 p ^ 3 ≤ 2 * C ^ 2 / rad 0 p ^ 3 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ 2 * C ^ 2 / R₁ ^ 3 := div_le_div_of_nonneg_left (by positivity) hR3_pos hR3_le
      have hP_le := hMP_all (cs 0 p)
      constructor
      · calc ‖w.U p - (2 * p.1 ^ 2 / rad 0 p ^ 3) •
              Matrix.vecMulVec (col_s.profile (cs 0 p)) col_s.generator‖
            ≤ ‖w.U p‖ + ‖(2 * p.1 ^ 2 / rad 0 p ^ 3) •
              Matrix.vecMulVec (col_s.profile (cs 0 p)) col_s.generator‖ := norm_sub_le _ _
          _ = ‖w.U p‖ + |2 * p.1 ^ 2 / rad 0 p ^ 3| *
              ‖Matrix.vecMulVec (col_s.profile (cs 0 p)) col_s.generator‖ := by
                rw [norm_smul, Real.norm_eq_abs]
          _ ≤ M0 + M_extra := by
                dsimp only [M_extra]; gcongr
      · calc ‖w.V p - (2 * p.2 * p.1 / rad 0 p ^ 3) •
              Matrix.vecMulVec (col_s.profile (cs 0 p)) col_s.generator‖
            ≤ ‖w.V p‖ + ‖(2 * p.2 * p.1 / rad 0 p ^ 3) •
              Matrix.vecMulVec (col_s.profile (cs 0 p)) col_s.generator‖ := norm_sub_le _ _
          _ = ‖w.V p‖ + |2 * p.2 * p.1 / rad 0 p ^ 3| *
              ‖Matrix.vecMulVec (col_s.profile (cs 0 p)) col_s.generator‖ := by
                rw [norm_smul, Real.norm_eq_abs]
          _ ≤ M0 + M_extra := by
                dsimp only [M_extra]; gcongr
  -- 2. Prove `∀ d : End, ∃ G, Tendsto (fun z => w.g (0, z)) (d.germ 0) (𝓝 G)` via `puncture_of_collar_map`.
  let G_col (r s : ℝ) : Mat :=
    stationaryGram Ω (gn.Γ s ^ 2 * r ^ 2 * gn.D (gn.Γ s * r) s)
      (fun i => gn.Γ s * r * gn.a (gn.Γ s * r) s i) (gn.f (gn.Γ s * r) s)
  have hG_cont_slice : ∀ s ∈ Icc 0 gn.L, ContinuousOn (fun r => G_col r s) (Icc 0 hd.r₀) := by
    intro s hs
    have hmap : ContinuousOn (fun r => (gn.Γ s * r, s)) (Icc 0 hd.r₀) :=
      (continuousOn_const.mul continuousOn_id).prodMk continuousOn_const
    have hmaps : MapsTo (fun r => (gn.Γ s * r, s)) (Icc 0 hd.r₀) (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) :=
      fun r hr => ⟨⟨mul_nonneg (gn.Γ_pos s).le hr.1, hd.Γr_le r hr s hs⟩, hs⟩
    have hf_s : ContinuousOn (fun r => gn.f (gn.Γ s * r) s) (Icc 0 hd.r₀) :=
      gn.f_cont.comp hmap hmaps
    have ha_s : ∀ i : Fin 2, ContinuousOn (fun r => gn.a (gn.Γ s * r) s i) (Icc 0 hd.r₀) := fun i =>
      (gn.a_cont i).comp hmap hmaps
    have hF_s : ContinuousOn (fun r => gn.F (gn.Γ s * r) s) (Icc 0 hd.r₀) :=
      gn.F_cont.comp hmap hmaps
    have hfe : ∀ a b : Fin 2, ContinuousOn (fun r => gn.f (gn.Γ s * r) s a b) (Icc 0 hd.r₀) := fun a b =>
      continuousOn_pi.mp (continuousOn_pi.mp hf_s a) b
    have hD_s : ContinuousOn (fun r => gn.D (gn.Γ s * r) s) (Icc 0 hd.r₀) := by
      unfold SmoothGaussianNullCollar.D
      exact (((ha_s 0).mul (((hfe 0 0).mul (ha_s 0)).add ((hfe 0 1).mul (ha_s 1)))).add
        ((ha_s 1).mul (((hfe 1 0).mul (ha_s 0)).add ((hfe 1 1).mul (ha_s 1))))).sub hF_s
    have hL_s : ContinuousOn (fun r => gn.Γ s ^ 2 * r ^ 2 * gn.D (gn.Γ s * r) s) (Icc 0 hd.r₀) :=
      (continuousOn_const.mul (continuousOn_id.pow 2)).mul hD_s
    have hq_s : ∀ i : Fin 2, ContinuousOn (fun r => gn.Γ s * r * gn.a (gn.Γ s * r) s i) (Icc 0 hd.r₀) :=
      fun i => (continuousOn_const.mul continuousOn_id).mul (ha_s i)
    have hN_s : ContinuousOn (fun r => Nmat (fun i => gn.Γ s * r * gn.a (gn.Γ s * r) s i)) (Icc 0 hd.r₀) := by
      refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
      fin_cases a <;> fin_cases b <;>
        simp only [Nmat, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      all_goals first | exact continuousOn_const | exact hq_s 0 | exact hq_s 1
    have hB_s : ContinuousOn (fun r => blockDiag3 (-(gn.Γ s ^ 2 * r ^ 2 * gn.D (gn.Γ s * r) s))
        (gn.f (gn.Γ s * r) s)) (Icc 0 hd.r₀) := by
      refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
      fin_cases a <;> fin_cases b <;>
        simp only [blockDiag3, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      all_goals first | exact continuousOn_const | exact hL_s.neg | exact hfe _ _
    have hNt_s : ContinuousOn (fun r => (Nmat (fun i => gn.Γ s * r * gn.a (gn.Γ s * r) s i))ᵀ) (Icc 0 hd.r₀) :=
      continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
        continuousOn_pi.mp (continuousOn_pi.mp hN_s b) a
    unfold G_col stationaryGram ghat
    exact (continuousOn_const.mul ((hN_s.mul hB_s).mul hNt_s)).mul continuousOn_const
  have hpunc := puncture_of_collar_map (gn.toNormalizedCollar hd) (gn.toNormalizedCollar_harmonic hd) w
    G_col (hG_cont_slice gn.L ⟨gn.L_pos.le, le_rfl⟩) (hG_cont_slice 0 ⟨le_rfl, gn.L_pos.le⟩)
    (fun r hr => hg_col r hr gn.L ⟨gn.L_pos.le, le_rfl⟩)
    (fun r hr => hg_col r hr 0 ⟨le_rfl, gn.L_pos.le⟩)
  exact ⟨col_s.profile, hgen ▸ hPB, hpunc⟩

end CollarPoleRegularity

end

end TruthMines.Results.VacuumBlackLensNonexistence
