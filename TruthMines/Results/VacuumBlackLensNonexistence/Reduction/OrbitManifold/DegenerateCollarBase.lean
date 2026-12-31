module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.HorizonMeridian
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.CornerCircularity
public import TruthMines.Results.VacuumBlackLensNonexistence.DegenerateHorizonLimit
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.PushUp
public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# Gaussian-Null Collar Geometry, Exact Exterior Dichotomy & Raw Metric Pullback (`DegenerateCollarBase.lean`)

Builds the core geometric foundation for `DegenerateCollarData` (Seam C1):

1. **2D Hadamard division (`hadamardDivFst`, `hadamardDivSnd`)**:
   Smooth division by `l` or `(s - s₀)` on open rectangles via `intervalIntegral_contDiffOn_open`,
   with FTC factorization, boundary evaluation, and parity preservation/reversal.
2. **Corotating flow `corotFlow` & unique past-directed null rigging vector `L_hor`**:
   Positivity `α_col S q > 0` via future-timelike curve construction into `S.exterior`, global
   smooth canonical formula for `L_hor S q` orthogonal to `T(S.H)` with `g(K_H, L_hor) = 1` and
   `g(L_hor, L_hor) = 0`, uniqueness, `U(1)²`-equivariance, and past-directedness `g(T_orient, L_hor) > 0`.
3. **Gaussian-null geodesic collar `psiGN`, `collarSec`, uniform domain `l_dom`, and exact exterior
   dichotomy**:
   Global `l < 0` exterior exclusion via Clairaut's law + `TimeOrientation.Causal.trans_chronological`,
   local diffeomorphism boxes with `O_q ∩ ∂ℰ = {l = 0}` via `S.horizon.embedded.isEmbedding`,
   uniform exterior radius `l₀_base`, `collarSec_regular_iff`, `collar_diffeo`, `collar_nhds`,
   and `sliceCollar_pole_left`/`right`.
4. **Raw 5D metric pullback `G_raw`**:
   Exact geodesic Gauss lemma (`G_raw l s 1 1 = 0`, `0 1 = 1`, `3 1 = 0`, `4 1 = 0`, `1 2 = 0`),
   horizon values at `l = 0`, degenerate `S.κ = 0` `O(l²)` vanishing of `G_raw l s 0 0` via
   `S.horizon_surfaceGravity`, and exact pole `π`-reflection parities.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens

noncomputable section

/-! ## Section 1: 2D Hadamard Division on Open Rectangles -/

section Hadamard2D

/-- Hadamard division in the first coordinate at `l = 0`:
`hadamardDivFst g l s = ∫ t in 0..1, ∂₁ g (t * l, s)`. -/
def hadamardDivFst (g : ℝ → ℝ → ℝ) (l s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * l, s) (1, 0)

theorem hadamardDivFst_smooth {a b c d : ℝ} (ha : a < 0) (hb : 0 < b)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => hadamardDivFst g p.1 p.2) (Ioo a b ×ˢ Ioo c d) := by
  intro p₀ hp₀
  rcases p₀ with ⟨l₀, s₀⟩
  rcases hp₀ with ⟨⟨hal₀, hl₀b⟩, ⟨hcs₀, hs₀d⟩⟩
  let r : ℝ := min (l₀ - a) (b - l₀) / 2
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  let rs : ℝ := min (s₀ - c) (d - s₀) / 2
  have hrs_pos : 0 < rs := by dsimp only [rs]; positivity
  let M : ℝ := max |a| |b| + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let m₀ : ℝ := min (-a) b
  have hm₀_pos : 0 < m₀ := lt_min (by linarith) hb
  let δ : ℝ := min (min r m₀) 1 / (2 * M)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let U : Set (ℝ × ℝ) := Ioo (l₀ - r) (l₀ + r) ×ˢ Ioo (s₀ - rs) (s₀ + rs)
  let V : Set ℝ := Ioo (-δ) (1 + δ)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hV_open : IsOpen V := isOpen_Ioo
  have hIcc : Icc (0 : ℝ) 1 ⊆ V := fun t ⟨ht0, ht1⟩ => ⟨by linarith, by linarith⟩
  have hp₀_U : (l₀, s₀) ∈ U := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmaps : MapsTo (fun z : (ℝ × ℝ) × ℝ => (z.2 * z.1.1, z.1.2)) (U ×ˢ V) (Ioo a b ×ˢ Ioo c d) := by
    rintro ⟨⟨l, s⟩, t⟩ ⟨⟨⟨hl1, hl2⟩, ⟨hs1, hs2⟩⟩, ⟨ht1, ht2⟩⟩
    have hl_lo : a + r < l := by
      have : r ≤ (l₀ - a) / 2 := by dsimp only [r]; linarith [min_le_left (l₀ - a) (b - l₀)]
      linarith
    have hl_hi : l < b - r := by
      have : r ≤ (b - l₀) / 2 := by dsimp only [r]; linarith [min_le_right (l₀ - a) (b - l₀)]
      linarith
    have hl_abs : |l| ≤ M := by
      have h1 : a < l := by linarith
      have h2 : l < b := by linarith
      rw [abs_le]
      constructor
      · have := neg_le_abs a; have := le_max_left |a| |b|; dsimp only [M]; linarith
      · have := le_abs_self b; have := le_max_right |a| |b|; dsimp only [M]; linarith
    have hs_mem : s ∈ Ioo c d := by
      have h1 : rs ≤ (s₀ - c) / 2 := by dsimp only [rs]; linarith [min_le_left (s₀ - c) (d - s₀)]
      have h2 : rs ≤ (d - s₀) / 2 := by dsimp only [rs]; linarith [min_le_right (s₀ - c) (d - s₀)]
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, hs_mem⟩
    by_cases ht0 : t < 0
    · have ht_abs : |t| ≤ δ := by rw [abs_of_neg ht0]; linarith
      have hprod : |t * l| ≤ m₀ / 2 := by
        rw [abs_mul]
        have h1 : |t| * |l| ≤ δ * M := mul_le_mul ht_abs hl_abs (abs_nonneg l) hδ_pos.le
        have h2 : δ * M = min (min r m₀) 1 / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
        have h3 : min (min r m₀) 1 ≤ m₀ := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      rw [abs_le] at hprod
      have hm1 : m₀ ≤ -a := min_le_left _ _
      have hm2 : m₀ ≤ b := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    · push Not at ht0
      by_cases ht1' : t ≤ 1
      · rcases le_total 0 l with hl0 | hl0
        · exact ⟨by nlinarith, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
      · push Not at ht1'
        have ht_diff : |t - 1| ≤ δ := by rw [abs_of_pos (by linarith)]; linarith
        have hprod : |(t - 1) * l| ≤ r / 2 := by
          rw [abs_mul]
          have h1 : |t - 1| * |l| ≤ δ * M := mul_le_mul ht_diff hl_abs (abs_nonneg l) hδ_pos.le
          have h2 : δ * M = min (min r m₀) 1 / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
          have h3 : min (min r m₀) 1 ≤ r := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        rw [abs_le] at hprod
        have heq : t * l = l + (t - 1) * l := by ring
        exact ⟨by linarith, by linarith⟩
  have hfd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) p (1, 0))
      (Ioo a b ×ˢ Ioo c d) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) (m := ∞) (by simp))
  have hmap_sm : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => (z.2 * z.1.1, z.1.2)) :=
    (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p t =>
    fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) (t * p.1, p.2) (1, 0)
  have hF_sm : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => F z.1 z.2) (U ×ˢ V) :=
    hfd.comp hmap_sm.contDiffOn hmaps
  have hint := (intervalIntegral_contDiffOn_open hU_open hV_open hIcc hF_sm).1
  exact (hint.contDiffAt (hU_open.mem_nhds hp₀_U)).contDiffWithinAt

theorem hadamardDivFst_mul {a b c d : ℝ} (ha : a < 0) (hb : 0 < b)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    {l s : ℝ} (hl : l ∈ Ioo a b) (hs : s ∈ Ioo c d) (h0 : g 0 s = 0) :
    l * hadamardDivFst g l s = g l s := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t * l, s) ∈ Ioo a b ×ˢ Ioo c d := fun t ⟨ht0, ht1⟩ => by
    refine ⟨?_, hs⟩
    rcases le_total 0 l with hl0 | hl0
    · exact ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
    · exact ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ => g (τ * l) s)
        (l * fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * l, s) (1, 0)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hgd : DifferentiableAt ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * l, s) :=
      (hg.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hmem t ht))).differentiableAt (by simp)
    have hpath : HasDerivAt (fun τ : ℝ => (τ * l, s)) (l, (0 : ℝ)) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const l).prodMk (hasDerivAt_const t s)
    have hcomp := hgd.hasFDerivAt.comp_hasDerivAt t hpath
    have hlin : fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * l, s) (l, (0 : ℝ)) =
        l * fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * l, s) (1, 0) := by
      have hvec : (l, (0 : ℝ)) = l • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hvec, map_smul, smul_eq_mul]
    rwa [hlin] at hcomp
  have hcont : ContinuousOn (fun t : ℝ => l * fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * l, s) (1, 0))
      (Icc 0 1) := by
    have hfd := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) (m := ∞) (by simp))
    have hpath : ContinuousOn (fun t : ℝ => (t * l, s)) (Icc 0 1) :=
      (continuousOn_id.mul continuousOn_const).prodMk continuousOn_const
    exact continuousOn_const.mul (hfd.continuousOn.comp hpath hmem)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at hint
  simp only [one_mul, zero_mul, h0, sub_zero] at hint
  exact hint

theorem hadamardDivFst_zero (g : ℝ → ℝ → ℝ) (s : ℝ) :
    hadamardDivFst g 0 s = fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (0, s) (1, 0) := by
  simp [hadamardDivFst]

theorem hadamardDivFst_parity_snd {a b c d : ℝ} (ha : a < 0) (hb : 0 < b)
    {g : ℝ → ℝ → ℝ} {s₁ s₂ σ : ℝ} (hs₁ : s₁ ∈ Ioo c d) (hs₂ : s₂ ∈ Ioo c d)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    (hpar : ∀ l ∈ Ioo a b, g l s₁ = σ * g l s₂) {l : ℝ} (hl : l ∈ Ioo a b) :
    hadamardDivFst g l s₁ = σ * hadamardDivFst g l s₂ := by
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * l, s₁) (1, 0) =
        σ * fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * l, s₂) (1, 0) := by
    intro t ⟨ht0, ht1⟩
    have htl : t * l ∈ Ioo a b := by
      rcases le_total 0 l with hl0 | hl0
      · exact ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
      · exact ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
    have hev : (fun τ => g τ s₁) =ᶠ[𝓝 (t * l)] (fun τ => σ * g τ s₂) := by
      filter_upwards [isOpen_Ioo.mem_nhds htl] with τ hτ
      exact hpar τ hτ
    have hd1 : HasDerivAt (fun τ => g τ s₁)
        (fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * l, s₁) (1, 0)) (t * l) := by
      have hmem1 : (t * l, s₁) ∈ Ioo a b ×ˢ Ioo c d := ⟨htl, hs₁⟩
      have hgd := (hg.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem1)).differentiableAt (by simp)
      exact hgd.hasFDerivAt.comp_hasDerivAt (t * l)
        ((hasDerivAt_id' (t * l)).prodMk (hasDerivAt_const (t * l) s₁))
    have hd2 : HasDerivAt (fun τ => σ * g τ s₂)
        (σ * fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * l, s₂) (1, 0)) (t * l) := by
      have hmem2 : (t * l, s₂) ∈ Ioo a b ×ˢ Ioo c d := ⟨htl, hs₂⟩
      have hgd := (hg.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem2)).differentiableAt (by simp)
      exact (hgd.hasFDerivAt.comp_hasDerivAt (t * l)
        ((hasDerivAt_id' (t * l)).prodMk (hasDerivAt_const (t * l) s₂))).const_mul σ
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  unfold hadamardDivFst
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact hder t ht

theorem hadamardDivFst_parity_fst {a b c d : ℝ} (_ha : a < 0) (_hb : 0 < b)
    {g : ℝ → ℝ → ℝ} {ε σ : ℝ} (_hε : 0 < ε) (hεa : -ε ≥ a) (hεb : ε ≤ b)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    {s : ℝ} (hs : s ∈ Ioo c d)
    (hpar : ∀ x, |x| < ε → g (-x) s = σ * g x s) {x : ℝ} (hx : |x| < ε) :
    hadamardDivFst g (-x) s = (-σ) * hadamardDivFst g x s := by
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * (-x), s) (1, 0) =
        (-σ) * fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * x, s) (1, 0) := by
    intro t ⟨ht0, ht1⟩
    have htx_abs : |t * x| < ε := by
      rw [abs_mul, abs_of_nonneg ht0]
      calc t * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg x)
        _ = |x| := one_mul _
        _ < ε := hx
    have htx_mem : t * x ∈ Ioo a b := by
      rw [abs_lt] at htx_abs; exact ⟨by linarith, by linarith⟩
    have hntx_mem : -(t * x) ∈ Ioo a b := by
      rw [abs_lt] at htx_abs; exact ⟨by linarith, by linarith⟩
    have hev : (fun τ => g (-τ) s) =ᶠ[𝓝 (t * x)] (fun τ => σ * g τ s) := by
      filter_upwards [(isOpen_Ioo (a := -ε) (b := ε)).mem_nhds (abs_lt.mp htx_abs)] with τ hτ
      exact hpar τ (abs_lt.mpr hτ)
    have hd1 : HasDerivAt (fun τ => g (-τ) s)
        (-(fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (-(t * x), s) (1, 0))) (t * x) := by
      have hmem1 : (-(t * x), s) ∈ Ioo a b ×ˢ Ioo c d := ⟨hntx_mem, hs⟩
      have hgd := (hg.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem1)).differentiableAt (by simp)
      have hpath : HasDerivAt (fun τ : ℝ => (-τ, s)) ((-1 : ℝ), (0 : ℝ)) (t * x) :=
        (hasDerivAt_id' (t * x)).neg.prodMk (hasDerivAt_const (t * x) s)
      have hcomp := hgd.hasFDerivAt.comp_hasDerivAt (t * x) hpath
      have hneg : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rwa [hneg, map_neg] at hcomp
    have hd2 : HasDerivAt (fun τ => σ * g τ s)
        (σ * fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (t * x, s) (1, 0)) (t * x) := by
      have hmem2 : (t * x, s) ∈ Ioo a b ×ˢ Ioo c d := ⟨htx_mem, hs⟩
      have hgd := (hg.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem2)).differentiableAt (by simp)
      exact (hgd.hasFDerivAt.comp_hasDerivAt (t * x)
        ((hasDerivAt_id' (t * x)).prodMk (hasDerivAt_const (t * x) s))).const_mul σ
    have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    have hm : t * (-x) = -(t * x) := by ring
    rw [hm]; linarith
  unfold hadamardDivFst
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact hder t ht

/-- Hadamard division in the second coordinate at `s = s₀`:
`hadamardDivSnd s₀ g l s = ∫ t in 0..1, ∂₂ g (l, s₀ + t * (s - s₀))`. -/
def hadamardDivSnd (s₀ : ℝ) (g : ℝ → ℝ → ℝ) (l s : ℝ) : ℝ :=
  hadamardDivFst (fun u l' => g l' (s₀ + u)) (s - s₀) l

theorem hadamardDivSnd_smooth {a b c d s₀ : ℝ} (hs₀ : s₀ ∈ Ioo c d)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => hadamardDivSnd s₀ g p.1 p.2) (Ioo a b ×ˢ Ioo c d) := by
  let g_tilde : ℝ → ℝ → ℝ := fun u l' => g l' (s₀ + u)
  have hg_tilde : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g_tilde p.1 p.2) (Ioo (c - s₀) (d - s₀) ×ˢ Ioo a b) := by
    have haff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, s₀ + p.1)) :=
      contDiff_snd.prodMk (contDiff_const.add contDiff_fst)
    exact hg.comp haff.contDiffOn fun ⟨u, l⟩ ⟨⟨hu1, hu2⟩, hl⟩ => ⟨hl, ⟨by linarith, by linarith⟩⟩
  have hdiv := hadamardDivFst_smooth (a := c - s₀) (b := d - s₀) (c := a) (d := b)
    (by linarith [hs₀.1]) (by linarith [hs₀.2]) hg_tilde
  have haff2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 - s₀, p.1)) :=
    (contDiff_snd.sub contDiff_const).prodMk contDiff_fst
  exact hdiv.comp haff2.contDiffOn fun ⟨l, s⟩ ⟨hl, ⟨hs1, hs2⟩⟩ => ⟨⟨by linarith, by linarith⟩, hl⟩

theorem hadamardDivSnd_mul {a b c d s₀ : ℝ} (hs₀ : s₀ ∈ Ioo c d)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    {l s : ℝ} (hl : l ∈ Ioo a b) (hs : s ∈ Ioo c d) (h0 : g l s₀ = 0) :
    (s - s₀) * hadamardDivSnd s₀ g l s = g l s := by
  let g_tilde : ℝ → ℝ → ℝ := fun u l' => g l' (s₀ + u)
  have hg_tilde : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g_tilde p.1 p.2) (Ioo (c - s₀) (d - s₀) ×ˢ Ioo a b) := by
    have haff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, s₀ + p.1)) :=
      contDiff_snd.prodMk (contDiff_const.add contDiff_fst)
    exact hg.comp haff.contDiffOn fun ⟨u, l'⟩ ⟨⟨hu1, hu2⟩, hl'⟩ => ⟨hl', ⟨by linarith, by linarith⟩⟩
  have h := hadamardDivFst_mul (a := c - s₀) (b := d - s₀) (c := a) (d := b)
    (by linarith [hs₀.1]) (by linarith [hs₀.2]) hg_tilde
    (l := s - s₀) (s := l) ⟨by linarith [hs.1], by linarith [hs.2]⟩ hl (by simpa [g_tilde] using h0)
  simpa [hadamardDivSnd, g_tilde] using h

theorem hadamardDivSnd_parity {a b c d s₀ ε σ : ℝ} (_hs₀ : s₀ ∈ Ioo c d) (hε : 0 < ε)
    (hεc : c ≤ s₀ - ε) (hεd : s₀ + ε ≤ d)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    {l : ℝ} (hl : l ∈ Ioo a b)
    (hpar : ∀ t, |t| < ε → g l (s₀ - t) = σ * g l (s₀ + t)) {t : ℝ} (ht : |t| < ε) :
    hadamardDivSnd s₀ g l (s₀ - t) = (-σ) * hadamardDivSnd s₀ g l (s₀ + t) := by
  let g_tilde : ℝ → ℝ → ℝ := fun u l' => g l' (s₀ + u)
  have hg_tilde : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g_tilde p.1 p.2) (Ioo (c - s₀) (d - s₀) ×ˢ Ioo a b) := by
    have haff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, s₀ + p.1)) :=
      contDiff_snd.prodMk (contDiff_const.add contDiff_fst)
    exact hg.comp haff.contDiffOn fun ⟨u, l'⟩ ⟨⟨hu1, hu2⟩, hl'⟩ => ⟨hl', ⟨by linarith, by linarith⟩⟩
  have h := hadamardDivFst_parity_fst (a := c - s₀) (b := d - s₀) (c := a) (d := b)
    (by linarith) (by linarith) hε (by linarith) (by linarith) hg_tilde hl
    (fun u hu => by simpa [g_tilde, sub_eq_add_neg] using hpar u hu) ht
  simpa [hadamardDivSnd, g_tilde, sub_eq_add_neg] using h

end Hadamard2D

/-! ## Section 2: Corotating Flow & Canonical Past-Directed Null Rigging `L_hor` -/

section CorotatingAndRigging

attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- Corotating Killing isometry flow generated by `K_H = T + Ω₁ Φ₁ + Ω₂ Φ₂`. -/
def corotFlow (S : SmoothVacuumBlackHoleExterior) (v : ℝ) (p : S.M) : S.M :=
  S.stationFlow v (S.axialFlow (S.Ω₁ * v) (S.Ω₂ * v) p)

theorem corotFlow_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun z : ℝ × S.M => corotFlow S z.1 z.2) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × S.M => S.Ω₁ * z.1) :=
    (contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × S.M => S.Ω₂ * z.1) :=
    (contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst
  have hax : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun z : ℝ × S.M => S.axialFlow (S.Ω₁ * z.1) (S.Ω₂ * z.1) z.2) :=
    S.axial_smooth.comp ((h1.prodMk h2).prodMk contMDiff_snd)
  exact S.station_smooth.comp (contMDiff_fst.prodMk hax)

theorem corotFlow_contMDiff (S : SmoothVacuumBlackHoleExterior) (v : ℝ) :
    ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (corotFlow S v) :=
  (corotFlow_smooth S).comp (contMDiff_const.prodMk contMDiff_id)

theorem corotFlow_zero (S : SmoothVacuumBlackHoleExterior) (p : S.M) :
    corotFlow S 0 p = p := by
  simp [corotFlow, S.axial_zero, S.station_zero]

theorem corotFlow_add (S : SmoothVacuumBlackHoleExterior) (v₁ v₂ : ℝ) (p : S.M) :
    corotFlow S (v₁ + v₂) p = corotFlow S v₁ (corotFlow S v₂ p) := by
  simp only [corotFlow, mul_add, S.station_add, S.axial_add, S.flow_comm]

theorem corotFlow_neg_cancel (S : SmoothVacuumBlackHoleExterior) (v : ℝ) (p : S.M) :
    corotFlow S (-v) (corotFlow S v p) = p := by
  rw [← corotFlow_add, neg_add_cancel, corotFlow_zero]

theorem corotFlow_comm_axial (S : SmoothVacuumBlackHoleExterior) (v θ₁ θ₂ : ℝ) (p : S.M) :
    corotFlow S v (S.axialFlow θ₁ θ₂ p) = S.axialFlow θ₁ θ₂ (corotFlow S v p) := by
  simp only [corotFlow, S.flow_comm, ← S.axial_add, add_comm]

theorem corotFlow_isom (S : SmoothVacuumBlackHoleExterior) (v : ℝ) (p : S.M)
    (u w : TangentSpace 𝓘(ℝ, Coord5) p) :
    S.g.form (corotFlow S v p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (corotFlow S v) p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (corotFlow S v) p w) = S.g.form p u w := by
  have hcomp : corotFlow S v = S.stationFlow v ∘ S.axialFlow (S.Ω₁ * v) (S.Ω₂ * v) := rfl
  rw [hcomp]
  have hd1 := (stationFlow_contMDiff S v).mdifferentiable (by simp)
    (S.axialFlow (S.Ω₁ * v) (S.Ω₂ * v) p)
  have hd2 := (axialFlow_contMDiff S (S.Ω₁ * v) (S.Ω₂ * v)).mdifferentiable (by simp) p
  rw [mfderiv_comp_apply p hd1 hd2 u, mfderiv_comp_apply p hd1 hd2 w]
  exact (S.station_isom v _ _ _).trans (S.axial_isom (S.Ω₁ * v) (S.Ω₂ * v) p u w)

def corotFlowHomeo (S : SmoothVacuumBlackHoleExterior) (v : ℝ) : S.M ≃ₜ S.M where
  toFun := corotFlow S v
  invFun := corotFlow S (-v)
  left_inv p := corotFlow_neg_cancel S v p
  right_inv p := by rw [← corotFlow_add, add_neg_cancel, corotFlow_zero]
  continuous_toFun := (corotFlow_contMDiff S v).continuous
  continuous_invFun := (corotFlow_contMDiff S (-v)).continuous

theorem corotFlow_preserves_timeOrient (S : SmoothVacuumBlackHoleExterior) (v : ℝ) (p : S.M) :
    S.g.form (corotFlow S v p) (S.timeOrient.field (corotFlow S v p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (corotFlow S v) p (S.timeOrient.field p)) < 0 :=
  isometry_family_preserves_timeOrient S (corotFlow S) (corotFlow_smooth S) (corotFlow_zero S)
    (corotFlow_isom S) v p

theorem corotFlow_mem_exterior (S : SmoothVacuumBlackHoleExterior) (v : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) : corotFlow S v p ∈ S.exterior :=
  stationFlow_mem_exterior S v (axialFlow_mem_exterior S (S.Ω₁ * v) (S.Ω₂ * v) hp)

theorem corotFlow_horizon (S : SmoothVacuumBlackHoleExterior) (v : ℝ) (q : S.H) :
    corotFlow S v (S.horizonEmb q) = S.horizon.map (v, axialH S (S.Ω₁ * v) (S.Ω₂ * v) q) := by
  rw [S.horizon_map_eq, horizonEmb_axialH]; rfl

theorem corotFlow_geodesic_naturality (S : SmoothVacuumBlackHoleExterior) (v : ℝ) :
    let e := corotFlowHomeo S v
    (∀ u : TangentBundle 𝓘(ℝ, Coord5) S.M,
      geodesicTimeDomain (DM S) (DM_smooth S) (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e u) =
        geodesicTimeDomain (DM S) (DM_smooth S) u) ∧
    (∀ (u : TangentBundle 𝓘(ℝ, Coord5) S.M) {t : ℝ},
      t ∈ geodesicTimeDomain (DM S) (DM_smooth S) u →
      maximalGeodesic (DM S) (DM_smooth S) (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e u) t =
        corotFlow S v (maximalGeodesic (DM S) (DM_smooth S) u t)) ∧
    (∀ u : TangentBundle 𝓘(ℝ, Coord5) S.M,
      tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e u ∈ exponentialDomain (DM S) (DM_smooth S) ↔
        u ∈ exponentialDomain (DM S) (DM_smooth S)) ∧
    (∀ u : TangentBundle 𝓘(ℝ, Coord5) S.M,
      u ∈ exponentialDomain (DM S) (DM_smooth S) →
      exponential (DM S) (DM_smooth S) (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e u) =
        corotFlow S v (exponential (DM S) (DM_smooth S) u)) :=
  isometry_geodesic_naturality S.g.toPseudoRiemannianMetric (DM_smooth S) (DM_compatible S)
    (DM_torsion S) (corotFlowHomeo S v)
    (corotFlow_contMDiff S v) (corotFlow_contMDiff S (-v)) (corotFlow_isom S v)

private lemma tangentSpaceCast_apply_eq {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {p q : M} (hpq : p = q)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    (tangentSpaceCast 𝓘(ℝ, E) p q v : E) = (v : E) := by
  subst hpq; rfl

private lemma mfderiv_congr_of_eventuallyEq_apply
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f g : M → N} {x : M} (hev : f =ᶠ[𝓝 x] g) (v : TangentSpace 𝓘(ℝ, E) x) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v : F) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x v : F) := by
  have h := congrArg (fun L => L v) (hev.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)))
  exact h.trans (tangentSpaceCast_apply_eq hev.self_of_nhds.symm _)

private lemma bijective_mfderiv_congr_of_eventuallyEq
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f g : M → N} {x : M} (hev : f =ᶠ[𝓝 x] g) :
    Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) ↔
    Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x) := by
  rw [hev.mfderiv_eq]
  have hb := (tangentSpaceCast 𝓘(ℝ, F) (g x) (f x)).bijective
  exact ⟨fun h => ⟨fun a b hab => h.1 (by simp [hab]), fun y => by
    obtain ⟨x', hx'⟩ := h.2 (tangentSpaceCast 𝓘(ℝ, F) (g x) (f x) y)
    exact ⟨x', hb.1 hx'⟩⟩,
    fun h => hb.comp h⟩

private theorem contMDiff_toHC_fst (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞ (fun t : ℝ => horizonMk S t q) :=
  horizonCylinder_mk_contMDiff S contDiff_id contMDiff_const

private theorem mfderiv_toHC_fst (S : SmoothVacuumBlackHoleExterior) (q : S.H) (t a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun τ : ℝ => horizonMk S τ q) t a =
      (a, (0 : Vec3)) := by
  have hp := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Vec3))
    (f := (id : ℝ → ℝ)) (g := fun _ : ℝ => q) (x := t)
    (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))) (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)))
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (fun τ : ℝ => (τ, q)) t a =
      (a, (0 : Vec3)) := by
    rw [mfderiv_id, mfderiv_const] at hp
    exact (congrArg (fun L => L a) hp).trans (Prod.ext rfl rfl)
  rw [← modelWithCornersSelf_prod] at h1
  exact h1

private theorem contMDiff_toHC_snd (S : SmoothVacuumBlackHoleExterior) (t : ℝ) :
    ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ × Vec3) ∞ (fun r : S.H => horizonMk S t r) := by
  have h : ContMDiff 𝓘(ℝ, Vec3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) ∞ (fun r : S.H => (t, r)) :=
    contMDiff_const.prodMk contMDiff_id
  rw [← modelWithCornersSelf_prod] at h
  exact h

private theorem mfderiv_toHC_snd (S : SmoothVacuumBlackHoleExterior) (t : ℝ) (q : S.H)
    (w : TangentSpace 𝓘(ℝ, Vec3) q) :
    mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ × Vec3) (fun r : S.H => horizonMk S t r) q w =
      ((0 : ℝ), w) := by
  have hp := mfderiv_prodMk (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Vec3))
    (f := fun _ : S.H => t) (g := (id : S.H → S.H)) (x := q)
    (mdifferentiableAt_const (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, ℝ))) (mdifferentiableAt_id (I := 𝓘(ℝ, Vec3)))
  have h1 : mfderiv 𝓘(ℝ, Vec3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (fun r : S.H => (t, r)) q w =
      ((0 : ℝ), w) := by
    rw [mfderiv_const, mfderiv_id] at hp
    exact (congrArg (fun L => L w) hp).trans (Prod.ext rfl rfl)
  rw [← modelWithCornersSelf_prod] at h1
  exact h1

/-- Product-map differential helper: for `F : ℝ × S.M → S.M` with `F (0, q) = q` and a smooth curve
`γ : ℝ → S.M` with `γ 0 = p`, `(t ↦ F (t, γ t))'(0) = (t ↦ F (t, p))'(0) + γ'(0)`. -/
theorem mfderiv_flow_curve_zero {S : SmoothVacuumBlackHoleExterior} {F : ℝ × S.M → S.M}
    (hF_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ F)
    (hF_zero : ∀ q, F (0, q) = q) {γ : ℝ → S.M} {p : S.M}
    (hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ 0) (hγ0 : γ 0 = p)
    (v₁ v₂ : TangentSpace 𝓘(ℝ, Coord5) p)
    (hv₁ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F (t, p)) 0 (1 : ℝ) = v₁)
    (hv₂ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = v₂) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F (t, γ t)) 0 (1 : ℝ) = v₁ + v₂ := by
  subst hγ0
  let p := γ 0
  have hdF : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F ((0 : ℝ), p) :=
    (hF_sm.contMDiffAt).mdifferentiableAt (by simp)
  have hd_pair : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun t : ℝ => (t, γ t)) 0 :=
    (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))).prodMk (hγ_sm.mdifferentiableAt (by simp))
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))
    (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ) hdF hd_pair (1 : ℝ)
  have hpair_v : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun t : ℝ => (t, γ t)) 0 (1 : ℝ) =
      ((1 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) := by
    have hp := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
      (f := (id : ℝ → ℝ)) (g := γ) (x := (0 : ℝ))
      (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))) (hγ_sm.mdifferentiableAt (by simp))
    rw [mfderiv_id] at hp
    exact (congrArg (fun L => L (1 : ℝ)) hp).trans (Prod.ext rfl rfl)
  have hdecomp : (((1 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) :
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) ((0 : ℝ), p)) =
      ((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, Coord5) p)) +
      ((0 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) :=
    Prod.ext (by simp) (by simp)
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F ((0 : ℝ), p)
      ((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, Coord5) p)) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t : ℝ => F (t, p)) 0 (1 : ℝ) := by
    have hd_l : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun t : ℝ => (t, p)) (0 : ℝ) :=
      (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))).prodMk (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)))
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))
      (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ) hdF hd_l (1 : ℝ)
    have hp := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
      (f := (id : ℝ → ℝ)) (g := fun _ : ℝ => p) (x := (0 : ℝ))
      (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))) (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)))
    have ha : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun t : ℝ => (t, p)) (0 : ℝ) (1 : ℝ) =
        ((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, Coord5) p)) := by
      rw [mfderiv_id, mfderiv_const] at hp
      exact (congrArg (fun L => L (1 : ℝ)) hp).trans (Prod.ext rfl rfl)
    rw [ha] at hc
    exact hc.symm
  have h2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F ((0 : ℝ), p)
      ((0 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) := by
    have hd_r : MDifferentiableAt 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))
        (fun q : S.M => ((0 : ℝ), q)) p :=
      (mdifferentiableAt_const (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ))).prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, Coord5)))
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))
      (I'' := 𝓘(ℝ, Coord5)) p hdF hd_r (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ))
    have hfun : F ∘ (fun q : S.M => ((0 : ℝ), q)) = id := funext hF_zero
    have hp := mfderiv_prodMk (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
      (f := fun _ : S.M => (0 : ℝ)) (g := (id : S.M → S.M)) (x := p)
      (mdifferentiableAt_const (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ))) (mdifferentiableAt_id (I := 𝓘(ℝ, Coord5)))
    have ha : mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun q : S.M => ((0 : ℝ), q)) p
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) =
        ((0 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) := by
      rw [mfderiv_const, mfderiv_id] at hp
      exact (congrArg (fun L => L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ))) hp).trans (Prod.ext rfl rfl)
    rw [hfun, mfderiv_id, ha] at hc
    simpa using hc.symm
  have hmain : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F (t, γ t)) 0 (1 : ℝ) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F ((0 : ℝ), p)
        (((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, Coord5) p)) +
          ((0 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ))) := by
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (F ∘ fun t : ℝ => (t, γ t)) 0 (1 : ℝ) = _
    rw [hcomp, hpair_v, hdecomp]
  have h1' : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F ((0 : ℝ), p)
      ((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, Coord5) p)) = v₁ := h1.trans hv₁
  have h2' : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F ((0 : ℝ), p)
      ((0 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) = v₂ := h2.trans hv₂
  rw [hmain, map_add, h1', h2']

/-- Generator of any 1-parameter axial flow `θ ↦ S.axialFlow (a * θ) (b * θ) p` at `θ = 0`. -/
theorem mfderiv_axialFlow_lincomb (S : SmoothVacuumBlackHoleExterior) (a b : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow (a * θ) (b * θ) p) 0 (1 : ℝ) =
      a • S.Φ₁ p + b • S.Φ₂ p := by
  have hsplit : (fun θ : ℝ => S.axialFlow (a * θ) (b * θ) p) =
      fun θ => S.axialFlow (a * θ) 0 (S.axialFlow 0 (b * θ) p) := by
    funext θ; rw [← S.axial_add]; simp
  rw [hsplit]
  have hF1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun z : ℝ × S.M => S.axialFlow (a * z.1) 0 z.2) :=
    S.axial_smooth.comp ((((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_const).prodMk contMDiff_snd)
  have hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun θ : ℝ => S.axialFlow 0 (b * θ) p) 0 :=
    (S.axial_smooth.comp ((contMDiff_const.prodMk (contDiff_const.mul contDiff_id).contMDiff).prodMk
      contMDiff_const)).contMDiffAt
  have ha1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow (a * θ) 0 p) 0 (1 : ℝ) =
      a • S.Φ₁ p := by
    rw [S.Φ₁_gen]
    have hd1 := (axialFlow_orbit₁_contMDiff S p).mdifferentiable (by simp) (0 : ℝ)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => a * θ) 0 :=
      ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun θ : ℝ => a * θ)).contMDiff).mdifferentiable (by simp) 0
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ)
      (by simpa using hd1) hd2 (1 : ℝ)
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => a * θ) (0 : ℝ) (1 : ℝ) = a := by
      rw [(((hasDerivAt_id' (0 : ℝ)).const_mul a).hasFDerivAt.hasMFDerivAt).mfderiv]
      change (1 : ℝ) • (a * 1) = a; ring
    have haux : ∀ {t : ℝ} (ht : t = 0) {v : ℝ} (hv : a = v),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ 0 p) t v =
          a • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ) := by
      rintro _ rfl _ rfl
      conv_lhs => rw [show (a : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = a • (1 : ℝ) by simp]
      rw [map_smul]
    exact hc.trans (haux (mul_zero a) hm.symm)
  have ha2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow 0 (b * θ) p) 0 (1 : ℝ) =
      b • S.Φ₂ p := by
    rw [S.Φ₂_gen]
    have hd1 := (axialFlow_orbit₂_contMDiff S p).mdifferentiable (by simp) (0 : ℝ)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => b * θ) 0 :=
      ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun θ : ℝ => b * θ)).contMDiff).mdifferentiable (by simp) 0
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ)
      (by simpa using hd1) hd2 (1 : ℝ)
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => b * θ) (0 : ℝ) (1 : ℝ) = b := by
      rw [(((hasDerivAt_id' (0 : ℝ)).const_mul b).hasFDerivAt.hasMFDerivAt).mfderiv]
      change (1 : ℝ) • (b * 1) = b; ring
    have haux : ∀ {t : ℝ} (ht : t = 0) {v : ℝ} (hv : b = v),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow 0 θ p) t v =
          b • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ) := by
      rintro _ rfl _ rfl
      conv_lhs => rw [show (b : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = b • (1 : ℝ) by simp]
      rw [map_smul]
    exact hc.trans (haux (mul_zero b) hm.symm)
  exact mfderiv_flow_curve_zero hF1 (fun q => by simp [S.axial_zero]) hγ2 (by simp [S.axial_zero])
    (a • S.Φ₁ p) (b • S.Φ₂ p) ha1 ha2

theorem corotFlow_gen (S : SmoothVacuumBlackHoleExterior) (p : S.M) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun v => corotFlow S v p) 0 (1 : ℝ) = S.horizon.generator p := by
  have hax_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞
      (fun v => S.axialFlow (S.Ω₁ * v) (S.Ω₂ * v) p) 0 := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : ℝ => S.Ω₁ * v) := (contDiff_const.mul contDiff_id).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : ℝ => S.Ω₂ * v) := (contDiff_const.mul contDiff_id).contMDiff
    exact (S.axial_smooth.comp ((h1.prodMk h2).prodMk contMDiff_const)).contMDiffAt
  have hax0 : S.axialFlow (S.Ω₁ * 0) (S.Ω₂ * 0) p = p := by simp [S.axial_zero]
  have h1 := mfderiv_flow_curve_zero S.station_smooth S.station_zero hax_sm hax0
    (S.T p) (S.Ω₁ • S.Φ₁ p + S.Ω₂ • S.Φ₂ p) (S.T_gen p).symm (mfderiv_axialFlow_lincomb S S.Ω₁ S.Ω₂ p)
  rw [S.horizon_generator_eq, add_assoc]
  exact h1

theorem horizon_generator_killing (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5).tangent ∞ (T% S.horizon.generator) ∧
    ∀ (p : S.M) (v : TangentSpace 𝓘(ℝ, Coord5) p),
      S.g.form p (DM S S.horizon.generator p v) v = 0 := by
  have hk := killing_of_isometry_flow S.g.toPseudoRiemannianMetric (DM_compatible S) (DM_torsion S)
    (corotFlow S) (corotFlow_smooth S) (corotFlow_zero S) (corotFlow_isom S)
  have heq : (fun p => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun v => corotFlow S v p) 0 (1 : ℝ)) =
      S.horizon.generator := funext (corotFlow_gen S)
  rwa [heq] at hk

theorem Φ₁_killing_DM (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5).tangent ∞ (T% S.Φ₁) ∧
    ∀ (p : S.M) (v : TangentSpace 𝓘(ℝ, Coord5) p), S.g.form p (DM S S.Φ₁ p v) v = 0 := by
  have hk := killing_of_isometry_flow S.g.toPseudoRiemannianMetric (DM_compatible S) (DM_torsion S)
    (fun θ p => S.axialFlow θ 0 p)
    (S.axial_smooth.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd))
    S.axial_zero (fun θ p u v => S.axial_isom θ 0 p u v)
  have heq : (fun p => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ)) = S.Φ₁ :=
    funext fun p => (S.Φ₁_gen p).symm
  rwa [heq] at hk

theorem Φ₂_killing_DM (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5).tangent ∞ (T% S.Φ₂) ∧
    ∀ (p : S.M) (v : TangentSpace 𝓘(ℝ, Coord5) p), S.g.form p (DM S S.Φ₂ p v) v = 0 := by
  have hk := killing_of_isometry_flow S.g.toPseudoRiemannianMetric (DM_compatible S) (DM_torsion S)
    (fun θ p => S.axialFlow 0 θ p)
    (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd))
    S.axial_zero (fun θ p u v => S.axial_isom 0 θ p u v)
  have heq : (fun p => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ)) = S.Φ₂ :=
    funext fun p => (S.Φ₂_gen p).symm
  rwa [heq] at hk

theorem mfderiv_axialFlow_generator (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.horizon.generator p) =
      S.horizon.generator (S.axialFlow θ₁ θ₂ p) := by
  rw [S.horizon_generator_eq, S.horizon_generator_eq, map_add, map_add, map_smul, map_smul,
    mfderiv_axialFlow_T, mfderiv_axialFlow_Φ₁, mfderiv_axialFlow_Φ₂]

theorem horizonEmb_tangent_orth_generator (S : SmoothVacuumBlackHoleExterior) (q : S.H)
    (w : TangentSpace 𝓘(ℝ, Vec3) q) :
    S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w) = 0 := by
  have h0 : S.horizon.map (horizonMk S 0 q) = S.horizonEmb q := by
    simp [horizonMk, S.horizon_map_eq, S.station_zero]
  have hfun : S.horizonEmb = S.horizon.map ∘ fun r : S.H => horizonMk S 0 r := by
    funext r; simp [horizonMk, S.horizon_map_eq, S.station_zero]
  have hcomp : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w =
      mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (horizonMk S 0 q) ((0 : ℝ), w) := by
    rw [hfun]
    have hd1 := S.horizon.embedded.contMDiff.mdifferentiable (by simp) (horizonMk S 0 q)
    have hd2 := (contMDiff_toHC_snd S 0).mdifferentiable (by simp) q
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5))
      q hd1 hd2 w
    rw [mfderiv_toHC_snd S 0 q w] at hc
    exact hc
  have hmem : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (horizonMk S 0 q) ((0 : ℝ), w) ∈
      S.horizon.tangent (horizonMk S 0 q) := ⟨((0 : ℝ), w), rfl⟩
  have hnorm := (S.horizon.tangent_iff_normal (horizonMk S 0 q)
    (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (horizonMk S 0 q) ((0 : ℝ), w))).mp hmem
  rw [hcomp]
  have haux : ∀ {p : S.M} (hp : S.horizon.map (horizonMk S 0 q) = p) (v : Coord5),
      S.g.form (S.horizon.map (horizonMk S 0 q)) (S.horizon.generator (S.horizon.map (horizonMk S 0 q))) v = 0 →
      S.g.form p (S.horizon.generator p) v = 0 := by rintro _ rfl _ h; exact h
  exact haux h0 _ hnorm

/-- Outward radial collar tangent vector at `S.horizonEmb q` pointing into `S.exterior`. -/
def N_col (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb q) :=
  mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, q) ((1 : ℝ), (0 : Vec3))

/-- Inner product `g(K_H, N_col)` along the horizon cross-section `S.H`. -/
def α_col (S : SmoothVacuumBlackHoleExterior) (q : S.H) : ℝ :=
  S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q)) (N_col S q)

/-- In signature `(-, +, +, +, +)`, the outward spacelike collar vector `N_col` pointing into `ℰ`
has strictly positive pairing `g(K_H, N_col) > 0` with the future-directed null generator `K_H`. -/
theorem α_col_pos (S : SmoothVacuumBlackHoleExterior) (q : S.H) : 0 < α_col S q := by
  have hne : α_col S q ≠ 0 := S.sliceCollar_transverse q
  by_contra hle; push Not at hle
  have hα_neg : α_col S q < 0 := lt_of_le_of_ne hle hne
  let p := S.horizonEmb q
  have hp_map : S.horizon.map (0, q) = p := by simp [p, S.horizon_map_eq, S.station_zero]
  have hK_null : S.g.form p (S.horizon.generator p) (S.horizon.generator p) = 0 := by
    rw [← hp_map]; exact S.horizon.generator_null (0, q)
  have hK_fut : S.g.form p (S.timeOrient.field p) (S.horizon.generator p) < 0 := by
    rw [← hp_map]; exact S.horizon_generator_future (0, q)
  let N := N_col S q
  let gNN := S.g.form p N N
  let gTN := S.g.form p (S.timeOrient.field p) N
  let gTK := S.g.form p (S.timeOrient.field p) (S.horizon.generator p)
  let C : ℝ := max ((|gNN| + 1) / (2 * (-α_col S q))) ((|gTN| + 1) / (-gTK)) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ (|gNN| + 1) / (2 * (-α_col S q)) := div_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ (|gTN| + 1) / (-gTK) := div_nonneg (by positivity) (by linarith)
    dsimp only [C]; linarith [le_max_left ((|gNN| + 1) / (2 * (-α_col S q))) ((|gTN| + 1) / (-gTK))]
  have hC_quad : 2 * C * α_col S q + gNN < 0 := by
    have h1 : (|gNN| + 1) / (2 * (-α_col S q)) < C := by
      dsimp only [C]; linarith [le_max_left ((|gNN| + 1) / (2 * (-α_col S q))) ((|gTN| + 1) / (-gTK))]
    have h2 : |gNN| + 1 < C * (2 * (-α_col S q)) := (div_lt_iff₀ (by linarith)).mp h1
    linarith [le_abs_self gNN]
  have hC_fut : C * gTK + gTN < 0 := by
    have h1 : (|gTN| + 1) / (-gTK) < C := by
      dsimp only [C]; linarith [le_max_right ((|gNN| + 1) / (2 * (-α_col S q))) ((|gTN| + 1) / (-gTK))]
    have h2 : |gTN| + 1 < C * (-gTK) := (div_lt_iff₀ (by linarith)).mp h1
    linarith [le_abs_self gTN]
  let σ : ℝ → S.M := fun t => corotFlow S (C * t) (S.sliceCollar.map (t, q))
  have hσ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ σ := by
    have hc1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => C * t) := (contDiff_const.mul contDiff_id).contMDiff
    have hc2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun t : ℝ => S.sliceCollar.map (horizonMk S t q)) :=
      S.sliceCollar.embedded.contMDiff.comp (contMDiff_toHC_fst S q)
    exact (corotFlow_smooth S).comp (hc1.prodMk hc2)
  have hσ0 : σ 0 = p := by simp [σ, p, corotFlow_zero, S.sliceCollar_zero]
  have hσ'_0 : curveVelocity (I := 𝓘(ℝ, Coord5)) σ 0 = C • S.horizon.generator p + N := by
    unfold curveVelocity
    have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
        (fun z : ℝ × S.M => corotFlow S (C * z.1) z.2) :=
      (corotFlow_smooth S).comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)
    have hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun t : ℝ => S.sliceCollar.map (horizonMk S t q)) 0 :=
      (S.sliceCollar.embedded.contMDiff.comp (contMDiff_toHC_fst S q)).contMDiffAt
    have hpart1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => corotFlow S (C * t) p) 0 (1 : ℝ) =
        C • S.horizon.generator p := by
      rw [← corotFlow_gen S p]
      have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun v => corotFlow S v p) (C * (0 : ℝ)) := by
        rw [mul_zero]
        exact ((corotFlow_smooth S).comp (contMDiff_id.prodMk (contMDiff_const (c := p)))).mdifferentiable (by simp) (0 : ℝ)
      have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => C * t) 0 :=
        ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => C * t)).contMDiff).mdifferentiable (by simp) 0
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ)
        hd1 hd2 (1 : ℝ)
      have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => C * t) (0 : ℝ) (1 : ℝ) = C := by
        rw [(((hasDerivAt_id' (0 : ℝ)).const_mul C).hasFDerivAt.hasMFDerivAt).mfderiv]
        change (1 : ℝ) • (C * 1) = C; ring
      have haux : ∀ {t : ℝ} (ht : t = 0) {v : ℝ} (hv : C = v),
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun v => corotFlow S v p) t v =
            C • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun v => corotFlow S v p) 0 (1 : ℝ) := by
        rintro _ rfl _ rfl
        conv_lhs => rw [show (C : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = C • (1 : ℝ) by simp]
        rw [map_smul]
      exact hc.trans (haux (mul_zero C) hm.symm)
    have hpart2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t : ℝ => S.sliceCollar.map (horizonMk S t q)) 0 (1 : ℝ) = N := by
      have hd1 := S.sliceCollar.embedded.contMDiff.mdifferentiable (by simp) (horizonMk S 0 q)
      have hd2 := (contMDiff_toHC_fst S q).mdifferentiable (by simp) (0 : ℝ)
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ)
        hd1 hd2 (1 : ℝ)
      rw [mfderiv_toHC_fst S q 0 1] at hc
      exact hc
    exact mfderiv_flow_curve_zero hF (fun r => by simp [corotFlow_zero]) hγ (S.sliceCollar_zero q)
      (C • S.horizon.generator p) N hpart1 hpart2
  have htl0 : S.g.form (σ 0) (curveVelocity (I := 𝓘(ℝ, Coord5)) σ 0)
      (curveVelocity (I := 𝓘(ℝ, Coord5)) σ 0) < 0 := by
    rw [hσ'_0, hσ0]
    simp only [map_add, _root_.add_apply, map_smul, _root_.smul_apply, smul_eq_mul,
      hK_null, S.g.symmetric p N (S.horizon.generator p)]
    change C * (C * 0 + α_col S q) + (C * α_col S q + gNN) < 0
    linarith
  have hfut0 : S.g.form (σ 0) (S.timeOrient.field (σ 0))
      (curveVelocity (I := 𝓘(ℝ, Coord5)) σ 0) < 0 := by
    rw [hσ'_0, hσ0]
    simp only [map_add, map_smul, smul_eq_mul]
    exact hC_fut
  -- Continuity of `g(σ'(t), σ'(t))` and `g(T_orient(σ t), σ'(t))` at `t = 0`
  have hvel_cont : Continuous (fun t : ℝ =>
      TotalSpace.mk' Coord5 (σ t) (curveVelocity (I := 𝓘(ℝ, Coord5)) σ t)) := by
    have htm : Continuous (tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) σ) :=
      (hσ_sm.contMDiff_tangentMap (m := ∞) (by simp)).continuous
    have h1 : Continuous (fun t : ℝ => (TotalSpace.mk' ℝ t (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact htm.comp h1
  have hT_cont : Continuous (fun t : ℝ =>
      TotalSpace.mk' Coord5 (σ t) (S.timeOrient.field (σ t))) :=
    S.timeOrient.continuous.comp hσ_sm.continuous
  have hcont1 : Continuous (fun t : ℝ =>
      S.g.form (σ t) (curveVelocity (I := 𝓘(ℝ, Coord5)) σ t)
        (curveVelocity (I := 𝓘(ℝ, Coord5)) σ t)) :=
    S.g.continuous_pair hσ_sm.continuous hvel_cont hvel_cont
  have hcont2 : Continuous (fun t : ℝ =>
      S.g.form (σ t) (S.timeOrient.field (σ t)) (curveVelocity (I := 𝓘(ℝ, Coord5)) σ t)) :=
    S.g.continuous_pair hσ_sm.continuous hT_cont hvel_cont
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      S.g.form (σ t) (curveVelocity (I := 𝓘(ℝ, Coord5)) σ t)
        (curveVelocity (I := 𝓘(ℝ, Coord5)) σ t) < 0 ∧
      S.g.form (σ t) (S.timeOrient.field (σ t)) (curveVelocity (I := 𝓘(ℝ, Coord5)) σ t) < 0 :=
    (hcont1.continuousAt.eventually (gt_mem_nhds htl0)).and
      (hcont2.continuousAt.eventually (gt_mem_nhds hfut0))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hchr : S.timeOrient.Chronological p (σ δ') := by
    refine TimeOrientation.TimelikePiece.chronological ⟨{
      start := 0
      finish := δ'
      ordered := hδ'_pos
      curve := σ
      start_eq := hσ0
      finish_eq := rfl
      smooth := fun t _ => hσ_sm.contMDiffAt }, hσ_sm.contMDiffOn, fun t ht => hδ_sub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    dsimp only [δ'] at ht; linarith [ht.2, hδ_pos]
  have hσ_ext : σ δ' ∈ S.exterior :=
    corotFlow_mem_exterior S (C * δ') (S.sliceCollar_pos_mem_exterior δ' q hδ'_pos)
  obtain ⟨b, hb_end, hσ_b⟩ := hσ_ext.1
  have hp_past : p ∈ S.timeOrient.chronologicalPast S.endRegion := ⟨b, hb_end, hchr.trans hσ_b⟩
  have hp_hor : p ∈ S.futureHorizon := by
    change p ∈ futureHorizonOf S.timeOrient S.endChart S.R_end
    rw [← S.horizon_range]; exact ⟨(0, q), hp_map⟩
  have hp_ext : p ∈ S.exterior := ⟨hp_past, hp_hor.2⟩
  exact hp_hor.1.2 ((isOpen_exterior S).interior_eq.symm ▸ hp_ext)

/-- Canonical `gH`-projection of `N_col S q` onto `T_q(S.H)`. -/
def w_proj_col (S : SmoothVacuumBlackHoleExterior) (q : S.H) : TangentSpace 𝓘(ℝ, Vec3) q :=
  ((gH S).form q).inverse
    ((S.g.form (S.horizonEmb q) (N_col S q)).comp
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q))

theorem w_proj_col_spec (S : SmoothVacuumBlackHoleExterior) (q : S.H)
    (w : TangentSpace 𝓘(ℝ, Vec3) q) :
    (gH S).form q (w_proj_col S q) w =
      S.g.form (S.horizonEmb q) (N_col S q) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w) := by
  have hinv := (gH S).form_isInvertible q
  have h := hinv.self_apply_inverse
    ((S.g.form (S.horizonEmb q) (N_col S q)).comp
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q))
  exact congrArg (fun f : TangentSpace 𝓘(ℝ, Vec3) q →L[ℝ] ℝ => f w) h

/-- Unique past-directed null vector `L_hor S q ∈ T_{horizonEmb q} S.M` orthogonal to `T_q(S.H)`
and normalized by `g(K_H, L_hor) = 1`. -/
def L_hor (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb q) :=
  let V₁ : TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb q) :=
    (α_col S q)⁻¹ • (N_col S q - mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q (w_proj_col S q))
  V₁ - ((1 / 2 : ℝ) * S.g.form (S.horizonEmb q) V₁ V₁) • S.horizon.generator (S.horizonEmb q)

theorem L_hor_orth (S : SmoothVacuumBlackHoleExterior) (q : S.H)
    (w : TangentSpace 𝓘(ℝ, Vec3) q) :
    S.g.form (S.horizonEmb q) (L_hor S q)
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w) = 0 := by
  unfold L_hor
  dsimp only
  simp only [map_sub, _root_.sub_apply, map_smul, _root_.smul_apply, smul_eq_mul,
    horizonEmb_tangent_orth_generator S q w, mul_zero, sub_zero]
  have h1 : S.g.form (S.horizonEmb q)
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q (w_proj_col S q))
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w) =
      (gH S).form q (w_proj_col S q) w := rfl
  rw [h1, w_proj_col_spec S q w, sub_self, mul_zero]

theorem L_hor_pair_K (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q)) (L_hor S q) = 1 := by
  have h0 : S.horizon.map (0, q) = S.horizonEmb q := by rw [S.horizon_map_eq, S.station_zero]
  have hKn : S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))
      (S.horizon.generator (S.horizonEmb q)) = 0 := by
    rw [← h0]; exact S.horizon.generator_null (0, q)
  unfold L_hor
  dsimp only
  simp only [map_sub, map_smul, smul_eq_mul, hKn, mul_zero, sub_zero,
    horizonEmb_tangent_orth_generator S q (w_proj_col S q)]
  exact inv_mul_cancel₀ (α_col_pos S q).ne'

theorem L_hor_null (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    S.g.form (S.horizonEmb q) (L_hor S q) (L_hor S q) = 0 := by
  have h0 : S.horizon.map (0, q) = S.horizonEmb q := by rw [S.horizon_map_eq, S.station_zero]
  have hKn : S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))
      (S.horizon.generator (S.horizonEmb q)) = 0 := by
    rw [← h0]; exact S.horizon.generator_null (0, q)
  let V₁ : TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb q) :=
    (α_col S q)⁻¹ • (N_col S q - mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q (w_proj_col S q))
  have hKV₁ : S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q)) V₁ = 1 := by
    dsimp only [V₁]
    simp only [map_smul, map_sub, smul_eq_mul,
      horizonEmb_tangent_orth_generator S q (w_proj_col S q), sub_zero]
    exact inv_mul_cancel₀ (α_col_pos S q).ne'
  have hV₁K : S.g.form (S.horizonEmb q) V₁ (S.horizon.generator (S.horizonEmb q)) = 1 := by
    rw [S.g.symmetric]; exact hKV₁
  change S.g.form (S.horizonEmb q)
    (V₁ - ((1 / 2 : ℝ) * S.g.form (S.horizonEmb q) V₁ V₁) • S.horizon.generator (S.horizonEmb q))
    (V₁ - ((1 / 2 : ℝ) * S.g.form (S.horizonEmb q) V₁ V₁) • S.horizon.generator (S.horizonEmb q)) = 0
  simp only [map_sub, _root_.sub_apply, map_smul, _root_.smul_apply, smul_eq_mul, hKV₁, hV₁K, hKn]
  ring

theorem L_hor_unique (S : SmoothVacuumBlackHoleExterior) (q : S.H)
    (L : TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb q))
    (horth : ∀ w : TangentSpace 𝓘(ℝ, Vec3) q,
      S.g.form (S.horizonEmb q) L (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w) = 0)
    (hpair : S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q)) L = 1)
    (hnull : S.g.form (S.horizonEmb q) L L = 0) :
    L = L_hor S q := by
  let p := S.horizonEmb q
  have hp_map : S.horizon.map (horizonMk S 0 q) = p := by
    simp [p, horizonMk, S.horizon_map_eq, S.station_zero]
  let D : TangentSpace 𝓘(ℝ, Coord5) p := L - L_hor S q
  have hDK : S.g.form p (S.horizon.generator p) D = 0 := by
    dsimp only [D, p]; rw [map_sub, hpair, L_hor_pair_K S q, sub_self]
  have hD_tan : D ∈ S.horizon.tangent (horizonMk S 0 q) := by
    refine (S.horizon.tangent_iff_normal (horizonMk S 0 q) D).mpr ?_
    have haux : ∀ {r : S.M} (hr : r = p) (v : Coord5),
        S.g.form p (S.horizon.generator p) v = 0 → S.g.form r (S.horizon.generator r) v = 0 := by
      rintro _ rfl _ h; exact h
    exact haux hp_map D hDK
  rcases hD_tan with ⟨⟨a, w⟩, haw⟩
  -- Decompose `mfderiv S.horizon.map (0, q) (a, w) = a • S.T p + d(horizonEmb) w`
  have hdecomp : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (horizonMk S 0 q) (a, w) =
      a • S.T p + mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w := by
    have hsplit : (a, w) = (a, (0 : Vec3)) + ((0 : ℝ), w) := by ext <;> simp
    rw [hsplit, map_add]
    have h1 : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (horizonMk S 0 q) (a, (0 : Vec3)) = a • S.T p := by
      have hd1 := S.horizon.embedded.contMDiff.mdifferentiable (by simp) (horizonMk S 0 q)
      have hd2 := (contMDiff_toHC_fst S q).mdifferentiable (by simp) (0 : ℝ)
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5))
        (0 : ℝ) hd1 hd2 a
      have hfun : S.horizon.map ∘ (fun t : ℝ => horizonMk S t q) = fun t => S.stationFlow t p := by
        funext t; simp [p, horizonMk, S.horizon_map_eq]
      rw [hfun, mfderiv_toHC_fst S q 0 a] at hc
      have hsm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p) 0 a = a • S.T p := by
        rw [S.T_gen, show a = a • (1 : ℝ) by simp, map_smul]; simp
      exact hc.symm.trans hsm
    have h2 : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (horizonMk S 0 q) ((0 : ℝ), w) =
        mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w := by
      have hd1 := S.horizon.embedded.contMDiff.mdifferentiable (by simp) (horizonMk S 0 q)
      have hd2 := (contMDiff_toHC_snd S 0).mdifferentiable (by simp) q
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5))
        q hd1 hd2 w
      have hfun : S.horizon.map ∘ (fun r : S.H => horizonMk S 0 r) = S.horizonEmb := by
        funext r; simp [horizonMk, S.horizon_map_eq, S.station_zero]
      rw [hfun, mfderiv_toHC_snd S 0 q w] at hc
      exact hc.symm
    rw [h1, h2]
  let w' : TangentSpace 𝓘(ℝ, Vec3) q := w
  let w₀ : TangentSpace 𝓘(ℝ, Vec3) q := w' - a • (S.Ω₁ • ΦH₁ S q + S.Ω₂ • ΦH₂ S q)
  have hD_eq : D = a • S.horizon.generator p + mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w₀ := by
    have haw' : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (horizonMk S 0 q) (a, w) = D := haw
    rw [← haw', hdecomp, S.horizon_generator_eq]
    dsimp only [w₀, w']
    rw [map_sub, map_smul, map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂]
    module
  have hDw₀ : S.g.form p D (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w₀) = 0 := by
    dsimp only [D, p]
    rw [map_sub, _root_.sub_apply, horth w₀, L_hor_orth S q w₀, sub_self]
  have hw₀_norm : (gH S).form q w₀ w₀ = 0 := by
    change S.g.form p (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w₀)
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w₀) = 0
    rw [hD_eq] at hDw₀
    simp only [map_add, _root_.add_apply, map_smul, _root_.smul_apply, smul_eq_mul] at hDw₀
    have h0' : S.g.form p (S.horizon.generator p) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w₀) = 0 :=
      horizonEmb_tangent_orth_generator S q w₀
    rw [h0', mul_zero, zero_add] at hDw₀
    exact hDw₀
  have hw₀_zero : w₀ = 0 := by
    by_contra hne
    exact (gH_pos S q hne).ne' hw₀_norm
  have hD_K : D = a • S.horizon.generator p := by rw [hD_eq, hw₀_zero, map_zero, add_zero]
  have hL_eq : L = L_hor S q + a • S.horizon.generator p := eq_add_of_sub_eq' hD_K
  have hKn : S.g.form p (S.horizon.generator p) (S.horizon.generator p) = 0 := by
    rw [← hp_map]; exact S.horizon.generator_null (horizonMk S 0 q)
  have ha0 : a = 0 := by
    rw [hL_eq] at hnull
    simp only [map_add, _root_.add_apply, map_smul, _root_.smul_apply, smul_eq_mul] at hnull
    have hL0 : S.g.form p (L_hor S q) (L_hor S q) = 0 := L_hor_null S q
    have hKL : S.g.form p (S.horizon.generator p) (L_hor S q) = 1 := L_hor_pair_K S q
    have hLK : S.g.form p (L_hor S q) (S.horizon.generator p) = 1 := by rw [S.g.symmetric]; exact hKL
    dsimp only [p] at hnull hL0 hKL hLK hKn
    rw [hL0, hKL, hLK, hKn] at hnull
    linarith
  rw [hL_eq, ha0, zero_smul, add_zero]

theorem L_hor_axial_equiv (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.horizonEmb q) (L_hor S q) =
      L_hor S (axialH S θ₁ θ₂ q) := by
  let q' := axialH S θ₁ θ₂ q
  have hq' : S.axialFlow θ₁ θ₂ (S.horizonEmb q) = S.horizonEmb q' := (horizonEmb_axialH S θ₁ θ₂ q).symm
  have hpush_h : ∀ w : TangentSpace 𝓘(ℝ, Vec3) q',
      mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q' w =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.horizonEmb q)
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S (-θ₁) (-θ₂)) q' w)) := by
    intro w
    have hfun : S.horizonEmb = S.axialFlow θ₁ θ₂ ∘ S.horizonEmb ∘ axialH S (-θ₁) (-θ₂) := by
      funext r
      simp only [Function.comp_apply, horizonEmb_axialH, ← S.axial_add, add_neg_cancel, S.axial_zero]
    have hq0 : axialH S (-θ₁) (-θ₂) q' = q := by
      dsimp only [q']; rw [← axialH_add, neg_add_cancel, neg_add_cancel, axialH_zero]
    have hd1 := (axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) (S.horizonEmb q)
    have hd2 := (horizonEmb_contMDiff S).mdifferentiable (by simp) q
    have hd3 := ((axialH_smooth S).comp
      (((contMDiff_const (c := -θ₁)).prodMk (contMDiff_const (c := -θ₂))).prodMk contMDiff_id)).mdifferentiable
      (by simp) q'
    have hd1' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂)
        ((S.horizonEmb ∘ axialH S (-θ₁) (-θ₂)) q') := by
      simp only [Function.comp_apply, hq0]; exact hd1
    have hd2' : MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb
        (axialH S (-θ₁) (-θ₂) q') := by
      rw [hq0]; exact hd2
    have hc1 := mfderiv_comp_apply (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5))
      q' hd1' (hd2'.comp q' hd3) w
    have hc2 := mfderiv_comp_apply (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Coord5))
      q' hd2' hd3 w
    have haux : ∀ {r : S.H} (hr : r = q),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.horizonEmb r)
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb r
            (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S (-θ₁) (-θ₂)) q' w)) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.horizonEmb q)
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q
            (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S (-θ₁) (-θ₂)) q' w)) := by
      rintro _ rfl; rfl
    have hLHS : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q' w =
        mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ (S.horizonEmb ∘ axialH S (-θ₁) (-θ₂))) q' w := by
      exact congrArg (fun f => mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) f q' w) hfun
    rw [hLHS, hc1, hc2]
    exact haux hq0
  refine L_hor_unique S q' _ (fun w => ?_) ?_ ?_
  · rw [hpush_h w, ← hq', S.axial_isom, L_hor_orth S q]
  · rw [← hq', ← mfderiv_axialFlow_generator S θ₁ θ₂ (S.horizonEmb q), S.axial_isom, L_hor_pair_K S q]
  · rw [← hq', S.axial_isom, L_hor_null S q]

/-- `L_hor S q` is strictly past-directed (`0 < g(T_orient, L_hor)`). -/
theorem L_hor_past (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    0 < S.g.form (S.horizonEmb q) (S.timeOrient.field (S.horizonEmb q)) (L_hor S q) := by
  by_contra hle; push Not at hle
  let p := S.horizonEmb q
  have hp_map : S.horizon.map (0, q) = p := by simp [p, S.horizon_map_eq, S.station_zero]
  have hK_null : S.g.form p (S.horizon.generator p) (S.horizon.generator p) = 0 := by
    rw [← hp_map]; exact S.horizon.generator_null (0, q)
  have hK_fut : S.g.form p (S.timeOrient.field p) (S.horizon.generator p) < 0 := by
    rw [← hp_map]; exact S.horizon_generator_future (0, q)
  have hL_ne : L_hor S q ≠ 0 := fun h0 => by
    have h1 := L_hor_pair_K S q; rw [h0, map_zero] at h1; norm_num at h1
  have hL_fc : S.g.FutureCausalAt (S.timeOrient.field p) (L_hor S q) :=
    ⟨(L_hor_null S q).le, hle⟩
  let t : ℝ := 1 / (1 + |S.g.form p (S.timeOrient.field p) (L_hor S q)|)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  let u : TangentSpace 𝓘(ℝ, Coord5) p := t • S.timeOrient.field p + S.horizon.generator p
  have hu_tl : S.g.form p u u < 0 := by
    simp only [u, map_add, _root_.add_apply, map_smul, _root_.smul_apply, smul_eq_mul,
      hK_null, S.g.symmetric p (S.horizon.generator p) (S.timeOrient.field p)]
    have hTT := S.timeOrient.timelike p
    nlinarith [sq_pos_of_pos ht_pos]
  have hu_fut : S.g.form p (S.timeOrient.field p) u < 0 := by
    simp only [u, map_add, map_smul, smul_eq_mul]
    nlinarith [S.timeOrient.timelike p]
  have hneg := S.g.pair_neg_of_future (S.timeOrient.timelike p) hu_tl hu_fut hL_fc hL_ne
  simp only [u, map_add, _root_.add_apply, map_smul, _root_.smul_apply, smul_eq_mul] at hneg
  have hKL : S.g.form p (S.horizon.generator p) (L_hor S q) = 1 := L_hor_pair_K S q
  have hge : -(t * |S.g.form p (S.timeOrient.field p) (L_hor S q)|) ≤
      t * S.g.form p (S.timeOrient.field p) (L_hor S q) := by
    have := neg_abs_le (S.g.form p (S.timeOrient.field p) (L_hor S q))
    nlinarith
  have hlt1 : t * |S.g.form p (S.timeOrient.field p) (L_hor S q)| < 1 := by
    dsimp only [t]
    rw [one_div_mul_eq_div, div_lt_one (by positivity)]
    linarith
  linarith

/-- Smoothness of the rigging section `q ↦ (S.horizonEmb q, L_hor S q)` into the ambient tangent
bundle `TangentBundle 𝓘(ℝ, Coord5) S.M`. -/
theorem L_hor_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5 × Coord5) ∞
      (fun q : S.H => (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q) :
        TangentBundle 𝓘(ℝ, Coord5) S.M)) := by
  intro q₀
  let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb q₀) (L_hor S q₀)
  let cH := chartAt Vec3 q₀
  have hcH : cH ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H := IsManifold.chart_mem_maximalAtlas q₀
  have hq₀H : q₀ ∈ cH.source := mem_chart_source Vec3 q₀
  let cM := chartAt Coord5 (S.horizonEmb q₀)
  have hcM : cM ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M :=
    IsManifold.chart_mem_maximalAtlas (S.horizonEmb q₀)
  have hp₀M : S.horizonEmb q₀ ∈ cM.source := mem_chart_source Coord5 (S.horizonEmb q₀)
  let tc := chartAt (Coord5 × Coord5) u₀
  -- Open neighborhood `U_H` of `cH q₀` in `Vec3` mapping into `cM.source`
  let U_H : Set Vec3 := cH.target ∩ (S.horizonEmb ∘ cH.symm) ⁻¹' cM.source
  have hUH_open : IsOpen U_H :=
    ((horizonEmb_contMDiff S).continuous.comp_continuousOn cH.continuousOn_invFun).isOpen_inter_preimage
      cH.open_target cM.open_source
  have hy₀_UH : cH q₀ ∈ U_H := ⟨cH.map_source hq₀H, by simpa [cH.left_inv hq₀H] using hp₀M⟩
  -- Chart representations of `S.horizonEmb`, `S.sliceCollar`, `K_H`, `N_col`, `w_proj_col`, `L_hor`
  have hhc_chart : ∀ y ∈ cH.target,
      ContMDiffAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ∞
        (fun z : ℝ × Vec3 => horizonMk S z.1 (cH.symm z.2)) ((0 : ℝ), y) := by
    intro y hy
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_fst.prodMk
      ((cH.continuousOn_invFun.continuousAt (cH.open_target.mem_nhds hy)).comp continuousAt_snd), ?_⟩
    have htr : ContDiffAt ℝ ∞ (chartAt Vec3 (cH.symm y) ∘ cH.symm) y :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (cH.symm y))
          (mem_chart_source Vec3 (cH.symm y))).comp y (contMDiffAt_symm_of_mem_maximalAtlas hcH hy))
    have hfun : (extChartAt 𝓘(ℝ, ℝ × Vec3) (horizonMk S 0 (cH.symm y)) ∘
        (fun z : ℝ × Vec3 => horizonMk S z.1 (cH.symm z.2)) ∘
        (extChartAt 𝓘(ℝ, ℝ × Vec3) ((0 : ℝ), y)).symm) =
        fun z : ℝ × Vec3 => (z.1, (chartAt Vec3 (cH.symm y) ∘ cH.symm) z.2) := by
      funext z; rfl
    rw [hfun]
    exact (contDiffAt_fst.prodMk (ContDiffAt.comp (g := chartAt Vec3 (cH.symm y) ∘ cH.symm)
      ((0 : ℝ), y) htr contDiffAt_snd)).contDiffWithinAt
  let Φ_col : ℝ × Vec3 → Coord5 := fun z => cM (S.sliceCollar.map (horizonMk S z.1 (cH.symm z.2)))
  have hΦ_col_sm : ∀ y ∈ U_H, ContDiffAt ℝ ∞ Φ_col ((0 : ℝ), y) := by
    intro y hy
    have h1' : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ∞
        (fun z : ℝ × Vec3 => horizonMk S z.1 (cH.symm z.2)) ((0 : ℝ), y) := hhc_chart y hy.1
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) ∞
        (fun z : ℝ × Vec3 => S.sliceCollar.map (horizonMk S z.1 (cH.symm z.2))) ((0 : ℝ), y) :=
      (S.sliceCollar.embedded.contMDiff.contMDiffAt (x := horizonMk S 0 (cH.symm y))).comp ((0 : ℝ), y) h1'
    have h3 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (cM : S.M → Coord5)
        (S.sliceCollar.map (horizonMk S 0 (cH.symm y))) :=
      contMDiffAt_of_mem_maximalAtlas hcM (by simpa [horizonMk, S.sliceCollar_zero] using hy.2)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp ((0 : ℝ), y) h2)
  let Φ_H : Vec3 → Coord5 := fun y => cM (S.horizonEmb (cH.symm y))
  have hΦ_H_sm : ContDiffOn ℝ ∞ Φ_H U_H := fun y hy => by
    have h1 : ContDiffAt ℝ ∞ (fun z : Vec3 => Φ_col ((0 : ℝ), z)) y :=
      (hΦ_col_sm y hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
    have heq : (fun z : Vec3 => Φ_col ((0 : ℝ), z)) = Φ_H :=
      funext fun z => by simp [Φ_col, Φ_H, horizonMk, S.sliceCollar_zero]
    rw [heq] at h1
    exact h1.contDiffWithinAt
  -- Coordinate expression of `N_col` in `cM`
  let n_vec : Vec3 → Coord5 := fun y => fderiv ℝ Φ_col ((0 : ℝ), y) ((1 : ℝ), (0 : Vec3))
  have hn_vec_eq : ∀ y ∈ U_H, n_vec y = mvfderiv 𝓘(ℝ, Coord5) cM (S.horizonEmb (cH.symm y)) (N_col S (cH.symm y)) := by
    intro y hy
    let r := cH.symm y
    have h1_hc : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3)
        (fun z : ℝ × Vec3 => horizonMk S z.1 (cH.symm z.2)) ((0 : ℝ), y) :=
      (hhc_chart y hy.1).mdifferentiableAt (by simp)
    have hsc_md : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (horizonMk S 0 r) :=
      S.sliceCollar.embedded.contMDiff.mdifferentiable (by simp) (horizonMk S 0 r)
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5)
        (fun z : ℝ × Vec3 => S.sliceCollar.map (horizonMk S z.1 (cH.symm z.2))) ((0 : ℝ), y) :=
      hsc_md.comp ((0 : ℝ), y) h1_hc
    have h2 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (cM : S.M → Coord5)
        (S.sliceCollar.map (horizonMk S 0 r)) :=
      (contMDiffAt_of_mem_maximalAtlas hcM (by simpa [r, horizonMk, S.sliceCollar_zero] using hy.2)).mdifferentiableAt (by simp)
    have hc1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × Vec3)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5))
      ((0 : ℝ), y) h2 h1 ((1 : ℝ), (0 : Vec3))
    have hc2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × Vec3)) (I' := 𝓘(ℝ, ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5))
      ((0 : ℝ), y) hsc_md h1_hc ((1 : ℝ), (0 : Vec3))
    have hpair : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3)
        (fun z : ℝ × Vec3 => horizonMk S z.1 (cH.symm z.2)) ((0 : ℝ), y)
        ((1 : ℝ), (0 : Vec3)) = ((1 : ℝ), (0 : Vec3)) := by
      have hcur_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun t : ℝ => (t, y)) (0 : ℝ) :=
        ((contDiff_id.prodMk (contDiff_const (c := y)) : ContDiff ℝ ∞ (fun t : ℝ => (t, y))).contMDiff).mdifferentiable
          (by simp) (0 : ℝ)
      have hcur_v : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun t : ℝ => (t, y)) (0 : ℝ) (1 : ℝ) = ((1 : ℝ), (0 : Vec3)) := by
        have hfd : fderiv ℝ (fun t : ℝ => (t, y)) (0 : ℝ) =
            (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Vec3) :=
          ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) y (0 : ℝ))).fderiv
        rw [mfderiv_eq_fderiv, hfd]; rfl
      have hcc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × Vec3)) (I'' := 𝓘(ℝ, ℝ × Vec3))
        (0 : ℝ) h1_hc hcur_md (1 : ℝ)
      rw [hcur_v] at hcc
      exact hcc.symm.trans (mfderiv_toHC_fst S r 0 1)
    have hfd : n_vec y = mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) Φ_col ((0 : ℝ), y) ((1 : ℝ), (0 : Vec3)) := by
      dsimp only [n_vec]; rw [mfderiv_eq_fderiv]; rfl
    rw [hfd]
    change mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) ((cM : S.M → Coord5) ∘ fun z : ℝ × Vec3 => S.sliceCollar.map (horizonMk S z.1 (cH.symm z.2))) ((0 : ℝ), y) ((1 : ℝ), (0 : Vec3)) = _
    rw [hc1]
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) cM (S.sliceCollar.map (horizonMk S 0 r))
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ fun z : ℝ × Vec3 => horizonMk S z.1 (cH.symm z.2)) ((0 : ℝ), y) ((1 : ℝ), (0 : Vec3))) = _
    rw [hc2, hpair]
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) cM (S.sliceCollar.map (horizonMk S 0 r))
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (horizonMk S 0 r) ((1 : ℝ), (0 : Vec3))) = _
    have haux : ∀ {p : S.M} (hp : p = S.horizonEmb r) (v : Coord5),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) cM p v = mvfderiv 𝓘(ℝ, Coord5) cM (S.horizonEmb r) v := by
      rintro _ rfl _; rfl
    exact haux (S.sliceCollar_zero r) _
  have hn_vec_sm : ContDiffOn ℝ ∞ n_vec U_H := fun y hy => by
    have hf := ((hΦ_col_sm y hy).fderiv_right (m := ∞) (by simp)).comp y (contDiffAt_const.prodMk contDiffAt_id)
    exact ((ContinuousLinearMap.apply ℝ Coord5 ((1 : ℝ), (0 : Vec3))).contDiff.contDiffAt.comp y hf).contDiffWithinAt
  -- Coordinate expression of `K_H` in `cM`
  let k_vec : Vec3 → Coord5 := fun y =>
    mvfderiv 𝓘(ℝ, Coord5) cM (S.horizonEmb (cH.symm y)) (S.horizon.generator (S.horizonEmb (cH.symm y)))
  have hk_vec_sm : ContDiffOn ℝ ∞ k_vec U_H := fun y hy => by
    have h1 : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) ∞ (fun z => S.horizonEmb (cH.symm z)) y :=
      (horizonEmb_contMDiff S).contMDiffAt.comp y (contMDiffAt_symm_of_mem_maximalAtlas hcH hy.1)
    have h2 : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5).tangent ∞
        (fun z => TotalSpace.mk' Coord5 (S.horizonEmb (cH.symm z)) (S.horizon.generator (S.horizonEmb (cH.symm z)))) y :=
      (S.horizon.smooth_generator.contMDiffAt).comp y h1
    have h3 : ContMDiffAt 𝓘(ℝ, Coord5).tangent 𝓘(ℝ, Coord5).tangent ∞
        (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (cM : S.M → Coord5))
        (TotalSpace.mk' Coord5 (S.horizonEmb (cH.symm y)) (S.horizon.generator (S.horizonEmb (cH.symm y)))) :=
      (contMDiffAt_of_mem_maximalAtlas hcM hy.2).contMDiffAt_tangentMap (by simp)
    have h4 := ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 𝓘(ℝ, Coord5)).contMDiffAt).comp y (h3.comp y h2)
    exact (contMDiffAt_iff_contDiffAt.mp h4).contDiffWithinAt
  -- Coordinate expression of `d(horizonEmb)` in `(cH, cM)`
  have hdH_eq : ∀ y ∈ U_H, ∀ v : Vec3,
      fderiv ℝ Φ_H y v = mvfderiv 𝓘(ℝ, Coord5) cM (S.horizonEmb (cH.symm y))
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (cH.symm y)
          ((mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) cH (cH.symm y)).inverse v)) := by
    intro y hy v
    have hinv_H : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH.symm : Vec3 → S.H) y v =
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) cH (cH.symm y)).inverse v :=
      (AtlasChart.field_eq_inverse_derivative cH hcH hy.1 v).symm
    have h1 := (contMDiffAt_of_mem_maximalAtlas hcM hy.2).mdifferentiableAt (by simp)
    have h2 := (horizonEmb_contMDiff S).mdifferentiable (by simp) (cH.symm y)
    have h3 := (contMDiffAt_symm_of_mem_maximalAtlas hcH hy.1).mdifferentiableAt (by simp)
    have hfd : fderiv ℝ Φ_H y v = mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) Φ_H y v := by
      rw [mfderiv_eq_fderiv]; rfl
    rw [hfd]
    change mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) ((cM : S.M → Coord5) ∘ (S.horizonEmb ∘ cH.symm)) y v = _
    rw [mfderiv_comp_apply y h1 (h2.comp y h3) v, mfderiv_comp_apply y h2 h3 v, hinv_H]; rfl
  -- Metric in chart `cM` and `cH`
  let BM := AtlasChart.metricInChart S.g.toPseudoRiemannianMetric cM
  let BH := AtlasChart.metricInChart (gH S) cH
  have hBM_sm : ContDiffOn ℝ ∞ (fun y => BM (Φ_H y)) U_H :=
    (AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric cM hcM).comp hΦ_H_sm
      fun y hy => cM.map_source hy.2
  have hBH_inv_sm : ContDiffOn ℝ ∞ (fun y => (BH y).inverse) U_H := fun y hy => by
    have h1 := (AtlasChart.metricInChart_smooth (gH S) cH hcH).contDiffAt (cH.open_target.mem_nhds hy.1)
    have h2 := AtlasChart.metricInChart_invertible (gH S) cH hcH hy.1
    exact (h2.contDiffAt_map_inverse.comp y h1).contDiffWithinAt
  let dΦ_H : Vec3 → (Vec3 →L[ℝ] Coord5) := fderiv ℝ Φ_H
  have hdΦ_H_sm : ContDiffOn ℝ ∞ dΦ_H U_H := hΦ_H_sm.fderiv_of_isOpen hUH_open (m := ∞) (by simp)
  -- Chart expression `w_vec y = mvfderiv cH (cH.symm y) (w_proj_col S (cH.symm y))`
  let ω_chart : Vec3 → (Vec3 →L[ℝ] ℝ) := fun y => (BM (Φ_H y) (n_vec y)).comp (dΦ_H y)
  have hω_sm : ContDiffOn ℝ ∞ ω_chart U_H := (hBM_sm.clm_apply hn_vec_sm).clm_comp hdΦ_H_sm
  let w_vec : Vec3 → Vec3 := fun y => (BH y).inverse (ω_chart y)
  have hw_vec_sm : ContDiffOn ℝ ∞ w_vec U_H := hBH_inv_sm.clm_apply hω_sm
  have hw_vec_eq : ∀ y ∈ U_H,
      w_vec y = mvfderiv 𝓘(ℝ, Vec3) cH (cH.symm y) (w_proj_col S (cH.symm y)) := by
    intro y hy
    have hBH_inv := AtlasChart.metricInChart_invertible (gH S) cH hcH hy.1
    apply hBH_inv.injective
    rw [hBH_inv.self_apply_inverse]
    ext v
    change BM (Φ_H y) (n_vec y) (dΦ_H y v) =
      BH y (mvfderiv 𝓘(ℝ, Vec3) cH (cH.symm y) (w_proj_col S (cH.symm y))) v
    have hinv_H := AtlasChart.deriv_invertible cH hcH (cH.map_target hy.1)
    have hRHS : BH y (mvfderiv 𝓘(ℝ, Vec3) cH (cH.symm y) (w_proj_col S (cH.symm y))) v =
        (gH S).form (cH.symm y) (w_proj_col S (cH.symm y))
          ((mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) cH (cH.symm y)).inverse v) := by
      have h1 := metricInChart_apply_mvfderiv (gH S) cH hcH (cH.map_target hy.1)
        (w_proj_col S (cH.symm y)) ((mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) cH (cH.symm y)).inverse v)
      have hself : mvfderiv 𝓘(ℝ, Vec3) cH (cH.symm y)
          ((mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) cH (cH.symm y)).inverse v) = v :=
        hinv_H.self_apply_inverse v
      rw [hself, cH.right_inv hy.1] at h1
      exact h1
    rw [hRHS, w_proj_col_spec S (cH.symm y), hn_vec_eq y hy, hdH_eq y hy v]
    exact metricInChart_apply_mvfderiv S.g.toPseudoRiemannianMetric cM hcM hy.2 _ _
  -- Chart expression of `L_hor` in `cM`
  let α_chart : Vec3 → ℝ := fun y => BM (Φ_H y) (k_vec y) (n_vec y)
  have hα_eq : ∀ y ∈ U_H, α_chart y = α_col S (cH.symm y) := fun y hy => by
    dsimp only [α_chart, k_vec, Φ_H, BM]
    rw [hn_vec_eq y hy]
    exact metricInChart_apply_mvfderiv S.g.toPseudoRiemannianMetric cM hcM hy.2 _ _
  have hα_sm : ContDiffOn ℝ ∞ α_chart U_H := (hBM_sm.clm_apply hk_vec_sm).clm_apply hn_vec_sm
  let v1_vec : Vec3 → Coord5 := fun y => (α_chart y)⁻¹ • (n_vec y - dΦ_H y (w_vec y))
  have hv1_sm : ContDiffOn ℝ ∞ v1_vec U_H :=
    (hα_sm.inv fun y hy => by rw [hα_eq y hy]; exact (α_col_pos S (cH.symm y)).ne').smul
      (hn_vec_sm.sub (hdΦ_H_sm.clm_apply hw_vec_sm))
  let l_vec : Vec3 → Coord5 := fun y => v1_vec y - ((1 / 2 : ℝ) * BM (Φ_H y) (v1_vec y) (v1_vec y)) • k_vec y
  have hl_vec_sm : ContDiffOn ℝ ∞ l_vec U_H :=
    hv1_sm.sub ((contDiffOn_const.mul ((hBM_sm.clm_apply hv1_sm).clm_apply hv1_sm)).smul hk_vec_sm)
  have hl_vec_eq : ∀ y ∈ U_H,
      l_vec y = mvfderiv 𝓘(ℝ, Coord5) cM (S.horizonEmb (cH.symm y)) (L_hor S (cH.symm y)) := by
    intro y hy
    have hinv_H := AtlasChart.deriv_invertible cH hcH (cH.map_target hy.1)
    have hinv_cancel : (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) cH (cH.symm y)).inverse
        (mvfderiv 𝓘(ℝ, Vec3) cH (cH.symm y) (w_proj_col S (cH.symm y))) = w_proj_col S (cH.symm y) :=
      hinv_H.inverse_apply_self (w_proj_col S (cH.symm y))
    have hdw : dΦ_H y (w_vec y) = mvfderiv 𝓘(ℝ, Coord5) cM (S.horizonEmb (cH.symm y))
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (cH.symm y) (w_proj_col S (cH.symm y))) := by
      rw [hdH_eq y hy (w_vec y), hw_vec_eq y hy, hinv_cancel]
    have hv1_eq : v1_vec y = mvfderiv 𝓘(ℝ, Coord5) cM (S.horizonEmb (cH.symm y))
        ((α_col S (cH.symm y))⁻¹ • (N_col S (cH.symm y) -
          mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (cH.symm y) (w_proj_col S (cH.symm y)))) := by
      simp only [v1_vec, hα_eq y hy, hn_vec_eq y hy, hdw, map_smul, map_sub]
    have hnorm_eq : BM (Φ_H y) (v1_vec y) (v1_vec y) =
        S.g.form (S.horizonEmb (cH.symm y))
          ((α_col S (cH.symm y))⁻¹ • (N_col S (cH.symm y) -
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (cH.symm y) (w_proj_col S (cH.symm y))))
          ((α_col S (cH.symm y))⁻¹ • (N_col S (cH.symm y) -
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (cH.symm y) (w_proj_col S (cH.symm y)))) := by
      rw [hv1_eq]
      exact metricInChart_apply_mvfderiv S.g.toPseudoRiemannianMetric cM hcM hy.2 _ _
    dsimp only [l_vec, L_hor]
    rw [hnorm_eq, hv1_eq]
    simp only [k_vec, map_sub, map_smul]
  -- Transfer chart smoothness `(Φ_H, l_vec)` to `ContMDiffAt` into `TangentBundle`
  let W_H : Set S.H := cH.source ∩ cH ⁻¹' U_H
  have hWH_open : IsOpen W_H := cH.continuousOn.isOpen_inter_preimage cH.open_source hUH_open
  have hq₀_WH : q₀ ∈ W_H := ⟨hq₀H, hy₀_UH⟩
  have hval : ∀ q ∈ W_H,
      tc (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q)) = (Φ_H (cH q), l_vec (cH q)) := by
    intro q hq
    have hqM : S.horizonEmb q ∈ cM.source := by
      have := hq.2.2; simpa [cH.left_inv hq.1] using this
    have ht := tangent_chart_formula u₀ (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q)) hqM
    rw [ht, hl_vec_eq (cH q) hq.2, cH.left_inv hq.1]
    dsimp only [Φ_H, u₀, cM]
    rw [cH.left_inv hq.1]
  have hmem_tc : ∀ q ∈ W_H, TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q) ∈ tc.source := by
    intro q hq
    have hqM : S.horizonEmb q ∈ cM.source := by
      have := hq.2.2; simpa [cH.left_inv hq.1] using this
    exact (tangent_chart_source u₀ _).mpr hqM
  have hpair_sm : ContDiffAt ℝ ∞ (fun y : Vec3 => (Φ_H y, l_vec y)) (cH q₀) :=
    (hΦ_H_sm.contDiffAt (hUH_open.mem_nhds hy₀_UH)).prodMk (hl_vec_sm.contDiffAt (hUH_open.mem_nhds hy₀_UH))
  have hcont : ContinuousAt
      (fun q : S.H => (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q) :
        TangentBundle 𝓘(ℝ, Coord5) S.M)) q₀ := by
    have hev : (fun q : S.H => (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q) :
        TangentBundle 𝓘(ℝ, Coord5) S.M)) =ᶠ[𝓝 q₀] fun q => tc.symm (Φ_H (cH q), l_vec (cH q)) := by
      filter_upwards [hWH_open.mem_nhds hq₀_WH] with q hq
      rw [← hval q hq, tc.left_inv (hmem_tc q hq)]
    refine ContinuousAt.congr ?_ hev.symm
    have htgt : (Φ_H (cH q₀), l_vec (cH q₀)) ∈ tc.target := by
      rw [← hval q₀ hq₀_WH]; exact tc.map_source (hmem_tc q₀ hq₀_WH)
    have hc1 : ContinuousAt (fun q : S.H => (Φ_H (cH q), l_vec (cH q))) q₀ :=
      ContinuousAt.comp (g := fun y : Vec3 => (Φ_H y, l_vec y)) hpair_sm.continuousAt
        (cH.continuousOn.continuousAt (cH.open_source.mem_nhds hq₀H))
    exact ContinuousAt.comp (g := tc.symm)
      (tc.continuousOn_invFun.continuousAt (tc.open_target.mem_nhds htgt)) hc1
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  have hev_chart :
      (extChartAt 𝓘(ℝ, Coord5 × Coord5) u₀ ∘
        (fun q : S.H => (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q) :
          TangentBundle 𝓘(ℝ, Coord5) S.M)) ∘
        (extChartAt 𝓘(ℝ, Vec3) q₀).symm) =ᶠ[𝓝 (cH q₀)]
      fun y : Vec3 => (Φ_H y, l_vec y) := by
    filter_upwards [hUH_open.mem_nhds hy₀_UH] with y hy
    have hq_WH : cH.symm y ∈ W_H := ⟨cH.map_target hy.1, by simpa [cH.right_inv hy.1] using hy⟩
    change tc (TotalSpace.mk' Coord5 (S.horizonEmb (cH.symm y)) (L_hor S (cH.symm y))) = (Φ_H y, l_vec y)
    rw [hval (cH.symm y) hq_WH, cH.right_inv hy.1]
  have hcd := (hpair_sm.congr_of_eventuallyEq hev_chart).contDiffWithinAt (s := Set.range (𝓘(ℝ, Vec3)))
  exact hcd

end CorotatingAndRigging

/-! ## Section 3: Gaussian-Null Geodesic Collar, Uniform Domain & Exact Exterior Dichotomy -/

section GaussianNullCollarTopology

attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- Global 5D Gaussian-null geodesic exponential map from `ℝ × ℝ × S.H` into `S.M`. -/
def psiGN (S : SmoothVacuumBlackHoleExterior) (v l : ℝ) (q : S.H) : S.M :=
  corotFlow S v (exponential (DM S) (DM_smooth S)
    (TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q)))

/-- Smoothness of `(l, q) ↦ (S.horizonEmb q, l • L_hor S q)` into `TangentBundle 𝓘(ℝ, Coord5) S.M`. -/
theorem scaledRigging_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Coord5 × Coord5) ∞
      (fun z : ℝ × S.H => (TotalSpace.mk' Coord5 (S.horizonEmb z.2) (z.1 • L_hor S z.2) :
        TangentBundle 𝓘(ℝ, Coord5) S.M)) := by
  rintro ⟨l₀, q₀⟩
  let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb q₀) (l₀ • L_hor S q₀)
  let u₁ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb q₀) (L_hor S q₀)
  let cH := chartAt Vec3 q₀
  let cM := chartAt Coord5 (S.horizonEmb q₀)
  let tc₀ := chartAt (Coord5 × Coord5) u₀
  let tc₁ := chartAt (Coord5 × Coord5) u₁
  have hL_at := L_hor_smooth S q₀
  have hq₀H : q₀ ∈ cH.source := mem_chart_source Vec3 q₀
  have hp₀M : S.horizonEmb q₀ ∈ cM.source := mem_chart_source Coord5 (S.horizonEmb q₀)
  let W_H : Set S.H := cH.source ∩ S.horizonEmb ⁻¹' cM.source
  have hWH_open : IsOpen W_H := cH.open_source.inter (cM.open_source.preimage (horizonEmb_contMDiff S).continuous)
  have hq₀_WH : q₀ ∈ W_H := ⟨hq₀H, hp₀M⟩
  have hval : ∀ (l : ℝ) (q : S.H), q ∈ W_H →
      tc₀ (TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q)) =
        ((tc₁ (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q))).1,
         l • (tc₁ (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q))).2) := by
    intro l q hq
    have h0 := tangent_chart_formula u₀ (TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q)) hq.2
    have h1 := tangent_chart_formula u₁ (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q)) hq.2
    rw [h0, h1, map_smul]
  have hmem₀ : ∀ (l : ℝ) (q : S.H), q ∈ W_H →
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ tc₀.source := fun l q hq =>
    (tangent_chart_source u₀ _).mpr hq.2
  have hcont : ContinuousAt
      (fun z : ℝ × S.H => (TotalSpace.mk' Coord5 (S.horizonEmb z.2) (z.1 • L_hor S z.2) :
        TangentBundle 𝓘(ℝ, Coord5) S.M)) (l₀, q₀) := by
    have hev : (fun z : ℝ × S.H => (TotalSpace.mk' Coord5 (S.horizonEmb z.2) (z.1 • L_hor S z.2) :
        TangentBundle 𝓘(ℝ, Coord5) S.M)) =ᶠ[𝓝 (l₀, q₀)]
        fun z => tc₀.symm ((tc₁ (TotalSpace.mk' Coord5 (S.horizonEmb z.2) (L_hor S z.2))).1,
          z.1 • (tc₁ (TotalSpace.mk' Coord5 (S.horizonEmb z.2) (L_hor S z.2))).2) := by
      filter_upwards [(isOpen_univ.prod hWH_open).mem_nhds ⟨trivial, hq₀_WH⟩] with z hz
      rw [← hval z.1 z.2 hz.2, tc₀.left_inv (hmem₀ z.1 z.2 hz.2)]
    refine ContinuousAt.congr ?_ hev.symm
    have htgt : ((tc₁ u₁).1, l₀ • (tc₁ u₁).2) ∈ tc₀.target := by
      rw [← hval l₀ q₀ hq₀_WH]; exact tc₀.map_source (hmem₀ l₀ q₀ hq₀_WH)
    have htc1_cont : ContinuousAt
        (fun q : S.H => tc₁ (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q))) q₀ :=
      ContinuousAt.comp (g := (tc₁ : TangentBundle 𝓘(ℝ, Coord5) S.M → Coord5 × Coord5))
        (tc₁.continuousOn.continuousAt (tc₁.open_source.mem_nhds ((tangent_chart_source u₁ _).mpr hp₀M)))
        hL_at.continuousAt
    have htc1_snd : ContinuousAt
        (fun z : ℝ × S.H => tc₁ (TotalSpace.mk' Coord5 (S.horizonEmb z.2) (L_hor S z.2))) (l₀, q₀) :=
      ContinuousAt.comp (g := fun q : S.H => tc₁ (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q)))
        htc1_cont continuousAt_snd
    have h1_cont : ContinuousAt
        (fun z : ℝ × S.H => (tc₁ (TotalSpace.mk' Coord5 (S.horizonEmb z.2) (L_hor S z.2))).1) (l₀, q₀) :=
      ContinuousAt.comp (g := Prod.fst) continuousAt_fst htc1_snd
    have h2_cont : ContinuousAt
        (fun z : ℝ × S.H => z.1 • (tc₁ (TotalSpace.mk' Coord5 (S.horizonEmb z.2) (L_hor S z.2))).2) (l₀, q₀) :=
      continuousAt_fst.smul (ContinuousAt.comp (g := Prod.snd) continuousAt_snd htc1_snd)
    exact ContinuousAt.comp (g := tc₀.symm)
      (tc₀.continuousOn_invFun.continuousAt (tc₀.open_target.mem_nhds htgt)) (h1_cont.prodMk h2_cont)
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  let gL : Vec3 → Coord5 × Coord5 :=
    fun y => tc₁ (TotalSpace.mk' Coord5 (S.horizonEmb (cH.symm y)) (L_hor S (cH.symm y)))
  have hL_cd : ContDiffAt ℝ ∞ gL (cH q₀) := by
    have h := (contMDiffAt_iff.mp hL_at).2
    exact h.contDiffAt (by simp [Set.range_id])
  have hL_snd : ContDiffAt ℝ ∞ (fun z : ℝ × Vec3 => gL z.2) (l₀, cH q₀) :=
    ContDiffAt.comp (g := gL) (l₀, cH q₀) hL_cd contDiffAt_snd
  have hpair_cd : ContDiffAt ℝ ∞ (fun z : ℝ × Vec3 => ((gL z.2).1, z.1 • (gL z.2).2)) (l₀, cH q₀) :=
    (contDiffAt_fst.comp (l₀, cH q₀) hL_snd).prodMk
      (contDiffAt_fst.smul (contDiffAt_snd.comp (l₀, cH q₀) hL_snd))
  have hUH_open : IsOpen (cH.target ∩ cH.symm ⁻¹' W_H) :=
    cH.continuousOn_invFun.isOpen_inter_preimage cH.open_target hWH_open
  have hev_c :
      (extChartAt 𝓘(ℝ, Coord5 × Coord5) u₀ ∘
        (fun z : ℝ × S.H => (TotalSpace.mk' Coord5 (S.horizonEmb z.2) (z.1 • L_hor S z.2) :
          TangentBundle 𝓘(ℝ, Coord5) S.M)) ∘
        (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (l₀, q₀)).symm) =ᶠ[𝓝 (l₀, cH q₀)]
      fun z : ℝ × Vec3 => ((gL z.2).1, z.1 • (gL z.2).2) := by
    filter_upwards [(isOpen_univ.prod hUH_open).mem_nhds
      ⟨trivial, ⟨cH.map_source hq₀H, by simpa [cH.left_inv hq₀H] using hq₀_WH⟩⟩] with z hz
    exact hval z.1 (cH.symm z.2) hz.2.2
  exact (hpair_cd.congr_of_eventuallyEq hev_c).contDiffWithinAt

/-- Existence of a uniform radius `l_dom > 0` on compact `S.H` where every rigging geodesic
`l ↦ exp(l • L_hor S q)` is defined on `(-l_dom, l_dom)`. -/
theorem exists_uniform_l_dom (S : SmoothVacuumBlackHoleExterior) :
    ∃ l_dom : ℝ, 0 < l_dom ∧ ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈
        exponentialDomain (DM S) (DM_smooth S) := by
  let U : Set (ℝ × S.H) :=
    (fun z : ℝ × S.H => (TotalSpace.mk' Coord5 (S.horizonEmb z.2) (z.1 • L_hor S z.2) :
      TangentBundle 𝓘(ℝ, Coord5) S.M)) ⁻¹' exponentialDomain (DM S) (DM_smooth S)
  have hU_open : IsOpen U :=
    (exponentialDomain_open (DM S) (DM_smooth S)).preimage (scaledRigging_smooth S).continuous
  have h0_sub : ({(0 : ℝ)} ×ˢ (Set.univ : Set S.H)) ⊆ U := by
    rintro ⟨l, q⟩ ⟨rfl, _⟩
    change TotalSpace.mk' Coord5 (S.horizonEmb q) ((0 : ℝ) • L_hor S q) ∈
      exponentialDomain (DM S) (DM_smooth S)
    rw [zero_smul]
    exact exponential_zero_mem (DM S) (DM_smooth S) (S.horizonEmb q)
  obtain ⟨W, V, hW_open, _, h0_W, hV_univ, hWV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU_open h0_sub
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open (0 : ℝ) (h0_W rfl)
  refine ⟨r, hr_pos, fun l hl q => ?_⟩
  have hmem : (l, q) ∈ U := hWV_sub ⟨hr_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hl),
    hV_univ (Set.mem_univ q)⟩
  exact hmem

theorem psiGN_zero (S : SmoothVacuumBlackHoleExterior) (v : ℝ) (q : S.H) :
    psiGN S v 0 q = corotFlow S v (S.horizonEmb q) := by
  simp only [psiGN, zero_smul, (exponential_zero_and_derivative (DM S) (DM_smooth S) _).1]

theorem psiGN_eq_maximalGeodesic (S : SmoothVacuumBlackHoleExterior) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {l : ℝ} (hl : l ∈ Ioo (-l_dom) l_dom) (q : S.H) :
    l ∈ geodesicTimeDomain (DM S) (DM_smooth S)
        (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q)) ∧
    psiGN S 0 l q =
      maximalGeodesic (DM S) (DM_smooth S)
        (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q)) l := by
  have hmem := (exponentialDomain_scale_iff (DM S) (DM_smooth S)
    (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q)) l).mp (hl_dom l hl q)
  refine ⟨hmem, ?_⟩
  rw [psiGN, corotFlow_zero]
  exact (exponential_radial (DM S) (DM_smooth S)
    (TotalSpace.mk' Coord5 (S.horizonEmb q) (L_hor S q)) hmem).2

theorem psiGN_axial_equiv (S : SmoothVacuumBlackHoleExterior) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    (v θ₁ θ₂ : ℝ) {l : ℝ} (hl : l ∈ Ioo (-l_dom) l_dom) (q : S.H) :
    S.axialFlow θ₁ θ₂ (psiGN S v l q) = psiGN S v l (axialH S θ₁ θ₂ q) := by
  unfold psiGN
  rw [← corotFlow_comm_axial]
  congr 1
  have hnat := (axialFlow_geodesic_naturality S θ₁ θ₂).2.2.2 _ (hl_dom l hl q)
  rw [← hnat]
  congr 1
  refine Bundle.TotalSpace.ext (horizonEmb_axialH S θ₁ θ₂ q).symm (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.horizonEmb q) (l • L_hor S q) =
    l • L_hor S (axialH S θ₁ θ₂ q)
  rw [map_smul, L_hor_axial_equiv S θ₁ θ₂ q]

theorem psiGN_smooth (S : SmoothVacuumBlackHoleExterior) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3))) 𝓘(ℝ, Coord5) ∞
      (fun z : ℝ × ℝ × S.H => psiGN S z.1 z.2.1 z.2.2)
      ((Set.univ : Set ℝ) ×ˢ (Ioo (-l_dom) l_dom ×ˢ (Set.univ : Set S.H))) := by
  have hrig : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3))) 𝓘(ℝ, Coord5 × Coord5) ∞
      (fun z : ℝ × ℝ × S.H => (TotalSpace.mk' Coord5 (S.horizonEmb z.2.2) (z.2.1 • L_hor S z.2.2) :
        TangentBundle 𝓘(ℝ, Coord5) S.M))
      ((Set.univ : Set ℝ) ×ˢ (Ioo (-l_dom) l_dom ×ˢ (Set.univ : Set S.H))) :=
    ((scaledRigging_smooth S).comp contMDiff_snd).contMDiffOn
  have hexp : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3))) 𝓘(ℝ, Coord5) ∞
      (fun z : ℝ × ℝ × S.H => exponential (DM S) (DM_smooth S)
        (TotalSpace.mk' Coord5 (S.horizonEmb z.2.2) (z.2.1 • L_hor S z.2.2)))
      ((Set.univ : Set ℝ) ×ˢ (Ioo (-l_dom) l_dom ×ˢ (Set.univ : Set S.H))) :=
    (exponential_smooth (DM S) (DM_smooth S)).comp hrig fun z hz => hl_dom z.2.1 hz.2.1 z.2.2
  exact (corotFlow_smooth S).comp_contMDiffOn (contMDiffOn_fst.prodMk hexp)

/-- Global `l < 0` exclusion: for ALL `l ∈ (-l_dom, 0)`, `psiGN S v l q ∉ S.exterior`,
proved via Clairaut's law + future-causal geodesic to `ℋ⁺` + `Causal.trans_chronological`. -/
theorem psiGN_neg_not_mem_exterior (S : SmoothVacuumBlackHoleExterior) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    (v : ℝ) {l : ℝ} (hl : l ∈ Ioo (-l_dom) 0) (q : S.H) :
    psiGN S v l q ∉ S.exterior := by
  intro hext
  -- Reduce to `v = 0` by `corotFlow (-v)`
  have hext0 : psiGN S 0 l q ∈ S.exterior := by
    have h := corotFlow_mem_exterior S (-v) hext
    simpa only [psiGN, corotFlow_neg_cancel, corotFlow_zero] using h
  -- Follow the future-directed null geodesic `γ τ = exp(τ • (-L_hor S q))` from `τ = 0` to `τ = -l > 0`
  let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb q) (-L_hor S q)
  let γ : ℝ → S.M := maximalGeodesic (DM S) (DM_smooth S) u₀
  have hdom : ∀ τ ∈ Icc (0 : ℝ) (-l), τ ∈ geodesicTimeDomain (DM S) (DM_smooth S) u₀ := by
    intro τ ⟨hτ0, hτ1⟩
    have hnt_mem : -τ ∈ Ioo (-l_dom) l_dom := ⟨by linarith [hl.1], by linarith [hl.1, hl.2]⟩
    have hsc : scaleVector τ u₀ = TotalSpace.mk' Coord5 (S.horizonEmb q) ((-τ) • L_hor S q) := by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change τ • (-L_hor S q) = (-τ) • L_hor S q
      rw [smul_neg, neg_smul]
    exact (exponentialDomain_scale_iff (DM S) (DM_smooth S) u₀ τ).mp (hsc ▸ hl_dom (-τ) hnt_mem q)
  have hγ0 : γ 0 = S.horizonEmb q :=
    congrArg Bundle.TotalSpace.proj (maximalGeodesic_initial (DM S) (DM_smooth S) u₀)
  have hγ_end : γ (-l) = psiGN S 0 l q := by
    have h1 := (exponential_radial (DM S) (DM_smooth S) u₀ (hdom (-l) ⟨by linarith [hl.2], le_rfl⟩)).2
    change maximalGeodesic (DM S) (DM_smooth S) u₀ (-l) = _
    rw [← h1, psiGN, corotFlow_zero]
    congr 1
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change (-l) • (-L_hor S q) = l • L_hor S q
    rw [neg_smul, smul_neg, neg_neg]
  have hγ_null : ∀ τ ∈ Icc (0 : ℝ) (-l),
      S.g.form (γ τ) (curveVelocity (I := 𝓘(ℝ, Coord5)) γ τ)
        (curveVelocity (I := 𝓘(ℝ, Coord5)) γ τ) = 0 := by
    intro τ hτ
    have h := maximalGeodesic_energy S.g.toPseudoRiemannianMetric (DM_smooth S) (DM_compatible S) u₀ (hdom τ hτ)
    simpa [u₀, map_neg, L_hor_null S q] using h
  have hγ_clairaut : ∀ τ ∈ Icc (0 : ℝ) (-l),
      S.g.form (γ τ) (S.horizon.generator (γ τ)) (curveVelocity (I := 𝓘(ℝ, Coord5)) γ τ) = -1 := by
    intro τ hτ
    have hk := horizon_generator_killing S
    have h := maximalGeodesic_clairaut S.g.toPseudoRiemannianMetric (DM_smooth S) (DM_compatible S)
      hk.1 hk.2 u₀ (hdom τ hτ)
    simpa [u₀, map_neg, L_hor_pair_K S q] using h
  have hγ_ne : ∀ τ ∈ Icc (0 : ℝ) (-l), curveVelocity (I := 𝓘(ℝ, Coord5)) γ τ ≠ 0 := by
    intro τ hτ h0
    have h := hγ_clairaut τ hτ; rw [h0, map_zero] at h; norm_num at h
  -- `g(T_orient(γ τ), γ'(τ)) < 0` for all `τ ∈ [0, -l]` by IVT + Lorentz cone
  have hγ_fut : ∀ τ ∈ Icc (0 : ℝ) (-l),
      S.g.form (γ τ) (S.timeOrient.field (γ τ)) (curveVelocity (I := 𝓘(ℝ, Coord5)) γ τ) < 0 := by
    let φ : ℝ → ℝ := fun τ => S.g.form (γ τ) (S.timeOrient.field (γ τ)) (curveVelocity (I := 𝓘(ℝ, Coord5)) γ τ)
    have hφ0 : φ 0 < 0 := by
      have hinit := maximalGeodesic_initial (DM S) (DM_smooth S) u₀
      have hval := congrArg (fun w : TangentBundle 𝓘(ℝ, Coord5) S.M =>
        S.g.form w.1 (S.timeOrient.field w.1) w.2) hinit
      change φ 0 = S.g.form (S.horizonEmb q) (S.timeOrient.field (S.horizonEmb q)) (-L_hor S q) at hval
      rw [hval, map_neg]
      linarith [L_hor_past S q]
    have hφ_ne : ∀ τ ∈ Icc (0 : ℝ) (-l), φ τ ≠ 0 := by
      intro τ hτ h0
      have hfc : S.g.FutureCausalAt (S.timeOrient.field (γ τ)) (curveVelocity (I := 𝓘(ℝ, Coord5)) γ τ) :=
        ⟨(hγ_null τ hτ).le, h0.le⟩
      have hneg := S.g.pair_neg_of_future (S.timeOrient.timelike (γ τ))
        (S.timeOrient.timelike (γ τ)) (S.timeOrient.timelike (γ τ)) hfc (hγ_ne τ hτ)
      linarith
    have hφ_cont : ContinuousOn φ (Icc 0 (-l)) := by
      let I_geo := geodesicTimeDomain (DM S) (DM_smooth S) u₀
      have hsm_γ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ I_geo :=
        (maximalGeodesic_spec (DM S) (DM_smooth S) u₀).1.1
      have hopen : IsOpen I_geo := geodesicTimeDomain_open (DM S) (DM_smooth S) u₀
      have hγ_sub : Continuous (fun t : I_geo => γ t.1) := hsm_γ.continuousOn.domRestrict
      have hT_sub : Continuous (fun t : I_geo =>
          TotalSpace.mk' Coord5 (γ t.1) (S.timeOrient.field (γ t.1))) :=
        S.timeOrient.continuous.comp hγ_sub
      have hV_sub : Continuous (fun t : I_geo =>
          TotalSpace.mk' Coord5 (γ t.1) (curveVelocity (I := 𝓘(ℝ, Coord5)) γ t.1)) := by
        rw [continuous_iff_continuousAt]
        intro t
        have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ t.1 := hsm_γ.contMDiffAt (hopen.mem_nhds t.2)
        have htm : ContinuousAt (tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ)
            (TotalSpace.mk' ℝ t.1 (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
          (hγ_at.contMDiffAt_tangentMap (m := ∞) (by simp)).continuousAt
        have h1 : ContinuousAt
            (fun r : ℝ => (TotalSpace.mk' ℝ r (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) t.1 :=
          ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
            (continuous_id.prodMk continuous_const)).continuousAt
        have hcomp : ContinuousAt (fun r : ℝ => tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ
            (TotalSpace.mk' ℝ r (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) t.1 :=
          ContinuousAt.comp (g := tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ)
            (f := fun r : ℝ => (TotalSpace.mk' ℝ r (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) htm h1
        exact hcomp.comp continuous_subtype_val.continuousAt
      have hφ_sub : Continuous (fun t : I_geo => φ t.1) :=
        S.g.continuous_pair hγ_sub hT_sub hV_sub
      exact (continuousOn_iff_continuous_domRestrict.mpr hφ_sub).mono hdom
    intro τ hτ
    by_contra hge; push Not at hge
    have hpos : 0 < φ τ := lt_of_le_of_ne hge (Ne.symm (hφ_ne τ hτ))
    obtain ⟨t, ht, ht0⟩ := isPreconnected_Icc.intermediate_value
      ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ (hφ_cont.mono fun x hx => ⟨hx.1, hx.2.trans hτ.2⟩) ⟨hφ0.le, hpos.le⟩
    exact hφ_ne t ⟨ht.1, ht.2.trans hτ.2⟩ ht0
  have hpiece : S.timeOrient.CausalPiece (S.horizonEmb q) (psiGN S 0 l q) := by
    refine ⟨{
      start := 0
      finish := -l
      ordered := by linarith [hl.2]
      curve := γ
      start_eq := hγ0
      finish_eq := hγ_end
      smooth := fun τ hτ => ((maximalGeodesic_spec (DM S) (DM_smooth S) u₀).1.1).contMDiffAt
        ((geodesicTimeDomain_open (DM S) (DM_smooth S) u₀).mem_nhds (hdom τ hτ)) }, fun τ hτ => ?_⟩
    exact ⟨⟨(hγ_null τ hτ).le, (hγ_fut τ hτ).le⟩, hγ_ne τ hτ⟩
  have hcausal : S.timeOrient.Causal (S.horizonEmb q) (psiGN S 0 l q) :=
    Relation.ReflTransGen.single hpiece
  obtain ⟨b, hb_end, hchr⟩ := hext0.1
  have hp_past : S.horizonEmb q ∈ S.timeOrient.chronologicalPast S.endRegion :=
    ⟨b, hb_end, hcausal.trans_chronological hchr⟩
  have hp_hor : S.horizonEmb q ∈ S.futureHorizon := by
    change S.horizonEmb q ∈ futureHorizonOf S.timeOrient S.endChart S.R_end
    rw [← S.horizon_range]; exact ⟨(0, q), by simp [S.horizon_map_eq, S.station_zero]⟩
  exact hp_hor.1.2 ((isOpen_exterior S).interior_eq.symm ▸ ⟨hp_past, hp_hor.2⟩)

private theorem psiGN_chart_smooth (S : SmoothVacuumBlackHoleExterior) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    (cH : OpenPartialHomeomorph S.H Vec3) (hcH : cH ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) ∞
      (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (cH.symm z.2.2))
      ((Set.univ : Set ℝ) ×ˢ (Ioo (-l_dom) l_dom ×ˢ cH.target)) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × Vec3) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3))) ∞
      (fun z : ℝ × ℝ × Vec3 => (z.1, (z.2.1, cH.symm z.2.2)))
      ((Set.univ : Set ℝ) ×ˢ (Ioo (-l_dom) l_dom ×ˢ cH.target)) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn.prodMk
        ((contMDiffOn_symm_of_mem_maximalAtlas hcH).comp
          (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn fun z hz => hz.2.2))
  exact (psiGN_smooth S hl_dom).comp h1 fun z hz => ⟨trivial, hz.2.1, trivial⟩

/-- Local diffeomorphism chart `Φ_q (v, l, u) = psiGN S v l (cH.symm u)` at `q : S.H`:
bijective differential at `(0, 0, cH q)` and local box with `O_q ∩ ∂ℰ = {l = 0}` and
`Φ_q (v, l, u) ∈ S.exterior ↔ 0 < l`. -/
theorem psiGN_local_diffeo_box (S : SmoothVacuumBlackHoleExterior) {l_dom : ℝ} (hl_dom_pos : 0 < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    (q₀ : S.H) :
    let cH := chartAt Vec3 q₀
    ∃ δ : ℝ, 0 < δ ∧ δ < l_dom ∧ Metric.ball (cH q₀) δ ⊆ cH.target ∧
      (∀ v ∈ Ioo (-δ) δ, ∀ l ∈ Ioo (-δ) δ, ∀ u ∈ Metric.ball (cH q₀) δ,
        Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
          (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (cH.symm z.2.2)) (v, l, u))) ∧
      (IsOpen ((fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (cH.symm z.2.2)) ''
        (Ioo (-δ) δ ×ˢ (Ioo (-δ) δ ×ˢ Metric.ball (cH q₀) δ)))) ∧
      (∀ v ∈ Ioo (-δ) δ, ∀ l ∈ Ioo (-δ) δ, ∀ u ∈ Metric.ball (cH q₀) δ,
        psiGN S v l (cH.symm u) ∈ S.exterior ↔ 0 < l) := by
  let cH := chartAt Vec3 q₀
  have hcH : cH ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H := IsManifold.chart_mem_maximalAtlas q₀
  have hq₀H : q₀ ∈ cH.source := mem_chart_source Vec3 q₀
  let Φ : ℝ × ℝ × Vec3 → S.M := fun z => psiGN S z.1 z.2.1 (cH.symm z.2.2)
  let D : Set (ℝ × ℝ × Vec3) := Set.univ ×ˢ (Ioo (-l_dom) l_dom ×ˢ cH.target)
  have hD_open : IsOpen D := isOpen_univ.prod (isOpen_Ioo.prod cH.open_target)
  have hz₀_D : ((0 : ℝ), (0 : ℝ), cH q₀) ∈ D :=
    ⟨trivial, ⟨by linarith, hl_dom_pos⟩, cH.map_source hq₀H⟩
  have hΦ_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) ∞ Φ D :=
    psiGN_chart_smooth S hl_dom cH hcH
  -- Bijectivity of `mfderiv Φ (0, 0, cH q₀)`
  have hdim5 : Module.finrank ℝ (ℝ × ℝ × Vec3) = Module.finrank ℝ Coord5 := by
    simp [Module.finrank_prod]
  have hΦ_bij0 : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) Φ (0, 0, cH q₀)) := by
    have hΦ_at := (hΦ_sm.contMDiffAt (hD_open.mem_nhds hz₀_D)).mdifferentiableAt (by simp)
    -- Compute images of `(a, 0, 0)`, `(0, b, 0)`, `(0, 0, w)`
    have hv_a : ∀ a : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) Φ (0, 0, cH q₀) (a, 0, 0) =
        a • S.horizon.generator (S.horizonEmb q₀) := by
      intro a
      have hcur : Φ ∘ (fun t : ℝ => (t, (0 : ℝ), cH q₀)) = fun t => corotFlow S t (S.horizonEmb q₀) := by
        funext t; simp [Φ, psiGN_zero, cH.left_inv hq₀H]
      have hd_c : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × Vec3) (fun t : ℝ => (t, (0 : ℝ), cH q₀)) 0 :=
        ((contDiff_id.prodMk (contDiff_const.prodMk contDiff_const) :
          ContDiff ℝ ∞ (fun t : ℝ => (t, (0 : ℝ), cH q₀))).contMDiff).mdifferentiable (by simp) 0
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5))
        (0 : ℝ) hΦ_at hd_c a
      have hdc_val : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × Vec3) (fun t : ℝ => (t, (0 : ℝ), cH q₀)) 0 a = (a, 0, 0) := by
        have hfd : HasFDerivAt (fun t : ℝ => (t, (0 : ℝ), cH q₀))
            ((ContinuousLinearMap.id ℝ ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] Vec3))) (0 : ℝ) :=
          (hasFDerivAt_id (0 : ℝ)).prodMk ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const (cH q₀) (0 : ℝ)))
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × Vec3) (fun t : ℝ => (t, (0 : ℝ), cH q₀)) (0 : ℝ) a : ℝ × ℝ × Vec3) = (a, 0, 0)
        rw [mfderiv_eq_fderiv, hfd.fderiv]; simp; rfl
      rw [hcur, hdc_val] at hc
      have hsm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => corotFlow S t (S.horizonEmb q₀)) 0 a =
          a • S.horizon.generator (S.horizonEmb q₀) := by
        rw [← corotFlow_gen S (S.horizonEmb q₀), show a = a • (1 : ℝ) by simp, map_smul]; simp
      exact hc.symm.trans hsm
    have hv_b : ∀ b : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) Φ (0, 0, cH q₀) (0, b, 0) =
        b • L_hor S q₀ := by
      intro b
      have hcur : Φ ∘ (fun t : ℝ => ((0 : ℝ), t, cH q₀)) =
          fun t => exponential (DM S) (DM_smooth S) (TotalSpace.mk' Coord5 (S.horizonEmb q₀) (t • L_hor S q₀)) := by
        funext t
        dsimp only [Function.comp_apply, Φ, psiGN]
        rw [corotFlow_zero, cH.left_inv hq₀H]
      have hd_c : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × Vec3) (fun t : ℝ => ((0 : ℝ), t, cH q₀)) 0 :=
        ((contDiff_const.prodMk (contDiff_id.prodMk contDiff_const) :
          ContDiff ℝ ∞ (fun t : ℝ => ((0 : ℝ), t, cH q₀))).contMDiff).mdifferentiable (by simp) (0 : ℝ)
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5))
        (0 : ℝ) hΦ_at hd_c b
      have hdc_val : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × Vec3) (fun t : ℝ => ((0 : ℝ), t, cH q₀)) 0 b = (0, b, 0) := by
        have hfd : HasFDerivAt (fun t : ℝ => ((0 : ℝ), t, cH q₀))
            ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Vec3))) (0 : ℝ) :=
          (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (cH q₀) (0 : ℝ)))
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × Vec3) (fun t : ℝ => ((0 : ℝ), t, cH q₀)) (0 : ℝ) b : ℝ × ℝ × Vec3) = (0, b, 0)
        rw [mfderiv_eq_fderiv, hfd.fderiv]; simp; rfl
      rw [hcur, hdc_val] at hc
      have hsm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
          (fun t => exponential (DM S) (DM_smooth S) (TotalSpace.mk' Coord5 (S.horizonEmb q₀) (t • L_hor S q₀)))
          (0 : ℝ) b = b • L_hor S q₀ := by
        let exp0 : Coord5 → S.M := fun v =>
          exponential (DM S) (DM_smooth S) (TotalSpace.mk' Coord5 (S.horizonEmb q₀) v)
        have hexp0_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ exp0 (0 : Coord5) := by
          have hsec : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5 × Coord5) ∞
              (fun v : Coord5 => (TotalSpace.mk' Coord5 (S.horizonEmb q₀) v : TangentBundle 𝓘(ℝ, Coord5) S.M)) (0 : Coord5) := by
            let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb q₀) (0 : Coord5)
            let cM := chartAt Coord5 (S.horizonEmb q₀)
            let tc := chartAt (Coord5 × Coord5) u₀
            have hpM : S.horizonEmb q₀ ∈ cM.source := mem_chart_source Coord5 (S.horizonEmb q₀)
            let L : Coord5 →L[ℝ] Coord5 := mvfderiv 𝓘(ℝ, Coord5) cM (S.horizonEmb q₀)
            have hval : ∀ v : Coord5, tc (TotalSpace.mk' Coord5 (S.horizonEmb q₀) v) = (cM (S.horizonEmb q₀), L v) :=
              fun v => tangent_chart_formula u₀ (TotalSpace.mk' Coord5 (S.horizonEmb q₀) v) hpM
            have hmem : ∀ v : Coord5, TotalSpace.mk' Coord5 (S.horizonEmb q₀) v ∈ tc.source :=
              fun v => (tangent_chart_source u₀ _).mpr hpM
            have hlin : ContDiff ℝ ∞ (fun v : Coord5 => (cM (S.horizonEmb q₀), L v)) :=
              contDiff_const.prodMk L.contDiff
            rw [contMDiffAt_iff]
            refine ⟨?_, ?_⟩
            · have hmap : (fun v : Coord5 => (TotalSpace.mk' Coord5 (S.horizonEmb q₀) v :
                  TangentBundle 𝓘(ℝ, Coord5) S.M)) = fun v => tc.symm (cM (S.horizonEmb q₀), L v) := by
                funext v; rw [← hval v, tc.left_inv (hmem v)]
              rw [hmap]
              exact (tc.continuousOn_invFun.continuousAt (tc.open_target.mem_nhds
                (by rw [← hval 0]; exact tc.map_source (hmem 0)))).comp hlin.continuous.continuousAt
            · have hfun : (extChartAt 𝓘(ℝ, Coord5 × Coord5) u₀ ∘
                  (fun v : Coord5 => (TotalSpace.mk' Coord5 (S.horizonEmb q₀) v : TangentBundle 𝓘(ℝ, Coord5) S.M)) ∘
                  (extChartAt 𝓘(ℝ, Coord5) (0 : Coord5)).symm) =
                  fun v : Coord5 => (cM (S.horizonEmb q₀), L v) := by
                funext v; exact hval v
              rw [hfun]
              exact hlin.contDiffAt.contDiffWithinAt
          exact ((exponential_smooth (DM S) (DM_smooth S)).contMDiffAt
            ((exponentialDomain_open (DM S) (DM_smooth S)).mem_nhds
              (exponential_zero_mem (DM S) (DM_smooth S) (S.horizonEmb q₀)))).comp (0 : Coord5) hsec
        let v₀ : Coord5 := L_hor S q₀
        have hd_l : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t : ℝ => t • v₀) (0 : ℝ) :=
          ((contDiff_id.smul (contDiff_const (c := v₀)) : ContDiff ℝ ∞ (fun t : ℝ => t • v₀)).contMDiff).mdifferentiable
            (by simp) (0 : ℝ)
        have hexp0_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) exp0 ((0 : ℝ) • v₀) := by
          rw [zero_smul]; exact hexp0_at.mdifferentiableAt (by simp)
        have hc2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5))
          (0 : ℝ) hexp0_md hd_l b
        have hlin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t : ℝ => t • v₀) (0 : ℝ) b = b • v₀ := by
          rw [mfderiv_eq_fderiv, ((hasDerivAt_id' (0 : ℝ)).smul_const v₀).hasFDerivAt.fderiv]; simp; rfl
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (exp0 ∘ fun t : ℝ => t • v₀) (0 : ℝ) b = _
        rw [hc2, hlin, zero_smul, (exponential_zero_and_derivative (DM S) (DM_smooth S) (S.horizonEmb q₀)).2]
        rfl
      exact hc.symm.trans hsm
    have hv_w : ∀ w : Vec3, mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) Φ (0, 0, cH q₀) (0, 0, w) =
        mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q₀
          ((mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) cH q₀).inverse w) := by
      intro w
      have hcur : Φ ∘ (fun u : Vec3 => ((0 : ℝ), (0 : ℝ), u)) = S.horizonEmb ∘ cH.symm := by
        funext u; simp [Φ, psiGN_zero, corotFlow_zero]
      have hd_c : MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ × ℝ × Vec3)
          (fun u : Vec3 => ((0 : ℝ), (0 : ℝ), u)) (cH q₀) :=
        ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_id) :
          ContDiff ℝ ∞ (fun u : Vec3 => ((0 : ℝ), (0 : ℝ), u))).contMDiff).mdifferentiable (by simp) (cH q₀)
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, ℝ × ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5))
        (cH q₀) hΦ_at hd_c w
      have hdc_val : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ × ℝ × Vec3) (fun u : Vec3 => ((0 : ℝ), (0 : ℝ), u)) (cH q₀) w =
          (0, 0, w) := by
        rw [mfderiv_eq_fderiv, ((hasFDerivAt_const (0 : ℝ) (cH q₀)).prodMk
          ((hasFDerivAt_const (0 : ℝ) (cH q₀)).prodMk (hasFDerivAt_id (cH q₀)))).fderiv]; simp; rfl
      rw [hcur, hdc_val] at hc
      have hc2 := mfderiv_comp_apply (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Coord5))
        (cH q₀) (by rw [cH.left_inv hq₀H]; exact (horizonEmb_contMDiff S).mdifferentiable (by simp) q₀)
        ((contMDiffAt_symm_of_mem_maximalAtlas hcH (cH.map_source hq₀H)).mdifferentiableAt (by simp)) w
      have hinv := AtlasChart.field_eq_inverse_derivative cH hcH (cH.map_source hq₀H) w
      have haux : ∀ {r : S.H} (hr : r = q₀),
          mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb r (AtlasChart.field cH w r) =
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q₀
              ((mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) cH q₀).inverse w) := by
        rintro _ rfl; rfl
      rw [← hc, hc2, ← hinv]
      exact haux (cH.left_inv hq₀H)
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) Φ (0, 0, cH q₀)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b, w⟩ h0
      have hsum : (a, b, w) = (a, (0 : ℝ), (0 : Vec3)) + ((0 : ℝ), b, (0 : Vec3)) + ((0 : ℝ), (0 : ℝ), w) := by
        ext <;> simp
      rw [hsum, map_add, map_add, hv_a a, hv_b b, hv_w w] at h0
      set w' := (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) cH q₀).inverse w
      have hp0 : S.horizon.map (0, q₀) = S.horizonEmb q₀ := by simp [S.horizon_map_eq, S.station_zero]
      have hKn : S.g.form (S.horizonEmb q₀) (S.horizon.generator (S.horizonEmb q₀))
          (S.horizon.generator (S.horizonEmb q₀)) = 0 := by
        rw [← hp0]; exact S.horizon.generator_null (0, q₀)
      have hb0 : b = 0 := by
        have h := congrArg (S.g.form (S.horizonEmb q₀) (S.horizon.generator (S.horizonEmb q₀))) h0
        simp only [map_add, map_smul, map_zero, smul_eq_mul, hKn, L_hor_pair_K S q₀,
          horizonEmb_tangent_orth_generator S q₀ w', mul_zero, mul_one, zero_add, add_zero] at h
        exact h
      rw [hb0, zero_smul, add_zero] at h0
      have hw'_0 : w' = 0 := by
        by_contra hne
        have h := congrArg (S.g.form (S.horizonEmb q₀) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q₀ w')) h0
        simp only [map_add, map_smul, map_zero, smul_eq_mul, S.g.symmetric (S.horizonEmb q₀) _
          (S.horizon.generator (S.horizonEmb q₀)), horizonEmb_tangent_orth_generator S q₀ w',
          mul_zero, zero_add] at h
        exact (gH_pos S q₀ hne).ne' h
      have hw0 : w = 0 := by
        have hinv := AtlasChart.deriv_invertible cH hcH hq₀H
        have h1 : (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) cH q₀) w' = (w : TangentSpace 𝓘(ℝ, Vec3) (cH q₀)) :=
          hinv.self_apply_inverse w
        rw [hw'_0, map_zero] at h1
        exact h1.symm
      rw [hw'_0, map_zero, add_zero] at h0
      have ha0 : a = 0 := by
        have hKne : S.horizon.generator (S.horizonEmb q₀) ≠ 0 := by
          rw [← hp0]; exact S.horizon.generator_ne_zero (0, q₀)
        exact (smul_eq_zero.mp h0).resolve_right hKne
      change (a, b, w) = ((0 : ℝ), (0 : ℝ), (0 : Vec3))
      rw [ha0, hb0, hw0]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim5).mp hinj⟩
  -- Apply `local_diffeo_of_bijective_mfderiv` at `(0, 0, cH q₀)`
  obtain ⟨η, U, g_inv, hη_pos, hball_sub, hU_open, hfx₀_U, himg, hinj, hleft, hright, _, _, hbij_all⟩ :=
    local_diffeo_of_bijective_mfderiv hdim5 hD_open hz₀_D hΦ_sm hΦ_bij0
  -- Topological embedding `T_hor : ℝ × S.H → S.M := (v, r) ↦ psiGN S v 0 r` onto `S.futureHorizon`
  let T_corot : HorizonCylinder S.H ≃ₜ HorizonCylinder S.H :=
    { toFun := fun z => (z.1, axialH S (S.Ω₁ * z.1) (S.Ω₂ * z.1) z.2)
      invFun := fun z => (z.1, axialH S (-(S.Ω₁ * z.1)) (-(S.Ω₂ * z.1)) z.2)
      left_inv := fun ⟨v, r⟩ => Prod.ext rfl (by
        dsimp only; rw [← axialH_add, neg_add_cancel, neg_add_cancel, axialH_zero])
      right_inv := fun ⟨v, r⟩ => Prod.ext rfl (by
        dsimp only; rw [← axialH_add, add_neg_cancel, add_neg_cancel, axialH_zero])
      continuous_toFun := continuous_fst.prodMk ((axialH_smooth S).continuous.comp
        (((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_fst)).prodMk continuous_snd))
      continuous_invFun := continuous_fst.prodMk ((axialH_smooth S).continuous.comp
        (((continuous_const.mul continuous_fst).neg.prodMk (continuous_const.mul continuous_fst).neg).prodMk continuous_snd)) }
  have hT_eq : S.horizon.map ∘ T_corot = fun z : ℝ × S.H => psiGN S z.1 0 z.2 := by
    funext ⟨v, r⟩; simp [T_corot, psiGN_zero, corotFlow_horizon]
  have hT_emb : Topology.IsEmbedding (fun z : ℝ × S.H => psiGN S z.1 0 z.2) := by
    rw [← hT_eq]; exact S.horizon.embedded.isEmbedding.comp T_corot.isEmbedding
  have hT_range : Set.range (fun z : ℝ × S.H => psiGN S z.1 0 z.2) = S.futureHorizon := by
    rw [← hT_eq, Set.range_comp, T_corot.surjective.range_eq, Set.image_univ]; exact S.horizon_range
  -- Pick `r₁ > 0` so `J := Ioo (-r₁) r₁ ×ˢ (cH.source ∩ cH⁻¹' ball (cH q₀) r₁)` maps into `ball (0, 0, cH q₀) η`
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp cH.open_target (cH q₀) (cH.map_source hq₀H)
  let r₂ : ℝ := min (min r₁ (η / 2)) (l_dom / 2)
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; positivity
  let J : Set (ℝ × S.H) := Ioo (-r₂) r₂ ×ˢ (cH.source ∩ cH ⁻¹' Metric.ball (cH q₀) r₂)
  have hJ_open : IsOpen J :=
    isOpen_Ioo.prod (cH.continuousOn.isOpen_inter_preimage cH.open_source Metric.isOpen_ball)
  obtain ⟨V_emb, hV_open, hV_eq⟩ := hT_emb.isOpen_iff.mp hJ_open
  have hV_inter : V_emb ∩ S.futureHorizon = (fun z : ℝ × S.H => psiGN S z.1 0 z.2) '' J := by
    ext p
    constructor
    · rintro ⟨hpV, hpH⟩
      rw [← hT_range] at hpH
      rcases hpH with ⟨z, rfl⟩
      have hzJ : z ∈ J := by rw [← hV_eq]; exact hpV
      exact ⟨z, hzJ, rfl⟩
    · rintro ⟨z, hzJ, rfl⟩
      exact ⟨by rw [← hV_eq] at hzJ; exact hzJ, hT_range ▸ ⟨z, rfl⟩⟩
  let W_amb : Set S.M := U ∩ V_emb ∩ S.timeOrient.chronologicalFuture S.endRegion
  have hW_open : IsOpen W_amb :=
    (hU_open.inter hV_open).inter (S.timeOrient.isOpen_chronologicalFuture S.endRegion)
  have hp₀_W : Φ (0, 0, cH q₀) ∈ W_amb := by
    have h0q : Φ (0, 0, cH q₀) = S.horizonEmb q₀ := by
      simp [Φ, psiGN_zero, corotFlow_zero, cH.left_inv hq₀H]
    have hhor : S.horizonEmb q₀ ∈ S.futureHorizon := by
      change S.horizonEmb q₀ ∈ futureHorizonOf S.timeOrient S.endChart S.R_end
      rw [← S.horizon_range]; exact ⟨(0, q₀), by simp [S.horizon_map_eq, S.station_zero]⟩
    have hpV : S.horizonEmb q₀ ∈ V_emb := by
      have hzJ : ((0 : ℝ), q₀) ∈ J := ⟨⟨by linarith, hr₂_pos⟩, hq₀H, Metric.mem_ball_self hr₂_pos⟩
      have := hV_inter.symm ▸ Set.mem_image_of_mem (fun z : ℝ × S.H => psiGN S z.1 0 z.2) hzJ
      simpa [psiGN_zero, corotFlow_zero] using this.1
    exact ⟨⟨hfx₀_U, h0q ▸ hpV⟩, h0q ▸ hhor.2⟩
  have hΦ_cont0 : ContinuousAt Φ (0, 0, cH q₀) := (hΦ_sm.contMDiffAt (hD_open.mem_nhds hz₀_D)).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp (hΦ_cont0.preimage_mem_nhds (hW_open.mem_nhds hp₀_W))
  let δ : ℝ := min (min δ₀ r₂) (η / 2)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_ldom : δ < l_dom := by
    have : δ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
    have : r₂ ≤ l_dom / 2 := min_le_right _ _
    linarith
  have hδ_ball_target : Metric.ball (cH q₀) δ ⊆ cH.target :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _) |>.trans
      ((min_le_left _ _).trans (min_le_left _ _)))).trans hr₁_sub
  let Box : Set (ℝ × ℝ × Vec3) := Ioo (-δ) δ ×ˢ (Ioo (-δ) δ ×ˢ Metric.ball (cH q₀) δ)
  have hBox_ball_η : Box ⊆ Metric.ball ((0 : ℝ), (0 : ℝ), cH q₀) η := by
    rintro ⟨v, l, u⟩ ⟨hv, hl, hu⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    have hδη : δ < η := by linarith [min_le_right (min δ₀ r₂) (η / 2)]
    exact ⟨by simpa [Real.dist_eq, abs_lt] using ⟨lt_trans (neg_lt_neg hδη) hv.1, lt_trans hv.2 hδη⟩,
      by simpa [Real.dist_eq, abs_lt] using ⟨lt_trans (neg_lt_neg hδη) hl.1, lt_trans hl.2 hδη⟩,
      lt_trans (Metric.mem_ball.mp hu) hδη⟩
  have hBox_W : ∀ z ∈ Box, Φ z ∈ W_amb := by
    rintro ⟨v, l, u⟩ ⟨hv, hl, hu⟩
    apply hδ₀_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    have hδ0 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by simpa [Real.dist_eq, abs_lt] using ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      by simpa [Real.dist_eq, abs_lt] using ⟨by linarith [hl.1], by linarith [hl.2]⟩,
      lt_of_lt_of_le (Metric.mem_ball.mp hu) hδ0⟩
  have hBox_open : IsOpen Box := isOpen_Ioo.prod (isOpen_Ioo.prod Metric.isOpen_ball)
  have hO_open : IsOpen (Φ '' Box) :=
    isOpen_image_of_bijective_mfderiv hdim5 hBox_open (hΦ_sm.mono (hBox_ball_η.trans hball_sub))
      (fun z hz => hbij_all z (hBox_ball_η hz))
  -- Key frontier identity on `Box`: `Φ (v, l, u) ∈ frontier S.exterior ↔ l = 0`!
  have hfront_iff : ∀ z ∈ Box, Φ z ∈ frontier S.exterior → z.2.1 = 0 := by
    rintro ⟨v, l, u⟩ hz hfr
    have hW := hBox_W (v, l, u) hz
    have hH : Φ (v, l, u) ∈ V_emb ∩ S.futureHorizon := ⟨hW.1.2, hfr, hW.2⟩
    rw [hV_inter] at hH
    rcases hH with ⟨⟨v', r'⟩, ⟨hv', hr'H, hr'b⟩, hEq⟩
    let z' : ℝ × ℝ × Vec3 := (v', 0, cH r')
    have hz'_ball : z' ∈ Metric.ball ((0 : ℝ), (0 : ℝ), cH q₀) η := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      have hr2η : r₂ < η := by
        have h1 : r₂ ≤ min r₁ (η / 2) := min_le_left _ _
        have h2 : min r₁ (η / 2) ≤ η / 2 := min_le_right _ _
        linarith
      dsimp only [z']
      exact ⟨by simpa [Real.dist_eq, abs_lt] using ⟨lt_trans (neg_lt_neg hr2η) hv'.1, lt_trans hv'.2 hr2η⟩,
        by simpa [Real.dist_eq] using hη_pos,
        lt_trans (Metric.mem_ball.mp hr'b) hr2η⟩
    have hΦz' : Φ z' = Φ (v, l, u) := by
      simpa [Φ, z', cH.left_inv hr'H] using hEq
    have hzz : z' = (v, l, u) := hinj hz'_ball (hBox_ball_η hz) hΦz'
    exact (congrArg (fun p : ℝ × ℝ × Vec3 => p.2.1) hzz).symm
  -- Connectedness dichotomy on the positive half-box `Box⁺ = {z ∈ Box | 0 < z.2.1}`
  let BoxPos : Set (ℝ × ℝ × Vec3) := Ioo (-δ) δ ×ˢ (Ioo 0 δ ×ˢ Metric.ball (cH q₀) δ)
  have hBoxPos_sub : BoxPos ⊆ Box := fun z ⟨hv, ⟨hl0, hlδ⟩, hu⟩ => ⟨hv, ⟨by linarith, hlδ⟩, hu⟩
  have hBoxPos_conn : IsPreconnected (Φ '' BoxPos) := by
    have hconn : IsPreconnected BoxPos :=
      isPreconnected_Ioo.prod (isPreconnected_Ioo.prod (convex_ball (cH q₀) δ).isPreconnected)
    exact hconn.image Φ (hΦ_sm.continuousOn.mono ((hBoxPos_sub.trans hBox_ball_η).trans hball_sub))
  have hBoxPos_disj_fr : Disjoint (Φ '' BoxPos) (frontier S.exterior) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hfr
    linarith [hfront_iff z (hBoxPos_sub hz) hfr, hz.2.1.1]
  -- `Φ '' Box` meets `S.exterior` because `S.horizonEmb q₀ ∈ frontier S.exterior ⊆ closure S.exterior`
  have hBoxPos_inter_ext : (Φ '' BoxPos ∩ S.exterior).Nonempty := by
    have hp₀_cl : Φ (0, 0, cH q₀) ∈ closure S.exterior := by
      have h0 : Φ (0, 0, cH q₀) = S.horizonEmb q₀ := by
        simp [Φ, psiGN_zero, corotFlow_zero, cH.left_inv hq₀H]
      rw [h0]
      exact (S.horizonEmb_range ▸ Set.mem_range_self q₀ : S.horizonEmb q₀ ∈ S.slice ∩ frontier S.exterior).2.1
    have hp₀_O : Φ (0, 0, cH q₀) ∈ Φ '' Box :=
      ⟨(0, 0, cH q₀), ⟨⟨by linarith, hδ_pos⟩, ⟨by linarith, hδ_pos⟩, Metric.mem_ball_self hδ_pos⟩, rfl⟩
    obtain ⟨p, hpO, hpE⟩ := mem_closure_iff.mp hp₀_cl (Φ '' Box) hO_open hp₀_O
    rcases hpO with ⟨⟨v, l, u⟩, hzB, rfl⟩
    rcases lt_trichotomy l 0 with hlt | rfl | hgt
    · exact False.elim (psiGN_neg_not_mem_exterior S hl_dom v ⟨by linarith [hzB.2.1.1], hlt⟩ (cH.symm u) hpE)
    · have hfr : Φ (v, 0, u) ∈ frontier S.exterior := by
        have hhor : Φ (v, 0, u) ∈ S.futureHorizon :=
          hT_range ▸ ⟨(v, cH.symm u), rfl⟩
        exact hhor.1
      exact False.elim (hfr.2 ((isOpen_exterior S).interior_eq.symm ▸ hpE))
    · exact ⟨Φ (v, l, u), ⟨(v, l, u), ⟨hzB.1, ⟨hgt, hzB.2.1.2⟩, hzB.2.2⟩, rfl⟩, hpE⟩
  have hBoxPos_in_ext : Φ '' BoxPos ⊆ S.exterior := by
    have hcov : Φ '' BoxPos ⊆ S.exterior ∪ (closure S.exterior)ᶜ := by
      intro p hp
      by_cases hcl : p ∈ closure S.exterior
      · left
        have hnotfr : p ∉ frontier S.exterior := Set.disjoint_left.mp hBoxPos_disj_fr hp
        have hint : p ∈ interior S.exterior := by
          by_contra hni; exact hnotfr ⟨hcl, hni⟩
        exact interior_subset hint
      · exact Or.inr hcl
    have hne_ext : (Φ '' BoxPos ∩ S.exterior).Nonempty := hBoxPos_inter_ext
    have hdisj : Φ '' BoxPos ∩ (S.exterior ∩ (closure S.exterior)ᶜ) = ∅ := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hpE hnotcl; exact hnotcl (subset_closure hpE)
    intro p hp
    by_contra hp_not
    have hp_compl : p ∈ (closure S.exterior)ᶜ := (hcov hp).resolve_left hp_not
    have hne_compl : (Φ '' BoxPos ∩ (closure S.exterior)ᶜ).Nonempty := ⟨p, hp, hp_compl⟩
    exact absurd (hBoxPos_conn S.exterior (closure S.exterior)ᶜ (isOpen_exterior S) isClosed_closure.isOpen_compl
      hcov hne_ext hne_compl) (by rw [hdisj]; exact Set.not_nonempty_empty)
  refine ⟨δ, hδ_pos, hδ_lt_ldom, hδ_ball_target,
    fun v hv l hl u hu => hbij_all (v, l, u) (hBox_ball_η ⟨hv, hl, hu⟩),
    hO_open, fun v hv l hl u hu => ?_⟩
  constructor
  · intro hpE
    rcases lt_trichotomy l 0 with hlt | rfl | hgt
    · exact False.elim (psiGN_neg_not_mem_exterior S hl_dom v ⟨by linarith [hl.1], hlt⟩ (cH.symm u) hpE)
    · have hfr : Φ (v, 0, u) ∈ frontier S.exterior := (hT_range ▸ ⟨(v, cH.symm u), rfl⟩ : _ ∈ S.futureHorizon).1
      exact False.elim (hfr.2 ((isOpen_exterior S).interior_eq.symm ▸ hpE))
    · exact hgt
  · intro hl_pos
    exact hBoxPos_in_ext ⟨(v, l, u), ⟨hv, ⟨hl_pos, hl.2⟩, hu⟩, rfl⟩

/-- Compactness of `S.H` produces a uniform collar thickness `l_unif ∈ (0, l_dom)` on which:
1. `psiGN S v l q ∈ S.exterior` for all `v ∈ ℝ`, `l ∈ (0, l_unif]`, `q : S.H`;
2. `mfderiv (fun r => psiGN S v l r) q` is injective and the 5D differential of `psiGN` is bijective
   at every `(v, l, q)` with `|l| < l_unif`. -/
theorem exists_uniform_collar_radius (S : SmoothVacuumBlackHoleExterior) {l_dom : ℝ}
    (hl_dom_pos : 0 < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S)) :
    ∃ l_unif : ℝ, 0 < l_unif ∧ l_unif < l_dom ∧
      (∀ v : ℝ, ∀ l ∈ Ioo 0 l_unif, ∀ q : S.H, psiGN S v l q ∈ S.exterior) ∧
      (∀ (v l : ℝ) (q : S.H), |l| < l_unif →
        Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
          (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 ((chartAt Vec3 q).symm z.2.2))
          (v, l, chartAt Vec3 q q))) := by
  choose δ hδ_pos hδ_lt hδ_tgt hδ_bij _ hδ_ext using
    fun q₀ : S.H => psiGN_local_diffeo_box S hl_dom_pos hl_dom q₀
  let U : S.H → Set S.H := fun q₀ =>
    (chartAt Vec3 q₀).source ∩ (chartAt Vec3 q₀) ⁻¹' Metric.ball (chartAt Vec3 q₀ q₀) (δ q₀)
  have hU_open : ∀ q₀ : S.H, IsOpen (U q₀) := fun q₀ =>
    (chartAt Vec3 q₀).continuousOn.isOpen_inter_preimage (chartAt Vec3 q₀).open_source Metric.isOpen_ball
  have hq_mem : ∀ q₀ : S.H, q₀ ∈ U q₀ := fun q₀ =>
    ⟨mem_chart_source Vec3 q₀, Metric.mem_ball_self (hδ_pos q₀)⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun q _ => Set.mem_iUnion.mpr ⟨q, hq_mem q⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨q₀⟩ := (inferInstance : Nonempty S.H)
    have hmem := hF (mem_univ q₀)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨q₁, hq₁, _⟩ := hmem
    exact ⟨q₁, hq₁⟩
  let l_unif : ℝ := F.inf' hF_ne δ
  have hl_unif_pos : 0 < l_unif := (Finset.lt_inf'_iff hF_ne).mpr fun q _ => hδ_pos q
  have hl_unif_lt : l_unif < l_dom := by
    obtain ⟨q₁, hq₁⟩ := hF_ne
    exact lt_of_le_of_lt (Finset.inf'_le δ hq₁) (hδ_lt q₁)
  refine ⟨l_unif, hl_unif_pos, hl_unif_lt, ?_, ?_⟩
  · intro v l hl q
    have hmem := hF (mem_univ q)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨q₀, hq₀F, hq_src, hq_b⟩ := hmem
    have hle : l_unif ≤ δ q₀ := Finset.inf'_le δ hq₀F
    have h0 := (hδ_ext q₀ 0 ⟨by linarith [hδ_pos q₀], hδ_pos q₀⟩ l ⟨by linarith [hl.1, hδ_pos q₀], lt_of_lt_of_le hl.2 hle⟩
      (chartAt Vec3 q₀ q) hq_b).mpr hl.1
    rw [(chartAt Vec3 q₀).left_inv hq_src] at h0
    have h1 := corotFlow_mem_exterior S v h0
    simpa only [psiGN, corotFlow_zero] using h1
  · intro v l q hl
    have hmem := hF (mem_univ q)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨q₀, hq₀F, hq_src, hq_b⟩ := hmem
    have hle : l_unif ≤ δ q₀ := Finset.inf'_le δ hq₀F
    have hl_in : l ∈ Ioo (-(δ q₀)) (δ q₀) := by rw [abs_lt] at hl; exact ⟨by linarith, by linarith⟩
    have hbij0 := hδ_bij q₀ 0 ⟨by linarith [hδ_pos q₀], hδ_pos q₀⟩ l hl_in (chartAt Vec3 q₀ q) hq_b
    -- Conjugate by `corotFlow S v` (isometry!) and chart transition `(chartAt Vec3 q₀) ∘ (chartAt Vec3 q).symm`
    let c₀ := chartAt Vec3 q₀
    let c₁ := chartAt Vec3 q
    have hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H := IsManifold.chart_mem_maximalAtlas q₀
    have hc₁ : c₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H := IsManifold.chart_mem_maximalAtlas q
    have hq_c₁ : q ∈ c₁.source := mem_chart_source Vec3 q
    let Ψ : ℝ × ℝ × Vec3 → ℝ × ℝ × Vec3 := fun z => (z.1 - v, z.2.1, c₀ (c₁.symm z.2.2))
    have hΨ_bij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, ℝ × ℝ × Vec3) Ψ (v, l, c₁ q)) := by
      have htr_sm : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (c₀ ∘ c₁.symm) (c₁ q) :=
        (contMDiffAt_of_mem_maximalAtlas hc₀ (by rw [c₁.left_inv hq_c₁]; exact hq_src)).comp (c₁ q)
          (contMDiffAt_symm_of_mem_maximalAtlas hc₁ (c₁.map_source hq_c₁))
      have htr_inv : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (c₁ ∘ c₀.symm) (c₀ q) :=
        (contMDiffAt_of_mem_maximalAtlas hc₁ (by rw [c₀.left_inv hq_src]; exact hq_c₁)).comp (c₀ q)
          (contMDiffAt_symm_of_mem_maximalAtlas hc₀ (c₀.map_source hq_src))
      have htr_bij : Function.Bijective (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (c₀ ∘ c₁.symm) (c₁ q)) := by
        have hcomp1 : (c₁ ∘ c₀.symm) ∘ (c₀ ∘ c₁.symm) =ᶠ[𝓝 (c₁ q)] id := by
          have ho : IsOpen (c₁.target ∩ c₁.symm ⁻¹' c₀.source) :=
            c₁.continuousOn_invFun.isOpen_inter_preimage c₁.open_target c₀.open_source
          filter_upwards [ho.mem_nhds ⟨c₁.map_source hq_c₁, by simpa [c₁.left_inv hq_c₁] using hq_src⟩] with y hy
          simp only [Function.comp_apply, id_eq, c₀.left_inv hy.2, c₁.right_inv hy.1]
        have hcomp2 : (c₀ ∘ c₁.symm) ∘ (c₁ ∘ c₀.symm) =ᶠ[𝓝 (c₀ q)] id := by
          have ho : IsOpen (c₀.target ∩ c₀.symm ⁻¹' c₁.source) :=
            c₀.continuousOn_invFun.isOpen_inter_preimage c₀.open_target c₁.open_source
          filter_upwards [ho.mem_nhds ⟨c₀.map_source hq_src, by simpa [c₀.left_inv hq_src] using hq_c₁⟩] with y hy
          simp only [Function.comp_apply, id_eq, c₁.left_inv hy.2, c₀.right_inv hy.1]
        have hd1 : fderiv ℝ ((c₁ ∘ c₀.symm) ∘ (c₀ ∘ c₁.symm)) (c₁ q) =
            (fderiv ℝ (c₁ ∘ c₀.symm) (c₀ q)).comp (fderiv ℝ (c₀ ∘ c₁.symm) (c₁ q)) := by
          have h1 := ((contMDiffAt_iff_contDiffAt.mp htr_inv).differentiableAt (by simp)).hasFDerivAt
          have h2 := ((contMDiffAt_iff_contDiffAt.mp htr_sm).differentiableAt (by simp)).hasFDerivAt
          have hval : (c₀ ∘ c₁.symm) (c₁ q) = c₀ q := by simp [c₁.left_inv hq_c₁]
          have h1' : HasFDerivAt (c₁ ∘ c₀.symm) (fderiv ℝ (c₁ ∘ c₀.symm) (c₀ q)) ((c₀ ∘ c₁.symm) (c₁ q)) := by
            rw [hval]; exact h1
          exact (h1'.comp (c₁ q) h2).fderiv
        have hd2 : fderiv ℝ ((c₀ ∘ c₁.symm) ∘ (c₁ ∘ c₀.symm)) (c₀ q) =
            (fderiv ℝ (c₀ ∘ c₁.symm) (c₁ q)).comp (fderiv ℝ (c₁ ∘ c₀.symm) (c₀ q)) := by
          have h1 := ((contMDiffAt_iff_contDiffAt.mp htr_sm).differentiableAt (by simp)).hasFDerivAt
          have h2 := ((contMDiffAt_iff_contDiffAt.mp htr_inv).differentiableAt (by simp)).hasFDerivAt
          have hval : (c₁ ∘ c₀.symm) (c₀ q) = c₁ q := by simp [c₀.left_inv hq_src]
          have h1' : HasFDerivAt (c₀ ∘ c₁.symm) (fderiv ℝ (c₀ ∘ c₁.symm) (c₁ q)) ((c₁ ∘ c₀.symm) (c₀ q)) := by
            rw [hval]; exact h1
          exact (h1'.comp (c₀ q) h2).fderiv
        rw [hcomp1.fderiv_eq, fderiv_id] at hd1
        rw [hcomp2.fderiv_eq, fderiv_id] at hd2
        have hfd_eq : ∀ w : Vec3,
            (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (c₀ ∘ c₁.symm) (c₁ q) w : Vec3) =
              fderiv ℝ (c₀ ∘ c₁.symm) (c₁ q) w := fun w => by rw [mfderiv_eq_fderiv]; rfl
        refine ⟨fun a b hab => ?_, fun b => ⟨fderiv ℝ (c₁ ∘ c₀.symm) (c₀ q) b, ?_⟩⟩
        · have hab' : fderiv ℝ (c₀ ∘ c₁.symm) (c₁ q) a = fderiv ℝ (c₀ ∘ c₁.symm) (c₁ q) b := by
            rw [← hfd_eq a, ← hfd_eq b, hab]
          have ha := congrArg (fun L : Vec3 →L[ℝ] Vec3 => L a) hd1
          have hb := congrArg (fun L : Vec3 →L[ℝ] Vec3 => L b) hd1
          simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at ha hb
          change (a : Vec3) = (b : Vec3)
          rw [ha, hb, hab']
        · have hb := congrArg (fun L : Vec3 →L[ℝ] Vec3 => L b) hd2
          simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hb
          change (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (c₀ ∘ c₁.symm) (c₁ q)
            (fderiv ℝ (c₁ ∘ c₀.symm) (c₀ q) b) : Vec3) = (b : Vec3)
          rw [hfd_eq, ← hb]
      have hform : ∀ w : ℝ × ℝ × Vec3,
          mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, ℝ × ℝ × Vec3) Ψ (v, l, c₁ q) w =
            (w.1, w.2.1, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (c₀ ∘ c₁.symm) (c₁ q) w.2.2) := by
        intro w
        have h1 : HasFDerivAt (fun z : ℝ × ℝ × Vec3 => z.1 - v)
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × Vec3)) (v, l, c₁ q) := by
          convert (hasFDerivAt_fst (𝕜 := ℝ) (p := (v, l, c₁ q))).sub (hasFDerivAt_const v (v, l, c₁ q)) using 1
          simp
        have h2 : HasFDerivAt (fun z : ℝ × ℝ × Vec3 => z.2.1)
            ((ContinuousLinearMap.fst ℝ ℝ Vec3).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec3))) (v, l, c₁ q) :=
          hasFDerivAt_fst.comp (v, l, c₁ q) hasFDerivAt_snd
        have h22 : HasFDerivAt (fun z : ℝ × ℝ × Vec3 => z.2.2)
            ((ContinuousLinearMap.snd ℝ ℝ Vec3).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec3))) (v, l, c₁ q) :=
          hasFDerivAt_snd.comp (v, l, c₁ q) hasFDerivAt_snd
        have h3 : HasFDerivAt (fun z : ℝ × ℝ × Vec3 => (c₀ ∘ c₁.symm) z.2.2)
            ((fderiv ℝ (c₀ ∘ c₁.symm) (c₁ q)).comp
              ((ContinuousLinearMap.snd ℝ ℝ Vec3).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec3)))) (v, l, c₁ q) :=
          ((contMDiffAt_iff_contDiffAt.mp htr_sm).differentiableAt (by simp)).hasFDerivAt.comp (v, l, c₁ q) h22
        have hΨ_has : HasFDerivAt Ψ
            ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Vec3)).prod
              (((ContinuousLinearMap.fst ℝ ℝ Vec3).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec3))).prod
                ((fderiv ℝ (c₀ ∘ c₁.symm) (c₁ q)).comp
                  ((ContinuousLinearMap.snd ℝ ℝ Vec3).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec3))))))
            (v, l, c₁ q) := h1.prodMk (h2.prodMk h3)
        have hΨ_fd : fderiv ℝ Ψ (v, l, c₁ q) = _ := hΨ_has.fderiv
        have hm1 : (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, ℝ × ℝ × Vec3) Ψ (v, l, c₁ q) w : ℝ × ℝ × Vec3) =
            fderiv ℝ Ψ (v, l, c₁ q) w := by rw [mfderiv_eq_fderiv]; rfl
        have hm2 : (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (c₀ ∘ c₁.symm) (c₁ q) w.2.2 : Vec3) =
            fderiv ℝ (c₀ ∘ c₁.symm) (c₁ q) w.2.2 := by rw [mfderiv_eq_fderiv]; rfl
        change (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, ℝ × ℝ × Vec3) Ψ (v, l, c₁ q) w : ℝ × ℝ × Vec3) =
          (w.1, w.2.1, (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (c₀ ∘ c₁.symm) (c₁ q) w.2.2 : Vec3))
        rw [hm1, hm2, hΨ_fd]; rfl
      refine ⟨fun a b hab => ?_, fun ⟨a, b, w⟩ => ?_⟩
      · have hab' : ((a.1, a.2.1, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (c₀ ∘ c₁.symm) (c₁ q) a.2.2) : ℝ × ℝ × Vec3) =
            (b.1, b.2.1, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (c₀ ∘ c₁.symm) (c₁ q) b.2.2) := by
          rw [← hform a, ← hform b]; exact hab
        simp only [Prod.mk.injEq] at hab'
        exact Prod.ext hab'.1 (Prod.ext hab'.2.1 (htr_bij.1 hab'.2.2))
      · obtain ⟨u, hu⟩ := htr_bij.2 w
        exact ⟨(a, b, u), by rw [hform, hu]⟩
    have hcor_bij : Function.Bijective
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (corotFlow S v) (psiGN S 0 l q)) := by
      have hinj : Function.Injective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (corotFlow S v) (psiGN S 0 l q)) := by
        intro a b hab
        apply S.g.eq_of_form_eq
        intro z
        rw [← corotFlow_isom S v _ a z, ← corotFlow_isom S v _ b z, hab]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hev : (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (c₁.symm z.2.2)) =ᶠ[𝓝 (v, l, c₁ q)]
        corotFlow S v ∘ (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (c₀.symm z.2.2)) ∘ Ψ := by
      have ho : IsOpen (c₁.target ∩ c₁.symm ⁻¹' c₀.source) :=
        c₁.continuousOn_invFun.isOpen_inter_preimage c₁.open_target c₀.open_source
      filter_upwards [(isOpen_univ.prod (isOpen_univ.prod ho)).mem_nhds
        ⟨trivial, trivial, c₁.map_source hq_c₁, by simpa [c₁.left_inv hq_c₁] using hq_src⟩] with z hz
      have hinv_z : c₀.symm (c₀ (c₁.symm z.2.2)) = c₁.symm z.2.2 := c₀.left_inv hz.2.2.2
      dsimp only [Function.comp_apply, Ψ]
      rw [hinv_z]
      simp only [psiGN, ← corotFlow_add, add_sub_cancel]
    have hΦ₀_at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) ∞
        (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (c₀.symm z.2.2)) (0, l, c₀ q) := by
      have hD₀ : IsOpen ((Set.univ : Set ℝ) ×ˢ (Ioo (-l_dom) l_dom ×ˢ c₀.target)) :=
        isOpen_univ.prod (isOpen_Ioo.prod c₀.open_target)
      exact (psiGN_chart_smooth S hl_dom c₀ hc₀).contMDiffAt
        (hD₀.mem_nhds ⟨trivial, ⟨by linarith [abs_lt.mp hl], by linarith [abs_lt.mp hl]⟩, c₀.map_source hq_src⟩)
    have hΨ_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, ℝ × ℝ × Vec3) Ψ (v, l, c₁ q) := by
      have htr_sm : ContDiffAt ℝ ∞ (c₀ ∘ c₁.symm) (c₁ q) :=
        contMDiffAt_iff_contDiffAt.mp
          ((contMDiffAt_of_mem_maximalAtlas hc₀ (by rw [c₁.left_inv hq_c₁]; exact hq_src)).comp (c₁ q)
            (contMDiffAt_symm_of_mem_maximalAtlas hc₁ (c₁.map_source hq_c₁)))
      have h22 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × Vec3 => z.2.2) (v, l, c₁ q) :=
        contDiffAt_snd.comp (v, l, c₁ q) contDiffAt_snd
      have hcd : ContDiffAt ℝ ∞ Ψ (v, l, c₁ q) :=
        (contDiffAt_fst.sub contDiffAt_const).prodMk
          ((contDiffAt_fst.comp (v, l, c₁ q) contDiffAt_snd).prodMk
            (ContDiffAt.comp (g := c₀ ∘ c₁.symm) (v, l, c₁ q) htr_sm h22))
      exact (contMDiffAt_iff_contDiffAt.mpr hcd).mdifferentiableAt (by simp)
    have hΨ0 : Ψ (v, l, c₁ q) = (0, l, c₀ q) := by simp [Ψ, c₁.left_inv hq_c₁]
    have hΦ₀_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
        (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (c₀.symm z.2.2)) (Ψ (v, l, c₁ q)) := by
      rw [hΨ0]; exact hΦ₀_at.mdifferentiableAt (by simp)
    rw [bijective_mfderiv_congr_of_eventuallyEq hev]
    rw [mfderiv_comp (v, l, c₁ q) ((corotFlow_contMDiff S v).mdifferentiable (by simp) _)
      (hΦ₀_md.comp (v, l, c₁ q) hΨ_md)]
    rw [mfderiv_comp (v, l, c₁ q) hΦ₀_md hΨ_md]
    have hpt : ((fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (c₀.symm z.2.2)) ∘ Ψ) (v, l, c₁ q) =
        psiGN S 0 l q := by
      dsimp only [Function.comp_apply]
      rw [hΨ0, c₀.left_inv hq_src]
    have hcor_at : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (corotFlow S v)
        (((fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (c₀.symm z.2.2)) ∘ Ψ) (v, l, c₁ q))) := by
      rw [hpt]; exact hcor_bij
    have haux : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
        (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (c₀.symm z.2.2)) (Ψ (v, l, c₁ q))) := by
      rw [hΨ0]; exact hbij0
    exact hcor_at.comp (haux.comp hΨ_bij)

/-- 2D Gaussian-null collar section `(l, s) ↦ exp(l • L_hor S (hm.γ s))`. -/
def collarSec (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) (l s : ℝ) : S.M :=
  psiGN S 0 l (hm.γ s)

theorem collarSec_horizon (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) (s : ℝ) :
    collarSec S hm 0 s = S.horizonEmb (hm.γ s) := by
  simp [collarSec, psiGN_zero, corotFlow_zero]

theorem collarSec_smooth (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ∞ (fun p : ℝ × ℝ => collarSec S hm p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3))) ∞
      (fun p : ℝ × ℝ => ((0 : ℝ), (p.1, hm.γ p.2)))
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    contMDiffOn_const.prodMk (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hm.γ_smooth.comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2))
  exact (psiGN_smooth S hl_dom).comp h1 fun p hp => ⟨trivial, hp.1, trivial⟩

theorem gaussianNullMap_collarSec_eq_psiGN (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    (x : Coord5) (hx1 : x 1 ∈ Ioo (-l_dom) l_dom) :
    gaussianNullMap S (collarSec S hm) x = psiGN S (x 0) (x 1) (axialH S (x 3) (x 4) (hm.γ (x 2))) := by
  unfold gaussianNullMap collarSec
  rw [S.axial_add (S.Ω₁ * x 0) (S.Ω₂ * x 0) (x 3) (x 4)]
  rw [psiGN_axial_equiv S hl_dom 0 (x 3) (x 4) hx1 (hm.γ (x 2))]
  rw [psiGN, corotFlow_zero, psiGN, corotFlow]

theorem collarSec_reflect_left (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {l : ℝ} (hl : l ∈ Ioo (-l_dom) l_dom) {t : ℝ} (ht : |t| < hm.ε) :
    S.axialFlow ((vL.1 : ℝ) * Real.pi) ((vL.2 : ℝ) * Real.pi) (collarSec S hm l t) =
      collarSec S hm l (-t) := by
  unfold collarSec
  rw [psiGN_axial_equiv S hl_dom 0 ((vL.1 : ℝ) * Real.pi) ((vL.2 : ℝ) * Real.pi) hl (hm.γ t)]
  have hγ : axialH S ((vL.1 : ℝ) * Real.pi) ((vL.2 : ℝ) * Real.pi) (hm.γ t) = hm.γ (-t) :=
    horizonEmb_inj S ((horizonEmb_axialH S _ _ _).trans (hm.γ_reflect_left t ht))
  rw [hγ]

theorem collarSec_reflect_right (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {l : ℝ} (hl : l ∈ Ioo (-l_dom) l_dom) {t : ℝ} (ht : |t| < hm.ε) :
    S.axialFlow ((vR.1 : ℝ) * Real.pi) ((vR.2 : ℝ) * Real.pi) (collarSec S hm l (hm.L_H + t)) =
      collarSec S hm l (hm.L_H - t) := by
  unfold collarSec
  rw [psiGN_axial_equiv S hl_dom 0 ((vR.1 : ℝ) * Real.pi) ((vR.2 : ℝ) * Real.pi) hl (hm.γ (hm.L_H + t))]
  have hγ : axialH S ((vR.1 : ℝ) * Real.pi) ((vR.2 : ℝ) * Real.pi) (hm.γ (hm.L_H + t)) = hm.γ (hm.L_H - t) :=
    horizonEmb_inj S ((horizonEmb_axialH S _ _ _).trans (hm.γ_reflect_right t ht))
  rw [hγ]

/-- Kernel of the axial Killing fields along `collarSec l 0` and `collarSec l hm.L_H` for ALL `l ∈ (-l_dom, l_dom)`. -/
theorem collarSec_pole_axial_vanish (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {l : ℝ} (hl : l ∈ Ioo (-l_dom) l_dom) :
    ((vL.1 : ℝ) • S.Φ₁ (collarSec S hm l 0) + (vL.2 : ℝ) • S.Φ₂ (collarSec S hm l 0) = 0) ∧
    ((vR.1 : ℝ) • S.Φ₁ (collarSec S hm l hm.L_H) + (vR.2 : ℝ) • S.Φ₂ (collarSec S hm l hm.L_H) = 0) := by
  have haux : ∀ (v : ℤ × ℤ) (s : ℝ),
      (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (hm.γ s)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (hm.γ s)) = 0 →
      (v.1 : ℝ) • S.Φ₁ (collarSec S hm l s) + (v.2 : ℝ) • S.Φ₂ (collarSec S hm l s) = 0 := by
    intro v s hv
    have hvH : (v.1 : ℝ) • ΦH₁ S (hm.γ s) + (v.2 : ℝ) • ΦH₂ S (hm.γ s) = 0 := by
      apply mfderiv_horizonEmb_inj S (hm.γ s)
      rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂, map_zero]
      exact hv
    have hfixH : ∀ θ : ℝ, axialH S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (hm.γ s) = hm.γ s :=
      axialH_fix_of_lincomb_zero S hvH
    have hfix : ∀ θ : ℝ, S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (collarSec S hm l s) =
        collarSec S hm l s := fun θ => by
      unfold collarSec
      rw [psiGN_axial_equiv S hl_dom 0 ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) hl (hm.γ s), hfixH θ]
    -- Differentiate at `θ = 0`
    have hconst : (fun θ : ℝ => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (collarSec S hm l s)) =
        fun _ => collarSec S hm l s := funext hfix
    have hgen := mfderiv_axialFlow_lincomb S (v.1 : ℝ) (v.2 : ℝ) (collarSec S hm l s)
    rw [hconst, mfderiv_const] at hgen
    exact hgen.symm
  exact ⟨haux vL 0 (hm.s_pole_left (hm.γ 0) (hm.s_γ 0 ⟨le_rfl, hm.L_H_pos.le⟩)),
    haux vR hm.L_H (hm.s_pole_right (hm.γ hm.L_H) (hm.s_γ hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩))⟩

/-- Exact regularity criterion on the uniform collar: `collarSec l s ∈ regularExterior S ↔ s ∈ (0, L_H)`. -/
theorem collarSec_regular_iff_base (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hvL : PrimitiveLatticeVec vL) (hvR : PrimitiveLatticeVec vR)
    (hm : HorizonMeridianData S vL vR) {l_dom l_unif : ℝ} (hl_le : l_unif ≤ l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    (hext : ∀ v : ℝ, ∀ l ∈ Ioo 0 l_unif, ∀ q : S.H, psiGN S v l q ∈ S.exterior)
    (hbij : ∀ (v l : ℝ) (q : S.H), |l| < l_unif →
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
        (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 ((chartAt Vec3 q).symm z.2.2))
        (v, l, chartAt Vec3 q q)))
    {l s : ℝ} (hl : l ∈ Ioo 0 l_unif) (hs : s ∈ Icc 0 hm.L_H) :
    collarSec S hm l s ∈ regularExterior S ↔ s ∈ Ioo 0 hm.L_H := by
  have hl_dom_mem : l ∈ Ioo (-l_dom) l_dom := ⟨by linarith [hl.1, hl.2, hl_le], lt_of_lt_of_le hl.2 hl_le⟩
  have hl_abs : |l| < l_unif := by rw [abs_of_pos hl.1]; exact hl.2
  constructor
  · intro hreg
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      have hv := (collarSec_pole_axial_vanish S hm hl_dom hl_dom_mem).1
      have hc := hreg.2 ![(vL.1 : ℝ), (vL.2 : ℝ)] hv
      have h1 : vL.1 = 0 := by have h := congrFun hc 0; simp at h; exact_mod_cast h
      have h2 : vL.2 = 0 := by have h := congrFun hc 1; simp at h; exact_mod_cast h
      have hg : Int.gcd vL.1 vL.2 = 1 := hvL
      rw [h1, h2] at hg; norm_num at hg
    · rintro rfl
      have hv := (collarSec_pole_axial_vanish S hm hl_dom hl_dom_mem).2
      have hc := hreg.2 ![(vR.1 : ℝ), (vR.2 : ℝ)] hv
      have h1 : vR.1 = 0 := by have h := congrFun hc 0; simp at h; exact_mod_cast h
      have h2 : vR.2 = 0 := by have h := congrFun hc 1; simp at h; exact_mod_cast h
      have hg : Int.gcd vR.1 vR.2 = 1 := hvR
      rw [h1, h2] at hg; norm_num at hg
  · intro hs_open
    refine ⟨hext 0 l hl (hm.γ s), fun c hc => ?_⟩
    let q := hm.γ s
    let cH := chartAt Vec3 q
    have hcH : cH ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H := IsManifold.chart_mem_maximalAtlas q
    have hqH : q ∈ cH.source := mem_chart_source Vec3 q
    -- Differentiate `θ ↦ S.axialFlow (c 0 * θ) (c 1 * θ) (psiGN S 0 l q) = psiGN S 0 l (axialH S (c 0 * θ) (c 1 * θ) q)`
    have hcur_cont : Continuous (fun θ : ℝ => axialH S (c 0 * θ) (c 1 * θ) q) :=
      (axialH_smooth S).continuous.comp
        (((continuous_const.mul continuous_id).prodMk (continuous_const.mul continuous_id)).prodMk continuous_const)
    have hcur_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ (fun θ : ℝ => axialH S (c 0 * θ) (c 1 * θ) q) :=
      (axialH_smooth S).comp
        ((((contDiff_const.mul contDiff_id).contMDiff).prodMk (contDiff_const.mul contDiff_id).contMDiff).prodMk
          contMDiff_const)
    have hev : (fun θ : ℝ => S.axialFlow (c 0 * θ) (c 1 * θ) (psiGN S 0 l q)) =ᶠ[𝓝 (0 : ℝ)]
        (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (cH.symm z.2.2)) ∘
        (fun θ : ℝ => ((0 : ℝ), l, cH (axialH S (c 0 * θ) (c 1 * θ) q))) := by
      have h0_mem : axialH S (c 0 * 0) (c 1 * 0) q ∈ cH.source := by simpa [axialH_zero] using hqH
      filter_upwards [hcur_cont.continuousAt.preimage_mem_nhds (cH.open_source.mem_nhds h0_mem)] with θ hθ
      simp only [Function.comp_apply, cH.left_inv hθ, psiGN_axial_equiv S hl_dom 0 _ _ hl_dom_mem]
    have hLHS_gen := mfderiv_axialFlow_lincomb S (c 0) (c 1) (psiGN S 0 l q)
    have hΦ_at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) ∞
        (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (cH.symm z.2.2)) (0, l, cH q) := by
      have hD : IsOpen ((Set.univ : Set ℝ) ×ˢ (Ioo (-l_dom) l_dom ×ˢ cH.target)) :=
        isOpen_univ.prod (isOpen_Ioo.prod cH.open_target)
      exact (psiGN_chart_smooth S hl_dom cH hcH).contMDiffAt
        (hD.mem_nhds ⟨trivial, hl_dom_mem, cH.map_source hqH⟩)
    have hcd_cH : ContDiffAt ℝ ∞ (fun θ : ℝ => cH (axialH S (c 0 * θ) (c 1 * θ) q)) 0 :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas hcH (by simpa [axialH_zero] using hqH)).comp 0 hcur_sm.contMDiffAt)
    have hinner_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × Vec3) ∞
        (fun θ : ℝ => ((0 : ℝ), l, cH (axialH S (c 0 * θ) (c 1 * θ) q))) 0 :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk (contDiffAt_const.prodMk hcd_cH))
    have hval0 : ((0 : ℝ), l, cH (axialH S (c 0 * 0) (c 1 * 0) q)) = (0, l, cH q) := by
      simp [axialH_zero]
    have hΦ_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
        (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (cH.symm z.2.2))
        ((0 : ℝ), l, cH (axialH S (c 0 * 0) (c 1 * 0) q)) := by
      rw [hval0]; exact hΦ_at.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5))
      (0 : ℝ) hΦ_md (hinner_at.mdifferentiableAt (by simp)) (1 : ℝ)
    have hev_ap := mfderiv_congr_of_eventuallyEq_apply (E := ℝ) (F := Coord5) hev (1 : ℝ)
    have hchain_eq : (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
        (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (cH.symm z.2.2)) (0, l, cH q)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × Vec3)
          (fun θ : ℝ => ((0 : ℝ), l, cH (axialH S (c 0 * θ) (c 1 * θ) q))) 0 (1 : ℝ)) : Coord5) =
        c 0 • S.Φ₁ (psiGN S 0 l q) + c 1 • S.Φ₂ (psiGN S 0 l q) := by
      rw [← hLHS_gen, hev_ap, hcomp]
      have haux : ∀ {z : ℝ × ℝ × Vec3} (hz : z = (0, l, cH q)) (w : ℝ × ℝ × Vec3),
          (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
            (fun y : ℝ × ℝ × Vec3 => psiGN S y.1 y.2.1 (cH.symm y.2.2)) z w : Coord5) =
          (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
            (fun y : ℝ × ℝ × Vec3 => psiGN S y.1 y.2.1 (cH.symm y.2.2)) (0, l, cH q) w : Coord5) := by
        rintro _ rfl _; rfl
      exact (haux hval0 _).symm
    have hzero_vec : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × Vec3)
        (fun θ : ℝ => ((0 : ℝ), l, cH (axialH S (c 0 * θ) (c 1 * θ) q))) 0 (1 : ℝ) = 0 := by
      apply (hbij 0 l q hl_abs).1
      rw [map_zero]
      exact hchain_eq.trans hc
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun θ : ℝ => cH (axialH S (c 0 * θ) (c 1 * θ) q)) 0 (1 : ℝ) = 0 := by
      have hz' : fderiv ℝ (fun θ : ℝ => ((0 : ℝ), l, cH (axialH S (c 0 * θ) (c 1 * θ) q))) 0 (1 : ℝ) = 0 := by
        rw [mfderiv_eq_fderiv] at hzero_vec; exact hzero_vec
      have hfd := ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasFDerivAt_const l (0 : ℝ)).prodMk (hcd_cH.differentiableAt (by simp)).hasFDerivAt)).fderiv
      rw [hfd] at hz'
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun θ : ℝ => cH (axialH S (c 0 * θ) (c 1 * θ) q)) 0 (1 : ℝ) : Vec3) = 0
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun p : ℝ × ℝ × Vec3 => p.2.2) hz'
    have h4 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) q
        (c 0 • ΦH₁ S q + c 1 • ΦH₂ S q) = 0 := by
      rw [← mfderiv_axialH_lincomb S (c 0) (c 1) q]
      have hc2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3))
        (0 : ℝ) ((contMDiffAt_of_mem_maximalAtlas hcH (by simpa [axialH_zero] using hqH)).mdifferentiableAt (by simp))
        (hcur_sm.mdifferentiable (by simp) 0) (1 : ℝ)
      have h0q : axialH S (c 0 * 0) (c 1 * 0) q = q := by simp [axialH_zero]
      have haux : ∀ {r : S.H} (hr : r = q) (v : Vec3),
          mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) r v =
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) q v := by rintro _ rfl _; rfl
      rw [haux h0q] at hc2
      exact hc2.symm.trans h3
    have hH0 : c 0 • ΦH₁ S q + c 1 • ΦH₂ S q = 0 :=
      (AtlasChart.deriv_invertible cH hcH hqH).injective (h4.trans (map_zero _).symm)
    have hM0 : c 0 • S.Φ₁ (S.horizonEmb q) + c 1 • S.Φ₂ (S.horizonEmb q) = 0 := by
      have h := congrArg (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q) hH0
      simpa only [map_add, map_smul, map_zero, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂] using h
    exact hm.s_open_regular q (by rw [hm.s_γ s hs]; exact hs_open) c hM0

/-- Bijectivity of `mfderiv (gaussianNullMap S (collarSec S hm))` on `(-l_unif, l_unif) × (0, L_H)`. -/
theorem collar_diffeo_base (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom l_unif : ℝ} (hl_le : l_unif ≤ l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    (hbij : ∀ (v l : ℝ) (q : S.H), |l| < l_unif →
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
        (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 ((chartAt Vec3 q).symm z.2.2))
        (v, l, chartAt Vec3 q q)))
    {l s : ℝ} (hl : l ∈ Ioo (-l_unif) l_unif) (hs : s ∈ Ioo 0 hm.L_H) (v φ₁ φ₂ : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
      (gaussianNullMap S (collarSec S hm)) ![v, l, s, φ₁, φ₂]) := by
  let x₀ : Coord5 := ![v, l, s, φ₁, φ₂]
  let q := axialH S φ₁ φ₂ (hm.γ s)
  let cH := chartAt Vec3 q
  have hcH : cH ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H := IsManifold.chart_mem_maximalAtlas q
  have hqH : q ∈ cH.source := mem_chart_source Vec3 q
  have hl_abs : |l| < l_unif := abs_lt.mpr hl
  have hl_dom_mem : l ∈ Ioo (-l_dom) l_dom := ⟨by linarith [hl.1, hl_le], by linarith [hl.2, hl_le]⟩
  let hMap : Coord5 → S.H := fun x => axialH S (x 3) (x 4) (hm.γ (x 2))
  have hs_dom : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨by linarith [hs.1, hm.ε_pos], by linarith [hs.2, hm.ε_pos]⟩
  have hhMap_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Vec3) ∞ hMap x₀ := by
    have hγ_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Vec3) ∞ (fun x : Coord5 => hm.γ (x 2)) x₀ :=
      (hm.γ_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs_dom)).comp x₀
        (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (2 : Fin 5)).contMDiff.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 3) x₀ :=
      (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (3 : Fin 5)).contMDiff.contMDiffAt
    have h4 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 4) x₀ :=
      (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (4 : Fin 5)).contMDiff.contMDiffAt
    exact (axialH_smooth S).contMDiffAt.comp x₀ ((h3.prodMk h4).prodMk hγ_at)
  let Inner : Coord5 → ℝ × ℝ × Vec3 := fun x => (x 0, x 1, cH (hMap x))
  have hcH_hMap_cd : ContDiffAt ℝ ∞ (fun x : Coord5 => cH (hMap x)) x₀ :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hcH hqH).comp x₀ hhMap_at)
  have hInner_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × ℝ × Vec3) ∞ Inner x₀ :=
    contMDiffAt_iff_contDiffAt.mpr
      ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)).contDiffAt.prodMk
        ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5)).contDiffAt.prodMk hcH_hMap_cd))
  let Outer : ℝ × ℝ × Vec3 → S.M := fun z => psiGN S z.1 z.2.1 (cH.symm z.2.2)
  have hOuter_at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) ∞ Outer (v, l, cH q) := by
    have hD : IsOpen ((Set.univ : Set ℝ) ×ˢ (Ioo (-l_dom) l_dom ×ˢ cH.target)) :=
      isOpen_univ.prod (isOpen_Ioo.prod cH.open_target)
    exact (psiGN_chart_smooth S hl_dom cH hcH).contMDiffAt
      (hD.mem_nhds ⟨trivial, hl_dom_mem, cH.map_source hqH⟩)
  have hev : gaussianNullMap S (collarSec S hm) =ᶠ[𝓝 x₀] Outer ∘ Inner := by
    have h1 : ∀ᶠ x in 𝓝 x₀, x 1 ∈ Ioo (-l_dom) l_dom :=
      (continuous_apply (1 : Fin 5)).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hl_dom_mem)
    have h2 : ∀ᶠ x in 𝓝 x₀, hMap x ∈ cH.source :=
      hhMap_at.continuousAt.preimage_mem_nhds (cH.open_source.mem_nhds hqH)
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [Function.comp_apply, Outer, Inner, cH.left_inv hx2]
    exact gaussianNullMap_collarSec_eq_psiGN S hm hl_dom x hx1
  have hInner0 : Inner x₀ = (v, l, cH q) := rfl
  rw [bijective_mfderiv_congr_of_eventuallyEq hev,
    mfderiv_comp x₀ (by rw [hInner0]; exact hOuter_at.mdifferentiableAt (by simp))
      (hInner_at.mdifferentiableAt (by simp))]
  have hOuter_bij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) Outer (Inner x₀)) := by
    rw [hInner0]; exact hbij v l q hl_abs
  -- Prove `mfderiv Inner x₀` is injective (hence bijective between 5D spaces)
  have hdim5 : Module.finrank ℝ Coord5 = Module.finrank ℝ (ℝ × ℝ × Vec3) := by
    simp [Module.finrank_prod]
  have hInner_inj : Function.Injective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × ℝ × Vec3) Inner x₀) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let w' : Coord5 := w
    have hw' : fderiv ℝ Inner x₀ w' = 0 := by rw [mfderiv_eq_fderiv] at hw; exact hw
    have hfd_in : fderiv ℝ Inner x₀ =
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5)).prod
          ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)).prod
            (fderiv ℝ (fun x => cH (hMap x)) x₀)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5)).hasFDerivAt.prodMk
        ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)).hasFDerivAt.prodMk
          (hcH_hMap_cd.differentiableAt (by simp)).hasFDerivAt)).fderiv
    rw [hfd_in] at hw'
    have hw0 : w 0 = 0 := congrArg Prod.fst hw'
    have hw1 : w 1 = 0 := congrArg (fun p : ℝ × ℝ × Vec3 => p.2.1) hw'
    have hwH : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Vec3) hMap x₀ w = 0 := by
      have h : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Vec3) (fun x => cH (hMap x)) x₀ w = 0 := by
        rw [mfderiv_eq_fderiv]; exact congrArg (fun p : ℝ × ℝ × Vec3 => p.2.2) hw'
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3)) x₀
        ((contMDiffAt_of_mem_maximalAtlas hcH hqH).mdifferentiableAt (by simp))
        (hhMap_at.mdifferentiableAt (by simp)) w
      exact (AtlasChart.deriv_invertible cH hcH hqH).injective ((hc.symm.trans h).trans (map_zero _).symm)
    -- Pull back `hMap` by `axialH (-φ₁) (-φ₂)` to compute `mfderiv hMap x₀ w` at `hm.γ s`
    have hpull : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S (-φ₁) (-φ₂)) q (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Vec3) hMap x₀ w) =
        w 2 • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s (1 : ℝ) + w 3 • ΦH₁ S (hm.γ s) + w 4 • ΦH₂ S (hm.γ s) := by
      have hfun : axialH S (-φ₁) (-φ₂) ∘ hMap = fun x : Coord5 => axialH S (x 3 - φ₁) (x 4 - φ₂) (hm.γ (x 2)) := by
        funext x; simp only [Function.comp_apply, hMap, ← axialH_add, neg_add_eq_sub]
      have hd_ax : MDifferentiableAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S (-φ₁) (-φ₂)) (hMap x₀) :=
        ((axialH_smooth S).comp
          (((contMDiff_const (c := -φ₁)).prodMk (contMDiff_const (c := -φ₂))).prodMk contMDiff_id)).mdifferentiable
          (by simp) (hMap x₀)
      have hcomp_ax := mfderiv_comp_apply (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3)) x₀
        hd_ax (hhMap_at.mdifferentiableAt (by simp)) w
      have hq_eq : hMap x₀ = q := by simp [hMap, x₀, q]
      have haux_ax : ∀ {r : S.H} (hr : r = q) (v : Vec3),
          mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S (-φ₁) (-φ₂)) r v =
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S (-φ₁) (-φ₂)) q v := by
        rintro _ rfl _; rfl
      rw [← haux_ax hq_eq, ← hcomp_ax, hfun]
      -- Compute along the straight line `t ↦ x₀ + t • w'`
      have hcur : (fun x : Coord5 => axialH S (x 3 - φ₁) (x 4 - φ₂) (hm.γ (x 2))) ∘ (fun t : ℝ => x₀ + t • w') =
          fun t => axialH S (w 3 * t) (w 4 * t) (hm.γ (s + w 2 * t)) := by
        funext t
        have h2 : (x₀ + t • w') 2 = s + w 2 * t := by simp [x₀, w', mul_comm]
        have h3 : (x₀ + t • w') 3 - φ₁ = w 3 * t := by simp [x₀, w', mul_comm]
        have h4 : (x₀ + t • w') 4 - φ₂ = w 4 * t := by simp [x₀, w', mul_comm]
        simp only [Function.comp_apply, h2, h3, h4]
      have hmd_g : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Vec3)
          (fun x : Coord5 => axialH S (x 3 - φ₁) (x 4 - φ₂) (hm.γ (x 2))) x₀ := by
        rw [← hfun]; exact hd_ax.comp x₀ (hhMap_at.mdifferentiableAt (by simp))
      have hmd_l : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t : ℝ => x₀ + t • w') 0 :=
        ((contDiff_const.add (contDiff_id.smul contDiff_const) :
          ContDiff ℝ ∞ (fun t : ℝ => x₀ + t • w')).contMDiff).mdifferentiable (by simp) 0
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ)
        (by simpa using hmd_g) hmd_l (1 : ℝ)
      have hdl : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t : ℝ => x₀ + t • w') 0 (1 : ℝ) = w := by
        have hfd : HasFDerivAt (fun t : ℝ => x₀ + t • w')
            (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight w') (0 : ℝ) :=
          (hasFDerivAt_const (𝕜 := ℝ) x₀ (0 : ℝ)).add ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const w')
        rw [zero_add] at hfd
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t : ℝ => x₀ + t • w') 0 (1 : ℝ) : Coord5) = w'
        rw [mfderiv_eq_fderiv, hfd.fderiv]; change (1 : ℝ) • w' = w'; simp
      rw [hcur, hdl, zero_smul, add_zero] at hc
      rw [← hc]
      -- Use product rule on `(t, u) ↦ axialH (w 3 * t) (w 4 * t) u` composed with `t ↦ (t, hm.γ (s + w 2 * t))`
      have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3) ∞
          (fun z : ℝ × S.H => axialH S (w 3 * z.1) (w 4 * z.1) z.2) :=
        (axialH_smooth S).comp
          ((((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
            ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd)
      have hγ_s0 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ hm.γ (s + w 2 * 0) := by
        rw [mul_zero, add_zero]
        exact hm.γ_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs_dom)
      have hγ_s : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ (fun t : ℝ => hm.γ (s + w 2 * t)) 0 :=
        hγ_s0.comp 0
          ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt)
      have hpair_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3))
          (fun t : ℝ => (t, hm.γ (s + w 2 * t))) 0 :=
        (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))).prodMk (hγ_s.mdifferentiableAt (by simp))
      have hF_md := (hF.contMDiffAt (x := ((0 : ℝ), hm.γ s))).mdifferentiableAt (by simp)
      have hF_md0 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3)
          (fun z : ℝ × S.H => axialH S (w 3 * z.1) (w 4 * z.1) z.2) ((0 : ℝ), hm.γ (s + w 2 * 0)) := by
        simpa using hF_md
      have hc2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3))
        (0 : ℝ) hF_md0 hpair_md (1 : ℝ)
      have hpv : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (fun t : ℝ => (t, hm.γ (s + w 2 * t))) 0 (1 : ℝ) =
          ((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, Vec3) (hm.γ (s + w 2 * 0)))) +
          ((0 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => hm.γ (s + w 2 * t)) 0 (1 : ℝ)) := by
        have hp := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Vec3))
          (f := id) (g := fun t => hm.γ (s + w 2 * t)) (x := (0 : ℝ))
          (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))) (hγ_s.mdifferentiableAt (by simp))
        have ha := congrArg (fun L => L (1 : ℝ)) hp
        simp only [mfderiv_id] at ha
        exact ha.trans (Prod.ext (add_zero (1 : ℝ)).symm (zero_add _).symm)
      have hp1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3)
          (fun z : ℝ × S.H => axialH S (w 3 * z.1) (w 4 * z.1) z.2) ((0 : ℝ), hm.γ s) ((1 : ℝ), (0 : Vec3)) =
          w 3 • ΦH₁ S (hm.γ s) + w 4 • ΦH₂ S (hm.γ s) := by
        have hc3 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3))
          (0 : ℝ) hF_md ((mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))).prodMk
            (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)))) (1 : ℝ)
        have hp := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Vec3))
          (f := id) (g := fun _ : ℝ => hm.γ s) (x := (0 : ℝ))
          (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))) (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)))
        rw [mfderiv_id, mfderiv_const] at hp
        have ha : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (fun x : ℝ => (id x, hm.γ s)) 0 (1 : ℝ) =
            ((1 : ℝ), (0 : Vec3)) :=
          (congrArg (fun L => L (1 : ℝ)) hp).trans (Prod.ext rfl rfl)
        rw [ha] at hc3
        exact hc3.symm.trans (mfderiv_axialH_lincomb S (w 3) (w 4) (hm.γ s))
      have hp2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3)
          (fun z : ℝ × S.H => axialH S (w 3 * z.1) (w 4 * z.1) z.2) ((0 : ℝ), hm.γ s)
          ((0 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => hm.γ (s + w 2 * t)) 0 (1 : ℝ)) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => hm.γ (s + w 2 * t)) 0 (1 : ℝ) := by
        have hc3 := mfderiv_comp_apply (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3))
          (hm.γ s) hF_md ((mdifferentiableAt_const (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, ℝ))).prodMk
            (mdifferentiableAt_id (I := 𝓘(ℝ, Vec3))))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => hm.γ (s + w 2 * t)) 0 (1 : ℝ))
        have hfun0 : (fun z : ℝ × S.H => axialH S (w 3 * z.1) (w 4 * z.1) z.2) ∘ Prod.mk (0 : ℝ) = id := by
          funext r; simp [axialH_zero]
        have hp := mfderiv_prodMk (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Vec3))
          (f := fun _ : S.H => (0 : ℝ)) (g := id) (x := hm.γ s)
          (mdifferentiableAt_const (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, ℝ))) (mdifferentiableAt_id (I := 𝓘(ℝ, Vec3)))
        rw [mfderiv_const, mfderiv_id] at hp
        have ha : mfderiv 𝓘(ℝ, Vec3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (Prod.mk (0 : ℝ)) (hm.γ s)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => hm.γ (s + w 2 * t)) 0 (1 : ℝ)) =
            ((0 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => hm.γ (s + w 2 * t)) 0 (1 : ℝ)) :=
          (congrArg (fun L => L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => hm.γ (s + w 2 * t)) 0 (1 : ℝ))) hp).trans
            (Prod.ext rfl rfl)
        rw [hfun0, mfderiv_id, ha] at hc3
        exact hc3.symm
      have hγ_vel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => hm.γ (s + w 2 * t)) 0 (1 : ℝ) =
          w 2 • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s (1 : ℝ) := by
        have haff_cd : ContDiff ℝ ∞ (fun t : ℝ => s + w 2 * t) :=
          contDiff_const.add (contDiff_const.mul contDiff_id)
        have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ (s + w 2 * 0) := by
          rw [mul_zero, add_zero]
          exact (hm.γ_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs_dom)).mdifferentiableAt (by simp)
        have hc3 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ)
          hγ_md (haff_cd.contMDiff.mdifferentiable (by simp) 0) (1 : ℝ)
        have haff : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => s + w 2 * t) 0 (1 : ℝ) = w 2 := by
          have hd := ((hasDerivAt_const (0 : ℝ) s).fun_add ((hasDerivAt_id' (0 : ℝ)).const_mul (w 2))).hasFDerivAt.hasMFDerivAt.mfderiv
          rw [hd]; change (1 : ℝ) • (0 + w 2 * 1) = w 2; ring
        have h0s : s + w 2 * 0 = s := by ring
        have haux_γ : ∀ {t : ℝ} (_ : t = s) (u : ℝ),
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ t u = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s u := by
          rintro _ rfl _; rfl
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (hm.γ ∘ fun t => s + w 2 * t) 0 (1 : ℝ) = _
        rw [hc3, haff, haux_γ h0s]
        have h1 := map_smul (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s) (w 2) (1 : ℝ)
        rw [smul_eq_mul, mul_one] at h1
        exact h1
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3)
        ((fun z : ℝ × S.H => axialH S (w 3 * z.1) (w 4 * z.1) z.2) ∘ fun t => (t, hm.γ (s + w 2 * t))) 0 (1 : ℝ) = _
      rw [hc2, hpv, map_add]
      have h0s : hm.γ (s + w 2 * 0) = hm.γ s := by simp
      have haux : ∀ {r : S.H} (hr : r = hm.γ s) (u : ℝ × Vec3),
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3)
            (fun z : ℝ × S.H => axialH S (w 3 * z.1) (w 4 * z.1) z.2) ((0 : ℝ), r) u =
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3)
            (fun z : ℝ × S.H => axialH S (w 3 * z.1) (w 4 * z.1) z.2) ((0 : ℝ), hm.γ s) u := by
        rintro _ rfl _; rfl
      rw [haux h0s, haux h0s, hp1, hp2, hγ_vel]; abel
    rw [hwH, map_zero] at hpull
    -- Push forward to `S.M` via `d(horizonEmb)` and use orthogonality + unit speed + regularity!
    let v_γ : TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb (hm.γ s)) :=
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) s (1 : ℝ)
    have hM0 : w 2 • v_γ + w 3 • S.Φ₁ (S.horizonEmb (hm.γ s)) + w 4 • S.Φ₂ (S.horizonEmb (hm.γ s)) = 0 := by
      have h := congrArg (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)) hpull.symm
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero,
        mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂] at h
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Coord5)) s
        ((horizonEmb_contMDiff S).mdifferentiable (by simp) (hm.γ s))
        ((hm.γ_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs_dom)).mdifferentiableAt (by simp)) (1 : ℝ)
      change w 2 • mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s (1 : ℝ)) +
        w 3 • S.Φ₁ (S.horizonEmb (hm.γ s)) + w 4 • S.Φ₂ (S.horizonEmb (hm.γ s)) = 0 at h
      have hvc : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s (1 : ℝ)) = v_γ := hc.symm
      rwa [hvc] at h
    have hw2 : w 2 = 0 := by
      have h := congrArg (S.g.form (S.horizonEmb (hm.γ s)) v_γ) hM0
      simp only [map_add, map_smul, map_zero, smul_eq_mul, v_γ,
        hm.γ_unit_speed s hs_dom, hm.γ_orth₁ s hs_dom, hm.γ_orth₂ s hs_dom, mul_one, mul_zero, add_zero] at h
      exact h
    rw [hw2, zero_smul, zero_add] at hM0
    have hc0 := hm.s_open_regular (hm.γ s) (by rw [hm.s_γ s (Ioo_subset_Icc_self hs)]; exact hs) ![w 3, w 4] hM0
    have hw3 : w 3 = 0 := by simpa using congrFun hc0 0
    have hw4 : w 4 = 0 := by simpa using congrFun hc0 1
    change w' = (0 : Coord5)
    ext i; fin_cases i <;> assumption
  have hInner_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × ℝ × Vec3) Inner x₀) :=
    ⟨hInner_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim5).mp hInner_inj⟩
  exact hOuter_bij.comp hInner_bij

/-- Exterior neighborhood coverage around every horizon point `S.horizonEmb q` (`collar_nhds`). -/
theorem collar_nhds_base (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom l₀ : ℝ} (hl_dom_pos : 0 < l_dom) (hl₀_pos : 0 < l₀)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    (q : S.H) {δ_l : ℝ} (hδl : 0 < δ_l) {δ_s : ℝ} (hδs : 0 < δ_s) :
    ∃ U : Set S.M, IsOpen U ∧ S.horizonEmb q ∈ U ∧
      ∀ p ∈ U ∩ S.exterior,
        ∃ l ∈ Ioo 0 (min δ_l l₀), ∃ s ∈ Icc 0 hm.L_H,
          |s - hm.s q| < δ_s ∧
          ∃ t θ₁ θ₂ : ℝ, S.stationFlow t (S.axialFlow θ₁ θ₂ (collarSec S hm l s)) = p := by
  let cH := chartAt Vec3 q
  have hcH : cH ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H := IsManifold.chart_mem_maximalAtlas q
  have hqH : q ∈ cH.source := mem_chart_source Vec3 q
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_tgt, hδ_bij, _, hδ_ext⟩ := psiGN_local_diffeo_box S hl_dom_pos hl_dom q
  -- Continuity of `hm.s ∘ cH.symm` at `cH q`
  have hs_cont : ContinuousAt (fun u : Vec3 => hm.s (cH.symm u)) (cH q) :=
    (hm.s_cont.continuousAt.comp (cH.continuousOn_invFun.continuousAt (cH.open_target.mem_nhds (cH.map_source hqH))))
  have hev_s : ∀ᶠ u in 𝓝 (cH q), |hm.s (cH.symm u) - hm.s q| < δ_s := by
    have h0 : |hm.s (cH.symm (cH q)) - hm.s q| < δ_s := by rw [cH.left_inv hqH, sub_self, abs_zero]; exact hδs
    exact ((hs_cont.sub continuousAt_const).abs).eventually (gt_mem_nhds h0)
  obtain ⟨r_s, hr_s_pos, hr_s_sub⟩ := Metric.mem_nhds_iff.mp hev_s
  let r : ℝ := min (min δ r_s) (min δ_l l₀)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  let Box_r : Set (ℝ × ℝ × Vec3) := Ioo (-r) r ×ˢ (Ioo (-r) r ×ˢ Metric.ball (cH q) r)
  have hBox_r_open : IsOpen Box_r := isOpen_Ioo.prod (isOpen_Ioo.prod Metric.isOpen_ball)
  have hr_le_δ : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hΦ_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5) ∞
      (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (cH.symm z.2.2)) Box_r :=
    (psiGN_chart_smooth S hl_dom cH hcH).mono fun z hz =>
      ⟨trivial, ⟨by linarith [hz.2.1.1, hr_le_δ, hδ_lt], by linarith [hz.2.1.2, hr_le_δ, hδ_lt]⟩,
        hδ_tgt (Metric.ball_subset_ball hr_le_δ hz.2.2)⟩
  have hdim5 : Module.finrank ℝ (ℝ × ℝ × Vec3) = Module.finrank ℝ Coord5 := by simp [Module.finrank_prod]
  let U : Set S.M := (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 (cH.symm z.2.2)) '' Box_r
  have hU_open : IsOpen U :=
    isOpen_image_of_bijective_mfderiv hdim5 hBox_r_open hΦ_sm fun ⟨v, l, u⟩ ⟨hv, hl, hu⟩ =>
      hδ_bij v ⟨by linarith [hv.1, hr_le_δ], by linarith [hv.2, hr_le_δ]⟩
        l ⟨by linarith [hl.1, hr_le_δ], by linarith [hl.2, hr_le_δ]⟩
        u (Metric.ball_subset_ball hr_le_δ hu)
  have hq_U : S.horizonEmb q ∈ U :=
    ⟨(0, 0, cH q), ⟨⟨by linarith, hr_pos⟩, ⟨by linarith, hr_pos⟩, Metric.mem_ball_self hr_pos⟩,
      by simp [psiGN_zero, corotFlow_zero, cH.left_inv hqH]⟩
  refine ⟨U, hU_open, hq_U, ?_⟩
  rintro p ⟨⟨⟨v, l, u⟩, ⟨hv, hl, hu⟩, rfl⟩, hpE⟩
  have hl_pos : 0 < l :=
    (hδ_ext v ⟨by linarith [hv.1, hr_le_δ], by linarith [hv.2, hr_le_δ]⟩
      l ⟨by linarith [hl.1, hr_le_δ], by linarith [hl.2, hr_le_δ]⟩
      u (Metric.ball_subset_ball hr_le_δ hu)).mp hpE
  have hl_lt : l < min δ_l l₀ := lt_of_lt_of_le hl.2 (min_le_right _ _)
  let q' : S.H := cH.symm u
  let s : ℝ := hm.s q'
  have hs_abs : |s - hm.s q| < δ_s :=
    hr_s_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu)
  obtain ⟨φ₁, φ₂, hφ⟩ := hm.orbit_surj q'
  have hq'_eq : axialH S φ₁ φ₂ (hm.γ s) = q' := horizonEmb_inj S ((horizonEmb_axialH S φ₁ φ₂ _).trans hφ)
  have hl_dom_mem : l ∈ Ioo (-l_dom) l_dom := ⟨by linarith [hl.1, hr_le_δ, hδ_lt], by linarith [hl.2, hr_le_δ, hδ_lt]⟩
  refine ⟨l, ⟨hl_pos, hl_lt⟩, s, hm.s_mem q', hs_abs, v, S.Ω₁ * v + φ₁, S.Ω₂ * v + φ₂, ?_⟩
  have hgn := gaussianNullMap_collarSec_eq_psiGN S hm hl_dom ![v, l, s, φ₁, φ₂] hl_dom_mem
  simpa [gaussianNullMap, hq'_eq] using hgn

/-- Pole-axis compatibility tying `S.sliceCollar` at `hm.γ 0` and `hm.γ hm.L_H` to `{s = 0}` and
`{s = hm.L_H}` as `ρ → 0⁺`. -/
theorem sliceCollar_pole_base (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hvL : PrimitiveLatticeVec vL) (hvR : PrimitiveLatticeVec vR)
    (hm : HorizonMeridianData S vL vR) {l_dom l₀ : ℝ} (hl_dom_pos : 0 < l_dom) (hl₀_pos : 0 < l₀)
    (_hl₀_lt : l₀ < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    (hreg_iff : ∀ l ∈ Ioo 0 l₀, ∀ s ∈ Icc 0 hm.L_H,
      collarSec S hm l s ∈ regularExterior S ↔ s ∈ Ioo 0 hm.L_H) :
    (∀ δ_l : ℝ, 0 < δ_l →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ∈ Ioo 0 ρ₀,
        ∃ l ∈ Ioo 0 (min δ_l l₀), ∃ t θ₁ θ₂ : ℝ,
          S.stationFlow t (S.axialFlow θ₁ θ₂ (collarSec S hm l 0)) =
            S.sliceCollar.map (ρ, hm.γ 0)) ∧
    (∀ δ_l : ℝ, 0 < δ_l →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ∈ Ioo 0 ρ₀,
        ∃ l ∈ Ioo 0 (min δ_l l₀), ∃ t θ₁ θ₂ : ℝ,
          S.stationFlow t (S.axialFlow θ₁ θ₂ (collarSec S hm l hm.L_H)) =
            S.sliceCollar.map (ρ, hm.γ hm.L_H)) := by
  have haux : ∀ (s_pole : ℝ) (hs_pole : s_pole = 0 ∨ s_pole = hm.L_H) (v : ℤ × ℤ)
      (hv_prim : PrimitiveLatticeVec v)
      (hv_van : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (hm.γ s_pole)) +
        (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (hm.γ s_pole)) = 0)
      (δ_l : ℝ) (hδl : 0 < δ_l),
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ∈ Ioo 0 ρ₀,
        ∃ l ∈ Ioo 0 (min δ_l l₀), ∃ t θ₁ θ₂ : ℝ,
          S.stationFlow t (S.axialFlow θ₁ θ₂ (collarSec S hm l s_pole)) =
            S.sliceCollar.map (ρ, hm.γ s_pole) := by
    intro s_pole hs_pole v hv_prim hv_van δ_l hδl
    have hs_mem : s_pole ∈ Icc 0 hm.L_H := by
      rcases hs_pole with rfl | rfl
      · exact ⟨le_rfl, hm.L_H_pos.le⟩
      · exact ⟨hm.L_H_pos.le, le_rfl⟩
    obtain ⟨U, hU_open, hqU, hU_cov⟩ := collar_nhds_base S hm hl_dom_pos hl₀_pos hl_dom
      (hm.γ s_pole) hδl (half_pos hm.L_H_pos)
    have hcont : Continuous (fun ρ : ℝ => S.sliceCollar.map (ρ, hm.γ s_pole)) :=
      S.sliceCollar.embedded.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
    have h0U : S.sliceCollar.map (0, hm.γ s_pole) ∈ U := by rwa [S.sliceCollar_zero]
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds h0U))
    have hvH : (v.1 : ℝ) • ΦH₁ S (hm.γ s_pole) + (v.2 : ℝ) • ΦH₂ S (hm.γ s_pole) = 0 := by
      apply mfderiv_horizonEmb_inj S (hm.γ s_pole)
      rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂, map_zero]
      exact hv_van
    have hfixH : ∀ θ : ℝ, axialH S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (hm.γ s_pole) = hm.γ s_pole :=
      axialH_fix_of_lincomb_zero S hvH
    refine ⟨ρ₀, hρ₀_pos, fun ρ hρ => ?_⟩
    have hpU : S.sliceCollar.map (ρ, hm.γ s_pole) ∈ U :=
      hρ₀_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ.1]; exact hρ.2)
    have hpE : S.sliceCollar.map (ρ, hm.γ s_pole) ∈ S.exterior :=
      S.sliceCollar_pos_mem_exterior ρ (hm.γ s_pole) hρ.1
    obtain ⟨l, hl, s, hs, hs_dist, t, θ₁, θ₂, hEq⟩ := hU_cov _ ⟨hpU, hpE⟩
    -- Show `S.sliceCollar.map (ρ, hm.γ s_pole) ∉ regularExterior S` because `S¹_v` fixes it!
    have hnot_reg_p : S.sliceCollar.map (ρ, hm.γ s_pole) ∉ regularExterior S := by
      intro hreg
      have hfix : ∀ θ : ℝ, S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (S.sliceCollar.map (ρ, hm.γ s_pole)) =
          S.sliceCollar.map (ρ, hm.γ s_pole) := fun θ =>
        S.sliceCollar_axial ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) ρ (hm.γ s_pole) (hm.γ s_pole)
          ((horizonEmb_axialH S _ _ _).symm.trans (congrArg S.horizonEmb (hfixH θ)))
      have hgen : (v.1 : ℝ) • S.Φ₁ (S.sliceCollar.map (ρ, hm.γ s_pole)) +
          (v.2 : ℝ) • S.Φ₂ (S.sliceCollar.map (ρ, hm.γ s_pole)) = 0 := by
        let p := S.sliceCollar.map (ρ, hm.γ s_pole)
        have hconst : (fun θ : ℝ => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) p) = fun _ => p := funext hfix
        have h2 := mfderiv_axialFlow_lincomb S (v.1 : ℝ) (v.2 : ℝ) p
        rw [hconst, mfderiv_const] at h2
        exact h2.symm
      have hc0 := hreg.2 ![(v.1 : ℝ), (v.2 : ℝ)] hgen
      have h1 : v.1 = 0 := by have h := congrFun hc0 0; simp at h; exact_mod_cast h
      have h2 : v.2 = 0 := by have h := congrFun hc0 1; simp at h; exact_mod_cast h
      have hg : Int.gcd v.1 v.2 = 1 := hv_prim
      rw [h1, h2] at hg; norm_num at hg
    have hnot_reg_c : collarSec S hm l s ∉ regularExterior S := by
      intro hreg
      apply hnot_reg_p
      rw [← hEq]
      refine ⟨stationFlow_mem_exterior S t (axialFlow_mem_exterior S θ₁ θ₂ hreg.1), fun c hc => ?_⟩
      apply hreg.2 c
      have h1 := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow (-θ₁) (-θ₂)) _ ∘
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (-t)) _) hc
      simp only [Function.comp_apply, map_add, map_smul, map_zero, mfderiv_stationFlow_Φ₁,
        mfderiv_stationFlow_Φ₂, mfderiv_axialFlow_Φ₁, mfderiv_axialFlow_Φ₂] at h1
      have hp_eq : S.axialFlow (-θ₁) (-θ₂) (S.stationFlow (-t)
          (S.stationFlow t (S.axialFlow θ₁ θ₂ (collarSec S hm l s)))) = collarSec S hm l s := by
        rw [← S.station_add, neg_add_cancel, S.station_zero, ← S.axial_add,
          neg_add_cancel, neg_add_cancel, S.axial_zero]
      have haux : ∀ {p q : S.M} (hp : p = q),
          c 0 • S.Φ₁ p + c 1 • S.Φ₂ p = 0 → c 0 • S.Φ₁ q + c 1 • S.Φ₂ q = 0 := by
        rintro _ _ rfl h; exact h
      exact haux hp_eq h1
    have hs_not_open : s ∉ Ioo 0 hm.L_H := fun hopen =>
      hnot_reg_c ((hreg_iff l ⟨hl.1, lt_of_lt_of_le hl.2 (min_le_right _ _)⟩ s hs).mpr hopen)
    rw [hm.s_γ s_pole hs_mem] at hs_dist
    have hs_eq : s = s_pole := by
      rw [abs_lt] at hs_dist
      rcases hs_pole with rfl | rfl
      · by_contra hne
        exact hs_not_open ⟨lt_of_le_of_ne hs.1 (Ne.symm hne), by linarith [hs_dist.2, hm.L_H_pos]⟩
      · by_contra hne
        exact hs_not_open ⟨by linarith [hs_dist.1, hm.L_H_pos], lt_of_le_of_ne hs.2 hne⟩
    exact ⟨l, hl, t, θ₁, θ₂, hs_eq ▸ hEq⟩
  exact ⟨haux 0 (Or.inl rfl) vL hvL (hm.s_pole_left (hm.γ 0) (hm.s_γ 0 ⟨le_rfl, hm.L_H_pos.le⟩)),
    haux hm.L_H (Or.inr rfl) vR hvR (hm.s_pole_right (hm.γ hm.L_H) (hm.s_γ hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩))⟩

end GaussianNullCollarTopology

/-! ## Section 4: Raw 5D Metric Pullback `G_raw`, Geodesic Gauss Lemma, `O(l²)` & Parities -/

section RawMetricPullback

attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- Pullback of `S.g` along `gaussianNullMap S (collarSec S hm)` at `x = ![0, l, s, 0, 0]`. -/
def G_raw (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) (l s : ℝ) (i j : Slot5) : ℝ :=
  S.g.form (collarSec S hm l s)
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) ![0, l, s, 0, 0] (Pi.single i 1))
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) ![0, l, s, 0, 0] (Pi.single j 1))

theorem G_raw_symm (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) (l s : ℝ) (i j : Slot5) :
    G_raw S hm l s i j = G_raw S hm l s j i :=
  S.g.symmetric _ _ _

theorem gaussianNullMap_collarSec_smooth (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S)) :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (gaussianNullMap S (collarSec S hm))
      {x : Coord5 | x 1 ∈ Ioo (-l_dom) l_dom ∧ x 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} := by
  have hsec : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (fun x : Coord5 => collarSec S hm (x 1) (x 2))
      {x : Coord5 | x 1 ∈ Ioo (-l_dom) l_dom ∧ x 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} :=
    (collarSec_smooth S hm hl_dom).comp
      (((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (2 : Fin 5)) :
        ContDiff ℝ ∞ (fun x : Coord5 => (x 1, x 2))).contMDiff.contMDiffOn)
      fun x hx => hx
  have h0 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 0)
      {x : Coord5 | x 1 ∈ Ioo (-l_dom) l_dom ∧ x 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} :=
    (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)).contMDiff.contMDiffOn
  have h3 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => S.Ω₁ * x 0 + x 3)
      {x : Coord5 | x 1 ∈ Ioo (-l_dom) l_dom ∧ x 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} :=
    ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5))).add
      (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (3 : Fin 5))).contMDiff.contMDiffOn
  have h4 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => S.Ω₂ * x 0 + x 4)
      {x : Coord5 | x 1 ∈ Ioo (-l_dom) l_dom ∧ x 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} :=
    ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5))).add
      (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (4 : Fin 5))).contMDiff.contMDiffOn
  exact S.station_smooth.comp_contMDiffOn (h0.prodMk (S.axial_smooth.comp_contMDiffOn ((h3.prodMk h4).prodMk hsec)))

/-- Symmetry invariance: the metric pullback at `![v, l, s, φ₁, φ₂]` equals `G_raw S hm l s i j`
independent of `(v, φ₁, φ₂)`. -/
theorem gaussianNullMap_metric_eq_G_raw (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {l s : ℝ} (hl : l ∈ Ioo (-l_dom) l_dom) (hs : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε))
    (v φ₁ φ₂ : ℝ) (i j : Slot5) :
    let x : Coord5 := ![v, l, s, φ₁, φ₂]
    S.g.form (gaussianNullMap S (collarSec S hm) x)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x (Pi.single j 1)) =
    G_raw S hm l s i j := by
  intro x
  let x₀ : Coord5 := ![0, l, s, 0, 0]
  let shift : Coord5 → Coord5 := fun y => y + ![v, 0, 0, φ₁, φ₂]
  have hshift0 : shift x₀ = x := by ext k; fin_cases k <;> simp [shift, x₀, x]
  let iso : S.M → S.M := fun p => corotFlow S v (S.axialFlow φ₁ φ₂ p)
  have hiso_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ iso :=
    (corotFlow_contMDiff S v).comp (axialFlow_contMDiff S φ₁ φ₂)
  have hiso_isom : ∀ p u w, S.g.form (iso p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) iso p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) iso p w) = S.g.form p u w := by
    intro p u w
    have hd1 := (corotFlow_contMDiff S v).mdifferentiable (by simp) (S.axialFlow φ₁ φ₂ p)
    have hd2 := (axialFlow_contMDiff S φ₁ φ₂).mdifferentiable (by simp) p
    change S.g.form (corotFlow S v (S.axialFlow φ₁ φ₂ p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (corotFlow S v ∘ S.axialFlow φ₁ φ₂) p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (corotFlow S v ∘ S.axialFlow φ₁ φ₂) p w) = _
    rw [mfderiv_comp_apply p hd1 hd2 u, mfderiv_comp_apply p hd1 hd2 w, corotFlow_isom, S.axial_isom]
  have hcomm : gaussianNullMap S (collarSec S hm) ∘ shift = iso ∘ gaussianNullMap S (collarSec S hm) := by
    funext y
    simp only [Function.comp_apply, gaussianNullMap, shift, iso, corotFlow]
    have h0 : (y + ![v, 0, 0, φ₁, φ₂]) 0 = y 0 + v := by simp
    have h1 : (y + ![v, 0, 0, φ₁, φ₂]) 1 = y 1 := by simp
    have h2 : (y + ![v, 0, 0, φ₁, φ₂]) 2 = y 2 := by simp
    have h3 : (y + ![v, 0, 0, φ₁, φ₂]) 3 = y 3 + φ₁ := by simp
    have h4 : (y + ![v, 0, 0, φ₁, φ₂]) 4 = y 4 + φ₂ := by simp
    rw [h0, h1, h2, h3, h4]
    rw [← S.axial_add, S.flow_comm, S.flow_comm, ← S.station_add, S.flow_comm, ← S.axial_add]
    have ht : y 0 + v = v + y 0 := by ring
    have ha1 : S.Ω₁ * (y 0 + v) + (y 3 + φ₁) = S.Ω₁ * v + φ₁ + (S.Ω₁ * y 0 + y 3) := by ring
    have ha2 : S.Ω₂ * (y 0 + v) + (y 4 + φ₂) = S.Ω₂ * v + φ₂ + (S.Ω₂ * y 0 + y 4) := by ring
    rw [ha1, ha2, ht]
  have hdom_open : IsOpen {y : Coord5 | y 1 ∈ Ioo (-l_dom) l_dom ∧ y 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} :=
    (isOpen_Ioo.preimage (continuous_apply (1 : Fin 5))).inter
      (isOpen_Ioo.preimage (continuous_apply (2 : Fin 5)))
  have hx₀_mem : x₀ ∈ {y : Coord5 | y 1 ∈ Ioo (-l_dom) l_dom ∧ y 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} := ⟨hl, hs⟩
  have hx_mem : x ∈ {y : Coord5 | y 1 ∈ Ioo (-l_dom) l_dom ∧ y 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} := ⟨hl, hs⟩
  have hmd_x₀ := ((gaussianNullMap_collarSec_smooth S hm hl_dom).contMDiffAt
    (hdom_open.mem_nhds hx₀_mem)).mdifferentiableAt (by simp)
  have hmd_x := ((gaussianNullMap_collarSec_smooth S hm hl_dom).contMDiffAt
    (hdom_open.mem_nhds hx_mem)).mdifferentiableAt (by simp)
  have hshift_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) shift x₀ :=
    ((contDiff_id.add (contDiff_const (c := (![v, 0, 0, φ₁, φ₂] : Coord5))) :
      ContDiff ℝ ∞ shift).contMDiff).mdifferentiable (by simp) x₀
  have hshift_id : ∀ w : Coord5,
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) shift x₀ w : Coord5) = w := fun w => by
    have hfd : HasFDerivAt shift (ContinuousLinearMap.id ℝ Coord5 + 0) x₀ :=
      (hasFDerivAt_id (𝕜 := ℝ) x₀).add (hasFDerivAt_const (𝕜 := ℝ) (![v, 0, 0, φ₁, φ₂] : Coord5) x₀)
    rw [mfderiv_eq_fderiv, hfd.fderiv]; change w + 0 = w; simp
  have hpush : ∀ k : Slot5,
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x (Pi.single k 1) : Coord5) =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) iso (collarSec S hm l s)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₀ (Pi.single k 1)) : Coord5) := by
    intro k
    have h1 := mfderiv_comp_apply x₀ (by rw [hshift0]; exact hmd_x) hshift_md (Pi.single k 1)
    have h2 := mfderiv_comp_apply x₀ (hiso_sm.mdifferentiable (by simp) _) hmd_x₀ (Pi.single k 1)
    rw [hcomm] at h1
    have h0val : gaussianNullMap S (collarSec S hm) x₀ = collarSec S hm l s := by
      simp [gaussianNullMap, x₀, S.axial_zero, S.station_zero]
    have h1' : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (iso ∘ gaussianNullMap S (collarSec S hm)) x₀ (Pi.single k 1) : Coord5) =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x (Pi.single k 1) : Coord5) := by
      have haux_x : ∀ {y : Coord5} (hy : y = x) (w₁ w₂ : Coord5) (hw : w₁ = w₂),
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) y w₁ : Coord5) =
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x w₂ : Coord5) := by
        rintro _ rfl _ _ rfl; rfl
      exact h1.trans (haux_x hshift0 _ _ (hshift_id (Pi.single k 1)))
    have haux : ∀ {p : S.M} (hp : p = collarSec S hm l s) (v : Coord5),
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) iso p v : Coord5) =
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) iso (collarSec S hm l s) v : Coord5) := by
      rintro _ rfl _; rfl
    exact h1'.symm.trans (h2.trans (haux h0val _))
  have hx_val : gaussianNullMap S (collarSec S hm) x = iso (collarSec S hm l s) := by
    have h := congrFun hcomm x₀
    simp only [Function.comp_apply, hshift0] at h
    simpa [gaussianNullMap, x₀, S.axial_zero, S.station_zero] using h
  have haux_g : ∀ {p : S.M} (hp : p = iso (collarSec S hm l s)) (u₁ u₂ v₁ v₂ : Coord5)
      (hu : u₁ = u₂) (hv : v₁ = v₂),
      S.g.form p u₁ v₁ = S.g.form (iso (collarSec S hm l s)) u₂ v₂ := by
    rintro _ rfl _ _ _ _ rfl rfl; rfl
  exact (haux_g hx_val _ _ _ _ (hpush i) (hpush j)).trans (hiso_isom (collarSec S hm l s) _ _)

/-- Explicit values of the five coordinate basis pushforwards of `gaussianNullMap S (collarSec S hm)`
at `x₀ = ![0, l, s, 0, 0]`. -/
theorem gaussianNullMap_basis_vectors (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {l s : ℝ} (hl : l ∈ Ioo (-l_dom) l_dom) (hs : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)) :
    let x₀ : Coord5 := ![0, l, s, 0, 0]
    let dF := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₀
    dF (Pi.single 0 1) = S.horizon.generator (collarSec S hm l s) ∧
    dF (Pi.single 1 1) = curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => collarSec S hm τ s) l ∧
    dF (Pi.single 2 1) = curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => collarSec S hm l u) s ∧
    dF (Pi.single 3 1) = S.Φ₁ (collarSec S hm l s) ∧
    dF (Pi.single 4 1) = S.Φ₂ (collarSec S hm l s) := by
  intro x₀ dF
  have hdom_open : IsOpen {y : Coord5 | y 1 ∈ Ioo (-l_dom) l_dom ∧ y 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} :=
    (isOpen_Ioo.preimage (continuous_apply (1 : Fin 5))).inter
      (isOpen_Ioo.preimage (continuous_apply (2 : Fin 5)))
  have hx₀_mem : x₀ ∈ {y : Coord5 | y 1 ∈ Ioo (-l_dom) l_dom ∧ y 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} := ⟨hl, hs⟩
  have hmd_F := ((gaussianNullMap_collarSec_smooth S hm hl_dom).contMDiffAt
    (hdom_open.mem_nhds hx₀_mem)).mdifferentiableAt (by simp)
  have hline : ∀ (k : Slot5) (t₀ : ℝ),
      dF (Pi.single k 1) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (fun t : ℝ => gaussianNullMap S (collarSec S hm) (x₀ + (t - t₀) • Pi.single k 1)) t₀ (1 : ℝ) := by
    intro k t₀
    have hmd_l : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (fun t : ℝ => x₀ + (t - t₀) • Pi.single k 1) t₀ :=
      ((contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const) :
        ContDiff ℝ ∞ (fun t : ℝ => x₀ + (t - t₀) • Pi.single k 1)).contMDiff).mdifferentiable (by simp) t₀
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) t₀
      (by simpa using hmd_F) hmd_l (1 : ℝ)
    have hdl : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (fun t : ℝ => x₀ + (t - t₀) • Pi.single k 1) t₀ (1 : ℝ) : Coord5) = Pi.single k 1 := by
      have hfd : HasFDerivAt (fun t : ℝ => x₀ + (t - t₀) • Pi.single k 1)
          (0 + ((ContinuousLinearMap.id ℝ ℝ) - 0).smulRight (Pi.single k 1)) t₀ :=
        (hasFDerivAt_const (𝕜 := ℝ) x₀ t₀).add
          (((hasFDerivAt_id (𝕜 := ℝ) t₀).sub (hasFDerivAt_const (𝕜 := ℝ) t₀ t₀)).smul_const (Pi.single k 1))
      rw [mfderiv_eq_fderiv, hfd.fderiv]
      change (0 : Coord5) + ((1 : ℝ) - 0) • (Pi.single k (1 : ℝ) : Coord5) = Pi.single k 1
      simp
    have hx₀_eq : x₀ + (t₀ - t₀) • Pi.single k 1 = x₀ := by simp
    have haux : ∀ {y : Coord5} (hy : y = x₀) (w₁ w₂ : Coord5) (hw : w₁ = w₂),
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) y w₁ : Coord5) =
          (dF w₂ : Coord5) := by
      rintro _ rfl _ _ rfl; rfl
    exact (haux hx₀_eq _ _ hdl).symm.trans hc.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hline 0 0, ← corotFlow_gen S (collarSec S hm l s)]
    refine congrArg (fun f => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f 0 (1 : ℝ)) (funext fun t => ?_)
    have h1 : (x₀ + (t - 0) • Pi.single 0 1) = ![t, l, s, 0, 0] := by ext k; fin_cases k <;> simp [x₀]
    rw [h1]; simp [gaussianNullMap, corotFlow]
  · rw [hline 1 l]; unfold curveVelocity
    refine congrArg (fun f => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f l (1 : ℝ)) (funext fun τ => ?_)
    have h1 : (x₀ + (τ - l) • Pi.single 1 1) = ![0, τ, s, 0, 0] := by ext k; fin_cases k <;> simp [x₀]
    rw [h1]; simp [gaussianNullMap, S.axial_zero, S.station_zero]
  · rw [hline 2 s]; unfold curveVelocity
    refine congrArg (fun f => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f s (1 : ℝ)) (funext fun u => ?_)
    have h1 : (x₀ + (u - s) • Pi.single 2 1) = ![0, l, u, 0, 0] := by ext k; fin_cases k <;> simp [x₀]
    rw [h1]; simp [gaussianNullMap, S.axial_zero, S.station_zero]
  · rw [hline 3 0, S.Φ₁_gen]
    refine congrArg (fun f => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f 0 (1 : ℝ)) (funext fun θ => ?_)
    have h1 : (x₀ + (θ - 0) • Pi.single 3 1) = ![0, l, s, θ, 0] := by ext k; fin_cases k <;> simp [x₀]
    rw [h1]; simp [gaussianNullMap, S.station_zero]
  · rw [hline 4 0, S.Φ₂_gen]
    refine congrArg (fun f => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f 0 (1 : ℝ)) (funext fun θ => ?_)
    have h1 : (x₀ + (θ - 0) • Pi.single 4 1) = ![0, l, s, 0, θ] := by ext k; fin_cases k <;> simp [x₀]
    rw [h1]; simp [gaussianNullMap, S.station_zero]

/-- Smoothness of `(l, s) ↦ G_raw S hm l s i j` on `(-l_dom, l_dom) × (-hm.ε, hm.L_H + hm.ε)`. -/
theorem G_raw_smooth (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    (i j : Slot5) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G_raw S hm p.1 p.2 i j)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := by
  rintro ⟨l₀, s₀⟩ ⟨hl₀, hs₀⟩
  let x₀ : Coord5 := ![0, l₀, s₀, 0, 0]
  let p₀ := collarSec S hm l₀ s₀
  let c := chartAt Coord5 p₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀ : p₀ ∈ c.source := mem_chart_source Coord5 p₀
  let D : Set Coord5 := {y : Coord5 | y 1 ∈ Ioo (-l_dom) l_dom ∧ y 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)}
  have hD_open : IsOpen D :=
    (isOpen_Ioo.preimage (continuous_apply (1 : Fin 5))).inter
      (isOpen_Ioo.preimage (continuous_apply (2 : Fin 5)))
  have hF_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (gaussianNullMap S (collarSec S hm)) x₀ :=
    (gaussianNullMap_collarSec_smooth S hm hl_dom).contMDiffAt (hD_open.mem_nhds ⟨hl₀, hs₀⟩)
  have hF0 : gaussianNullMap S (collarSec S hm) x₀ = p₀ := by
    simp [gaussianNullMap, x₀, p₀, S.axial_zero, S.station_zero]
  let Φ : Coord5 → Coord5 := fun y => c (gaussianNullMap S (collarSec S hm) y)
  have hΦ_at : ContDiffAt ℝ ∞ Φ x₀ :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hc (hF0.symm ▸ hp₀)).comp x₀ hF_at)
  let B := AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c
  have hB_at : ContDiffAt ℝ ∞ (fun y => B (Φ y) (fderiv ℝ Φ y (Pi.single i 1)) (fderiv ℝ Φ y (Pi.single j 1))) x₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun y => B (Φ y)) x₀ :=
      ((AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc).contDiffAt
        (c.open_target.mem_nhds (by dsimp only [Φ]; rw [hF0]; exact c.map_source hp₀))).comp x₀ hΦ_at
    have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ Φ y (Pi.single i 1)) x₀ :=
      (hΦ_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have h3 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ Φ y (Pi.single j 1)) x₀ :=
      (hΦ_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact (h1.clm_apply h2).clm_apply h3
  have hι : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (![0, p.1, p.2, 0, 0] : Coord5)) := by
    rw [contDiff_pi]; intro k; fin_cases k
    · exact contDiff_const
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
    · exact contDiff_const
  have hcomp_at : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => B (Φ ![0, p.1, p.2, 0, 0])
        (fderiv ℝ Φ ![0, p.1, p.2, 0, 0] (Pi.single i 1))
        (fderiv ℝ Φ ![0, p.1, p.2, 0, 0] (Pi.single j 1))) (l₀, s₀) :=
    ContDiffAt.comp (g := fun y : Coord5 => B (Φ y) (fderiv ℝ Φ y (Pi.single i 1))
      (fderiv ℝ Φ y (Pi.single j 1))) (l₀, s₀) hB_at hι.contDiffAt
  have hev : (fun p : ℝ × ℝ => G_raw S hm p.1 p.2 i j) =ᶠ[𝓝 (l₀, s₀)]
      (fun p : ℝ × ℝ => B (Φ ![0, p.1, p.2, 0, 0])
        (fderiv ℝ Φ ![0, p.1, p.2, 0, 0] (Pi.single i 1))
        (fderiv ℝ Φ ![0, p.1, p.2, 0, 0] (Pi.single j 1))) := by
    have hopen_pair : IsOpen (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := isOpen_Ioo.prod isOpen_Ioo
    have hc_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (l₀, s₀), collarSec S hm p.1 p.2 ∈ c.source :=
      ((collarSec_smooth S hm hl_dom).contMDiffAt (hopen_pair.mem_nhds ⟨hl₀, hs₀⟩)).continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds hp₀)
    filter_upwards [hopen_pair.mem_nhds ⟨hl₀, hs₀⟩, hc_nhds] with ⟨l, s⟩ ⟨hl, hs⟩ hp_c
    have hx_val : gaussianNullMap S (collarSec S hm) ![0, l, s, 0, 0] = collarSec S hm l s := by
      simp [gaussianNullMap, S.axial_zero, S.station_zero]
    have hmem_D : (![0, l, s, 0, 0] : Coord5) ∈ D := ⟨hl, hs⟩
    have hmd_F := ((gaussianNullMap_collarSec_smooth S hm hl_dom).contMDiffAt
      (hD_open.mem_nhds hmem_D)).mdifferentiableAt (by simp)
    have hmd_c := (contMDiffAt_of_mem_maximalAtlas hc (hx_val.symm ▸ hp_c)).mdifferentiableAt (by simp)
    have hfd_eq : ∀ k : Slot5, fderiv ℝ Φ ![0, l, s, 0, 0] (Pi.single k 1) =
        mvfderiv 𝓘(ℝ, Coord5) c (collarSec S hm l s)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) ![0, l, s, 0, 0] (Pi.single k 1)) := by
      intro k
      have hfd_eq' : fderiv ℝ Φ ![0, l, s, 0, 0] (Pi.single k 1) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Φ ![0, l, s, 0, 0] (Pi.single k 1) := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [hfd_eq']
      change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ((c : S.M → Coord5) ∘ gaussianNullMap S (collarSec S hm))
        ![0, l, s, 0, 0] (Pi.single k 1) = _
      rw [mfderiv_comp_apply ![0, l, s, 0, 0] hmd_c hmd_F (Pi.single k 1)]
      have haux : ∀ {r : S.M} (hr : r = collarSec S hm l s) (v : Coord5),
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (c : S.M → Coord5) r v =
            mvfderiv 𝓘(ℝ, Coord5) c (collarSec S hm l s) v := by rintro _ rfl _; rfl
      exact haux hx_val _
    rw [hfd_eq i, hfd_eq j]
    have hΦ_eq : Φ ![0, l, s, 0, 0] = c (collarSec S hm l s) := by simp [Φ, hx_val]
    rw [hΦ_eq]
    exact (metricInChart_apply_mvfderiv S.g.toPseudoRiemannianMetric c hc hp_c _ _).symm
  exact (hcomp_at.congr_of_eventuallyEq hev).contDiffWithinAt

private theorem hasDerivAt_clm_apply_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E → F →L[ℝ] G} {U : Set E} (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    {x : ℝ → E} {γ : ℝ → F} {t₀ : ℝ} {x₀ x' : E} {v' : F}
    (hx0 : x t₀ = x₀) (hx₀U : x₀ ∈ U)
    (hdx : HasDerivAt x x' t₀) (hdv : HasDerivAt γ v' t₀) :
    HasDerivAt (fun t => Φ (x t) (γ t)) (fderiv ℝ Φ x₀ x' (γ t₀) + Φ x₀ v') t₀ := by
  have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ x₀) x₀ :=
    ((hΦ.contDiffAt (hU.mem_nhds hx₀U)).differentiableAt (by simp)).hasFDerivAt
  have hdΦ' : HasFDerivAt Φ (fderiv ℝ Φ x₀) (x t₀) := by rwa [hx0]
  have hd1 : HasDerivAt (fun t => Φ (x t)) (fderiv ℝ Φ x₀ x') t₀ :=
    hdΦ'.comp_hasDerivAt t₀ hdx
  simpa [hx0] using hd1.clm_apply hdv

/-- Chain-rule derivative of a smooth bilinear form evaluated along curves `x, γ₁, γ₂` in an
abstract normed space `E` (delegated through `hasDerivAt_clm_apply_comp` to avoid double-nested
CLM typeclass synthesis). -/
theorem hasDerivAt_bilinear_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    {x γ₁ γ₂ : ℝ → E} {t₀ : ℝ} {x₀ x' v' w' : E}
    (hx0 : x t₀ = x₀) (hx₀U : x₀ ∈ U)
    (hdx : HasDerivAt x x' t₀) (hdv : HasDerivAt γ₁ v' t₀) (hdw : HasDerivAt γ₂ w' t₀) :
    HasDerivAt (fun t => B (x t) (γ₁ t) (γ₂ t))
      (fderiv ℝ B x₀ x' (γ₁ t₀) (γ₂ t₀) + B x₀ v' (γ₂ t₀) + B x₀ (γ₁ t₀) w') t₀ := by
  have hd2 := hasDerivAt_clm_apply_comp (F := E) (G := E →L[ℝ] ℝ) hU hB hx0 hx₀U hdx hdv
  simpa [hx0, add_assoc] using hd2.clm_apply hdw

/-- Geodesic Gauss lemma for `G_raw`: `G_raw l s 1 1 = 0`, `G_raw l s 0 1 = 1`,
`G_raw l s 3 1 = 0`, `G_raw l s 4 1 = 0`, and `G_raw l s 1 2 = 0` everywhere on
`(-l_dom, l_dom) × (-hm.ε, hm.L_H + hm.ε)`. -/
theorem G_raw_gauss_lemma (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ} (hl_dom_pos : 0 < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {l s : ℝ} (hl : l ∈ Ioo (-l_dom) l_dom) (hs : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)) :
    G_raw S hm l s 1 1 = 0 ∧
    G_raw S hm l s 0 1 = 1 ∧
    G_raw S hm l s 3 1 = 0 ∧
    G_raw S hm l s 4 1 = 0 ∧
    G_raw S hm l s 1 2 = 0 := by
  have hvel_eq : ∀ {τ u : ℝ} (hτ : τ ∈ Ioo (-l_dom) l_dom),
      let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb (hm.γ u)) (L_hor S (hm.γ u))
      (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun r => collarSec S hm r u) τ : Coord5) =
        (curveVelocity (I := 𝓘(ℝ, Coord5)) (maximalGeodesic (DM S) (DM_smooth S) u₀) τ : Coord5) := by
    intro τ u hτ u₀
    have hev : (fun r => collarSec S hm r u) =ᶠ[𝓝 τ] maximalGeodesic (DM S) (DM_smooth S) u₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with r hr
      exact (psiGN_eq_maximalGeodesic S hl_dom hr (hm.γ u)).2
    exact mfderiv_congr_of_eventuallyEq_apply hev (1 : ℝ)
  have h11_all : ∀ τ ∈ Ioo (-l_dom) l_dom, ∀ u ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
      G_raw S hm τ u 1 1 = 0 := by
    intro τ hτ u hu
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom hτ hu
    unfold G_raw
    rw [hbv.2.1]
    let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb (hm.γ u)) (L_hor S (hm.γ u))
    have hvel : (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun r => collarSec S hm r u) τ : Coord5) =
        curveVelocity (I := 𝓘(ℝ, Coord5)) (maximalGeodesic (DM S) (DM_smooth S) u₀) τ := hvel_eq hτ
    have hpt : collarSec S hm τ u = maximalGeodesic (DM S) (DM_smooth S) u₀ τ :=
      (psiGN_eq_maximalGeodesic S hl_dom hτ (hm.γ u)).2
    have hmem := (psiGN_eq_maximalGeodesic S hl_dom hτ (hm.γ u)).1
    have haux : ∀ {p q : S.M} (hp : p = q) (v w : Coord5) (hv : v = w),
        S.g.form p v v = S.g.form q w w := by rintro _ _ rfl _ _ rfl; rfl
    rw [haux hpt _ _ hvel]
    exact (maximalGeodesic_energy S.g.toPseudoRiemannianMetric (DM_smooth S) (DM_compatible S) u₀ hmem).trans
      (L_hor_null S (hm.γ u))
  have h01 : G_raw S hm l s 0 1 = 1 := by
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom hl hs
    unfold G_raw
    rw [hbv.1, hbv.2.1]
    let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb (hm.γ s)) (L_hor S (hm.γ s))
    have hvel : (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun r => collarSec S hm r s) l : Coord5) =
        curveVelocity (I := 𝓘(ℝ, Coord5)) (maximalGeodesic (DM S) (DM_smooth S) u₀) l := hvel_eq hl
    have hpt : collarSec S hm l s = maximalGeodesic (DM S) (DM_smooth S) u₀ l :=
      (psiGN_eq_maximalGeodesic S hl_dom hl (hm.γ s)).2
    have hmem := (psiGN_eq_maximalGeodesic S hl_dom hl (hm.γ s)).1
    have hk := horizon_generator_killing S
    have haux : ∀ {p q : S.M} (hp : p = q) (v w : Coord5) (hv : v = w),
        S.g.form p (S.horizon.generator p) v = S.g.form q (S.horizon.generator q) w := by
      rintro _ _ rfl _ _ rfl; rfl
    rw [haux hpt _ _ hvel]
    exact (maximalGeodesic_clairaut S.g.toPseudoRiemannianMetric (DM_smooth S) (DM_compatible S)
      hk.1 hk.2 u₀ hmem).trans (L_hor_pair_K S (hm.γ s))
  have h31 : G_raw S hm l s 3 1 = 0 := by
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom hl hs
    unfold G_raw
    rw [hbv.2.2.2.1, hbv.2.1]
    let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb (hm.γ s)) (L_hor S (hm.γ s))
    have hvel : (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun r => collarSec S hm r s) l : Coord5) =
        curveVelocity (I := 𝓘(ℝ, Coord5)) (maximalGeodesic (DM S) (DM_smooth S) u₀) l := hvel_eq hl
    have hpt : collarSec S hm l s = maximalGeodesic (DM S) (DM_smooth S) u₀ l :=
      (psiGN_eq_maximalGeodesic S hl_dom hl (hm.γ s)).2
    have hmem := (psiGN_eq_maximalGeodesic S hl_dom hl (hm.γ s)).1
    have hk := Φ₁_killing_DM S
    have haux : ∀ {p q : S.M} (hp : p = q) (v w : Coord5) (hv : v = w),
        S.g.form p (S.Φ₁ p) v = S.g.form q (S.Φ₁ q) w := by rintro _ _ rfl _ _ rfl; rfl
    rw [haux hpt _ _ hvel, maximalGeodesic_clairaut S.g.toPseudoRiemannianMetric (DM_smooth S) (DM_compatible S)
      hk.1 hk.2 u₀ hmem]
    dsimp only [u₀]
    rw [S.g.symmetric, ← mfderiv_horizonEmb_ΦH₁]
    exact L_hor_orth S (hm.γ s) (ΦH₁ S (hm.γ s))
  have h41 : G_raw S hm l s 4 1 = 0 := by
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom hl hs
    unfold G_raw
    rw [hbv.2.2.2.2, hbv.2.1]
    let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb (hm.γ s)) (L_hor S (hm.γ s))
    have hvel : (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun r => collarSec S hm r s) l : Coord5) =
        curveVelocity (I := 𝓘(ℝ, Coord5)) (maximalGeodesic (DM S) (DM_smooth S) u₀) l := hvel_eq hl
    have hpt : collarSec S hm l s = maximalGeodesic (DM S) (DM_smooth S) u₀ l :=
      (psiGN_eq_maximalGeodesic S hl_dom hl (hm.γ s)).2
    have hmem := (psiGN_eq_maximalGeodesic S hl_dom hl (hm.γ s)).1
    have hk := Φ₂_killing_DM S
    have haux : ∀ {p q : S.M} (hp : p = q) (v w : Coord5) (hv : v = w),
        S.g.form p (S.Φ₂ p) v = S.g.form q (S.Φ₂ q) w := by rintro _ _ rfl _ _ rfl; rfl
    rw [haux hpt _ _ hvel, maximalGeodesic_clairaut S.g.toPseudoRiemannianMetric (DM_smooth S) (DM_compatible S)
      hk.1 hk.2 u₀ hmem]
    dsimp only [u₀]
    rw [S.g.symmetric, ← mfderiv_horizonEmb_ΦH₂]
    exact L_hor_orth S (hm.γ s) (ΦH₂ S (hm.γ s))
  -- Geodesic variation Gauss lemma: `d/dτ G_raw τ s 1 2 = 0` on `(-l_dom, l_dom)` and `G_raw 0 s 1 2 = 0`
  have h12_rate : ∀ τ ∈ Ioo (-l_dom) l_dom, HasDerivAt (fun r => G_raw S hm r s 1 2) 0 τ := by
    intro τ hτ
    let p := collarSec S hm τ s
    let c := chartAt Coord5 p
    have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M := IsManifold.chart_mem_maximalAtlas p
    have hp : p ∈ c.source := mem_chart_source Coord5 p
    let X : ℝ × ℝ → Coord5 := fun z => c (collarSec S hm z.1 z.2)
    have hX_at : ContDiffAt ℝ ∞ X (τ, s) := by
      have hmem_ts : (τ, s) ∈ Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨hτ, hs⟩
      have h1 := (collarSec_smooth S hm hl_dom).contMDiffAt
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem_ts)
      exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hc hp).comp (τ, s) h1)
    let V : ℝ × ℝ → Coord5 := fun z => fderiv ℝ X z (1, 0)
    let W : ℝ × ℝ → Coord5 := fun z => fderiv ℝ X z (0, 1)
    have hV_at : ContDiffAt ℝ ∞ V (τ, s) := (hX_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hW_at : ContDiffAt ℝ ∞ W (τ, s) := (hX_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    -- Schwarz symmetry: `∂_τ W (τ, s) = ∂_u V (τ, s)`!
    let A : Coord5 := fderiv ℝ V (τ, s) (0, 1)
    have hschwarz : fderiv ℝ W (τ, s) (1, 0) = A := by
      have hsym := hX_at.isSymmSndFDerivAt (n := ∞) (by simp)
      have h1 : fderiv ℝ W (τ, s) (1, 0) = fderiv ℝ (fderiv ℝ X) (τ, s) (1, 0) (0, 1) := by
        have hfd := ((ContinuousLinearMap.apply ℝ Coord5 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (τ, s)
          ((hX_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
        simpa [W, Function.comp_def, ContinuousLinearMap.apply_apply] using
          congrArg (fun L : (ℝ × ℝ) →L[ℝ] Coord5 => L (1, 0)) hfd
      have h2 : A = fderiv ℝ (fderiv ℝ X) (τ, s) (0, 1) (1, 0) := by
        have hfd := ((ContinuousLinearMap.apply ℝ Coord5 ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (τ, s)
          ((hX_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
        simpa [A, V, Function.comp_def, ContinuousLinearMap.apply_apply] using
          congrArg (fun L : (ℝ × ℝ) →L[ℝ] Coord5 => L (0, 1)) hfd
      rw [h1, h2]
      exact hsym.eq ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
    have hdW_τ : HasDerivAt (fun r => W (r, s)) A τ := by
      rw [← hschwarz]
      simpa [Function.comp_def] using ((hW_at.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt τ
        ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ s))
    have hdV_u : HasDerivAt (fun u => V (τ, u)) A s := by
      simpa [Function.comp_def] using ((hV_at.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_const s τ).prodMk (hasDerivAt_id' s))
    have hdX_τ : HasDerivAt (fun r => X (r, s)) (V (τ, s)) τ := by
      simpa [Function.comp_def] using ((hX_at.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt τ
        ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ s))
    have hdX_u : HasDerivAt (fun u => X (τ, u)) (W (τ, s)) s := by
      simpa [Function.comp_def] using ((hX_at.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_const s τ).prodMk (hasDerivAt_id' s))
    -- Relate `V (r, u)` and `W (r, u)` to `mvfderiv c` of `curveVelocity` near `(τ, s)`
    have hVW_chart : ∀ᶠ z : ℝ × ℝ in 𝓝 (τ, s),
        collarSec S hm z.1 z.2 ∈ c.source ∧
        V z = mvfderiv 𝓘(ℝ, Coord5) c (collarSec S hm z.1 z.2)
          (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun r => collarSec S hm r z.2) z.1) ∧
        W z = mvfderiv 𝓘(ℝ, Coord5) c (collarSec S hm z.1 z.2)
          (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => collarSec S hm z.1 u) z.2) := by
      have hmem_ts : (τ, s) ∈ Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨hτ, hs⟩
      have hsec_at := (collarSec_smooth S hm hl_dom).contMDiffAt
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem_ts)
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem_ts,
        hsec_at.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with ⟨r, u⟩ ⟨hr, hu⟩ hpc
      refine ⟨hpc, ?_, ?_⟩
      · have hmd_c := (contMDiffAt_of_mem_maximalAtlas hc hpc).mdifferentiableAt (by simp)
        have hmd_s := ((collarSec_smooth S hm hl_dom).contMDiffAt
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hr, hu⟩)).mdifferentiableAt (by simp)
        have hpath : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t, u)) r :=
          ((contDiff_id.prodMk (contDiff_const (c := u)) : ContDiff ℝ ∞ (fun t : ℝ => (t, u))).contMDiff).mdifferentiable
            (by simp) r
        have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, Coord5)) r
          (hmd_c.comp (r, u) hmd_s) hpath (1 : ℝ)
        have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) r
          hmd_c (hmd_s.comp r hpath) (1 : ℝ)
        have hp1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t, u)) r (1 : ℝ) = (1, 0) := by
          have hfd : fderiv ℝ (fun t : ℝ => (t, u)) r =
              (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ) :=
            ((hasFDerivAt_id (𝕜 := ℝ) r).prodMk (hasFDerivAt_const (𝕜 := ℝ) u r)).fderiv
          rw [mfderiv_eq_fderiv, hfd]; rfl
        have hX_fd : V (r, u) = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) X (r, u) (1, 0) := by
          dsimp only [V]; rw [mfderiv_eq_fderiv]; rfl
        rw [hX_fd, ← hp1]
        change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ((c : S.M → Coord5) ∘ fun z : ℝ × ℝ => collarSec S hm z.1 z.2)
          (r, u) _ = _
        rw [← h1]; exact h2
      · have hmd_c := (contMDiffAt_of_mem_maximalAtlas hc hpc).mdifferentiableAt (by simp)
        have hmd_s := ((collarSec_smooth S hm hl_dom).contMDiffAt
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hr, hu⟩)).mdifferentiableAt (by simp)
        have hpath : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (r, t)) u :=
          (((contDiff_const (c := r)).prodMk contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => (r, t))).contMDiff).mdifferentiable
            (by simp) u
        have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, Coord5)) u
          (hmd_c.comp (r, u) hmd_s) hpath (1 : ℝ)
        have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) u
          hmd_c (hmd_s.comp u hpath) (1 : ℝ)
        have hp1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (r, t)) u (1 : ℝ) = (0, 1) := by
          have hfd : fderiv ℝ (fun t : ℝ => (r, t)) u =
              (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ) :=
            ((hasFDerivAt_const (𝕜 := ℝ) r u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)).fderiv
          rw [mfderiv_eq_fderiv, hfd]; rfl
        have hX_fd : W (r, u) = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) X (r, u) (0, 1) := by
          dsimp only [W]; rw [mfderiv_eq_fderiv]; rfl
        rw [hX_fd, ← hp1]
        change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ((c : S.M → Coord5) ∘ fun z : ℝ × ℝ => collarSec S hm z.1 z.2)
          (r, u) _ = _
        rw [← h1]; exact h2
    let B := AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c
    let Γ := AtlasChart.connectionSymbol (Module.finBasis ℝ Coord5) c (DM S) p
    -- Geodesic acceleration along `r ↦ V (r, s)`
    have hdV_τ : HasDerivAt (fun r => V (r, s)) (-Γ (V (τ, s)) (V (τ, s))) τ := by
      let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb (hm.γ s)) (L_hor S (hm.γ s))
      let γ := maximalGeodesic (DM S) (DM_smooth S) u₀
      have hmem_τ := (psiGN_eq_maximalGeodesic S hl_dom hτ (hm.γ s)).1
      have hgeo := (maximalGeodesic_spec (DM S) (DM_smooth S) u₀).1.2 c hc τ hmem_τ
        (by rw [← (psiGN_eq_maximalGeodesic S hl_dom hτ (hm.γ s)).2]; exact hp)
      rw [← AtlasChart.connectionSymbol_apply (Module.finBasis ℝ Coord5) c hc (DM S)
        (by rw [← (psiGN_eq_maximalGeodesic S hl_dom hτ (hm.γ s)).2]; exact hp)] at hgeo
      have hev_V : (fun r => V (r, s)) =ᶠ[𝓝 τ] chartVelocity c γ := by
        have h1 : ∀ᶠ r in 𝓝 τ, (r, s) ∈ {z : ℝ × ℝ | collarSec S hm z.1 z.2 ∈ c.source ∧
            V z = mvfderiv 𝓘(ℝ, Coord5) c (collarSec S hm z.1 z.2)
              (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun t => collarSec S hm t z.2) z.1) ∧
            W z = mvfderiv 𝓘(ℝ, Coord5) c (collarSec S hm z.1 z.2)
              (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => collarSec S hm z.1 u) z.2)} :=
          (continuousAt_id.prodMk continuousAt_const).eventually hVW_chart
        filter_upwards [isOpen_Ioo.mem_nhds hτ, h1] with r hr hr_v
        rw [hr_v.2.1]
        have hev_γ : (fun t => collarSec S hm t s) =ᶠ[𝓝 r] γ := by
          filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
          exact (psiGN_eq_maximalGeodesic S hl_dom ht (hm.γ s)).2
        have hpt : collarSec S hm r s = γ r := hev_γ.self_of_nhds
        have hvel : (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun t => collarSec S hm t s) r : Coord5) =
            curveVelocity (I := 𝓘(ℝ, Coord5)) γ r :=
          mfderiv_congr_of_eventuallyEq_apply hev_γ (1 : ℝ)
        have haux : ∀ {q₁ q₂ : S.M} (hq : q₁ = q₂) (v₁ v₂ : Coord5) (hv : v₁ = v₂),
            mvfderiv 𝓘(ℝ, Coord5) c q₁ v₁ = mvfderiv 𝓘(ℝ, Coord5) c q₂ v₂ := by
          rintro _ _ rfl _ _ rfl; rfl
        exact haux hpt _ _ hvel
      have hγτ : γ τ = p := (psiGN_eq_maximalGeodesic S hl_dom hτ (hm.γ s)).2.symm
      have hW0 : chartVelocity c γ τ = V (τ, s) := hev_V.self_of_nhds.symm
      have hΓ_eq : AtlasChart.connectionSymbol (Module.finBasis ℝ Coord5) c (DM S) (γ τ)
          (chartVelocity c γ τ) (chartVelocity c γ τ) = Γ (V (τ, s)) (V (τ, s)) := by
        rw [hγτ, hW0]
      rw [hΓ_eq] at hgeo
      exact hgeo.congr_of_eventuallyEq hev_V
    -- Metric derivative along `τ` and `u` using `hasDerivAt_bilinear_comp`
    have hB_sm : ContDiffOn ℝ ∞ B c.target := AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc
    have hasDeriv_bil : ∀ (x γ₁ γ₂ : ℝ → Coord5) (t₀ : ℝ) (x' v' w' : Coord5),
        x t₀ = X (τ, s) →
        HasDerivAt x x' t₀ → HasDerivAt γ₁ v' t₀ → HasDerivAt γ₂ w' t₀ →
        HasDerivAt (fun t => B (x t) (γ₁ t) (γ₂ t))
          (fderiv ℝ B (X (τ, s)) x' (γ₁ t₀) (γ₂ t₀) + B (X (τ, s)) v' (γ₂ t₀) + B (X (τ, s)) (γ₁ t₀) w') t₀ :=
      fun x γ₁ γ₂ t₀ x' v' w' hx0 hdx hdv hdw =>
        hasDerivAt_bilinear_comp c.open_target hB_sm hx0 (c.map_source hp) hdx hdv hdw
    -- Step A: differentiate `u ↦ B (X (τ, u)) (V (τ, u)) (V (τ, u)) = G_raw τ u 1 1 = 0` at `u = s`
    have hdu_zero : B (X (τ, s)) (Γ (V (τ, s)) (W (τ, s))) (V (τ, s)) + B (X (τ, s)) (V (τ, s)) A = 0 := by
      have hd1 : HasDerivAt (fun u => B (X (τ, u)) (V (τ, u)) (V (τ, u)))
          (fderiv ℝ B (X (τ, s)) (W (τ, s)) (V (τ, s)) (V (τ, s)) +
            B (X (τ, s)) A (V (τ, s)) + B (X (τ, s)) (V (τ, s)) A) s :=
        hasDeriv_bil (fun u => X (τ, u)) (fun u => V (τ, u)) (fun u => V (τ, u)) s (W (τ, s)) A A rfl hdX_u hdV_u hdV_u
      have hev_0 : (fun u => B (X (τ, u)) (V (τ, u)) (V (τ, u))) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        have h1 := (continuousAt_const.prodMk continuousAt_id).eventually hVW_chart
        filter_upwards [isOpen_Ioo.mem_nhds hs, h1] with u hu hu_v
        dsimp only [id_eq] at hu_v
        rw [hu_v.2.1]
        have hbv := gaussianNullMap_basis_vectors S hm hl_dom hτ hu
        have hpair := metricInChart_apply_mvfderiv S.g.toPseudoRiemannianMetric c hc hu_v.1
          (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun r => collarSec S hm r u) τ)
          (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun r => collarSec S hm r u) τ)
        rw [hpair, ← hbv.2.1]
        exact h11_all τ hτ u hu
      have h0_eq := (hd1.congr_of_eventuallyEq hev_0.symm).unique (hasDerivAt_const s (0 : ℝ))
      have hrate := AtlasChart.metricInChart_compatible_rate S.g.toPseudoRiemannianMetric (DM S) (DM_compatible S)
        c hc (c.map_source hp) (W (τ, s)) (V (τ, s)) (V (τ, s))
      rw [c.left_inv hp] at hrate
      have hsym_A : B (X (τ, s)) A (V (τ, s)) = B (X (τ, s)) (V (τ, s)) A := S.g.symmetric _ _ _
      rw [hrate, hsym_A] at h0_eq
      change (B (X (τ, s)) (Γ (V (τ, s)) (W (τ, s))) (V (τ, s)) +
        B (X (τ, s)) (Γ (V (τ, s)) (W (τ, s))) (V (τ, s)) + B (X (τ, s)) (V (τ, s)) A) +
        B (X (τ, s)) (V (τ, s)) A = 0 at h0_eq
      linarith
    -- Step B: differentiate `r ↦ B (X (r, s)) (V (r, s)) (W (r, s)) = G_raw r s 1 2` at `r = τ`
    have hd_pair : HasDerivAt (fun r => B (X (r, s)) (V (r, s)) (W (r, s)))
        (fderiv ℝ B (X (τ, s)) (V (τ, s)) (V (τ, s)) (W (τ, s)) +
          B (X (τ, s)) (-Γ (V (τ, s)) (V (τ, s))) (W (τ, s)) + B (X (τ, s)) (V (τ, s)) A) τ :=
      hasDeriv_bil (fun r => X (r, s)) (fun r => V (r, s)) (fun r => W (r, s)) τ
        (V (τ, s)) (-Γ (V (τ, s)) (V (τ, s))) A rfl hdX_τ hdV_τ hdW_τ
    have hrate_τ := AtlasChart.metricInChart_compatible_rate S.g.toPseudoRiemannianMetric (DM S) (DM_compatible S)
      c hc (c.map_source hp) (V (τ, s)) (V (τ, s)) (W (τ, s))
    rw [c.left_inv hp] at hrate_τ
    have htor := AtlasChart.connectionSymbol_symmetric (DM S) (DM_torsion S) c hc hp (W (τ, s)) (V (τ, s))
    have hval0 : fderiv ℝ B (X (τ, s)) (V (τ, s)) (V (τ, s)) (W (τ, s)) +
        B (X (τ, s)) (-Γ (V (τ, s)) (V (τ, s))) (W (τ, s)) +
        B (X (τ, s)) (V (τ, s)) A = 0 := by
      have h1 : fderiv ℝ B (X (τ, s)) (V (τ, s)) (V (τ, s)) (W (τ, s)) =
          B (X (τ, s)) (Γ (V (τ, s)) (V (τ, s))) (W (τ, s)) +
          B (X (τ, s)) (Γ (W (τ, s)) (V (τ, s))) (V (τ, s)) := hrate_τ
      have hsym_tor : Γ (W (τ, s)) (V (τ, s)) = Γ (V (τ, s)) (W (τ, s)) := htor
      have hneg_B : B (X (τ, s)) (-Γ (V (τ, s)) (V (τ, s))) (W (τ, s)) =
          -(B (X (τ, s)) (Γ (V (τ, s)) (V (τ, s))) (W (τ, s))) :=
        ((B (X (τ, s))).flip (W (τ, s))).map_neg (Γ (V (τ, s)) (V (τ, s)))
      rw [h1, hsym_tor, hneg_B]; linarith
    have hev_12 : (fun r => G_raw S hm r s 1 2) =ᶠ[𝓝 τ] fun r => B (X (r, s)) (V (r, s)) (W (r, s)) := by
      have h1 := (continuousAt_id.prodMk continuousAt_const).eventually hVW_chart
      filter_upwards [isOpen_Ioo.mem_nhds hτ, h1] with r hr hr_v
      dsimp only [id_eq] at hr_v
      have hbv := gaussianNullMap_basis_vectors S hm hl_dom hr hs
      unfold G_raw
      rw [hbv.2.1, hbv.2.2.1, hr_v.2.1, hr_v.2.2]
      exact (metricInChart_apply_mvfderiv S.g.toPseudoRiemannianMetric c hc hr_v.1 _ _).symm
    exact (hval0 ▸ hd_pair).congr_of_eventuallyEq hev_12
  have h12_zero : G_raw S hm 0 s 1 2 = 0 := by
    have h0_mem : (0 : ℝ) ∈ Ioo (-l_dom) l_dom := ⟨by linarith, hl_dom_pos⟩
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom h0_mem hs
    unfold G_raw
    rw [hbv.2.1, hbv.2.2.1, collarSec_horizon]
    -- `curveVelocity (fun τ => collarSec τ s) 0 = L_hor S (hm.γ s)`
    let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb (hm.γ s)) (L_hor S (hm.γ s))
    have hev : (fun τ => collarSec S hm τ s) =ᶠ[𝓝 (0 : ℝ)] maximalGeodesic (DM S) (DM_smooth S) u₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with τ hτ
      exact (psiGN_eq_maximalGeodesic S hl_dom hτ (hm.γ s)).2
    have hvel1 : (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => collarSec S hm τ s) 0 : Coord5) =
        L_hor S (hm.γ s) := by
      have h1 : (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => collarSec S hm τ s) 0 : Coord5) =
          curveVelocity (I := 𝓘(ℝ, Coord5)) (maximalGeodesic (DM S) (DM_smooth S) u₀) 0 :=
        mfderiv_congr_of_eventuallyEq_apply hev (1 : ℝ)
      have hinit := maximalGeodesic_initial (DM S) (DM_smooth S) u₀
      rw [Bundle.TotalSpace.ext_iff] at hinit
      exact h1.trans (eq_of_heq hinit.2)
    have hvel2 : curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => collarSec S hm 0 u) s =
        mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s (1 : ℝ)) := by
      unfold curveVelocity
      have hfun : (fun u => collarSec S hm 0 u) = S.horizonEmb ∘ hm.γ := funext (collarSec_horizon S hm)
      rw [hfun]
      exact mfderiv_comp_apply s ((horizonEmb_contMDiff S).mdifferentiable (by simp) (hm.γ s))
        ((hm.γ_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp)) (1 : ℝ)
    change S.g.form (S.horizonEmb (hm.γ s))
      (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => collarSec S hm τ s) 0 : Coord5)
      (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => collarSec S hm 0 u) s) = 0
    rw [hvel1, hvel2]
    exact L_hor_orth S (hm.γ s) _
  have h12 : G_raw S hm l s 1 2 = 0 := by
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ hτ => (h12_rate τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (h12_rate τ hτ).deriv) hl ⟨by linarith, hl_dom_pos⟩
    exact hconst.trans h12_zero
  exact ⟨h11_all l hl s hs, h01, h31, h41, h12⟩

/-- Horizon `l = 0` metric values and degenerate `S.κ = 0` vanishing of `∂_l G_raw(0, s, 0, 0)`. -/
theorem G_raw_horizon_and_degenerate (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ} (hl_dom_pos : 0 < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {s : ℝ} (hs : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)) :
    G_raw S hm 0 s 0 0 = 0 ∧
    G_raw S hm 0 s 0 2 = 0 ∧
    G_raw S hm 0 s 0 3 = 0 ∧
    G_raw S hm 0 s 0 4 = 0 ∧
    G_raw S hm 0 s 2 2 = 1 ∧
    G_raw S hm 0 s 2 3 = 0 ∧
    G_raw S hm 0 s 2 4 = 0 ∧
    (S.κ = 0 → fderiv ℝ (fun p : ℝ × ℝ => G_raw S hm p.1 p.2 0 0) (0, s) (1, 0) = 0) := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-l_dom) l_dom := ⟨by linarith, hl_dom_pos⟩
  have hbv := gaussianNullMap_basis_vectors S hm hl_dom h0_mem hs
  have hmap0 : S.horizon.map (0, hm.γ s) = S.horizonEmb (hm.γ s) := by
    simp [S.horizon_map_eq, S.station_zero]
  have hvel_s : curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => collarSec S hm 0 u) s =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) s (1 : ℝ) := by
    unfold curveVelocity
    have hfun : (fun u => collarSec S hm 0 u) = S.horizonEmb ∘ hm.γ := funext (collarSec_horizon S hm)
    rw [hfun]
  have hvel_s' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s (1 : ℝ)) :=
    mfderiv_comp_apply s ((horizonEmb_contMDiff S).mdifferentiable (by simp) (hm.γ s))
      ((hm.γ_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp)) (1 : ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold G_raw; rw [hbv.1, collarSec_horizon, ← hmap0]; exact S.horizon.generator_null (0, hm.γ s)
  · unfold G_raw; rw [hbv.1, hbv.2.2.1, collarSec_horizon, hvel_s, hvel_s']
    exact horizonEmb_tangent_orth_generator S (hm.γ s) _
  · unfold G_raw; rw [hbv.1, hbv.2.2.2.1, collarSec_horizon, ← mfderiv_horizonEmb_ΦH₁]
    exact horizonEmb_tangent_orth_generator S (hm.γ s) _
  · unfold G_raw; rw [hbv.1, hbv.2.2.2.2, collarSec_horizon, ← mfderiv_horizonEmb_ΦH₂]
    exact horizonEmb_tangent_orth_generator S (hm.γ s) _
  · unfold G_raw; rw [hbv.2.2.1, collarSec_horizon, hvel_s]
    exact hm.γ_unit_speed s hs
  · unfold G_raw; rw [hbv.2.2.1, hbv.2.2.2.1, collarSec_horizon, hvel_s]
    exact hm.γ_orth₁ s hs
  · unfold G_raw; rw [hbv.2.2.1, hbv.2.2.2.2, collarSec_horizon, hvel_s]
    exact hm.γ_orth₂ s hs
  · intro hκ
    let K_norm : S.M → ℝ := fun y => S.g.form y (S.horizon.generator y) (S.horizon.generator y)
    have hK_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ K_norm := by
      intro p
      have h1 : ContMDiffAt 𝓘(ℝ, Coord5) ((𝓘(ℝ, Coord5)).prod 𝓘(ℝ, ℝ)) ∞
          (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial S.M ℝ) q (K_norm q)) p :=
        (S.g.smooth_form p).clm_bundle_apply₂
          (S.horizon.smooth_generator p) (S.horizon.smooth_generator p)
      exact (Bundle.contMDiffAt_section p).mp h1
    have hcur_eq : (fun τ => G_raw S hm τ s 0 0) =ᶠ[𝓝 (0 : ℝ)] fun τ => K_norm (collarSec S hm τ s) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with τ hτ
      have hbv' := gaussianNullMap_basis_vectors S hm hl_dom hτ hs
      unfold G_raw; rw [hbv'.1]
    have hmem_0s : ((0 : ℝ), s) ∈ Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨h0_mem, hs⟩
    have hd_lhs : HasDerivAt (fun τ => G_raw S hm τ s 0 0)
        (fderiv ℝ (fun p : ℝ × ℝ => G_raw S hm p.1 p.2 0 0) (0, s) (1, 0)) 0 := by
      have hgd := ((G_raw_smooth S hm hl_dom 0 0).contDiffAt
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem_0s)).differentiableAt (by simp)
      exact hgd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s))
    have hsec_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun τ => collarSec S hm τ s) 0 :=
      ContMDiffAt.comp (g := fun p : ℝ × ℝ => collarSec S hm p.1 p.2) (0 : ℝ)
        ((collarSec_smooth S hm hl_dom).contMDiffAt
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem_0s))
        ((contDiff_id.prodMk (contDiff_const (c := s)) : ContDiff ℝ ∞ (fun τ : ℝ => (τ, s))).contMDiff.contMDiffAt)
    have hd_rhs : HasDerivAt (fun τ => K_norm (collarSec S hm τ s))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) K_norm (S.horizonEmb (hm.γ s)) (L_hor S (hm.γ s))) 0 := by
      have hcomp := (hK_sm.contMDiffAt.comp (0 : ℝ) hsec_at).mdifferentiableAt (by simp)
      have hfd := (hasMFDerivAt_iff_hasFDerivAt.mp hcomp.hasMFDerivAt).hasDerivAt
      have hmf := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ)
        (hK_sm.mdifferentiable (by simp) _) (hsec_at.mdifferentiableAt (by simp)) (1 : ℝ)
      -- Velocity of `τ ↦ collarSec τ s` at `0` is `L_hor S (hm.γ s)`
      let u₀ : TangentBundle 𝓘(ℝ, Coord5) S.M := TotalSpace.mk' Coord5 (S.horizonEmb (hm.γ s)) (L_hor S (hm.γ s))
      have hev_g : (fun τ => collarSec S hm τ s) =ᶠ[𝓝 (0 : ℝ)] maximalGeodesic (DM S) (DM_smooth S) u₀ := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with τ hτ
        exact (psiGN_eq_maximalGeodesic S hl_dom hτ (hm.γ s)).2
      have hvel : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ => collarSec S hm τ s) 0 (1 : ℝ) : Coord5) =
          L_hor S (hm.γ s) := by
        have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ => collarSec S hm τ s) 0 (1 : ℝ) : Coord5) =
            curveVelocity (I := 𝓘(ℝ, Coord5)) (maximalGeodesic (DM S) (DM_smooth S) u₀) 0 :=
          mfderiv_congr_of_eventuallyEq_apply hev_g (1 : ℝ)
        have hinit := maximalGeodesic_initial (DM S) (DM_smooth S) u₀
        rw [Bundle.TotalSpace.ext_iff] at hinit
        exact h1.trans (eq_of_heq hinit.2)
      have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (K_norm ∘ fun τ => collarSec S hm τ s) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) K_norm (S.horizonEmb (hm.γ s)) (L_hor S (hm.γ s)) := by
        rw [hmf]
        have haux : ∀ {p : S.M} (hp : p = S.horizonEmb (hm.γ s)) (v w : Coord5) (hv : v = w),
            mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) K_norm p v =
              mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) K_norm (S.horizonEmb (hm.γ s)) w := by
          rintro _ rfl _ _ rfl; rfl
        exact haux (collarSec_horizon S hm s) _ _ hvel
      exact hfd.congr_deriv hval
    have heq := (hd_lhs.congr_of_eventuallyEq hcur_eq.symm).unique hd_rhs
    have hsg := S.horizon_surfaceGravity (0, hm.γ s) (L_hor S (hm.γ s))
    rw [hmap0, hκ] at hsg
    simpa using heq.trans hsg

/-- Exact pole `π`-rotation reflection parities for `G_raw S hm l s i j` at both poles `s = 0`
and `s = hm.L_H`. -/
theorem G_raw_pole_parities (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {l t : ℝ} (hl : l ∈ Ioo (-l_dom) l_dom) (ht : |t| < hm.ε) (i j : Slot5) :
    (G_raw S hm l (-t) i j =
      (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) * G_raw S hm l t i j) ∧
    (G_raw S hm l (hm.L_H + t) i j =
      (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) * G_raw S hm l (hm.L_H - t) i j) := by
  have hdom_open : IsOpen {y : Coord5 | y 1 ∈ Ioo (-l_dom) l_dom ∧ y 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} :=
    (isOpen_Ioo.preimage (continuous_apply (1 : Fin 5))).inter
      (isOpen_Ioo.preimage (continuous_apply (2 : Fin 5)))
  have haux : ∀ (v : ℤ × ℤ) (s₀ s₁ s₂ : ℝ),
      s₁ ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) → s₂ ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) →
      s₁ + s₂ = 2 * s₀ →
      (∀ᶠ u in 𝓝 s₂, S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (collarSec S hm l u) =
        collarSec S hm l (2 * s₀ - u)) →
      (∀ᶠ y : Coord5 in 𝓝 (![0, l, s₂, 0, 0] : Coord5),
        S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (gaussianNullMap S (collarSec S hm) y) =
          gaussianNullMap S (collarSec S hm) ![y 0, y 1, 2 * s₀ - y 2, y 3, y 4]) →
      G_raw S hm l s₁ i j =
        (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) * G_raw S hm l s₂ i j := by
    intro v s₀ s₁ s₂ hs₁ hs₂ hsum _ hev_map
    let x₁ : Coord5 := ![0, l, s₁, 0, 0]
    let x₂ : Coord5 := ![0, l, s₂, 0, 0]
    let refl : Coord5 → Coord5 := fun y => ![y 0, y 1, 2 * s₀ - y 2, y 3, y 4]
    have hrefl_x₂ : refl x₂ = x₁ := by
      ext k; fin_cases k <;> simp [refl, x₁, x₂]; linarith
    have hrefl_sm : ContDiff ℝ ∞ refl := by
      rw [contDiff_pi]; intro k; fin_cases k
      · exact contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)
      · exact contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5)
      · exact contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (2 : Fin 5))
      · exact contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (3 : Fin 5)
      · exact contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (4 : Fin 5)
    have hrefl_deriv : ∀ k : Slot5, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) refl x₂ (Pi.single k 1) =
        (if k = 2 then (-1 : ℝ) else 1) • Pi.single k 1 := by
      intro k
      let L : Coord5 →L[ℝ] Coord5 :=
        ({ toFun := fun w => ![w 0, w 1, -w 2, w 3, w 4]
           map_add' := fun a b => by ext m; fin_cases m <;> simp; ring
           map_smul' := fun r a => by ext m; fin_cases m <;> simp } : Coord5 →ₗ[ℝ] Coord5).toContinuousLinearMap
      have hfd : HasFDerivAt refl L x₂ := by
        have hlin : refl = fun y => ![0, 0, 2 * s₀, 0, 0] + L y := by
          funext y; ext m; fin_cases m <;> simp [refl, L, sub_eq_add_neg]
        rw [hlin]
        convert (hasFDerivAt_const (![0, 0, 2 * s₀, 0, 0] : Coord5) x₂).add L.hasFDerivAt using 1
        simp
      have h1 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) refl x₂ (Pi.single k 1) : Coord5) = L (Pi.single k 1) := by
        rw [mfderiv_eq_fderiv, hfd.fderiv]; rfl
      change (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) refl x₂ (Pi.single k 1) : Coord5) = _
      rw [h1]
      change (L (Pi.single k 1) : Coord5) = ((if k = 2 then (-1 : ℝ) else 1) • Pi.single k 1 : Coord5)
      ext m; fin_cases k <;> fin_cases m <;> simp [L]
    let R := S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi)
    have hx₁_mem : x₁ ∈ {y : Coord5 | y 1 ∈ Ioo (-l_dom) l_dom ∧ y 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} := ⟨hl, hs₁⟩
    have hx₂_mem : x₂ ∈ {y : Coord5 | y 1 ∈ Ioo (-l_dom) l_dom ∧ y 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} := ⟨hl, hs₂⟩
    have hmd_F₁ := ((gaussianNullMap_collarSec_smooth S hm hl_dom).contMDiffAt
      (hdom_open.mem_nhds hx₁_mem)).mdifferentiableAt (by simp)
    have hmd_F₂ := ((gaussianNullMap_collarSec_smooth S hm hl_dom).contMDiffAt
      (hdom_open.mem_nhds hx₂_mem)).mdifferentiableAt (by simp)
    have hpush : ∀ k : Slot5,
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R (collarSec S hm l s₂)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₂ (Pi.single k 1)) : Coord5) =
        ((if k = 2 then (-1 : ℝ) else 1) •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₁ (Pi.single k 1) : Coord5) := by
      intro k
      have h1 := mfderiv_comp_apply x₂
        ((axialFlow_contMDiff S ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi)).mdifferentiable (by simp) _)
        hmd_F₂ (Pi.single k 1)
      have h2 := mfderiv_comp_apply x₂ (by rw [hrefl_x₂]; exact hmd_F₁)
        (hrefl_sm.contMDiff.mdifferentiable (by simp) x₂) (Pi.single k 1)
      have hev_comp : (R ∘ gaussianNullMap S (collarSec S hm)) =ᶠ[𝓝 x₂]
          (gaussianNullMap S (collarSec S hm) ∘ refl) := hev_map
      have heq_ap : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (R ∘ gaussianNullMap S (collarSec S hm)) x₂
            (Pi.single k (1 : ℝ) : TangentSpace 𝓘(ℝ, Coord5) x₂) : Coord5) =
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm) ∘ refl) x₂
            (Pi.single k (1 : ℝ) : TangentSpace 𝓘(ℝ, Coord5) x₂) : Coord5) :=
        mfderiv_congr_of_eventuallyEq_apply hev_comp (Pi.single k (1 : ℝ) : TangentSpace 𝓘(ℝ, Coord5) x₂)
      have hval2 : gaussianNullMap S (collarSec S hm) x₂ = collarSec S hm l s₂ := by
        simp [gaussianNullMap, x₂, S.axial_zero, S.station_zero]
      have haux : ∀ {p : S.M} (hp : p = collarSec S hm l s₂) (w : Coord5),
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R p w : Coord5) =
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R (collarSec S hm l s₂) w : Coord5) := by
        rintro _ rfl _; rfl
      have haux1 : ∀ {y : Coord5} (hy : y = x₁) (w : Coord5),
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) y w : Coord5) =
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₁ w : Coord5) := by
        rintro _ rfl _; rfl
      exact (haux hval2 _).symm.trans (h1.symm.trans (heq_ap.trans
        (h2.trans ((haux1 hrefl_x₂ _).trans (by rw [hrefl_deriv k, map_smul])))))
    have hpt : R (collarSec S hm l s₂) = collarSec S hm l s₁ := by
      have h : R (gaussianNullMap S (collarSec S hm) x₂) =
          gaussianNullMap S (collarSec S hm) (refl x₂) := hev_map.self_of_nhds
      have h1 : gaussianNullMap S (collarSec S hm) x₂ = collarSec S hm l s₂ := by
        simp [gaussianNullMap, x₂, S.axial_zero, S.station_zero]
      have h2 : gaussianNullMap S (collarSec S hm) (refl x₂) = collarSec S hm l s₁ := by
        rw [hrefl_x₂]; simp [gaussianNullMap, x₁, S.axial_zero, S.station_zero]
      rw [h1, h2] at h
      exact h
    have hisom := S.axial_isom ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (collarSec S hm l s₂)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₂ (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₂ (Pi.single j 1))
    have hform_eq : S.g.form (R (collarSec S hm l s₂))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R (collarSec S hm l s₂)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₂ (Pi.single i 1)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R (collarSec S hm l s₂)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₂ (Pi.single j 1))) =
      S.g.form (collarSec S hm l s₁)
        ((if i = 2 then (-1 : ℝ) else 1) •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₁ (Pi.single i 1))
        ((if j = 2 then (-1 : ℝ) else 1) •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₁ (Pi.single j 1)) := by
      have haux : ∀ {p q : S.M} (hp : p = q) (u₁ u₂ v₁ v₂ : Coord5) (hu : u₁ = u₂) (hv : v₁ = v₂),
          S.g.form p u₁ v₁ = S.g.form q u₂ v₂ := by rintro _ _ rfl _ _ _ _ rfl rfl; rfl
      exact haux hpt _ _ _ _ (hpush i) (hpush j)
    have hisom' : S.g.form (collarSec S hm l s₁)
        ((if i = 2 then (-1 : ℝ) else 1) •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₁ (Pi.single i 1))
        ((if j = 2 then (-1 : ℝ) else 1) •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) x₁ (Pi.single j 1)) =
      G_raw S hm l s₂ i j := hform_eq.symm.trans hisom
    have hbil_smul : ∀ (a b : ℝ) (u w : TangentSpace 𝓘(ℝ, Coord5) (collarSec S hm l s₁)),
        S.g.form (collarSec S hm l s₁) (a • u) (b • w) = a * (b * S.g.form (collarSec S hm l s₁) u w) :=
      fun a b u w => by simp [map_smul, smul_eq_mul]; ring
    rw [hbil_smul] at hisom'
    have hsq : ∀ k : Slot5, (if k = 2 then (-1 : ℝ) else 1) * (if k = 2 then (-1 : ℝ) else 1) = 1 := fun k => by
      split_ifs <;> norm_num
    change (if i = 2 then (-1 : ℝ) else 1) * ((if j = 2 then (-1 : ℝ) else 1) * G_raw S hm l s₁ i j) =
      G_raw S hm l s₂ i j at hisom'
    calc G_raw S hm l s₁ i j
        = ((if i = 2 then (-1 : ℝ) else 1) * (if i = 2 then (-1 : ℝ) else 1)) *
          (((if j = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1)) * G_raw S hm l s₁ i j) := by
            rw [hsq i, hsq j, one_mul, one_mul]
      _ = (if i = 2 then (-1 : ℝ) else 1) * ((if j = 2 then (-1 : ℝ) else 1) *
          ((if i = 2 then (-1 : ℝ) else 1) * ((if j = 2 then (-1 : ℝ) else 1) * G_raw S hm l s₁ i j))) := by ring
      _ = (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) * G_raw S hm l s₂ i j := by
            rw [hisom']; ring
  rw [abs_lt] at ht
  constructor
  · apply haux vL 0 (-t) t ⟨by linarith, by linarith [hm.L_H_pos]⟩ ⟨ht.1, by linarith [hm.L_H_pos]⟩ (by ring)
    · filter_upwards [(isOpen_Ioo (a := -hm.ε) (b := hm.ε)).mem_nhds ht] with u hu
      simpa using collarSec_reflect_left S hm hl_dom hl (abs_lt.mpr hu)
    · have h1 : ∀ᶠ y : Coord5 in 𝓝 (![0, l, t, 0, 0] : Coord5), y 1 ∈ Ioo (-l_dom) l_dom :=
        (continuous_apply (1 : Fin 5)).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hl)
      have h2 : ∀ᶠ y : Coord5 in 𝓝 (![0, l, t, 0, 0] : Coord5), y 2 ∈ Ioo (-hm.ε) hm.ε :=
        (continuous_apply (2 : Fin 5)).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
      filter_upwards [h1, h2] with y hy1 hy2
      simp only [gaussianNullMap, ← S.flow_comm, ← S.axial_add]
      rw [show (vL.1 : ℝ) * Real.pi + (S.Ω₁ * y 0 + y 3) = (S.Ω₁ * y 0 + y 3) + (vL.1 : ℝ) * Real.pi by ring,
        show (vL.2 : ℝ) * Real.pi + (S.Ω₂ * y 0 + y 4) = (S.Ω₂ * y 0 + y 4) + (vL.2 : ℝ) * Real.pi by ring,
        S.axial_add, collarSec_reflect_left S hm hl_dom hy1 (abs_lt.mpr hy2)]
      simp
  · apply haux vR hm.L_H (hm.L_H + t) (hm.L_H - t)
      ⟨by linarith [hm.L_H_pos], by linarith⟩ ⟨by linarith [hm.L_H_pos], by linarith⟩ (by ring)
    · have hsub_mem : hm.L_H - t ∈ Ioo (hm.L_H - hm.ε) (hm.L_H + hm.ε) := ⟨by linarith, by linarith⟩
      filter_upwards [(isOpen_Ioo (a := hm.L_H - hm.ε) (b := hm.L_H + hm.ε)).mem_nhds hsub_mem] with u hu
      have h := collarSec_reflect_right S hm hl_dom hl (t := u - hm.L_H)
        (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have h1 : hm.L_H + (u - hm.L_H) = u := by ring
      have h2 : hm.L_H - (u - hm.L_H) = 2 * hm.L_H - u := by ring
      rwa [h1, h2] at h
    · have h1 : ∀ᶠ y : Coord5 in 𝓝 (![0, l, hm.L_H - t, 0, 0] : Coord5), y 1 ∈ Ioo (-l_dom) l_dom :=
        (continuous_apply (1 : Fin 5)).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hl)
      have h2 : ∀ᶠ y : Coord5 in 𝓝 (![0, l, hm.L_H - t, 0, 0] : Coord5),
          y 2 ∈ Ioo (hm.L_H - hm.ε) (hm.L_H + hm.ε) :=
        (continuous_apply (2 : Fin 5)).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (show (![0, l, hm.L_H - t, 0, 0] : Coord5) 2 ∈ Ioo (hm.L_H - hm.ε) (hm.L_H + hm.ε) from
            ⟨by simp; linarith [ht.2], by simp; linarith [ht.1]⟩))
      filter_upwards [h1, h2] with y hy1 hy2
      simp only [gaussianNullMap, ← S.flow_comm, ← S.axial_add]
      rw [show (vR.1 : ℝ) * Real.pi + (S.Ω₁ * y 0 + y 3) = (S.Ω₁ * y 0 + y 3) + (vR.1 : ℝ) * Real.pi by ring,
        show (vR.2 : ℝ) * Real.pi + (S.Ω₂ * y 0 + y 4) = (S.Ω₂ * y 0 + y 4) + (vR.2 : ℝ) * Real.pi by ring,
        S.axial_add]
      have h := collarSec_reflect_right S hm hl_dom hy1 (t := y 2 - hm.L_H)
        (abs_lt.mpr ⟨by linarith [hy2.1], by linarith [hy2.2]⟩)
      have ha : hm.L_H + (y 2 - hm.L_H) = y 2 := by ring
      have hb : hm.L_H - (y 2 - hm.L_H) = 2 * hm.L_H - y 2 := by ring
      rw [ha, hb] at h
      simp [h]

end RawMetricPullback

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

