module

public import TruthMines.Results.KerrDeSitterUniqueness.ChiralTorusAndCmetric
public import TruthMines.Results.KerrDeSitterUniqueness.GlobalMazurBoundaryUniqueness
public import TruthMines.Results.KerrDeSitterUniqueness.KerrDeSitterConeInclusion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global All-Spin Magic-Square Rigidity, Self-Contained Cone-Free Static (`J = 0`) Uniqueness, and Connected-Component Propagation

Establishes the three global `N = 2` Petrov Type-D reduction theorems on orbit rectangles:

1. **Global Integral Magic-Square Petrov Type-D Rigidity (`global_magic_square_typeD_exhaustion`)**:
   On any open orbit rectangle `(a₁, b₁) × (a₂, b₂)` (allowing singular boundary behavior of
   `g_p = ∇ ln(ρ e^{-2a})` at the degenerate horizon/axis boundary `ρ = 0`) whose shrunk-rectangle
   Magic-Square flux tends to `0` as `δ → 0⁺`, every `C²` Petrov-ratio solution strictly inside the
   open Magic-Square cone `∑_i w_i (Q_r g_{p,i} + Q_i g_{t,i})² < 20 Q_r² (Q_r² + Q_i²) W_L`
   satisfies `z_r ≡ 0` and `z_i ≡ 0` (`Q_ℂ ≡ 1`, exact Petrov Type D) globally—with no smallness
   assumption and no `Re E_W > 0` hypothesis.
2. **Self-Contained Cone-Free Static (`J = 0`) Petrov Type-D Theorem (`static_cone_free_typeD_on_rect`)**:
   Closes the static slice `{J = 0}` completely inside 2D orbit geometry—eliminating the external
   4D harmonic-Weyl citation to Derdziński (1983) in Tian (`arXiv:2612.29932`)—by combining the
   2D interior maximum principle on the static Petrov-ratio equation (`Q_r ≤ 1`) with the global
   Neumann integral law `∫_{[a₁, b₁] × [a₂, b₂]} (1 - Q_r) e^{2a} W_L = ∫ Δ_μ Υ = 0` (`Q_r ≡ 1`).
3. **Open-and-Closed Connected-Family All-Spin Propagation (`connected_family_all_spin_typeD_rigidity`)**:
   Combining compactness of `[a₁, b₁] × [a₂, b₂]` with open-and-closedness of the Petrov Type-D
   locus along any continuous 1-parameter family `s ∈ [0, 1]` anchored at a Type-D endpoint `s = 0`
   (such as the static slice `{J = 0}`) propagates `z_r(s) ≡ 0 ∧ z_i(s) ≡ 0` across all `s ∈ [0, 1]`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-! ### 1. Global Integral Magic-Square Petrov Type-D Rigidity via Interior Exhaustion -/

private theorem petrovQr_contDiffOn_one {U : Set OrbitPlane}
    {zr zi : OrbitPlane → ℝ} (hzr : ContDiffOn ℝ 2 zr U) (hzi : ContDiffOn ℝ 2 zi U)
    (hQr_dom : ∀ p ∈ U, zr p < 1) :
    ContDiffOn ℝ 1 (petrovQr zr zi) U := by
  have hzr1 : ContDiffOn ℝ 1 zr U := hzr.of_le (by norm_num)
  have hzi1 : ContDiffOn ℝ 1 zi U := hzi.of_le (by norm_num)
  unfold petrovQr
  refine (contDiffOn_const.sub hzr1).div (((contDiffOn_const.sub hzr1).pow 2).add (hzi1.pow 2)) ?_
  intro p hp
  have hpos : 0 < 1 - zr p := sub_pos.mpr (hQr_dom p hp)
  positivity

private theorem petrovQi_contDiffOn_one {U : Set OrbitPlane}
    {zr zi : OrbitPlane → ℝ} (hzr : ContDiffOn ℝ 2 zr U) (hzi : ContDiffOn ℝ 2 zi U)
    (hQr_dom : ∀ p ∈ U, zr p < 1) :
    ContDiffOn ℝ 1 (petrovQi zr zi) U := by
  have hzr1 : ContDiffOn ℝ 1 zr U := hzr.of_le (by norm_num)
  have hzi1 : ContDiffOn ℝ 1 zi U := hzi.of_le (by norm_num)
  unfold petrovQi
  refine hzi1.div (((contDiffOn_const.sub hzr1).pow 2).add (hzi1.pow 2)) ?_
  intro p hp
  have hpos : 0 < 1 - zr p := sub_pos.mpr (hQr_dom p hp)
  positivity

private theorem magicSquareWeightedFlux_contDiffOn_one {U : Set OrbitPlane} (hO : IsOpen U)
    {w gp gt : Fin 2 → OrbitPlane → ℝ} {zr zi : OrbitPlane → ℝ}
    (hzr : ContDiffOn ℝ 2 zr U) (hzi : ContDiffOn ℝ 2 zi U)
    (hw : ∀ i, ContDiffOn ℝ 1 (w i) U)
    (hgp : ∀ i, ContDiffOn ℝ 1 (gp i) U)
    (hgt : ∀ i, ContDiffOn ℝ 1 (gt i) U)
    (hQr_dom : ∀ p ∈ U, zr p < 1) (i : Fin 2) :
    ContDiffOn ℝ 1 (fun p => w i p * magicSquareFlux directions zr zi gp gt i p) U := by
  have hzr1 : ContDiffOn ℝ 1 zr U := hzr.of_le (by norm_num)
  have hzi1 : ContDiffOn ℝ 1 zi U := hzi.of_le (by norm_num)
  have hQr1 := petrovQr_contDiffOn_one hzr hzi hQr_dom
  have hQi1 := petrovQi_contDiffOn_one hzr hzi hQr_dom
  have hdzr : ContDiffOn ℝ 1 (directional (directions i) zr) U := by
    fin_cases i
    · exact contDiffOn_dxConformal (k := 1) hO hzr
    · exact contDiffOn_dyConformal (k := 1) hO hzr
  have hdzi : ContDiffOn ℝ 1 (directional (directions i) zi) U := by
    fin_cases i
    · exact contDiffOn_dxConformal (k := 1) hO hzi
    · exact contDiffOn_dyConformal (k := 1) hO hzi
  have hJre : ContDiffOn ℝ 1 (petrovCurrentRe directions zr zi gp gt i) U := by
    unfold petrovCurrentRe
    exact (((hQr1.mul hdzr).sub (hQi1.mul hdzi)).add (hzr1.mul (hgp i))).sub (hzi1.mul (hgt i))
  have hJim : ContDiffOn ℝ 1 (petrovCurrentIm directions zr zi gp gt i) U := by
    unfold petrovCurrentIm
    exact (((hQi1.mul hdzr).add (hQr1.mul hdzi)).add (hzi1.mul (hgp i))).add (hzr1.mul (hgt i))
  have hflux : ContDiffOn ℝ 1 (magicSquareFlux directions zr zi gp gt i) U := by
    unfold magicSquareFlux
    exact ((hzr1.mul hJre).add (hzi1.mul hJim)).sub
      ((((hzr1.pow 2).add (hzi1.pow 2)).div_const 2).mul (hgp i))
  exact (hw i).mul hflux

/-- **Global Integral Nonlinear Magic-Square Petrov Type-D Rigidity Theorem**:
On any open orbit rectangle `U = (a₁, b₁) × (a₂, b₂)` where `(zr, zi)` solve the
Petrov-ratio divergence equations inside the open Magic-Square cone
`∑_i w_i (Q_r g_{p,i} + Q_i g_{t,i})² < 20 Q_r² (Q_r² + Q_i²) W_L` and the shrunk-rectangle
normal Magic-Square flux tends to `0` as `δ → 0⁺` (matching the `O(√ρ) → 0` horizon/axis decay),
`zr p = 0`, `zi p = 0`, `petrovQr zr zi p = 1`, and `petrovQi zr zi p = 0` at every `p ∈ U`. -/
theorem global_magic_square_typeD_exhaustion
    {a₁ b₁ a₂ b₂ : ℝ}
    {w gp gt : Fin 2 → OrbitPlane → ℝ}
    {zr zi WL : OrbitPlane → ℝ}
    (hzr : ContDiffOn ℝ 2 zr (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hzi : ContDiffOn ℝ 2 zi (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hw : ∀ i, ContDiffOn ℝ 1 (w i) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hgp : ∀ i, ContDiffOn ℝ 1 (gp i) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hgt : ∀ i, ContDiffOn ℝ 1 (gt i) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hw_nonneg : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, ∀ i, 0 ≤ w i p)
    (hQr_dom : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, zr p < 1)
    (hDivRe : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      weightedDivergence directions w (petrovCurrentRe directions zr zi gp gt) p =
        4 * (petrovQr zr zi p - 1) * WL p)
    (hDivIm : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      weightedDivergence directions w (petrovCurrentIm directions zr zi gp gt) p =
        4 * petrovQi zr zi p * WL p)
    (hDivGp : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      weightedDivergence directions w gp p =
        (1 / 2) * (∑ i, w i p * ((1 - zr p) * ((gp i p) ^ 2 - (gt i p) ^ 2) +
          2 * zi p * gp i p * gt i p)) - 2 * petrovQr zr zi p * WL p)
    (hConeStrict : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      ∑ i, w i p * (petrovQr zr zi p * gp i p + petrovQi zr zi p * gt i p) ^ 2 <
        20 * (petrovQr zr zi p) ^ 2 *
          ((petrovQr zr zi p) ^ 2 + (petrovQi zr zi p) ^ 2) * WL p)
    (hFlux : Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w
      (magicSquareFlux directions zr zi gp gt)) (𝓝[>] 0) (𝓝 0)) :
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      zr p = 0 ∧ zi p = 0 ∧ petrovQr zr zi p = 1 ∧ petrovQi zr zi p = 0 := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hw_diff : ∀ i, DifferentiableOn ℝ (w i) U := fun i => (hw i).differentiableOn (by norm_num)
  have hgp_diff : ∀ i, DifferentiableOn ℝ (gp i) U := fun i => (hgp i).differentiableOn (by norm_num)
  have hgt_diff : ∀ i, DifferentiableOn ℝ (gt i) U := fun i => (hgt i).differentiableOn (by norm_num)
  have hwF₀ := magicSquareWeightedFlux_contDiffOn_one hO hzr hzi hw hgp hgt hQr_dom 0
  have hwF₁ := magicSquareWeightedFlux_contDiffOn_one hO hzr hzi hw hgp hgt hQr_dom 1
  have hNonneg : ∀ p ∈ U,
      0 ≤ weightedDivergence directions w (magicSquareFlux directions zr zi gp gt) p := by
    intro p hp
    exact magic_square_divergence_nonneg_on directions w hO zr zi WL gp gt
      hzr hzi hgp_diff hgt_diff hw_diff hQr_dom hp
      (hDivRe p hp) (hDivIm p hp) (hDivGp p hp) (hw_nonneg p hp) (hConeStrict p hp).le
  have hDivZero := nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    hwF₀ hwF₁ hNonneg hFlux
  intro p hp
  have hzz := magic_square_vanishing_of_div_nonpos directions w hO zr zi WL gp gt
    hzr hzi hgp_diff hgt_diff hw_diff hQr_dom hp
    (hDivRe p hp) (hDivIm p hp) (hDivGp p hp) (hw_nonneg p hp) (hConeStrict p hp)
    (hDivZero p hp).le
  refine ⟨hzz.1, hzz.2, ?_, ?_⟩
  · unfold petrovQr; rw [hzz.1, hzz.2]; norm_num
  · unfold petrovQi; rw [hzz.1, hzz.2]; norm_num

/-! ### 2. Self-Contained Cone-Free Static (`J = 0`) Petrov Type-D Theorem on `[a₁, b₁] × [a₂, b₂]` -/

/-- Elementary 1D first- and second-derivative test at an interior global maximum `t₀ ∈ (a, b)`:
if `g : ℝ → ℝ` is `C²` at `t₀` and `g t ≤ g t₀` on `[a, b]` (`a < t₀ < b`), then
`deriv g t₀ = 0` and `deriv (deriv g) t₀ ≤ 0`. -/
theorem deriv_zero_and_second_deriv_nonpos_of_interior_max
    {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b)
    {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g t₀)
    (hmax : ∀ t ∈ Icc a b, g t ≤ g t₀) :
    deriv g t₀ = 0 ∧ deriv (deriv g) t₀ ≤ 0 := by
  have hIoo_nhds : Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ⟨ha, hb⟩
  have hloc : IsLocalMax g t₀ := by
    filter_upwards [hIoo_nhds] with t ht
    exact hmax t (Ioo_subset_Icc_self ht)
  have hd0 : deriv g t₀ = 0 := hloc.deriv_eq_zero
  refine ⟨hd0, ?_⟩
  have hderiv_eq : deriv g = fun t => fderiv ℝ g t 1 := rfl
  have hg'1 : ContDiffAt ℝ 1 (deriv g) t₀ := by
    rw [hderiv_eq]
    exact directional_contDiffAt (n := 1) (1 : ℝ) hg
  have hdd : HasDerivAt (deriv g) (deriv (deriv g) t₀) t₀ :=
    (hg'1.differentiableAt (by decide)).hasDerivAt
  have hg_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ g t := by
    filter_upwards [hg.eventually (by norm_num)] with t ht
    exact ht.differentiableAt (by decide)
  rcases Metric.eventually_nhds_iff.mp (hg_ev.and hIoo_nhds) with ⟨ε, hε, hball⟩
  by_contra hpos
  push Not at hpos
  have hslope_tendsto := hdd.tendsto_slope_zero_right
  rcases Metric.tendsto_nhds.mp hslope_tendsto (deriv (deriv g) t₀ / 2) (half_pos hpos) with hEv
  have hEv' := eventually_nhdsWithin_iff.mp hEv
  rcases Metric.eventually_nhds_iff.mp hEv' with ⟨η, hη, hηball⟩
  let h : ℝ := min (ε / 2) (η / 2)
  have hh_pos : 0 < h := lt_min (half_pos hε) (half_pos hη)
  have hh_η : dist h 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    linarith [min_le_right (ε / 2) (η / 2)]
  have hsl := hηball hh_η hh_pos
  rw [Real.dist_eq] at hsl
  -- Apply MVT to `g` on `[t₀, t₀ + h]`:
  have hg_cont_sub : ContinuousOn g (Icc t₀ (t₀ + h)) := by
    intro t ht
    have hdist : dist t t₀ < ε := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2, min_le_left (ε / 2) (η / 2)]
    exact (hball hdist).1.continuousAt.continuousWithinAt
  have hg_diff_sub : ∀ t ∈ Ioo t₀ (t₀ + h), HasDerivAt g (deriv g t) t := by
    intro t ht
    have hdist : dist t t₀ < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
      linarith [ht.2, min_le_left (ε / 2) (η / 2)]
    exact (hball hdist).1.hasDerivAt
  rcases exists_hasDerivAt_eq_slope g (deriv g) (by linarith) hg_cont_sub hg_diff_sub with
    ⟨c, hc_mem, hc_eq⟩
  have hc_Icc : c ∈ Icc a b := by
    have hdist : dist c t₀ < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hc_mem.1])]
      linarith [hc_mem.2, min_le_left (ε / 2) (η / 2)]
    exact Ioo_subset_Icc_self (hball hdist).2
  have ht_Icc : t₀ + h ∈ Icc a b := by
    have hdist : dist (t₀ + h) t₀ < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
      linarith [min_le_left (ε / 2) (η / 2)]
    exact Ioo_subset_Icc_self (hball hdist).2
  have hle_max : g (t₀ + h) ≤ g t₀ := hmax (t₀ + h) ht_Icc
  have hgc_nonpos : deriv g c ≤ 0 := by
    rw [hc_eq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  -- Wait: `c - t₀ ∈ (0, h)`, so `dist (c - t₀) 0 < η` as well!
  let δc : ℝ := c - t₀
  have hδc_pos : 0 < δc := sub_pos.mpr hc_mem.1
  have hδc_η : dist δc 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδc_pos]
    dsimp only [δc]
    linarith [hc_mem.2, min_le_right (ε / 2) (η / 2)]
  have hsl_c := hηball hδc_η hδc_pos
  rw [Real.dist_eq] at hsl_c
  have hslope_val : δc⁻¹ • (deriv g (t₀ + δc) - deriv g t₀) ≤ 0 := by
    have heq_c : t₀ + δc = c := by dsimp only [δc]; ring
    rw [heq_c, hd0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδc_pos.le) hgc_nonpos
  have habs_c := abs_lt.mp hsl_c
  linarith

/-- **Self-Contained Cone-Free Static (`J = 0`) Petrov Type-D Rigidity Theorem**:
On any compact conformal rectangle `D = [a₁, b₁] × [a₂, b₂]` (`a₁ < b₁`, `a₂ < b₂`)
inside an open neighborhood `U` where `a, logAbsEW` are `C²`, `a` and `logAbsEW` satisfy
homogeneous Neumann boundary conditions and the interior Gaussian-curvature + Weyl Gauss–Bonnet
balance on `(a₁, b₁) × (a₂, b₂)` (allowing `WL = Λ + (3/4)|∇ ln ρ|_{h₂}²` to blow up on `∂D`),
`Qr` is continuous on `D`, `C²` on `(a₁, b₁) × (a₂, b₂)`, `Qr = 1` on `∂D`
(matching `R_±^{rect}|_{∂D} = -1`), `0 < WL` and `0 ≤ EWr` on `(a₁, b₁) × (a₂, b₂)`,
and `Qr` satisfies the 2D static Petrov-ratio equation
`e^{-2a} Δ_μ Qr + ⟨b, ∇Qr⟩ = (Qr - 1) (2 EWr + (2 / 3) (9 Qr - 1) WL)` on `(a₁, b₁) × (a₂, b₂)`:
then `Qr p = 1` at every point `p ∈ [a₁, b₁] × [a₂, b₂]` (without any cone hypothesis,
without boundary finiteness of `WL`, and without citing Derdziński 1983). -/
theorem static_cone_free_typeD_on_rect
    (μ : ℝ) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {Qr a logAbsEW K WL EWr b₀ b₁d : OrbitPlane → ℝ}
    (hQr_cont : ContinuousOn Qr (orbitRect a₁ b₁ a₂ b₂))
    (hQr : ContDiffOn ℝ 2 Qr (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (ha : ContDiffOn ℝ 2 a U)
    (hlogE : ContDiffOn ℝ 2 logAbsEW U)
    (hWL_pos : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < WL p)
    (hEWr_nn : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 ≤ EWr p)
    (hQr_bnd : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → Qr p = 1)
    (hStaticPDE : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      Real.exp (-(2 * a p)) * conformalLaplacian μ Qr p +
        b₀ p * dxConformal Qr p + b₁d p * dyConformal Qr p =
      (Qr p - 1) * (2 * EWr p + (2 / 3) * (9 * Qr p - 1) * WL p))
    (hGauss : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      conformalLaplacian μ a p = -Real.exp (2 * a p) * K p)
    (hBianchiGB : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      K p * Real.exp (2 * a p) - (1 / 3) * conformalLaplacian μ logAbsEW p =
        (Qr p - 1) * Real.exp (2 * a p) * WL p)
    (hNxA : ∀ y ∈ Icc a₂ b₂, dxConformal a (a₁, y) = 0 ∧ dxConformal a (b₁, y) = 0)
    (hNyA : ∀ x ∈ Icc a₁ b₁, dyConformal a (x, a₂) = 0 ∧ dyConformal a (x, b₂) = 0)
    (hNxE : ∀ y ∈ Icc a₂ b₂, dxConformal logAbsEW (a₁, y) = 0 ∧ dxConformal logAbsEW (b₁, y) = 0)
    (hNyE : ∀ x ∈ Icc a₁ b₁, dyConformal logAbsEW (x, a₂) = 0 ∧ dyConformal logAbsEW (x, b₂) = 0) :
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, Qr p = 1 := by
  let D := orbitRect a₁ b₁ a₂ b₂
  let D_oo := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO_oo : IsOpen D_oo := isOpen_Ioo.prod isOpen_Ioo
  have hD_comp : IsCompact D := orbitRect_isCompact a₁ b₁ a₂ b₂
  have hD_ne : D.Nonempty := ⟨(a₁, a₂), ⟨⟨le_rfl, h₁.le⟩, ⟨le_rfl, h₂.le⟩⟩⟩
  -- Step 1: Global upper bound `Qr p ≤ 1` on `D` via interior maximum principle:
  rcases hD_comp.exists_isMaxOn hD_ne hQr_cont with ⟨pₘ, hpₘD, hpₘMax⟩
  have hQr_le_one : ∀ p ∈ D, Qr p ≤ 1 := by
    suffices hpm_le : Qr pₘ ≤ 1 from fun p hp => (hpₘMax hp).trans hpm_le
    by_cases hbnd : pₘ.1 = a₁ ∨ pₘ.1 = b₁ ∨ pₘ.2 = a₂ ∨ pₘ.2 = b₂
    · rw [hQr_bnd pₘ hpₘD hbnd]
    · push Not at hbnd
      have hpₘ_oo : pₘ ∈ D_oo :=
        ⟨⟨lt_of_le_of_ne hpₘD.1.1 (Ne.symm hbnd.1), lt_of_le_of_ne hpₘD.1.2 hbnd.2.1⟩,
         ⟨lt_of_le_of_ne hpₘD.2.1 (Ne.symm hbnd.2.2.1), lt_of_le_of_ne hpₘD.2.2 hbnd.2.2.2⟩⟩
      have hQrc : ContDiffAt ℝ 2 Qr pₘ := hQr.contDiffAt (hO_oo.mem_nhds hpₘ_oo)
      let gx : ℝ → ℝ := fun t => Qr (t, pₘ.2)
      let gy : ℝ → ℝ := fun t => Qr (pₘ.1, t)
      have hgx_c2 : ContDiffAt ℝ 2 gx pₘ.1 :=
        hQrc.comp pₘ.1 (contDiff_id.prodMk contDiff_const).contDiffAt
      have hgy_c2 : ContDiffAt ℝ 2 gy pₘ.2 :=
        hQrc.comp pₘ.2 (contDiff_const.prodMk contDiff_id).contDiffAt
      have hgx_max : ∀ t ∈ Icc a₁ b₁, gx t ≤ gx pₘ.1 :=
        fun t ht => hpₘMax (a := (t, pₘ.2)) ⟨ht, hpₘD.2⟩
      have hgy_max : ∀ t ∈ Icc a₂ b₂, gy t ≤ gy pₘ.2 :=
        fun t ht => hpₘMax (a := (pₘ.1, t)) ⟨hpₘD.1, ht⟩
      have hx_test := deriv_zero_and_second_deriv_nonpos_of_interior_max
        hpₘ_oo.1.1 hpₘ_oo.1.2 hgx_c2 hgx_max
      have hy_test := deriv_zero_and_second_deriv_nonpos_of_interior_max
        hpₘ_oo.2.1 hpₘ_oo.2.2 hgy_c2 hgy_max
      have hgx_d1_ev : deriv gx =ᶠ[𝓝 pₘ.1] fun t => dxConformal Qr (t, pₘ.2) := by
        have hopen_x : IsOpen {t : ℝ | (t, pₘ.2) ∈ D_oo} :=
          hO_oo.preimage (continuous_id.prodMk continuous_const)
        filter_upwards [hopen_x.mem_nhds hpₘ_oo] with t htU
        exact (hasDerivAt_slice_first
          ((hQr.contDiffAt (hO_oo.mem_nhds htU)).differentiableAt (by decide))).deriv
      have hgy_d1_ev : deriv gy =ᶠ[𝓝 pₘ.2] fun t => dyConformal Qr (pₘ.1, t) := by
        have hopen_y : IsOpen {t : ℝ | (pₘ.1, t) ∈ D_oo} :=
          hO_oo.preimage (continuous_const.prodMk continuous_id)
        filter_upwards [hopen_y.mem_nhds hpₘ_oo] with t htU
        exact (hasDerivAt_slice_second
          ((hQr.contDiffAt (hO_oo.mem_nhds htU)).differentiableAt (by decide))).deriv
      have hdx_zero : dxConformal Qr pₘ = 0 := by
        have h := hgx_d1_ev.self_of_nhds
        dsimp only at h
        rw [Prod.mk.eta] at h
        linarith [hx_test.1]
      have hdy_zero : dyConformal Qr pₘ = 0 := by
        have h := hgy_d1_ev.self_of_nhds
        dsimp only at h
        rw [Prod.mk.eta] at h
        linarith [hy_test.1]
      have hdxx_le : dxConformal (dxConformal Qr) pₘ ≤ 0 := by
        have hd2 := hgx_d1_ev.deriv_eq
        have hdx_diff : DifferentiableAt ℝ (dxConformal Qr) (pₘ.1, pₘ.2) := by
          rw [Prod.mk.eta]
          exact ((contDiffOn_dxConformal (k := 1) hO_oo hQr).contDiffAt
            (hO_oo.mem_nhds hpₘ_oo)).differentiableAt (by decide)
        have hsl := (hasDerivAt_slice_first hdx_diff).deriv
        rw [Prod.mk.eta] at hsl
        linarith [hx_test.2]
      have hdyy_le : dyConformal (dyConformal Qr) pₘ ≤ 0 := by
        have hd2 := hgy_d1_ev.deriv_eq
        have hdy_diff : DifferentiableAt ℝ (dyConformal Qr) (pₘ.1, pₘ.2) := by
          rw [Prod.mk.eta]
          exact ((contDiffOn_dyConformal (k := 1) hO_oo hQr).contDiffAt
            (hO_oo.mem_nhds hpₘ_oo)).differentiableAt (by decide)
        have hsl := (hasDerivAt_slice_second hdy_diff).deriv
        rw [Prod.mk.eta] at hsl
        linarith [hy_test.2]
      have hLap_le : conformalLaplacian μ Qr pₘ ≤ 0 := by
        unfold conformalLaplacian
        have h1 : μ⁻¹ ^ 2 * dxConformal (dxConformal Qr) pₘ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdxx_le
        linarith
      by_contra hgt1
      push Not at hgt1
      have hpde := hStaticPDE pₘ hpₘ_oo
      rw [hdx_zero, hdy_zero, mul_zero, mul_zero, add_zero, add_zero] at hpde
      have hLHS_le : Real.exp (-(2 * a pₘ)) * conformalLaplacian μ Qr pₘ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hLap_le
      have hWLm : 0 < WL pₘ := hWL_pos pₘ hpₘ_oo
      have hEWm : 0 ≤ EWr pₘ := hEWr_nn pₘ hpₘ_oo
      have h9 : 0 < (2 / 3 : ℝ) * (9 * Qr pₘ - 1) * WL pₘ := by
        have : 0 < 9 * Qr pₘ - 1 := by linarith
        positivity
      have hRHS_pos : 0 < (Qr pₘ - 1) * (2 * EWr pₘ + (2 / 3) * (9 * Qr pₘ - 1) * WL pₘ) :=
        mul_pos (sub_pos.mpr hgt1) (by linarith)
      linarith
  -- Step 2: Integrate `Δ_μ Υ` over `D = [a₁, b₁] × [a₂, b₂]`, where `Δ_μ Υ = (1 - Qr) e^{2a} W_L ≥ 0` on `D_oo`:
  let Υ : OrbitPlane → ℝ := fun p => a p + (1 / 3) * logAbsEW p
  have hΥ2 : ContDiffOn ℝ 2 Υ U := ha.add (contDiffOn_const.mul hlogE)
  have hdx_lin : ∀ p ∈ U, dxConformal Υ p = dxConformal a p + (1 / 3) * dxConformal logAbsEW p := by
    intro p hp
    have had : DifferentiableAt ℝ a p := (ha.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)
    have hed : DifferentiableAt ℝ logAbsEW p :=
      (hlogE.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)
    unfold dxConformal Υ
    rw [directional_add_real (directions 0) had ((differentiableAt_const (1 / 3 : ℝ)).fun_mul hed),
      directional_mul_real (directions 0) (differentiableAt_const (1 / 3 : ℝ)) hed,
      directional_const]
    ring
  have hdy_lin : ∀ p ∈ U, dyConformal Υ p = dyConformal a p + (1 / 3) * dyConformal logAbsEW p := by
    intro p hp
    have had : DifferentiableAt ℝ a p := (ha.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)
    have hed : DifferentiableAt ℝ logAbsEW p :=
      (hlogE.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)
    unfold dyConformal Υ
    rw [directional_add_real (directions 1) had ((differentiableAt_const (1 / 3 : ℝ)).fun_mul hed),
      directional_mul_real (directions 1) (differentiableAt_const (1 / 3 : ℝ)) hed,
      directional_const]
    ring
  have hLapΥ_cont : ContinuousOn (conformalLaplacian μ Υ) D := by
    unfold conformalLaplacian
    have hcx := (contDiffOn_dxConformal (k := 0) hO
      (contDiffOn_dxConformal (k := 1) hO hΥ2)).continuousOn.mono hSub
    have hcy := (contDiffOn_dyConformal (k := 0) hO
      (contDiffOn_dyConformal (k := 1) hO hΥ2)).continuousOn.mono hSub
    exact (continuousOn_const.mul hcx).add hcy
  have hLapΥ_eq_oo : ∀ p ∈ D_oo,
      conformalLaplacian μ Υ p = (1 - Qr p) * Real.exp (2 * a p) * WL p := by
    intro p hp
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpU : p ∈ U := hSub hpD
    have hdx_ev : dxConformal Υ =ᶠ[𝓝 p] fun q => dxConformal a q + (1 / 3) * dxConformal logAbsEW q := by
      filter_upwards [hO.mem_nhds hpU] with q hq using hdx_lin q hq
    have hdy_ev : dyConformal Υ =ᶠ[𝓝 p] fun q => dyConformal a q + (1 / 3) * dyConformal logAbsEW q := by
      filter_upwards [hO.mem_nhds hpU] with q hq using hdy_lin q hq
    have hdxa : DifferentiableAt ℝ (dxConformal a) p :=
      ((contDiffOn_dxConformal (k := 1) hO ha).contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    have hdxe : DifferentiableAt ℝ (dxConformal logAbsEW) p :=
      ((contDiffOn_dxConformal (k := 1) hO hlogE).contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    have hdya : DifferentiableAt ℝ (dyConformal a) p :=
      ((contDiffOn_dyConformal (k := 1) hO ha).contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    have hdye : DifferentiableAt ℝ (dyConformal logAbsEW) p :=
      ((contDiffOn_dyConformal (k := 1) hO hlogE).contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    unfold conformalLaplacian
    change μ⁻¹ ^ 2 * directional (directions 0) (dxConformal Υ) p +
      directional (directions 1) (dyConformal Υ) p = _
    rw [directional_congr (directions 0) hdx_ev,
      directional_congr (directions 1) hdy_ev,
      directional_add_real (directions 0) hdxa ((differentiableAt_const (1 / 3 : ℝ)).fun_mul hdxe),
      directional_mul_real (directions 0) (differentiableAt_const (1 / 3 : ℝ)) hdxe,
      directional_const,
      directional_add_real (directions 1) hdya ((differentiableAt_const (1 / 3 : ℝ)).fun_mul hdye),
      directional_mul_real (directions 1) (differentiableAt_const (1 / 3 : ℝ)) hdye,
      directional_const]
    have htor := torus_conformal_upsilon_laplacian
      (conformalLaplacian μ a p) (conformalLaplacian μ logAbsEW p)
      (Real.exp (2 * a p)) (K p) (Qr p) (WL p)
      (hGauss p hp) (hBianchiGB p hp)
    unfold conformalLaplacian at htor
    unfold dxConformal dyConformal at htor ⊢
    linarith
  have hInt0 := rect_conformalLaplacian_integral_eq_zero μ h₁.le h₂.le hO hSub hΥ2
    (fun y hy => by
      have ha₁ : (a₁, y) ∈ U := hSub ⟨⟨le_rfl, h₁.le⟩, hy⟩
      have hb₁ : (b₁, y) ∈ U := hSub ⟨⟨h₁.le, le_rfl⟩, hy⟩
      rw [hdx_lin (a₁, y) ha₁, hdx_lin (b₁, y) hb₁,
        (hNxA y hy).1, (hNxA y hy).2, (hNxE y hy).1, (hNxE y hy).2])
    (fun x hx => by
      have ha₂ : (x, a₂) ∈ U := hSub ⟨hx, ⟨le_rfl, h₂.le⟩⟩
      have hb₂ : (x, b₂) ∈ U := hSub ⟨hx, ⟨h₂.le, le_rfl⟩⟩
      rw [hdy_lin (x, a₂) ha₂, hdy_lin (x, b₂) hb₂,
        (hNyA x hx).1, (hNyA x hx).2, (hNyE x hx).1, (hNyE x hx).2])
  have hLapΥ_nn : ∀ p ∈ D, 0 ≤ conformalLaplacian μ Υ p :=
    continuousOn_orbitRect_nonneg_of_Ioo_nonneg h₁ h₂ hLapΥ_cont fun p hp => by
      rw [hLapΥ_eq_oo p hp]
      have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
      have h1 : 0 ≤ 1 - Qr p := sub_nonneg.mpr (hQr_le_one p hpD)
      have h2 : 0 < Real.exp (2 * a p) := Real.exp_pos _
      have h3 : 0 < WL p := hWL_pos p hp
      positivity
  have hLapΥ_zero := nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero
    h₁ h₂ hLapΥ_cont hLapΥ_nn hInt0
  have hQr_oo : ∀ p ∈ D_oo, Qr p = 1 := by
    intro p hp
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hz : (1 - Qr p) * Real.exp (2 * a p) * WL p = 0 := by
      rw [← hLapΥ_eq_oo p hp]
      exact hLapΥ_zero p hpD
    have hWL_ne : WL p ≠ 0 := (hWL_pos p hp).ne'
    have hexp_ne : Real.exp (2 * a p) ≠ 0 := (Real.exp_pos _).ne'
    have h1m : 1 - Qr p = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hWL_ne)).resolve_right hexp_ne)
    linarith
  exact continuousOn_orbitRect_eq_of_Ioo_eq h₁ h₂ hQr_cont continuousOn_const hQr_oo

/-! ### 3. Open-and-Closed Connected-Family Propagation Across All Spins (`s ∈ [0, 1]`) -/

/-- **All-Spin Connected-Component Petrov Type-D Propagation Theorem**:
Along any continuous 1-parameter family `s ∈ [0, 1]` of stationary axisymmetric `N = 2` fields
on a compact domain `K` (e.g. `D = [0, π]²`), suppose:
1. At `s = 0` (the static slice `{J = 0}`, established cone-free above), `zr 0 ≡ 0` and `zi 0 ≡ 0`;
2. Every Type-D member `s ∈ [0, 1]` (`zr s ≡ 0 ∧ zi s ≡ 0`) satisfies the strict Type-D drift bound
   `driftSq s p < 20 * WL s p` on `K` (established analytically with constant `18 < 20` across the
   entire Kerr–de Sitter cone in `kds_strictly_inside_magic_square_cone`);
3. Every member `s ∈ [0, 1]` lying inside the open Magic-Square cone (`zr s p < 1` and
   `coneLHS s p < 20 * Qr² * (Qr² + Qi²) * WL s p` on `K`) is Petrov Type D (`zr s ≡ 0 ∧ zi s ≡ 0`,
   established globally in `global_magic_square_typeD_exhaustion`), where at `zr = zi = 0`
   `coneLHS s p = driftSq s p`.
Then **every** member `s ∈ [0, 1]` is Petrov Type D (`zr s p = 0 ∧ zi s p = 0` for all `p ∈ K`). -/
theorem connected_family_all_spin_typeD_rigidity
    {K : Set OrbitPlane} (hK : IsCompact K)
    {zr zi coneLHS WL : ℝ → OrbitPlane → ℝ}
    (hzr_cont : ContinuousOn (fun sp : ℝ × OrbitPlane => zr sp.1 sp.2) (Icc 0 1 ×ˢ K))
    (hzi_cont : ContinuousOn (fun sp : ℝ × OrbitPlane => zi sp.1 sp.2) (Icc 0 1 ×ˢ K))
    (hLHS_cont : ContinuousOn (fun sp : ℝ × OrbitPlane => coneLHS sp.1 sp.2) (Icc 0 1 ×ˢ K))
    (hWL_cont : ContinuousOn (fun sp : ℝ × OrbitPlane => WL sp.1 sp.2) (Icc 0 1 ×ˢ K))
    (hBase : ∀ p ∈ K, zr 0 p = 0 ∧ zi 0 p = 0)
    (hTypeD_in_cone : ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ p ∈ K, zr s p = 0 ∧ zi s p = 0) →
      ∀ p ∈ K, coneLHS s p < 20 * WL s p)
    (hCone_imp_TypeD : ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ p ∈ K, zr s p < 1 ∧
        coneLHS s p < 20 * (petrovQr (zr s) (zi s) p) ^ 2 *
          ((petrovQr (zr s) (zi s) p) ^ 2 + (petrovQi (zr s) (zi s) p) ^ 2) * WL s p) →
      ∀ p ∈ K, zr s p = 0 ∧ zi s p = 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, zr s p = 0 ∧ zi s p = 0 := by
  let IsTypeD : ℝ → Prop := fun s => ∀ p ∈ K, zr s p = 0 ∧ zi s p = 0
  let B : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ¬ IsTypeD s}
  suffices hB_empty : B = ∅ by
    intro s hs
    by_contra hnot
    have hmem : s ∈ B := ⟨hs, hnot⟩
    rw [hB_empty] at hmem
    exact hmem
  by_contra hB_ne_empty
  rcases Set.nonempty_iff_ne_empty.mpr hB_ne_empty with ⟨s₁, hs₁⟩
  have hB_ne : B.Nonempty := ⟨s₁, hs₁⟩
  have hB_bdd : BddBelow B := ⟨0, fun s hs => hs.1.1⟩
  let sStar : ℝ := sInf B
  have hsStar_ge : 0 ≤ sStar := le_csInf hB_ne (fun s hs => hs.1.1)
  have hsStar_le : sStar ≤ 1 := (csInf_le hB_bdd hs₁).trans hs₁.1.2
  have hsStar_mem : sStar ∈ Icc (0 : ℝ) 1 := ⟨hsStar_ge, hsStar_le⟩
  -- Relative openness of `IsTypeD` in `[0, 1]` via sequential compactness of `K`:
  have hOpen : ∀ s₀ ∈ Icc (0 : ℝ) 1, IsTypeD s₀ →
      ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| < ε → IsTypeD s := by
    intro s₀ hs₀ hTD₀
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ s ∈ Icc (0 : ℝ) 1, |s - s₀| < 1 / ((n : ℝ) + 1) ∧ ¬ IsTypeD s :=
      fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
    choose sSeq hsSeq_Icc hsSeq_dist hsSeq_not using hseq
    have hsSeq_tendsto : Tendsto sSeq atTop (𝓝 s₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      refine (hsSeq_dist n).trans (lt_of_le_of_lt ?_ hN)
      have hn_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    -- For each `n`, `¬ IsTypeD (sSeq n)` implies `sSeq n` violates the Magic-Square cone at some `pSeq n ∈ K`:
    have hp_viol : ∀ n : ℕ, ∃ p ∈ K,
        ¬ (zr (sSeq n) p < 1 ∧
          coneLHS (sSeq n) p < 20 * (petrovQr (zr (sSeq n)) (zi (sSeq n)) p) ^ 2 *
            ((petrovQr (zr (sSeq n)) (zi (sSeq n)) p) ^ 2 +
             (petrovQi (zr (sSeq n)) (zi (sSeq n)) p) ^ 2) * WL (sSeq n) p) := by
      intro n
      by_contra hall_cone
      push Not at hall_cone
      exact hsSeq_not n (hCone_imp_TypeD (sSeq n) (hsSeq_Icc n) hall_cone)
    choose pSeq hpSeq_K hpSeq_viol using hp_viol
    rcases hK.tendsto_subseq hpSeq_K with ⟨p₀, hp₀K, φ, hφ_mono, hφ_tendsto⟩
    have hsp_tendsto : Tendsto (fun k => (sSeq (φ k), pSeq (φ k))) atTop (𝓝 (s₀, p₀)) :=
      (hsSeq_tendsto.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_tendsto
    have hsp_mem : ∀ k, (sSeq (φ k), pSeq (φ k)) ∈ Icc (0 : ℝ) 1 ×ˢ K :=
      fun k => ⟨hsSeq_Icc (φ k), hpSeq_K (φ k)⟩
    have hsp₀_mem : (s₀, p₀) ∈ Icc (0 : ℝ) 1 ×ˢ K := ⟨hs₀, hp₀K⟩
    have hzr_lim : Tendsto (fun k => zr (sSeq (φ k)) (pSeq (φ k))) atTop (𝓝 (zr s₀ p₀)) :=
      (hzr_cont (s₀, p₀) hsp₀_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsp_tendsto
          (Filter.Eventually.of_forall hsp_mem))
    have hzi_lim : Tendsto (fun k => zi (sSeq (φ k)) (pSeq (φ k))) atTop (𝓝 (zi s₀ p₀)) :=
      (hzi_cont (s₀, p₀) hsp₀_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsp_tendsto
          (Filter.Eventually.of_forall hsp_mem))
    have hLHS_lim : Tendsto (fun k => coneLHS (sSeq (φ k)) (pSeq (φ k))) atTop (𝓝 (coneLHS s₀ p₀)) :=
      (hLHS_cont (s₀, p₀) hsp₀_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsp_tendsto
          (Filter.Eventually.of_forall hsp_mem))
    have hWL_lim : Tendsto (fun k => WL (sSeq (φ k)) (pSeq (φ k))) atTop (𝓝 (WL s₀ p₀)) :=
      (hWL_cont (s₀, p₀) hsp₀_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsp_tendsto
          (Filter.Eventually.of_forall hsp_mem))
    rw [(hTD₀ p₀ hp₀K).1] at hzr_lim
    rw [(hTD₀ p₀ hp₀K).2] at hzi_lim
    have hDen_lim : Tendsto
        (fun k => (1 - zr (sSeq (φ k)) (pSeq (φ k))) ^ 2 + (zi (sSeq (φ k)) (pSeq (φ k))) ^ 2)
        atTop (𝓝 ((1 - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2)) :=
      ((tendsto_const_nhds.sub hzr_lim).pow 2).add (hzi_lim.pow 2)
    have hDen0 : ((1 - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hDen0] at hDen_lim
    have hQr_lim : Tendsto (fun k => petrovQr (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k)))
        atTop (𝓝 1) := by
      unfold petrovQr
      have h := Filter.Tendsto.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hzr_lim)
        hDen_lim one_ne_zero
      have h1 : ((1 : ℝ) - 0) / 1 = 1 := by norm_num
      rw [h1] at h
      exact h
    have hQi_lim : Tendsto (fun k => petrovQi (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k)))
        atTop (𝓝 0) := by
      unfold petrovQi
      have h := Filter.Tendsto.div hzi_lim hDen_lim one_ne_zero
      have h0 : (0 : ℝ) / 1 = 0 := by norm_num
      rw [h0] at h
      exact h
    have hRHS_lim : Tendsto
        (fun k => 20 * (petrovQr (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k))) ^ 2 *
          ((petrovQr (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k))) ^ 2 +
           (petrovQi (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k))) ^ 2) *
          WL (sSeq (φ k)) (pSeq (φ k)))
        atTop (𝓝 (20 * WL s₀ p₀)) := by
      have h := (((tendsto_const_nhds (x := (20 : ℝ))).mul (hQr_lim.pow 2)).mul
        ((hQr_lim.pow 2).add (hQi_lim.pow 2))).mul hWL_lim
      simpa using h
    have hzr_ev : ∀ᶠ k in atTop, zr (sSeq (φ k)) (pSeq (φ k)) < 1 :=
      hzr_lim.eventually (gt_mem_nhds zero_lt_one)
    have hGap_pos : coneLHS s₀ p₀ < 20 * WL s₀ p₀ := hTypeD_in_cone s₀ hs₀ hTD₀ p₀ hp₀K
    have hDiff_lim : Tendsto
        (fun k => 20 * (petrovQr (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k))) ^ 2 *
            ((petrovQr (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k))) ^ 2 +
             (petrovQi (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k))) ^ 2) *
            WL (sSeq (φ k)) (pSeq (φ k)) -
          coneLHS (sSeq (φ k)) (pSeq (φ k)))
        atTop (𝓝 (20 * WL s₀ p₀ - coneLHS s₀ p₀)) :=
      hRHS_lim.sub hLHS_lim
    have hCone_ev : ∀ᶠ k in atTop,
        coneLHS (sSeq (φ k)) (pSeq (φ k)) <
          20 * (petrovQr (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k))) ^ 2 *
            ((petrovQr (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k))) ^ 2 +
             (petrovQi (zr (sSeq (φ k))) (zi (sSeq (φ k))) (pSeq (φ k))) ^ 2) *
            WL (sSeq (φ k)) (pSeq (φ k)) := by
      filter_upwards [hDiff_lim.eventually (lt_mem_nhds (sub_pos.mpr hGap_pos))] with k hk
      linarith
    rcases (hzr_ev.and hCone_ev).exists with ⟨k, hk1, hk2⟩
    exact hpSeq_viol (φ k) ⟨hk1, hk2⟩
  -- `sStar` cannot satisfy `IsTypeD sStar` (else `[sStar, sStar + ε)` contains a member of `B`):
  have hnot_sStar : ¬ IsTypeD sStar := by
    intro hTD_star
    rcases hOpen sStar hsStar_mem hTD_star with ⟨ε, hε, hball⟩
    rcases Real.lt_sInf_add_pos hB_ne hε with ⟨b, hbB, hb_lt⟩
    have hb_ge : sStar ≤ b := csInf_le hB_bdd hbB
    have hb_abs : |b - sStar| < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr hb_ge)]
      linarith
    exact hbB.2 (hball b hbB.1 hb_abs)
  -- Since `IsTypeD 0` holds, `0 < sStar`:
  have hsStar_pos : 0 < sStar := by
    rcases eq_or_lt_of_le hsStar_ge with h0 | hpos
    · exfalso; apply hnot_sStar; rw [← h0]; exact hBase
    · exact hpos
  -- Relative closedness of `IsTypeD` from the left `a_n = max 0 (sStar - 1/(n+1)) → sStar` forces `IsTypeD sStar`:
  have hTD_star : IsTypeD sStar := by
    intro p hpK
    let aSeq : ℕ → ℝ := fun n => max 0 (sStar - 1 / ((n : ℝ) + 1))
    have ha_Icc : ∀ n, aSeq n ∈ Icc (0 : ℝ) 1 := by
      intro n
      refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have ha_lt : ∀ n, aSeq n < sStar := by
      intro n
      refine max_lt hsStar_pos ?_
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have ha_TD : ∀ n, IsTypeD (aSeq n) := by
      intro n
      by_contra hnot_a
      have hmemB : aSeq n ∈ B := ⟨ha_Icc n, hnot_a⟩
      exact not_lt_of_ge (csInf_le hB_bdd hmemB) (ha_lt n)
    have ha_tendsto : Tendsto aSeq atTop (𝓝 sStar) := by
      have hsub : Tendsto (fun n : ℕ => sStar - 1 / ((n : ℝ) + 1)) atTop (𝓝 (sStar - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hsub
      simpa [aSeq, max_eq_right hsStar_pos.le] using
        (tendsto_const_nhds (x := (0 : ℝ))).max hsub
    have hap_tendsto : Tendsto (fun n => (aSeq n, p)) atTop (𝓝 (sStar, p)) :=
      ha_tendsto.prodMk_nhds tendsto_const_nhds
    have hap_mem : ∀ n, (aSeq n, p) ∈ Icc (0 : ℝ) 1 ×ˢ K := fun n => ⟨ha_Icc n, hpK⟩
    have hzr_a : Tendsto (fun n => zr (aSeq n) p) atTop (𝓝 (zr sStar p)) :=
      (hzr_cont (sStar, p) ⟨hsStar_mem, hpK⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hap_tendsto
          (Filter.Eventually.of_forall hap_mem))
    have hzi_a : Tendsto (fun n => zi (aSeq n) p) atTop (𝓝 (zi sStar p)) :=
      (hzi_cont (sStar, p) ⟨hsStar_mem, hpK⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hap_tendsto
          (Filter.Eventually.of_forall hap_mem))
    have hzr_zero_seq : (fun n => zr (aSeq n) p) = fun _ => (0 : ℝ) :=
      funext fun n => (ha_TD n p hpK).1
    have hzi_zero_seq : (fun n => zi (aSeq n) p) = fun _ => (0 : ℝ) :=
      funext fun n => (ha_TD n p hpK).2
    rw [hzr_zero_seq] at hzr_a
    rw [hzi_zero_seq] at hzi_a
    exact ⟨tendsto_nhds_unique hzr_a tendsto_const_nhds,
           tendsto_nhds_unique hzi_a tendsto_const_nhds⟩
  exact hnot_sStar hTD_star

end TruthMines.Results.KerrDeSitterUniqueness
end