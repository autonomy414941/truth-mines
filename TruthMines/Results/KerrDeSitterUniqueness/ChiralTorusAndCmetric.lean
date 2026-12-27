module

public import TruthMines.Results.KerrDeSitterUniqueness.IntegralDivergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Golden Master `j_z`-Free Chiral Torus Identity, Petrov Type-D `Υ` Constancy, and `β = 0` C-Metric Exclusion

Formalizes the three global `N = 2` Petrov Type-D classification pillars on the
conformal rectangle `D = [0, π]²`:

1. **Golden Master `j_z`-Free Chiral Sum Identity**:
   Combining the holomorphic derivative `(e₁ - i e₂) ln(-R₊)` of the positive-chirality
   Weyl ratio with `(e₁ - i e₂) ln(-conj R₋)` cancels the rotating frame-dragging spin
   connection `± i j_z` identically, yielding for `H = ln(R₊ conj R₋) + 4 Υ`:
   `(e₁ - i e₂) H = ((1 - Q_ℂ) / 2) V_z + ((1 - conj Q_ℂ) / 2) conj(V_b)`,
   which vanishes identically at Petrov Type D (`Q_ℂ = 1`).
2. **Global Neumann Constancy of `Υ = a + (1 / 3) ln|E_W|` on `[0, π]²`**:
   Whenever `Q_r ≡ 1` (Petrov Type D), `torus_conformal_upsilon_laplacian` implies
   `Δ_μ Υ = 0`, and `ℤ₂ × ℤ₂` Neumann symmetry on `∂([0, π]²)` forces `Υ ≡ const`
   (`|E_W| = c₀ e^{-3a}` globally across `[0, π]²`).
3. **1D Exact Energy-Flux Exclusion of Acceleration (`β = 0`, No C-Metric Conical Deficit)**:
   For any Type-D polar separation profile `Q ∈ C²([0, π])` solving `-Q''(y) = K₂(y) Q(y)`
   with `K₂'(y) = 6 k₀ β Q(y)` (`k₀ > 0`), `Q(0) = Q(π) = 0`, `Q > 0` on `(0, π)`, and
   equal North–South axis slopes `(Q'(0))² = (Q'(π))²` (`2π`-periodic smooth polar axes),
   the exact derivative `d/dy [(Q')² + K₂ Q²] = 6 k₀ β Q³` integrates to
   `6 k₀ β ∫₀^π Q(y)³ dy = Q'(π)² - Q'(0)² = 0`, forcing `β = 0`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-! ### 1. Golden Master `j_z`-Free Chiral Sum Identity -/

/-- Exact cancellation of the rotating frame-dragging spin connection `± i j_z`
when adding the `(e₁ - i e₂)` chiral logarithmic equations
`dbarLogRplus = -2 * dbarUpsilon + I * jz + ((1 - Qc) / 2) * Vz` and
`dbarLogConjRminus = -2 * dbarUpsilon - I * jz + ((1 - star Qc) / 2) * star Vb`
for `H = ln(R₊ * conj R₋) + 4 Υ`. -/
theorem golden_master_chiral_sum_cancels_spin_connection
    (dbarLogRplus dbarLogConjRminus dbarUpsilon jz Qc Vz Vb : ℂ)
    (hPlus : dbarLogRplus = -2 * dbarUpsilon + Complex.I * jz + ((1 - Qc) / 2) * Vz)
    (hMinus : dbarLogConjRminus =
      -2 * dbarUpsilon - Complex.I * jz + ((1 - starRingEnd ℂ Qc) / 2) * starRingEnd ℂ Vb) :
    dbarLogRplus + dbarLogConjRminus + 4 * dbarUpsilon =
      ((1 - Qc) / 2) * Vz + ((1 - starRingEnd ℂ Qc) / 2) * starRingEnd ℂ Vb := by
  rw [hPlus, hMinus]
  ring

/-- At Petrov Type D (`Q_ℂ = 1`), the `± i j_z`-free Golden Master chiral sum
`H = ln(R₊ * conj R₋) + 4 Υ` is strictly holomorphic (`(e₁ - i e₂) H = 0`). -/
theorem golden_master_chiral_sum_holomorphic_of_typeD
    (dbarLogRplus dbarLogConjRminus dbarUpsilon jz Qc Vz Vb : ℂ)
    (hPlus : dbarLogRplus = -2 * dbarUpsilon + Complex.I * jz + ((1 - Qc) / 2) * Vz)
    (hMinus : dbarLogConjRminus =
      -2 * dbarUpsilon - Complex.I * jz + ((1 - starRingEnd ℂ Qc) / 2) * starRingEnd ℂ Vb)
    (hTypeD : Qc = 1) :
    dbarLogRplus + dbarLogConjRminus + 4 * dbarUpsilon = 0 := by
  rw [golden_master_chiral_sum_cancels_spin_connection
    dbarLogRplus dbarLogConjRminus dbarUpsilon jz Qc Vz Vb hPlus hMinus,
    hTypeD, map_one]
  ring

/-- If `R₊ * R₋ = 1` (Petrov Type D) and `Im(R₊ * conj R₋) = 0` with `0 < Re(R₊ * conj R₋)`
(from constancy of `Im H` with boundary value `R_±|_{∂D} = -1`, so `R₊ * conj R₋ ∈ ℝ_{>0}`),
then `R₊` and `R₋` are both strictly real (`R₊.im = 0 ∧ R₋.im = 0`) and reciprocals (`R₋ = R₊⁻¹`). -/
theorem chiral_ratios_real_reciprocal_of_typeD
    {Rplus Rminus : ℂ}
    (hProd : Rplus * Rminus = 1)
    (hConjIm : (Rplus * starRingEnd ℂ Rminus).im = 0)
    (hConjRePos : 0 < (Rplus * starRingEnd ℂ Rminus).re) :
    Rplus.im = 0 ∧ Rminus.im = 0 ∧ Rminus = Rplus⁻¹ := by
  have hRp_ne : Rplus ≠ 0 := left_ne_zero_of_mul_eq_one hProd
  have hRm_eq : Rminus = Rplus⁻¹ := eq_inv_of_mul_eq_one_right hProd
  rw [hRm_eq] at hConjIm hConjRePos
  have hNormPos : 0 < Complex.normSq Rplus := Complex.normSq_pos.mpr hRp_ne
  have hInv : starRingEnd ℂ (Rplus⁻¹) = Rplus / (Complex.normSq Rplus : ℂ) := by
    rw [map_inv₀, Complex.inv_def]
    simp [div_eq_mul_inv]
  have hSq : Rplus * starRingEnd ℂ (Rplus⁻¹) = (Rplus ^ 2) / (Complex.normSq Rplus : ℂ) := by
    rw [hInv]
    ring
  rw [hSq] at hConjIm hConjRePos
  have hRe : ((Rplus ^ 2) / (Complex.normSq Rplus : ℂ)).re =
      (Rplus.re ^ 2 - Rplus.im ^ 2) / Complex.normSq Rplus := by
    rw [sq, Complex.div_ofReal_re, Complex.mul_re]
    ring
  have hIm : ((Rplus ^ 2) / (Complex.normSq Rplus : ℂ)).im =
      (2 * Rplus.re * Rplus.im) / Complex.normSq Rplus := by
    rw [sq, Complex.div_ofReal_im, Complex.mul_im]
    ring
  rw [hRe] at hConjRePos
  rw [hIm] at hConjIm
  have hNumPos : 0 < Rplus.re ^ 2 - Rplus.im ^ 2 :=
    (div_pos_iff_of_pos_right hNormPos).mp hConjRePos
  have hNumZero : 2 * Rplus.re * Rplus.im = 0 :=
    (div_eq_zero_iff.mp hConjIm).resolve_right hNormPos.ne'
  have hReNe : Rplus.re ≠ 0 := by
    intro h0
    rw [h0] at hNumPos
    nlinarith [sq_nonneg Rplus.im]
  have hRpIm : Rplus.im = 0 := by
    have h2 : 2 * Rplus.re ≠ 0 := mul_ne_zero two_ne_zero hReNe
    exact (mul_eq_zero.mp hNumZero).resolve_left h2
  have hRmIm : Rminus.im = 0 := by
    rw [hRm_eq, Complex.inv_im, hRpIm, neg_zero, zero_div]
  exact ⟨hRpIm, hRmIm, hRm_eq⟩

/-! ### 2. Global Constancy of the Torus Invariant `Υ = a + (1 / 3) ln|E_W|` on `[0, π]²` -/

/-- On any `N = 2` conformal rectangle `orbitRect a₁ b₁ a₂ b₂` (`a₁ < b₁`, `a₂ < b₂`,
e.g. `[0, π]²`) where `a` and `logAbsEW = ln|E_W|` are `C²` with `ℤ₂ × ℤ₂` homogeneous
Neumann boundary conditions and satisfy the Gaussian-curvature + Weyl Gauss–Bonnet balance,
Petrov Type D (`Qr ≡ 1`) forces `Υ = a + (1 / 3) ln|E_W|` to have vanishing gradient
and be globally constant across the entire closed rectangle. -/
theorem upsilon_const_on_rect_of_typeD
    {μ a₁ b₁ a₂ b₂ : ℝ} (hμ : 0 < μ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {a logAbsEW K Qr WL : OrbitPlane → ℝ}
    (ha : ContDiffOn ℝ 2 a U) (hlogE : ContDiffOn ℝ 2 logAbsEW U)
    (hGauss : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      conformalLaplacian μ a p = -Real.exp (2 * a p) * K p)
    (hBianchiGB : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      K p * Real.exp (2 * a p) - (1 / 3) * conformalLaplacian μ logAbsEW p =
        (Qr p - 1) * Real.exp (2 * a p) * WL p)
    (hNxA : ∀ y ∈ Icc a₂ b₂, dxConformal a (a₁, y) = 0 ∧ dxConformal a (b₁, y) = 0)
    (hNyA : ∀ x ∈ Icc a₁ b₁, dyConformal a (x, a₂) = 0 ∧ dyConformal a (x, b₂) = 0)
    (hNxE : ∀ y ∈ Icc a₂ b₂, dxConformal logAbsEW (a₁, y) = 0 ∧ dxConformal logAbsEW (b₁, y) = 0)
    (hNyE : ∀ x ∈ Icc a₁ b₁, dyConformal logAbsEW (x, a₂) = 0 ∧ dyConformal logAbsEW (x, b₂) = 0)
    (hTypeD : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Qr p = 1) :
    let Υ : OrbitPlane → ℝ := fun p => a p + (1 / 3) * logAbsEW p
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, dxConformal Υ p = 0 ∧ dyConformal Υ p = 0) ∧
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, ∀ q ∈ orbitRect a₁ b₁ a₂ b₂, Υ p = Υ q) := by
  dsimp only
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
  have hLapΥ_cont : ContinuousOn (conformalLaplacian μ Υ) (orbitRect a₁ b₁ a₂ b₂) := by
    unfold conformalLaplacian
    have hcx := (contDiffOn_dxConformal (k := 0) hO
      (contDiffOn_dxConformal (k := 1) hO hΥ2)).continuousOn.mono hSub
    have hcy := (contDiffOn_dyConformal (k := 0) hO
      (contDiffOn_dyConformal (k := 1) hO hΥ2)).continuousOn.mono hSub
    exact (continuousOn_const.mul hcx).add hcy
  have hLapΥ_ioo : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalLaplacian μ Υ p = 0 := by
    intro p hp
    have hpD : p ∈ orbitRect a₁ b₁ a₂ b₂ :=
      ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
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
      directional (directions 1) (dyConformal Υ) p = 0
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
    rw [hTypeD p hp] at htor
    unfold conformalLaplacian at htor
    unfold dxConformal dyConformal at htor ⊢
    linarith
  have hLapΥ : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, conformalLaplacian μ Υ p = 0 :=
    continuousOn_orbitRect_eq_of_Ioo_eq h₁ h₂ hLapΥ_cont continuousOn_const hLapΥ_ioo
  refine rect_neumann_harmonic_const hμ h₁ h₂ hO hSub hΥ2 hLapΥ (fun y hy => ?_) (fun x hx => ?_)
  · have ha₁ : (a₁, y) ∈ U := hSub ⟨⟨le_rfl, h₁.le⟩, hy⟩
    have hb₁ : (b₁, y) ∈ U := hSub ⟨⟨h₁.le, le_rfl⟩, hy⟩
    rw [hdx_lin (a₁, y) ha₁, hdx_lin (b₁, y) hb₁,
      (hNxA y hy).1, (hNxA y hy).2, (hNxE y hy).1, (hNxE y hy).2]
    simp
  · have ha₂ : (x, a₂) ∈ U := hSub ⟨hx, ⟨le_rfl, h₂.le⟩⟩
    have hb₂ : (x, b₂) ∈ U := hSub ⟨hx, ⟨h₂.le, le_rfl⟩⟩
    rw [hdy_lin (x, a₂) ha₂, hdy_lin (x, b₂) hb₂,
      (hNyA x hx).1, (hNyA x hx).2, (hNyE x hx).1, (hNyE x hx).2]
    simp

/-! ### 3. Global 1D Exclusion of Acceleration (`β = 0`, No Plebański–Demiański C-Metric Conical Defect) -/

/-- Exact 1D energy-flux exclusion of the Plebański–Demiański C-metric acceleration parameter `β`:
For any polar separation profile `Q : ℝ → ℝ` and curvature coefficient `K₂ : ℝ → ℝ` on `[a, b]`
(`a < b`, e.g. `[0, π]`) satisfying `-Q''(y) = K₂(y) Q(y)` and `K₂'(y) = 6 k₀ β Q(y)` (`0 < k₀`),
with polar-axis vanishing `Q(a) = Q(b) = 0`, interior positivity `0 < Q(y)` on `(a, b)`, and
equal North–South axis conical slopes `(Q'(a))² = (Q'(b))²` (`2π`-periodic smooth polar axes),
the acceleration parameter vanishes (`β = 0`). -/
theorem cmetric_acceleration_eq_zero_of_equal_axis_slopes
    {a b k₀ β : ℝ} (hab : a < b) (hk₀ : 0 < k₀)
    {Q K₂ : ℝ → ℝ}
    (hQ_cont : ContinuousOn Q (Icc a b))
    (hQ_diff : ∀ y ∈ Icc a b, HasDerivAt Q (deriv Q y) y)
    (hQ'_diff : ∀ y ∈ Icc a b, HasDerivAt (deriv Q) (deriv (deriv Q) y) y)
    (hK_diff : ∀ y ∈ Icc a b, HasDerivAt K₂ (6 * k₀ * β * Q y) y)
    (hODE : ∀ y ∈ Icc a b, deriv (deriv Q) y = -(K₂ y * Q y))
    (hQa : Q a = 0) (hQb : Q b = 0)
    (hQpos : ∀ y ∈ Ioo a b, 0 < Q y)
    (hSlopes : (deriv Q a) ^ 2 = (deriv Q b) ^ 2) :
    β = 0 := by
  let E : ℝ → ℝ := fun y => (deriv Q y) ^ 2 + K₂ y * (Q y) ^ 2
  have hE_deriv : ∀ y ∈ uIcc a b, HasDerivAt E (6 * k₀ * β * (Q y) ^ 3) y := by
    intro y hy
    rw [uIcc_of_le hab.le] at hy
    have hdQ := hQ_diff y hy
    have hdQ' := hQ'_diff y hy
    have hdK := hK_diff y hy
    have hdQ2 : HasDerivAt (fun t => (Q t) ^ 2) (2 * Q y * deriv Q y) y := by
      simpa only [sq] using (by convert hdQ.mul hdQ using 1; ring :
        HasDerivAt (fun t => Q t * Q t) (2 * Q y * deriv Q y) y)
    have hdQp2 : HasDerivAt (fun t => (deriv Q t) ^ 2) (2 * deriv Q y * deriv (deriv Q) y) y := by
      simpa only [sq] using (by convert hdQ'.mul hdQ' using 1; ring :
        HasDerivAt (fun t => deriv Q t * deriv Q t) (2 * deriv Q y * deriv (deriv Q) y) y)
    have hdKQ2 : HasDerivAt (fun t => K₂ t * (Q t) ^ 2)
        ((6 * k₀ * β * Q y) * (Q y) ^ 2 + K₂ y * (2 * Q y * deriv Q y)) y :=
      hdK.mul hdQ2
    have hsum := hdQp2.add hdKQ2
    convert hsum using 1
    rw [hODE y hy]
    ring
  have hQ3_cont : ContinuousOn (fun y => 6 * k₀ * β * (Q y) ^ 3) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact continuousOn_const.mul (hQ_cont.pow 3)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hE_deriv hQ3_cont.intervalIntegrable
  have hEb_sub_Ea : E b - E a = 0 := by
    dsimp only [E]
    rw [hQa, hQb, hSlopes]
    ring
  rw [hEb_sub_Ea, intervalIntegral.integral_const_mul] at hftc
  -- Prove strict positivity of `∫ y in a..b, (Q y) ^ 3`:
  have hIntPos : 0 < ∫ y in a..b, (Q y) ^ 3 := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    have hQ_nn : ∀ y ∈ Icc a b, 0 ≤ Q y := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hya
      · simp [hQa]
      · rcases eq_or_lt_of_le hy.2 with rfl | hyb
        · simp [hQb]
        · exact (hQpos y ⟨hya, hyb⟩).le
    have hQ3_nn : ∀ y ∈ Icc a b, 0 ≤ (Q y) ^ 3 := fun y hy => pow_nonneg (hQ_nn y hy) 3
    have hQ3_c : ContinuousOn (fun y => (Q y) ^ 3) (Icc a b) := hQ_cont.pow 3
    have hQ3_int : IntegrableOn (fun y => (Q y) ^ 3) (Icc a b) volume :=
      hQ3_c.integrableOn_compact isCompact_Icc
    by_contra hnot_pos
    push Not at hnot_pos
    have hInt_nn : 0 ≤ ∫ y in Icc a b, (Q y) ^ 3 :=
      setIntegral_nonneg measurableSet_Icc hQ3_nn
    have hInt_zero : (∫ y in Icc a b, (Q y) ^ 3) = 0 := le_antisymm hnot_pos hInt_nn
    let mid : ℝ := (a + b) / 2
    have hmid_oo : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hmid_cc : mid ∈ Icc a b := Ioo_subset_Icc_self hmid_oo
    have hmid_pos : 0 < (Q mid) ^ 3 := pow_pos (hQpos mid hmid_oo) 3
    rcases Metric.continuousWithinAt_iff.mp (hQ3_c mid hmid_cc) ((Q mid) ^ 3 / 2)
      (half_pos hmid_pos) with ⟨ε, hε, hball⟩
    let δ : ℝ := min ((b - a) / 4) (ε / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    let W : Set ℝ := Ioo (mid - δ) (mid + δ)
    have hWsub : W ⊆ Icc a b := by
      intro y hy
      have hy1 : mid - δ < y := hy.1
      have hy2 : y < mid + δ := hy.2
      have hmid_eq : mid = (a + b) / 2 := rfl
      have hδ_le : δ ≤ (b - a) / 4 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    have hWne : W.Nonempty := ⟨mid, ⟨by linarith, by linarith⟩⟩
    have hWmeas : 0 < volume W := isOpen_Ioo.measure_pos volume hWne
    have hae : (fun y => (Q y) ^ 3) =ᵐ[volume.restrict (Icc a b)] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hQ3_int).mp hInt_zero
      exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hQ3_nn)
    have haeW : ∀ᵐ y ∂volume, y ∈ W → (Q y) ^ 3 = 0 := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with y hy hyW
      exact hy (hWsub hyW)
    have hex : ∃ y ∈ W, (Q y) ^ 3 = 0 := by
      by_contra hall
      push Not at hall
      have hsub : W ⊆ {y | ¬(y ∈ W → (Q y) ^ 3 = 0)} := fun y hyW himp => hall y hyW (himp hyW)
      exact hWmeas.ne' (measure_mono_null hsub (ae_iff.mp haeW))
    rcases hex with ⟨y, hyW, hy0⟩
    have hydist : dist y mid < ε := by
      have hy1 : mid - δ < y := hyW.1
      have hy2 : y < mid + δ := hyW.2
      have hδ_le : δ ≤ ε / 2 := min_le_right _ _
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hb_est := hball (hWsub hyW) hydist
    rw [Real.dist_eq, hy0, zero_sub, abs_neg, abs_of_pos hmid_pos] at hb_est
    linarith
  have hprod0 : 6 * k₀ * β = 0 := (mul_eq_zero.mp hftc).resolve_right hIntPos.ne'
  have h6k : 6 * k₀ ≠ 0 := by positivity
  exact (mul_eq_zero.mp hprod0).resolve_left h6k

end TruthMines.Results.KerrDeSitterUniqueness
end