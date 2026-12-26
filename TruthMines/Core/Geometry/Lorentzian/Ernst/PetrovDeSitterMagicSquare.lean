module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.MazurDeSitter
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Petrov Type-D Horizon-Pole Reality, Routhian Geodesic Convexity, and the Nonlinear Magic-Square Divergence Identity (`Λ > 0`)

Formalizes four algebraic and differential pillars of stationary axisymmetric
`Ric(g) = Λ g` (`Λ > 0`) Kerr–de Sitter / Kerr–Nariai uniqueness on top of
`TruthMines.Core.Geometry.Lorentzian.Ernst`:

1. **Horizon-Pole Cube-Root Reality (`Piece 1` Type-D Separation)**:
   At the North and South poles of a Killing horizon with Weyl pole invariants
   `α = 4π / A - Λ / 3` and `β = 32π² J / A²`, the separated cube-root values
   `Φ₊, Φ₋ : ℂ` (`S = Φ₊ + Φ₋ = α P²`, `D₀ = Φ₋ - Φ₊ = i β P²`, `P = Φ₊ Φ₋ ≠ 0`)
   satisfy `P³ = 4 / (α² + β²) ∈ ℝ_{>0}`; on the real cube-root branch `P ∈ ℝ`,
   `Φ₋ = conj Φ₊` and any horizon Killing-twistor velocity `c_hor` satisfying
   `D₀ = -i c_hor (A / 2π)` is strictly real (`c_hor.im = 0`).
2. **Routhian `ℝ_σ × ℍ²` Geodesic Convexity**:
   Along any `C²` geodesic `s ↦ (σ(s), X(s), Y(s))` of `ℝ × ℍ²` (`σ'' = 0`,
   `X'' = (X'² - Y'²) / X`, `Y'' = 2 X' Y' / X`, `X > 0`), the cosmological
   Routhian potential `F(s) = exp(σ(s)) / X(s)` satisfies the exact identity
   `F''(s) = (exp(σ(s)) / X(s)) * ((σ'(s) - X'(s) / X(s))² + (Y'(s) / X(s))²) ≥ 0`.
3. **Exact Pointwise Nonlinear Magic-Square Divergence Identity (`Piece 2`)**:
   In terms of realFréchet `weightedDivergence` and `directional` on any open
   orbit domain `U`, the Petrov-ratio defect `Z = z_r + i z_i = 1 - 1 / Q_ℂ`
   and flux `magicSquareFlux` satisfy an exact zero-residual divergence identity
   canceling phase drift `g_t` into completed squares, yielding unconditional
   pointwise nonnegativity and vanishing inside the `20 Q_r² |Q_ℂ|² W_L` cone.
4. **Kerr–de Sitter & Kerr–Nariai Vieta Positive-Cone Bounds**:
   Across the entire subextremal Kerr–de Sitter (`0 ≤ r_m ≤ r_p < r_c`) and
   confluent Kerr–Nariai (`0 ≤ r_m ≤ r_p = r_c`) Vieta parameter cone (`0 < l`),
   both `a² < r_p²` and `a² < M * r` (`r ≥ r_p`) hold strictly everywhere.
-/

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

open Complex Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section

/-! ### 1. Horizon-Pole Cube-Root Reality (`Piece 1` Type-D Separation) -/

/-- Exact cube identity `P³ = 4 / (α² + β²)` for the North–South horizon-pole
product `P = Φ₊ * Φ₋` of `Φ_W = E_W^{-1/3}` from Gauss–Bonnet (`S = α P²`) and
Komar twist jump (`D₀ = i β P²`). -/
public theorem horizon_pole_cube_eq
    {Φp Φm : ℂ} {α β : ℝ}
    (hP : Φp * Φm ≠ 0) (hαβ : α ^ 2 + β ^ 2 ≠ 0)
    (hS : Φp + Φm = (α : ℂ) * (Φp * Φm) ^ 2)
    (hD : Φm - Φp = Complex.I * (β : ℂ) * (Φp * Φm) ^ 2) :
    (Φp * Φm) ^ 3 = ((4 / (α ^ 2 + β ^ 2) : ℝ) : ℂ) := by
  let P : ℂ := Φp * Φm
  have h4P : (Φp + Φm) ^ 2 - (Φm - Φp) ^ 2 = 4 * P := by
    dsimp only [P]; ring
  rw [hS, hD] at h4P
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hfactor : ((α : ℂ) * P ^ 2) ^ 2 - (Complex.I * (β : ℂ) * P ^ 2) ^ 2 =
      (((α ^ 2 + β ^ 2 : ℝ) : ℂ) * P ^ 3) * P := by
    push_cast
    calc
      ((α : ℂ) * P ^ 2) ^ 2 - (Complex.I * (β : ℂ) * P ^ 2) ^ 2
        = ((α : ℂ) ^ 2 - Complex.I ^ 2 * (β : ℂ) ^ 2) * P ^ 4 := by ring
      _ = (((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * P ^ 3) * P := by rw [hI2]; ring
  rw [hfactor] at h4P
  have hcancel : ((α ^ 2 + β ^ 2 : ℝ) : ℂ) * P ^ 3 = 4 :=
    mul_right_cancel₀ hP h4P
  have hαβC : ((α ^ 2 + β ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hαβ
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  exact eq_div_of_mul_eq hαβC (by simpa [mul_comm] using hcancel)

/-- On the real cube-root branch `Φ₊ * Φ₋ = (p : ℂ)` (`p : ℝ`), the North and
South horizon-pole values are complex conjugates (`Φ₋ = starRingEnd ℂ Φ₊`) and
the horizon Killing-twistor combination `c_hor` (`D₀ = -i c_hor κ_A`, `κ_A ≠ 0`)
is strictly real (`c_hor.im = 0`). -/
public theorem horizon_pole_conjugate_and_real_velocity
    {Φp Φm cHor : ℂ} {α β p κA : ℝ}
    (hp : Φp * Φm = (p : ℂ)) (hκ : κA ≠ 0)
    (hS : Φp + Φm = (α : ℂ) * (Φp * Φm) ^ 2)
    (hD : Φm - Φp = Complex.I * (β : ℂ) * (Φp * Φm) ^ 2)
    (hVel : Φm - Φp = -Complex.I * cHor * (κA : ℂ)) :
    Φm = starRingEnd ℂ Φp ∧ (Φp + Φm).im = 0 ∧ (Φm - Φp).re = 0 ∧ cHor.im = 0 := by
  rw [hp] at hS hD
  have hΦp : Φp = (((α * p ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((β * p ^ 2 / 2 : ℝ) : ℂ)) := by
    have hsub : (Φp + Φm) - (Φm - Φp) = 2 * Φp := by ring
    have hrhs : (α : ℂ) * (p : ℂ) ^ 2 - Complex.I * (β : ℂ) * (p : ℂ) ^ 2 =
        2 * (((α * p ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((β * p ^ 2 / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hS, hD, hrhs] at hsub
    exact mul_left_cancel₀ (two_ne_zero' ℂ) hsub.symm
  have hΦm : Φm = (((α * p ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((β * p ^ 2 / 2 : ℝ) : ℂ)) := by
    have hadd : (Φp + Φm) + (Φm - Φp) = 2 * Φm := by ring
    have hrhs : (α : ℂ) * (p : ℂ) ^ 2 + Complex.I * (β : ℂ) * (p : ℂ) ^ 2 =
        2 * (((α * p ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((β * p ^ 2 / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hS, hD, hrhs] at hadd
    exact mul_left_cancel₀ (two_ne_zero' ℂ) hadd.symm
  have hconj : Φm = starRingEnd ℂ Φp := by
    rw [hΦp, hΦm, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hSim : (Φp + Φm).im = 0 := by
    rw [hS]; norm_cast
  have hDre : (Φm - Φp).re = 0 := by
    have hd : Φm - Φp = Complex.I * ((β * p ^ 2 : ℝ) : ℂ) := by
      rw [hD]; push_cast; ring
    rw [hd, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  have hcIm : cHor.im = 0 := by
    have hre := hDre
    rw [hVel] at hre
    have hcalc : (-Complex.I * cHor * (κA : ℂ)).re = cHor.im * κA := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hcalc] at hre
    exact (mul_eq_zero.mp hre).resolve_right hκ
  exact ⟨hconj, hSim, hDre, hcIm⟩

/-! ### 2. Routhian `ℝ_σ × ℍ²` Geodesic Convexity -/

/-- Exact second derivative of the cosmological Routhian potential
`s ↦ exp(σ(s)) / X(s)` along any `C²` geodesic of `ℝ_σ × ℍ²`
(`σ''(s) = 0`, `X''(s) = (X'(s)² - Y'(s)²) / X(s)`, `0 < X(s)`). -/
public theorem routhian_potential_geodesic_second_deriv
    {σ X Y : ℝ → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ s) (hX : ContDiffAt ℝ 2 X s)
    (hXpos : 0 < X s)
    (hgeoσ : deriv (deriv σ) s = 0)
    (hgeoX : deriv (deriv X) s = ((deriv X s) ^ 2 - (deriv Y s) ^ 2) / X s) :
    deriv (deriv (fun t => Real.exp (σ t) / X t)) s =
      (Real.exp (σ s) / X s) *
        ((deriv σ s - deriv X s / X s) ^ 2 + (deriv Y s / X s) ^ 2) := by
  have hσ2 : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 σ t := hσ.eventually (by simp)
  have hX2 : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 X t := hX.eventually (by simp)
  have hXev : ∀ᶠ t in 𝓝 s, 0 < X t :=
    hX.continuousAt.eventually (lt_mem_nhds hXpos)
  have hd1 : (deriv (fun t => Real.exp (σ t) / X t)) =ᶠ[𝓝 s]
      (fun t => (Real.exp (σ t) / X t) * (deriv σ t - deriv X t / X t)) := by
    filter_upwards [hσ2, hX2, hXev] with t htσ htX htpos
    have hdσ : HasDerivAt σ (deriv σ t) t :=
      (htσ.differentiableAt (by decide)).hasDerivAt
    have hdX : HasDerivAt X (deriv X t) t :=
      (htX.differentiableAt (by decide)).hasDerivAt
    have hne : X t ≠ 0 := htpos.ne'
    have hdiv : HasDerivAt (fun u => Real.exp (σ u) / X u)
        ((Real.exp (σ t) * deriv σ t * X t - Real.exp (σ t) * deriv X t) / (X t) ^ 2) t :=
      (hdσ.exp).div hdX hne
    rw [hdiv.deriv]
    field_simp [hne]
  rw [hd1.deriv_eq]
  have hdσ_s : HasDerivAt σ (deriv σ s) s := (hσ.differentiableAt (by decide)).hasDerivAt
  have hdX_s : HasDerivAt X (deriv X s) s := (hX.differentiableAt (by decide)).hasDerivAt
  have hderiv_eq (f : ℝ → ℝ) : deriv f = fun t => fderiv ℝ f t 1 := rfl
  have hddσ_s : HasDerivAt (deriv σ) (deriv (deriv σ) s) s := by
    have hd : DifferentiableAt ℝ (deriv σ) s := by
      rw [hderiv_eq σ]
      exact ((directional_contDiffAt (n := 1) (1 : ℝ) hσ).differentiableAt (by decide))
    exact hd.hasDerivAt
  have hddX_s : HasDerivAt (deriv X) (deriv (deriv X) s) s := by
    have hd : DifferentiableAt ℝ (deriv X) s := by
      rw [hderiv_eq X]
      exact ((directional_contDiffAt (n := 1) (1 : ℝ) hX).differentiableAt (by decide))
    exact hd.hasDerivAt
  have hXne : X s ≠ 0 := hXpos.ne'
  have hF : HasDerivAt (fun t => Real.exp (σ t) / X t)
      ((Real.exp (σ s) * deriv σ s * X s - Real.exp (σ s) * deriv X s) / (X s) ^ 2) s :=
    (hdσ_s.exp).div hdX_s hXne
  have hG : HasDerivAt (fun t => deriv σ t - deriv X t / X t)
      (deriv (deriv σ) s -
        (deriv (deriv X) s * X s - deriv X s * deriv X s) / (X s) ^ 2) s :=
    hddσ_s.sub (hddX_s.div hdX_s hXne)
  have hFG : HasDerivAt (fun t => (Real.exp (σ t) / X t) * (deriv σ t - deriv X t / X t))
      (((Real.exp (σ s) * deriv σ s * X s - Real.exp (σ s) * deriv X s) / (X s) ^ 2) *
        (deriv σ s - deriv X s / X s) +
       (Real.exp (σ s) / X s) *
        (deriv (deriv σ) s -
          (deriv (deriv X) s * X s - deriv X s * deriv X s) / (X s) ^ 2)) s :=
    hF.mul hG
  rw [hFG.deriv, hgeoσ, hgeoX]
  field_simp [hXne]
  ring

/-- Geodesic convexity (`0 ≤ F''(s)`) of `s ↦ exp(σ(s)) / X(s)` along every
`C²` geodesic of `ℝ_σ × ℍ²` (`0 < X(s)`). -/
public theorem routhian_potential_geodesic_convex
    {σ X Y : ℝ → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ s) (hX : ContDiffAt ℝ 2 X s)
    (hXpos : 0 < X s)
    (hgeoσ : deriv (deriv σ) s = 0)
    (hgeoX : deriv (deriv X) s = ((deriv X s) ^ 2 - (deriv Y s) ^ 2) / X s) :
    0 ≤ deriv (deriv (fun t => Real.exp (σ t) / X t)) s := by
  rw [routhian_potential_geodesic_second_deriv hσ hX hXpos hgeoσ hgeoX]
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le hXpos.le)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-! ### 3. Exact Pointwise Nonlinear Magic-Square Divergence Identity (`Piece 2`) -/

section MagicSquare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Real part `Q_r = Re(1 / (1 - Z))` of the complex Petrov ratio `Q_ℂ = 1 / (1 - Z)`
for `Z = z_r + i z_i`. -/
@[expose] public def petrovQr (zr zi : E → ℝ) (x : E) : ℝ :=
  (1 - zr x) / ((1 - zr x) ^ 2 + (zi x) ^ 2)

/-- Imaginary part `Q_i = Im(1 / (1 - Z))` of `Q_ℂ = 1 / (1 - Z)`. -/
@[expose] public def petrovQi (zr zi : E → ℝ) (x : E) : ℝ :=
  zi x / ((1 - zr x) ^ 2 + (zi x) ^ 2)

/-- Real component `Re(∇ ln Q_ℂ + Z Ω_W)` of the complex Petrov divergence flux. -/
@[expose] public def petrovCurrentRe
    (e : ι → E) (zr zi : E → ℝ) (gp gt : ι → E → ℝ) (i : ι) (x : E) : ℝ :=
  petrovQr zr zi x * directional (e i) zr x -
    petrovQi zr zi x * directional (e i) zi x +
    zr x * gp i x - zi x * gt i x

/-- Imaginary component `Im(∇ ln Q_ℂ + Z Ω_W)` of the complex Petrov divergence flux. -/
@[expose] public def petrovCurrentIm
    (e : ι → E) (zr zi : E → ℝ) (gp gt : ι → E → ℝ) (i : ι) (x : E) : ℝ :=
  petrovQi zr zi x * directional (e i) zr x +
    petrovQr zr zi x * directional (e i) zi x +
    zi x * gp i x + zr x * gt i x

/-- Nonlinear Magic-Square flux vector `Re(conj(Z) J_Q) - (|Z|² / 2) g_p` whose
divergence identically cancels the phase-drift square `|g_t|²` into completed
gradient squares. -/
@[expose] public def magicSquareFlux
    (e : ι → E) (zr zi : E → ℝ) (gp gt : ι → E → ℝ) (i : ι) (x : E) : ℝ :=
  zr x * petrovCurrentRe e zr zi gp gt i x +
    zi x * petrovCurrentIm e zr zi gp gt i x -
    (((zr x) ^ 2 + (zi x) ^ 2) / 2) * gp i x

private theorem diff_div_ms {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (h : b x ≠ 0) :
    DifferentiableAt ℝ (fun y => a y / b y) x := by
  simp only [div_eq_mul_inv]
  exact ha.mul ((differentiableAt_inv (𝕜 := ℝ) h).comp x hb)

private theorem div_add_ms (e : ι → E) (w : ι → E → ℝ) {A B : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hA : ∀ i, DifferentiableAt ℝ (A i) x)
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) :
    weightedDivergence e w (fun i y => A i y + B i y) x =
      weightedDivergence e w A x + weightedDivergence e w B x := by
  unfold weightedDivergence; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_add]; exact directional_add_real (e i) ((hw i).mul (hA i)) ((hw i).mul (hB i))

private theorem div_sub_ms (e : ι → E) (w : ι → E → ℝ) {A B : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hA : ∀ i, DifferentiableAt ℝ (A i) x)
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) :
    weightedDivergence e w (fun i y => A i y - B i y) x =
      weightedDivergence e w A x - weightedDivergence e w B x := by
  unfold weightedDivergence; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_sub]; exact directional_sub_real (e i) ((hw i).mul (hA i)) ((hw i).mul (hB i))

private theorem div_mul_ms (e : ι → E) (w : ι → E → ℝ) {a : E → ℝ} {J : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (ha : DifferentiableAt ℝ a x)
    (hJ : ∀ i, DifferentiableAt ℝ (J i) x) :
    weightedDivergence e w (fun i y => a y * J i y) x =
      a x * weightedDivergence e w J x + ∑ i, w i x * directional (e i) a x * J i x := by
  unfold weightedDivergence; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, mul_left_comm (w i _) (a _)]
  have h : DifferentiableAt ℝ (fun y => w i y * J i y) x := (hw i).mul (hJ i)
  rw [directional_mul_real (e i) ha h]; ring

/-- Exact pointwise Nonlinear Magic-Square divergence identity on `{z_r < 1}` (`Q_r > 0`),
expressed directly in terms of Fréchet `weightedDivergence` and `directional`
without integration by parts or dropped boundary terms. -/
public theorem magic_square_divergence_identity_on
    (e : ι → E) (w : ι → E → ℝ) {U : Set E} (hU : IsOpen U)
    (zr zi WL : E → ℝ) (gp gt : ι → E → ℝ)
    (hzr : ContDiffOn ℝ 2 zr U) (hzi : ContDiffOn ℝ 2 zi U)
    (hgp : ∀ i, DifferentiableOn ℝ (gp i) U) (hgt : ∀ i, DifferentiableOn ℝ (gt i) U)
    (hw : ∀ i, DifferentiableOn ℝ (w i) U)
    (hQr_dom : ∀ y ∈ U, zr y < 1)
    {x : E} (hx : x ∈ U)
    (hDivRe : weightedDivergence e w (petrovCurrentRe e zr zi gp gt) x =
      4 * (petrovQr zr zi x - 1) * WL x)
    (hDivIm : weightedDivergence e w (petrovCurrentIm e zr zi gp gt) x =
      4 * petrovQi zr zi x * WL x)
    (hDivGp : weightedDivergence e w gp x =
      (1 / 2) * (∑ i, w i x * ((1 - zr x) * ((gp i x) ^ 2 - (gt i x) ^ 2) +
        2 * zi x * gp i x * gt i x)) - 2 * petrovQr zr zi x * WL x) :
    let Qr := petrovQr zr zi x
    let Qi := petrovQi zr zi x
    weightedDivergence e w (magicSquareFlux e zr zi gp gt) x =
      (∑ i, w i x * Qr *
        ((directional (e i) zr x - zi x * gt i x / (2 * Qr)) ^ 2 +
         (directional (e i) zi x + zr x * gt i x / (2 * Qr)) ^ 2)) +
      ((zr x) ^ 2 + (zi x) ^ 2) *
        (5 * Qr * WL x -
          ∑ i, w i x * (Qr * gp i x + Qi * gt i x) ^ 2 / (4 * Qr * (Qr ^ 2 + Qi ^ 2))) := by
  dsimp only
  have hzrx := hzr.contDiffAt (hU.mem_nhds hx)
  have hzix := hzi.contDiffAt (hU.mem_nhds hx)
  have hzrd : DifferentiableAt ℝ zr x := hzrx.differentiableAt (by decide)
  have hzid : DifferentiableAt ℝ zi x := hzix.differentiableAt (by decide)
  have hdzr (i : ι) : DifferentiableAt ℝ (directional (e i) zr) x :=
    (directional_contDiffAt (n := 1) (e i) hzrx).differentiableAt (by decide)
  have hdzi (i : ι) : DifferentiableAt ℝ (directional (e i) zi) x :=
    (directional_contDiffAt (n := 1) (e i) hzix).differentiableAt (by decide)
  have hW (i : ι) : DifferentiableAt ℝ (w i) x := (hw i).differentiableAt (hU.mem_nhds hx)
  have hgpd (i : ι) : DifferentiableAt ℝ (gp i) x := (hgp i).differentiableAt (hU.mem_nhds hx)
  have hgtd (i : ι) : DifferentiableAt ℝ (gt i) x := (hgt i).differentiableAt (hU.mem_nhds hx)
  have h1mz : 0 < 1 - zr x := sub_pos.mpr (hQr_dom x hx)
  have hDpos : 0 < (1 - zr x) ^ 2 + (zi x) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos h1mz) (sq_nonneg _)
  have hDne : (1 - zr x) ^ 2 + (zi x) ^ 2 ≠ 0 := hDpos.ne'
  have h1mzd : DifferentiableAt ℝ (fun y => 1 - zr y) x :=
    (differentiableAt_const (1 : ℝ)).sub hzrd
  have hDd : DifferentiableAt ℝ (fun y => (1 - zr y) ^ 2 + (zi y) ^ 2) x :=
    (h1mzd.pow 2).add (hzid.pow 2)
  have hQrd : DifferentiableAt ℝ (petrovQr zr zi) x := diff_div_ms h1mzd hDd hDne
  have hQid : DifferentiableAt ℝ (petrovQi zr zi) x := diff_div_ms hzid hDd hDne
  have hJre (i : ι) : DifferentiableAt ℝ (petrovCurrentRe e zr zi gp gt i) x :=
    (((hQrd.mul (hdzr i)).sub (hQid.mul (hdzi i))).add (hzrd.mul (hgpd i))).sub (hzid.mul (hgtd i))
  have hJim (i : ι) : DifferentiableAt ℝ (petrovCurrentIm e zr zi gp gt i) x :=
    (((hQid.mul (hdzr i)).add (hQrd.mul (hdzi i))).add (hzid.mul (hgpd i))).add (hzrd.mul (hgtd i))
  have hzr2 : DifferentiableAt ℝ (fun y => (zr y) ^ 2) x := hzrd.pow 2
  have hzi2 : DifferentiableAt ℝ (fun y => (zi y) ^ 2) x := hzid.pow 2
  have hsum2 : DifferentiableAt ℝ (fun y => (zr y) ^ 2 + (zi y) ^ 2) x := hzr2.add hzi2
  let hsq : E → ℝ := fun y => ((zr y) ^ 2 + (zi y) ^ 2) * (1 / 2)
  have hhsq : DifferentiableAt ℝ hsq x := hsum2.mul (differentiableAt_const _)
  have hdhsq (i : ι) : directional (e i) hsq x =
      zr x * directional (e i) zr x + zi x * directional (e i) zi x := by
    dsimp only [hsq]
    rw [directional_mul_real (e i) hsum2 (differentiableAt_const _),
      directional_const, mul_zero, add_zero,
      directional_add_real (e i) hzr2 hzi2,
      directional_sq_real (e i) hzrd, directional_sq_real (e i) hzid]
    ring
  have hflux_eq : magicSquareFlux e zr zi gp gt =
      fun i y => (zr y * petrovCurrentRe e zr zi gp gt i y +
        zi y * petrovCurrentIm e zr zi gp gt i y) - hsq y * gp i y := by
    funext i y; unfold magicSquareFlux; dsimp only [hsq]; ring
  have hZrJ (i : ι) : DifferentiableAt ℝ (fun y => zr y * petrovCurrentRe e zr zi gp gt i y) x :=
    hzrd.mul (hJre i)
  have hZiJ (i : ι) : DifferentiableAt ℝ (fun y => zi y * petrovCurrentIm e zr zi gp gt i y) x :=
    hzid.mul (hJim i)
  have hSumJ (i : ι) : DifferentiableAt ℝ
      (fun y => zr y * petrovCurrentRe e zr zi gp gt i y +
        zi y * petrovCurrentIm e zr zi gp gt i y) x := (hZrJ i).add (hZiJ i)
  have hSqGp (i : ι) : DifferentiableAt ℝ (fun y => hsq y * gp i y) x := hhsq.mul (hgpd i)
  rw [hflux_eq,
    div_sub_ms e w hW hSumJ hSqGp,
    div_add_ms e w hW hZrJ hZiJ,
    div_mul_ms e w hW hzrd hJre,
    div_mul_ms e w hW hzid hJim,
    div_mul_ms e w hW hhsq hgpd,
    hDivRe, hDivIm, hDivGp]
  simp only [hdhsq, hsq]
  have hQpos : 0 < petrovQr zr zi x := div_pos h1mz hDpos
  have hQne : petrovQr zr zi x ≠ 0 := hQpos.ne'
  have hQabs_ne : (petrovQr zr zi x) ^ 2 + (petrovQi zr zi x) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hQpos) (sq_nonneg _)).ne'
  have hWL :
      zr x * (4 * (petrovQr zr zi x - 1) * WL x) +
        zi x * (4 * petrovQi zr zi x * WL x) +
        ((zr x) ^ 2 + (zi x) ^ 2) * (1 / 2) * (2 * petrovQr zr zi x * WL x) =
      ((zr x) ^ 2 + (zi x) ^ 2) * (5 * petrovQr zr zi x * WL x) := by
    unfold petrovQr petrovQi
    field_simp [hDne]
    ring
  have hSum :
      (∑ i, w i x * directional (e i) zr x * petrovCurrentRe e zr zi gp gt i x) +
        (∑ i, w i x * directional (e i) zi x * petrovCurrentIm e zr zi gp gt i x) -
        (((zr x) ^ 2 + (zi x) ^ 2) * (1 / 2) *
          ((1 / 2) * ∑ i, w i x * ((1 - zr x) * ((gp i x) ^ 2 - (gt i x) ^ 2) +
            2 * zi x * gp i x * gt i x)) +
          ∑ i, w i x * (zr x * directional (e i) zr x + zi x * directional (e i) zi x) * gp i x) =
      (∑ i, w i x * petrovQr zr zi x *
        ((directional (e i) zr x - zi x * gt i x / (2 * petrovQr zr zi x)) ^ 2 +
         (directional (e i) zi x + zr x * gt i x / (2 * petrovQr zr zi x)) ^ 2)) -
      ((zr x) ^ 2 + (zi x) ^ 2) *
        ∑ i, w i x * (petrovQr zr zi x * gp i x + petrovQi zr zi x * gt i x) ^ 2 /
          (4 * petrovQr zr zi x * ((petrovQr zr zi x) ^ 2 + (petrovQi zr zi x) ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1mz_ne : 1 - zr x ≠ 0 := h1mz.ne'
    unfold petrovCurrentRe petrovCurrentIm petrovQr petrovQi
    field_simp [hDne, h1mz_ne]
    ring
  linarith [hWL, hSum]

/-- Nonnegativity of `weightedDivergence e w (magicSquareFlux ...)` throughout
the Magic-Square coercive cone
`∑ i, w_i (Q_r g_{p,i} + Q_i g_{t,i})² ≤ 20 Q_r² (Q_r² + Q_i²) W_L`. -/
public theorem magic_square_divergence_nonneg_on
    (e : ι → E) (w : ι → E → ℝ) {U : Set E} (hU : IsOpen U)
    (zr zi WL : E → ℝ) (gp gt : ι → E → ℝ)
    (hzr : ContDiffOn ℝ 2 zr U) (hzi : ContDiffOn ℝ 2 zi U)
    (hgp : ∀ i, DifferentiableOn ℝ (gp i) U) (hgt : ∀ i, DifferentiableOn ℝ (gt i) U)
    (hw : ∀ i, DifferentiableOn ℝ (w i) U)
    (hQr_dom : ∀ y ∈ U, zr y < 1)
    {x : E} (hx : x ∈ U)
    (hDivRe : weightedDivergence e w (petrovCurrentRe e zr zi gp gt) x =
      4 * (petrovQr zr zi x - 1) * WL x)
    (hDivIm : weightedDivergence e w (petrovCurrentIm e zr zi gp gt) x =
      4 * petrovQi zr zi x * WL x)
    (hDivGp : weightedDivergence e w gp x =
      (1 / 2) * (∑ i, w i x * ((1 - zr x) * ((gp i x) ^ 2 - (gt i x) ^ 2) +
        2 * zi x * gp i x * gt i x)) - 2 * petrovQr zr zi x * WL x)
    (hweight : ∀ i, 0 ≤ w i x)
    (hCone : ∑ i, w i x * (petrovQr zr zi x * gp i x + petrovQi zr zi x * gt i x) ^ 2 ≤
      20 * (petrovQr zr zi x) ^ 2 * ((petrovQr zr zi x) ^ 2 + (petrovQi zr zi x) ^ 2) * WL x) :
    0 ≤ weightedDivergence e w (magicSquareFlux e zr zi gp gt) x := by
  rw [magic_square_divergence_identity_on e w hU zr zi WL gp gt hzr hzi hgp hgt hw hQr_dom hx
    hDivRe hDivIm hDivGp]
  let Qr := petrovQr zr zi x
  let Qi := petrovQi zr zi x
  have h1mz : 0 < 1 - zr x := sub_pos.mpr (hQr_dom x hx)
  have hDpos : 0 < (1 - zr x) ^ 2 + (zi x) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos h1mz) (sq_nonneg _)
  have hQr : 0 < Qr := div_pos h1mz hDpos
  have hDen : 0 < 4 * Qr * (Qr ^ 2 + Qi ^ 2) := by
    have hQabs : 0 < Qr ^ 2 + Qi ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hQr) (sq_nonneg _)
    positivity
  have hterm₁ : 0 ≤ ∑ i, w i x * Qr *
      ((directional (e i) zr x - zi x * gt i x / (2 * Qr)) ^ 2 +
       (directional (e i) zi x + zr x * gt i x / (2 * Qr)) ^ 2) := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (mul_nonneg (hweight i) hQr.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsum_div :
      (∑ i, w i x * (Qr * gp i x + Qi * gt i x) ^ 2 / (4 * Qr * (Qr ^ 2 + Qi ^ 2))) =
      (∑ i, w i x * (Qr * gp i x + Qi * gt i x) ^ 2) / (4 * Qr * (Qr ^ 2 + Qi ^ 2)) :=
    (Finset.sum_div _ _ _).symm
  have hpot : 0 ≤ 5 * Qr * WL x -
      ∑ i, w i x * (Qr * gp i x + Qi * gt i x) ^ 2 / (4 * Qr * (Qr ^ 2 + Qi ^ 2)) := by
    rw [hsum_div, sub_nonneg, div_le_iff₀ hDen]
    calc
      ∑ i, w i x * (Qr * gp i x + Qi * gt i x) ^ 2
        ≤ 20 * Qr ^ 2 * (Qr ^ 2 + Qi ^ 2) * WL x := hCone
      _ = 5 * Qr * WL x * (4 * Qr * (Qr ^ 2 + Qi ^ 2)) := by ring
  exact add_nonneg hterm₁ (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hpot)

/-- Strict Petrov Type-D rigidity (`z_r = 0 ∧ z_i = 0`, i.e. `Q_ℂ = 1`) at any
point strictly inside the Magic-Square coercive cone where
`weightedDivergence e w (magicSquareFlux ...) ≤ 0`. -/
public theorem magic_square_vanishing_of_div_nonpos
    (e : ι → E) (w : ι → E → ℝ) {U : Set E} (hU : IsOpen U)
    (zr zi WL : E → ℝ) (gp gt : ι → E → ℝ)
    (hzr : ContDiffOn ℝ 2 zr U) (hzi : ContDiffOn ℝ 2 zi U)
    (hgp : ∀ i, DifferentiableOn ℝ (gp i) U) (hgt : ∀ i, DifferentiableOn ℝ (gt i) U)
    (hw : ∀ i, DifferentiableOn ℝ (w i) U)
    (hQr_dom : ∀ y ∈ U, zr y < 1)
    {x : E} (hx : x ∈ U)
    (hDivRe : weightedDivergence e w (petrovCurrentRe e zr zi gp gt) x =
      4 * (petrovQr zr zi x - 1) * WL x)
    (hDivIm : weightedDivergence e w (petrovCurrentIm e zr zi gp gt) x =
      4 * petrovQi zr zi x * WL x)
    (hDivGp : weightedDivergence e w gp x =
      (1 / 2) * (∑ i, w i x * ((1 - zr x) * ((gp i x) ^ 2 - (gt i x) ^ 2) +
        2 * zi x * gp i x * gt i x)) - 2 * petrovQr zr zi x * WL x)
    (hweight : ∀ i, 0 ≤ w i x)
    (hConeStrict : ∑ i, w i x * (petrovQr zr zi x * gp i x + petrovQi zr zi x * gt i x) ^ 2 <
      20 * (petrovQr zr zi x) ^ 2 * ((petrovQr zr zi x) ^ 2 + (petrovQi zr zi x) ^ 2) * WL x)
    (hDivLe : weightedDivergence e w (magicSquareFlux e zr zi gp gt) x ≤ 0) :
    zr x = 0 ∧ zi x = 0 := by
  rw [magic_square_divergence_identity_on e w hU zr zi WL gp gt hzr hzi hgp hgt hw hQr_dom hx
    hDivRe hDivIm hDivGp] at hDivLe
  let Qr := petrovQr zr zi x
  let Qi := petrovQi zr zi x
  have h1mz : 0 < 1 - zr x := sub_pos.mpr (hQr_dom x hx)
  have hDpos : 0 < (1 - zr x) ^ 2 + (zi x) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos h1mz) (sq_nonneg _)
  have hQr : 0 < Qr := div_pos h1mz hDpos
  have hDen : 0 < 4 * Qr * (Qr ^ 2 + Qi ^ 2) := by
    have hQabs : 0 < Qr ^ 2 + Qi ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hQr) (sq_nonneg _)
    positivity
  have hterm₁ : 0 ≤ ∑ i, w i x * Qr *
      ((directional (e i) zr x - zi x * gt i x / (2 * Qr)) ^ 2 +
       (directional (e i) zi x + zr x * gt i x / (2 * Qr)) ^ 2) := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (mul_nonneg (hweight i) hQr.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsum_div :
      (∑ i, w i x * (Qr * gp i x + Qi * gt i x) ^ 2 / (4 * Qr * (Qr ^ 2 + Qi ^ 2))) =
      (∑ i, w i x * (Qr * gp i x + Qi * gt i x) ^ 2) / (4 * Qr * (Qr ^ 2 + Qi ^ 2)) :=
    (Finset.sum_div _ _ _).symm
  have hpot : 0 < 5 * Qr * WL x -
      ∑ i, w i x * (Qr * gp i x + Qi * gt i x) ^ 2 / (4 * Qr * (Qr ^ 2 + Qi ^ 2)) := by
    rw [hsum_div, sub_pos, div_lt_iff₀ hDen]
    calc
      ∑ i, w i x * (Qr * gp i x + Qi * gt i x) ^ 2
        < 20 * Qr ^ 2 * (Qr ^ 2 + Qi ^ 2) * WL x := hConeStrict
      _ = 5 * Qr * WL x * (4 * Qr * (Qr ^ 2 + Qi ^ 2)) := by ring
  have hZ2_le : (zr x) ^ 2 + (zi x) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (zr x), sq_nonneg (zi x)]
  have hzr0 : (zr x) ^ 2 = 0 := by nlinarith [sq_nonneg (zr x), sq_nonneg (zi x)]
  have hzi0 : (zi x) ^ 2 = 0 := by nlinarith [sq_nonneg (zr x), sq_nonneg (zi x)]
  exact ⟨sq_eq_zero_iff.mp hzr0, sq_eq_zero_iff.mp hzi0⟩

end MagicSquare

/-! ### 4. Kerr–de Sitter & Kerr–Nariai Vieta Positive-Cone Bounds -/

/-- Exact Vieta quartic factorization of the Kerr–de Sitter / Kerr–Nariai radial
horizon function `Δ_r(r) = (r² + a²)(1 - l r²) - 2 M r` (`l = Λ / 3`) in terms of
its three nonnegative roots `(r_m, r_p, r_c)` (`r_n = -(r_m + r_p + r_c)`). -/
public theorem kds_vieta_quartic_factorization
    {l rm rp rc a2 M : ℝ} (r : ℝ)
    (ha2 : a2 = l * (rm * rp * rc * (rm + rp + rc)))
    (hM : 2 * M = l * ((rp + rc) * (rm + rp) * (rm + rc)))
    (h1 : 1 = l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + l * a2) :
    (r ^ 2 + a2) * (1 - l * r ^ 2) - 2 * M * r =
      -l * (r - rm) * (r - rp) * (r - rc) * (r + rm + rp + rc) := by
  have h1' : 1 - l * a2 = l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) := by
    linarith [h1]
  have hM' : 2 * M * r = l * ((rp + rc) * (rm + rp) * (rm + rc)) * r := by rw [hM]
  calc
    (r ^ 2 + a2) * (1 - l * r ^ 2) - 2 * M * r
      = -l * r ^ 4 + (1 - l * a2) * r ^ 2 - (2 * M * r) + a2 := by ring
    _ = -l * (r - rm) * (r - rp) * (r - rc) * (r + rm + rp + rc) := by
      rw [h1', hM', ha2]; ring

/-- Elementary 1-line positive-cone inequality `a² < r_p²` across the entire
subextremal Kerr–de Sitter (`0 ≤ r_m ≤ r_p < r_c`) and rotating Kerr–Nariai
(`0 ≤ r_m ≤ r_p = r_c`) parameter cone (`0 < l`, `0 < r_p`, `0 < r_c`). -/
public theorem kds_spin_sq_lt_horizon_sq
    {l rm rp rc a2 : ℝ}
    (hl : 0 < l) (hrm : 0 ≤ rm) (hm_le_p : rm ≤ rp) (hrp : 0 < rp) (hrc : 0 < rc)
    (ha2 : a2 = l * (rm * rp * rc * (rm + rp + rc)))
    (h1 : 1 = l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + l * a2) :
    a2 < rp ^ 2 := by
  have hid : rp ^ 2 - a2 =
      l * rp * ((rp - rm) * rc * (rm + rp + rc) + rp * (rm ^ 2 + rp ^ 2 + rm * rp)) +
        l * rp ^ 2 * a2 := by
    calc
      rp ^ 2 - a2 = rp ^ 2 * 1 - a2 := by ring
      _ = rp ^ 2 * (l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + l * a2) - a2 := by
        rw [← h1]
      _ = l * rp * ((rp - rm) * rc * (rm + rp + rc) + rp * (rm ^ 2 + rp ^ 2 + rm * rp)) +
            l * rp ^ 2 * a2 := by
        rw [ha2]; ring
  have ha2_nn : 0 ≤ a2 := by
    rw [ha2]; positivity
  have hdiff_nn : 0 ≤ rp - rm := sub_nonneg.mpr hm_le_p
  have hcore_pos : 0 < rp * (rm ^ 2 + rp ^ 2 + rm * rp) := by
    have hinner : 0 < rm ^ 2 + rp ^ 2 + rm * rp := by
      have hp2 : 0 < rp ^ 2 := sq_pos_of_pos hrp
      nlinarith [sq_nonneg rm, mul_nonneg hrm hrp.le]
    exact mul_pos hrp hinner
  have hterm1 : 0 < l * rp * ((rp - rm) * rc * (rm + rp + rc) + rp * (rm ^ 2 + rp ^ 2 + rm * rp)) :=
    mul_pos (mul_pos hl hrp) (add_pos_of_nonneg_of_pos (by positivity) hcore_pos)
  have hterm2 : 0 ≤ l * rp ^ 2 * a2 := by positivity
  linarith

/-- Elementary 1-line positive-cone inequality `a² < M * r` across the entire
exterior domain `r ≥ r_p` of every subextremal Kerr–de Sitter and rotating
Kerr–Nariai spacetime (`0 < l`, `0 ≤ r_m ≤ r_p`, `0 < r_p`, `0 < r_c`). -/
public theorem kds_spin_sq_lt_mass_mul_radius
    {l rm rp rc r a2 M : ℝ}
    (hl : 0 < l) (hrm : 0 ≤ rm) (hm_le_p : rm ≤ rp) (hrp : 0 < rp) (hrc : 0 < rc)
    (hr : rp ≤ r)
    (ha2 : a2 = l * (rm * rp * rc * (rm + rp + rc)))
    (hM : 2 * M = l * ((rp + rc) * (rm + rp) * (rm + rc))) :
    a2 < M * r := by
  have hid : 2 * (M * r - a2) =
      l * (r - rp) * ((rp + rc) * (rm + rp) * (rm + rc)) +
      l * rp * ((rp - rm) * rc * (rm + rp + rc) + rm * rp * (rm + rp)) := by
    calc
      2 * (M * r - a2) = (2 * M) * r - 2 * a2 := by ring
      _ = _ := by rw [hM, ha2]; ring
  have hdiff_r : 0 ≤ r - rp := sub_nonneg.mpr hr
  have hdiff_m : 0 ≤ rp - rm := sub_nonneg.mpr hm_le_p
  have hfirst : 0 ≤ l * (r - rp) * ((rp + rc) * (rm + rp) * (rm + rc)) := by positivity
  have hinner_pos : 0 < (rp - rm) * rc * (rm + rp + rc) + rm * rp * (rm + rp) := by
    rcases eq_or_lt_of_le hrm with rfl | hrm_pos
    · simp only [sub_zero, zero_mul, zero_add, add_zero]
      positivity
    · have h2 : 0 < rm * rp * (rm + rp) := by positivity
      have h1_nn : 0 ≤ (rp - rm) * rc * (rm + rp + rc) := by positivity
      linarith
  have hsecond : 0 < l * rp * ((rp - rm) * rc * (rm + rp + rc) + rm * rp * (rm + rp)) :=
    mul_pos (mul_pos hl hrp) hinner_pos
  linarith

end
end TruthMines.Core.Geometry.Lorentzian.Ernst
