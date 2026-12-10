import TruthMines.BucklingPlateRatio.PlanarMomentSoundness
import TruthMines.BucklingPlateRatio.PlanarSobolev

/-!
# Similarity Normal-Form Bridge from $H^2_0(\Omega)$ to `PlanarNormalFormMoments`

This module formalizes Sections 3–5 of `papers/buckling-plate-eigenvalue-ratio-bounds/main.tex`
directly on the concrete Sobolev space `H2Zero Ω` constructed in `PlanarSobolev.lean`, with zero
domain-diffeomorphism or measure-pushforward overhead:

1. **Smooth multipliers on `H2Zero Ω`**: for any bounded planar set $\Omega \subseteq \mathbb{R}^2$
   and $w \in C^\infty(\mathbb{R}^2)$, the 2-jet Leibniz multiplication operator `mulSmoothJet` is
   continuous on `JetL2 Ω`, extends smooth compactly supported multiplication
   `SmoothCompactSupport.mulSmooth`, and therefore maps `H2Zero Ω` into `H2Zero Ω` (`mulSmoothH2`).
2. **Affine similarity coordinate frames on fixed $\Omega$**: working in normalized coordinates
   $\tilde{x}(z) = s \langle e_X, z \rangle - p_X$, $\tilde{y}(z) = s \langle e_Y, z \rangle - p_Y$
   with scale $s > 0$ and orthonormal $(e_X, e_Y)$, together with scaled directional 2-jet
   components `frameJet`, preserves the Laplacian and gradient inner products up to exact powers of
   $s$ (`frameJet_laplacian`, `aFormJet_eq_scale_frame`, `bFormJet_eq_scale_frame`).
3. **Moment evaluation, kinematic identities, and Rayleigh–Ritz realization**: evaluating
   `innerForm` at `jetMoment` equals the $L^2(\Omega)$ inner product of `evalJetLp`, from which the
   divergence identities (`divergence_zero`), null Lagrangian identities (`null_zero`), weak PDE
   polynomial test equations (`eigen_poly`), Gram positive semidefiniteness, similarity gauge
   normalizations (`norm_unit`, `gauge_x`, `gauge_y`, `gauge_quad`), and orthogonal trial
   Rayleigh–Ritz inequalities (`rayleigh_orthog`) follow directly on `H2Zero Ω`.
-/

set_option autoImplicit false

namespace TruthMines.BucklingPlateRatio

open MeasureTheory
open scoped RealInnerProductSpace

/-! ### Part 1: Algebraic properties of `mulContLp` and smooth 2-jet multipliers on `H2Zero Ω` -/

theorem mulContLp_one {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLp Ω hΩ (fun _ => (1 : ℝ)) continuous_const f = f := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLp_coeFn hΩ continuous_const f] with z hz
  rw [hz, one_mul]

theorem mulContLp_zero_weight {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLp Ω hΩ (fun _ => (0 : ℝ)) continuous_const f = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLp_coeFn hΩ continuous_const f,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz hzero
  rw [hz, hzero, Pi.zero_apply, zero_mul]

theorem mulContLp_congr_weight {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {wLeft wRight : ℝ × ℝ → ℝ} (hwLeft : Continuous wLeft) (hwRight : Continuous wRight)
    (heq : ∀ z, wLeft z = wRight z) (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLp Ω hΩ wLeft hwLeft f = mulContLp Ω hΩ wRight hwRight f := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLp_coeFn hΩ hwLeft f, mulContLp_coeFn hΩ hwRight f]
    with z hLeft hRight
  rw [hLeft, hRight, heq z]

theorem mulContLp_add_weight {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {wSum wLeft wRight : ℝ × ℝ → ℝ} (hwSum : Continuous wSum)
    (hwLeft : Continuous wLeft) (hwRight : Continuous wRight)
    (hEq : ∀ z, wSum z = wLeft z + wRight z)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLp Ω hΩ wSum hwSum f =
      mulContLp Ω hΩ wLeft hwLeft f + mulContLp Ω hΩ wRight hwRight f := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLp_coeFn hΩ hwSum f,
    Lp.coeFn_add (mulContLp Ω hΩ wLeft hwLeft f) (mulContLp Ω hΩ wRight hwRight f),
    mulContLp_coeFn hΩ hwLeft f, mulContLp_coeFn hΩ hwRight f]
    with z hSum hAdd hLeft hRight
  rw [hSum, hEq z, hAdd, Pi.add_apply, hLeft, hRight, add_mul]

theorem mulContLp_const_mul_weight {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {wScaled w : ℝ × ℝ → ℝ} (c : ℝ) (hwScaled : Continuous wScaled) (hw : Continuous w)
    (hEq : ∀ z, wScaled z = c * w z) (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLp Ω hΩ wScaled hwScaled f =
      c • mulContLp Ω hΩ w hw f := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLp_coeFn hΩ hwScaled f,
    Lp.coeFn_smul c (mulContLp Ω hΩ w hw f), mulContLp_coeFn hΩ hw f]
    with z hMul hSmul hBase
  rw [hMul, hEq z, hSmul, Pi.smul_apply, hBase, smul_eq_mul, mul_assoc]

theorem mulContLp_mul_weight {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {wProd wLeft wRight : ℝ × ℝ → ℝ} (hwProd : Continuous wProd)
    (hwLeft : Continuous wLeft) (hwRight : Continuous wRight)
    (hEq : ∀ z, wProd z = wLeft z * wRight z)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLp Ω hΩ wProd hwProd f =
      mulContLp Ω hΩ wLeft hwLeft (mulContLp Ω hΩ wRight hwRight f) := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLp_coeFn hΩ hwProd f,
    mulContLp_coeFn hΩ hwLeft (mulContLp Ω hΩ wRight hwRight f),
    mulContLp_coeFn hΩ hwRight f]
    with z hProd hOuter hInner
  rw [hProd, hEq z, hOuter, hInner, mul_assoc]

theorem inner_mulContLp_selfAdjoint {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w)
    (f g : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪mulContLp Ω hΩ w hw f, g⟫ = ⟪f, mulContLp Ω hΩ w hw g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulContLp_coeFn hΩ hw f, mulContLp_coeFn hΩ hw g] with z hf hg
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hf, hg]
  ring

/-- Componentwise Leibniz formula for multiplying a 2-jet `f : JetL2 Ω` by a smooth weight
`w ∈ C^∞(ℝ²)`. -/
noncomputable def mulSmoothJetComp (Ω : Set (ℝ × ℝ)) (hΩ : Bornology.IsBounded Ω)
    (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ smoothOrder w) (f : JetL2 Ω) :
    DerivOrder → Lp ℝ 2 (volume.restrict Ω)
  | .u => mulContLp Ω hΩ w hw.continuous (f.ofLp .u)
  | .ux =>
    mulContLp Ω hΩ (dx w) (contDiff_dx hw).continuous (f.ofLp .u) +
      mulContLp Ω hΩ w hw.continuous (f.ofLp .ux)
  | .uy =>
    mulContLp Ω hΩ (dy w) (contDiff_dy hw).continuous (f.ofLp .u) +
      mulContLp Ω hΩ w hw.continuous (f.ofLp .uy)
  | .uxx =>
    mulContLp Ω hΩ (rawDeriv .uxx w) (contDiff_rawDeriv .uxx hw).continuous (f.ofLp .u) +
      (2 : ℝ) • mulContLp Ω hΩ (dx w) (contDiff_dx hw).continuous (f.ofLp .ux) +
      mulContLp Ω hΩ w hw.continuous (f.ofLp .uxx)
  | .uxy =>
    mulContLp Ω hΩ (rawDeriv .uxy w) (contDiff_rawDeriv .uxy hw).continuous (f.ofLp .u) +
      mulContLp Ω hΩ (dx w) (contDiff_dx hw).continuous (f.ofLp .uy) +
      mulContLp Ω hΩ (dy w) (contDiff_dy hw).continuous (f.ofLp .ux) +
      mulContLp Ω hΩ w hw.continuous (f.ofLp .uxy)
  | .uyy =>
    mulContLp Ω hΩ (rawDeriv .uyy w) (contDiff_rawDeriv .uyy hw).continuous (f.ofLp .u) +
      (2 : ℝ) • mulContLp Ω hΩ (dy w) (contDiff_dy hw).continuous (f.ofLp .uy) +
      mulContLp Ω hΩ w hw.continuous (f.ofLp .uyy)

/-- Smooth 2-jet multiplication operator on `JetL2 Ω`. -/
noncomputable def mulSmoothJet (Ω : Set (ℝ × ℝ)) (hΩ : Bornology.IsBounded Ω)
    (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ smoothOrder w) (f : JetL2 Ω) : JetL2 Ω :=
  WithLp.toLp 2 (mulSmoothJetComp Ω hΩ w hw f)

theorem continuous_mulSmoothJetComp (Ω : Set (ℝ × ℝ)) (hΩ : Bornology.IsBounded Ω)
    (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ smoothOrder w) (β : DerivOrder) :
    Continuous (fun f : JetL2 Ω => mulSmoothJetComp Ω hΩ w hw f β) := by
  have hMap (g : ℝ × ℝ → ℝ) (hg : Continuous g) (δ : DerivOrder) :
      Continuous (fun f : JetL2 Ω => mulContLp Ω hΩ g hg (f.ofLp δ)) :=
    (mulContLp Ω hΩ g hg).continuous.comp (continuous_ofLp_apply Ω δ)
  cases β with
  | u => exact hMap w hw.continuous .u
  | ux => exact (hMap (dx w) (contDiff_dx hw).continuous .u).add (hMap w hw.continuous .ux)
  | uy => exact (hMap (dy w) (contDiff_dy hw).continuous .u).add (hMap w hw.continuous .uy)
  | uxx =>
    exact ((hMap (rawDeriv .uxx w) (contDiff_rawDeriv .uxx hw).continuous .u).add
      ((hMap (dx w) (contDiff_dx hw).continuous .ux).const_smul (2 : ℝ))).add
      (hMap w hw.continuous .uxx)
  | uxy =>
    exact (((hMap (rawDeriv .uxy w) (contDiff_rawDeriv .uxy hw).continuous .u).add
      (hMap (dx w) (contDiff_dx hw).continuous .uy)).add
      (hMap (dy w) (contDiff_dy hw).continuous .ux)).add
      (hMap w hw.continuous .uxy)
  | uyy =>
    exact ((hMap (rawDeriv .uyy w) (contDiff_rawDeriv .uyy hw).continuous .u).add
      ((hMap (dy w) (contDiff_dy hw).continuous .uy).const_smul (2 : ℝ))).add
      (hMap w hw.continuous .uyy)

theorem continuous_mulSmoothJet (Ω : Set (ℝ × ℝ)) (hΩ : Bornology.IsBounded Ω)
    (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ smoothOrder w) :
    Continuous (mulSmoothJet Ω hΩ w hw) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (continuous_mulSmoothJetComp Ω hΩ w hw))

/-- Pointwise Leibniz identity for `rawDeriv β (w * g)` on smooth planar functions. -/
theorem rawDeriv_mul_smooth (β : DerivOrder) {w g : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ smoothOrder w) (hg : ContDiff ℝ smoothOrder g) (z : ℝ × ℝ) :
    rawDeriv β (fun p => w p * g p) z =
      match β with
      | .u => w z * g z
      | .ux => dx w z * g z + w z * dx g z
      | .uy => dy w z * g z + w z * dy g z
      | .uxx => rawDeriv .uxx w z * g z + 2 * (dx w z * dx g z) + w z * rawDeriv .uxx g z
      | .uxy =>
        rawDeriv .uxy w z * g z + dx w z * dy g z + dy w z * dx g z + w z * rawDeriv .uxy g z
      | .uyy => rawDeriv .uyy w z * g z + 2 * (dy w z * dy g z) + w z * rawDeriv .uyy g z := by
  have hdw := differentiable_of_smooth hw
  have hdg := differentiable_of_smooth hg
  have hdwx := differentiable_of_smooth (contDiff_dx hw)
  have hdgx := differentiable_of_smooth (contDiff_dx hg)
  have hdwy := differentiable_of_smooth (contDiff_dy hw)
  have hdgy := differentiable_of_smooth (contDiff_dy hg)
  have hdx_eq : dx (fun p => w p * g p) = fun p => dx w p * g p + w p * dx g p := by
    funext p; exact dx_mul hdw hdg p
  have hdy_eq : dy (fun p => w p * g p) = fun p => dy w p * g p + w p * dy g p := by
    funext p; exact dy_mul hdw hdg p
  cases β with
  | u => rfl
  | ux => exact congrFun hdx_eq z
  | uy => exact congrFun hdy_eq z
  | uxx =>
    change dx (dx (fun p => w p * g p)) z = _
    rw [hdx_eq,
      dx_add (f := fun p => dx w p * g p) (g := fun p => w p * dx g p)
        (hdwx.mul hdg) (hdw.mul hdgx)]
    dsimp only
    rw [dx_mul hdwx hdg z, dx_mul hdw hdgx z]
    dsimp only [rawDeriv]
    ring
  | uxy =>
    change dy (dx (fun p => w p * g p)) z = _
    rw [hdx_eq,
      dy_add (f := fun p => dx w p * g p) (g := fun p => w p * dx g p)
        (hdwx.mul hdg) (hdw.mul hdgx)]
    dsimp only
    rw [dy_mul hdwx hdg z, dy_mul hdw hdgx z]
    dsimp only [rawDeriv]
    ring
  | uyy =>
    change dy (dy (fun p => w p * g p)) z = _
    rw [hdy_eq,
      dy_add (f := fun p => dy w p * g p) (g := fun p => w p * dy g p)
        (hdwy.mul hdg) (hdw.mul hdgy)]
    dsimp only
    rw [dy_mul hdwy hdg z, dy_mul hdw hdgy z]
    dsimp only [rawDeriv]
    ring

theorem mulSmoothJet_smoothJetLp {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ smoothOrder w) (φ : SmoothCompactSupport Ω) :
    mulSmoothJet Ω hΩ w hw (smoothJetLp Ω φ) = smoothJetLp Ω (φ.mulSmooth hw) := by
  apply PiLp.ext
  intro β
  change mulSmoothJetComp Ω hΩ w hw (smoothJetLp Ω φ) β =
    ((φ.mulSmooth hw).memLp_rawDeriv β).toLp (rawDeriv β (φ.mulSmooth hw).toFun)
  rw [Lp.ext_iff]
  have hRhs := ((φ.mulSmooth hw).memLp_rawDeriv β).coeFn_toLp
  have hU := (φ.memLp_rawDeriv .u).coeFn_toLp
  have hUx := (φ.memLp_rawDeriv .ux).coeFn_toLp
  have hUy := (φ.memLp_rawDeriv .uy).coeFn_toLp
  have hUxx := (φ.memLp_rawDeriv .uxx).coeFn_toLp
  have hUxy := (φ.memLp_rawDeriv .uxy).coeFn_toLp
  have hUyy := (φ.memLp_rawDeriv .uyy).coeFn_toLp
  cases β with
  | u =>
    dsimp only [mulSmoothJetComp, smoothJetLp_apply]
    filter_upwards [mulContLp_coeFn hΩ hw.continuous ((φ.memLp_rawDeriv .u).toLp _), hU, hRhs]
      with z hm hu hr
    rw [hm, hu, hr]
    exact (rawDeriv_mul_smooth .u hw φ.smooth z).symm
  | ux =>
    dsimp only [mulSmoothJetComp, smoothJetLp_apply]
    filter_upwards [
      Lp.coeFn_add
        (mulContLp Ω hΩ (dx w) (contDiff_dx hw).continuous ((φ.memLp_rawDeriv .u).toLp _))
        (mulContLp Ω hΩ w hw.continuous ((φ.memLp_rawDeriv .ux).toLp _)),
      mulContLp_coeFn hΩ (contDiff_dx hw).continuous ((φ.memLp_rawDeriv .u).toLp _),
      mulContLp_coeFn hΩ hw.continuous ((φ.memLp_rawDeriv .ux).toLp _),
      hU, hUx, hRhs] with z hadd hmLeft hmRight hu hux hr
    rw [hadd, Pi.add_apply, hmLeft, hmRight, hu, hux, hr]
    exact (rawDeriv_mul_smooth .ux hw φ.smooth z).symm
  | uy =>
    dsimp only [mulSmoothJetComp, smoothJetLp_apply]
    filter_upwards [
      Lp.coeFn_add
        (mulContLp Ω hΩ (dy w) (contDiff_dy hw).continuous ((φ.memLp_rawDeriv .u).toLp _))
        (mulContLp Ω hΩ w hw.continuous ((φ.memLp_rawDeriv .uy).toLp _)),
      mulContLp_coeFn hΩ (contDiff_dy hw).continuous ((φ.memLp_rawDeriv .u).toLp _),
      mulContLp_coeFn hΩ hw.continuous ((φ.memLp_rawDeriv .uy).toLp _),
      hU, hUy, hRhs] with z hadd hmLeft hmRight hu huy hr
    rw [hadd, Pi.add_apply, hmLeft, hmRight, hu, huy, hr]
    exact (rawDeriv_mul_smooth .uy hw φ.smooth z).symm
  | uxx =>
    dsimp only [mulSmoothJetComp, smoothJetLp_apply]
    set tA := mulContLp Ω hΩ (rawDeriv .uxx w) (contDiff_rawDeriv .uxx hw).continuous
      ((φ.memLp_rawDeriv .u).toLp _)
    set tB := mulContLp Ω hΩ (dx w) (contDiff_dx hw).continuous ((φ.memLp_rawDeriv .ux).toLp _)
    set tC := mulContLp Ω hΩ w hw.continuous ((φ.memLp_rawDeriv .uxx).toLp _)
    filter_upwards [Lp.coeFn_add (tA + (2 : ℝ) • tB) tC, Lp.coeFn_add tA ((2 : ℝ) • tB),
      Lp.coeFn_smul (2 : ℝ) tB,
      mulContLp_coeFn hΩ (contDiff_rawDeriv .uxx hw).continuous ((φ.memLp_rawDeriv .u).toLp _),
      mulContLp_coeFn hΩ (contDiff_dx hw).continuous ((φ.memLp_rawDeriv .ux).toLp _),
      mulContLp_coeFn hΩ hw.continuous ((φ.memLp_rawDeriv .uxx).toLp _),
      hU, hUx, hUxx, hRhs] with z haddOuter haddInner hsmul hmA hmB hmC hu hux huxx hr
    rw [haddOuter, Pi.add_apply, haddInner, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
      hmA, hmB, hmC, hu, hux, huxx, hr]
    exact (rawDeriv_mul_smooth .uxx hw φ.smooth z).symm
  | uxy =>
    dsimp only [mulSmoothJetComp, smoothJetLp_apply]
    set tA := mulContLp Ω hΩ (rawDeriv .uxy w) (contDiff_rawDeriv .uxy hw).continuous
      ((φ.memLp_rawDeriv .u).toLp _)
    set tB := mulContLp Ω hΩ (dx w) (contDiff_dx hw).continuous ((φ.memLp_rawDeriv .uy).toLp _)
    set tC := mulContLp Ω hΩ (dy w) (contDiff_dy hw).continuous ((φ.memLp_rawDeriv .ux).toLp _)
    set tD := mulContLp Ω hΩ w hw.continuous ((φ.memLp_rawDeriv .uxy).toLp _)
    filter_upwards [Lp.coeFn_add (tA + tB + tC) tD, Lp.coeFn_add (tA + tB) tC,
      Lp.coeFn_add tA tB,
      mulContLp_coeFn hΩ (contDiff_rawDeriv .uxy hw).continuous ((φ.memLp_rawDeriv .u).toLp _),
      mulContLp_coeFn hΩ (contDiff_dx hw).continuous ((φ.memLp_rawDeriv .uy).toLp _),
      mulContLp_coeFn hΩ (contDiff_dy hw).continuous ((φ.memLp_rawDeriv .ux).toLp _),
      mulContLp_coeFn hΩ hw.continuous ((φ.memLp_rawDeriv .uxy).toLp _),
      hU, hUx, hUy, hUxy, hRhs]
      with z haddTop haddMid haddBot hmA hmB hmC hmD hu hux huy huxy hr
    rw [haddTop, Pi.add_apply, haddMid, Pi.add_apply, haddBot, Pi.add_apply,
      hmA, hmB, hmC, hmD, hu, hux, huy, huxy, hr]
    exact (rawDeriv_mul_smooth .uxy hw φ.smooth z).symm
  | uyy =>
    dsimp only [mulSmoothJetComp, smoothJetLp_apply]
    set tA := mulContLp Ω hΩ (rawDeriv .uyy w) (contDiff_rawDeriv .uyy hw).continuous
      ((φ.memLp_rawDeriv .u).toLp _)
    set tB := mulContLp Ω hΩ (dy w) (contDiff_dy hw).continuous ((φ.memLp_rawDeriv .uy).toLp _)
    set tC := mulContLp Ω hΩ w hw.continuous ((φ.memLp_rawDeriv .uyy).toLp _)
    filter_upwards [Lp.coeFn_add (tA + (2 : ℝ) • tB) tC, Lp.coeFn_add tA ((2 : ℝ) • tB),
      Lp.coeFn_smul (2 : ℝ) tB,
      mulContLp_coeFn hΩ (contDiff_rawDeriv .uyy hw).continuous ((φ.memLp_rawDeriv .u).toLp _),
      mulContLp_coeFn hΩ (contDiff_dy hw).continuous ((φ.memLp_rawDeriv .uy).toLp _),
      mulContLp_coeFn hΩ hw.continuous ((φ.memLp_rawDeriv .uyy).toLp _),
      hU, hUy, hUyy, hRhs] with z haddOuter haddInner hsmul hmA hmB hmC hu huy huyy hr
    rw [haddOuter, Pi.add_apply, haddInner, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
      hmA, hmB, hmC, hu, huy, huyy, hr]
    exact (rawDeriv_mul_smooth .uyy hw φ.smooth z).symm

/-- `H2Zero Ω` is closed under multiplication by any smooth function `w ∈ C^∞(ℝ²)` when `Ω` is
bounded. -/
theorem mulSmoothJet_mem_h2Zero {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ smoothOrder w) (u : H2Zero Ω) :
    mulSmoothJet Ω hΩ w hw u.1 ∈ H2Zero Ω := by
  have hsub : (H2Zero Ω : Set (JetL2 Ω)) ⊆
      {f : JetL2 Ω | mulSmoothJet Ω hΩ w hw f ∈ H2Zero Ω} := by
    apply closure_minimal
    · rintro _ ⟨φ, rfl⟩
      change mulSmoothJet Ω hΩ w hw (smoothJetLp Ω φ) ∈ H2Zero Ω
      rw [mulSmoothJet_smoothJetLp hΩ hw φ]
      exact smoothJetLp_mem_h2Zero Ω (φ.mulSmooth hw)
    · exact (Submodule.isClosed_topologicalClosure (smoothJetSubmodule Ω)).preimage
        (continuous_mulSmoothJet Ω hΩ w hw)
  exact hsub u.2

/-- Smooth multiplication operator restricted to `H2Zero Ω`. -/
noncomputable def mulSmoothH2 {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ smoothOrder w) (u : H2Zero Ω) : H2Zero Ω :=
  ⟨mulSmoothJet Ω hΩ w hw u.1, mulSmoothJet_mem_h2Zero hΩ hw u⟩

theorem mulSmoothH2_one {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω) (u : H2Zero Ω) :
    mulSmoothH2 hΩ (fun _ => (1 : ℝ)) contDiff_const u = u := by
  apply Subtype.ext
  revert u
  apply h2Zero_eq_of_smooth (continuous_mulSmoothJet Ω hΩ _ contDiff_const) continuous_id
  intro φ
  rw [mulSmoothJet_smoothJetLp hΩ contDiff_const φ]
  have hφ : φ.mulSmooth (w := fun _ => (1 : ℝ)) contDiff_const = φ := by
    cases φ
    simp [SmoothCompactSupport.mulSmooth]
  rw [hφ, id_eq]

theorem mulSmoothH2_congr_weight {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {wLeft wRight : ℝ × ℝ → ℝ}
    (hwLeft : ContDiff ℝ smoothOrder wLeft) (hwRight : ContDiff ℝ smoothOrder wRight)
    (heq : ∀ z, wLeft z = wRight z) (u : H2Zero Ω) :
    mulSmoothH2 hΩ wLeft hwLeft u = mulSmoothH2 hΩ wRight hwRight u := by
  apply Subtype.ext
  revert u
  apply h2Zero_eq_of_smooth (continuous_mulSmoothJet Ω hΩ wLeft hwLeft)
    (continuous_mulSmoothJet Ω hΩ wRight hwRight)
  intro φ
  rw [mulSmoothJet_smoothJetLp hΩ hwLeft φ, mulSmoothJet_smoothJetLp hΩ hwRight φ]
  have hφ : φ.mulSmooth hwLeft = φ.mulSmooth hwRight := by
    cases φ
    simp only [SmoothCompactSupport.mulSmooth, SmoothCompactSupport.mk.injEq]
    funext z
    rw [heq z]
  rw [hφ]

theorem mulSmoothH2_add_weight {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {wLeft wRight : ℝ × ℝ → ℝ}
    (hwLeft : ContDiff ℝ smoothOrder wLeft) (hwRight : ContDiff ℝ smoothOrder wRight)
    (u : H2Zero Ω) :
    mulSmoothH2 hΩ (fun z => wLeft z + wRight z) (hwLeft.add hwRight) u =
      mulSmoothH2 hΩ wLeft hwLeft u + mulSmoothH2 hΩ wRight hwRight u := by
  apply Subtype.ext
  change mulSmoothJet Ω hΩ (fun z => wLeft z + wRight z) (hwLeft.add hwRight) u.1 =
    (fun f => mulSmoothJet Ω hΩ wLeft hwLeft f + mulSmoothJet Ω hΩ wRight hwRight f) u.1
  revert u
  apply h2Zero_eq_of_smooth
    (continuous_mulSmoothJet Ω hΩ _ (hwLeft.add hwRight))
    ((continuous_mulSmoothJet Ω hΩ wLeft hwLeft).add (continuous_mulSmoothJet Ω hΩ wRight hwRight))
  intro φ
  dsimp only [Pi.add_apply]
  rw [mulSmoothJet_smoothJetLp hΩ (w := fun z => wLeft z + wRight z) (hwLeft.add hwRight) φ,
    mulSmoothJet_smoothJetLp hΩ hwLeft φ, mulSmoothJet_smoothJetLp hΩ hwRight φ,
    ← smoothJetLp_add Ω (φ.mulSmooth hwLeft) (φ.mulSmooth hwRight)]
  have hφ : φ.mulSmooth (w := fun z => wLeft z + wRight z) (hwLeft.add hwRight) =
      (φ.mulSmooth hwLeft).add (φ.mulSmooth hwRight) := by
    cases φ
    simp only [SmoothCompactSupport.mulSmooth, SmoothCompactSupport.add,
      SmoothCompactSupport.mk.injEq]
    funext z
    exact add_mul _ _ _
  rw [hφ]

theorem mulSmoothH2_const_mul_weight {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (c : ℝ) {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ smoothOrder w) (u : H2Zero Ω) :
    mulSmoothH2 hΩ (fun z => c * w z) (contDiff_const.mul hw) u =
      c • mulSmoothH2 hΩ w hw u := by
  apply Subtype.ext
  change mulSmoothJet Ω hΩ (fun z => c * w z) (contDiff_const.mul hw) u.1 =
    (fun f => c • mulSmoothJet Ω hΩ w hw f) u.1
  revert u
  apply h2Zero_eq_of_smooth
    (continuous_mulSmoothJet Ω hΩ _ (contDiff_const.mul hw))
    ((continuous_mulSmoothJet Ω hΩ w hw).const_smul c)
  intro φ
  dsimp only [Pi.smul_apply]
  rw [mulSmoothJet_smoothJetLp hΩ (w := fun z => c * w z) (contDiff_const.mul hw) φ,
    mulSmoothJet_smoothJetLp hΩ hw φ, ← smoothJetLp_smul Ω c (φ.mulSmooth hw)]
  have hφ : φ.mulSmooth (w := fun z => c * w z) (contDiff_const.mul hw) =
      (φ.mulSmooth hw).smul c := by
    cases φ
    simp only [SmoothCompactSupport.mulSmooth, SmoothCompactSupport.smul,
      SmoothCompactSupport.mk.injEq]
    funext z
    exact mul_assoc _ _ _
  rw [hφ]

theorem mulSmoothH2_smul_right {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ smoothOrder w) (c : ℝ) (u : H2Zero Ω) :
    mulSmoothH2 hΩ w hw (c • u) = c • mulSmoothH2 hΩ w hw u := by
  apply Subtype.ext
  change (fun f => mulSmoothJet Ω hΩ w hw (c • f)) u.1 =
    (fun f => c • mulSmoothJet Ω hΩ w hw f) u.1
  revert u
  apply h2Zero_eq_of_smooth
    ((continuous_mulSmoothJet Ω hΩ w hw).comp (continuous_id.const_smul c))
    ((continuous_mulSmoothJet Ω hΩ w hw).const_smul c)
  intro φ
  dsimp only [Function.comp_apply, Pi.smul_apply, id_eq]
  rw [← smoothJetLp_smul Ω c φ, mulSmoothJet_smoothJetLp hΩ hw (φ.smul c),
    mulSmoothJet_smoothJetLp hΩ hw φ, ← smoothJetLp_smul Ω c (φ.mulSmooth hw)]
  have hφ : (φ.smul c).mulSmooth hw = (φ.mulSmooth hw).smul c := by
    cases φ
    simp only [SmoothCompactSupport.mulSmooth, SmoothCompactSupport.smul,
      SmoothCompactSupport.mk.injEq]
    funext z
    dsimp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hφ]

/-! ### Part 2: Similarity frames, radical quadrupole rotation, and scaled directional 2-jets -/

/-- Affine planar similarity coordinate frame
$\tilde{x}(z) = s (e_{X,1} z_1 + e_{X,2} z_2) - p_X$,
$\tilde{y}(z) = s (e_{Y,1} z_1 + e_{Y,2} z_2) - p_Y$. -/
structure SimilarityFrame where
  scale : ℝ
  scale_pos : 0 < scale
  eX : ℝ × ℝ
  eY : ℝ × ℝ
  norm_eX : eX.1 * eX.1 + eX.2 * eX.2 = 1
  norm_eY : eY.1 * eY.1 + eY.2 * eY.2 = 1
  orth_eXeY : eX.1 * eY.1 + eX.2 * eY.2 = 0
  shiftX : ℝ
  shiftY : ℝ

namespace SimilarityFrame

theorem col_fst_sq (F : SimilarityFrame) : F.eX.1 ^ 2 + F.eY.1 ^ 2 = 1 := by
  linear_combination
    (F.eX.1 * F.eY.1 - F.eX.2 * F.eY.2) * F.orth_eXeY +
    F.eY.2 ^ 2 * F.norm_eX +
    (1 - F.eX.1 ^ 2) * F.norm_eY

theorem col_snd_sq (F : SimilarityFrame) : F.eX.2 ^ 2 + F.eY.2 ^ 2 = 1 := by
  linear_combination F.norm_eX + F.norm_eY - F.col_fst_sq

theorem col_cross (F : SimilarityFrame) : F.eX.1 * F.eX.2 + F.eY.1 * F.eY.2 = 0 := by
  have hsq : (F.eX.1 * F.eX.2 + F.eY.1 * F.eY.2) ^ 2 = 0 := by
    linear_combination
      (F.eX.2 ^ 2 + F.eY.2 ^ 2) * F.col_fst_sq +
      F.col_snd_sq -
      (F.eY.1 * F.eY.1 + F.eY.2 * F.eY.2) * F.norm_eX -
      F.norm_eY +
      (F.eX.1 * F.eY.1 + F.eX.2 * F.eY.2) * F.orth_eXeY
  exact sq_eq_zero_iff.mp hsq

end SimilarityFrame

/-- Purely algebraic half-angle rotation: for any $(A, B) \in \mathbb{R}^2$, there exist
$(c, \sigma) \in \mathbb{R}^2$ with $c^2 + \sigma^2 = 1$ and
$(c^2 - \sigma^2) A + (2 c \sigma) B = 0$. -/
theorem exists_rotation_killing_quadrupole (quadCos quadSin : ℝ) :
    ∃ rotCos rotSin : ℝ,
      rotCos ^ 2 + rotSin ^ 2 = 1 ∧
      (rotCos ^ 2 - rotSin ^ 2) * quadCos + (2 * rotCos * rotSin) * quadSin = 0 := by
  set radSq : ℝ := quadCos ^ 2 + quadSin ^ 2
  have hRadNonneg : 0 ≤ radSq := by positivity
  rcases eq_or_lt_of_le hRadNonneg with hZero | hPos
  · have hA : quadCos = 0 := by nlinarith [sq_nonneg quadCos, sq_nonneg quadSin, hZero.symm]
    have hB : quadSin = 0 := by nlinarith [sq_nonneg quadCos, sq_nonneg quadSin, hZero.symm]
    exact ⟨1, 0, by norm_num, by simp [hA, hB]⟩
  · set rad : ℝ := Real.sqrt radSq
    have hRadPos : 0 < rad := Real.sqrt_pos.mpr hPos
    have hRadSq : rad ^ 2 = radSq := Real.sq_sqrt hRadNonneg
    set alpha : ℝ := -quadSin / rad
    set beta : ℝ := quadCos / rad
    have hUnit : alpha ^ 2 + beta ^ 2 = 1 := by
      dsimp only [alpha, beta]
      field_simp [hRadPos.ne']
      linarith [hRadSq]
    have hPlusNonneg : 0 ≤ (1 + alpha) / 2 := by nlinarith [sq_nonneg (alpha + 1), sq_nonneg beta]
    have hMinusNonneg : 0 ≤ (1 - alpha) / 2 := by nlinarith [sq_nonneg (alpha - 1), sq_nonneg beta]
    set rotCos : ℝ := Real.sqrt ((1 + alpha) / 2)
    set rotSinMag : ℝ := Real.sqrt ((1 - alpha) / 2)
    set rotSin : ℝ := if 0 ≤ beta then rotSinMag else -rotSinMag
    have hCosSq : rotCos ^ 2 = (1 + alpha) / 2 := Real.sq_sqrt hPlusNonneg
    have hSinMagSq : rotSinMag ^ 2 = (1 - alpha) / 2 := Real.sq_sqrt hMinusNonneg
    have hSinSq : rotSin ^ 2 = (1 - alpha) / 2 := by
      dsimp only [rotSin]
      split_ifs <;> simp [hSinMagSq]
    have hNorm : rotCos ^ 2 + rotSin ^ 2 = 1 := by linarith
    have hDiff : rotCos ^ 2 - rotSin ^ 2 = alpha := by linarith
    have hSqrtFour : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hProdMag : rotCos * rotSinMag = Real.sqrt (beta ^ 2) / 2 := by
      have hMul : ((1 + alpha) / 2) * ((1 - alpha) / 2) = beta ^ 2 / 4 := by linarith [hUnit]
      calc rotCos * rotSinMag
          = Real.sqrt (((1 + alpha) / 2) * ((1 - alpha) / 2)) :=
            (Real.sqrt_mul hPlusNonneg _).symm
        _ = Real.sqrt (beta ^ 2 / 4) := by rw [hMul]
        _ = Real.sqrt (beta ^ 2) / Real.sqrt 4 := Real.sqrt_div (sq_nonneg beta) 4
        _ = Real.sqrt (beta ^ 2) / 2 := by rw [hSqrtFour]
    have hTwoProd : 2 * rotCos * rotSin = beta := by
      rw [Real.sqrt_sq_eq_abs] at hProdMag
      dsimp only [rotSin]
      by_cases hBeta : 0 ≤ beta
      · simp only [hBeta, ↓reduceIte, abs_of_nonneg hBeta] at hProdMag ⊢
        linarith
      · push Not at hBeta
        simp only [not_le.mpr hBeta, ↓reduceIte, abs_of_neg hBeta] at hProdMag ⊢
        linarith
    refine ⟨rotCos, rotSin, hNorm, ?_⟩
    rw [hDiff, hTwoProd]
    dsimp only [alpha, beta]
    field_simp [hRadPos.ne']
    ring

/-- Normalized first affine coordinate $\tilde{x}(z) = s (e_{X,1} z_1 + e_{X,2} z_2) - p_X$. -/
def frameX (F : SimilarityFrame) (z : ℝ × ℝ) : ℝ :=
  F.scale * (F.eX.1 * z.1 + F.eX.2 * z.2) - F.shiftX

/-- Normalized second affine coordinate $\tilde{y}(z) = s (e_{Y,1} z_1 + e_{Y,2} z_2) - p_Y$. -/
def frameY (F : SimilarityFrame) (z : ℝ × ℝ) : ℝ :=
  F.scale * (F.eY.1 * z.1 + F.eY.2 * z.2) - F.shiftY

/-- Normalized monomial $\tilde{x}(z)^a \tilde{y}(z)^b$. -/
def frameMono (F : SimilarityFrame) (a b : Nat) (z : ℝ × ℝ) : ℝ :=
  (frameX F z) ^ a * (frameY F z) ^ b

theorem contDiff_frameX (F : SimilarityFrame) : ContDiff ℝ smoothOrder (frameX F) := by
  unfold frameX
  exact (contDiff_const.mul ((contDiff_const.mul contDiff_fst).add
    (contDiff_const.mul contDiff_snd))).sub contDiff_const

theorem contDiff_frameY (F : SimilarityFrame) : ContDiff ℝ smoothOrder (frameY F) := by
  unfold frameY
  exact (contDiff_const.mul ((contDiff_const.mul contDiff_fst).add
    (contDiff_const.mul contDiff_snd))).sub contDiff_const

theorem contDiff_frameMono (F : SimilarityFrame) (a b : Nat) :
    ContDiff ℝ smoothOrder (frameMono F a b) :=
  ((contDiff_frameX F).pow a).mul ((contDiff_frameY F).pow b)

theorem continuous_frameMono (F : SimilarityFrame) (a b : Nat) :
    Continuous (frameMono F a b) :=
  (contDiff_frameMono F a b).continuous

/-- Scaled directional derivative $\tilde{\partial}_{\mathrm{dir}} g$ (`false` for $\tilde{x}$,
`true` for $\tilde{y}$). -/
noncomputable def frameDirDeriv (F : SimilarityFrame) (dir : Bool)
    (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if !dir then
    F.scale⁻¹ * (F.eX.1 * dx g z + F.eX.2 * dy g z)
  else
    F.scale⁻¹ * (F.eY.1 * dx g z + F.eY.2 * dy g z)

theorem contDiff_frameDirDeriv (F : SimilarityFrame) (dir : Bool)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (frameDirDeriv F dir g) := by
  cases dir
  · change ContDiff ℝ smoothOrder (fun z => F.scale⁻¹ * (F.eX.1 * dx g z + F.eX.2 * dy g z))
    exact contDiff_const.mul
      ((contDiff_const.mul (contDiff_dx hg)).add (contDiff_const.mul (contDiff_dy hg)))
  · change ContDiff ℝ smoothOrder (fun z => F.scale⁻¹ * (F.eY.1 * dx g z + F.eY.2 * dy g z))
    exact contDiff_const.mul
      ((contDiff_const.mul (contDiff_dx hg)).add (contDiff_const.mul (contDiff_dy hg)))

theorem frameDirDeriv_const (F : SimilarityFrame) (dir : Bool) (c : ℝ) (z : ℝ × ℝ) :
    frameDirDeriv F dir (fun _ => c) z = 0 := by
  cases dir <;> simp [frameDirDeriv, dx_const, dy_const]

theorem frameDirDeriv_add (F : SimilarityFrame) (dir : Bool) {f g : ℝ × ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℝ × ℝ) :
    frameDirDeriv F dir (fun p => f p + g p) z =
      frameDirDeriv F dir f z + frameDirDeriv F dir g z := by
  have hdx := congrFun (dx_add hf hg) z
  have hdy := congrFun (dy_add hf hg) z
  cases dir <;> simp only [frameDirDeriv, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] <;> rw [hdx, hdy] <;> ring

theorem frameDirDeriv_sub (F : SimilarityFrame) (dir : Bool) {f g : ℝ × ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℝ × ℝ) :
    frameDirDeriv F dir (fun p => f p - g p) z =
      frameDirDeriv F dir f z - frameDirDeriv F dir g z := by
  have hdx := congrFun (dx_sub hf hg) z
  have hdy := congrFun (dy_sub hf hg) z
  cases dir <;> simp only [frameDirDeriv, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] <;> rw [hdx, hdy] <;> ring

theorem frameDirDeriv_const_mul (F : SimilarityFrame) (dir : Bool) (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : Differentiable ℝ f) (z : ℝ × ℝ) :
    frameDirDeriv F dir (fun p => c * f p) z = c * frameDirDeriv F dir f z := by
  have hdx := congrFun (dx_const_mul c hf) z
  have hdy := congrFun (dy_const_mul c hf) z
  cases dir <;> simp only [frameDirDeriv, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] <;> rw [hdx, hdy] <;> ring

theorem frameDirDeriv_mul (F : SimilarityFrame) (dir : Bool) {f g : ℝ × ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℝ × ℝ) :
    frameDirDeriv F dir (fun p => f p * g p) z =
      frameDirDeriv F dir f z * g z + f z * frameDirDeriv F dir g z := by
  have hdx := dx_mul hf hg z
  have hdy := dy_mul hf hg z
  cases dir <;> simp only [frameDirDeriv, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] <;> rw [hdx, hdy] <;> ring

theorem dx_frameX (F : SimilarityFrame) : dx (frameX F) = fun _ => F.scale * F.eX.1 := by
  unfold frameX
  have hLin : Differentiable ℝ (fun z : ℝ × ℝ => F.eX.1 * z.1 + F.eX.2 * z.2) :=
    (differentiable_fst.const_mul F.eX.1).add (differentiable_snd.const_mul F.eX.2)
  rw [dx_sub (hLin.const_mul F.scale) (differentiable_const F.shiftX),
    dx_const_mul F.scale hLin,
    dx_add (differentiable_fst.const_mul F.eX.1) (differentiable_snd.const_mul F.eX.2),
    dx_const_mul F.eX.1 differentiable_fst, dx_const_mul F.eX.2 differentiable_snd,
    dx_fst, dx_snd, dx_const]
  funext _; ring

theorem dy_frameX (F : SimilarityFrame) : dy (frameX F) = fun _ => F.scale * F.eX.2 := by
  unfold frameX
  have hLin : Differentiable ℝ (fun z : ℝ × ℝ => F.eX.1 * z.1 + F.eX.2 * z.2) :=
    (differentiable_fst.const_mul F.eX.1).add (differentiable_snd.const_mul F.eX.2)
  rw [dy_sub (hLin.const_mul F.scale) (differentiable_const F.shiftX),
    dy_const_mul F.scale hLin,
    dy_add (differentiable_fst.const_mul F.eX.1) (differentiable_snd.const_mul F.eX.2),
    dy_const_mul F.eX.1 differentiable_fst, dy_const_mul F.eX.2 differentiable_snd,
    dy_fst, dy_snd, dy_const]
  funext _; ring

theorem dx_frameY (F : SimilarityFrame) : dx (frameY F) = fun _ => F.scale * F.eY.1 := by
  unfold frameY
  have hLin : Differentiable ℝ (fun z : ℝ × ℝ => F.eY.1 * z.1 + F.eY.2 * z.2) :=
    (differentiable_fst.const_mul F.eY.1).add (differentiable_snd.const_mul F.eY.2)
  rw [dx_sub (hLin.const_mul F.scale) (differentiable_const F.shiftY),
    dx_const_mul F.scale hLin,
    dx_add (differentiable_fst.const_mul F.eY.1) (differentiable_snd.const_mul F.eY.2),
    dx_const_mul F.eY.1 differentiable_fst, dx_const_mul F.eY.2 differentiable_snd,
    dx_fst, dx_snd, dx_const]
  funext _; ring

theorem dy_frameY (F : SimilarityFrame) : dy (frameY F) = fun _ => F.scale * F.eY.2 := by
  unfold frameY
  have hLin : Differentiable ℝ (fun z : ℝ × ℝ => F.eY.1 * z.1 + F.eY.2 * z.2) :=
    (differentiable_fst.const_mul F.eY.1).add (differentiable_snd.const_mul F.eY.2)
  rw [dy_sub (hLin.const_mul F.scale) (differentiable_const F.shiftY),
    dy_const_mul F.scale hLin,
    dy_add (differentiable_fst.const_mul F.eY.1) (differentiable_snd.const_mul F.eY.2),
    dy_const_mul F.eY.1 differentiable_fst, dy_const_mul F.eY.2 differentiable_snd,
    dy_fst, dy_snd, dy_const]
  funext _; ring

theorem frameDirDeriv_frameX (F : SimilarityFrame) (dir : Bool) (z : ℝ × ℝ) :
    frameDirDeriv F dir (frameX F) z = if !dir then 1 else 0 := by
  have hs : F.scale ≠ 0 := F.scale_pos.ne'
  cases dir
  · dsimp only [frameDirDeriv, Bool.not_false, ↓reduceIte]
    rw [dx_frameX, dy_frameX]
    calc F.scale⁻¹ * (F.eX.1 * (F.scale * F.eX.1) + F.eX.2 * (F.scale * F.eX.2))
        = (F.scale⁻¹ * F.scale) * (F.eX.1 * F.eX.1 + F.eX.2 * F.eX.2) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hs, F.norm_eX, one_mul]
  · dsimp only [frameDirDeriv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [dx_frameX, dy_frameX]
    calc F.scale⁻¹ * (F.eY.1 * (F.scale * F.eX.1) + F.eY.2 * (F.scale * F.eX.2))
        = (F.scale⁻¹ * F.scale) * (F.eX.1 * F.eY.1 + F.eX.2 * F.eY.2) := by ring
      _ = 0 := by rw [F.orth_eXeY, mul_zero]

theorem frameDirDeriv_frameY (F : SimilarityFrame) (dir : Bool) (z : ℝ × ℝ) :
    frameDirDeriv F dir (frameY F) z = if dir then 1 else 0 := by
  have hs : F.scale ≠ 0 := F.scale_pos.ne'
  cases dir
  · dsimp only [frameDirDeriv, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [dx_frameY, dy_frameY]
    calc F.scale⁻¹ * (F.eX.1 * (F.scale * F.eY.1) + F.eX.2 * (F.scale * F.eY.2))
        = (F.scale⁻¹ * F.scale) * (F.eX.1 * F.eY.1 + F.eX.2 * F.eY.2) := by ring
      _ = 0 := by rw [F.orth_eXeY, mul_zero]
  · dsimp only [frameDirDeriv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [dx_frameY, dy_frameY]
    calc F.scale⁻¹ * (F.eY.1 * (F.scale * F.eY.1) + F.eY.2 * (F.scale * F.eY.2))
        = (F.scale⁻¹ * F.scale) * (F.eY.1 * F.eY.1 + F.eY.2 * F.eY.2) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hs, F.norm_eY, one_mul]

theorem frameDirDeriv_pow {F : SimilarityFrame} {dir : Bool} {g : ℝ × ℝ → ℝ}
    (hg : Differentiable ℝ g) :
    ∀ (m : Nat) (z : ℝ × ℝ),
      frameDirDeriv F dir (fun p => (g p) ^ m) z =
        if m = 0 then 0 else (m : ℝ) * (g z) ^ (m - 1) * frameDirDeriv F dir g z
  | 0, z => by
    simp [pow_zero, frameDirDeriv_const]
  | m + 1, z => by
    have hpow : Differentiable ℝ (fun p => (g p) ^ m) := hg.pow m
    have hstep : frameDirDeriv F dir (fun p => (g p) ^ (m + 1)) z =
        frameDirDeriv F dir (fun p => (g p) ^ m * g p) z := by
      simp only [pow_succ]
    rw [hstep, frameDirDeriv_mul F dir hpow hg z, frameDirDeriv_pow hg m z]
    cases m with
    | zero =>
      simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      push_cast
      rw [pow_succ (g z) k]
      ring

theorem frameDirDeriv_frameMono (F : SimilarityFrame) (dir : Bool) (a b : Nat) (z : ℝ × ℝ) :
    frameDirDeriv F dir (frameMono F a b) z =
      if !dir then
        if a = 0 then 0 else (a : ℝ) * frameMono F (a - 1) b z
      else
        if b = 0 then 0 else (b : ℝ) * frameMono F a (b - 1) z := by
  have hdX := differentiable_of_smooth (contDiff_frameX F)
  have hdY := differentiable_of_smooth (contDiff_frameY F)
  unfold frameMono
  rw [frameDirDeriv_mul F dir (f := fun p => (frameX F p) ^ a) (g := fun p => (frameY F p) ^ b) (hdX.pow a) (hdY.pow b) z,
    frameDirDeriv_pow hdX a z, frameDirDeriv_pow hdY b z,
    frameDirDeriv_frameX F dir z, frameDirDeriv_frameY F dir z]
  cases dir
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one]
    split_ifs <;> ring
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one]
    split_ifs <;> ring

/-- Integral over $\Omega$ of a scaled directional derivative vanishes for every smooth compactly
supported $\Psi$ with `tsupport Ψ ⊆ Ω`. -/
theorem setIntegral_frameDirDeriv_eq_zero {Ω : Set (ℝ × ℝ)} (F : SimilarityFrame) (dir : Bool)
    {Ψ : ℝ × ℝ → ℝ} (hsmooth : ContDiff ℝ smoothOrder Ψ)
    (hcomp : HasCompactSupport Ψ) (hsub : tsupport Ψ ⊆ Ω) :
    ∫ z in Ω, frameDirDeriv F dir Ψ z = 0 := by
  have hIntX : IntegrableOn (dx Ψ) Ω volume :=
    ((contDiff_dx hsmooth).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dx hcomp)).integrableOn
  have hIntY : IntegrableOn (dy Ψ) Ω volume :=
    ((contDiff_dy hsmooth).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dy hcomp)).integrableOn
  have hZeroX : ∫ z in Ω, dx Ψ z = 0 := setIntegral_dx_eq_zero hsmooth hcomp hsub
  have hZeroY : ∫ z in Ω, dy Ψ z = 0 := setIntegral_dy_eq_zero hsmooth hcomp hsub
  cases dir
  · simp only [frameDirDeriv, Bool.not_false, ↓reduceIte]
    rw [integral_const_mul, integral_add (hIntX.const_mul F.eX.1) (hIntY.const_mul F.eX.2),
      integral_const_mul, integral_const_mul, hZeroX, hZeroY]
    ring
  · simp only [frameDirDeriv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [integral_const_mul, integral_add (hIntX.const_mul F.eY.1) (hIntY.const_mul F.eY.2),
      integral_const_mul, integral_const_mul, hZeroX, hZeroY]
    ring

/-- Pointwise directional 2-jet components $\tilde{\partial}^\beta g$ on smooth functions. -/
noncomputable def frameRawDeriv (F : SimilarityFrame) :
    DerivOrder → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | .u => fun g => g
  | .ux => fun g z => F.scale⁻¹ * (F.eX.1 * dx g z + F.eX.2 * dy g z)
  | .uy => fun g z => F.scale⁻¹ * (F.eY.1 * dx g z + F.eY.2 * dy g z)
  | .uxx => fun g z =>
    (F.scale⁻¹ ^ 2) * (F.eX.1 ^ 2 * rawDeriv .uxx g z +
      2 * F.eX.1 * F.eX.2 * rawDeriv .uxy g z + F.eX.2 ^ 2 * rawDeriv .uyy g z)
  | .uxy => fun g z =>
    (F.scale⁻¹ ^ 2) * (F.eX.1 * F.eY.1 * rawDeriv .uxx g z +
      (F.eX.1 * F.eY.2 + F.eX.2 * F.eY.1) * rawDeriv .uxy g z +
      F.eX.2 * F.eY.2 * rawDeriv .uyy g z)
  | .uyy => fun g z =>
    (F.scale⁻¹ ^ 2) * (F.eY.1 ^ 2 * rawDeriv .uxx g z +
      2 * F.eY.1 * F.eY.2 * rawDeriv .uxy g z + F.eY.2 ^ 2 * rawDeriv .uyy g z)

theorem contDiff_frameRawDeriv (F : SimilarityFrame) (β : DerivOrder)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (frameRawDeriv F β g) := by
  cases β with
  | u => exact hg
  | ux =>
    exact contDiff_const.mul
      ((contDiff_const.mul (contDiff_dx hg)).add (contDiff_const.mul (contDiff_dy hg)))
  | uy =>
    exact contDiff_const.mul
      ((contDiff_const.mul (contDiff_dx hg)).add (contDiff_const.mul (contDiff_dy hg)))
  | uxx =>
    exact contDiff_const.mul
      (((contDiff_const.mul (contDiff_rawDeriv .uxx hg)).add
        (contDiff_const.mul (contDiff_rawDeriv .uxy hg))).add
        (contDiff_const.mul (contDiff_rawDeriv .uyy hg)))
  | uxy =>
    exact contDiff_const.mul
      (((contDiff_const.mul (contDiff_rawDeriv .uxx hg)).add
        (contDiff_const.mul (contDiff_rawDeriv .uxy hg))).add
        (contDiff_const.mul (contDiff_rawDeriv .uyy hg)))
  | uyy =>
    exact contDiff_const.mul
      (((contDiff_const.mul (contDiff_rawDeriv .uxx hg)).add
        (contDiff_const.mul (contDiff_rawDeriv .uxy hg))).add
        (contDiff_const.mul (contDiff_rawDeriv .uyy hg)))

theorem hasCompactSupport_frameRawDeriv (F : SimilarityFrame) (β : DerivOrder)
    {g : ℝ × ℝ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (frameRawDeriv F β g) := by
  apply HasCompactSupport.intro hg.isCompact
  intro z hz
  have hOut : z ∉ tsupport g := hz
  have hZero (δ : DerivOrder) : rawDeriv δ g z = 0 :=
    apply_eq_zero_of_nmem_tsupport (fun hMem => hOut (tsupport_rawDeriv_subset δ g hMem))
  cases β with
  | u => exact hZero .u
  | ux => change F.scale⁻¹ * (F.eX.1 * rawDeriv .ux g z + F.eX.2 * rawDeriv .uy g z) = 0; simp [hZero]
  | uy => change F.scale⁻¹ * (F.eY.1 * rawDeriv .ux g z + F.eY.2 * rawDeriv .uy g z) = 0; simp [hZero]
  | uxx => dsimp only [frameRawDeriv]; simp [hZero]
  | uxy => dsimp only [frameRawDeriv]; simp [hZero]
  | uyy => dsimp only [frameRawDeriv]; simp [hZero]

theorem tsupport_frameRawDeriv_subset (F : SimilarityFrame) (β : DerivOrder) (g : ℝ × ℝ → ℝ) :
    tsupport (frameRawDeriv F β g) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport g)
  intro z hz
  rw [Function.mem_support] at hz
  by_contra hOut
  apply hz
  have hZero (δ : DerivOrder) : rawDeriv δ g z = 0 :=
    apply_eq_zero_of_nmem_tsupport (fun hMem => hOut (tsupport_rawDeriv_subset δ g hMem))
  cases β with
  | u => exact hZero .u
  | ux => change F.scale⁻¹ * (F.eX.1 * rawDeriv .ux g z + F.eX.2 * rawDeriv .uy g z) = 0; simp [hZero]
  | uy => change F.scale⁻¹ * (F.eY.1 * rawDeriv .ux g z + F.eY.2 * rawDeriv .uy g z) = 0; simp [hZero]
  | uxx => dsimp only [frameRawDeriv]; simp [hZero]
  | uxy => dsimp only [frameRawDeriv]; simp [hZero]
  | uyy => dsimp only [frameRawDeriv]; simp [hZero]

/-- Differentiating a low-order `frameRawDeriv` in direction `dir` raises the derivative symbol by
`raiseDir` (using Schwarz symmetry `dx (dy g) = dy (dx g)`). -/
theorem frameDirDeriv_frameRawDeriv (F : SimilarityFrame) (dir : Bool) (β : DerivOrder)
    (hlow : β.isLowOrder = true) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ smoothOrder g) (z : ℝ × ℝ) :
    frameDirDeriv F dir (frameRawDeriv F β g) z = frameRawDeriv F (β.raiseDir dir) g z := by
  have hdx := differentiable_of_smooth (contDiff_dx hg)
  have hdy := differentiable_of_smooth (contDiff_dy hg)
  have hSchwarz : dx (dy g) z = rawDeriv .uxy g z := congrFun (dx_dy_eq_dy_dx hg) z
  cases β with
  | u =>
    cases dir <;> rfl
  | ux =>
    have hLin : Differentiable ℝ (fun p => F.eX.1 * dx g p + F.eX.2 * dy g p) :=
      (hdx.const_mul F.eX.1).add (hdy.const_mul F.eX.2)
    have hDxUx : dx (frameRawDeriv F .ux g) z =
        F.scale⁻¹ * (F.eX.1 * rawDeriv .uxx g z + F.eX.2 * rawDeriv .uxy g z) := by
      dsimp only [frameRawDeriv]
      rw [congrFun (dx_const_mul F.scale⁻¹ hLin) z,
        congrFun (dx_add (hdx.const_mul F.eX.1) (hdy.const_mul F.eX.2)) z,
        congrFun (dx_const_mul F.eX.1 hdx) z, congrFun (dx_const_mul F.eX.2 hdy) z, hSchwarz]
      rfl
    have hDyUx : dy (frameRawDeriv F .ux g) z =
        F.scale⁻¹ * (F.eX.1 * rawDeriv .uxy g z + F.eX.2 * rawDeriv .uyy g z) := by
      dsimp only [frameRawDeriv]
      rw [congrFun (dy_const_mul F.scale⁻¹ hLin) z,
        congrFun (dy_add (hdx.const_mul F.eX.1) (hdy.const_mul F.eX.2)) z,
        congrFun (dy_const_mul F.eX.1 hdx) z, congrFun (dy_const_mul F.eX.2 hdy) z]
      rfl
    cases dir
    · simp only [frameDirDeriv, Bool.not_false, ↓reduceIte, DerivOrder.raiseDir]
      rw [hDxUx, hDyUx]; dsimp only [frameRawDeriv]; ring
    · simp only [frameDirDeriv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        DerivOrder.raiseDir]
      rw [hDxUx, hDyUx]; dsimp only [frameRawDeriv]; ring
  | uy =>
    have hLin : Differentiable ℝ (fun p => F.eY.1 * dx g p + F.eY.2 * dy g p) :=
      (hdx.const_mul F.eY.1).add (hdy.const_mul F.eY.2)
    have hDxUy : dx (frameRawDeriv F .uy g) z =
        F.scale⁻¹ * (F.eY.1 * rawDeriv .uxx g z + F.eY.2 * rawDeriv .uxy g z) := by
      dsimp only [frameRawDeriv]
      rw [congrFun (dx_const_mul F.scale⁻¹ hLin) z,
        congrFun (dx_add (hdx.const_mul F.eY.1) (hdy.const_mul F.eY.2)) z,
        congrFun (dx_const_mul F.eY.1 hdx) z, congrFun (dx_const_mul F.eY.2 hdy) z, hSchwarz]
      rfl
    have hDyUy : dy (frameRawDeriv F .uy g) z =
        F.scale⁻¹ * (F.eY.1 * rawDeriv .uxy g z + F.eY.2 * rawDeriv .uyy g z) := by
      dsimp only [frameRawDeriv]
      rw [congrFun (dy_const_mul F.scale⁻¹ hLin) z,
        congrFun (dy_add (hdx.const_mul F.eY.1) (hdy.const_mul F.eY.2)) z,
        congrFun (dy_const_mul F.eY.1 hdx) z, congrFun (dy_const_mul F.eY.2 hdy) z]
      rfl
    cases dir
    · simp only [frameDirDeriv, Bool.not_false, ↓reduceIte, DerivOrder.raiseDir]
      rw [hDxUy, hDyUy]; dsimp only [frameRawDeriv]; ring
    · simp only [frameDirDeriv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        DerivOrder.raiseDir]
      rw [hDxUy, hDyUy]; dsimp only [frameRawDeriv]; ring
  | uxx | uxy | uyy => simp [DerivOrder.isLowOrder] at hlow

/-- Mixed third-derivative symmetry in the similarity frame:
$\tilde{\partial}_X(\tilde{\partial}_{YY} g) = \tilde{\partial}_Y(\tilde{\partial}_{XY} g)$ and
$\tilde{\partial}_Y(\tilde{\partial}_{XX} g) = \tilde{\partial}_X(\tilde{\partial}_{XY} g)$. -/
theorem frameDirDeriv_pure_eq_mixed (F : SimilarityFrame) (flipped : Bool)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ smoothOrder g) (z : ℝ × ℝ) :
    let (firstDir, secondDir, pureOrder) :=
      if flipped then (true, false, DerivOrder.uxx) else (false, true, DerivOrder.uyy)
    frameDirDeriv F firstDir (frameRawDeriv F pureOrder g) z =
      frameDirDeriv F secondDir (frameRawDeriv F .uxy g) z := by
  have hxx := differentiable_of_smooth (contDiff_rawDeriv .uxx hg)
  have hxy := differentiable_of_smooth (contDiff_rawDeriv .uxy hg)
  have hyy := differentiable_of_smooth (contDiff_rawDeriv .uyy hg)
  have hSchX : dx (rawDeriv .uxy g) z = dy (rawDeriv .uxx g) z :=
    congrFun (dx_dy_eq_dy_dx (contDiff_dx hg)) z
  have hSchY : dx (rawDeriv .uyy g) z = dy (rawDeriv .uxy g) z := by
    have hEq : rawDeriv .uxy g = dx (dy g) := (dx_dy_eq_dy_dx hg).symm
    rw [hEq]
    change dx (dy (dy g)) z = dy (dx (dy g)) z
    exact congrFun (dx_dy_eq_dy_dx (contDiff_dy hg)) z
  have hLinDiff (a b c : ℝ) :
      dx (fun p => (F.scale⁻¹ ^ 2) *
          (a * rawDeriv .uxx g p + b * rawDeriv .uxy g p + c * rawDeriv .uyy g p)) z =
        (F.scale⁻¹ ^ 2) *
          (a * dx (rawDeriv .uxx g) z + b * dy (rawDeriv .uxx g) z + c * dy (rawDeriv .uxy g) z) ∧
      dy (fun p => (F.scale⁻¹ ^ 2) *
          (a * rawDeriv .uxx g p + b * rawDeriv .uxy g p + c * rawDeriv .uyy g p)) z =
        (F.scale⁻¹ ^ 2) *
          (a * dy (rawDeriv .uxx g) z + b * dy (rawDeriv .uxy g) z + c * dy (rawDeriv .uyy g) z) := by
    have hdAB : Differentiable ℝ (fun p => a * rawDeriv .uxx g p + b * rawDeriv .uxy g p) :=
      (hxx.const_mul a).add (hxy.const_mul b)
    have hdABC : Differentiable ℝ
        (fun p => a * rawDeriv .uxx g p + b * rawDeriv .uxy g p + c * rawDeriv .uyy g p) :=
      hdAB.add (hyy.const_mul c)
    constructor
    · rw [congrFun (dx_const_mul (F.scale⁻¹ ^ 2) hdABC) z,
        congrFun (dx_add hdAB (hyy.const_mul c)) z,
        congrFun (dx_add (hxx.const_mul a) (hxy.const_mul b)) z,
        congrFun (dx_const_mul a hxx) z, congrFun (dx_const_mul b hxy) z,
        congrFun (dx_const_mul c hyy) z, hSchX, hSchY]
    · rw [congrFun (dy_const_mul (F.scale⁻¹ ^ 2) hdABC) z,
        congrFun (dy_add hdAB (hyy.const_mul c)) z,
        congrFun (dy_add (hxx.const_mul a) (hxy.const_mul b)) z,
        congrFun (dy_const_mul a hxx) z, congrFun (dy_const_mul b hxy) z,
        congrFun (dy_const_mul c hyy) z]
  obtain ⟨hDxXX, hDyXX⟩ := hLinDiff (F.eX.1 ^ 2) (2 * F.eX.1 * F.eX.2) (F.eX.2 ^ 2)
  obtain ⟨hDxXY, hDyXY⟩ :=
    hLinDiff (F.eX.1 * F.eY.1) (F.eX.1 * F.eY.2 + F.eX.2 * F.eY.1) (F.eX.2 * F.eY.2)
  obtain ⟨hDxYY, hDyYY⟩ := hLinDiff (F.eY.1 ^ 2) (2 * F.eY.1 * F.eY.2) (F.eY.2 ^ 2)
  cases flipped
  · change frameDirDeriv F false (frameRawDeriv F .uyy g) z =
      frameDirDeriv F true (frameRawDeriv F .uxy g) z
    simp only [frameDirDeriv, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      frameRawDeriv]
    rw [hDxYY, hDyYY, hDxXY, hDyXY]
    ring
  · change frameDirDeriv F true (frameRawDeriv F .uxx g) z =
      frameDirDeriv F false (frameRawDeriv F .uxy g) z
    simp only [frameDirDeriv, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      frameRawDeriv]
    rw [hDxXX, hDyXX, hDxXY, hDyXY]
    ring

/-- Scaled directional 2-jet components on `JetL2 Ω`. -/
noncomputable def frameJet (Ω : Set (ℝ × ℝ)) (F : SimilarityFrame) (f : JetL2 Ω) :
    DerivOrder → Lp ℝ 2 (volume.restrict Ω)
  | .u => f.ofLp .u
  | .ux => F.scale⁻¹ • (F.eX.1 • f.ofLp .ux + F.eX.2 • f.ofLp .uy)
  | .uy => F.scale⁻¹ • (F.eY.1 • f.ofLp .ux + F.eY.2 • f.ofLp .uy)
  | .uxx =>
    (F.scale⁻¹ ^ 2) • ((F.eX.1 ^ 2) • f.ofLp .uxx +
      (2 * F.eX.1 * F.eX.2) • f.ofLp .uxy + (F.eX.2 ^ 2) • f.ofLp .uyy)
  | .uxy =>
    (F.scale⁻¹ ^ 2) • ((F.eX.1 * F.eY.1) • f.ofLp .uxx +
      (F.eX.1 * F.eY.2 + F.eX.2 * F.eY.1) • f.ofLp .uxy +
      (F.eX.2 * F.eY.2) • f.ofLp .uyy)
  | .uyy =>
    (F.scale⁻¹ ^ 2) • ((F.eY.1 ^ 2) • f.ofLp .uxx +
      (2 * F.eY.1 * F.eY.2) • f.ofLp .uxy + (F.eY.2 ^ 2) • f.ofLp .uyy)

theorem continuous_frameJet (Ω : Set (ℝ × ℝ)) (F : SimilarityFrame) (β : DerivOrder) :
    Continuous (fun f : JetL2 Ω => frameJet Ω F f β) := by
  have hU := continuous_ofLp_apply Ω .u
  have hUx := continuous_ofLp_apply Ω .ux
  have hUy := continuous_ofLp_apply Ω .uy
  have hUxx := continuous_ofLp_apply Ω .uxx
  have hUxy := continuous_ofLp_apply Ω .uxy
  have hUyy := continuous_ofLp_apply Ω .uyy
  cases β with
  | u => exact hU
  | ux => exact ((hUx.const_smul F.eX.1).add (hUy.const_smul F.eX.2)).const_smul F.scale⁻¹
  | uy => exact ((hUx.const_smul F.eY.1).add (hUy.const_smul F.eY.2)).const_smul F.scale⁻¹
  | uxx =>
    exact (((hUxx.const_smul (F.eX.1 ^ 2)).add
      (hUxy.const_smul (2 * F.eX.1 * F.eX.2))).add
      (hUyy.const_smul (F.eX.2 ^ 2))).const_smul (F.scale⁻¹ ^ 2)
  | uxy =>
    exact (((hUxx.const_smul (F.eX.1 * F.eY.1)).add
      (hUxy.const_smul (F.eX.1 * F.eY.2 + F.eX.2 * F.eY.1))).add
      (hUyy.const_smul (F.eX.2 * F.eY.2))).const_smul (F.scale⁻¹ ^ 2)
  | uyy =>
    exact (((hUxx.const_smul (F.eY.1 ^ 2)).add
      (hUxy.const_smul (2 * F.eY.1 * F.eY.2))).add
      (hUyy.const_smul (F.eY.2 ^ 2))).const_smul (F.scale⁻¹ ^ 2)

theorem frameJet_smoothJetLp_coeFn {Ω : Set (ℝ × ℝ)} (F : SimilarityFrame)
    (φ : SmoothCompactSupport Ω) (β : DerivOrder) :
    (frameJet Ω F (smoothJetLp Ω φ) β : ℝ × ℝ → ℝ) =ᵐ[volume.restrict Ω]
      frameRawDeriv F β φ.toFun := by
  have hU := (φ.memLp_rawDeriv .u).coeFn_toLp
  have hUx := (φ.memLp_rawDeriv .ux).coeFn_toLp
  have hUy := (φ.memLp_rawDeriv .uy).coeFn_toLp
  have hUxx := (φ.memLp_rawDeriv .uxx).coeFn_toLp
  have hUxy := (φ.memLp_rawDeriv .uxy).coeFn_toLp
  have hUyy := (φ.memLp_rawDeriv .uyy).coeFn_toLp
  cases β with
  | u => exact hU
  | ux =>
    dsimp only [frameJet, smoothJetLp_apply, frameRawDeriv]
    set gX := (φ.memLp_rawDeriv .ux).toLp (rawDeriv .ux φ.toFun)
    set gY := (φ.memLp_rawDeriv .uy).toLp (rawDeriv .uy φ.toFun)
    filter_upwards [Lp.coeFn_smul F.scale⁻¹ (F.eX.1 • gX + F.eX.2 • gY),
      Lp.coeFn_add (F.eX.1 • gX) (F.eX.2 • gY),
      Lp.coeFn_smul F.eX.1 gX, Lp.coeFn_smul F.eX.2 gY, hUx, hUy]
      with z hs ha hx hy hcx hcy
    rw [hs, Pi.smul_apply, ha, Pi.add_apply, hx, hy, Pi.smul_apply, Pi.smul_apply, hcx, hcy]
    rfl
  | uy =>
    dsimp only [frameJet, smoothJetLp_apply, frameRawDeriv]
    set gX := (φ.memLp_rawDeriv .ux).toLp (rawDeriv .ux φ.toFun)
    set gY := (φ.memLp_rawDeriv .uy).toLp (rawDeriv .uy φ.toFun)
    filter_upwards [Lp.coeFn_smul F.scale⁻¹ (F.eY.1 • gX + F.eY.2 • gY),
      Lp.coeFn_add (F.eY.1 • gX) (F.eY.2 • gY),
      Lp.coeFn_smul F.eY.1 gX, Lp.coeFn_smul F.eY.2 gY, hUx, hUy]
      with z hs ha hx hy hcx hcy
    rw [hs, Pi.smul_apply, ha, Pi.add_apply, hx, hy, Pi.smul_apply, Pi.smul_apply, hcx, hcy]
    rfl
  | uxx =>
    dsimp only [frameJet, smoothJetLp_apply, frameRawDeriv]
    set gXX := (φ.memLp_rawDeriv .uxx).toLp (rawDeriv .uxx φ.toFun)
    set gXY := (φ.memLp_rawDeriv .uxy).toLp (rawDeriv .uxy φ.toFun)
    set gYY := (φ.memLp_rawDeriv .uyy).toLp (rawDeriv .uyy φ.toFun)
    filter_upwards [
      Lp.coeFn_smul (F.scale⁻¹ ^ 2)
        ((F.eX.1 ^ 2) • gXX + (2 * F.eX.1 * F.eX.2) • gXY + (F.eX.2 ^ 2) • gYY),
      Lp.coeFn_add ((F.eX.1 ^ 2) • gXX + (2 * F.eX.1 * F.eX.2) • gXY) ((F.eX.2 ^ 2) • gYY),
      Lp.coeFn_add ((F.eX.1 ^ 2) • gXX) ((2 * F.eX.1 * F.eX.2) • gXY),
      Lp.coeFn_smul (F.eX.1 ^ 2) gXX, Lp.coeFn_smul (2 * F.eX.1 * F.eX.2) gXY,
      Lp.coeFn_smul (F.eX.2 ^ 2) gYY, hUxx, hUxy, hUyy]
      with z hs haOuter haInner hxx hxy hyy hcxx hcxy hcyy
    rw [hs, Pi.smul_apply, haOuter, Pi.add_apply, haInner, Pi.add_apply,
      hxx, hxy, hyy, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hcxx, hcxy, hcyy]
    simp [smul_eq_mul]
  | uxy =>
    dsimp only [frameJet, smoothJetLp_apply, frameRawDeriv]
    set gXX := (φ.memLp_rawDeriv .uxx).toLp (rawDeriv .uxx φ.toFun)
    set gXY := (φ.memLp_rawDeriv .uxy).toLp (rawDeriv .uxy φ.toFun)
    set gYY := (φ.memLp_rawDeriv .uyy).toLp (rawDeriv .uyy φ.toFun)
    filter_upwards [
      Lp.coeFn_smul (F.scale⁻¹ ^ 2)
        ((F.eX.1 * F.eY.1) • gXX + (F.eX.1 * F.eY.2 + F.eX.2 * F.eY.1) • gXY +
          (F.eX.2 * F.eY.2) • gYY),
      Lp.coeFn_add ((F.eX.1 * F.eY.1) • gXX + (F.eX.1 * F.eY.2 + F.eX.2 * F.eY.1) • gXY)
        ((F.eX.2 * F.eY.2) • gYY),
      Lp.coeFn_add ((F.eX.1 * F.eY.1) • gXX) ((F.eX.1 * F.eY.2 + F.eX.2 * F.eY.1) • gXY),
      Lp.coeFn_smul (F.eX.1 * F.eY.1) gXX,
      Lp.coeFn_smul (F.eX.1 * F.eY.2 + F.eX.2 * F.eY.1) gXY,
      Lp.coeFn_smul (F.eX.2 * F.eY.2) gYY, hUxx, hUxy, hUyy]
      with z hs haOuter haInner hxx hxy hyy hcxx hcxy hcyy
    rw [hs, Pi.smul_apply, haOuter, Pi.add_apply, haInner, Pi.add_apply,
      hxx, hxy, hyy, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hcxx, hcxy, hcyy]
    simp [smul_eq_mul]
  | uyy =>
    dsimp only [frameJet, smoothJetLp_apply, frameRawDeriv]
    set gXX := (φ.memLp_rawDeriv .uxx).toLp (rawDeriv .uxx φ.toFun)
    set gXY := (φ.memLp_rawDeriv .uxy).toLp (rawDeriv .uxy φ.toFun)
    set gYY := (φ.memLp_rawDeriv .uyy).toLp (rawDeriv .uyy φ.toFun)
    filter_upwards [
      Lp.coeFn_smul (F.scale⁻¹ ^ 2)
        ((F.eY.1 ^ 2) • gXX + (2 * F.eY.1 * F.eY.2) • gXY + (F.eY.2 ^ 2) • gYY),
      Lp.coeFn_add ((F.eY.1 ^ 2) • gXX + (2 * F.eY.1 * F.eY.2) • gXY) ((F.eY.2 ^ 2) • gYY),
      Lp.coeFn_add ((F.eY.1 ^ 2) • gXX) ((2 * F.eY.1 * F.eY.2) • gXY),
      Lp.coeFn_smul (F.eY.1 ^ 2) gXX, Lp.coeFn_smul (2 * F.eY.1 * F.eY.2) gXY,
      Lp.coeFn_smul (F.eY.2 ^ 2) gYY, hUxx, hUxy, hUyy]
      with z hs haOuter haInner hxx hxy hyy hcxx hcxy hcyy
    rw [hs, Pi.smul_apply, haOuter, Pi.add_apply, haInner, Pi.add_apply,
      hxx, hxy, hyy, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hcxx, hcxy, hcyy]
    simp [smul_eq_mul]

/-- Rotational invariance of the Laplacian: $\tilde{u}_{xx} + \tilde{u}_{yy} = s^{-2}(u_{xx} + u_{yy})$. -/
theorem frameJet_laplacian (Ω : Set (ℝ × ℝ)) (F : SimilarityFrame) (f : JetL2 Ω) :
    frameJet Ω F f .uxx + frameJet Ω F f .uyy =
      (F.scale⁻¹ ^ 2) • (f.ofLp .uxx + f.ofLp .uyy) := by
  dsimp only [frameJet]
  rw [← smul_add]
  congr 1
  have hCollect :
      ((F.eX.1 ^ 2) • f.ofLp .uxx + (2 * F.eX.1 * F.eX.2) • f.ofLp .uxy + (F.eX.2 ^ 2) • f.ofLp .uyy) +
      ((F.eY.1 ^ 2) • f.ofLp .uxx + (2 * F.eY.1 * F.eY.2) • f.ofLp .uxy + (F.eY.2 ^ 2) • f.ofLp .uyy) =
      (F.eX.1 ^ 2 + F.eY.1 ^ 2) • f.ofLp .uxx +
        (2 * (F.eX.1 * F.eX.2 + F.eY.1 * F.eY.2)) • f.ofLp .uxy +
        (F.eX.2 ^ 2 + F.eY.2 ^ 2) • f.ofLp .uyy := by
    module
  rw [hCollect, F.col_fst_sq, F.col_snd_sq, F.col_cross]
  simp

theorem frame_aForm_eq (Ω : Set (ℝ × ℝ)) (F : SimilarityFrame) (f g : JetL2 Ω) :
    ⟪frameJet Ω F f .uxx + frameJet Ω F f .uyy, frameJet Ω F g .uxx + frameJet Ω F g .uyy⟫ =
      (F.scale⁻¹ ^ 4) * aFormJet Ω f g := by
  rw [frameJet_laplacian, frameJet_laplacian, inner_smul_left, inner_smul_right]
  dsimp only [aFormJet, RCLike.conj_to_real]
  ring

/-- Denominator scale factor (`s⁻²` for `.buckling`, `1` for `.plate`). -/
noncomputable def bScale (kind : ProblemKind) (s : ℝ) : ℝ :=
  match kind with
  | .buckling => s⁻¹ ^ 2
  | .plate => 1

theorem bScale_pos (kind : ProblemKind) {s : ℝ} (hs : 0 < s) : 0 < bScale kind s := by
  cases kind <;> dsimp only [bScale] <;> positivity

theorem frame_grad_inner_eq (Ω : Set (ℝ × ℝ)) (F : SimilarityFrame) (f g : JetL2 Ω) :
    ⟪frameJet Ω F f .ux, frameJet Ω F g .ux⟫ + ⟪frameJet Ω F f .uy, frameJet Ω F g .uy⟫ =
      (F.scale⁻¹ ^ 2) * bFormJet Ω .buckling f g := by
  dsimp only [frameJet, bFormJet]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    RCLike.conj_to_real]
  linear_combination
    (F.scale⁻¹ ^ 2 * ⟪f.ofLp .ux, g.ofLp .ux⟫) * F.col_fst_sq +
    (F.scale⁻¹ ^ 2 * ⟪f.ofLp .uy, g.ofLp .uy⟫) * F.col_snd_sq +
    (F.scale⁻¹ ^ 2 * (⟪f.ofLp .ux, g.ofLp .uy⟫ + ⟪f.ofLp .uy, g.ofLp .ux⟫)) * F.col_cross

/-! ### Part 3: Symbolic `BivarPoly`, `JetExpr`, and `innerForm` evaluation in `Lp ℝ 2` -/

/-- Evaluate a symbolic `BivarPoly` in the similarity coordinate frame `F`. -/
def evalBivarPoly (F : SimilarityFrame) : BivarPoly → (ℝ × ℝ → ℝ)
  | [] => fun _ => 0
  | (a, b, c) :: rest => fun z => (c : ℝ) * frameMono F a b z + evalBivarPoly F rest z

theorem contDiff_evalBivarPoly (F : SimilarityFrame) (P : BivarPoly) :
    ContDiff ℝ smoothOrder (evalBivarPoly F P) := by
  induction P with
  | nil => exact contDiff_const
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c⟩
    exact (contDiff_const.mul (contDiff_frameMono F a b)).add ih

theorem differentiable_evalBivarPoly (F : SimilarityFrame) (P : BivarPoly) :
    Differentiable ℝ (evalBivarPoly F P) :=
  differentiable_of_smooth (contDiff_evalBivarPoly F P)

theorem evalBivarPoly_isEmpty (F : SimilarityFrame) (P : BivarPoly)
    (hEmpty : P.isEmpty = true) (z : ℝ × ℝ) :
    evalBivarPoly F P z = 0 := by
  cases P with
  | nil => rfl
  | cons _ _ => simp at hEmpty

theorem evalBivarPoly_polyInsert (F : SimilarityFrame) (a b : Nat) (c : Int)
    (P : BivarPoly) (z : ℝ × ℝ) :
    evalBivarPoly F (polyInsert a b c P) z =
      evalBivarPoly F P z + (c : ℝ) * frameMono F a b z := by
  induction P with
  | nil =>
    unfold polyInsert
    by_cases hc : c = 0
    · subst hc; simp [evalBivarPoly]
    · have hcb : (c == 0) = false := beq_false_of_ne hc
      simp [hcb, evalBivarPoly]
  | cons hd rest ih =>
    rcases hd with ⟨a', b', c'⟩
    unfold polyInsert
    by_cases hEq : a = a' ∧ b = b'
    · rcases hEq with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      by_cases hSum : c' + c = 0
      · have hsb : (c' + c == 0) = true := beq_iff_eq.mpr hSum
        have hCast : (c' : ℝ) + (c : ℝ) = 0 := by exact_mod_cast hSum
        simp only [hsb, ↓reduceIte, evalBivarPoly]
        linear_combination -(frameMono F a b z) * hCast
      · have hsb : (c' + c == 0) = false := beq_false_of_ne hSum
        simp only [hsb, Bool.false_eq_true, ↓reduceIte, evalBivarPoly, Int.cast_add]
        ring
    · have hNeBool : (a == a' && b == b') = false := by
        cases ha : (a == a')
        · simp
        · cases hb : (b == b')
          · simp
          · exfalso; exact hEq ⟨eq_of_beq ha, eq_of_beq hb⟩
      simp only [hNeBool, Bool.false_eq_true, ↓reduceIte, evalBivarPoly, ih]
      ring

theorem evalBivarPoly_polyAdd (F : SimilarityFrame) (P Q : BivarPoly) (w : Int) (z : ℝ × ℝ) :
    evalBivarPoly F (polyAdd P Q w) z =
      evalBivarPoly F P z + (w : ℝ) * evalBivarPoly F Q z := by
  induction Q generalizing P with
  | nil => simp [polyAdd, evalBivarPoly]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [polyAdd, ih, evalBivarPoly_polyInsert, evalBivarPoly, Int.cast_mul]
    ring

theorem frameMono_add_exp (F : SimilarityFrame) (aLeft aRight bLeft bRight : Nat) (z : ℝ × ℝ) :
    frameMono F (aLeft + aRight) (bLeft + bRight) z =
      frameMono F aLeft bLeft z * frameMono F aRight bRight z := by
  unfold frameMono
  rw [pow_add, pow_add]
  ring

private theorem evalBivarPoly_polyMulInner (F : SimilarityFrame)
    (aLeft bLeft : Nat) (cLeft : Int) (Q : BivarPoly) (acc : BivarPoly) (z : ℝ × ℝ) :
    evalBivarPoly F
        (Q.foldl (fun accInner (aRight, bRight, cRight) =>
          polyInsert (aLeft + aRight) (bLeft + bRight) (cLeft * cRight) accInner) acc) z =
      evalBivarPoly F acc z +
        ((cLeft : ℝ) * frameMono F aLeft bLeft z) * evalBivarPoly F Q z := by
  induction Q generalizing acc with
  | nil => simp [evalBivarPoly]
  | cons hd rest ih =>
    rcases hd with ⟨aRight, bRight, cRight⟩
    simp only [List.foldl_cons, ih, evalBivarPoly_polyInsert, frameMono_add_exp,
      evalBivarPoly, Int.cast_mul]
    ring

theorem evalBivarPoly_polyMul (F : SimilarityFrame) (P Q : BivarPoly) (z : ℝ × ℝ) :
    evalBivarPoly F (polyMul P Q) z = evalBivarPoly F P z * evalBivarPoly F Q z := by
  unfold polyMul
  suffices ∀ acc : BivarPoly,
      evalBivarPoly F
          (P.foldl (fun accOuter (aLeft, bLeft, cLeft) =>
            Q.foldl (fun accInner (aRight, bRight, cRight) =>
              polyInsert (aLeft + aRight) (bLeft + bRight) (cLeft * cRight) accInner) accOuter)
            acc) z =
        evalBivarPoly F acc z + evalBivarPoly F P z * evalBivarPoly F Q z by
    simpa [evalBivarPoly] using this []
  induction P with
  | nil => intro acc; simp [evalBivarPoly]
  | cons hd rest ih =>
    rcases hd with ⟨aLeft, bLeft, cLeft⟩
    intro acc
    simp only [List.foldl_cons, ih, evalBivarPoly_polyMulInner, evalBivarPoly]
    ring

theorem frameDirDeriv_evalBivarPoly (F : SimilarityFrame) (dir : Bool)
    (P : BivarPoly) (z : ℝ × ℝ) :
    frameDirDeriv F dir (evalBivarPoly F P) z = evalBivarPoly F (polyDiff P dir) z := by
  unfold polyDiff
  suffices ∀ acc : BivarPoly,
      evalBivarPoly F
          (P.foldl (fun accCur (a, b, c) =>
            if !dir then
              if a == 0 then accCur else polyInsert (a - 1) b (c * Int.ofNat a) accCur
            else
              if b == 0 then accCur else polyInsert a (b - 1) (c * Int.ofNat b) accCur) acc) z =
        evalBivarPoly F acc z + frameDirDeriv F dir (evalBivarPoly F P) z by
    have hZero := this []
    dsimp only [evalBivarPoly] at hZero
    linarith
  induction P with
  | nil =>
    intro acc
    simp [evalBivarPoly, frameDirDeriv_const]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c⟩
    intro acc
    have hdMono : Differentiable ℝ (fun p => (c : ℝ) * frameMono F a b p) :=
      (differentiable_of_smooth (contDiff_frameMono F a b)).const_mul (c : ℝ)
    have hdRest : Differentiable ℝ (evalBivarPoly F rest) := differentiable_evalBivarPoly F rest
    have hSplit :
        frameDirDeriv F dir (evalBivarPoly F ((a, b, c) :: rest)) z =
          (c : ℝ) * frameDirDeriv F dir (frameMono F a b) z +
            frameDirDeriv F dir (evalBivarPoly F rest) z := by
      change frameDirDeriv F dir (fun p => (c : ℝ) * frameMono F a b p + evalBivarPoly F rest p) z = _
      rw [frameDirDeriv_add F dir hdMono hdRest z,
        frameDirDeriv_const_mul F dir (c : ℝ) (differentiable_of_smooth (contDiff_frameMono F a b)) z]
    rw [List.foldl_cons, ih, hSplit, frameDirDeriv_frameMono F dir a b z]
    cases dir
    · simp only [Bool.not_false, ↓reduceIte]
      by_cases ha : a = 0
      · subst ha; simp
      · have hab : (a == 0) = false := beq_false_of_ne ha
        simp only [hab, Bool.false_eq_true, ha, ↓reduceIte, evalBivarPoly_polyInsert,
          Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
        ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : b = 0
      · subst hb; simp
      · have hbb : (b == 0) = false := beq_false_of_ne hb
        simp only [hbb, Bool.false_eq_true, hb, ↓reduceIte, evalBivarPoly_polyInsert,
          Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
        ring

theorem evalBivarPoly_constPoly (F : SimilarityFrame) (z : ℝ × ℝ) :
    evalBivarPoly F constPoly z = 1 := by
  simp [constPoly, evalBivarPoly, frameMono]

theorem evalBivarPoly_xPoly (F : SimilarityFrame) (z : ℝ × ℝ) :
    evalBivarPoly F xPoly z = frameX F z := by
  simp [xPoly, evalBivarPoly, frameMono]

theorem evalBivarPoly_yPoly (F : SimilarityFrame) (z : ℝ × ℝ) :
    evalBivarPoly F yPoly z = frameY F z := by
  simp [yPoly, evalBivarPoly, frameMono]

theorem evalBivarPoly_x2MinusY2Poly (F : SimilarityFrame) (z : ℝ × ℝ) :
    evalBivarPoly F x2MinusY2Poly z = (frameX F z) ^ 2 - (frameY F z) ^ 2 := by
  dsimp only [x2MinusY2Poly, evalBivarPoly, frameMono]
  push_cast
  ring

/-- Pointwise evaluation of a symbolic `JetExpr` on a smooth function `g`. -/
noncomputable def evalJetSmooth (F : SimilarityFrame) (g : ℝ × ℝ → ℝ) :
    JetExpr → (ℝ × ℝ → ℝ)
  | [] => fun _ => 0
  | (β, Q) :: rest =>
    fun z => evalBivarPoly F Q z * frameRawDeriv F β g z + evalJetSmooth F g rest z

theorem contDiff_evalJetSmooth (F : SimilarityFrame) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ smoothOrder g) (E : JetExpr) :
    ContDiff ℝ smoothOrder (evalJetSmooth F g E) := by
  induction E with
  | nil => exact contDiff_const
  | cons hd rest ih =>
    rcases hd with ⟨β, Q⟩
    exact ((contDiff_evalBivarPoly F Q).mul (contDiff_frameRawDeriv F β hg)).add ih

theorem hasCompactSupport_evalJetSmooth (F : SimilarityFrame) {g : ℝ × ℝ → ℝ}
    (hg : HasCompactSupport g) (E : JetExpr) :
    HasCompactSupport (evalJetSmooth F g E) := by
  induction E with
  | nil => exact HasCompactSupport.zero
  | cons hd rest ih =>
    rcases hd with ⟨β, Q⟩
    exact ((hasCompactSupport_frameRawDeriv F β hg).mul_left).add ih

theorem tsupport_evalJetSmooth_subset (F : SimilarityFrame) (g : ℝ × ℝ → ℝ) (E : JetExpr) :
    tsupport (evalJetSmooth F g E) ⊆ tsupport g := by
  have hVanish : ∀ (L : JetExpr) (z : ℝ × ℝ), z ∉ tsupport g → evalJetSmooth F g L z = 0 := by
    intro L
    induction L with
    | nil => intros; rfl
    | cons hd rest ih =>
      rcases hd with ⟨β, Q⟩
      intro z hOut
      have hZeroDeriv : frameRawDeriv F β g z = 0 :=
        apply_eq_zero_of_nmem_tsupport (fun hMem => hOut (tsupport_frameRawDeriv_subset F β g hMem))
      dsimp only [evalJetSmooth]
      rw [hZeroDeriv, mul_zero, zero_add, ih z hOut]
  apply closure_minimal _ (isClosed_tsupport g)
  intro z hz
  rw [Function.mem_support] at hz
  by_contra hOut
  exact hz (hVanish E z hOut)

theorem evalJetSmooth_jetInsert (F : SimilarityFrame) (g : ℝ × ℝ → ℝ)
    (β : DerivOrder) (Q : BivarPoly) (w : Int) (E : JetExpr) (z : ℝ × ℝ) :
    evalJetSmooth F g (jetInsert β Q w E) z =
      evalJetSmooth F g E z + (w : ℝ) * (evalBivarPoly F Q z * frameRawDeriv F β g z) := by
  induction E with
  | nil =>
    unfold jetInsert
    by_cases hEmp : (polyAdd [] Q w).isEmpty = true
    · simp only [hEmp, ↓reduceIte, evalJetSmooth]
      have hZero := evalBivarPoly_isEmpty F (polyAdd [] Q w) hEmp z
      rw [evalBivarPoly_polyAdd] at hZero
      dsimp only [evalBivarPoly] at hZero
      linear_combination -(frameRawDeriv F β g z) * hZero
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, evalJetSmooth, evalBivarPoly_polyAdd,
        evalBivarPoly]
      ring
  | cons hd rest ih =>
    rcases hd with ⟨β', Q'⟩
    unfold jetInsert
    by_cases hEq : β = β'
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hEmp : (polyAdd Q' Q w).isEmpty = true
      · simp only [hEmp, ↓reduceIte, evalJetSmooth]
        have hZero := evalBivarPoly_isEmpty F (polyAdd Q' Q w) hEmp z
        rw [evalBivarPoly_polyAdd] at hZero
        linear_combination -(frameRawDeriv F β g z) * hZero
      · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, evalJetSmooth, evalBivarPoly_polyAdd]
        ring
    · have hNe : (β == β') = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, evalJetSmooth, ih]
      ring

theorem evalJetSmooth_jetAdd (F : SimilarityFrame) (g : ℝ × ℝ → ℝ)
    (ELeft ERight : JetExpr) (w : Int) (z : ℝ × ℝ) :
    evalJetSmooth F g (jetAdd ELeft ERight w) z =
      evalJetSmooth F g ELeft z + (w : ℝ) * evalJetSmooth F g ERight z := by
  induction ERight generalizing ELeft with
  | nil => simp [jetAdd, evalJetSmooth]
  | cons hd rest ih =>
    rcases hd with ⟨β, Q⟩
    simp only [jetAdd, ih, evalJetSmooth_jetInsert, evalJetSmooth]
    ring

theorem evalJetSmooth_timesPoly (F : SimilarityFrame) (g : ℝ × ℝ → ℝ)
    (P : BivarPoly) (E : JetExpr) (z : ℝ × ℝ) :
    evalJetSmooth F g (timesPoly P E) z = evalBivarPoly F P z * evalJetSmooth F g E z := by
  unfold timesPoly
  suffices ∀ acc : JetExpr,
      evalJetSmooth F g (E.foldl (fun accCur (β, Q) => jetInsert β (polyMul P Q) 1 accCur) acc) z =
        evalJetSmooth F g acc z + evalBivarPoly F P z * evalJetSmooth F g E z by
    simpa [evalJetSmooth] using this []
  induction E with
  | nil => intro acc; simp [evalJetSmooth]
  | cons hd rest ih =>
    rcases hd with ⟨β, Q⟩
    intro acc
    simp only [List.foldl_cons, ih, evalJetSmooth_jetInsert, evalBivarPoly_polyMul, evalJetSmooth]
    push_cast
    ring

theorem isLowOrder_jetInsert {β : DerivOrder} {Q : BivarPoly} {w : Int} {E : JetExpr}
    (hβ : β.isLowOrder = true) (hE : ∀ p ∈ E, p.1.isLowOrder = true) :
    ∀ p ∈ jetInsert β Q w E, p.1.isLowOrder = true := by
  induction E with
  | nil =>
    unfold jetInsert
    dsimp only
    split_ifs
    · intro _ h; simp at h
    · intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hβ
  | cons hd rest ih =>
    rcases hd with ⟨β', Q'⟩
    unfold jetInsert
    by_cases hEq : (β == β') = true
    · simp only [hEq, ↓reduceIte]
      split_ifs
      · intro p hp; exact hE p (List.mem_cons_of_mem _ hp)
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hE (β', Q') (by simp)
        · exact hE p (List.mem_cons_of_mem _ hp)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hE (β', Q') (by simp)
      · exact ih (fun q hq => hE q (List.mem_cons_of_mem _ hq)) p hp

theorem evalJetSmooth_gradExpr (F : SimilarityFrame) (dir : Bool)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ smoothOrder g) (E : JetExpr)
    (hlow : ∀ p ∈ E, p.1.isLowOrder = true) (z : ℝ × ℝ) :
    evalJetSmooth F g (gradExpr E dir) z = frameDirDeriv F dir (evalJetSmooth F g E) z := by
  unfold gradExpr
  suffices ∀ acc : JetExpr,
      evalJetSmooth F g
          (E.foldl (fun accCur (β, Q) =>
            let accFirst := jetInsert β (polyDiff Q dir) 1 accCur
            jetInsert (β.raiseDir dir) Q 1 accFirst) acc) z =
        evalJetSmooth F g acc z + frameDirDeriv F dir (evalJetSmooth F g E) z by
    simpa [evalJetSmooth] using this []
  induction E with
  | nil =>
    intro acc
    simp [evalJetSmooth, frameDirDeriv_const]
  | cons hd rest ih =>
    rcases hd with ⟨β, Q⟩
    intro acc
    have hβ : β.isLowOrder = true := hlow (β, Q) (by simp)
    have hRest : ∀ p ∈ rest, p.1.isLowOrder = true :=
      fun p hp => hlow p (List.mem_cons_of_mem _ hp)
    have hdProd : Differentiable ℝ (fun p => evalBivarPoly F Q p * frameRawDeriv F β g p) :=
      (differentiable_evalBivarPoly F Q).mul
        (differentiable_of_smooth (contDiff_frameRawDeriv F β hg))
    have hdRest : Differentiable ℝ (evalJetSmooth F g rest) :=
      differentiable_of_smooth (contDiff_evalJetSmooth F hg rest)
    have hSplit :
        frameDirDeriv F dir (evalJetSmooth F g ((β, Q) :: rest)) z =
          evalBivarPoly F (polyDiff Q dir) z * frameRawDeriv F β g z +
            evalBivarPoly F Q z * frameRawDeriv F (β.raiseDir dir) g z +
            frameDirDeriv F dir (evalJetSmooth F g rest) z := by
      change frameDirDeriv F dir
        (fun p => evalBivarPoly F Q p * frameRawDeriv F β g p + evalJetSmooth F g rest p) z = _
      rw [frameDirDeriv_add F dir hdProd hdRest z,
        frameDirDeriv_mul F dir (differentiable_evalBivarPoly F Q)
          (differentiable_of_smooth (contDiff_frameRawDeriv F β hg)) z,
        frameDirDeriv_evalBivarPoly F dir Q z,
        frameDirDeriv_frameRawDeriv F dir β hβ hg z]
    rw [List.foldl_cons, ih hRest, evalJetSmooth_jetInsert, evalJetSmooth_jetInsert, hSplit,
      Int.cast_one]
    ring

/-- Evaluate a symbolic `JetExpr` on `f : JetL2 Ω` in `Lp ℝ 2 (volume.restrict Ω)`. -/
noncomputable def evalJetLp (Ω : Set (ℝ × ℝ)) (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (f : JetL2 Ω) : JetExpr → Lp ℝ 2 (volume.restrict Ω)
  | [] => 0
  | (β, Q) :: rest =>
    mulContLp Ω hΩ (evalBivarPoly F Q) (contDiff_evalBivarPoly F Q).continuous
      (frameJet Ω F f β) + evalJetLp Ω hΩ F f rest

theorem continuous_evalJetLp (Ω : Set (ℝ × ℝ)) (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (E : JetExpr) :
    Continuous (fun f : JetL2 Ω => evalJetLp Ω hΩ F f E) := by
  induction E with
  | nil => exact continuous_const
  | cons hd rest ih =>
    rcases hd with ⟨β, Q⟩
    exact ((mulContLp Ω hΩ (evalBivarPoly F Q)
      (contDiff_evalBivarPoly F Q).continuous).continuous.comp
      (continuous_frameJet Ω F β)).add ih

theorem evalJetLp_smoothJetLp_coeFn {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (φ : SmoothCompactSupport Ω) (E : JetExpr) :
    (evalJetLp Ω hΩ F (smoothJetLp Ω φ) E : ℝ × ℝ → ℝ) =ᵐ[volume.restrict Ω]
      evalJetSmooth F φ.toFun E := by
  induction E with
  | nil =>
    dsimp only [evalJetLp, evalJetSmooth]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz
    rw [hz]; rfl
  | cons hd rest ih =>
    rcases hd with ⟨β, Q⟩
    dsimp only [evalJetLp, evalJetSmooth]
    set headLp := mulContLp Ω hΩ (evalBivarPoly F Q) (contDiff_evalBivarPoly F Q).continuous
      (frameJet Ω F (smoothJetLp Ω φ) β)
    set tailLp := evalJetLp Ω hΩ F (smoothJetLp Ω φ) rest
    filter_upwards [Lp.coeFn_add headLp tailLp,
      mulContLp_coeFn hΩ (contDiff_evalBivarPoly F Q).continuous
        (frameJet Ω F (smoothJetLp Ω φ) β),
      frameJet_smoothJetLp_coeFn F φ β, ih] with z hadd hmul hjet htail
    rw [hadd, Pi.add_apply, hmul, hjet, htail]

theorem inner_evalJetLp_smoothJetLp {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (φ : SmoothCompactSupport Ω) (ELeft ERight : JetExpr) :
    ⟪evalJetLp Ω hΩ F (smoothJetLp Ω φ) ELeft, evalJetLp Ω hΩ F (smoothJetLp Ω φ) ERight⟫ =
      ∫ z in Ω, evalJetSmooth F φ.toFun ELeft z * evalJetSmooth F φ.toFun ERight z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [evalJetLp_smoothJetLp_coeFn hΩ F φ ELeft,
    evalJetLp_smoothJetLp_coeFn hΩ F φ ERight] with z hLeft hRight
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hLeft, hRight]
  ring

/-- True moment functional $m_{a,b}^{\beta,\delta}(f) = \langle \tilde{x}^a \tilde{y}^b
\tilde{\partial}^\beta f, \tilde{\partial}^\delta f
angle_{L^2(\Omega)}$ for `f : JetL2 Ω`. -/
noncomputable def jetMoment (Ω : Set (ℝ × ℝ)) (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (f : JetL2 Ω) (a b : Nat) (β δ : DerivOrder) : ℝ :=
  ⟪mulContLp Ω hΩ (frameMono F a b) (continuous_frameMono F a b) (frameJet Ω F f β),
    frameJet Ω F f δ⟫

theorem jetMoment_symm {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (f : JetL2 Ω) (a b : Nat) (β δ : DerivOrder) :
    jetMoment Ω hΩ F f a b β δ = jetMoment Ω hΩ F f a b δ β := by
  unfold jetMoment
  rw [inner_mulContLp_selfAdjoint, real_inner_comm]

theorem jetMoment_add_exp {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (f : JetL2 Ω)
    (aLeft aRight bLeft bRight : Nat) (βLeft βRight : DerivOrder) :
    jetMoment Ω hΩ F f (aLeft + aRight) (bLeft + bRight) βLeft βRight =
      ⟪mulContLp Ω hΩ (frameMono F aLeft bLeft) (continuous_frameMono F aLeft bLeft)
          (frameJet Ω F f βLeft),
        mulContLp Ω hΩ (frameMono F aRight bRight) (continuous_frameMono F aRight bRight)
          (frameJet Ω F f βRight)⟫ := by
  unfold jetMoment
  rw [mulContLp_mul_weight hΩ (continuous_frameMono F _ _)
        (continuous_frameMono F aRight bRight) (continuous_frameMono F aLeft bLeft)
        (fun z => by rw [frameMono_add_exp]; ring) (frameJet Ω F f βLeft),
      inner_mulContLp_selfAdjoint hΩ (continuous_frameMono F aRight bRight)]

private theorem mulContLp_evalBivarPoly {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (P : BivarPoly) :
    ∀ acc : MomentForm, ∀ (f : JetL2 Ω) (β δ : DerivOrder),
      evalForm (evalKey (jetMoment Ω hΩ F f))
          (P.foldl (fun accCur (a, b, c) => formInsert (mkMomentKey a b β δ) c accCur) acc) =
        evalForm (evalKey (jetMoment Ω hΩ F f)) acc +
          ⟪mulContLp Ω hΩ (evalBivarPoly F P) (contDiff_evalBivarPoly F P).continuous
            (frameJet Ω F f β), frameJet Ω F f δ⟫ := by
  induction P with
  | nil =>
    intro acc f β δ
    dsimp only [List.foldl_nil, evalBivarPoly]
    rw [mulContLp_zero_weight, inner_zero_left, add_zero]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c⟩
    intro acc f β δ
    rw [List.foldl_cons, ih, evalForm_formInsert, evalKey_mkMomentKey (jetMoment_symm hΩ F f)]
    have hDecomp :
        mulContLp Ω hΩ (evalBivarPoly F ((a, b, c) :: rest))
            (contDiff_evalBivarPoly F ((a, b, c) :: rest)).continuous (frameJet Ω F f β) =
          (c : ℝ) • mulContLp Ω hΩ (frameMono F a b) (continuous_frameMono F a b)
            (frameJet Ω F f β) +
          mulContLp Ω hΩ (evalBivarPoly F rest)
            (contDiff_evalBivarPoly F rest).continuous (frameJet Ω F f β) := by
      rw [mulContLp_add_weight hΩ
            (contDiff_evalBivarPoly F ((a, b, c) :: rest)).continuous
            (continuous_const.mul (continuous_frameMono F a b))
            (contDiff_evalBivarPoly F rest).continuous
            (fun _ => rfl),
          mulContLp_const_mul_weight hΩ (c : ℝ)
            (continuous_const.mul (continuous_frameMono F a b))
            (continuous_frameMono F a b) (fun _ => rfl)]
    rw [hDecomp, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    unfold jetMoment
    ring

/-- **Master `innerForm` evaluation identity**: for every `f : JetL2 Ω` and every pair of symbolic
jet expressions `ELeft, ERight : JetExpr`, evaluating `innerForm ELeft ERight` at `jetMoment`
equals the $L^2(\Omega)$ inner product of `evalJetLp` evaluations. -/
theorem evalForm_innerForm_eq_inner {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (f : JetL2 Ω) (ELeft ERight : JetExpr) :
    evalForm (evalKey (jetMoment Ω hΩ F f)) (innerForm ELeft ERight) =
      ⟪evalJetLp Ω hΩ F f ELeft, evalJetLp Ω hΩ F f ERight⟫ := by
  have hMid (β : DerivOrder) (Q : BivarPoly) :
      ∀ (G : JetExpr) (acc : MomentForm),
        evalForm (evalKey (jetMoment Ω hΩ F f))
            (G.foldl (fun accSecond (δ, R) =>
              (polyMul Q R).foldl (fun accThird (a, b, c) =>
                formInsert (mkMomentKey a b β δ) c accThird) accSecond) acc) =
          evalForm (evalKey (jetMoment Ω hΩ F f)) acc +
            ⟪mulContLp Ω hΩ (evalBivarPoly F Q) (contDiff_evalBivarPoly F Q).continuous
              (frameJet Ω F f β), evalJetLp Ω hΩ F f G⟫ := by
    intro G
    induction G with
    | nil =>
      intro acc
      simp [evalJetLp]
    | cons hd rest ih =>
      rcases hd with ⟨δ, R⟩
      intro acc
      rw [List.foldl_cons, ih, mulContLp_evalBivarPoly hΩ F (polyMul Q R) acc f β δ]
      have hMul :
          ⟪mulContLp Ω hΩ (evalBivarPoly F (polyMul Q R))
              (contDiff_evalBivarPoly F (polyMul Q R)).continuous (frameJet Ω F f β),
            frameJet Ω F f δ⟫ =
          ⟪mulContLp Ω hΩ (evalBivarPoly F Q) (contDiff_evalBivarPoly F Q).continuous
              (frameJet Ω F f β),
            mulContLp Ω hΩ (evalBivarPoly F R) (contDiff_evalBivarPoly F R).continuous
              (frameJet Ω F f δ)⟫ := by
        rw [mulContLp_mul_weight hΩ (contDiff_evalBivarPoly F (polyMul Q R)).continuous
              (contDiff_evalBivarPoly F R).continuous
              (contDiff_evalBivarPoly F Q).continuous
              (fun z => by rw [evalBivarPoly_polyMul]; ring) (frameJet Ω F f β),
            inner_mulContLp_selfAdjoint hΩ (contDiff_evalBivarPoly F R).continuous]
      rw [hMul]
      dsimp only [evalJetLp]
      rw [inner_add_right]
      ring
  unfold innerForm
  suffices ∀ (E : JetExpr) (acc : MomentForm),
      evalForm (evalKey (jetMoment Ω hΩ F f))
          (E.foldl (fun accFirst (β, Q) =>
            ERight.foldl (fun accSecond (δ, R) =>
              (polyMul Q R).foldl (fun accThird (a, b, c) =>
                formInsert (mkMomentKey a b β δ) c accThird) accSecond) accFirst) acc) =
        evalForm (evalKey (jetMoment Ω hΩ F f)) acc +
          ⟪evalJetLp Ω hΩ F f E, evalJetLp Ω hΩ F f ERight⟫ by
    simpa [evalForm] using this ELeft []
  intro E
  induction E with
  | nil =>
    intro acc
    simp [evalJetLp]
  | cons hd rest ih =>
    rcases hd with ⟨β, Q⟩
    intro acc
    rw [List.foldl_cons, ih, hMid β Q ERight acc]
    dsimp only [evalJetLp]
    rw [inner_add_left]
    ring

/-! ### Part 4: Gram positivity, kinematic IBP identities, and `aForm` / `bForm` realization on `H2Zero Ω` -/

theorem jetMoment_gram_pair_nonneg {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (f : JetL2 Ω)
    (aLeft bLeft : Nat) (βLeft : DerivOrder) (cLeft : ℝ)
    (aRight bRight : Nat) (βRight : DerivOrder) (cRight : ℝ) :
    0 ≤ cLeft * cLeft * jetMoment Ω hΩ F f (aLeft + aLeft) (bLeft + bLeft) βLeft βLeft +
      2 * cLeft * cRight * jetMoment Ω hΩ F f (aLeft + aRight) (bLeft + bRight) βLeft βRight +
      cRight * cRight * jetMoment Ω hΩ F f (aRight + aRight) (bRight + bRight) βRight βRight := by
  set vecLeft := mulContLp Ω hΩ (frameMono F aLeft bLeft) (continuous_frameMono F aLeft bLeft)
    (frameJet Ω F f βLeft)
  set vecRight := mulContLp Ω hΩ (frameMono F aRight bRight) (continuous_frameMono F aRight bRight)
    (frameJet Ω F f βRight)
  rw [jetMoment_add_exp, jetMoment_add_exp, jetMoment_add_exp]
  have hNorm :
      0 ≤ ⟪cLeft • vecLeft + cRight • vecRight, cLeft • vecLeft + cRight • vecRight⟫ :=
    real_inner_self_nonneg
  have hExpand :
      ⟪cLeft • vecLeft + cRight • vecRight, cLeft • vecLeft + cRight • vecRight⟫ =
        cLeft * cLeft * ⟪vecLeft, vecLeft⟫ +
          2 * cLeft * cRight * ⟪vecLeft, vecRight⟫ +
          cRight * cRight * ⟪vecRight, vecRight⟫ := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm vecRight vecLeft]
    ring
  linarith

private noncomputable def gramLinearVec {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (f : JetL2 Ω) :
    List (((Nat × Nat) × DerivOrder) × ℝ) → Lp ℝ 2 (volume.restrict Ω)
  | [] => 0
  | (((a, b), β), c) :: rest =>
    c • mulContLp Ω hΩ (frameMono F a b) (continuous_frameMono F a b) (frameJet Ω F f β) +
      gramLinearVec hΩ F f rest

theorem jetMoment_gram_quad_nonneg {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (f : JetL2 Ω)
    (vectors : List ((Nat × Nat) × DerivOrder)) (xi : List ℝ) :
    0 ≤ quadGram (jetMoment Ω hΩ F f) vectors xi := by
  have hRight (vLeft : Lp ℝ 2 (volume.restrict Ω)) (cLeft : ℝ) :
      ∀ pairs : List (((Nat × Nat) × DerivOrder) × ℝ),
        (pairs.map fun (((aRight, bRight), βRight), cRight) =>
          cLeft * cRight *
            ⟪vLeft, mulContLp Ω hΩ (frameMono F aRight bRight)
              (continuous_frameMono F aRight bRight) (frameJet Ω F f βRight)⟫).sum =
          cLeft * ⟪vLeft, gramLinearVec hΩ F f pairs⟫ := by
    intro pairs
    induction pairs with
    | nil => simp [gramLinearVec]
    | cons hd rest ih =>
      rcases hd with ⟨⟨⟨aRight, bRight⟩, βRight⟩, cRight⟩
      simp only [List.map_cons, List.sum_cons, ih, gramLinearVec, inner_add_right,
        inner_smul_right]
      ring
  have hBilin (pairsRight : List (((Nat × Nat) × DerivOrder) × ℝ)) :
      ∀ pairsLeft : List (((Nat × Nat) × DerivOrder) × ℝ),
        (pairsLeft.map fun (((aLeft, bLeft), βLeft), cLeft) =>
          (pairsRight.map fun (((aRight, bRight), βRight), cRight) =>
            cLeft * cRight *
              jetMoment Ω hΩ F f (aLeft + aRight) (bLeft + bRight) βLeft βRight).sum).sum =
          ⟪gramLinearVec hΩ F f pairsLeft, gramLinearVec hΩ F f pairsRight⟫ := by
    intro pairsLeft
    induction pairsLeft with
    | nil => simp [gramLinearVec]
    | cons hd rest ih =>
      rcases hd with ⟨⟨⟨aLeft, bLeft⟩, βLeft⟩, cLeft⟩
      have hHead :
          (pairsRight.map fun (((aRight, bRight), βRight), cRight) =>
            cLeft * cRight *
              jetMoment Ω hΩ F f (aLeft + aRight) (bLeft + bRight) βLeft βRight).sum =
            cLeft * ⟪mulContLp Ω hΩ (frameMono F aLeft bLeft) (continuous_frameMono F aLeft bLeft)
              (frameJet Ω F f βLeft), gramLinearVec hΩ F f pairsRight⟫ := by
        rw [← hRight]
        congr 1
        apply List.map_congr_left
        intro ⟨⟨⟨aRight, bRight⟩, βRight⟩, cRight⟩ _
        dsimp only
        rw [jetMoment_add_exp]
      simp only [List.map_cons, List.sum_cons, hHead, ih, gramLinearVec, inner_add_left,
        inner_smul_left, RCLike.conj_to_real]
  unfold quadGram
  dsimp only
  rw [hBilin (vectors.zip xi) (vectors.zip xi)]
  exact real_inner_self_nonneg

/-- Divergence identity Lemma 4.2 (`divergence_zero`) on `H2Zero Ω`. -/
theorem h2Zero_divergence_zero {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (u : H2Zero Ω)
    (P : BivarPoly) (β δ : DerivOrder) (dir : Bool)
    (hβ : β.isLowOrder = true) (hδ : δ.isLowOrder = true) :
    evalForm (evalKey (jetMoment Ω hΩ F u.1)) (divergenceIdentity P β δ dir) = 0 := by
  let fExpr : JetExpr := [(β, P)]
  let gExpr : JetExpr := [(δ, constPoly)]
  have hEval (f : JetL2 Ω) :
      evalForm (evalKey (jetMoment Ω hΩ F f)) (divergenceIdentity P β δ dir) =
        ⟪evalJetLp Ω hΩ F f (gradExpr fExpr dir), evalJetLp Ω hΩ F f gExpr⟫ +
          ⟪evalJetLp Ω hΩ F f fExpr, evalJetLp Ω hΩ F f (gradExpr gExpr dir)⟫ := by
    unfold divergenceIdentity
    rw [evalForm_formAdd, evalForm_innerForm_eq_inner, evalForm_innerForm_eq_inner]
    push_cast
    ring
  rw [hEval u.1]
  revert u
  apply h2Zero_eq_of_smooth
    ((continuous_inner.comp ((continuous_evalJetLp Ω hΩ F (gradExpr fExpr dir)).prodMk
      (continuous_evalJetLp Ω hΩ F gExpr))).add
      (continuous_inner.comp ((continuous_evalJetLp Ω hΩ F fExpr).prodMk
      (continuous_evalJetLp Ω hΩ F (gradExpr gExpr dir)))))
    continuous_const
  intro φ
  dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  rw [inner_evalJetLp_smoothJetLp, inner_evalJetLp_smoothJetLp]
  have hfLow : ∀ p ∈ fExpr, p.1.isLowOrder = true := by
    intro p hp; simp only [fExpr, List.mem_singleton] at hp; rw [hp]; exact hβ
  have hgLow : ∀ p ∈ gExpr, p.1.isLowOrder = true := by
    intro p hp; simp only [gExpr, List.mem_singleton] at hp; rw [hp]; exact hδ
  let Ψ : ℝ × ℝ → ℝ :=
    fun z => evalJetSmooth F φ.toFun fExpr z * evalJetSmooth F φ.toFun gExpr z
  have hΨSmooth : ContDiff ℝ smoothOrder Ψ :=
    (contDiff_evalJetSmooth F φ.smooth fExpr).mul (contDiff_evalJetSmooth F φ.smooth gExpr)
  have hΨComp : HasCompactSupport Ψ :=
    (hasCompactSupport_evalJetSmooth F φ.compactSupport fExpr).mul_right
  have hΨSub : tsupport Ψ ⊆ Ω :=
    ((tsupport_mul_left_subset _ _).trans
      (tsupport_evalJetSmooth_subset F φ.toFun fExpr)).trans φ.tsupport_subset
  have hIntLeft : IntegrableOn
      (fun z => evalJetSmooth F φ.toFun (gradExpr fExpr dir) z * evalJetSmooth F φ.toFun gExpr z)
      Ω volume :=
    (((contDiff_evalJetSmooth F φ.smooth (gradExpr fExpr dir)).mul
      (contDiff_evalJetSmooth F φ.smooth gExpr)).continuous.integrable_of_hasCompactSupport
      ((hasCompactSupport_evalJetSmooth F φ.compactSupport (gradExpr fExpr dir)).mul_right)).integrableOn
  have hIntRight : IntegrableOn
      (fun z => evalJetSmooth F φ.toFun fExpr z * evalJetSmooth F φ.toFun (gradExpr gExpr dir) z)
      Ω volume :=
    (((contDiff_evalJetSmooth F φ.smooth fExpr).mul
      (contDiff_evalJetSmooth F φ.smooth (gradExpr gExpr dir))).continuous.integrable_of_hasCompactSupport
      ((hasCompactSupport_evalJetSmooth F φ.compactSupport fExpr).mul_right)).integrableOn
  rw [← integral_add hIntLeft hIntRight]
  have hPoint :
      (fun z =>
        evalJetSmooth F φ.toFun (gradExpr fExpr dir) z * evalJetSmooth F φ.toFun gExpr z +
          evalJetSmooth F φ.toFun fExpr z * evalJetSmooth F φ.toFun (gradExpr gExpr dir) z) =
        frameDirDeriv F dir Ψ := by
    funext z
    rw [evalJetSmooth_gradExpr F dir φ.smooth fExpr hfLow z,
      evalJetSmooth_gradExpr F dir φ.smooth gExpr hgLow z]
    exact (frameDirDeriv_mul F dir
      (differentiable_of_smooth (contDiff_evalJetSmooth F φ.smooth fExpr))
      (differentiable_of_smooth (contDiff_evalJetSmooth F φ.smooth gExpr)) z).symm
  rw [hPoint]
  exact setIntegral_frameDirDeriv_eq_zero F dir hΨSmooth hΨComp hΨSub

/-- Null Lagrangian identity Lemma 4.3 (`null_zero`) on `H2Zero Ω`. -/
theorem h2Zero_null_zero {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (u : H2Zero Ω)
    (P : BivarPoly) (w : DerivOrder) (flipped : Bool)
    (hw : w.isLowOrder = true) :
    evalForm (evalKey (jetMoment Ω hΩ F u.1)) (nullIdentity P w flipped) = 0 := by
  let triple := if flipped then (true, false, DerivOrder.uxx) else (false, true, DerivOrder.uyy)
  let firstDir := triple.1
  let secondDir := triple.2.1
  let pureOrder := triple.2.2
  let fExpr : JetExpr := [(w, P)]
  let pureExpr : JetExpr := [(pureOrder, constPoly)]
  let mixExpr : JetExpr := [(.uxy, constPoly)]
  have hEval (f : JetL2 Ω) :
      evalForm (evalKey (jetMoment Ω hΩ F f)) (nullIdentity P w flipped) =
        ⟪evalJetLp Ω hΩ F f (gradExpr fExpr firstDir), evalJetLp Ω hΩ F f pureExpr⟫ -
          ⟪evalJetLp Ω hΩ F f (gradExpr fExpr secondDir), evalJetLp Ω hΩ F f mixExpr⟫ := by
    unfold nullIdentity
    change evalForm (evalKey (jetMoment Ω hΩ F f))
      (formAdd (innerForm (gradExpr fExpr firstDir) pureExpr)
        (innerForm (gradExpr fExpr secondDir) mixExpr) (-1)) = _
    rw [evalForm_formAdd, evalForm_innerForm_eq_inner, evalForm_innerForm_eq_inner]
    push_cast
    ring
  rw [hEval u.1]
  revert u
  apply h2Zero_eq_of_smooth
    ((continuous_inner.comp ((continuous_evalJetLp Ω hΩ F (gradExpr fExpr firstDir)).prodMk
      (continuous_evalJetLp Ω hΩ F pureExpr))).sub
      (continuous_inner.comp ((continuous_evalJetLp Ω hΩ F (gradExpr fExpr secondDir)).prodMk
      (continuous_evalJetLp Ω hΩ F mixExpr))))
    continuous_const
  intro φ
  dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  rw [inner_evalJetLp_smoothJetLp, inner_evalJetLp_smoothJetLp]
  have hfLow : ∀ p ∈ fExpr, p.1.isLowOrder = true := by
    intro p hp; simp only [fExpr, List.mem_singleton] at hp; rw [hp]; exact hw
  let ΨPure : ℝ × ℝ → ℝ :=
    fun z => evalJetSmooth F φ.toFun fExpr z * frameRawDeriv F pureOrder φ.toFun z
  let ΨMix : ℝ × ℝ → ℝ :=
    fun z => evalJetSmooth F φ.toFun fExpr z * frameRawDeriv F .uxy φ.toFun z
  have hΨPureSmooth : ContDiff ℝ smoothOrder ΨPure :=
    (contDiff_evalJetSmooth F φ.smooth fExpr).mul (contDiff_frameRawDeriv F pureOrder φ.smooth)
  have hΨMixSmooth : ContDiff ℝ smoothOrder ΨMix :=
    (contDiff_evalJetSmooth F φ.smooth fExpr).mul (contDiff_frameRawDeriv F .uxy φ.smooth)
  have hΨPureComp : HasCompactSupport ΨPure :=
    (hasCompactSupport_evalJetSmooth F φ.compactSupport fExpr).mul_right
  have hΨMixComp : HasCompactSupport ΨMix :=
    (hasCompactSupport_evalJetSmooth F φ.compactSupport fExpr).mul_right
  have hΨPureSub : tsupport ΨPure ⊆ Ω :=
    ((tsupport_mul_left_subset _ _).trans
      (tsupport_evalJetSmooth_subset F φ.toFun fExpr)).trans φ.tsupport_subset
  have hΨMixSub : tsupport ΨMix ⊆ Ω :=
    ((tsupport_mul_left_subset _ _).trans
      (tsupport_evalJetSmooth_subset F φ.toFun fExpr)).trans φ.tsupport_subset
  have hIntPure : IntegrableOn
      (fun z => evalJetSmooth F φ.toFun (gradExpr fExpr firstDir) z *
        evalJetSmooth F φ.toFun pureExpr z) Ω volume :=
    (((contDiff_evalJetSmooth F φ.smooth (gradExpr fExpr firstDir)).mul
      (contDiff_evalJetSmooth F φ.smooth pureExpr)).continuous.integrable_of_hasCompactSupport
      ((hasCompactSupport_evalJetSmooth F φ.compactSupport
        (gradExpr fExpr firstDir)).mul_right)).integrableOn
  have hIntMix : IntegrableOn
      (fun z => evalJetSmooth F φ.toFun (gradExpr fExpr secondDir) z *
        evalJetSmooth F φ.toFun mixExpr z) Ω volume :=
    (((contDiff_evalJetSmooth F φ.smooth (gradExpr fExpr secondDir)).mul
      (contDiff_evalJetSmooth F φ.smooth mixExpr)).continuous.integrable_of_hasCompactSupport
      ((hasCompactSupport_evalJetSmooth F φ.compactSupport
        (gradExpr fExpr secondDir)).mul_right)).integrableOn
  rw [← integral_sub hIntPure hIntMix]
  have hIntDirPure : IntegrableOn (frameDirDeriv F firstDir ΨPure) Ω volume :=
    ((contDiff_frameDirDeriv F firstDir hΨPureSmooth).continuous.integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.intro hΨPureComp.isCompact
        intro z hz
        have hOut : z ∉ tsupport ΨPure := hz
        have hDxZ : dx ΨPure z = 0 :=
          apply_eq_zero_of_nmem_tsupport (fun hm => hOut (tsupport_dx_subset ΨPure hm))
        have hDyZ : dy ΨPure z = 0 :=
          apply_eq_zero_of_nmem_tsupport (fun hm => hOut (tsupport_dy_subset ΨPure hm))
        cases firstDir <;> simp [frameDirDeriv, hDxZ, hDyZ])).integrableOn
  have hIntDirMix : IntegrableOn (frameDirDeriv F secondDir ΨMix) Ω volume :=
    ((contDiff_frameDirDeriv F secondDir hΨMixSmooth).continuous.integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.intro hΨMixComp.isCompact
        intro z hz
        have hOut : z ∉ tsupport ΨMix := hz
        have hDxZ : dx ΨMix z = 0 :=
          apply_eq_zero_of_nmem_tsupport (fun hm => hOut (tsupport_dx_subset ΨMix hm))
        have hDyZ : dy ΨMix z = 0 :=
          apply_eq_zero_of_nmem_tsupport (fun hm => hOut (tsupport_dy_subset ΨMix hm))
        cases secondDir <;> simp [frameDirDeriv, hDxZ, hDyZ])).integrableOn
  have hPoint :
      (fun z =>
        evalJetSmooth F φ.toFun (gradExpr fExpr firstDir) z *
          evalJetSmooth F φ.toFun pureExpr z -
        evalJetSmooth F φ.toFun (gradExpr fExpr secondDir) z *
          evalJetSmooth F φ.toFun mixExpr z) =
      fun z => frameDirDeriv F firstDir ΨPure z - frameDirDeriv F secondDir ΨMix z := by
    funext z
    have hPureEval : evalJetSmooth F φ.toFun pureExpr z = frameRawDeriv F pureOrder φ.toFun z := by
      simp [pureExpr, evalJetSmooth, evalBivarPoly_constPoly]
    have hMixEval : evalJetSmooth F φ.toFun mixExpr z = frameRawDeriv F .uxy φ.toFun z := by
      simp [mixExpr, evalJetSmooth, evalBivarPoly_constPoly]
    have hCancel :
        frameDirDeriv F firstDir (frameRawDeriv F pureOrder φ.toFun) z =
          frameDirDeriv F secondDir (frameRawDeriv F .uxy φ.toFun) z := by
      have hc := frameDirDeriv_pure_eq_mixed F flipped φ.smooth z
      cases flipped <;> exact hc
    rw [hPureEval, hMixEval,
      evalJetSmooth_gradExpr F firstDir φ.smooth fExpr hfLow z,
      evalJetSmooth_gradExpr F secondDir φ.smooth fExpr hfLow z]
    dsimp only [ΨPure, ΨMix]
    rw [frameDirDeriv_mul F firstDir
          (differentiable_of_smooth (contDiff_evalJetSmooth F φ.smooth fExpr))
          (differentiable_of_smooth (contDiff_frameRawDeriv F pureOrder φ.smooth)) z,
        frameDirDeriv_mul F secondDir
          (differentiable_of_smooth (contDiff_evalJetSmooth F φ.smooth fExpr))
          (differentiable_of_smooth (contDiff_frameRawDeriv F .uxy φ.smooth)) z,
        hCancel]
    ring
  rw [hPoint, integral_sub hIntDirPure hIntDirMix,
    setIntegral_frameDirDeriv_eq_zero F firstDir hΨPureSmooth hΨPureComp hΨPureSub,
    setIntegral_frameDirDeriv_eq_zero F secondDir hΨMixSmooth hΨMixComp hΨMixSub, sub_zero]

private theorem isLowOrder_timesPoly_uExpr (P : BivarPoly) :
    ∀ p ∈ timesPoly P uExpr, p.1.isLowOrder = true := by
  unfold timesPoly uExpr
  dsimp only [List.foldl_cons, List.foldl_nil]
  exact isLowOrder_jetInsert rfl (fun _ h => by simp at h)

private theorem isLowOrder_grad_timesPoly_uExpr (P : BivarPoly) (dir : Bool) :
    ∀ p ∈ gradExpr (timesPoly P uExpr) dir, p.1.isLowOrder = true := by
  have hStep : ∀ (E : JetExpr), (∀ q ∈ E, q.1 = DerivOrder.u) →
      ∀ acc : JetExpr, (∀ p ∈ acc, p.1.isLowOrder = true) →
        ∀ p ∈ E.foldl (fun accCur (β, Q) =>
          let accFirst := jetInsert β (polyDiff Q dir) 1 accCur
          jetInsert (β.raiseDir dir) Q 1 accFirst) acc, p.1.isLowOrder = true := by
    intro E
    induction E with
    | nil => intro _ acc hAcc; exact hAcc
    | cons hd rest ih =>
      rcases hd with ⟨β, Q⟩
      intro hAllU acc hAcc
      have hβEq : β = .u := hAllU (β, Q) (by simp)
      subst hβEq
      have hRaiseLow : (DerivOrder.u.raiseDir dir).isLowOrder = true := by
        cases dir <;> rfl
      apply ih (fun q hq => hAllU q (List.mem_cons_of_mem _ hq))
      exact isLowOrder_jetInsert hRaiseLow (isLowOrder_jetInsert rfl hAcc)
  unfold gradExpr
  apply hStep (timesPoly P uExpr) _ [] (fun _ h => by simp at h)
  unfold timesPoly uExpr
  dsimp only [List.foldl_cons, List.foldl_nil, jetInsert]
  split_ifs
  · intro _ h; simp at h
  · intro q hq; simp only [List.mem_singleton] at hq; rw [hq]

/-- Polynomial multiplier abbreviation on `H2Zero Ω` in frame `F`. -/
noncomputable def mulPolyH2 {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (P : BivarPoly) (u : H2Zero Ω) : H2Zero Ω :=
  mulSmoothH2 hΩ (evalBivarPoly F P) (contDiff_evalBivarPoly F P) u

theorem evalJetLp_uExpr_eq {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (f : JetL2 Ω) :
    evalJetLp Ω hΩ F f uExpr = frameJet Ω F f .u := by
  dsimp only [uExpr, evalJetLp]
  rw [add_zero,
    mulContLp_congr_weight hΩ (contDiff_evalBivarPoly F constPoly).continuous
      continuous_const (evalBivarPoly_constPoly F),
    mulContLp_one]

theorem evalJetLp_grad_uExpr_eq {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (u : H2Zero Ω) (dir : Bool) :
    evalJetLp Ω hΩ F u.1 (gradExpr uExpr dir) =
      frameJet Ω F u.1 (if !dir then .ux else .uy) := by
  revert u
  apply h2Zero_eq_of_smooth
    (continuous_evalJetLp Ω hΩ F (gradExpr uExpr dir))
    (continuous_frameJet Ω F (if !dir then .ux else .uy))
  intro φ
  rw [Lp.ext_iff]
  filter_upwards [evalJetLp_smoothJetLp_coeFn hΩ F φ (gradExpr uExpr dir),
    frameJet_smoothJetLp_coeFn F φ (if !dir then .ux else .uy)] with z hLeft hRight
  rw [hLeft, hRight,
    evalJetSmooth_gradExpr F dir φ.smooth uExpr
      (fun p hp => by simp only [uExpr, List.mem_singleton] at hp; rw [hp]; rfl) z]
  have hBase : evalJetSmooth F φ.toFun uExpr = φ.toFun := by
    funext p; simp [uExpr, evalJetSmooth, evalBivarPoly_constPoly, frameRawDeriv]
  rw [hBase]
  cases dir <;> rfl

theorem evalJetLp_lap_uExpr_eq {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (u : H2Zero Ω) :
    evalJetLp Ω hΩ F u.1 (lapExpr uExpr) =
      frameJet Ω F u.1 .uxx + frameJet Ω F u.1 .uyy := by
  revert u
  apply h2Zero_eq_of_smooth
    (continuous_evalJetLp Ω hΩ F (lapExpr uExpr))
    ((continuous_frameJet Ω F .uxx).add (continuous_frameJet Ω F .uyy))
  intro φ
  dsimp only [Pi.add_apply]
  rw [Lp.ext_iff]
  filter_upwards [evalJetLp_smoothJetLp_coeFn hΩ F φ (lapExpr uExpr),
    Lp.coeFn_add (frameJet Ω F (smoothJetLp Ω φ) .uxx) (frameJet Ω F (smoothJetLp Ω φ) .uyy),
    frameJet_smoothJetLp_coeFn F φ .uxx, frameJet_smoothJetLp_coeFn F φ .uyy]
    with z hLap hAdd hXX hYY
  rw [hLap, hAdd, Pi.add_apply, hXX, hYY]
  unfold lapExpr
  rw [evalJetSmooth_jetAdd]
  have hBase : evalJetSmooth F φ.toFun uExpr = φ.toFun := by
    funext p; simp [uExpr, evalJetSmooth, evalBivarPoly_constPoly, frameRawDeriv]
  have hLowGrad (dir : Bool) : ∀ p ∈ gradExpr uExpr dir, p.1.isLowOrder = true := by
    have hAll : (gradExpr uExpr dir).all (fun q => q.1.isLowOrder) = true := by
      cases dir <;> decide
    exact List.all_eq_true.mp hAll
  rw [evalJetSmooth_gradExpr F false φ.smooth (gradExpr uExpr false) (hLowGrad false) z,
    evalJetSmooth_gradExpr F true φ.smooth (gradExpr uExpr true) (hLowGrad true) z]
  have hGradX : evalJetSmooth F φ.toFun (gradExpr uExpr false) = frameRawDeriv F .ux φ.toFun := by
    funext p
    rw [evalJetSmooth_gradExpr F false φ.smooth uExpr
      (fun q hq => by simp only [uExpr, List.mem_singleton] at hq; rw [hq]; rfl) p, hBase]
    rfl
  have hGradY : evalJetSmooth F φ.toFun (gradExpr uExpr true) = frameRawDeriv F .uy φ.toFun := by
    funext p
    rw [evalJetSmooth_gradExpr F true φ.smooth uExpr
      (fun q hq => by simp only [uExpr, List.mem_singleton] at hq; rw [hq]; rfl) p, hBase]
    rfl
  rw [hGradX, hGradY,
    frameDirDeriv_frameRawDeriv F false .ux rfl φ.smooth z,
    frameDirDeriv_frameRawDeriv F true .uy rfl φ.smooth z]
  dsimp only [DerivOrder.raiseDir]
  push_cast
  ring

theorem evalJetLp_timesPoly_u_eq {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (P : BivarPoly) (u : H2Zero Ω) :
    evalJetLp Ω hΩ F u.1 (timesPoly P uExpr) =
      frameJet Ω F (mulPolyH2 hΩ F P u).1 .u := by
  change evalJetLp Ω hΩ F u.1 (timesPoly P uExpr) =
    frameJet Ω F (mulSmoothJet Ω hΩ (evalBivarPoly F P) (contDiff_evalBivarPoly F P) u.1) .u
  revert u
  apply h2Zero_eq_of_smooth
    (continuous_evalJetLp Ω hΩ F (timesPoly P uExpr))
    ((continuous_frameJet Ω F .u).comp
      (continuous_mulSmoothJet Ω hΩ (evalBivarPoly F P) (contDiff_evalBivarPoly F P)))
  intro φ
  dsimp only [Function.comp_apply]
  rw [mulSmoothJet_smoothJetLp hΩ (contDiff_evalBivarPoly F P) φ, Lp.ext_iff]
  filter_upwards [evalJetLp_smoothJetLp_coeFn hΩ F φ (timesPoly P uExpr),
    frameJet_smoothJetLp_coeFn F (φ.mulSmooth (contDiff_evalBivarPoly F P)) .u]
    with z hLeft hRight
  rw [hLeft, hRight, evalJetSmooth_timesPoly]
  simp [uExpr, evalJetSmooth, evalBivarPoly_constPoly, frameRawDeriv,
    SmoothCompactSupport.mulSmooth]

theorem evalJetLp_grad_timesPoly_eq {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (P : BivarPoly) (dir : Bool) (u : H2Zero Ω) :
    evalJetLp Ω hΩ F u.1 (gradExpr (timesPoly P uExpr) dir) =
      frameJet Ω F (mulPolyH2 hΩ F P u).1 (if !dir then .ux else .uy) := by
  change evalJetLp Ω hΩ F u.1 (gradExpr (timesPoly P uExpr) dir) =
    frameJet Ω F (mulSmoothJet Ω hΩ (evalBivarPoly F P) (contDiff_evalBivarPoly F P) u.1)
      (if !dir then .ux else .uy)
  revert u
  apply h2Zero_eq_of_smooth
    (continuous_evalJetLp Ω hΩ F (gradExpr (timesPoly P uExpr) dir))
    ((continuous_frameJet Ω F (if !dir then .ux else .uy)).comp
      (continuous_mulSmoothJet Ω hΩ (evalBivarPoly F P) (contDiff_evalBivarPoly F P)))
  intro φ
  dsimp only [Function.comp_apply]
  rw [mulSmoothJet_smoothJetLp hΩ (contDiff_evalBivarPoly F P) φ, Lp.ext_iff]
  filter_upwards [evalJetLp_smoothJetLp_coeFn hΩ F φ (gradExpr (timesPoly P uExpr) dir),
    frameJet_smoothJetLp_coeFn F (φ.mulSmooth (contDiff_evalBivarPoly F P))
      (if !dir then .ux else .uy)]
    with z hLeft hRight
  rw [hLeft, hRight,
    evalJetSmooth_gradExpr F dir φ.smooth (timesPoly P uExpr) (isLowOrder_timesPoly_uExpr P) z]
  have hBase : evalJetSmooth F φ.toFun (timesPoly P uExpr) =
      (φ.mulSmooth (contDiff_evalBivarPoly F P)).toFun := by
    funext p
    rw [evalJetSmooth_timesPoly]
    simp [uExpr, evalJetSmooth, evalBivarPoly_constPoly, frameRawDeriv,
      SmoothCompactSupport.mulSmooth]
  rw [hBase]
  cases dir <;> rfl

theorem evalJetLp_lap_timesPoly_eq {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (P : BivarPoly) (u : H2Zero Ω) :
    evalJetLp Ω hΩ F u.1 (lapExpr (timesPoly P uExpr)) =
      frameJet Ω F (mulPolyH2 hΩ F P u).1 .uxx +
        frameJet Ω F (mulPolyH2 hΩ F P u).1 .uyy := by
  change evalJetLp Ω hΩ F u.1 (lapExpr (timesPoly P uExpr)) =
    frameJet Ω F (mulSmoothJet Ω hΩ (evalBivarPoly F P) (contDiff_evalBivarPoly F P) u.1) .uxx +
      frameJet Ω F (mulSmoothJet Ω hΩ (evalBivarPoly F P) (contDiff_evalBivarPoly F P) u.1) .uyy
  revert u
  apply h2Zero_eq_of_smooth
    (continuous_evalJetLp Ω hΩ F (lapExpr (timesPoly P uExpr)))
    (((continuous_frameJet Ω F .uxx).add (continuous_frameJet Ω F .uyy)).comp
      (continuous_mulSmoothJet Ω hΩ (evalBivarPoly F P) (contDiff_evalBivarPoly F P)))
  intro φ
  dsimp only [Function.comp_apply, Pi.add_apply]
  set ψ := φ.mulSmooth (contDiff_evalBivarPoly F P)
  rw [mulSmoothJet_smoothJetLp hΩ (contDiff_evalBivarPoly F P) φ, Lp.ext_iff]
  filter_upwards [evalJetLp_smoothJetLp_coeFn hΩ F φ (lapExpr (timesPoly P uExpr)),
    Lp.coeFn_add (frameJet Ω F (smoothJetLp Ω ψ) .uxx) (frameJet Ω F (smoothJetLp Ω ψ) .uyy),
    frameJet_smoothJetLp_coeFn F ψ .uxx, frameJet_smoothJetLp_coeFn F ψ .uyy]
    with z hLap hAdd hXX hYY
  rw [hLap, hAdd, Pi.add_apply, hXX, hYY]
  unfold lapExpr
  rw [evalJetSmooth_jetAdd,
    evalJetSmooth_gradExpr F false φ.smooth (gradExpr (timesPoly P uExpr) false)
      (isLowOrder_grad_timesPoly_uExpr P false) z,
    evalJetSmooth_gradExpr F true φ.smooth (gradExpr (timesPoly P uExpr) true)
      (isLowOrder_grad_timesPoly_uExpr P true) z]
  have hBase : evalJetSmooth F φ.toFun (timesPoly P uExpr) = ψ.toFun := by
    funext p
    rw [evalJetSmooth_timesPoly]
    simp [ψ, uExpr, evalJetSmooth, evalBivarPoly_constPoly, frameRawDeriv,
      SmoothCompactSupport.mulSmooth]
  have hGradX : evalJetSmooth F φ.toFun (gradExpr (timesPoly P uExpr) false) =
      frameRawDeriv F .ux ψ.toFun := by
    funext p
    rw [evalJetSmooth_gradExpr F false φ.smooth (timesPoly P uExpr)
      (isLowOrder_timesPoly_uExpr P) p, hBase]
    rfl
  have hGradY : evalJetSmooth F φ.toFun (gradExpr (timesPoly P uExpr) true) =
      frameRawDeriv F .uy ψ.toFun := by
    funext p
    rw [evalJetSmooth_gradExpr F true φ.smooth (timesPoly P uExpr)
      (isLowOrder_timesPoly_uExpr P) p, hBase]
    rfl
  rw [hGradX, hGradY,
    frameDirDeriv_frameRawDeriv F false .ux rfl ψ.smooth z,
    frameDirDeriv_frameRawDeriv F true .uy rfl ψ.smooth z]
  dsimp only [DerivOrder.raiseDir]
  push_cast
  ring

theorem evalForm_aForm_poly_poly {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (u : H2Zero Ω) (P Q : BivarPoly) :
    evalForm (evalKey (jetMoment Ω hΩ F u.1))
        (aForm (timesPoly P uExpr) (timesPoly Q uExpr)) =
      (F.scale⁻¹ ^ 4) * aFormH2 Ω (mulPolyH2 hΩ F P u) (mulPolyH2 hΩ F Q u) := by
  unfold aForm aFormH2
  rw [evalForm_innerForm_eq_inner, evalJetLp_lap_timesPoly_eq, evalJetLp_lap_timesPoly_eq,
    frame_aForm_eq]

theorem evalForm_aForm_u_poly {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (u : H2Zero Ω) (P : BivarPoly) :
    evalForm (evalKey (jetMoment Ω hΩ F u.1)) (aForm uExpr (timesPoly P uExpr)) =
      (F.scale⁻¹ ^ 4) * aFormH2 Ω u (mulPolyH2 hΩ F P u) := by
  unfold aForm aFormH2
  rw [evalForm_innerForm_eq_inner, evalJetLp_lap_uExpr_eq, evalJetLp_lap_timesPoly_eq,
    frame_aForm_eq]

theorem evalForm_bForm_poly_poly {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (kind : ProblemKind) (F : SimilarityFrame) (u : H2Zero Ω) (P Q : BivarPoly) :
    evalForm (evalKey (jetMoment Ω hΩ F u.1))
        (bForm kind (timesPoly P uExpr) (timesPoly Q uExpr)) =
      bScale kind F.scale * bFormH2 Ω kind (mulPolyH2 hΩ F P u) (mulPolyH2 hΩ F Q u) := by
  cases kind with
  | buckling =>
    unfold bForm dirichletForm bFormH2 bScale
    rw [evalForm_formAdd, evalForm_innerForm_eq_inner, evalForm_innerForm_eq_inner,
      evalJetLp_grad_timesPoly_eq, evalJetLp_grad_timesPoly_eq,
      evalJetLp_grad_timesPoly_eq, evalJetLp_grad_timesPoly_eq]
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.cast_one,
      one_mul]
    exact frame_grad_inner_eq Ω F (mulPolyH2 hΩ F P u).1 (mulPolyH2 hΩ F Q u).1
  | plate =>
    unfold bForm bFormH2 bFormJet bScale
    rw [evalForm_innerForm_eq_inner, evalJetLp_timesPoly_u_eq, evalJetLp_timesPoly_u_eq, one_mul]
    rfl

theorem evalForm_bForm_poly_u {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (kind : ProblemKind) (F : SimilarityFrame) (u : H2Zero Ω) (P : BivarPoly) :
    evalForm (evalKey (jetMoment Ω hΩ F u.1)) (bForm kind (timesPoly P uExpr) uExpr) =
      bScale kind F.scale * bFormH2 Ω kind (mulPolyH2 hΩ F P u) u := by
  cases kind with
  | buckling =>
    unfold bForm dirichletForm bFormH2 bScale
    rw [evalForm_formAdd, evalForm_innerForm_eq_inner, evalForm_innerForm_eq_inner,
      evalJetLp_grad_timesPoly_eq, evalJetLp_grad_uExpr_eq,
      evalJetLp_grad_timesPoly_eq, evalJetLp_grad_uExpr_eq]
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.cast_one,
      one_mul]
    exact frame_grad_inner_eq Ω F (mulPolyH2 hΩ F P u).1 u.1
  | plate =>
    unfold bForm bFormH2 bFormJet bScale
    rw [evalForm_innerForm_eq_inner, evalJetLp_timesPoly_u_eq, evalJetLp_uExpr_eq, one_mul]
    rfl

theorem evalForm_bForm_u_poly {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (kind : ProblemKind) (F : SimilarityFrame) (u : H2Zero Ω) (P : BivarPoly) :
    evalForm (evalKey (jetMoment Ω hΩ F u.1)) (bForm kind uExpr (timesPoly P uExpr)) =
      bScale kind F.scale * bFormH2 Ω kind u (mulPolyH2 hΩ F P u) := by
  cases kind with
  | buckling =>
    unfold bForm dirichletForm bFormH2 bScale
    rw [evalForm_formAdd, evalForm_innerForm_eq_inner, evalForm_innerForm_eq_inner,
      evalJetLp_grad_uExpr_eq, evalJetLp_grad_timesPoly_eq,
      evalJetLp_grad_uExpr_eq, evalJetLp_grad_timesPoly_eq]
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.cast_one,
      one_mul]
    exact frame_grad_inner_eq Ω F u.1 (mulPolyH2 hΩ F P u).1
  | plate =>
    unfold bForm bFormH2 bFormJet bScale
    rw [evalForm_innerForm_eq_inner, evalJetLp_uExpr_eq, evalJetLp_timesPoly_u_eq, one_mul]
    rfl

theorem evalForm_bForm_u_u {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (kind : ProblemKind) (F : SimilarityFrame) (u : H2Zero Ω) :
    evalForm (evalKey (jetMoment Ω hΩ F u.1)) (bForm kind uExpr uExpr) =
      bScale kind F.scale * bFormH2 Ω kind u u := by
  cases kind with
  | buckling =>
    unfold bForm dirichletForm bFormH2 bScale
    rw [evalForm_formAdd, evalForm_innerForm_eq_inner, evalForm_innerForm_eq_inner,
      evalJetLp_grad_uExpr_eq, evalJetLp_grad_uExpr_eq]
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.cast_one,
      one_mul]
    exact frame_grad_inner_eq Ω F u.1 u.1
  | plate =>
    unfold bForm bFormH2 bFormJet bScale
    rw [evalForm_innerForm_eq_inner, evalJetLp_uExpr_eq, one_mul]
    rfl

/-- Trial linear combination $\sum_{(\eta, P) \in \mathrm{ws}} \eta \cdot (P u) \in H^2_0(\Omega)$. -/
noncomputable def polyComboH2 {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (u : H2Zero Ω) : List (ℝ × BivarPoly) → H2Zero Ω
  | [] => 0
  | (η, P) :: rest => η • mulPolyH2 hΩ F P u + polyComboH2 hΩ F u rest

private theorem aFormH2_zero_left (Ω : Set (ℝ × ℝ)) (g : H2Zero Ω) :
    aFormH2 Ω 0 g = 0 := by
  unfold aFormH2 aFormJet
  change ⟪(0 : JetL2 Ω).ofLp .uxx + (0 : JetL2 Ω).ofLp .uyy, _⟫ = 0
  simp

private theorem aFormH2_zero_right (Ω : Set (ℝ × ℝ)) (f : H2Zero Ω) :
    aFormH2 Ω f 0 = 0 := by
  rw [show aFormH2 Ω f 0 = aFormH2 Ω 0 f from aFormJet_symm Ω f.1 (0 : H2Zero Ω).1]
  exact aFormH2_zero_left Ω f

private theorem bFormH2_zero_left (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (g : H2Zero Ω) :
    bFormH2 Ω kind 0 g = 0 := by
  cases kind <;> unfold bFormH2 bFormJet
  · change ⟪(0 : JetL2 Ω).ofLp .ux, _⟫ + ⟪(0 : JetL2 Ω).ofLp .uy, _⟫ = 0; simp
  · change ⟪(0 : JetL2 Ω).ofLp .u, _⟫ = 0; simp

private theorem bFormH2_zero_right (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f : H2Zero Ω) :
    bFormH2 Ω kind f 0 = 0 := by
  rw [show bFormH2 Ω kind f 0 = bFormH2 Ω kind 0 f from bFormJet_symm Ω kind f.1 (0 : H2Zero Ω).1]
  exact bFormH2_zero_left Ω kind f

theorem evalPolyLinear_bForm_eq {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (kind : ProblemKind) (F : SimilarityFrame) (u : H2Zero Ω) (ws : List (ℝ × BivarPoly)) :
    evalPolyLinear (evalKey (jetMoment Ω hΩ F u.1)) (bForm kind) ws =
      bScale kind F.scale * bFormH2 Ω kind (polyComboH2 hΩ F u ws) u := by
  unfold evalPolyLinear
  induction ws with
  | nil => simp [polyComboH2, bFormH2_zero_left]
  | cons hd rest ih =>
    rcases hd with ⟨η, P⟩
    rw [List.map_cons, List.sum_cons, ih]
    dsimp only [polyComboH2]
    rw [evalForm_bForm_poly_u]
    unfold bFormH2
    change η * (bScale kind F.scale * bFormJet Ω kind (mulPolyH2 hΩ F P u).1 u.1) +
        bScale kind F.scale * bFormJet Ω kind (polyComboH2 hΩ F u rest).1 u.1 =
      bScale kind F.scale *
        bFormJet Ω kind (η • (mulPolyH2 hΩ F P u).1 + (polyComboH2 hΩ F u rest).1) u.1
    rw [bFormJet_add_left, bFormJet_smul_left]
    ring

theorem evalPolyBilin_bForm_eq {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (kind : ProblemKind) (F : SimilarityFrame) (u : H2Zero Ω)
    (wsLeft wsRight : List (ℝ × BivarPoly)) :
    evalPolyBilin (evalKey (jetMoment Ω hΩ F u.1)) (bForm kind) wsLeft wsRight =
      bScale kind F.scale *
        bFormH2 Ω kind (polyComboH2 hΩ F u wsLeft) (polyComboH2 hΩ F u wsRight) := by
  have hRight (fLeft : H2Zero Ω) (ηLeft : ℝ) :
      ∀ ws : List (ℝ × BivarPoly),
        (ws.map fun (ηRight, Q) =>
          ηLeft * ηRight * (bScale kind F.scale * bFormH2 Ω kind fLeft (mulPolyH2 hΩ F Q u))).sum =
        ηLeft * (bScale kind F.scale * bFormH2 Ω kind fLeft (polyComboH2 hΩ F u ws)) := by
    intro ws
    induction ws with
    | nil => simp [polyComboH2, bFormH2_zero_right]
    | cons hd rest ih =>
      rcases hd with ⟨ηRight, Q⟩
      simp only [List.map_cons, List.sum_cons, ih, polyComboH2]
      unfold bFormH2
      change ηLeft * ηRight * (bScale kind F.scale * bFormJet Ω kind fLeft.1 (mulPolyH2 hΩ F Q u).1) +
          ηLeft * (bScale kind F.scale * bFormJet Ω kind fLeft.1 (polyComboH2 hΩ F u rest).1) =
        ηLeft * (bScale kind F.scale *
          bFormJet Ω kind fLeft.1 (ηRight • (mulPolyH2 hΩ F Q u).1 + (polyComboH2 hΩ F u rest).1))
      rw [bFormJet_add_right, bFormJet_smul_right]
      ring
  unfold evalPolyBilin
  induction wsLeft with
  | nil => simp [polyComboH2, bFormH2_zero_left]
  | cons hd rest ih =>
    rcases hd with ⟨ηLeft, P⟩
    have hHead :
        (wsRight.map fun (ηRight, Q) =>
          ηLeft * ηRight *
            evalForm (evalKey (jetMoment Ω hΩ F u.1))
              (bForm kind (timesPoly P uExpr) (timesPoly Q uExpr))).sum =
        ηLeft * (bScale kind F.scale *
          bFormH2 Ω kind (mulPolyH2 hΩ F P u) (polyComboH2 hΩ F u wsRight)) := by
      rw [← hRight]
      congr 1
      apply List.map_congr_left
      intro ⟨ηRight, Q⟩ _
      dsimp only
      rw [evalForm_bForm_poly_poly]
    simp only [List.map_cons, List.sum_cons, hHead, ih, polyComboH2]
    unfold bFormH2
    change ηLeft * (bScale kind F.scale *
          bFormJet Ω kind (mulPolyH2 hΩ F P u).1 (polyComboH2 hΩ F u wsRight).1) +
        bScale kind F.scale *
          bFormJet Ω kind (polyComboH2 hΩ F u rest).1 (polyComboH2 hΩ F u wsRight).1 =
      bScale kind F.scale *
        bFormJet Ω kind (ηLeft • (mulPolyH2 hΩ F P u).1 + (polyComboH2 hΩ F u rest).1)
          (polyComboH2 hΩ F u wsRight).1
    rw [bFormJet_add_left, bFormJet_smul_left]
    ring

theorem evalPolyBilin_aForm_eq {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (F : SimilarityFrame) (u : H2Zero Ω)
    (wsLeft wsRight : List (ℝ × BivarPoly)) :
    evalPolyBilin (evalKey (jetMoment Ω hΩ F u.1)) aForm wsLeft wsRight =
      (F.scale⁻¹ ^ 4) *
        aFormH2 Ω (polyComboH2 hΩ F u wsLeft) (polyComboH2 hΩ F u wsRight) := by
  have hRight (fLeft : H2Zero Ω) (ηLeft : ℝ) :
      ∀ ws : List (ℝ × BivarPoly),
        (ws.map fun (ηRight, Q) =>
          ηLeft * ηRight * ((F.scale⁻¹ ^ 4) * aFormH2 Ω fLeft (mulPolyH2 hΩ F Q u))).sum =
        ηLeft * ((F.scale⁻¹ ^ 4) * aFormH2 Ω fLeft (polyComboH2 hΩ F u ws)) := by
    intro ws
    induction ws with
    | nil => simp [polyComboH2, aFormH2_zero_right]
    | cons hd rest ih =>
      rcases hd with ⟨ηRight, Q⟩
      simp only [List.map_cons, List.sum_cons, ih, polyComboH2]
      unfold aFormH2
      change ηLeft * ηRight * ((F.scale⁻¹ ^ 4) * aFormJet Ω fLeft.1 (mulPolyH2 hΩ F Q u).1) +
          ηLeft * ((F.scale⁻¹ ^ 4) * aFormJet Ω fLeft.1 (polyComboH2 hΩ F u rest).1) =
        ηLeft * ((F.scale⁻¹ ^ 4) *
          aFormJet Ω fLeft.1 (ηRight • (mulPolyH2 hΩ F Q u).1 + (polyComboH2 hΩ F u rest).1))
      rw [aFormJet_add_right, aFormJet_smul_right]
      ring
  unfold evalPolyBilin
  induction wsLeft with
  | nil => simp [polyComboH2, aFormH2_zero_left]
  | cons hd rest ih =>
    rcases hd with ⟨ηLeft, P⟩
    have hHead :
        (wsRight.map fun (ηRight, Q) =>
          ηLeft * ηRight *
            evalForm (evalKey (jetMoment Ω hΩ F u.1))
              (aForm (timesPoly P uExpr) (timesPoly Q uExpr))).sum =
        ηLeft * ((F.scale⁻¹ ^ 4) *
          aFormH2 Ω (mulPolyH2 hΩ F P u) (polyComboH2 hΩ F u wsRight)) := by
      rw [← hRight]
      congr 1
      apply List.map_congr_left
      intro ⟨ηRight, Q⟩ _
      dsimp only
      rw [evalForm_aForm_poly_poly]
    simp only [List.map_cons, List.sum_cons, hHead, ih, polyComboH2]
    unfold aFormH2
    change ηLeft * ((F.scale⁻¹ ^ 4) *
          aFormJet Ω (mulPolyH2 hΩ F P u).1 (polyComboH2 hΩ F u wsRight).1) +
        (F.scale⁻¹ ^ 4) *
          aFormJet Ω (polyComboH2 hΩ F u rest).1 (polyComboH2 hΩ F u wsRight).1 =
      (F.scale⁻¹ ^ 4) *
        aFormJet Ω (ηLeft • (mulPolyH2 hΩ F P u).1 + (polyComboH2 hΩ F u rest).1)
          (polyComboH2 hΩ F u wsRight).1
    rw [aFormJet_add_left, aFormJet_smul_left]
    ring

/-! ### Part 5: Minimal `PlanarWeakEigenSystem` over `H2Zero Ω` and normal-form moment theorem -/

/-- Target normalized first eigenvalue $L \in \{15, 100\}$ used by the planar moment relaxation. -/
def targetFirstScale : ProblemKind → Int
  | .buckling => 15
  | .plate => 100

theorem targetFirstScale_pos (kind : ProblemKind) : (0 : ℝ) < ((targetFirstScale kind : Int) : ℝ) := by
  cases kind <;> simp [targetFirstScale]

/-- Minimal variational spectral datum for the fourth-order problem `kind` on a planar domain
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$ over the concrete Sobolev space `H2Zero Ω`
(`PlanarSobolev.lean`, matching Section 2 of `main.tex`). Strict positivity of `firstEigenvalue`
and the entire similarity-rescaled normal-form moment system `PlanarNormalFormMoments` (Sections
3–5 of `main.tex`) are proved as theorems below rather than assumed. -/
structure PlanarWeakEigenSystem (kind : ProblemKind) (Ω : Set (ℝ × ℝ)) where
  firstEigenfunction : H2Zero Ω
  firstEigenfunction_ne_zero : firstEigenfunction ≠ 0
  firstEigenvalue : ℝ
  secondEigenvalue : ℝ
  weak_first_equation : ∀ v : H2Zero Ω,
    aFormH2 Ω firstEigenfunction v = firstEigenvalue * bFormH2 Ω kind firstEigenfunction v
  rayleigh_orthog : ∀ w : H2Zero Ω,
    bFormH2 Ω kind w firstEigenfunction = 0 →
      secondEigenvalue * bFormH2 Ω kind w w ≤ aFormH2 Ω w w

/-- On any bounded planar set $\Omega \subseteq \mathbb{R} \times \mathbb{R}$, every weak first
eigenvalue over `H2Zero Ω` is strictly positive (`0 < Λ₁(Ω)` and `0 < Γ₁(Ω)`). -/
theorem PlanarWeakEigenSystem.firstEigenvalue_pos {kind : ProblemKind} {Ω : Set (ℝ × ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : PlanarWeakEigenSystem kind Ω) :
    0 < sys.firstEigenvalue := by
  have ha_pos : 0 < aFormH2 Ω sys.firstEigenfunction sys.firstEigenfunction :=
    aFormH2_pos_of_ne_zero hΩ_bdd sys.firstEigenfunction_ne_zero
  have hb_pos : 0 < bFormH2 Ω kind sys.firstEigenfunction sys.firstEigenfunction :=
    bFormH2_pos_of_ne_zero hΩ_bdd kind sys.firstEigenfunction_ne_zero
  have heq := sys.weak_first_equation sys.firstEigenfunction
  rw [heq] at ha_pos
  exact pos_of_mul_pos_left ha_pos (le_of_lt hb_pos)

/-- Exact scale selection $s > 0$ such that $s^{-4} \lambda_1 = L \cdot \mathrm{bScale}(\mathrm{kind}, s)$
and $s^{-4} \lambda_2 = (L \cdot \lambda_2 / \lambda_1) \cdot \mathrm{bScale}(\mathrm{kind}, s)$. -/
theorem exists_normalForm_scale (kind : ProblemKind) {lam1 : ℝ} (hlam1 : 0 < lam1) (lam2 : ℝ) :
    ∃ s : ℝ, 0 < s ∧
      (s⁻¹ ^ 4) * lam1 = ((targetFirstScale kind : Int) : ℝ) * bScale kind s ∧
      (s⁻¹ ^ 4) * lam2 =
        (((targetFirstScale kind : Int) : ℝ) * (lam2 / lam1)) * bScale kind s := by
  cases kind with
  | buckling =>
    let s := Real.sqrt (lam1 / 15)
    have hDivPos : 0 < lam1 / 15 := by linarith
    have hsPos : 0 < s := Real.sqrt_pos.mpr hDivPos
    have hsSq : s ^ 2 = lam1 / 15 := Real.sq_sqrt (le_of_lt hDivPos)
    have hsNe : s ≠ 0 := hsPos.ne'
    refine ⟨s, hsPos, ?_, ?_⟩
    · dsimp only [targetFirstScale, bScale]
      push_cast
      field_simp [hsNe]
      linarith [hsSq]
    · dsimp only [targetFirstScale, bScale]
      push_cast
      field_simp [hsNe, hlam1.ne']
      rw [hsSq]; ring
  | plate =>
    let r := Real.sqrt (lam1 / 100)
    have hDivPos : 0 < lam1 / 100 := by linarith
    have hrPos : 0 < r := Real.sqrt_pos.mpr hDivPos
    have hrSq : r ^ 2 = lam1 / 100 := Real.sq_sqrt (le_of_lt hDivPos)
    let s := Real.sqrt r
    have hsPos : 0 < s := Real.sqrt_pos.mpr hrPos
    have hsSq : s ^ 2 = r := Real.sq_sqrt (le_of_lt hrPos)
    have hsFourth : s ^ 4 = lam1 / 100 := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = r ^ 2 := by rw [hsSq]
        _ = lam1 / 100 := hrSq
    have hsNe : s ≠ 0 := hsPos.ne'
    refine ⟨s, hsPos, ?_, ?_⟩
    · dsimp only [targetFirstScale, bScale]
      push_cast
      field_simp [hsNe]
      linarith [hsFourth]
    · dsimp only [targetFirstScale, bScale]
      push_cast
      field_simp [hsNe, hlam1.ne']
      rw [hsFourth]; ring

/-- **Sections 3–5 Bridge Theorem**: every weak first-eigenfunction system `PlanarWeakEigenSystem`
over `H2Zero Ω` on a bounded planar domain $\Omega \subseteq \mathbb{R} \times \mathbb{R}$ induces a
verified similarity-normalized moment realization `PlanarNormalFormMoments` at target scale
$L = \mathrm{targetFirstScale}(\mathrm{kind})$ and rescaled second eigenvalue
$L \cdot (\lambda_2 / \lambda_1)$. -/
theorem PlanarWeakEigenSystem.exists_normalFormMoments
    {kind : ProblemKind} {Ω : Set (ℝ × ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : PlanarWeakEigenSystem kind Ω) :
    Nonempty (PlanarNormalFormMoments kind (targetFirstScale kind)
      (((targetFirstScale kind : Int) : ℝ) * (sys.secondEigenvalue / sys.firstEigenvalue))) := by
  have hFirstEigPos : 0 < sys.firstEigenvalue := sys.firstEigenvalue_pos hΩ_bdd
  obtain ⟨s, hsPos, hScaleLam1, hScaleLam2⟩ :=
    exists_normalForm_scale kind hFirstEigPos sys.secondEigenvalue
  have hbScalePos : 0 < bScale kind s := bScale_pos kind hsPos
  have hbInitPos : 0 < bFormH2 Ω kind sys.firstEigenfunction sys.firstEigenfunction :=
    bFormH2_pos_of_ne_zero hΩ_bdd kind sys.firstEigenfunction_ne_zero
  have hProdPos : 0 < bScale kind s * bFormH2 Ω kind sys.firstEigenfunction sys.firstEigenfunction :=
    mul_pos hbScalePos hbInitPos
  let amp : ℝ := (Real.sqrt
    (bScale kind s * bFormH2 Ω kind sys.firstEigenfunction sys.firstEigenfunction))⁻¹
  have hAmpPos : 0 < amp := inv_pos.mpr (Real.sqrt_pos.mpr hProdPos)
  let u : H2Zero Ω := amp • sys.firstEigenfunction
  have hNormUnit : bScale kind s * bFormH2 Ω kind u u = 1 := by
    have hAmpSq : amp ^ 2 *
        (bScale kind s * bFormH2 Ω kind sys.firstEigenfunction sys.firstEigenfunction) = 1 := by
      dsimp only [amp]
      rw [inv_pow, Real.sq_sqrt (le_of_lt hProdPos), inv_mul_cancel₀ hProdPos.ne']
    unfold bFormH2 at hAmpSq ⊢
    change bScale kind s * bFormJet Ω kind (amp • sys.firstEigenfunction.1)
      (amp • sys.firstEigenfunction.1) = 1
    rw [bFormJet_smul_left, bFormJet_smul_right]
    linarith [hAmpSq]
  -- Helper functional `B_u(w) := bScale kind s * bFormH2 Ω kind (mulSmoothH2 hΩ_bdd w hw u) u`
  let BVal (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ smoothOrder w) : ℝ :=
    bScale kind s * bFormH2 Ω kind (mulSmoothH2 hΩ_bdd w hw u) u
  have hBVal_one : BVal (fun _ => (1 : ℝ)) contDiff_const = 1 := by
    dsimp only [BVal]
    rw [mulSmoothH2_one hΩ_bdd u]
    exact hNormUnit
  have hBVal_congr {wLeft wRight : ℝ × ℝ → ℝ}
      (hwLeft : ContDiff ℝ smoothOrder wLeft) (hwRight : ContDiff ℝ smoothOrder wRight)
      (heq : ∀ z, wLeft z = wRight z) :
      BVal wLeft hwLeft = BVal wRight hwRight := by
    dsimp only [BVal]
    rw [mulSmoothH2_congr_weight hΩ_bdd hwLeft hwRight heq u]
  have hBVal_add {wLeft wRight : ℝ × ℝ → ℝ}
      (hwLeft : ContDiff ℝ smoothOrder wLeft) (hwRight : ContDiff ℝ smoothOrder wRight) :
      BVal (fun z => wLeft z + wRight z) (hwLeft.add hwRight) =
        BVal wLeft hwLeft + BVal wRight hwRight := by
    dsimp only [BVal]
    rw [mulSmoothH2_add_weight hΩ_bdd hwLeft hwRight u]
    unfold bFormH2
    change bScale kind s *
      bFormJet Ω kind ((mulSmoothH2 hΩ_bdd wLeft hwLeft u).1 +
        (mulSmoothH2 hΩ_bdd wRight hwRight u).1) u.1 = _
    rw [bFormJet_add_left]
    ring
  have hBVal_const_mul (c : ℝ) {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ smoothOrder w) :
      BVal (fun z => c * w z) (contDiff_const.mul hw) = c * BVal w hw := by
    dsimp only [BVal]
    rw [mulSmoothH2_const_mul_weight hΩ_bdd c hw u]
    unfold bFormH2
    change bScale kind s * bFormJet Ω kind (c • (mulSmoothH2 hΩ_bdd w hw u).1) u.1 = _
    rw [bFormJet_smul_left]
    ring
  have hBVal_linCombo (cLeft cRight : ℝ) {wTarget wLeft wRight : ℝ × ℝ → ℝ}
      (hwTarget : ContDiff ℝ smoothOrder wTarget)
      (hwLeft : ContDiff ℝ smoothOrder wLeft) (hwRight : ContDiff ℝ smoothOrder wRight)
      (hEq : ∀ z, wTarget z = cLeft * wLeft z + cRight * wRight z) :
      BVal wTarget hwTarget = cLeft * BVal wLeft hwLeft + cRight * BVal wRight hwRight := by
    have hL : ContDiff ℝ smoothOrder (fun z => cLeft * wLeft z) := contDiff_const.mul hwLeft
    have hR : ContDiff ℝ smoothOrder (fun z => cRight * wRight z) := contDiff_const.mul hwRight
    rw [hBVal_congr hwTarget (hL.add hR) hEq, hBVal_add hL hR,
      hBVal_const_mul cLeft hwLeft, hBVal_const_mul cRight hwRight]
  -- Step 1: Unrotated scaled coordinates and translation shifts `(qX, qY)`
  let hRawX : ContDiff ℝ smoothOrder (fun z : ℝ × ℝ => s * z.1) :=
    contDiff_const.mul contDiff_fst
  let hRawY : ContDiff ℝ smoothOrder (fun z : ℝ × ℝ => s * z.2) :=
    contDiff_const.mul contDiff_snd
  let qX : ℝ := BVal (fun z => s * z.1) hRawX
  let qY : ℝ := BVal (fun z => s * z.2) hRawY
  let hatX : ℝ × ℝ → ℝ := fun z => s * z.1 - qX
  let hatY : ℝ × ℝ → ℝ := fun z => s * z.2 - qY
  have hHatXSmooth : ContDiff ℝ smoothOrder hatX := hRawX.sub contDiff_const
  have hHatYSmooth : ContDiff ℝ smoothOrder hatY := hRawY.sub contDiff_const
  have hHatXZero : BVal hatX hHatXSmooth = 0 := by
    rw [hBVal_linCombo 1 (-qX) hHatXSmooth hRawX (contDiff_const (c := (1 : ℝ))) (fun z => by dsimp only [hatX]; ring),
      hBVal_one]
    dsimp only [qX]; ring
  have hHatYZero : BVal hatY hHatYSmooth = 0 := by
    rw [hBVal_linCombo 1 (-qY) hHatYSmooth hRawY (contDiff_const (c := (1 : ℝ))) (fun z => by dsimp only [hatY]; ring),
      hBVal_one]
    dsimp only [qY]; ring
  -- Step 2: Quadrupole cancellation via radical rotation `(rotCos, rotSin)`
  let hatQuad : ℝ × ℝ → ℝ := fun z => hatX z ^ 2 - hatY z ^ 2
  let hatCross : ℝ × ℝ → ℝ := fun z => 2 * hatX z * hatY z
  have hHatQuadSmooth : ContDiff ℝ smoothOrder hatQuad :=
    (hHatXSmooth.pow 2).sub (hHatYSmooth.pow 2)
  have hHatCrossSmooth : ContDiff ℝ smoothOrder hatCross :=
    (contDiff_const.mul hHatXSmooth).mul hHatYSmooth
  let quadCos : ℝ := BVal hatQuad hHatQuadSmooth
  let quadSin : ℝ := BVal hatCross hHatCrossSmooth
  obtain ⟨rotCos, rotSin, hRotUnit, hRotKill⟩ :=
    exists_rotation_killing_quadrupole quadCos quadSin
  let F : SimilarityFrame :=
    { scale := s
      scale_pos := hsPos
      eX := (rotCos, rotSin)
      eY := (-rotSin, rotCos)
      norm_eX := by dsimp only; linarith [hRotUnit]
      norm_eY := by dsimp only; linarith [hRotUnit]
      orth_eXeY := by dsimp only; ring
      shiftX := rotCos * qX + rotSin * qY
      shiftY := -rotSin * qX + rotCos * qY }
  have hFrameXEq (z : ℝ × ℝ) : frameX F z = rotCos * hatX z + rotSin * hatY z := by
    dsimp only [frameX, F, hatX, hatY]; ring
  have hFrameYEq (z : ℝ × ℝ) : frameY F z = -rotSin * hatX z + rotCos * hatY z := by
    dsimp only [frameY, F, hatX, hatY]; ring
  have hGaugeX : evalForm (evalKey (jetMoment Ω hΩ_bdd F u.1))
      (bForm kind (timesPoly xPoly uExpr) uExpr) = 0 := by
    rw [evalForm_bForm_poly_u]
    change BVal (evalBivarPoly F xPoly) (contDiff_evalBivarPoly F xPoly) = 0
    rw [hBVal_linCombo rotCos rotSin (contDiff_evalBivarPoly F xPoly) hHatXSmooth hHatYSmooth
          (fun z => by rw [evalBivarPoly_xPoly, hFrameXEq]),
        hHatXZero, hHatYZero]
    ring
  have hGaugeY : evalForm (evalKey (jetMoment Ω hΩ_bdd F u.1))
      (bForm kind (timesPoly yPoly uExpr) uExpr) = 0 := by
    rw [evalForm_bForm_poly_u]
    change BVal (evalBivarPoly F yPoly) (contDiff_evalBivarPoly F yPoly) = 0
    rw [hBVal_linCombo (-rotSin) rotCos (contDiff_evalBivarPoly F yPoly) hHatXSmooth hHatYSmooth
          (fun z => by rw [evalBivarPoly_yPoly, hFrameYEq]),
        hHatXZero, hHatYZero]
    ring
  have hGaugeQuad : evalForm (evalKey (jetMoment Ω hΩ_bdd F u.1))
      (bForm kind (timesPoly x2MinusY2Poly uExpr) uExpr) = 0 := by
    rw [evalForm_bForm_poly_u]
    change BVal (evalBivarPoly F x2MinusY2Poly) (contDiff_evalBivarPoly F x2MinusY2Poly) = 0
    rw [hBVal_linCombo (rotCos ^ 2 - rotSin ^ 2) (2 * rotCos * rotSin)
          (contDiff_evalBivarPoly F x2MinusY2Poly) hHatQuadSmooth hHatCrossSmooth
          (fun z => by
            rw [evalBivarPoly_x2MinusY2Poly, hFrameXEq, hFrameYEq]
            dsimp only [hatQuad, hatCross]; ring)]
    exact hRotKill
  -- Step 3: Assemble `PlanarNormalFormMoments`
  refine ⟨{
    mom := jetMoment Ω hΩ_bdd F u.1
    mom_symm := jetMoment_symm hΩ_bdd F u.1
    gram_Pair_nonneg := jetMoment_gram_pair_nonneg hΩ_bdd F u.1
    gram_quad_nonneg := jetMoment_gram_quad_nonneg hΩ_bdd F u.1
    divergence_zero := h2Zero_divergence_zero hΩ_bdd F u
    null_zero := h2Zero_null_zero hΩ_bdd F u
    aForm_symm := fun P Q => by
      rw [evalForm_aForm_poly_poly, evalForm_aForm_poly_poly]
      unfold aFormH2
      rw [aFormJet_symm]
    bForm_symm := fun P Q => by
      rw [evalForm_bForm_poly_poly, evalForm_bForm_poly_poly]
      unfold bFormH2
      rw [bFormJet_symm]
    eigen_poly := fun P => by
      rw [evalForm_aForm_u_poly, evalForm_bForm_u_poly]
      have huEq : aFormH2 Ω u (mulPolyH2 hΩ_bdd F P u) =
          sys.firstEigenvalue * bFormH2 Ω kind u (mulPolyH2 hΩ_bdd F P u) := by
        have hBase := sys.weak_first_equation (mulPolyH2 hΩ_bdd F P u)
        unfold aFormH2 bFormH2 at hBase ⊢
        change aFormJet Ω (amp • sys.firstEigenfunction.1) _ =
          sys.firstEigenvalue * bFormJet Ω kind (amp • sys.firstEigenfunction.1) _
        rw [aFormJet_smul_left, bFormJet_smul_left, hBase]
        ring
      change (s⁻¹ ^ 4) * aFormH2 Ω u (mulPolyH2 hΩ_bdd F P u) =
        ((targetFirstScale kind : Int) : ℝ) *
          (bScale kind s * bFormH2 Ω kind u (mulPolyH2 hΩ_bdd F P u))
      rw [huEq, ← mul_assoc, hScaleLam1, mul_assoc]
    norm_unit := by
      rw [evalForm_bForm_u_u]
      exact hNormUnit
    gauge_x := hGaugeX
    gauge_y := hGaugeY
    gauge_quad := hGaugeQuad
    b_combo_nonneg := fun ws => by
      rw [evalPolyBilin_bForm_eq]
      exact mul_nonneg (le_of_lt hbScalePos) (bFormJet_self_nonneg Ω kind _)
    rayleigh_orthog := fun ws hOrth => by
      rw [evalPolyLinear_bForm_eq] at hOrth
      rw [evalPolyBilin_bForm_eq, evalPolyBilin_aForm_eq]
      set wTrial : H2Zero Ω := polyComboH2 hΩ_bdd F u ws
      have hbOrthU : bFormH2 Ω kind wTrial u = 0 :=
        (mul_eq_zero.mp hOrth).resolve_left hbScalePos.ne'
      have hbOrthInit : bFormH2 Ω kind wTrial sys.firstEigenfunction = 0 := by
        unfold bFormH2 at hbOrthU ⊢
        change bFormJet Ω kind wTrial.1 (amp • sys.firstEigenfunction.1) = 0 at hbOrthU
        rw [bFormJet_smul_right] at hbOrthU
        exact (mul_eq_zero.mp hbOrthU).resolve_left hAmpPos.ne'
      have hRay := sys.rayleigh_orthog wTrial hbOrthInit
      have hScalePos : (0 : ℝ) < s⁻¹ ^ 4 := by positivity
      have hScaled := mul_le_mul_of_nonneg_left hRay (le_of_lt hScalePos)
      change (((targetFirstScale kind : Int) : ℝ) *
          (sys.secondEigenvalue / sys.firstEigenvalue)) *
          (bScale kind s * bFormH2 Ω kind wTrial wTrial) ≤
        (s⁻¹ ^ 4) * aFormH2 Ω wTrial wTrial
      calc (((targetFirstScale kind : Int) : ℝ) *
              (sys.secondEigenvalue / sys.firstEigenvalue)) *
              (bScale kind s * bFormH2 Ω kind wTrial wTrial)
          = (((targetFirstScale kind : Int) : ℝ) *
              (sys.secondEigenvalue / sys.firstEigenvalue) * bScale kind s) *
              bFormH2 Ω kind wTrial wTrial := by ring
        _ = ((s⁻¹ ^ 4) * sys.secondEigenvalue) * bFormH2 Ω kind wTrial wTrial := by
            rw [hScaleLam2]
        _ = (s⁻¹ ^ 4) * (sys.secondEigenvalue * bFormH2 Ω kind wTrial wTrial) := by ring
        _ ≤ (s⁻¹ ^ 4) * aFormH2 Ω wTrial wTrial := hScaled }⟩

end TruthMines.BucklingPlateRatio
