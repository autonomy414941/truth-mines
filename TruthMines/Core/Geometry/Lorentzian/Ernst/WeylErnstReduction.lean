module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
public import TruthMines.Core.Geometry.Lorentzian.Ernst.ErnstEquations
public import TruthMines.Core.Geometry.Lorentzian.Ernst.ProlateRegularity
public import TruthMines.Core.Geometry.Lorentzian.Ernst.WeylOrbitChart
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intrinsic circular Weyl–Papapetrou Ernst reduction and Mazur identity

This bridges Core's native intrinsic circular Ricci computation
(`CircularNative.native_ricci_cyclic`, built on `ChartCurvature`) directly
to Core's scalar Ernst conservation (`Ernst.current_conservation_iff`)
and hyperbolic-plane Mazur divergence identity (`Ernst.mazur_identity_on`)
in spherical-prolate meridional coordinates `(r, y)` over a rod of any
nonnegative half-length `rod ≥ 0`.

Convention: in `CircularNative` block order, `.inl 0 = r`, `.inl 1 = y`,
`.inr 0 = φ` (axial Killing field with positive norm `X > 0`), and
`.inr 1 = t` (stationary Killing field). No positivity restriction is
placed on `g(∂_t, ∂_t)`, so ergoregions are permitted.

This module establishes only the local-to-chart-domain reduction from an
already-supplied smooth circular Weyl chart. It does not claim global
spacetime circularity or construction of a global Killing action.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Bundle Set Filter
open scoped Manifold ContDiff Matrix BigOperators Topology Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.WeylNative

noncomputable section

local notation "I₀" => 𝓘(ℝ, SpacetimeModel)

/-! ### Weyl–Papapetrou block matrices in prolate coordinates `(r, y)` -/

/-- Conformal diagonal orbit-plane block `diag(Ω / (r² - rod²), Ω / (1 - y²))`. -/
def weylOrbitBlock (rod : ℝ) (Ω : OrbitPlane → ℝ) (p : OrbitPlane) : OrbitMatrix :=
  !![Ω p / radialWeight rod p, 0; 0, Ω p / polarWeight p]

/-- Axial-first cyclic Killing Gram block
`[[X, -X w], [-X w, X w² - (r² - rod²)(1 - y²) / X]]` with `det = -ρ²`. -/
def weylGramBlock (rod : ℝ) (X w : OrbitPlane → ℝ) (p : OrbitPlane) : OrbitMatrix :=
  !![X p, -(X p * w p); -(X p * w p), X p * (w p) ^ 2 - densitySq rod p / X p]

/-- The full 4×4 block-diagonal Weyl–Papapetrou metric matrix. -/
def weylMetricMatrix (rod : ℝ) (Ω X w : OrbitPlane → ℝ) (p : OrbitPlane) :
    Matrix CircularSlot CircularSlot ℝ :=
  Matrix.fromBlocks (weylOrbitBlock rod Ω p) 0 0 (weylGramBlock rod X w p)

theorem weylOrbitBlock_symm (rod : ℝ) (Ω : OrbitPlane → ℝ) (p : OrbitPlane)
    (i j : OrbitSlot) : weylOrbitBlock rod Ω p i j = weylOrbitBlock rod Ω p j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem weylGramBlock_symm (rod : ℝ) (X w : OrbitPlane → ℝ) (p : OrbitPlane)
    (i j : OrbitSlot) : weylGramBlock rod X w p i j = weylGramBlock rod X w p j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem weylOrbitBlock_det (rod : ℝ) (Ω : OrbitPlane → ℝ) (p : OrbitPlane) :
    (weylOrbitBlock rod Ω p).det = (Ω p) ^ 2 / densitySq rod p := by
  rw [Matrix.det_fin_two]
  simp only [weylOrbitBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, densitySq]
  ring

theorem weylOrbitBlock_det_pos {rod : ℝ} (hrod : 0 ≤ rod) {Ω : OrbitPlane → ℝ}
    {p : OrbitPlane} (hp : p ∈ domain rod) (hΩ : 0 < Ω p) :
    0 < (weylOrbitBlock rod Ω p).det := by
  rw [weylOrbitBlock_det]
  exact div_pos (sq_pos_of_pos hΩ) (mul_pos (radialWeight_pos hrod hp) (polarWeight_pos hp))

theorem weylGramBlock_det {rod : ℝ} {X w : OrbitPlane → ℝ} {p : OrbitPlane} (hX : X p ≠ 0) :
    (weylGramBlock rod X w p).det = -densitySq rod p := by
  rw [Matrix.det_fin_two]
  simp only [weylGramBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hX]
  ring

theorem weylGramBlock_det_neg {rod : ℝ} (hrod : 0 ≤ rod) {X w : OrbitPlane → ℝ}
    {p : OrbitPlane} (hp : p ∈ domain rod) (hX : 0 < X p) :
    (weylGramBlock rod X w p).det < 0 := by
  rw [weylGramBlock_det hX.ne']
  exact neg_lt_zero.mpr (mul_pos (radialWeight_pos hrod hp) (polarWeight_pos hp))

theorem weylOrbitBlock_inv {rod : ℝ} {Ω : OrbitPlane → ℝ} {p : OrbitPlane}
    (ha : radialWeight rod p ≠ 0) (hb : polarWeight p ≠ 0) (hΩ : Ω p ≠ 0) :
    (weylOrbitBlock rod Ω p)⁻¹ = !![radialWeight rod p / Ω p, 0; 0, polarWeight p / Ω p] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylOrbitBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [ha, hb, hΩ]

theorem weylGramBlock_inv {rod : ℝ} {X w : OrbitPlane → ℝ} {p : OrbitPlane}
    (ha : radialWeight rod p ≠ 0) (hb : polarWeight p ≠ 0) (hX : X p ≠ 0) :
    (weylGramBlock rod X w p)⁻¹ =
      !![1 / X p - X p * (w p) ^ 2 / densitySq rod p, -(X p * w p / densitySq rod p);
         -(X p * w p / densitySq rod p), -(X p / densitySq rod p)] := by
  have hd : densitySq rod p ≠ 0 := mul_ne_zero ha hb
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylGramBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hX, hd] <;> ring

/-- Algebraic Lorentzian index-one witness for `weylMetricMatrix`: the ZAMO
vector `∂_t + w ∂_φ` is strictly timelike and its orthogonal complement is
positive definite, valid even inside ergoregions where `g_{tt} ≥ 0`. -/
theorem weylMetricMatrix_lorentzian_signature {rod : ℝ} (hrod : 0 ≤ rod)
    {Ω X w : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ domain rod)
    (hΩ : 0 < Ω p) (hX : 0 < X p) :
    let M := weylMetricMatrix rod Ω X w p
    let q (u v : CircularSlot → ℝ) := ∑ i, ∑ j, M i j * u i * v j
    ∃ t : CircularSlot → ℝ, q t t = -1 ∧
      ∀ v : CircularSlot → ℝ, q t v = 0 → v ≠ 0 → 0 < q v v := by
  dsimp only
  have ha : 0 < radialWeight rod p := radialWeight_pos hrod hp
  have hb : 0 < polarWeight p := polarWeight_pos hp
  have hρ : 0 < densitySq rod p := mul_pos ha hb
  let s : ℝ := Real.sqrt (X p / densitySq rod p)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hX hρ)
  have hs2 : s ^ 2 = X p / densitySq rod p := Real.sq_sqrt (div_pos hX hρ).le
  let t : CircularSlot → ℝ := fun
    | .inr 0 => s * w p
    | .inr 1 => s
    | .inl _ => 0
  have hqt (v : CircularSlot → ℝ) :
      (∑ i, ∑ j, weylMetricMatrix rod Ω X w p i j * t i * v j) =
        -(s * (densitySq rod p / X p)) * v (.inr 1) := by
    simp [t, weylMetricMatrix, weylOrbitBlock, weylGramBlock, Fintype.sum_sum_type, Fin.sum_univ_two]
    field_simp [hX.ne']
    ring
  refine ⟨t, ?_, ?_⟩
  · rw [hqt]
    change -(s * (densitySq rod p / X p)) * s = -1
    calc
      -(s * (densitySq rod p / X p)) * s = -(s ^ 2 * (densitySq rod p / X p)) := by ring
      _ = -1 := by rw [hs2]; field_simp [hX.ne', hρ.ne']
  · intro v horth hne
    rw [hqt] at horth
    have hcoeff : -(s * (densitySq rod p / X p)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hs.ne' (div_ne_zero hρ.ne' hX.ne'))
    have hv1 : v (.inr 1) = 0 := (mul_eq_zero.mp horth).resolve_left hcoeff
    have hqv :
        (∑ i, ∑ j, weylMetricMatrix rod Ω X w p i j * v i * v j) =
          (Ω p / radialWeight rod p) * (v (.inl 0)) ^ 2 +
          (Ω p / polarWeight p) * (v (.inl 1)) ^ 2 +
          X p * (v (.inr 0)) ^ 2 := by
      simp [weylMetricMatrix, weylOrbitBlock, weylGramBlock, hv1, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
    rw [hqv]
    have hnonzero : v (.inl 0) ≠ 0 ∨ v (.inl 1) ≠ 0 ∨ v (.inr 0) ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      funext i
      cases i <;> rename_i k <;> fin_cases k
      · exact h.1
      · exact h.2.1
      · exact h.2.2
      · exact hv1
    have t0 : 0 ≤ (Ω p / radialWeight rod p) * (v (.inl 0)) ^ 2 := by positivity
    have t1 : 0 ≤ (Ω p / polarWeight p) * (v (.inl 1)) ^ 2 := by positivity
    have t2 : 0 ≤ X p * (v (.inr 0)) ^ 2 := by positivity
    rcases hnonzero with h0 | h1 | h2
    · linarith [mul_pos (div_pos hΩ ha) (sq_pos_of_ne_zero h0)]
    · linarith [mul_pos (div_pos hΩ hb) (sq_pos_of_ne_zero h1)]
    · linarith [mul_pos hX (sq_pos_of_ne_zero h2)]

/-! ### Smoothness and derivative helpers for `weylOrbitBlock` and `weylGramBlock` -/

private theorem contDiffAt_radialWeight (rod : ℝ) (p : OrbitPlane) :
    ContDiffAt ℝ 2 (radialWeight rod) p := by
  unfold radialWeight; fun_prop

private theorem contDiffAt_polarWeight (p : OrbitPlane) :
    ContDiffAt ℝ 2 polarWeight p := by
  unfold polarWeight; fun_prop

private theorem contDiffAt_densitySq (rod : ℝ) (p : OrbitPlane) :
    ContDiffAt ℝ 2 (densitySq rod) p :=
  (contDiffAt_radialWeight rod p).mul (contDiffAt_polarWeight p)

private theorem first_eq_directional (f : OrbitPlane → ℝ) (p : OrbitPlane) (a : OrbitSlot) :
    fderiv ℝ f p (planarBasis a) = directional (directions a) f p := by
  fin_cases a <;> rfl

private theorem second_eq_directional (f : OrbitPlane → ℝ) (p : OrbitPlane) (a b : OrbitSlot) :
    fderiv ℝ (fun y => fderiv ℝ f y (planarBasis b)) p (planarBasis a) =
      directional (directions a) (directional (directions b) f) p := by
  have h : (fun y => fderiv ℝ f y (planarBasis b)) = directional (directions b) f := by
    funext y; exact first_eq_directional f y b
  rw [h]; exact first_eq_directional _ p a

private theorem diffAt_div {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) p := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul ((hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt).differentiableAt

private theorem directional_div_real (v : OrbitPlane) {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    directional v (fun y => f y / g y) p =
      (directional v f p * g p - f p * directional v g p) / (g p) ^ 2 := by
  have hi : HasFDerivAt (fun y => (g y)⁻¹) ((-((g p) ^ 2)⁻¹) • fderiv ℝ g p) p :=
    (hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt
  have hei : directional v (fun y => (g y)⁻¹) p = (-((g p) ^ 2)⁻¹) * directional v g p := by
    unfold directional; rw [hi.fderiv]; rfl
  simp_rw [div_eq_mul_inv]
  rw [directional_mul_real v hf hi.differentiableAt, hei]
  field_simp [hne]; ring

private theorem directional_neg_real (v : OrbitPlane) (f : OrbitPlane → ℝ) (p : OrbitPlane) :
    directional v (fun y => -f y) p = -directional v f p := by
  unfold directional; rw [fderiv_fun_neg]; rfl

private theorem second_directional_comm {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (u v : OrbitPlane) :
    directional u (directional v f) p = directional v (directional u f) p := by
  have hsym := hf.isSymmSndFDerivAt (n := 2) (by norm_num)
  have hd (u' w' : OrbitPlane) :
      directional u' (directional w' f) p = fderiv ℝ (fderiv ℝ f) p u' w' := by
    let L : (OrbitPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w'
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact directional_compL u' L hfd
  rw [hd u v, hd v u, hsym.eq u v]

private theorem weylOrbitBlock_diff {rod : ℝ} (hrod : 0 ≤ rod) {Ω : OrbitPlane → ℝ}
    {p : OrbitPlane} (hp : p ∈ domain rod) (hΩ : DifferentiableAt ℝ Ω p) (i j : OrbitSlot) :
    DifferentiableAt ℝ (fun y => weylOrbitBlock rod Ω y i j) p := by
  have ha : DifferentiableAt ℝ (radialWeight rod) p :=
    (contDiffAt_radialWeight rod p).differentiableAt (by norm_num)
  have hb : DifferentiableAt ℝ polarWeight p :=
    (contDiffAt_polarWeight p).differentiableAt (by norm_num)
  fin_cases i <;> fin_cases j
  · exact diffAt_div hΩ ha (radialWeight_pos hrod hp).ne'
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact diffAt_div hΩ hb (polarWeight_pos hp).ne'

private theorem weylGramBlock_contDiffAt {rod : ℝ} {X w : OrbitPlane → ℝ}
    {p : OrbitPlane} (hX : 0 < X p)
    (hXs : ContDiffAt ℝ 2 X p) (hws : ContDiffAt ℝ 2 w p) (i j : OrbitSlot) :
    ContDiffAt ℝ 2 (fun y => weylGramBlock rod X w y i j) p := by
  fin_cases i <;> fin_cases j
  · exact hXs
  · exact (hXs.mul hws).neg
  · exact (hXs.mul hws).neg
  · exact (hXs.mul (hws.pow 2)).sub ((contDiffAt_densitySq rod p).div hXs hX.ne')

theorem weyl_regularBlocks {rod : ℝ} (hrod : 0 ≤ rod) {Ω X w : OrbitPlane → ℝ}
    {U : Set OrbitPlane} (hO : IsOpen U) (hU : U ⊆ domain rod)
    (hΩs : ContDiffOn ℝ 2 Ω U) (hXs : ContDiffOn ℝ 2 X U) (hws : ContDiffOn ℝ 2 w U)
    (hΩp : ∀ p ∈ U, 0 < Ω p) (hXp : ∀ p ∈ U, 0 < X p) :
    RegularBlocks (weylOrbitBlock rod Ω) (weylGramBlock rod X w) U where
  isOpen := hO
  q_inv p hp := isUnit_iff_ne_zero.mpr (weylOrbitBlock_det_pos hrod (hU hp) (hΩp p hp)).ne'
  g_inv p hp := isUnit_iff_ne_zero.mpr (weylGramBlock_det_neg hrod (hU hp) (hXp p hp)).ne
  q_diff p hp := weylOrbitBlock_diff hrod (hU hp)
    ((hΩs.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num))
  g_diff p hp i j := (weylGramBlock_contDiffAt (hXp p hp)
    (hXs.contDiffAt (hO.mem_nhds hp)) (hws.contDiffAt (hO.mem_nhds hp)) i j).differentiableAt
    (by norm_num)

/-! ### Exact algebraic cyclic Ricci identities for Weyl–Papapetrou jets -/

private theorem ricCyclic_weyl_00_jet
    (a b r y Ω X w dΩ0 dΩ1 dX0 dX1 dw0 dw1 ddX00 ddX11 : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hΩ : Ω ≠ 0) (hX : X ≠ 0) :
    let iq : OrbitMatrix := !![a / Ω, 0; 0, b / Ω]
    let ig : OrbitMatrix := !![1 / X - X * w ^ 2 / (a * b), -(X * w / (a * b));
                                -(X * w / (a * b)), -(X / (a * b))]
    let dq : OrbitSlot → OrbitMatrix :=
      ![!![(dΩ0 * a - Ω * (2 * r)) / a ^ 2, 0; 0, dΩ0 / b],
        !![dΩ1 / a, 0; 0, (dΩ1 * b - Ω * (-2 * y)) / b ^ 2]]
    let dG : OrbitSlot → OrbitMatrix :=
      ![!![dX0, -(dX0 * w + X * dw0);
           -(dX0 * w + X * dw0),
           dX0 * w ^ 2 + 2 * X * w * dw0 - (2 * r * b * X - a * b * dX0) / X ^ 2],
        !![dX1, -(dX1 * w + X * dw1);
           -(dX1 * w + X * dw1),
           dX1 * w ^ 2 + 2 * X * w * dw1 - (a * (-2 * y) * X - a * b * dX1) / X ^ 2]]
    let ddG : OrbitSlot → OrbitSlot → OrbitMatrix :=
      fun i j => if i = 0 ∧ j = 0 then !![ddX00, 0; 0, 0]
                 else if i = 1 ∧ j = 1 then !![ddX11, 0; 0, 0]
                 else 0;
    -(2 * Ω * X) * ricCyclic iq ig dq dG ddG 0 0 =
      X * (a * ddX00 + 2 * r * dX0 + b * ddX11 - 2 * y * dX1) -
        (a * dX0 ^ 2 + b * dX1 ^ 2) +
        (a * (-(X ^ 2 / a) * dw1) ^ 2 + b * ((X ^ 2 / b) * dw0) ^ 2) := by
  dsimp only
  simp [ricCyclic, cyclicCoefficientRate, blockSymbol, Fintype.sum_sum_type,
    Fin.sum_univ_two, Matrix.mul_apply]
  field_simp [ha, hb, hΩ, hX]
  ring

private theorem ricCyclic_weyl_01_jet
    (a b r y Ω X w dΩ0 dΩ1 dX0 dX1 dw0 dw1 ddX00 ddX11 ddw00 ddw11 : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hΩ : Ω ≠ 0) (hX : X ≠ 0) :
    let iq : OrbitMatrix := !![a / Ω, 0; 0, b / Ω]
    let ig : OrbitMatrix := !![1 / X - X * w ^ 2 / (a * b), -(X * w / (a * b));
                                -(X * w / (a * b)), -(X / (a * b))]
    let dq : OrbitSlot → OrbitMatrix :=
      ![!![(dΩ0 * a - Ω * (2 * r)) / a ^ 2, 0; 0, dΩ0 / b],
        !![dΩ1 / a, 0; 0, (dΩ1 * b - Ω * (-2 * y)) / b ^ 2]]
    let dG : OrbitSlot → OrbitMatrix :=
      ![!![dX0, -(dX0 * w + X * dw0);
           -(dX0 * w + X * dw0),
           dX0 * w ^ 2 + 2 * X * w * dw0 - (2 * r * b * X - a * b * dX0) / X ^ 2],
        !![dX1, -(dX1 * w + X * dw1);
           -(dX1 * w + X * dw1),
           dX1 * w ^ 2 + 2 * X * w * dw1 - (a * (-2 * y) * X - a * b * dX1) / X ^ 2]]
    let ddG : OrbitSlot → OrbitSlot → OrbitMatrix :=
      fun i j => if i = 0 ∧ j = 0 then !![ddX00, -(ddX00 * w + 2 * dX0 * dw0 + X * ddw00); 0, 0]
                 else if i = 1 ∧ j = 1 then !![ddX11, -(ddX11 * w + 2 * dX1 * dw1 + X * ddw11); 0, 0]
                 else 0;
    (2 * Ω * X / (a * b)) *
        (ricCyclic iq ig dq dG ddG 0 1 + w * ricCyclic iq ig dq dG ddG 0 0) =
      (2 * X * dX0 * dw0 + X ^ 2 * ddw00) / b +
        (2 * X * dX1 * dw1 + X ^ 2 * ddw11) / a := by
  dsimp only
  simp [ricCyclic, cyclicCoefficientRate, blockSymbol, Fintype.sum_sum_type,
    Fin.sum_univ_two, Matrix.mul_apply]
  field_simp [ha, hb, hΩ, hX]
  ring

/-! ### Twist differential relation and exact first/second block jets -/

/-- Genuine Weyl frame-dragging dual differential relation in prolate meridional
coordinates `(r, y)`: `∂_r Y = -(X² / a) ∂_y w` and `∂_y Y = (X² / b) ∂_r w`,
with `a = r² - rod²` and `b = 1 - y²`. -/
def IsWeylTwistOn (rod : ℝ) (X w Y : OrbitPlane → ℝ) (U : Set OrbitPlane) : Prop :=
  ∀ p ∈ U,
    directional radial Y p = -((X p) ^ 2 / radialWeight rod p) * directional polar w p ∧
    directional polar Y p = ((X p) ^ 2 / polarWeight p) * directional radial w p

private theorem weyl_firstBlock_orbit {rod : ℝ} (hrod : 0 ≤ rod) {Ω : OrbitPlane → ℝ}
    {p : OrbitPlane} (hp : p ∈ domain rod) (hΩ : DifferentiableAt ℝ Ω p) :
    firstBlock (weylOrbitBlock rod Ω) p =
      ![!![(directional radial Ω p * radialWeight rod p - Ω p * (2 * p.1)) /
            (radialWeight rod p) ^ 2, 0;
           0, directional radial Ω p / polarWeight p],
        !![directional polar Ω p / radialWeight rod p, 0;
           0, (directional polar Ω p * polarWeight p - Ω p * (-2 * p.2)) /
            (polarWeight p) ^ 2]] := by
  have ha : radialWeight rod p ≠ 0 := (radialWeight_pos hrod hp).ne'
  have hb : polarWeight p ≠ 0 := (polarWeight_pos hp).ne'
  have hda : DifferentiableAt ℝ (radialWeight rod) p :=
    (contDiffAt_radialWeight rod p).differentiableAt (by norm_num)
  have hdb : DifferentiableAt ℝ polarWeight p :=
    (contDiffAt_polarWeight p).differentiableAt (by norm_num)
  funext k; ext i j
  change fderiv ℝ (fun y => weylOrbitBlock rod Ω y i j) p (planarBasis k) = _
  rw [first_eq_directional]
  have hd0 : directions 0 = radial := rfl
  have hd1 : directions 1 = polar := rfl
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, weylOrbitBlock, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, hd0, hd1, directional_const]
  · rw [directional_div_real radial hΩ hda ha, directional_radialWeight]
    simp [radial]
  · rw [directional_div_real radial hΩ hdb hb, directional_polarWeight]
    simp [radial]; field_simp [hb]
  · rw [directional_div_real polar hΩ hda ha, directional_radialWeight]
    simp [polar]; field_simp [ha]
  · rw [directional_div_real polar hΩ hdb hb, directional_polarWeight]
    simp [polar]

private theorem weyl_firstBlock_gram {rod : ℝ} {X w : OrbitPlane → ℝ}
    {p : OrbitPlane} (hX : 0 < X p)
    (hXd : DifferentiableAt ℝ X p) (hwd : DifferentiableAt ℝ w p) :
    firstBlock (weylGramBlock rod X w) p =
      ![!![directional radial X p,
           -(directional radial X p * w p + X p * directional radial w p);
           -(directional radial X p * w p + X p * directional radial w p),
           directional radial X p * (w p) ^ 2 + 2 * X p * w p * directional radial w p -
             (2 * p.1 * polarWeight p * X p - densitySq rod p * directional radial X p) /
               (X p) ^ 2],
        !![directional polar X p,
           -(directional polar X p * w p + X p * directional polar w p);
           -(directional polar X p * w p + X p * directional polar w p),
           directional polar X p * (w p) ^ 2 + 2 * X p * w p * directional polar w p -
             (radialWeight rod p * (-2 * p.2) * X p - densitySq rod p * directional polar X p) /
               (X p) ^ 2]] := by
  have hda : DifferentiableAt ℝ (radialWeight rod) p :=
    (contDiffAt_radialWeight rod p).differentiableAt (by norm_num)
  have hdb : DifferentiableAt ℝ polarWeight p :=
    (contDiffAt_polarWeight p).differentiableAt (by norm_num)
  have hdρ : DifferentiableAt ℝ (densitySq rod) p := hda.mul hdb
  have hρ_dir (v : OrbitPlane) :
      directional v (densitySq rod) p =
        2 * p.1 * v.1 * polarWeight p + radialWeight rod p * (-2 * p.2 * v.2) := by
    unfold densitySq
    rw [directional_mul_real v hda hdb, directional_radialWeight, directional_polarWeight]
  have hd11 (v : OrbitPlane) :
      directional v (fun y => X y * (w y) ^ 2 - densitySq rod y / X y) p =
        directional v X p * (w p) ^ 2 + 2 * X p * w p * directional v w p -
          (directional v (densitySq rod) p * X p - densitySq rod p * directional v X p) /
            (X p) ^ 2 := by
    rw [directional_sub_real v (hXd.fun_mul (hwd.fun_pow 2)) (diffAt_div hdρ hXd hX.ne'),
      directional_mul_real v hXd (hwd.fun_pow 2), directional_sq_real v hwd,
      directional_div_real v hdρ hXd hX.ne']
    ring
  funext k; ext i j
  change fderiv ℝ (fun y => weylGramBlock rod X w y i j) p (planarBasis k) = _
  rw [first_eq_directional]
  have hd0 : directions 0 = radial := rfl
  have hd1 : directions 1 = polar := rfl
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, weylGramBlock, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, hd0, hd1]
  · rw [directional_neg_real, directional_mul_real radial hXd hwd]
  · rw [directional_neg_real, directional_mul_real radial hXd hwd]
  · rw [hd11 radial, hρ_dir radial]; simp [radial]
  · rw [directional_neg_real, directional_mul_real polar hXd hwd]
  · rw [directional_neg_real, directional_mul_real polar hXd hwd]
  · rw [hd11 polar, hρ_dir polar]; simp [polar]

private theorem weyl_secondBlock_00 {X w : OrbitPlane → ℝ} {rod : ℝ} {p : OrbitPlane}
    (k : OrbitSlot) :
    secondBlock (weylGramBlock rod X w) p k k 0 0 =
      directional (directions k) (directional (directions k) X) p := by
  change fderiv ℝ (fun y => fderiv ℝ (fun z => X z) y (planarBasis k)) p (planarBasis k) = _
  exact second_eq_directional X p k k

private theorem weyl_secondBlock_01 {rod : ℝ} {X w : OrbitPlane → ℝ} {U : Set OrbitPlane}
    (hO : IsOpen U) (hXs : ContDiffOn ℝ 2 X U) (hws : ContDiffOn ℝ 2 w U)
    {p : OrbitPlane} (hp : p ∈ U) (k : OrbitSlot) :
    secondBlock (weylGramBlock rod X w) p k k 0 1 =
      -(directional (directions k) (directional (directions k) X) p * w p +
        2 * directional (directions k) X p * directional (directions k) w p +
        X p * directional (directions k) (directional (directions k) w) p) := by
  let v := directions k
  have hXc := hXs.contDiffAt (hO.mem_nhds hp)
  have hwc := hws.contDiffAt (hO.mem_nhds hp)
  have hXd := hXc.differentiableAt (by norm_num)
  have hwd := hwc.differentiableAt (by norm_num)
  have hX' := (directional_contDiffAt (n := 1) v hXc).differentiableAt (by norm_num)
  have hw' := (directional_contDiffAt (n := 1) v hwc).differentiableAt (by norm_num)
  have hev : (fun y => firstBlock (weylGramBlock rod X w) y k 0 1) =ᶠ[𝓝 p]
      fun y => -(directional v X y * w y + X y * directional v w y) := by
    filter_upwards [hO.mem_nhds hp] with y hy
    change fderiv ℝ (fun z => -(X z * w z)) y (planarBasis k) = _
    rw [first_eq_directional, directional_neg_real,
      directional_mul_real v ((hXs.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num))
        ((hws.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num))]
  change fderiv ℝ (fun y => firstBlock (weylGramBlock rod X w) y k 0 1) p (planarBasis k) = _
  rw [first_eq_directional, directional_congr v hev, directional_neg_real,
    directional_add_real v (hX'.fun_mul hwd) (hXd.fun_mul hw'),
    directional_mul_real v hX' hwd, directional_mul_real v hXd hw']
  ring

private theorem ricCyclic_eq_of_00 (iq ig : OrbitMatrix) (dq dG : OrbitSlot → OrbitMatrix)
    (ddG₁ ddG₂ : OrbitSlot → OrbitSlot → OrbitMatrix)
    (hiq : iq 0 1 = 0 ∧ iq 1 0 = 0)
    (h00 : ∀ k, ddG₁ k k 0 0 = ddG₂ k k 0 0) :
    ricCyclic iq ig dq dG ddG₁ 0 0 = ricCyclic iq ig dq dG ddG₂ 0 0 := by
  simp [ricCyclic, cyclicCoefficientRate, blockSymbol, Fintype.sum_sum_type,
    Fin.sum_univ_two, hiq.1, hiq.2, h00]

private theorem ricCyclic_eq_of_00_01 (iq ig : OrbitMatrix) (dq dG : OrbitSlot → OrbitMatrix)
    (ddG₁ ddG₂ : OrbitSlot → OrbitSlot → OrbitMatrix)
    (hiq : iq 0 1 = 0 ∧ iq 1 0 = 0)
    (h00 : ∀ k, ddG₁ k k 0 0 = ddG₂ k k 0 0)
    (h01 : ∀ k, ddG₁ k k 0 1 = ddG₂ k k 0 1) :
    ricCyclic iq ig dq dG ddG₁ 0 0 = ricCyclic iq ig dq dG ddG₂ 0 0 ∧
    ricCyclic iq ig dq dG ddG₁ 0 1 = ricCyclic iq ig dq dG ddG₂ 0 1 := by
  constructor <;>
    simp [ricCyclic, cyclicCoefficientRate, blockSymbol, Fintype.sum_sum_type,
      Fin.sum_univ_two, hiq.1, hiq.2, h00, h01]

private theorem laplace_prolate_expanded (rod : ℝ) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) :
    weightedLaplacian directions (weights rod) f p =
      radialWeight rod p * directional radial (directional radial f) p +
      2 * p.1 * directional radial f p +
      polarWeight p * directional polar (directional polar f) p -
      2 * p.2 * directional polar f p := by
  have ha := (contDiffAt_radialWeight rod p).differentiableAt (by norm_num)
  have hb := (contDiffAt_polarWeight p).differentiableAt (by norm_num)
  have hr := (directional_contDiffAt (n := 1) radial hf).differentiableAt (by norm_num)
  have hy := (directional_contDiffAt (n := 1) polar hf).differentiableAt (by norm_num)
  rw [weightedLaplacian, weightedDivergence, Fin.sum_univ_two]
  change directional radial (fun y => radialWeight rod y * directional radial f y) p +
    directional polar (fun y => polarWeight y * directional polar f y) p = _
  rw [directional_mul_real radial ha hr, directional_mul_real polar hb hy,
    directional_radialWeight, directional_polarWeight]
  simp only [radial, polar, mul_one]
  ring

/-- The cyclic `(φ, φ)` Ricci component equals `-1 / (2 Ω X)` times the scalar
Ernst `normResidual`. -/
theorem ricCyclic_weyl_00_eq_normResidual {rod : ℝ} (hrod : 0 ≤ rod)
    {Ω X w Y : OrbitPlane → ℝ} {U : Set OrbitPlane}
    (hO : IsOpen U) (hU : U ⊆ domain rod)
    (hΩs : ContDiffOn ℝ 2 Ω U) (hXs : ContDiffOn ℝ 2 X U) (hws : ContDiffOn ℝ 2 w U)
    (hΩp : ∀ p ∈ U, 0 < Ω p) (hXp : ∀ p ∈ U, 0 < X p)
    (hTw : IsWeylTwistOn rod X w Y U) {p : OrbitPlane} (hp : p ∈ U) :
    normResidual directions (weights rod) X Y p =
      -(2 * Ω p * X p) *
        ricCyclic (weylOrbitBlock rod Ω p)⁻¹ (weylGramBlock rod X w p)⁻¹
          (firstBlock (weylOrbitBlock rod Ω) p) (firstBlock (weylGramBlock rod X w) p)
          (secondBlock (weylGramBlock rod X w) p) 0 0 := by
  have hd := hU hp
  have ha := radialWeight_pos hrod hd
  have hb := polarWeight_pos hd
  have hΩ := hΩp p hp
  have hX := hXp p hp
  have hΩc := hΩs.contDiffAt (hO.mem_nhds hp)
  have hXc := hXs.contDiffAt (hO.mem_nhds hp)
  have hwc := hws.contDiffAt (hO.mem_nhds hp)
  let ddG₀ : OrbitSlot → OrbitSlot → OrbitMatrix :=
    fun i j => if i = 0 ∧ j = 0 then !![directional radial (directional radial X) p, 0; 0, 0]
               else if i = 1 ∧ j = 1 then !![directional polar (directional polar X) p, 0; 0, 0]
               else 0
  rw [weylOrbitBlock_inv ha.ne' hb.ne' hΩ.ne', weylGramBlock_inv ha.ne' hb.ne' hX.ne',
    weyl_firstBlock_orbit hrod hd (hΩc.differentiableAt (by norm_num)),
    weyl_firstBlock_gram hX (hXc.differentiableAt (by norm_num))
      (hwc.differentiableAt (by norm_num))]
  rw [ricCyclic_eq_of_00 _ _ _ _ (secondBlock (weylGramBlock rod X w) p) ddG₀
    ⟨by simp, by simp⟩
    (fun k => by fin_cases k <;> simp [ddG₀, weyl_secondBlock_00, directions])]
  have hjet := ricCyclic_weyl_00_jet (radialWeight rod p) (polarWeight p) p.1 p.2
    (Ω p) (X p) (w p) (directional radial Ω p) (directional polar Ω p)
    (directional radial X p) (directional polar X p)
    (directional radial w p) (directional polar w p)
    (directional radial (directional radial X) p)
    (directional polar (directional polar X) p) ha.ne' hb.ne' hΩ.ne' hX.ne'
  dsimp only [densitySq] at *
  rw [hjet, normResidual, laplace_prolate_expanded rod hXc]
  simp only [Fin.sum_univ_two, weights, directions, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  rw [(hTw p hp).1, (hTw p hp).2]

/-- The frame-dragging combination `R_{φt} + w R_{φφ}` equals the exact
integrability divergence `∂_r((X² / b) ∂_r w) + ∂_y((X² / a) ∂_y w)` for the
Weyl twist one-form. -/
theorem ricCyclic_weyl_01_eq_frameDragging {rod : ℝ} (hrod : 0 ≤ rod)
    {Ω X w : OrbitPlane → ℝ} {U : Set OrbitPlane}
    (hO : IsOpen U) (hU : U ⊆ domain rod)
    (hΩs : ContDiffOn ℝ 2 Ω U) (hXs : ContDiffOn ℝ 2 X U) (hws : ContDiffOn ℝ 2 w U)
    (hΩp : ∀ p ∈ U, 0 < Ω p) (hXp : ∀ p ∈ U, 0 < X p) {p : OrbitPlane} (hp : p ∈ U) :
    let iq := (weylOrbitBlock rod Ω p)⁻¹
    let ig := (weylGramBlock rod X w p)⁻¹
    let dq := firstBlock (weylOrbitBlock rod Ω) p
    let dG := firstBlock (weylGramBlock rod X w) p
    let ddG := secondBlock (weylGramBlock rod X w) p
    directional radial (fun y => (X y) ^ 2 / polarWeight y * directional radial w y) p +
      directional polar (fun y => (X y) ^ 2 / radialWeight rod y * directional polar w y) p =
      (2 * Ω p * X p / densitySq rod p) * (ricCyclic iq ig dq dG ddG 0 1 + w p * ricCyclic iq ig dq dG ddG 0 0) := by
  dsimp only
  have hd := hU hp
  have ha := radialWeight_pos hrod hd
  have hb := polarWeight_pos hd
  have hΩ := hΩp p hp
  have hX := hXp p hp
  have hΩc := hΩs.contDiffAt (hO.mem_nhds hp)
  have hXc := hXs.contDiffAt (hO.mem_nhds hp)
  have hwc := hws.contDiffAt (hO.mem_nhds hp)
  have hXd := hXc.differentiableAt (by norm_num)
  have hwr := (directional_contDiffAt (n := 1) radial hwc).differentiableAt (by norm_num)
  have hwy := (directional_contDiffAt (n := 1) polar hwc).differentiableAt (by norm_num)
  have hbr : directional radial polarWeight p = 0 := by
    rw [directional_polarWeight]; simp [radial]
  have hay : directional polar (radialWeight rod) p = 0 := by
    rw [directional_radialWeight]; simp [polar]
  have hL :
      directional radial (fun y => (X y) ^ 2 / polarWeight y * directional radial w y) p =
        (2 * X p * directional radial X p * directional radial w p +
          (X p) ^ 2 * directional radial (directional radial w) p) / polarWeight p := by
    rw [directional_mul_real radial (diffAt_div (hXd.fun_pow 2)
          ((contDiffAt_polarWeight p).differentiableAt (by norm_num)) hb.ne') hwr,
      directional_div_real radial (hXd.fun_pow 2)
        ((contDiffAt_polarWeight p).differentiableAt (by norm_num)) hb.ne',
      directional_sq_real radial hXd, hbr]
    field_simp [hb.ne']; ring
  have hR :
      directional polar (fun y => (X y) ^ 2 / radialWeight rod y * directional polar w y) p =
        (2 * X p * directional polar X p * directional polar w p +
          (X p) ^ 2 * directional polar (directional polar w) p) / radialWeight rod p := by
    rw [directional_mul_real polar (diffAt_div (hXd.fun_pow 2)
          ((contDiffAt_radialWeight rod p).differentiableAt (by norm_num)) ha.ne') hwy,
      directional_div_real polar (hXd.fun_pow 2)
        ((contDiffAt_radialWeight rod p).differentiableAt (by norm_num)) ha.ne',
      directional_sq_real polar hXd, hay]
    field_simp [ha.ne']; ring
  let ddG₀ : OrbitSlot → OrbitSlot → OrbitMatrix :=
    fun i j =>
      if i = 0 ∧ j = 0 then
        !![directional radial (directional radial X) p,
           -(directional radial (directional radial X) p * w p +
             2 * directional radial X p * directional radial w p +
             X p * directional radial (directional radial w) p); 0, 0]
      else if i = 1 ∧ j = 1 then
        !![directional polar (directional polar X) p,
           -(directional polar (directional polar X) p * w p +
             2 * directional polar X p * directional polar w p +
             X p * directional polar (directional polar w) p); 0, 0]
      else 0
  rw [hL, hR, weylOrbitBlock_inv ha.ne' hb.ne' hΩ.ne', weylGramBlock_inv ha.ne' hb.ne' hX.ne',
    weyl_firstBlock_orbit hrod hd (hΩc.differentiableAt (by norm_num)),
    weyl_firstBlock_gram hX hXd (hwc.differentiableAt (by norm_num))]
  have hrep := ricCyclic_eq_of_00_01
    !![radialWeight rod p / Ω p, 0; 0, polarWeight p / Ω p]
    !![1 / X p - X p * (w p) ^ 2 / densitySq rod p, -(X p * w p / densitySq rod p);
       -(X p * w p / densitySq rod p), -(X p / densitySq rod p)]
    ![!![(directional radial Ω p * radialWeight rod p - Ω p * (2 * p.1)) /
          (radialWeight rod p) ^ 2, 0;
         0, directional radial Ω p / polarWeight p],
      !![directional polar Ω p / radialWeight rod p, 0;
         0, (directional polar Ω p * polarWeight p - Ω p * (-2 * p.2)) /
          (polarWeight p) ^ 2]]
    ![!![directional radial X p,
         -(directional radial X p * w p + X p * directional radial w p);
         -(directional radial X p * w p + X p * directional radial w p),
         directional radial X p * (w p) ^ 2 + 2 * X p * w p * directional radial w p -
           (2 * p.1 * polarWeight p * X p - densitySq rod p * directional radial X p) /
             (X p) ^ 2],
      !![directional polar X p,
         -(directional polar X p * w p + X p * directional polar w p);
         -(directional polar X p * w p + X p * directional polar w p),
         directional polar X p * (w p) ^ 2 + 2 * X p * w p * directional polar w p -
           (radialWeight rod p * (-2 * p.2) * X p - densitySq rod p * directional polar X p) /
             (X p) ^ 2]]
    (secondBlock (weylGramBlock rod X w) p) ddG₀
    ⟨by simp, by simp⟩
    (fun k => by fin_cases k <;> simp [ddG₀, weyl_secondBlock_00, directions])
    (fun k => by fin_cases k <;> simp [ddG₀, weyl_secondBlock_01 hO hXs hws hp, directions])
  rw [hrep.1, hrep.2]
  exact (ricCyclic_weyl_01_jet (radialWeight rod p) (polarWeight p) p.1 p.2
    (Ω p) (X p) (w p) (directional radial Ω p) (directional polar Ω p)
    (directional radial X p) (directional polar X p)
    (directional radial w p) (directional polar w p)
    (directional radial (directional radial X) p)
    (directional polar (directional polar X) p)
    (directional radial (directional radial w) p)
    (directional polar (directional polar w) p) ha.ne' hb.ne' hΩ.ne' hX.ne').symm

/-- The defining Weyl twist differential and equality of mixed derivatives of
`w` imply vanishing of the conservative scalar Ernst twist residual. -/
theorem twistResidual_eq_zero_of_isWeylTwist {rod : ℝ} (hrod : 0 ≤ rod)
    {X w Y : OrbitPlane → ℝ} {U : Set OrbitPlane}
    (hO : IsOpen U) (hU : U ⊆ domain rod)
    (hws : ContDiffOn ℝ 2 w U) (hXp : ∀ p ∈ U, 0 < X p)
    (hTw : IsWeylTwistOn rod X w Y U) {p : OrbitPlane} (hp : p ∈ U) :
    twistResidual directions (weights rod) X Y p = 0 := by
  have hR : (fun y => radialWeight rod y * twistFlux directions X Y 0 y) =ᶠ[𝓝 p]
      fun y => -directional polar w y := by
    filter_upwards [hO.mem_nhds hp] with y hy
    have ha := (radialWeight_pos hrod (hU hy)).ne'
    have hX := (hXp y hy).ne'
    change radialWeight rod y * (directional radial Y y / (X y) ^ 2) = _
    rw [(hTw y hy).1]
    field_simp [ha, hX]
  have hY : (fun y => polarWeight y * twistFlux directions X Y 1 y) =ᶠ[𝓝 p]
      fun y => directional radial w y := by
    filter_upwards [hO.mem_nhds hp] with y hy
    have hb := (polarWeight_pos (hU hy)).ne'
    have hX := (hXp y hy).ne'
    change polarWeight y * (directional polar Y y / (X y) ^ 2) = _
    rw [(hTw y hy).2]
    field_simp [hb, hX]
  rw [twistResidual, weightedDivergence, Fin.sum_univ_two]
  change directional radial (fun y => radialWeight rod y * twistFlux directions X Y 0 y) p +
    directional polar (fun y => polarWeight y * twistFlux directions X Y 1 y) p = 0
  rw [directional_congr radial hR, directional_congr polar hY, directional_neg_real,
    second_directional_comm (hws.contDiffAt (hO.mem_nhds hp)) radial polar, neg_add_cancel]

/-! ### Native Weyl–Papapetrou vacuum charts and Poincaré twist potential -/

/-- The Weyl frame-dragging twist one-form
`-(X² / a) (∂_y w) dr + (X² / b) (∂_r w) dy`. -/
def weylTwistForm (rod : ℝ) (X w : OrbitPlane → ℝ) (p : OrbitPlane) : OrbitPlane →L[ℝ] ℝ :=
  (-((X p) ^ 2 / radialWeight rod p) * directional polar w p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (((X p) ^ 2 / polarWeight p) * directional radial w p) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem weylTwistForm_contDiffAt {rod : ℝ} (hrod : 0 ≤ rod)
    {X w : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ domain rod)
    (hXs : ContDiffAt ℝ 2 X p) (hws : ContDiffAt ℝ 2 w p) :
    ContDiffAt ℝ 1 (weylTwistForm rod X w) p := by
  have ha := (radialWeight_pos hrod hp).ne'
  have hb := (polarWeight_pos hp).ne'
  have hX1 := hXs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have ha1 := (contDiffAt_radialWeight rod p).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hb1 := (contDiffAt_polarWeight p).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hc0 : ContDiffAt ℝ 1
      (fun y => -((X y) ^ 2 / radialWeight rod y) * directional polar w y) p :=
    (((hX1.pow 2).div ha1 ha).neg).mul (directional_contDiffAt (n := 1) polar hws)
  have hc1 : ContDiffAt ℝ 1
      (fun y => ((X y) ^ 2 / polarWeight y) * directional radial w y) p :=
    ((hX1.pow 2).div hb1 hb).mul (directional_contDiffAt (n := 1) radial hws)
  exact (hc0.smul contDiffAt_const).add (hc1.smul contDiffAt_const)

/-- On any convex open patch of `domain rod`, vanishing of the frame-dragging
divergence yields a `C²` orbit-space twist potential satisfying `IsWeylTwistOn`
by Poincaré's lemma. -/
theorem exists_weylTwist_of_frameDragging_zero {rod : ℝ} (hrod : 0 ≤ rod)
    {X w : OrbitPlane → ℝ} {U : Set OrbitPlane}
    (hO : IsOpen U) (hconv : Convex ℝ U) (hU : U ⊆ domain rod)
    (hXs : ContDiffOn ℝ 2 X U) (hws : ContDiffOn ℝ 2 w U)
    (hdiv : ∀ p ∈ U,
      directional radial (fun y => (X y) ^ 2 / polarWeight y * directional radial w y) p +
        directional polar (fun y => (X y) ^ 2 / radialWeight rod y * directional polar w y) p = 0) :
    ∃ Y : OrbitPlane → ℝ, ContDiffOn ℝ 2 Y U ∧ IsWeylTwistOn rod X w Y U := by
  let α := weylTwistForm rod X w
  have hα_diff : DifferentiableOn ℝ α U := fun p hp =>
    ((weylTwistForm_contDiffAt hrod (hU hp) (hXs.contDiffAt (hO.mem_nhds hp))
      (hws.contDiffAt (hO.mem_nhds hp))).differentiableAt (by norm_num)).differentiableWithinAt
  have hsym (p : OrbitPlane) (hp : p ∈ U) (u v : OrbitPlane) :
      fderiv ℝ α p u v = fderiv ℝ α p v u := by
    apply WeylCoordinatesAux.bilinear_symmetric_of_cross (fderiv ℝ α p)
    have hαd := hα_diff.differentiableAt (hO.mem_nhds hp)
    have hcomp (w₀ : OrbitPlane) (u₀ : OrbitPlane) :
        fderiv ℝ α p u₀ w₀ = directional u₀ (fun y => α y w₀) p := by
      let L : (OrbitPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w₀
      exact (directional_compL u₀ L hαd).symm
    change fderiv ℝ α p radial polar = fderiv ℝ α p polar radial
    rw [hcomp polar radial, hcomp radial polar]
    have h1 : (fun y => α y polar) = fun y => (X y) ^ 2 / polarWeight y * directional radial w y := by
      funext y; simp [α, weylTwistForm, polar]
    have h2 : (fun y => α y radial) = fun y => -((X y) ^ 2 / radialWeight rod y * directional polar w y) := by
      funext y; simp [α, weylTwistForm, radial]
    rw [h1, h2, directional_neg_real]
    linarith [hdiv p hp]
  obtain ⟨Y, hY⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hO hα_diff hsym
  have hY_smooth : ContDiffOn ℝ 2 Y U := by
    intro p hp
    have hα_cd := weylTwistForm_contDiffAt hrod (hU hp) (hXs.contDiffAt (hO.mem_nhds hp))
      (hws.contDiffAt (hO.mem_nhds hp))
    exact ((contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := (1 : ℕ))).mpr
      ⟨α, ⟨U, hO.mem_nhds hp, hY⟩, hα_cd⟩).contDiffWithinAt
  have hTw : IsWeylTwistOn rod X w Y U := by
    intro p hp
    constructor
    · change (fderiv ℝ Y p) radial = _
      rw [(hY p hp).fderiv]; simp [α, weylTwistForm, radial]
    · change (fderiv ℝ Y p) polar = _
      rw [(hY p hp).fderiv]; simp [α, weylTwistForm, polar]
  exact ⟨Y, hY_smooth, hTw⟩

/-- A smooth 4D Ricci-flat circular Weyl–Papapetrou chart on an open prolate
orbit region `U ⊆ domain rod`, equipped with a smooth twist potential `Y`
satisfying the genuine Weyl frame-dragging dual differential relation.

No restriction is placed on the sign of `g(∂_t, ∂_t)` (ergoregions allowed).
Intrinsic Levi-Civita smoothness is supplied automatically by
`PseudoRiemannianMetric.compatible_torsionFree_smooth`. -/
structure NativeWeylVacuumChartOn
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpacetimeModel M] [IsManifold I₀ ∞ M]
    (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M SpacetimeModel)
    (rod : ℝ) (U : Set OrbitPlane) (t₀ φ₀ : ℝ)
    (Ω X w Y : OrbitPlane → ℝ) : Prop where
  chart_mem_atlas : c ∈ IsManifold.maximalAtlas I₀ ∞ M
  rod_nonneg : 0 ≤ rod
  isOpen : IsOpen U
  subset_domain : U ⊆ domain rod
  smooth_Ω : ContDiffOn ℝ 2 Ω U
  smooth_X : ContDiffOn ℝ 2 X U
  smooth_w : ContDiffOn ℝ 2 w U
  smooth_Y : ContDiffOn ℝ 2 Y U
  pos_Ω : ∀ p ∈ U, 0 < Ω p
  pos_X : ∀ p ∈ U, 0 < X p
  in_target : ∀ p ∈ U, sample t₀ φ₀ p ∈ c.target
  block_eq : ∀ p ∈ U,
    blockMetric g c =ᶠ[𝓝 (sample t₀ φ₀ p)]
      blockRepresentative (weylOrbitBlock rod Ω) (weylGramBlock rod X w)
  twist : IsWeylTwistOn rod X w Y U
  vacuum : ∀ p ∈ U,
    ricciTensor D (g.compatible_torsionFree_smooth D hgm ht) ht (c.symm (sample t₀ φ₀ p)) = 0

section ChartConsequences

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpacetimeModel M] [IsManifold I₀ ∞ M]
  {g : PseudoRiemannianMetric I₀ M}
  {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M → Type _)}
  {hgm : g.Compatible D} {ht : D.torsion = 0}
  {c : OpenPartialHomeomorph M SpacetimeModel}
  {rod : ℝ} {U : Set OrbitPlane} {t₀ φ₀ : ℝ}
  {Ω X w Y : OrbitPlane → ℝ}

private theorem proj_sample_eq (a b : ℝ) (p : OrbitPlane) : proj (sample a b p) = p := by
  change (chartProduct (chartProduct.symm (p, (a, b)))).1 = p
  rw [chartProduct.apply_symm_apply]

theorem NativeWeylVacuumChartOn.regularBlocks
    (h : NativeWeylVacuumChartOn g D hgm ht c rod U t₀ φ₀ Ω X w Y) :
    RegularBlocks (weylOrbitBlock rod Ω) (weylGramBlock rod X w) U :=
  weyl_regularBlocks h.rod_nonneg h.isOpen h.subset_domain h.smooth_Ω h.smooth_X h.smooth_w
    h.pos_Ω h.pos_X

/-- Both cyclic coordinate fields (`∂_φ` and `∂_t`) are genuine intrinsic
Killing fields on the chart slice. -/
theorem NativeWeylVacuumChartOn.cyclic_isKilling
    (h : NativeWeylVacuumChartOn g D hgm ht c rod U t₀ φ₀ Ω X w Y) (k : OrbitSlot) :
    g.IsIntrinsicKillingOn (coordinateField c (.inr k)) ((c.symm ∘ sample t₀ φ₀) '' U) := by
  refine circular_coordinate_isKillingOn g D hgm ht c h.chart_mem_atlas h.regularBlocks ?_ ?_ ?_ k
  · rintro _ ⟨p, hp, rfl⟩; exact c.map_target (h.in_target p hp)
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [Function.comp_apply, c.right_inv (h.in_target p hp), proj_sample_eq] using hp
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [Function.comp_apply, c.right_inv (h.in_target p hp)] using h.block_eq p hp

/-- The intrinsic cyclic Ricci tensor vanishes in jet form at every orbit point. -/
theorem NativeWeylVacuumChartOn.ricCyclic_eq_zero
    (h : NativeWeylVacuumChartOn g D hgm ht c rod U t₀ φ₀ Ω X w Y)
    {p : OrbitPlane} (hp : p ∈ U) (i j : OrbitSlot) :
    ricCyclic (weylOrbitBlock rod Ω p)⁻¹ (weylGramBlock rod X w p)⁻¹
      (firstBlock (weylOrbitBlock rod Ω) p) (firstBlock (weylGramBlock rod X w) p)
      (secondBlock (weylGramBlock rod X w) p) i j = 0 := by
  let x := c.symm (sample t₀ φ₀ p)
  have hx : x ∈ c.source := c.map_target (h.in_target p hp)
  have hcx : c x = sample t₀ φ₀ p := c.right_inv (h.in_target p hp)
  have hproj : proj (c x) = p := by rw [hcx, proj_sample_eq]
  have hrep : blockMetric g c =ᶠ[𝓝 (c x)]
      blockRepresentative (weylOrbitBlock rod Ω) (weylGramBlock rod X w) := by
    rw [hcx]; exact h.block_eq p hp
  have hGfirst (m a b : OrbitSlot) :
      DifferentiableAt ℝ (fun y => firstBlock (weylGramBlock rod X w) y m a b) p := by
    have hcd := weylGramBlock_contDiffAt (rod := rod) (h.pos_X p hp)
      (h.smooth_X.contDiffAt (h.isOpen.mem_nhds hp)) (h.smooth_w.contDiffAt (h.isOpen.mem_nhds hp)) a b
    rw [show (fun y => firstBlock (weylGramBlock rod X w) y m a b) =
        directional (directions m) (fun y => weylGramBlock rod X w y a b) from
        funext fun y => first_eq_directional _ y m]
    exact (directional_contDiffAt (n := 1) (directions m) hcd).differentiableAt (by norm_num)
  have hRic := native_ricci_cyclic g D hgm ht (g.compatible_torsionFree_smooth D hgm ht)
    c h.chart_mem_atlas h.regularBlocks hx (by rw [hproj]; exact hp) hrep
    (fun y _ a b => weylGramBlock_symm rod X w y a b) (by rwa [hproj]) i j
  rw [h.vacuum p hp] at hRic
  simpa only [hproj, zero_apply] using hRic.symm

/-- Vanishing of the scalar Ernst norm residual from intrinsic Ricci flatness. -/
theorem NativeWeylVacuumChartOn.normResidual_eq_zero
    (h : NativeWeylVacuumChartOn g D hgm ht c rod U t₀ φ₀ Ω X w Y)
    {p : OrbitPlane} (hp : p ∈ U) :
    normResidual directions (weights rod) X Y p = 0 := by
  rw [ricCyclic_weyl_00_eq_normResidual h.rod_nonneg h.isOpen h.subset_domain
    h.smooth_Ω h.smooth_X h.smooth_w h.pos_Ω h.pos_X h.twist hp, h.ricCyclic_eq_zero hp 0 0,
    mul_zero]

/-- Vanishing of the conservative scalar Ernst twist residual. -/
theorem NativeWeylVacuumChartOn.twistResidual_eq_zero
    (h : NativeWeylVacuumChartOn g D hgm ht c rod U t₀ φ₀ Ω X w Y)
    {p : OrbitPlane} (hp : p ∈ U) :
    twistResidual directions (weights rod) X Y p = 0 :=
  twistResidual_eq_zero_of_isWeylTwist h.rod_nonneg h.isOpen h.subset_domain
    h.smooth_w h.pos_X h.twist hp

/-- Matrix-current conservation for the Ernst potential `Φ(X, Y)`, derived
directly from the intrinsic 4D Ricci tensor and the Weyl twist relation. -/
theorem NativeWeylVacuumChartOn.current_conservation
    (h : NativeWeylVacuumChartOn g D hgm ht c rod U t₀ φ₀ Ω X w Y)
    {p : OrbitPlane} (hp : p ∈ U) :
    weightedDivergence directions (weights rod) (current directions X Y) p = 0 := by
  have hw (i : Fin 2) : DifferentiableOn ℝ (weights rod i) U :=
    fun y _ => (differentiableAt_weight rod i y).differentiableWithinAt
  exact (current_conservation_iff directions (weights rod) h.isOpen X Y
    h.smooth_X h.smooth_Y h.pos_X hw hp).mpr
    ⟨h.normResidual_eq_zero hp, h.twistResidual_eq_zero hp⟩

/-- On any convex open patch `U ⊆ domain rod`, intrinsic 4D Ricci flatness of
a circular Weyl–Papapetrou chart automatically produces a `C²` twist potential
`Y` satisfying `IsWeylTwistOn` and populates `NativeWeylVacuumChartOn`. -/
theorem NativeWeylVacuumChartOn.of_convex_vacuum
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (hrod : 0 ≤ rod) (hO : IsOpen U) (hconv : Convex ℝ U) (hU : U ⊆ domain rod)
    (hΩs : ContDiffOn ℝ 2 Ω U) (hXs : ContDiffOn ℝ 2 X U) (hws : ContDiffOn ℝ 2 w U)
    (hΩp : ∀ p ∈ U, 0 < Ω p) (hXp : ∀ p ∈ U, 0 < X p)
    (hY : ∀ p ∈ U, sample t₀ φ₀ p ∈ c.target)
    (hrep : ∀ p ∈ U, blockMetric g c =ᶠ[𝓝 (sample t₀ φ₀ p)]
      blockRepresentative (weylOrbitBlock rod Ω) (weylGramBlock rod X w))
    (hvac : ∀ p ∈ U,
      ricciTensor D (g.compatible_torsionFree_smooth D hgm ht) ht (c.symm (sample t₀ φ₀ p)) = 0) :
    ∃ Y : OrbitPlane → ℝ, NativeWeylVacuumChartOn g D hgm ht c rod U t₀ φ₀ Ω X w Y := by
  have hreg := weyl_regularBlocks hrod hO hU hΩs hXs hws hΩp hXp
  have hdiv (p : OrbitPlane) (hp : p ∈ U) :
      directional radial (fun y => (X y) ^ 2 / polarWeight y * directional radial w y) p +
        directional polar (fun y => (X y) ^ 2 / radialWeight rod y * directional polar w y) p = 0 := by
    rw [ricCyclic_weyl_01_eq_frameDragging hrod hO hU hΩs hXs hws hΩp hXp hp]
    let x := c.symm (sample t₀ φ₀ p)
    have hx : x ∈ c.source := c.map_target (hY p hp)
    have hcx : c x = sample t₀ φ₀ p := c.right_inv (hY p hp)
    have hproj : proj (c x) = p := by rw [hcx, proj_sample_eq]
    have hrep' : blockMetric g c =ᶠ[𝓝 (c x)]
        blockRepresentative (weylOrbitBlock rod Ω) (weylGramBlock rod X w) := by
      rw [hcx]; exact hrep p hp
    have hGfirst (m a b : OrbitSlot) :
        DifferentiableAt ℝ (fun y => firstBlock (weylGramBlock rod X w) y m a b) p := by
      have hcd := weylGramBlock_contDiffAt (rod := rod) (hXp p hp)
        (hXs.contDiffAt (hO.mem_nhds hp)) (hws.contDiffAt (hO.mem_nhds hp)) a b
      rw [show (fun y => firstBlock (weylGramBlock rod X w) y m a b) =
          directional (directions m) (fun y => weylGramBlock rod X w y a b) from
          funext fun y => first_eq_directional _ y m]
      exact (directional_contDiffAt (n := 1) (directions m) hcd).differentiableAt (by norm_num)
    have hz (i j : OrbitSlot) :
        ricCyclic (weylOrbitBlock rod Ω p)⁻¹ (weylGramBlock rod X w p)⁻¹
          (firstBlock (weylOrbitBlock rod Ω) p) (firstBlock (weylGramBlock rod X w) p)
          (secondBlock (weylGramBlock rod X w) p) i j = 0 := by
      have hRic := native_ricci_cyclic g D hgm ht (g.compatible_torsionFree_smooth D hgm ht)
        c hc hreg hx (by rw [hproj]; exact hp) hrep'
        (fun y _ a b => weylGramBlock_symm rod X w y a b) (by rwa [hproj]) i j
      rw [hvac p hp] at hRic
      simpa only [hproj, zero_apply] using hRic.symm
    rw [hz 0 1, hz 0 0]; ring
  obtain ⟨Y, hYs, hTw⟩ := exists_weylTwist_of_frameDragging_zero hrod hO hconv hU hXs hws hdiv
  exact ⟨Y, ⟨hc, hrod, hO, hU, hΩs, hXs, hws, hYs, hΩp, hXp, hY, hrep, hTw, hvac⟩⟩

end ChartConsequences

/-- The exact Mazur divergence identity, its nonnegativity, and the explicit
hyperbolic relative-trace formula for two native 4D Ricci-flat circular Weyl
charts over a common prolate region `U ⊆ domain rod` (allowing distinct ambient
spacetimes `M₁` and `M₂`). -/
theorem native_weyl_mazur_comparison
    {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace SpacetimeModel M₁] [IsManifold I₀ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace SpacetimeModel M₂] [IsManifold I₀ ∞ M₂]
    {g₁ : PseudoRiemannianMetric I₀ M₁}
    {D₁ : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M₁ → Type _)}
    {hgm₁ : g₁.Compatible D₁} {ht₁ : D₁.torsion = 0}
    {c₁ : OpenPartialHomeomorph M₁ SpacetimeModel}
    {g₂ : PseudoRiemannianMetric I₀ M₂}
    {D₂ : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M₂ → Type _)}
    {hgm₂ : g₂.Compatible D₂} {ht₂ : D₂.torsion = 0}
    {c₂ : OpenPartialHomeomorph M₂ SpacetimeModel}
    {rod : ℝ} {U : Set OrbitPlane} {t₁ φ₁ t₂ φ₂ : ℝ}
    {Ω₁ X₁ w₁ Y₁ Ω₂ X₂ w₂ Y₂ : OrbitPlane → ℝ}
    (h₁ : NativeWeylVacuumChartOn g₁ D₁ hgm₁ ht₁ c₁ rod U t₁ φ₁ Ω₁ X₁ w₁ Y₁)
    (h₂ : NativeWeylVacuumChartOn g₂ D₂ hgm₂ ht₂ c₂ rod U t₂ φ₂ Ω₂ X₂ w₂ Y₂)
    {p : OrbitPlane} (hp : p ∈ U) :
    let σ := deviation X₁ Y₁ X₂ Y₂
    weightedLaplacian directions (weights rod) σ p =
      (∑ i, weights rod i p * squareEnergy
        (upperFactor (X₂ p) (Y₂ p) *
          (current directions X₂ Y₂ i p - current directions X₁ Y₁ i p) *
          inverseUpperFactor (X₁ p) (Y₁ p))) ∧
    0 ≤ weightedLaplacian directions (weights rod) σ p ∧
    σ p = ((X₂ p - X₁ p) ^ 2 + (Y₂ p - Y₁ p) ^ 2) / (X₁ p * X₂ p) := by
  dsimp only
  have hw (i : Fin 2) : DifferentiableOn ℝ (weights rod i) U :=
    fun y _ => (differentiableAt_weight rod i y).differentiableWithinAt
  have hμ (i : Fin 2) : 0 ≤ weights rod i p := by
    fin_cases i
    · exact (radialWeight_pos h₁.rod_nonneg (h₁.subset_domain hp)).le
    · exact (polarWeight_pos (h₁.subset_domain hp)).le
  exact ⟨mazur_identity_on directions (weights rod) h₁.isOpen X₁ Y₁ X₂ Y₂
      h₁.smooth_X h₁.smooth_Y h₂.smooth_X h₂.smooth_Y h₁.pos_X h₂.pos_X hw
      (fun _ hy => h₁.current_conservation hy) (fun _ hy => h₂.current_conservation hy) hp,
    mazur_subharmonic_on directions (weights rod) h₁.isOpen X₁ Y₁ X₂ Y₂
      h₁.smooth_X h₁.smooth_Y h₂.smooth_X h₂.smooth_Y h₁.pos_X h₂.pos_X hw
      (fun _ hy => h₁.current_conservation hy) (fun _ hy => h₂.current_conservation hy) hp hμ,
    relative_trace_eq (h₁.pos_X p hp).ne' (h₂.pos_X p hp).ne' _ _⟩

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.WeylNative
