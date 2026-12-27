module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.EinsteinTensor
public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
public import TruthMines.Core.Geometry.Lorentzian.Ernst.MazurDeSitter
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
# Intrinsic circular Einstein–de Sitter (`Ric(g) = Λ g`) Ernst reduction and Mazur comparison

Bridges Core's native intrinsic 4D circular Ricci computation
(`CircularNative.native_ricci_cyclic`, built directly on `ChartCurvature`)
for Einstein metrics `Ric(g) = Λ g` to Core's cosmological Ernst–de Sitter
matrix-current equation (`Ernst.current_divergence_eq_source_iff`) and
Mazur–de Sitter divergence identity (`Ernst.mazur_de_sitter_identity_on`).

The orbit block `diag(Ω / a₀, Ω / a₁)` and Killing Gram block
`[[X, -X w], [-X w, X w² - a₀ a₁ / X]]` (`det = -a₀ a₁`) accept arbitrary
positive `C²` directional weights `(a₀, a₁)` and orbit factor `Ω > 0`,
simultaneously covering:
1. Conformal rectangle coordinates `(x, y)` (`a₀ = a₁ = ρ`, `Ω = ρ e^{2a}`,
   where `Ric(g) = Λ g` forces the superharmonic principal Dirichlet law
   `∂_x² ρ + ∂_y² ρ + 2 Λ Ω = 0`), and
2. Separable Boyer–Lindquist–Carter coordinates `(r, u)` of Kerr–de Sitter and
   Kerr–Nariai (`a₀ = Δ_r / Ξ²`, `a₁ = (1 - u²) Δ_u / Ξ²`, `Ω = Σ / Ξ²`).

No positivity restriction is placed on `g(∂_t, ∂_t)`, so both black hole and
cosmological ergoregions are permitted throughout.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Bundle Set Filter
open scoped Manifold ContDiff Matrix BigOperators Topology Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterNative

noncomputable section

local notation "I₀" => 𝓘(ℝ, SpacetimeModel)

/-! ### General circular Einstein–de Sitter block matrices -/

/-- Diagonal 2D orbit-plane metric block `diag(Ω / a₀, Ω / a₁)`. -/
def deSitterOrbitBlock (a₀ a₁ Ω : OrbitPlane → ℝ) (p : OrbitPlane) : OrbitMatrix :=
  !![Ω p / a₀ p, 0; 0, Ω p / a₁ p]

/-- Axial-first cyclic Killing Gram block
`[[X, -X w], [-X w, X w² - a₀ a₁ / X]]` with `det = -(a₀ a₁)`. -/
def deSitterGramBlock (a₀ a₁ X w : OrbitPlane → ℝ) (p : OrbitPlane) : OrbitMatrix :=
  !![X p, -(X p * w p); -(X p * w p), X p * (w p) ^ 2 - (a₀ p * a₁ p) / X p]

/-- Full 4×4 block-diagonal circular metric matrix in `(x, y, φ, t)` slot order. -/
def deSitterMetricMatrix (a₀ a₁ Ω X w : OrbitPlane → ℝ) (p : OrbitPlane) :
    Matrix CircularSlot CircularSlot ℝ :=
  Matrix.fromBlocks (deSitterOrbitBlock a₀ a₁ Ω p) 0 0 (deSitterGramBlock a₀ a₁ X w p)

/-- Directional orbit weights `(a₀, a₁)` matching `Prolate.directions = ![radial, polar]`. -/
def deSitterWeights (a₀ a₁ : OrbitPlane → ℝ) : Fin 2 → OrbitPlane → ℝ
  | 0 => a₀
  | 1 => a₁

/-- Scalar cosmological source `s = -2 Λ Ω` (`s ≤ 0` for `Λ ≥ 0`, `Ω > 0`). -/
def deSitterSource (Λ : ℝ) (Ω : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  -(2 * Λ * Ω p)

theorem deSitterOrbitBlock_symm (a₀ a₁ Ω : OrbitPlane → ℝ) (p : OrbitPlane)
    (i j : OrbitSlot) : deSitterOrbitBlock a₀ a₁ Ω p i j = deSitterOrbitBlock a₀ a₁ Ω p j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem deSitterGramBlock_symm (a₀ a₁ X w : OrbitPlane → ℝ) (p : OrbitPlane)
    (i j : OrbitSlot) : deSitterGramBlock a₀ a₁ X w p i j = deSitterGramBlock a₀ a₁ X w p j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem deSitterOrbitBlock_det (a₀ a₁ Ω : OrbitPlane → ℝ) (p : OrbitPlane) :
    (deSitterOrbitBlock a₀ a₁ Ω p).det = (Ω p) ^ 2 / (a₀ p * a₁ p) := by
  rw [Matrix.det_fin_two]
  simp only [deSitterOrbitBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

theorem deSitterOrbitBlock_det_pos {a₀ a₁ Ω : OrbitPlane → ℝ} {p : OrbitPlane}
    (ha₀ : 0 < a₀ p) (ha₁ : 0 < a₁ p) (hΩ : 0 < Ω p) :
    0 < (deSitterOrbitBlock a₀ a₁ Ω p).det := by
  rw [deSitterOrbitBlock_det]
  exact div_pos (sq_pos_of_pos hΩ) (mul_pos ha₀ ha₁)

theorem deSitterGramBlock_det {a₀ a₁ X w : OrbitPlane → ℝ} {p : OrbitPlane} (hX : X p ≠ 0) :
    (deSitterGramBlock a₀ a₁ X w p).det = -(a₀ p * a₁ p) := by
  rw [Matrix.det_fin_two]
  simp only [deSitterGramBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hX]
  ring

theorem deSitterGramBlock_det_neg {a₀ a₁ X w : OrbitPlane → ℝ} {p : OrbitPlane}
    (ha₀ : 0 < a₀ p) (ha₁ : 0 < a₁ p) (hX : 0 < X p) :
    (deSitterGramBlock a₀ a₁ X w p).det < 0 := by
  rw [deSitterGramBlock_det hX.ne']
  exact neg_lt_zero.mpr (mul_pos ha₀ ha₁)

theorem deSitterOrbitBlock_inv {a₀ a₁ Ω : OrbitPlane → ℝ} {p : OrbitPlane}
    (ha₀ : a₀ p ≠ 0) (ha₁ : a₁ p ≠ 0) (hΩ : Ω p ≠ 0) :
    (deSitterOrbitBlock a₀ a₁ Ω p)⁻¹ = !![a₀ p / Ω p, 0; 0, a₁ p / Ω p] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deSitterOrbitBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [ha₀, ha₁, hΩ]

theorem deSitterGramBlock_inv {a₀ a₁ X w : OrbitPlane → ℝ} {p : OrbitPlane}
    (ha₀ : a₀ p ≠ 0) (ha₁ : a₁ p ≠ 0) (hX : X p ≠ 0) :
    (deSitterGramBlock a₀ a₁ X w p)⁻¹ =
      !![1 / X p - X p * (w p) ^ 2 / (a₀ p * a₁ p), -(X p * w p / (a₀ p * a₁ p));
         -(X p * w p / (a₀ p * a₁ p)), -(X p / (a₀ p * a₁ p))] := by
  have hd : a₀ p * a₁ p ≠ 0 := mul_ne_zero ha₀ ha₁
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deSitterGramBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hX, hd] <;> ring

/-- Algebraic Lorentzian index-one witness `(−, +, +, +)` for `deSitterMetricMatrix`:
the ZAMO vector `∂_t + w ∂_φ` is strictly timelike and its orthogonal complement
is positive definite, valid even inside black hole and cosmological ergoregions. -/
theorem deSitterMetricMatrix_lorentzian_signature
    {a₀ a₁ Ω X w : OrbitPlane → ℝ} {p : OrbitPlane}
    (ha₀ : 0 < a₀ p) (ha₁ : 0 < a₁ p) (hΩ : 0 < Ω p) (hX : 0 < X p) :
    let M := deSitterMetricMatrix a₀ a₁ Ω X w p
    let q (u v : CircularSlot → ℝ) := ∑ i, ∑ j, M i j * u i * v j
    ∃ t : CircularSlot → ℝ, q t t = -1 ∧
      ∀ v : CircularSlot → ℝ, q t v = 0 → v ≠ 0 → 0 < q v v := by
  dsimp only
  have hρ : 0 < a₀ p * a₁ p := mul_pos ha₀ ha₁
  let s : ℝ := Real.sqrt (X p / (a₀ p * a₁ p))
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hX hρ)
  have hs2 : s ^ 2 = X p / (a₀ p * a₁ p) := Real.sq_sqrt (div_pos hX hρ).le
  let t : CircularSlot → ℝ := fun
    | .inr 0 => s * w p
    | .inr 1 => s
    | .inl _ => 0
  have hqt (v : CircularSlot → ℝ) :
      (∑ i, ∑ j, deSitterMetricMatrix a₀ a₁ Ω X w p i j * t i * v j) =
        -(s * ((a₀ p * a₁ p) / X p)) * v (.inr 1) := by
    simp [t, deSitterMetricMatrix, deSitterOrbitBlock, deSitterGramBlock,
      Fintype.sum_sum_type, Fin.sum_univ_two]
    field_simp [hX.ne']
    ring
  refine ⟨t, ?_, ?_⟩
  · rw [hqt]
    change -(s * ((a₀ p * a₁ p) / X p)) * s = -1
    calc
      -(s * ((a₀ p * a₁ p) / X p)) * s = -(s ^ 2 * ((a₀ p * a₁ p) / X p)) := by ring
      _ = -1 := by rw [hs2]; field_simp [hX.ne', hρ.ne']
  · intro v horth hne
    rw [hqt] at horth
    have hcoeff : -(s * ((a₀ p * a₁ p) / X p)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hs.ne' (div_ne_zero hρ.ne' hX.ne'))
    have hv1 : v (.inr 1) = 0 := (mul_eq_zero.mp horth).resolve_left hcoeff
    have hqv :
        (∑ i, ∑ j, deSitterMetricMatrix a₀ a₁ Ω X w p i j * v i * v j) =
          (Ω p / a₀ p) * (v (.inl 0)) ^ 2 +
          (Ω p / a₁ p) * (v (.inl 1)) ^ 2 +
          X p * (v (.inr 0)) ^ 2 := by
      simp [deSitterMetricMatrix, deSitterOrbitBlock, deSitterGramBlock, hv1,
        Fintype.sum_sum_type, Fin.sum_univ_two]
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
    have t0 : 0 ≤ (Ω p / a₀ p) * (v (.inl 0)) ^ 2 := by positivity
    have t1 : 0 ≤ (Ω p / a₁ p) * (v (.inl 1)) ^ 2 := by positivity
    have t2 : 0 ≤ X p * (v (.inr 0)) ^ 2 := by positivity
    rcases hnonzero with h0 | h1 | h2
    · linarith [mul_pos (div_pos hΩ ha₀) (sq_pos_of_ne_zero h0)]
    · linarith [mul_pos (div_pos hΩ ha₁) (sq_pos_of_ne_zero h1)]
    · linarith [mul_pos hX (sq_pos_of_ne_zero h2)]

/-! ### Smoothness and exact derivative helpers -/

private theorem first_eq_dir (f : OrbitPlane → ℝ) (p : OrbitPlane) (a : OrbitSlot) :
    fderiv ℝ f p (planarBasis a) = directional (directions a) f p := by
  fin_cases a <;> rfl

private theorem second_eq_dir (f : OrbitPlane → ℝ) (p : OrbitPlane) (a b : OrbitSlot) :
    fderiv ℝ (fun y => fderiv ℝ f y (planarBasis b)) p (planarBasis a) =
      directional (directions a) (directional (directions b) f) p := by
  have h : (fun y => fderiv ℝ f y (planarBasis b)) = directional (directions b) f :=
    funext fun y => first_eq_dir f y b
  rw [h]; exact first_eq_dir _ p a

private theorem diffAt_div_ds {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) p := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul ((hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt).differentiableAt

private theorem directional_div_ds (v : OrbitPlane) {f g : OrbitPlane → ℝ} {p : OrbitPlane}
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

private theorem directional_neg_ds (v : OrbitPlane) (f : OrbitPlane → ℝ) (p : OrbitPlane) :
    directional v (fun y => -f y) p = -directional v f p := by
  unfold directional; rw [fderiv_fun_neg]; rfl

private theorem second_directional_comm_ds {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (u v : OrbitPlane) :
    directional u (directional v f) p = directional v (directional u f) p := by
  have hsym := hf.isSymmSndFDerivAt (n := 2) (by norm_num)
  have hd (u' w' : OrbitPlane) :
      directional u' (directional w' f) p = fderiv ℝ (fderiv ℝ f) p u' w' :=
    directional_compL u' (ContinuousLinearMap.apply ℝ ℝ w')
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [hd u v, hd v u, hsym.eq u v]

private theorem deSitterOrbitBlock_diff {a₀ a₁ Ω : OrbitPlane → ℝ} {p : OrbitPlane}
    (ha₀ : a₀ p ≠ 0) (ha₁ : a₁ p ≠ 0)
    (hda₀ : DifferentiableAt ℝ a₀ p) (hda₁ : DifferentiableAt ℝ a₁ p)
    (hΩ : DifferentiableAt ℝ Ω p) (i j : OrbitSlot) :
    DifferentiableAt ℝ (fun y => deSitterOrbitBlock a₀ a₁ Ω y i j) p := by
  fin_cases i <;> fin_cases j
  · exact diffAt_div_ds hΩ hda₀ ha₀
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact diffAt_div_ds hΩ hda₁ ha₁

private theorem deSitterGramBlock_contDiffAt {a₀ a₁ X w : OrbitPlane → ℝ} {p : OrbitPlane}
    (hX : 0 < X p)
    (ha₀s : ContDiffAt ℝ 2 a₀ p) (ha₁s : ContDiffAt ℝ 2 a₁ p)
    (hXs : ContDiffAt ℝ 2 X p) (hws : ContDiffAt ℝ 2 w p) (i j : OrbitSlot) :
    ContDiffAt ℝ 2 (fun y => deSitterGramBlock a₀ a₁ X w y i j) p := by
  fin_cases i <;> fin_cases j
  · exact hXs
  · exact (hXs.mul hws).neg
  · exact (hXs.mul hws).neg
  · exact (hXs.mul (hws.pow 2)).sub ((ha₀s.mul ha₁s).div hXs hX.ne')

theorem deSitter_regularBlocks {a₀ a₁ Ω X w : OrbitPlane → ℝ} {U : Set OrbitPlane}
    (hO : IsOpen U)
    (ha₀s : ContDiffOn ℝ 2 a₀ U) (ha₁s : ContDiffOn ℝ 2 a₁ U)
    (hΩs : ContDiffOn ℝ 2 Ω U) (hXs : ContDiffOn ℝ 2 X U) (hws : ContDiffOn ℝ 2 w U)
    (ha₀p : ∀ p ∈ U, 0 < a₀ p) (ha₁p : ∀ p ∈ U, 0 < a₁ p)
    (hΩp : ∀ p ∈ U, 0 < Ω p) (hXp : ∀ p ∈ U, 0 < X p) :
    RegularBlocks (deSitterOrbitBlock a₀ a₁ Ω) (deSitterGramBlock a₀ a₁ X w) U where
  isOpen := hO
  q_inv p hp := isUnit_iff_ne_zero.mpr
    (deSitterOrbitBlock_det_pos (ha₀p p hp) (ha₁p p hp) (hΩp p hp)).ne'
  g_inv p hp := isUnit_iff_ne_zero.mpr
    (deSitterGramBlock_det_neg (ha₀p p hp) (ha₁p p hp) (hXp p hp)).ne
  q_diff p hp := deSitterOrbitBlock_diff (ha₀p p hp).ne' (ha₁p p hp).ne'
    ((ha₀s.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num))
    ((ha₁s.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num))
    ((hΩs.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num))
  g_diff p hp i j := (deSitterGramBlock_contDiffAt (hXp p hp)
    (ha₀s.contDiffAt (hO.mem_nhds hp)) (ha₁s.contDiffAt (hO.mem_nhds hp))
    (hXs.contDiffAt (hO.mem_nhds hp)) (hws.contDiffAt (hO.mem_nhds hp)) i j).differentiableAt
    (by norm_num)

/-! ### Exact algebraic cyclic Einstein (`Ric - Λ g`) jet identities -/

private theorem ricCyclic_deSitter_00_jet
    (Λ a₀ a₁ Ω X w da₀0 da₀1 da₁0 da₁1 dΩ0 dΩ1 dX0 dX1 dw0 dw1 ddX00 ddX11 : ℝ)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (hΩ : Ω ≠ 0) (hX : X ≠ 0) :
    let iq : OrbitMatrix := !![a₀ / Ω, 0; 0, a₁ / Ω]
    let ig : OrbitMatrix := !![1 / X - X * w ^ 2 / (a₀ * a₁), -(X * w / (a₀ * a₁));
                                -(X * w / (a₀ * a₁)), -(X / (a₀ * a₁))]
    let dq : OrbitSlot → OrbitMatrix :=
      ![!![(dΩ0 * a₀ - Ω * da₀0) / a₀ ^ 2, 0; 0, (dΩ0 * a₁ - Ω * da₁0) / a₁ ^ 2],
        !![(dΩ1 * a₀ - Ω * da₀1) / a₀ ^ 2, 0; 0, (dΩ1 * a₁ - Ω * da₁1) / a₁ ^ 2]]
    let dG : OrbitSlot → OrbitMatrix :=
      ![!![dX0, -(dX0 * w + X * dw0);
           -(dX0 * w + X * dw0),
           dX0 * w ^ 2 + 2 * X * w * dw0 - ((da₀0 * a₁ + a₀ * da₁0) * X - a₀ * a₁ * dX0) / X ^ 2],
        !![dX1, -(dX1 * w + X * dw1);
           -(dX1 * w + X * dw1),
           dX1 * w ^ 2 + 2 * X * w * dw1 - ((da₀1 * a₁ + a₀ * da₁1) * X - a₀ * a₁ * dX1) / X ^ 2]]
    let ddG : OrbitSlot → OrbitSlot → OrbitMatrix :=
      fun i j => if i = 0 ∧ j = 0 then !![ddX00, 0; 0, 0]
                 else if i = 1 ∧ j = 1 then !![ddX11, 0; 0, 0]
                 else 0;
    -(2 * Ω * X) * (ricCyclic iq ig dq dG ddG 0 0 - Λ * X) =
      X * (a₀ * ddX00 + da₀0 * dX0 + a₁ * ddX11 + da₁1 * dX1) -
        (a₀ * dX0 ^ 2 + a₁ * dX1 ^ 2) +
        (a₀ * (-(X ^ 2 / a₀) * dw1) ^ 2 + a₁ * ((X ^ 2 / a₁) * dw0) ^ 2) -
        X ^ 2 * (-(2 * Λ * Ω)) := by
  dsimp only
  simp [ricCyclic, cyclicCoefficientRate, blockSymbol, Fintype.sum_sum_type,
    Fin.sum_univ_two, Matrix.mul_apply]
  field_simp [ha₀, ha₁, hΩ, hX]
  ring

private theorem ricCyclic_deSitter_01_jet
    (Λ a₀ a₁ Ω X w da₀0 da₀1 da₁0 da₁1 dΩ0 dΩ1 dX0 dX1 dw0 dw1 ddX00 ddX11 ddw00 ddw11 : ℝ)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (hΩ : Ω ≠ 0) (hX : X ≠ 0) :
    let iq : OrbitMatrix := !![a₀ / Ω, 0; 0, a₁ / Ω]
    let ig : OrbitMatrix := !![1 / X - X * w ^ 2 / (a₀ * a₁), -(X * w / (a₀ * a₁));
                                -(X * w / (a₀ * a₁)), -(X / (a₀ * a₁))]
    let dq : OrbitSlot → OrbitMatrix :=
      ![!![(dΩ0 * a₀ - Ω * da₀0) / a₀ ^ 2, 0; 0, (dΩ0 * a₁ - Ω * da₁0) / a₁ ^ 2],
        !![(dΩ1 * a₀ - Ω * da₀1) / a₀ ^ 2, 0; 0, (dΩ1 * a₁ - Ω * da₁1) / a₁ ^ 2]]
    let dG : OrbitSlot → OrbitMatrix :=
      ![!![dX0, -(dX0 * w + X * dw0);
           -(dX0 * w + X * dw0),
           dX0 * w ^ 2 + 2 * X * w * dw0 - ((da₀0 * a₁ + a₀ * da₁0) * X - a₀ * a₁ * dX0) / X ^ 2],
        !![dX1, -(dX1 * w + X * dw1);
           -(dX1 * w + X * dw1),
           dX1 * w ^ 2 + 2 * X * w * dw1 - ((da₀1 * a₁ + a₀ * da₁1) * X - a₀ * a₁ * dX1) / X ^ 2]]
    let ddG : OrbitSlot → OrbitSlot → OrbitMatrix :=
      fun i j => if i = 0 ∧ j = 0 then !![ddX00, -(ddX00 * w + 2 * dX0 * dw0 + X * ddw00); 0, 0]
                 else if i = 1 ∧ j = 1 then !![ddX11, -(ddX11 * w + 2 * dX1 * dw1 + X * ddw11); 0, 0]
                 else 0;
    (2 * Ω * X / (a₀ * a₁)) *
        ((ricCyclic iq ig dq dG ddG 0 1 - Λ * (-(X * w))) +
          w * (ricCyclic iq ig dq dG ddG 0 0 - Λ * X)) =
      ((2 * X * dX0 * dw0 + X ^ 2 * ddw00) * a₁ - X ^ 2 * dw0 * da₁0) / a₁ ^ 2 +
        ((2 * X * dX1 * dw1 + X ^ 2 * ddw11) * a₀ - X ^ 2 * dw1 * da₀1) / a₀ ^ 2 := by
  dsimp only
  simp [ricCyclic, cyclicCoefficientRate, blockSymbol, Fintype.sum_sum_type,
    Fin.sum_univ_two, Matrix.mul_apply]
  field_simp [ha₀, ha₁, hΩ, hX]
  ring

/-! ### General frame-dragging twist duality and exact block jets -/

/-- General circular frame-dragging twist differential relation:
`∂_0 Y = -(X² / a₀) ∂_1 w` and `∂_1 Y = (X² / a₁) ∂_0 w`. -/
def IsDeSitterTwistOn (a₀ a₁ X w Y : OrbitPlane → ℝ) (U : Set OrbitPlane) : Prop :=
  ∀ p ∈ U,
    directional radial Y p = -((X p) ^ 2 / a₀ p) * directional polar w p ∧
    directional polar Y p = ((X p) ^ 2 / a₁ p) * directional radial w p

private theorem deSitter_firstBlock_orbit {a₀ a₁ Ω : OrbitPlane → ℝ} {p : OrbitPlane}
    (ha₀ : a₀ p ≠ 0) (ha₁ : a₁ p ≠ 0)
    (hda₀ : DifferentiableAt ℝ a₀ p) (hda₁ : DifferentiableAt ℝ a₁ p)
    (hΩ : DifferentiableAt ℝ Ω p) :
    firstBlock (deSitterOrbitBlock a₀ a₁ Ω) p =
      ![!![(directional radial Ω p * a₀ p - Ω p * directional radial a₀ p) / (a₀ p) ^ 2, 0;
           0, (directional radial Ω p * a₁ p - Ω p * directional radial a₁ p) / (a₁ p) ^ 2],
        !![(directional polar Ω p * a₀ p - Ω p * directional polar a₀ p) / (a₀ p) ^ 2, 0;
           0, (directional polar Ω p * a₁ p - Ω p * directional polar a₁ p) / (a₁ p) ^ 2]] := by
  funext k; ext i j
  change fderiv ℝ (fun y => deSitterOrbitBlock a₀ a₁ Ω y i j) p (planarBasis k) = _
  rw [first_eq_dir]
  have hd0 : directions 0 = radial := rfl
  have hd1 : directions 1 = polar := rfl
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, deSitterOrbitBlock, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, hd0, hd1, directional_const]
  · exact directional_div_ds radial hΩ hda₀ ha₀
  · exact directional_div_ds radial hΩ hda₁ ha₁
  · exact directional_div_ds polar hΩ hda₀ ha₀
  · exact directional_div_ds polar hΩ hda₁ ha₁

private theorem deSitter_firstBlock_gram {a₀ a₁ X w : OrbitPlane → ℝ} {p : OrbitPlane}
    (hX : 0 < X p)
    (hda₀ : DifferentiableAt ℝ a₀ p) (hda₁ : DifferentiableAt ℝ a₁ p)
    (hXd : DifferentiableAt ℝ X p) (hwd : DifferentiableAt ℝ w p) :
    firstBlock (deSitterGramBlock a₀ a₁ X w) p =
      ![!![directional radial X p,
           -(directional radial X p * w p + X p * directional radial w p);
           -(directional radial X p * w p + X p * directional radial w p),
           directional radial X p * (w p) ^ 2 + 2 * X p * w p * directional radial w p -
             ((directional radial a₀ p * a₁ p + a₀ p * directional radial a₁ p) * X p -
               a₀ p * a₁ p * directional radial X p) / (X p) ^ 2],
        !![directional polar X p,
           -(directional polar X p * w p + X p * directional polar w p);
           -(directional polar X p * w p + X p * directional polar w p),
           directional polar X p * (w p) ^ 2 + 2 * X p * w p * directional polar w p -
             ((directional polar a₀ p * a₁ p + a₀ p * directional polar a₁ p) * X p -
               a₀ p * a₁ p * directional polar X p) / (X p) ^ 2]] := by
  have hdρ : DifferentiableAt ℝ (fun y => a₀ y * a₁ y) p := hda₀.fun_mul hda₁
  have hd11 (v : OrbitPlane) :
      directional v (fun y => X y * (w y) ^ 2 - (a₀ y * a₁ y) / X y) p =
        directional v X p * (w p) ^ 2 + 2 * X p * w p * directional v w p -
          ((directional v a₀ p * a₁ p + a₀ p * directional v a₁ p) * X p -
            a₀ p * a₁ p * directional v X p) / (X p) ^ 2 := by
    rw [directional_sub_real v (hXd.fun_mul (hwd.fun_pow 2)) (diffAt_div_ds hdρ hXd hX.ne'),
      directional_mul_real v hXd (hwd.fun_pow 2), directional_sq_real v hwd,
      directional_div_ds v hdρ hXd hX.ne', directional_mul_real v hda₀ hda₁]
    ring
  funext k; ext i j
  change fderiv ℝ (fun y => deSitterGramBlock a₀ a₁ X w y i j) p (planarBasis k) = _
  rw [first_eq_dir]
  have hd0 : directions 0 = radial := rfl
  have hd1 : directions 1 = polar := rfl
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, deSitterGramBlock, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, hd0, hd1]
  · rw [directional_neg_ds, directional_mul_real radial hXd hwd]
  · rw [directional_neg_ds, directional_mul_real radial hXd hwd]
  · exact hd11 radial
  · rw [directional_neg_ds, directional_mul_real polar hXd hwd]
  · rw [directional_neg_ds, directional_mul_real polar hXd hwd]
  · exact hd11 polar

private theorem deSitter_secondBlock_00 {a₀ a₁ X w : OrbitPlane → ℝ} {p : OrbitPlane}
    (k : OrbitSlot) :
    secondBlock (deSitterGramBlock a₀ a₁ X w) p k k 0 0 =
      directional (directions k) (directional (directions k) X) p :=
  second_eq_dir X p k k

private theorem deSitter_secondBlock_01 {a₀ a₁ X w : OrbitPlane → ℝ} {U : Set OrbitPlane}
    (hO : IsOpen U) (hXs : ContDiffOn ℝ 2 X U) (hws : ContDiffOn ℝ 2 w U)
    {p : OrbitPlane} (hp : p ∈ U) (k : OrbitSlot) :
    secondBlock (deSitterGramBlock a₀ a₁ X w) p k k 0 1 =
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
  have hev : (fun y => firstBlock (deSitterGramBlock a₀ a₁ X w) y k 0 1) =ᶠ[𝓝 p]
      fun y => -(directional v X y * w y + X y * directional v w y) := by
    filter_upwards [hO.mem_nhds hp] with y hy
    change fderiv ℝ (fun z => -(X z * w z)) y (planarBasis k) = _
    rw [first_eq_dir, directional_neg_ds,
      directional_mul_real v ((hXs.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num))
        ((hws.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num))]
  change fderiv ℝ (fun y => firstBlock (deSitterGramBlock a₀ a₁ X w) y k 0 1) p (planarBasis k) = _
  rw [first_eq_dir, directional_congr v hev, directional_neg_ds,
    directional_add_real v (hX'.fun_mul hwd) (hXd.fun_mul hw'),
    directional_mul_real v hX' hwd, directional_mul_real v hXd hw']
  ring

private theorem ricCyclic_eq_of_00_ds (iq ig : OrbitMatrix) (dq dG : OrbitSlot → OrbitMatrix)
    (ddG₁ ddG₂ : OrbitSlot → OrbitSlot → OrbitMatrix)
    (hiq : iq 0 1 = 0 ∧ iq 1 0 = 0)
    (h00 : ∀ k, ddG₁ k k 0 0 = ddG₂ k k 0 0) :
    ricCyclic iq ig dq dG ddG₁ 0 0 = ricCyclic iq ig dq dG ddG₂ 0 0 := by
  simp [ricCyclic, cyclicCoefficientRate, blockSymbol, Fintype.sum_sum_type,
    Fin.sum_univ_two, hiq.1, hiq.2, h00]

private theorem ricCyclic_eq_of_00_01_ds (iq ig : OrbitMatrix) (dq dG : OrbitSlot → OrbitMatrix)
    (ddG₁ ddG₂ : OrbitSlot → OrbitSlot → OrbitMatrix)
    (hiq : iq 0 1 = 0 ∧ iq 1 0 = 0)
    (h00 : ∀ k, ddG₁ k k 0 0 = ddG₂ k k 0 0)
    (h01 : ∀ k, ddG₁ k k 0 1 = ddG₂ k k 0 1) :
    ricCyclic iq ig dq dG ddG₁ 0 0 = ricCyclic iq ig dq dG ddG₂ 0 0 ∧
    ricCyclic iq ig dq dG ddG₁ 0 1 = ricCyclic iq ig dq dG ddG₂ 0 1 := by
  constructor <;>
    simp [ricCyclic, cyclicCoefficientRate, blockSymbol, Fintype.sum_sum_type,
      Fin.sum_univ_two, hiq.1, hiq.2, h00, h01]

private theorem laplace_deSitter_expanded {a₀ a₁ f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hda₀ : DifferentiableAt ℝ a₀ p) (hda₁ : DifferentiableAt ℝ a₁ p)
    (hf : ContDiffAt ℝ 2 f p) :
    weightedLaplacian directions (deSitterWeights a₀ a₁) f p =
      a₀ p * directional radial (directional radial f) p +
      directional radial a₀ p * directional radial f p +
      a₁ p * directional polar (directional polar f) p +
      directional polar a₁ p * directional polar f p := by
  have hr := (directional_contDiffAt (n := 1) radial hf).differentiableAt (by norm_num)
  have hy := (directional_contDiffAt (n := 1) polar hf).differentiableAt (by norm_num)
  rw [weightedLaplacian, weightedDivergence, Fin.sum_univ_two]
  change directional radial (fun y => a₀ y * directional radial f y) p +
    directional polar (fun y => a₁ y * directional polar f y) p = _
  rw [directional_mul_real radial hda₀ hr, directional_mul_real polar hda₁ hy]
  ring

/-- The cyclic `(φ, φ)` Einstein defect `R_{φφ} - Λ X` equals `-1 / (2 Ω X)` times
the scalar cosmological Ernst–de Sitter `einsteinNormResidual` with source `s = -2 Λ Ω`. -/
theorem ricCyclic_deSitter_00_eq_einsteinNormResidual
    (Λ : ℝ) {a₀ a₁ Ω X w Y : OrbitPlane → ℝ} {U : Set OrbitPlane}
    (hO : IsOpen U)
    (ha₀s : ContDiffOn ℝ 2 a₀ U) (ha₁s : ContDiffOn ℝ 2 a₁ U)
    (hΩs : ContDiffOn ℝ 2 Ω U) (hXs : ContDiffOn ℝ 2 X U) (hws : ContDiffOn ℝ 2 w U)
    (ha₀p : ∀ p ∈ U, 0 < a₀ p) (ha₁p : ∀ p ∈ U, 0 < a₁ p)
    (hΩp : ∀ p ∈ U, 0 < Ω p) (hXp : ∀ p ∈ U, 0 < X p)
    (hTw : IsDeSitterTwistOn a₀ a₁ X w Y U) {p : OrbitPlane} (hp : p ∈ U) :
    einsteinNormResidual directions (deSitterWeights a₀ a₁) (deSitterSource Λ Ω) X Y p =
      -(2 * Ω p * X p) *
        (ricCyclic (deSitterOrbitBlock a₀ a₁ Ω p)⁻¹ (deSitterGramBlock a₀ a₁ X w p)⁻¹
          (firstBlock (deSitterOrbitBlock a₀ a₁ Ω) p) (firstBlock (deSitterGramBlock a₀ a₁ X w) p)
          (secondBlock (deSitterGramBlock a₀ a₁ X w) p) 0 0 - Λ * X p) := by
  have ha₀ := ha₀p p hp
  have ha₁ := ha₁p p hp
  have hΩ := hΩp p hp
  have hX := hXp p hp
  have hda₀ := (ha₀s.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)
  have hda₁ := (ha₁s.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)
  have hΩc := hΩs.contDiffAt (hO.mem_nhds hp)
  have hXc := hXs.contDiffAt (hO.mem_nhds hp)
  have hwc := hws.contDiffAt (hO.mem_nhds hp)
  let ddG₀ : OrbitSlot → OrbitSlot → OrbitMatrix :=
    fun i j => if i = 0 ∧ j = 0 then !![directional radial (directional radial X) p, 0; 0, 0]
               else if i = 1 ∧ j = 1 then !![directional polar (directional polar X) p, 0; 0, 0]
               else 0
  rw [deSitterOrbitBlock_inv ha₀.ne' ha₁.ne' hΩ.ne',
    deSitterGramBlock_inv ha₀.ne' ha₁.ne' hX.ne',
    deSitter_firstBlock_orbit ha₀.ne' ha₁.ne' hda₀ hda₁ (hΩc.differentiableAt (by norm_num)),
    deSitter_firstBlock_gram hX hda₀ hda₁ (hXc.differentiableAt (by norm_num))
      (hwc.differentiableAt (by norm_num))]
  rw [ricCyclic_eq_of_00_ds _ _ _ _ (secondBlock (deSitterGramBlock a₀ a₁ X w) p) ddG₀
    ⟨by simp, by simp⟩
    (fun k => by fin_cases k <;> simp [ddG₀, deSitter_secondBlock_00, directions])]
  have hjet := ricCyclic_deSitter_00_jet Λ (a₀ p) (a₁ p) (Ω p) (X p) (w p)
    (directional radial a₀ p) (directional polar a₀ p)
    (directional radial a₁ p) (directional polar a₁ p)
    (directional radial Ω p) (directional polar Ω p)
    (directional radial X p) (directional polar X p)
    (directional radial w p) (directional polar w p)
    (directional radial (directional radial X) p)
    (directional polar (directional polar X) p) ha₀.ne' ha₁.ne' hΩ.ne' hX.ne'
  rw [hjet, einsteinNormResidual, normResidual, laplace_deSitter_expanded hda₀ hda₁ hXc]
  simp only [Fin.sum_univ_two, deSitterWeights, deSitterSource, directions, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide]
  rw [(hTw p hp).1, (hTw p hp).2]

/-- The frame-dragging Einstein combination `(R_{φt} - Λ G_{φt}) + w (R_{φφ} - Λ G_{φφ})`
is completely independent of `Λ` and equals the exact integrability divergence
`∂_0((X² / a₁) ∂_0 w) + ∂_1((X² / a₀) ∂_1 w)` for the twist potential `Y`. -/
theorem ricCyclic_deSitter_01_eq_frameDragging
    (Λ : ℝ) {a₀ a₁ Ω X w : OrbitPlane → ℝ} {U : Set OrbitPlane}
    (hO : IsOpen U)
    (ha₀s : ContDiffOn ℝ 2 a₀ U) (ha₁s : ContDiffOn ℝ 2 a₁ U)
    (hΩs : ContDiffOn ℝ 2 Ω U) (hXs : ContDiffOn ℝ 2 X U) (hws : ContDiffOn ℝ 2 w U)
    (ha₀p : ∀ p ∈ U, 0 < a₀ p) (ha₁p : ∀ p ∈ U, 0 < a₁ p)
    (hΩp : ∀ p ∈ U, 0 < Ω p) (hXp : ∀ p ∈ U, 0 < X p) {p : OrbitPlane} (hp : p ∈ U) :
    let iq := (deSitterOrbitBlock a₀ a₁ Ω p)⁻¹
    let ig := (deSitterGramBlock a₀ a₁ X w p)⁻¹
    let dq := firstBlock (deSitterOrbitBlock a₀ a₁ Ω) p
    let dG := firstBlock (deSitterGramBlock a₀ a₁ X w) p
    let ddG := secondBlock (deSitterGramBlock a₀ a₁ X w) p
    directional radial (fun y => (X y) ^ 2 / a₁ y * directional radial w y) p +
      directional polar (fun y => (X y) ^ 2 / a₀ y * directional polar w y) p =
      (2 * Ω p * X p / (a₀ p * a₁ p)) *
        ((ricCyclic iq ig dq dG ddG 0 1 - Λ * (-(X p * w p))) +
          w p * (ricCyclic iq ig dq dG ddG 0 0 - Λ * X p)) := by
  dsimp only
  have ha₀ := ha₀p p hp
  have ha₁ := ha₁p p hp
  have hΩ := hΩp p hp
  have hX := hXp p hp
  have hda₀ := (ha₀s.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)
  have hda₁ := (ha₁s.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)
  have hΩc := hΩs.contDiffAt (hO.mem_nhds hp)
  have hXc := hXs.contDiffAt (hO.mem_nhds hp)
  have hwc := hws.contDiffAt (hO.mem_nhds hp)
  have hXd := hXc.differentiableAt (by norm_num)
  have hwr := (directional_contDiffAt (n := 1) radial hwc).differentiableAt (by norm_num)
  have hwy := (directional_contDiffAt (n := 1) polar hwc).differentiableAt (by norm_num)
  have hL :
      directional radial (fun y => (X y) ^ 2 / a₁ y * directional radial w y) p =
        ((2 * X p * directional radial X p * directional radial w p +
          (X p) ^ 2 * directional radial (directional radial w) p) * a₁ p -
          (X p) ^ 2 * directional radial w p * directional radial a₁ p) / (a₁ p) ^ 2 := by
    rw [directional_mul_real radial (diffAt_div_ds (hXd.fun_pow 2) hda₁ ha₁.ne') hwr,
      directional_div_ds radial (hXd.fun_pow 2) hda₁ ha₁.ne', directional_sq_real radial hXd]
    field_simp [ha₁.ne']; ring
  have hR :
      directional polar (fun y => (X y) ^ 2 / a₀ y * directional polar w y) p =
        ((2 * X p * directional polar X p * directional polar w p +
          (X p) ^ 2 * directional polar (directional polar w) p) * a₀ p -
          (X p) ^ 2 * directional polar w p * directional polar a₀ p) / (a₀ p) ^ 2 := by
    rw [directional_mul_real polar (diffAt_div_ds (hXd.fun_pow 2) hda₀ ha₀.ne') hwy,
      directional_div_ds polar (hXd.fun_pow 2) hda₀ ha₀.ne', directional_sq_real polar hXd]
    field_simp [ha₀.ne']; ring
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
  rw [hL, hR, deSitterOrbitBlock_inv ha₀.ne' ha₁.ne' hΩ.ne',
    deSitterGramBlock_inv ha₀.ne' ha₁.ne' hX.ne',
    deSitter_firstBlock_orbit ha₀.ne' ha₁.ne' hda₀ hda₁ (hΩc.differentiableAt (by norm_num)),
    deSitter_firstBlock_gram hX hda₀ hda₁ hXd (hwc.differentiableAt (by norm_num))]
  have hrep := ricCyclic_eq_of_00_01_ds
    !![a₀ p / Ω p, 0; 0, a₁ p / Ω p]
    !![1 / X p - X p * (w p) ^ 2 / (a₀ p * a₁ p), -(X p * w p / (a₀ p * a₁ p));
       -(X p * w p / (a₀ p * a₁ p)), -(X p / (a₀ p * a₁ p))]
    ![!![(directional radial Ω p * a₀ p - Ω p * directional radial a₀ p) / (a₀ p) ^ 2, 0;
         0, (directional radial Ω p * a₁ p - Ω p * directional radial a₁ p) / (a₁ p) ^ 2],
      !![(directional polar Ω p * a₀ p - Ω p * directional polar a₀ p) / (a₀ p) ^ 2, 0;
         0, (directional polar Ω p * a₁ p - Ω p * directional polar a₁ p) / (a₁ p) ^ 2]]
    ![!![directional radial X p,
         -(directional radial X p * w p + X p * directional radial w p);
         -(directional radial X p * w p + X p * directional radial w p),
         directional radial X p * (w p) ^ 2 + 2 * X p * w p * directional radial w p -
           ((directional radial a₀ p * a₁ p + a₀ p * directional radial a₁ p) * X p -
             a₀ p * a₁ p * directional radial X p) / (X p) ^ 2],
      !![directional polar X p,
         -(directional polar X p * w p + X p * directional polar w p);
         -(directional polar X p * w p + X p * directional polar w p),
         directional polar X p * (w p) ^ 2 + 2 * X p * w p * directional polar w p -
           ((directional polar a₀ p * a₁ p + a₀ p * directional polar a₁ p) * X p -
             a₀ p * a₁ p * directional polar X p) / (X p) ^ 2]]
    (secondBlock (deSitterGramBlock a₀ a₁ X w) p) ddG₀
    ⟨by simp, by simp⟩
    (fun k => by fin_cases k <;> simp [ddG₀, deSitter_secondBlock_00, directions])
    (fun k => by fin_cases k <;> simp [ddG₀, deSitter_secondBlock_01 hO hXs hws hp, directions])
  rw [hrep.1, hrep.2]
  exact (ricCyclic_deSitter_01_jet Λ (a₀ p) (a₁ p) (Ω p) (X p) (w p)
    (directional radial a₀ p) (directional polar a₀ p)
    (directional radial a₁ p) (directional polar a₁ p)
    (directional radial Ω p) (directional polar Ω p)
    (directional radial X p) (directional polar X p)
    (directional radial w p) (directional polar w p)
    (directional radial (directional radial X) p)
    (directional polar (directional polar X) p)
    (directional radial (directional radial w) p)
    (directional polar (directional polar w) p) ha₀.ne' ha₁.ne' hΩ.ne' hX.ne').symm

/-- `IsDeSitterTwistOn` and `C²` smoothness of `w` imply vanishing of the
conservative scalar Ernst `twistResidual`. -/
theorem twistResidual_eq_zero_of_isDeSitterTwist
    {a₀ a₁ X w Y : OrbitPlane → ℝ} {U : Set OrbitPlane}
    (hO : IsOpen U) (hws : ContDiffOn ℝ 2 w U)
    (ha₀p : ∀ p ∈ U, 0 < a₀ p) (ha₁p : ∀ p ∈ U, 0 < a₁ p)
    (hXp : ∀ p ∈ U, 0 < X p)
    (hTw : IsDeSitterTwistOn a₀ a₁ X w Y U) {p : OrbitPlane} (hp : p ∈ U) :
    twistResidual directions (deSitterWeights a₀ a₁) X Y p = 0 := by
  have hR : (fun y => a₀ y * twistFlux directions X Y 0 y) =ᶠ[𝓝 p]
      fun y => -directional polar w y := by
    filter_upwards [hO.mem_nhds hp] with y hy
    change a₀ y * (directional radial Y y / (X y) ^ 2) = _
    rw [(hTw y hy).1]; field_simp [(ha₀p y hy).ne', (hXp y hy).ne']
  have hY : (fun y => a₁ y * twistFlux directions X Y 1 y) =ᶠ[𝓝 p]
      fun y => directional radial w y := by
    filter_upwards [hO.mem_nhds hp] with y hy
    change a₁ y * (directional polar Y y / (X y) ^ 2) = _
    rw [(hTw y hy).2]; field_simp [(ha₁p y hy).ne', (hXp y hy).ne']
  rw [twistResidual, weightedDivergence, Fin.sum_univ_two]
  change directional radial (fun y => a₀ y * twistFlux directions X Y 0 y) p +
    directional polar (fun y => a₁ y * twistFlux directions X Y 1 y) p = 0
  rw [directional_congr radial hR, directional_congr polar hY, directional_neg_ds,
    second_directional_comm_ds (hws.contDiffAt (hO.mem_nhds hp)) radial polar, neg_add_cancel]

/-! ### Native 4D circular Einstein–de Sitter charts and Mazur–de Sitter comparison -/

/-- A smooth 4D circular Einstein chart (`Ric(g) = Λ g`) on an open orbit region `U`,
equipped with a `C²` twist potential `Y` satisfying `IsDeSitterTwistOn`. -/
structure NativeDeSitterChartOn
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpacetimeModel M] [IsManifold I₀ ∞ M]
    (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M SpacetimeModel)
    (Λ : ℝ) (U : Set OrbitPlane) (t₀ φ₀ : ℝ)
    (a₀ a₁ Ω X w Y : OrbitPlane → ℝ) : Prop where
  chart_mem_atlas : c ∈ IsManifold.maximalAtlas I₀ ∞ M
  isOpen : IsOpen U
  smooth_a₀ : ContDiffOn ℝ 2 a₀ U
  smooth_a₁ : ContDiffOn ℝ 2 a₁ U
  smooth_Ω : ContDiffOn ℝ 2 Ω U
  smooth_X : ContDiffOn ℝ 2 X U
  smooth_w : ContDiffOn ℝ 2 w U
  smooth_Y : ContDiffOn ℝ 2 Y U
  pos_a₀ : ∀ p ∈ U, 0 < a₀ p
  pos_a₁ : ∀ p ∈ U, 0 < a₁ p
  pos_Ω : ∀ p ∈ U, 0 < Ω p
  pos_X : ∀ p ∈ U, 0 < X p
  in_target : ∀ p ∈ U, sample t₀ φ₀ p ∈ c.target
  block_eq : ∀ p ∈ U,
    blockMetric g c =ᶠ[𝓝 (sample t₀ φ₀ p)]
      blockRepresentative (deSitterOrbitBlock a₀ a₁ Ω) (deSitterGramBlock a₀ a₁ X w)
  twist : IsDeSitterTwistOn a₀ a₁ X w Y U
  einstein : ∀ p ∈ U,
    ricciTensor D (g.compatible_torsionFree_smooth D hgm ht) ht (c.symm (sample t₀ φ₀ p)) =
      Λ • g.form (c.symm (sample t₀ φ₀ p))

section ChartConsequences

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpacetimeModel M] [IsManifold I₀ ∞ M]
  {g : PseudoRiemannianMetric I₀ M}
  {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M → Type _)}
  {hgm : g.Compatible D} {ht : D.torsion = 0}
  {c : OpenPartialHomeomorph M SpacetimeModel}
  {Λ : ℝ} {U : Set OrbitPlane} {t₀ φ₀ : ℝ}
  {a₀ a₁ Ω X w Y : OrbitPlane → ℝ}

private theorem proj_sample_ds (a b : ℝ) (p : OrbitPlane) : proj (sample a b p) = p := by
  change (chartProduct (chartProduct.symm (p, (a, b)))).1 = p
  rw [chartProduct.apply_symm_apply]

theorem NativeDeSitterChartOn.regularBlocks
    (h : NativeDeSitterChartOn g D hgm ht c Λ U t₀ φ₀ a₀ a₁ Ω X w Y) :
    RegularBlocks (deSitterOrbitBlock a₀ a₁ Ω) (deSitterGramBlock a₀ a₁ X w) U :=
  deSitter_regularBlocks h.isOpen h.smooth_a₀ h.smooth_a₁ h.smooth_Ω h.smooth_X h.smooth_w
    h.pos_a₀ h.pos_a₁ h.pos_Ω h.pos_X

/-- Both cyclic coordinate fields (`∂_φ` and `∂_t`) are genuine intrinsic Killing fields. -/
theorem NativeDeSitterChartOn.cyclic_isKilling
    (h : NativeDeSitterChartOn g D hgm ht c Λ U t₀ φ₀ a₀ a₁ Ω X w Y) (k : OrbitSlot) :
    g.IsIntrinsicKillingOn (coordinateField c (.inr k)) ((c.symm ∘ sample t₀ φ₀) '' U) := by
  refine circular_coordinate_isKillingOn g D hgm ht c h.chart_mem_atlas h.regularBlocks ?_ ?_ ?_ k
  · rintro _ ⟨p, hp, rfl⟩; exact c.map_target (h.in_target p hp)
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [Function.comp_apply, c.right_inv (h.in_target p hp), proj_sample_ds] using hp
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [Function.comp_apply, c.right_inv (h.in_target p hp)] using h.block_eq p hp

/-- The intrinsic cyclic Ricci tensor equals `Λ • deSitterGramBlock` at every orbit point. -/
theorem NativeDeSitterChartOn.ricCyclic_eq_einstein
    (h : NativeDeSitterChartOn g D hgm ht c Λ U t₀ φ₀ a₀ a₁ Ω X w Y)
    {p : OrbitPlane} (hp : p ∈ U) (i j : OrbitSlot) :
    ricCyclic (deSitterOrbitBlock a₀ a₁ Ω p)⁻¹ (deSitterGramBlock a₀ a₁ X w p)⁻¹
      (firstBlock (deSitterOrbitBlock a₀ a₁ Ω) p) (firstBlock (deSitterGramBlock a₀ a₁ X w) p)
      (secondBlock (deSitterGramBlock a₀ a₁ X w) p) i j =
        Λ * deSitterGramBlock a₀ a₁ X w p i j := by
  let x := c.symm (sample t₀ φ₀ p)
  have hx : x ∈ c.source := c.map_target (h.in_target p hp)
  have hcx : c x = sample t₀ φ₀ p := c.right_inv (h.in_target p hp)
  have hproj : proj (c x) = p := by rw [hcx, proj_sample_ds]
  have hrep : blockMetric g c =ᶠ[𝓝 (c x)]
      blockRepresentative (deSitterOrbitBlock a₀ a₁ Ω) (deSitterGramBlock a₀ a₁ X w) := by
    rw [hcx]; exact h.block_eq p hp
  have hGfirst (m a b : OrbitSlot) :
      DifferentiableAt ℝ (fun y => firstBlock (deSitterGramBlock a₀ a₁ X w) y m a b) p := by
    have hcd := deSitterGramBlock_contDiffAt (h.pos_X p hp)
      (h.smooth_a₀.contDiffAt (h.isOpen.mem_nhds hp))
      (h.smooth_a₁.contDiffAt (h.isOpen.mem_nhds hp))
      (h.smooth_X.contDiffAt (h.isOpen.mem_nhds hp))
      (h.smooth_w.contDiffAt (h.isOpen.mem_nhds hp)) a b
    rw [show (fun y => firstBlock (deSitterGramBlock a₀ a₁ X w) y m a b) =
        directional (directions m) (fun y => deSitterGramBlock a₀ a₁ X w y a b) from
        funext fun y => first_eq_dir _ y m]
    exact (directional_contDiffAt (n := 1) (directions m) hcd).differentiableAt (by norm_num)
  have hRic := native_ricci_cyclic g D hgm ht (g.compatible_torsionFree_smooth D hgm ht)
    c h.chart_mem_atlas h.regularBlocks hx (by rw [hproj]; exact hp) hrep
    (fun y _ a b => deSitterGramBlock_symm a₀ a₁ X w y a b) (by rwa [hproj]) i j
  rw [h.einstein p hp] at hRic
  have hform : g.form (c.symm (sample t₀ φ₀ p)) (coordinateField c (.inr i) x)
      (coordinateField c (.inr j) x) = deSitterGramBlock a₀ a₁ X w p i j := by
    have he := congrArg (fun A : Matrix CircularSlot CircularSlot ℝ => A (.inr i) (.inr j))
      (h.block_eq p hp).self_of_nhds
    simpa only [blockMetric, blockRepresentative, Matrix.of_apply, Matrix.fromBlocks_apply₂₂,
      proj_sample_ds] using he
  rw [hproj] at hRic
  change Λ * ((g.form (c.symm (sample t₀ φ₀ p)) (coordinateField c (.inr i) x))
    (coordinateField c (.inr j) x)) = _ at hRic
  rw [hform] at hRic
  exact hRic.symm

/-- Vanishing of `einsteinNormResidual` from the intrinsic 4D Einstein equation `Ric(g) = Λ g`. -/
theorem NativeDeSitterChartOn.einsteinNormResidual_eq_zero
    (h : NativeDeSitterChartOn g D hgm ht c Λ U t₀ φ₀ a₀ a₁ Ω X w Y)
    {p : OrbitPlane} (hp : p ∈ U) :
    einsteinNormResidual directions (deSitterWeights a₀ a₁) (deSitterSource Λ Ω) X Y p = 0 := by
  rw [ricCyclic_deSitter_00_eq_einsteinNormResidual Λ h.isOpen h.smooth_a₀ h.smooth_a₁
    h.smooth_Ω h.smooth_X h.smooth_w h.pos_a₀ h.pos_a₁ h.pos_Ω h.pos_X h.twist hp,
    h.ricCyclic_eq_einstein hp 0 0]
  simp [deSitterGramBlock]

/-- Vanishing of the conservative scalar Ernst `twistResidual`. -/
theorem NativeDeSitterChartOn.twistResidual_eq_zero
    (h : NativeDeSitterChartOn g D hgm ht c Λ U t₀ φ₀ a₀ a₁ Ω X w Y)
    {p : OrbitPlane} (hp : p ∈ U) :
    twistResidual directions (deSitterWeights a₀ a₁) X Y p = 0 :=
  twistResidual_eq_zero_of_isDeSitterTwist h.isOpen h.smooth_w h.pos_a₀ h.pos_a₁
    h.pos_X h.twist hp

/-- Cosmological matrix-current source law `div(w J) = sourceMatrix (-2 Λ Ω) Y`
derived directly from the intrinsic 4D Einstein tensor `Ric(g) = Λ g`. -/
theorem NativeDeSitterChartOn.current_divergence_eq_source
    (h : NativeDeSitterChartOn g D hgm ht c Λ U t₀ φ₀ a₀ a₁ Ω X w Y)
    {p : OrbitPlane} (hp : p ∈ U) :
    weightedDivergence directions (deSitterWeights a₀ a₁) (current directions X Y) p =
      sourceMatrix (deSitterSource Λ Ω p) (Y p) := by
  have hw (i : Fin 2) : DifferentiableOn ℝ (deSitterWeights a₀ a₁ i) U := by
    fin_cases i
    · exact h.smooth_a₀.differentiableOn (by norm_num)
    · exact h.smooth_a₁.differentiableOn (by norm_num)
  exact (current_divergence_eq_source_iff directions (deSitterWeights a₀ a₁) h.isOpen
    (deSitterSource Λ Ω) X Y h.smooth_X h.smooth_Y h.pos_X hw hp).mpr
    ⟨h.einsteinNormResidual_eq_zero hp, h.twistResidual_eq_zero hp⟩

end ChartConsequences

/-- Native 4D Mazur–de Sitter comparison theorem for two circular Einstein
charts solving `Ric(g_k) = Λ g_k` (`Λ ≥ 0`) over a common orbit region `U`
with shared orbit weights `(a₀, a₁)` and orbit factor `Ω` (allowing distinct
ambient 4-manifolds `M₁` and `M₂`): establishes the exact Mazur–de Sitter
divergence identity with cosmological twist term `+4 Λ Ω (Y₂ - Y₁)² / (X₁ X₂)`,
unconditional subharmonicity `0 ≤ weightedLaplacian`, and explicit chordal formula. -/
theorem native_de_sitter_mazur_comparison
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
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {U : Set OrbitPlane} {t₁ φ₁ t₂ φ₂ : ℝ}
    {a₀ a₁ Ω X₁ w₁ Y₁ X₂ w₂ Y₂ : OrbitPlane → ℝ}
    (h₁ : NativeDeSitterChartOn g₁ D₁ hgm₁ ht₁ c₁ Λ U t₁ φ₁ a₀ a₁ Ω X₁ w₁ Y₁)
    (h₂ : NativeDeSitterChartOn g₂ D₂ hgm₂ ht₂ c₂ Λ U t₂ φ₂ a₀ a₁ Ω X₂ w₂ Y₂)
    {p : OrbitPlane} (hp : p ∈ U) :
    let σ := deviation X₁ Y₁ X₂ Y₂
    weightedLaplacian directions (deSitterWeights a₀ a₁) σ p =
      (4 * Λ * Ω p) * (Y₂ p - Y₁ p) ^ 2 / (X₁ p * X₂ p) +
      (∑ i, deSitterWeights a₀ a₁ i p * squareEnergy
        (upperFactor (X₂ p) (Y₂ p) *
          (current directions X₂ Y₂ i p - current directions X₁ Y₁ i p) *
          inverseUpperFactor (X₁ p) (Y₁ p))) ∧
    0 ≤ weightedLaplacian directions (deSitterWeights a₀ a₁) σ p ∧
    σ p = ((X₂ p - X₁ p) ^ 2 + (Y₂ p - Y₁ p) ^ 2) / (X₁ p * X₂ p) := by
  dsimp only
  have hw (i : Fin 2) : DifferentiableOn ℝ (deSitterWeights a₀ a₁ i) U := by
    fin_cases i
    · exact h₁.smooth_a₀.differentiableOn (by norm_num)
    · exact h₁.smooth_a₁.differentiableOn (by norm_num)
  have hμ (i : Fin 2) : 0 ≤ deSitterWeights a₀ a₁ i p := by
    fin_cases i
    · exact (h₁.pos_a₀ p hp).le
    · exact (h₁.pos_a₁ p hp).le
  have hs : deSitterSource Λ Ω p ≤ 0 := by
    unfold deSitterSource
    nlinarith [mul_nonneg hΛ (h₁.pos_Ω p hp).le]
  have hid := mazur_de_sitter_identity_on directions (deSitterWeights a₀ a₁) h₁.isOpen
    (deSitterSource Λ Ω) X₁ Y₁ X₂ Y₂ h₁.smooth_X h₁.smooth_Y h₂.smooth_X h₂.smooth_Y
    h₁.pos_X h₂.pos_X hw
    (fun _ hy => h₁.current_divergence_eq_source hy)
    (fun _ hy => h₂.current_divergence_eq_source hy) hp
  have hcoef : -(2 * deSitterSource Λ Ω p) = 4 * Λ * Ω p := by
    unfold deSitterSource; ring
  rw [hcoef] at hid
  exact ⟨hid,
    mazur_de_sitter_subharmonic_on directions (deSitterWeights a₀ a₁) h₁.isOpen
      (deSitterSource Λ Ω) X₁ Y₁ X₂ Y₂ h₁.smooth_X h₁.smooth_Y h₂.smooth_X h₂.smooth_Y
      h₁.pos_X h₂.pos_X hw
      (fun _ hy => h₁.current_divergence_eq_source hy)
      (fun _ hy => h₂.current_divergence_eq_source hy) hp hs hμ,
    relative_trace_eq (h₁.pos_X p hp).ne' (h₂.pos_X p hp).ne' _ _⟩

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterNative
