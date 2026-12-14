import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TruthMines.DirichletEigenvalueRatioBounds.SobolevCalculus

/-!
# Three-Dimensional $C^1_c(\Omega)$, $H^1_0(\Omega)$, and $W^{1,1}_0(\Omega)$ Calculus and Frame Geometry

This module develops on `Space3 := ℝ × ℝ × ℝ` (`= ℝ × Plane`) the three-dimensional Euclidean frame
geometry, integration-by-parts calculus, and nonlinear fractional-power Sobolev closure required for
our unconditional and Payne–Pólya–Weinberger three-dimensional Dirichlet eigenvalue ratio bounds:

* `euclidDot3`, `euclidCross3`, `IsOrthonormalTriple`, 3D Parseval identity, and constructive
  existence of both **transverse orthonormal triples** (`eY1, eY2 ⊥ v`) and **QR-flag orthonormal
  triples** (`eZ ⊥ vZ2, vZ3`, `eY ⊥ eZ, vY2`),
* 3D Fubini + 1D Fundamental Theorem of Calculus proving `∫ p : Space3, fderiv ℝ φ p v = 0` for
  every $C^1_c(\Omega)$ test function `φ` and direction `v : Space3`,
* Agreement of `spatialLaplacian` with Mathlib's `Laplacian.laplacian` on
  `EuclideanSpace ℝ (Fin 3)` and Green's first identity `∫ ∇u · ∇φ = ∫ (-Δu) φ`,
* Concrete Sobolev closures `MemW11Zero3 Ω F dF` ($W^{1,1}_0(\Omega)$) and
  `MemH1Zero3 Ω u du` ($H^1_0(\Omega)$) with weak integration-by-parts identities, closure under
  vector space operations, affine coordinate multiplication on bounded domains, products into
  $W^{1,1}_0(\Omega)$, fractional powers `u ^ s` ($s > 1$) for nonnegative bounded `u`, and an
  explicit positive non-vacuity witness on the open unit cube `(0, 1)³`.
-/

set_option autoImplicit false

open scoped Topology BigOperators ENNReal
open Filter MeasureTheory Set
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

noncomputable section

/-- Three-dimensional Euclidean space `ℝ × ℝ × ℝ` (`= ℝ × Plane`) with Lebesgue measure `volume`. -/
abbrev Space3 : Type := ℝ × ℝ × ℝ

/-- Zero vector in `Space3`. -/
abbrev zero3 : Space3 := (0, 0, 0)

/-- Coordinate accessor `0, 1, 2` on `Space3`. -/
def coord3 (a : Fin 3) (v : Space3) : ℝ :=
  match a.val with
  | 0 => v.1
  | 1 => v.2.1
  | _ => v.2.2

@[simp] lemma coord3_zero_idx (v : Space3) : coord3 ⟨0, by decide⟩ v = v.1 := rfl
@[simp] lemma coord3_one_idx (v : Space3) : coord3 ⟨1, by decide⟩ v = v.2.1 := rfl
@[simp] lemma coord3_two_idx (v : Space3) : coord3 ⟨2, by decide⟩ v = v.2.2 := rfl

private lemma integral3_add₂ {f g : Space3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ p : Space3, (f p + g p)) = (∫ p : Space3, f p) + (∫ p : Space3, g p) :=
  integral_add hf hg

private lemma integral3_add₃ {f g h : Space3 → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ p : Space3, ((f p + g p) + h p)) =
      ((∫ p : Space3, f p) + (∫ p : Space3, g p)) + (∫ p : Space3, h p) := by
  have hfg : Integrable (fun p => f p + g p) := hf.add hg
  rw [integral3_add₂ hfg hh, integral3_add₂ hf hg]

/-- Standard basis vector `e_a` (`a : Fin 3`) in `Space3`. -/
def unitAxis3 (a : Fin 3) : Space3 :=
  match a.val with
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | _ => (0, 0, 1)

/-- Construct a `Space3` vector from its `Fin 3` coordinates. -/
def ofCoord3 (f : Fin 3 → ℝ) : Space3 :=
  (f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩)

@[simp]
lemma coord3_ofCoord3 (f : Fin 3 → ℝ) (a : Fin 3) :
    coord3 a (ofCoord3 f) = f a := by
  fin_cases a <;> rfl

@[simp]
lemma ofCoord3_coord3 (v : Space3) :
    ofCoord3 (fun a => coord3 a v) = v := by
  rcases v with ⟨x, y, z⟩; rfl

@[simp]
lemma coord3_zero (a : Fin 3) : coord3 a zero3 = 0 := by
  fin_cases a <;> rfl

/-- Standard Euclidean inner product on `Space3`. -/
def euclidDot3 (u v : Space3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Standard 3D cross product `u × v` on `Space3`. -/
def euclidCross3 (u v : Space3) : Space3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Scalar multiplication on `Space3`. -/
def smul3 (c : ℝ) (v : Space3) : Space3 :=
  (c * v.1, c * v.2.1, c * v.2.2)

/-- Vector addition on `Space3`. -/
def add3 (u v : Space3) : Space3 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

/-- Vector subtraction on `Space3`. -/
def sub3 (u v : Space3) : Space3 :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

/-- Vector negation on `Space3`. -/
def neg3 (v : Space3) : Space3 :=
  (-v.1, -v.2.1, -v.2.2)

@[simp]
lemma coord3_smul3 (a : Fin 3) (c : ℝ) (v : Space3) :
    coord3 a (smul3 c v) = c * coord3 a v := by
  fin_cases a <;> rfl

@[simp]
lemma coord3_add3 (a : Fin 3) (u v : Space3) :
    coord3 a (add3 u v) = coord3 a u + coord3 a v := by
  fin_cases a <;> rfl

@[simp]
lemma coord3_sub3 (a : Fin 3) (u v : Space3) :
    coord3 a (sub3 u v) = coord3 a u - coord3 a v := by
  fin_cases a <;> rfl

@[simp]
lemma coord3_neg3 (a : Fin 3) (v : Space3) :
    coord3 a (neg3 v) = -coord3 a v := by
  fin_cases a <;> rfl

@[simp]
lemma euclidDot3_comm (u v : Space3) : euclidDot3 u v = euclidDot3 v u := by
  unfold euclidDot3; ring

@[simp]
lemma euclidDot3_zero_left (v : Space3) : euclidDot3 zero3 v = 0 := by
  simp [euclidDot3]

@[simp]
lemma euclidDot3_zero_right (u : Space3) : euclidDot3 u zero3 = 0 := by
  simp [euclidDot3]

lemma euclidDot3_eq_sum (u v : Space3) :
    euclidDot3 u v = ∑ a : Fin 3, coord3 a u * coord3 a v := by
  rw [Fin.sum_univ_three]
  rfl

lemma euclidDot3_self_nonneg (v : Space3) : 0 ≤ euclidDot3 v v := by
  unfold euclidDot3
  nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]

lemma euclidDot3_self_eq_zero {v : Space3} (h : euclidDot3 v v = 0) : v = zero3 := by
  rcases v with ⟨x, y, z⟩
  unfold euclidDot3 at h
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  subst hx hy hz; rfl

lemma euclidCross3_orth_left (u v : Space3) : euclidDot3 (euclidCross3 u v) u = 0 := by
  unfold euclidDot3 euclidCross3; ring

lemma euclidCross3_orth_right (u v : Space3) : euclidDot3 (euclidCross3 u v) v = 0 := by
  unfold euclidDot3 euclidCross3; ring

/-- Lagrange's 3D cross-product identity `|u × v|² = |u|² |v|² - ⟨u, v⟩²`. -/
lemma euclidCross3_dot_self (u v : Space3) :
    euclidDot3 (euclidCross3 u v) (euclidCross3 u v) =
      euclidDot3 u u * euclidDot3 v v - (euclidDot3 u v) ^ 2 := by
  unfold euclidDot3 euclidCross3; ring

/-- Binet–Cauchy 3D bilinear identity underlying 3D Parseval. -/
lemma binet_cauchy_3d (eX eY g₁ g₂ : Space3) :
    euclidDot3 eX g₁ * euclidDot3 eX g₂ * euclidDot3 eY eY +
      euclidDot3 eY g₁ * euclidDot3 eY g₂ * euclidDot3 eX eX -
      euclidDot3 eX eY * (euclidDot3 eX g₁ * euclidDot3 eY g₂ +
        euclidDot3 eY g₁ * euclidDot3 eX g₂) +
      euclidDot3 (euclidCross3 eX eY) g₁ * euclidDot3 (euclidCross3 eX eY) g₂ =
    (euclidDot3 eX eX * euclidDot3 eY eY - (euclidDot3 eX eY) ^ 2) * euclidDot3 g₁ g₂ := by
  unfold euclidDot3 euclidCross3; ring

/-! ### Orthonormal triples, 3D Parseval identity, and adapted 3D frame constructors -/

/-- Orthonormal triple `(eX, eY, eZ)` in `ℝ³`. -/
def IsOrthonormalTriple (eX eY eZ : Space3) : Prop :=
  euclidDot3 eX eX = 1 ∧ euclidDot3 eY eY = 1 ∧ euclidDot3 eZ eZ = 1 ∧
  euclidDot3 eX eY = 0 ∧ euclidDot3 eX eZ = 0 ∧ euclidDot3 eY eZ = 0

lemma isOrthonormalTriple_std :
    IsOrthonormalTriple (1, 0, 0) (0, 1, 0) (0, 0, 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [euclidDot3]

lemma IsOrthonormalTriple.neg_first {eX eY eZ : Space3} (h : IsOrthonormalTriple eX eY eZ) :
    IsOrthonormalTriple (neg3 eX) eY eZ := by
  rcases h with ⟨h1, h2, h3, h12, h13, h23⟩
  refine ⟨?_, h2, h3, ?_, ?_, h23⟩ <;>
    (unfold euclidDot3 neg3 at *; linarith [show (-eX.1) * (-eX.1) = eX.1 * eX.1 by ring,
      show (-eX.2.1) * (-eX.2.1) = eX.2.1 * eX.2.1 by ring,
      show (-eX.2.2) * (-eX.2.2) = eX.2.2 * eX.2.2 by ring])

/-- 3D Parseval identity for any orthonormal triple `(eX, eY, eZ)` in `ℝ³`. -/
theorem IsOrthonormalTriple.parseval {eX eY eZ : Space3}
    (horth : IsOrthonormalTriple eX eY eZ) (g₁ g₂ : Space3) :
    euclidDot3 eX g₁ * euclidDot3 eX g₂ +
      euclidDot3 eY g₁ * euclidDot3 eY g₂ +
      euclidDot3 eZ g₁ * euclidDot3 eZ g₂ =
      euclidDot3 g₁ g₂ := by
  rcases horth with ⟨hXX, hYY, hZZ, hXY, hXZ, hYZ⟩
  set w : Space3 := euclidCross3 eX eY
  have hww : euclidDot3 w w = 1 := by
    dsimp only [w]; rw [euclidCross3_dot_self, hXX, hYY, hXY]; ring
  have hwZ_sq : (euclidDot3 w eZ) ^ 2 = 1 := by
    have hbc := binet_cauchy_3d eX eY eZ eZ
    rw [hXX, hYY, hZZ, hXY, hXZ, hYZ] at hbc
    dsimp only [w]; nlinarith
  set s : ℝ := euclidDot3 w eZ
  have hdiff_zero : euclidDot3 (sub3 w (smul3 s eZ)) (sub3 w (smul3 s eZ)) = 0 := by
    have hexp :
        euclidDot3 (sub3 w (smul3 s eZ)) (sub3 w (smul3 s eZ)) =
          euclidDot3 w w - 2 * s * euclidDot3 w eZ + s ^ 2 * euclidDot3 eZ eZ := by
      unfold euclidDot3 sub3 smul3; ring
    rw [hexp, hww, hZZ]
    dsimp only [s]; nlinarith [hwZ_sq]
  have hw_eq : w = smul3 s eZ := by
    have hz := euclidDot3_self_eq_zero hdiff_zero
    rcases w with ⟨wx, wy, wz⟩
    rcases eZ with ⟨zx, zy, zz⟩
    unfold sub3 smul3 zero3 at hz
    simp only [Prod.mk.injEq] at hz
    unfold smul3
    ext <;> dsimp only <;> linarith
  have hprod : euclidDot3 w g₁ * euclidDot3 w g₂ = euclidDot3 eZ g₁ * euclidDot3 eZ g₂ := by
    have h1 : euclidDot3 (smul3 s eZ) g₁ = s * euclidDot3 eZ g₁ := by
      unfold euclidDot3 smul3; ring
    have h2 : euclidDot3 (smul3 s eZ) g₂ = s * euclidDot3 eZ g₂ := by
      unfold euclidDot3 smul3; ring
    rw [hw_eq, h1, h2]
    have : (s * euclidDot3 eZ g₁) * (s * euclidDot3 eZ g₂) =
        s ^ 2 * (euclidDot3 eZ g₁ * euclidDot3 eZ g₂) := by ring
    rw [this, hwZ_sq, one_mul]
  have hbc := binet_cauchy_3d eX eY g₁ g₂
  rw [hXX, hYY, hXY] at hbc
  change _ + _ - _ + euclidDot3 w g₁ * euclidDot3 w g₂ = _ at hbc
  rw [hprod] at hbc
  linarith

/-- Every vector `v ∈ ℝ³` admits a unit vector `e ∈ ℝ³` orthogonal to `v`. -/
theorem exists_unit_perp3 (v : Space3) :
    ∃ e : Space3, euclidDot3 e e = 1 ∧ euclidDot3 e v = 0 := by
  by_cases h12 : v.1 ^ 2 + v.2.1 ^ 2 = 0
  · have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
    have hv2 : v.2.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
    refine ⟨(1, 0, 0), by norm_num [euclidDot3], ?_⟩
    simp [euclidDot3, hv1]
  · have hpos : 0 < v.1 ^ 2 + v.2.1 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h12)
    set r : ℝ := Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨(-v.2.1 / r, v.1 / r, 0), ?_, ?_⟩
    · unfold euclidDot3
      field_simp [hr_pos.ne']
      linarith
    · unfold euclidDot3
      field_simp [hr_pos.ne']
      ring

/-- Every pair of vectors `v, w ∈ ℝ³` admits a common orthogonal unit vector `e ∈ ℝ³`. -/
theorem exists_unit_perp_two3 (v w : Space3) :
    ∃ e : Space3, euclidDot3 e e = 1 ∧ euclidDot3 e v = 0 ∧ euclidDot3 e w = 0 := by
  set c : Space3 := euclidCross3 v w
  by_cases hc : euclidDot3 c c = 0
  · by_cases hv : euclidDot3 v v = 0
    · have hv0 : v = zero3 := euclidDot3_self_eq_zero hv
      obtain ⟨e, he1, hew⟩ := exists_unit_perp3 w
      exact ⟨e, he1, by rw [hv0, euclidDot3_zero_right], hew⟩
    · have hv_pos : 0 < euclidDot3 v v :=
        lt_of_le_of_ne (euclidDot3_self_nonneg v) (Ne.symm hv)
      obtain ⟨e, he1, hev⟩ := exists_unit_perp3 v
      refine ⟨e, he1, hev, ?_⟩
      have hlag : euclidDot3 v v * euclidDot3 w w - (euclidDot3 v w) ^ 2 = 0 := by
        rw [← euclidCross3_dot_self]; exact hc
      set α : ℝ := euclidDot3 v w / euclidDot3 v v
      have hdiff : euclidDot3 (sub3 w (smul3 α v)) (sub3 w (smul3 α v)) = 0 := by
        have hexp :
            euclidDot3 (sub3 w (smul3 α v)) (sub3 w (smul3 α v)) =
              euclidDot3 w w - 2 * α * euclidDot3 v w + α ^ 2 * euclidDot3 v v := by
          unfold euclidDot3 sub3 smul3; ring
        rw [hexp]
        dsimp only [α]
        field_simp [hv_pos.ne']
        linarith
      have hsub0 : sub3 w (smul3 α v) = zero3 := euclidDot3_self_eq_zero hdiff
      have hlin : euclidDot3 e (sub3 w (smul3 α v)) = euclidDot3 e w - α * euclidDot3 e v := by
        unfold euclidDot3 sub3 smul3; ring
      rw [hsub0, euclidDot3_zero_right, hev, mul_zero, sub_zero] at hlin
      exact hlin.symm
  · have hc_pos : 0 < euclidDot3 c c :=
      lt_of_le_of_ne (euclidDot3_self_nonneg c) (Ne.symm hc)
    set r : ℝ := Real.sqrt (euclidDot3 c c)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hc_pos
    have hr_sq : r ^ 2 = euclidDot3 c c := Real.sq_sqrt hc_pos.le
    refine ⟨smul3 (1 / r) c, ?_, ?_, ?_⟩
    · have h1 : euclidDot3 (smul3 (1 / r) c) (smul3 (1 / r) c) = (1 / r) ^ 2 * euclidDot3 c c := by
        unfold euclidDot3 smul3; ring
      rw [h1, ← hr_sq]; field_simp [hr_pos.ne']
    · have h1 : euclidDot3 (smul3 (1 / r) c) v = (1 / r) * euclidDot3 c v := by
        unfold euclidDot3 smul3; ring
      rw [h1, euclidCross3_orth_left, mul_zero]
    · have h1 : euclidDot3 (smul3 (1 / r) c) w = (1 / r) * euclidDot3 c w := by
        unfold euclidDot3 smul3; ring
      rw [h1, euclidCross3_orth_right, mul_zero]

/-- Transverse 3D frame constructor: given `v ∈ ℝ³`, constructs an orthonormal triple
`(eX, eY1, eY2)` with both transverse axes `eY1, eY2` orthogonal to `v`. -/
theorem exists_transverse_orthonormal_triple3 (v : Space3) :
    ∃ eX eY1 eY2 : Space3,
      IsOrthonormalTriple eX eY1 eY2 ∧ euclidDot3 eY1 v = 0 ∧ euclidDot3 eY2 v = 0 := by
  obtain ⟨eY1, h1, h1v⟩ := exists_unit_perp3 v
  obtain ⟨eY2, h2, h21, h2v⟩ := exists_unit_perp_two3 eY1 v
  set eX : Space3 := euclidCross3 eY1 eY2
  have h12 : euclidDot3 eY1 eY2 = 0 := by rwa [euclidDot3_comm]
  have hX : euclidDot3 eX eX = 1 := by
    dsimp only [eX]; rw [euclidCross3_dot_self, h1, h2, h12]; ring
  exact ⟨eX, eY1, eY2,
    ⟨hX, h1, h2, euclidCross3_orth_left _ _, euclidCross3_orth_right _ _, h12⟩, h1v, h2v⟩

/-- QR-flag 3D frame constructor: given `vZ2, vZ3, vY2 ∈ ℝ³`, constructs an orthonormal triple
`(eX, eY, eZ)` with `eZ ⊥ vZ2, vZ3` and `eY ⊥ vY2`. -/
theorem exists_qr_flag_orthonormal_triple3 (vZ2 vZ3 vY2 : Space3) :
    ∃ eX eY eZ : Space3,
      IsOrthonormalTriple eX eY eZ ∧
      euclidDot3 eZ vZ2 = 0 ∧ euclidDot3 eZ vZ3 = 0 ∧ euclidDot3 eY vY2 = 0 := by
  obtain ⟨eZ, hZ, hZ2, hZ3⟩ := exists_unit_perp_two3 vZ2 vZ3
  obtain ⟨eY, hY, hYZ, hY2⟩ := exists_unit_perp_two3 eZ vY2
  set eX : Space3 := euclidCross3 eY eZ
  have hX : euclidDot3 eX eX = 1 := by
    dsimp only [eX]; rw [euclidCross3_dot_self, hY, hZ, hYZ]; ring
  exact ⟨eX, eY, eZ,
    ⟨hX, hY, hZ, euclidCross3_orth_left _ _, euclidCross3_orth_right _ _, hYZ⟩,
    hZ2, hZ3, hY2⟩

/-! ### Gradient, test functions $C^1_c(\Omega)$, 3D integration by parts, and Mathlib `Laplacian` -/

/-- Gradient of `φ : Space3 → ℝ` via Fréchet partial derivatives along `(1,0,0), (0,1,0), (0,0,1)`. -/
def spaceGrad (φ : Space3 → ℝ) (p : Space3) : Space3 :=
  (fderiv ℝ φ p (1, 0, 0), fderiv ℝ φ p (0, 1, 0), fderiv ℝ φ p (0, 0, 1))

lemma coord3_spaceGrad (φ : Space3 → ℝ) (p : Space3) (a : Fin 3) :
    coord3 a (spaceGrad φ p) = fderiv ℝ φ p (unitAxis3 a) := by
  fin_cases a <;> rfl

lemma fderiv_eq_euclidDot3_spaceGrad (φ : Space3 → ℝ) (p v : Space3) :
    fderiv ℝ φ p v = euclidDot3 v (spaceGrad φ p) := by
  have hv :
      v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    rcases v with ⟨vx, vy, vz⟩
    ext <;> simp
  conv_lhs => rw [hv]
  rw [(fderiv ℝ φ p).map_add, (fderiv ℝ φ p).map_add,
    (fderiv ℝ φ p).map_smul, (fderiv ℝ φ p).map_smul, (fderiv ℝ φ p).map_smul]
  simp [spaceGrad, euclidDot3, smul_eq_mul]

/-- Membership in $C^1_c(\Omega)$ for `Ω ⊆ ℝ³`. -/
def IsTestFunction3 (Ω : Set Space3) (φ : Space3 → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

lemma IsTestFunction3.zero_outside {Ω : Set Space3} {φ : Space3 → ℝ} (hφ : IsTestFunction3 Ω φ)
    {p : Space3} (hp : p ∉ Ω) :
    φ p = 0 ∧ spaceGrad φ p = zero3 := by
  have hp_ts : p ∉ tsupport φ := fun h => hp (hφ.2.2 h)
  have hval : φ p = 0 := image_eq_zero_of_notMem_tsupport hp_ts
  have hev : φ =ᶠ[𝓝 p] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp_ts] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  have hfd : fderiv ℝ φ p = 0 := by rw [hev.fderiv_eq]; simp
  exact ⟨hval, by simp [spaceGrad, zero3, hfd]⟩

lemma IsTestFunction3.hasCompactSupport_fderiv {Ω : Set Space3} {φ : Space3 → ℝ}
    (hφ : IsTestFunction3 Ω φ) (v : Space3) :
    HasCompactSupport (fun p => fderiv ℝ φ p v) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ.2.1 (fun p hp => ?_)
  rw [Function.mem_support] at hp
  by_contra hnot
  have hev : φ =ᶠ[𝓝 p] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  have hfd : fderiv ℝ φ p = 0 := by rw [hev.fderiv_eq]; simp
  exact hp (by simp [hfd])

lemma IsTestFunction3.continuous_fderiv_apply {Ω : Set Space3} {φ : Space3 → ℝ}
    (hφ : IsTestFunction3 Ω φ) (v : Space3) :
    Continuous (fun p => fderiv ℝ φ p v) :=
  (hφ.1.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma IsTestFunction3.integrable {Ω : Set Space3} {φ : Space3 → ℝ} (hφ : IsTestFunction3 Ω φ) :
    Integrable φ :=
  hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1

lemma IsTestFunction3.integrable_fderiv {Ω : Set Space3} {φ : Space3 → ℝ}
    (hφ : IsTestFunction3 Ω φ) (v : Space3) :
    Integrable (fun p => fderiv ℝ φ p v) :=
  (hφ.continuous_fderiv_apply v).integrable_of_hasCompactSupport (hφ.hasCompactSupport_fderiv v)

lemma IsTestFunction3.integrable_sq {Ω : Set Space3} {φ : Space3 → ℝ} (hφ : IsTestFunction3 Ω φ) :
    Integrable (fun p => (φ p) ^ 2) := by
  refine (hφ.1.continuous.pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact hφ.2.1 (fun p hp => subset_tsupport φ ?_)
  rw [Function.mem_support] at hp ⊢
  exact fun h0 => hp (by simp [h0])

lemma IsTestFunction3.integrable_fderiv_sq {Ω : Set Space3} {φ : Space3 → ℝ}
    (hφ : IsTestFunction3 Ω φ) (v : Space3) :
    Integrable (fun p => (fderiv ℝ φ p v) ^ 2) := by
  refine ((hφ.continuous_fderiv_apply v).pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (hφ.hasCompactSupport_fderiv v)
    (fun p hp => subset_tsupport _ ?_)
  rw [Function.mem_support] at hp ⊢
  exact fun h0 => hp (by simp [h0])

/-- 3D Fubini + 1D/2D Fundamental Theorem of Calculus on `Space3 = ℝ × Plane`:
for every $C^1_c(\Omega)$ test function `φ` and direction `v ∈ ℝ³`,
`∫ p : Space3, fderiv ℝ φ p v = 0`. -/
theorem IsTestFunction3.integral_fderiv_eq_zero {Ω : Set Space3} {φ : Space3 → ℝ}
    (hφ : IsTestFunction3 Ω φ) (v : Space3) :
    ∫ p : Space3, fderiv ℝ φ p v = 0 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (zero3 : Space3) |>.mp hφ.2.1.isBounded
  have hsub_fd (w : Space3) : tsupport (fun p => fderiv ℝ φ p w) ⊆ Metric.closedBall zero3 R := by
    refine (closure_minimal (fun p hp => ?_) (isClosed_tsupport φ)).trans hR
    rw [Function.mem_support] at hp
    by_contra hnot
    have hev : φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hfd : fderiv ℝ φ p = 0 := by rw [hev.fderiv_eq]; simp
    exact hp (by simp [hfd])
  have hx0 : ∫ p : Space3, fderiv ℝ φ p (1, 0, 0) = 0 := by
    change (∫ p : ℝ × Plane, fderiv ℝ φ p (1, 0, 0) ∂(volume.prod volume)) = 0
    rw [MeasureTheory.integral_prod_symm _ (hφ.integrable_fderiv (1, 0, 0))]
    have slice_cs {ψ : Space3 → ℝ} (hsub : tsupport ψ ⊆ Metric.closedBall zero3 R) (q : Plane) :
        HasCompactSupport (fun x : ℝ => ψ (x, q)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        (fun x hx => ?_)
      have hmem : (x, q) ∈ Metric.closedBall (zero3 : Space3) R :=
        hsub (subset_tsupport ψ (by simpa [Function.mem_support] using hx))
      rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs] at hmem
      exact abs_le.mp ((le_max_left _ _).trans hmem)
    have slice_zero (q : Plane) : ∫ x : ℝ, fderiv ℝ φ (x, q) (1, 0, 0) = 0 := by
      have hcont_g : Continuous (fun x : ℝ => φ (x, q)) :=
        hφ.1.continuous.comp (Continuous.prodMk_left q)
      have hcont_dg : Continuous (fun x : ℝ => fderiv ℝ φ (x, q) (1, 0, 0)) :=
        (hφ.continuous_fderiv_apply (1, 0, 0)).comp (Continuous.prodMk_left q)
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => φ (t, q)) (fderiv ℝ φ (x, q) (1, 0, 0)) x := by
        intro x
        have hfd : HasFDerivAt φ (fderiv ℝ φ (x, q)) (x, q) :=
          (hφ.1.differentiable one_ne_zero (x, q)).hasFDerivAt
        have hmk : HasDerivAt (fun t : ℝ => (t, q)) (1, (0 : Plane)) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x q)
        exact hfd.comp_hasDerivAt x hmk
      exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv
        (hcont_dg.integrable_of_hasCompactSupport (slice_cs hR q |> fun _ => slice_cs (hsub_fd (1, 0, 0)) q))
        (hcont_g.integrable_of_hasCompactSupport (slice_cs hR q))
    simp [slice_zero]
  have hyz (w : Plane) : ∫ p : Space3, fderiv ℝ φ p (0, w) = 0 := by
    change (∫ p : ℝ × Plane, fderiv ℝ φ p (0, w) ∂(volume.prod volume)) = 0
    rw [MeasureTheory.integral_prod _ (hφ.integrable_fderiv (0, w))]
    have slice_zero (x : ℝ) : ∫ q : Plane, fderiv ℝ φ (x, q) (0, w) = 0 := by
      let ψ : Plane → ℝ := fun q => φ (x, q)
      have hψ_c1 : ContDiff ℝ 1 ψ := hφ.1.comp (contDiff_const.prodMk contDiff_id)
      have hψ_cs : HasCompactSupport ψ := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R)))
          (fun q hq => ?_)
        have hmem : (x, q) ∈ Metric.closedBall (zero3 : Space3) R :=
          hR (subset_tsupport φ (by simpa [ψ, Function.mem_support] using hq))
        simp only [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs,
          zero3] at hmem
        have hq_le : max |q.1| |q.2| ≤ R := (le_max_right |x| _).trans hmem
        exact ⟨abs_le.mp ((le_max_left _ _).trans hq_le),
          abs_le.mp ((le_max_right _ _).trans hq_le)⟩
      have hψ_test : IsTestFunction (univ : Set Plane) ψ := ⟨hψ_c1, hψ_cs, subset_univ _⟩
      have hfd_eq (q : Plane) : fderiv ℝ φ (x, q) (0, w) = fderiv ℝ ψ q w := by
        have hfd_φ : HasFDerivAt φ (fderiv ℝ φ (x, q)) (x, q) :=
          (hφ.1.differentiable one_ne_zero (x, q)).hasFDerivAt
        have hfd_mk : HasFDerivAt (fun r : Plane => (x, r))
            ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) q :=
          (hasFDerivAt_const x q).prodMk (hasFDerivAt_id q)
        have hcomp : HasFDerivAt ψ
            ((fderiv ℝ φ (x, q)).comp
              ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))) q :=
          hfd_φ.comp q hfd_mk
        rw [hcomp.fderiv]
        rfl
      simp_rw [hfd_eq]
      exact hψ_test.integral_fderiv_eq_zero w
    simp [slice_zero]
  have hy0 : ∫ p : Space3, fderiv ℝ φ p (0, 1, 0) = 0 := hyz (1, 0)
  have hz0 : ∫ p : Space3, fderiv ℝ φ p (0, 0, 1) = 0 := hyz (0, 1)
  have hdecomp :
      (fun p : Space3 => fderiv ℝ φ p v) =
        fun p : Space3 =>
          (v.1 * fderiv ℝ φ p (1, 0, 0) + v.2.1 * fderiv ℝ φ p (0, 1, 0)) +
            v.2.2 * fderiv ℝ φ p (0, 0, 1) := by
    ext p
    rw [fderiv_eq_euclidDot3_spaceGrad]
    rfl
  have hi1 := (hφ.integrable_fderiv (1, 0, 0)).const_mul v.1
  have hi2 := (hφ.integrable_fderiv (0, 1, 0)).const_mul v.2.1
  have hi3 := (hφ.integrable_fderiv (0, 0, 1)).const_mul v.2.2
  rw [hdecomp, integral3_add₃ hi1 hi2 hi3,
    integral_const_mul, integral_const_mul, integral_const_mul, hx0, hy0, hz0]
  ring

/-- Three-dimensional Laplacian `∂_x² u + ∂_y² u + ∂_z² u` on `Space3`. -/
def spatialLaplacian (u : Space3 → ℝ) (p : Space3) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ u q (1, 0, 0)) p (1, 0, 0) +
    fderiv ℝ (fun q => fderiv ℝ u q (0, 1, 0)) p (0, 1, 0) +
    fderiv ℝ (fun q => fderiv ℝ u q (0, 0, 1)) p (0, 0, 1)

/-- Canonical continuous linear equivalence `Space3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
def space3EuclideanEquiv : Space3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun p => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1, p.2.1, p.2.2]
    invFun := fun v => (v 0, v 1, v 2)
    map_add' := fun p q => by
      ext i; fin_cases i <;> rfl
    map_smul' := fun c p => by
      ext i; fin_cases i <;> rfl
    left_inv := fun ⟨x, y, z⟩ => rfl
    right_inv := fun v => by
      ext i; fin_cases i <;> rfl
    continuous_toFun := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => ?_))
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
    continuous_invFun :=
      (PiLp.continuous_ofLp 2 _ |> fun hc =>
        ((continuous_apply 0).comp hc).prodMk
          (((continuous_apply 1).comp hc).prodMk ((continuous_apply 2).comp hc))) }

/-- Agreement of `spatialLaplacian` with Mathlib's `Laplacian.laplacian` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem spatialLaplacian_eq_mathlib_laplacian {u : Space3 → ℝ} (hu : ContDiff ℝ 2 u)
    (p : Space3) :
    spatialLaplacian u p =
      (Laplacian.laplacian (u ∘ space3EuclideanEquiv.symm)) (space3EuclideanEquiv p) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space3 := space3EuclideanEquiv.symm.toContinuousLinearMap
  have hLp : L (space3EuclideanEquiv p) = p := space3EuclideanEquiv.symm_apply_apply p
  have hL_apply (v : EuclideanSpace ℝ (Fin 3)) : L v = (v.ofLp 0, v.ofLp 1, v.ofLp 2) := rfl
  have hstd0 : L ((EuclideanSpace.basisFun (Fin 3) ℝ) 0) = (1, 0, 0) := by
    rw [hL_apply]; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hstd1 : L ((EuclideanSpace.basisFun (Fin 3) ℝ) 1) = (0, 1, 0) := by
    rw [hL_apply]; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hstd2 : L ((EuclideanSpace.basisFun (Fin 3) ℝ) 2) = (0, 0, 1) := by
    rw [hL_apply]; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hlap :=
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (u ∘ space3EuclideanEquiv.symm) (EuclideanSpace.basisFun (Fin 3) ℝ)) (space3EuclideanEquiv p)
  rw [hlap, Fin.sum_univ_three]
  have h2 : ContDiff ℝ 2 (u ∘ L) := hu.comp L.contDiff
  have hu_fd : ContDiff ℝ 1 (fderiv ℝ u) := by
    have h2eq : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    exact hu.fderiv_right (m := 1) (by simp [h2eq])
  have h2_fd : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) := by
    have h2eq : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    exact h2.fderiv_right (m := 1) (by simp [h2eq])
  have hdir (e : EuclideanSpace ℝ (Fin 3)) :
      iteratedFDeriv ℝ 2 (u ∘ L) (space3EuclideanEquiv p) ![e, e] =
        fderiv ℝ (fun q : Space3 => fderiv ℝ u q (L e)) p (L e) := by
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    unfold bilinearIteratedFDerivTwo
    let ev : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
    have hdf : DifferentiableAt ℝ (fderiv ℝ (u ∘ L)) (space3EuclideanEquiv p) :=
      (h2_fd.differentiable one_ne_zero) (space3EuclideanEquiv p)
    have hcomp_ev :
        fderiv ℝ (fun x => fderiv ℝ (u ∘ L) x e) (space3EuclideanEquiv p) e =
          (fderiv ℝ (fderiv ℝ (u ∘ L)) (space3EuclideanEquiv p) e) e := by
      have hfun : (fun x => fderiv ℝ (u ∘ L) x e) = ev ∘ fderiv ℝ (u ∘ L) := rfl
      rw [hfun, fderiv_comp (space3EuclideanEquiv p) ev.differentiableAt hdf,
        ContinuousLinearMap.fderiv]
      rfl
    have hfun2 :
        (fun x => fderiv ℝ (u ∘ L) x e) = (fun q : Space3 => fderiv ℝ u q (L e)) ∘ L := by
      ext x
      have hdu : DifferentiableAt ℝ u (L x) := (hu.differentiable (by norm_num)) (L x)
      change (fderiv ℝ (u ∘ L) x) e = (fderiv ℝ u (L x)) (L e)
      rw [fderiv_comp x hdu L.differentiableAt, ContinuousLinearMap.fderiv]
      rfl
    have hdu1 : DifferentiableAt ℝ (fun q : Space3 => fderiv ℝ u q (L e)) p := by
      let evS : (Space3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (L e)
      exact evS.differentiableAt.comp p ((hu_fd.differentiable one_ne_zero) p)
    have hcomp_L :
        fderiv ℝ (fun x => fderiv ℝ (u ∘ L) x e) (space3EuclideanEquiv p) e =
          fderiv ℝ (fun q : Space3 => fderiv ℝ u q (L e)) p (L e) := by
      rw [hfun2, fderiv_comp (space3EuclideanEquiv p) (by simpa [hLp] using hdu1) L.differentiableAt,
        ContinuousLinearMap.fderiv]
      simp [hLp]
    calc
      ((fderiv ℝ (fderiv ℝ (u ∘ L)) (space3EuclideanEquiv p)).toLinearMap₁₂ e) e
          = (fderiv ℝ (fderiv ℝ (u ∘ L)) (space3EuclideanEquiv p) e) e := rfl
      _ = fderiv ℝ (fun x => fderiv ℝ (u ∘ L) x e) (space3EuclideanEquiv p) e := hcomp_ev.symm
      _ = fderiv ℝ (fun q : Space3 => fderiv ℝ u q (L e)) p (L e) := hcomp_L
  change spatialLaplacian u p =
    iteratedFDeriv ℝ 2 (u ∘ L) (space3EuclideanEquiv p)
      ![(EuclideanSpace.basisFun (Fin 3) ℝ) 0, (EuclideanSpace.basisFun (Fin 3) ℝ) 0] +
    iteratedFDeriv ℝ 2 (u ∘ L) (space3EuclideanEquiv p)
      ![(EuclideanSpace.basisFun (Fin 3) ℝ) 1, (EuclideanSpace.basisFun (Fin 3) ℝ) 1] +
    iteratedFDeriv ℝ 2 (u ∘ L) (space3EuclideanEquiv p)
      ![(EuclideanSpace.basisFun (Fin 3) ℝ) 2, (EuclideanSpace.basisFun (Fin 3) ℝ) 2]
  rw [hdir, hdir, hdir, hstd0, hstd1, hstd2]
  rfl

/-- Green's first identity on `ℝ³`: for `u ∈ C²(ℝ³)` and `φ ∈ C¹_c(Ω)`,
`∫ ∇u · ∇φ = ∫ (-Δu) φ`. -/
theorem greens_first_identity_testFunction3 {Ω : Set Space3} {u φ : Space3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hφ : IsTestFunction3 Ω φ) :
    ∫ p : Space3, euclidDot3 (spaceGrad u p) (spaceGrad φ p) =
      ∫ p : Space3, (-spatialLaplacian u p) * φ p := by
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ u) := by
    have h2 : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    exact hu.fderiv_right (m := 1) (by simp [h2])
  have axis_ibp (v : Space3) :
      (∫ p : Space3, fderiv ℝ u p v * fderiv ℝ φ p v) +
        (∫ p : Space3, fderiv ℝ (fun q => fderiv ℝ u q v) p v * φ p) = 0 := by
    let g : Space3 → ℝ := fun q => fderiv ℝ u q v
    have hg : ContDiff ℝ 1 g := (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfd_c1
    have htest : IsTestFunction3 Ω (fun p => g p * φ p) :=
      ⟨hg.mul hφ.1, hφ.2.1.mul_left, tsupport_mul_subset_right.trans hφ.2.2⟩
    have hzero := htest.integral_fderiv_eq_zero v
    have hprod (p : Space3) :
        fderiv ℝ (fun q => g q * φ q) p v = g p * fderiv ℝ φ p v + fderiv ℝ g p v * φ p := by
      change fderiv ℝ (g * φ) p v = _
      rw [fderiv_mul (hg.differentiable one_ne_zero p) (hφ.1.differentiable one_ne_zero p)]
      simp [smul_eq_mul]; ring
    have hig : Integrable (fun p => g p * fderiv ℝ φ p v) :=
      (hg.continuous.mul (hφ.continuous_fderiv_apply v)).integrable_of_hasCompactSupport
        ((hφ.hasCompactSupport_fderiv v).mul_left)
    have hil : Integrable (fun p => fderiv ℝ g p v * φ p) :=
      (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hφ.1.continuous).integrable_of_hasCompactSupport (hφ.2.1.mul_left)
    simp_rw [hprod] at hzero
    rwa [integral_add hig hil] at hzero
  have hx := axis_ibp (1, 0, 0)
  have hy := axis_ibp (0, 1, 0)
  have hz := axis_ibp (0, 0, 1)
  have hig (v : Space3) : Integrable (fun p => fderiv ℝ u p v * fderiv ℝ φ p v) :=
    (((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfd_c1).continuous.mul
      (hφ.continuous_fderiv_apply v)).integrable_of_hasCompactSupport
      ((hφ.hasCompactSupport_fderiv v).mul_left)
  have hil (v : Space3) :
      Integrable (fun p => fderiv ℝ (fun q => fderiv ℝ u q v) p v * φ p) :=
    (((((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfd_c1).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).mul
      hφ.1.continuous).integrable_of_hasCompactSupport (hφ.2.1.mul_left)
  have hgrad_eq :
      (fun p : Space3 => euclidDot3 (spaceGrad u p) (spaceGrad φ p)) =
        fun p : Space3 =>
          (fderiv ℝ u p (1, 0, 0) * fderiv ℝ φ p (1, 0, 0) +
            fderiv ℝ u p (0, 1, 0) * fderiv ℝ φ p (0, 1, 0)) +
            fderiv ℝ u p (0, 0, 1) * fderiv ℝ φ p (0, 0, 1) := rfl
  have hlap_eq :
      (fun p : Space3 => (-spatialLaplacian u p) * φ p) =
        fun p : Space3 =>
          -((fderiv ℝ (fun q => fderiv ℝ u q (1, 0, 0)) p (1, 0, 0) * φ p +
             fderiv ℝ (fun q => fderiv ℝ u q (0, 1, 0)) p (0, 1, 0) * φ p) +
             fderiv ℝ (fun q => fderiv ℝ u q (0, 0, 1)) p (0, 0, 1) * φ p) := by
    ext p; unfold spatialLaplacian; ring
  rw [hgrad_eq, integral3_add₃ (hig (1, 0, 0)) (hig (0, 1, 0)) (hig (0, 0, 1)),
    hlap_eq, integral_neg,
    integral3_add₃ (hil (1, 0, 0)) (hil (0, 1, 0)) (hil (0, 0, 1))]
  linarith

/-! ### Elementary $L^2(\mathbb{R}^3)$ product integrability and Cauchy–Schwarz -/

lemma integrable3_mul_of_integrable_sq {f g : Space3 → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf : Integrable (fun p => (f p) ^ 2)) (hg : Integrable (fun p => (g p) ^ 2)) :
    Integrable (fun p => f p * g p) := by
  refine (hf.add hg).mono' (hfm.mul hgm) (ae_of_all _ (fun p => ?_))
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases abs_cases (f p * g p) with ⟨_, hpos⟩ | ⟨_, hneg⟩
  · nlinarith [sq_nonneg (f p - g p)]
  · nlinarith [sq_nonneg (f p + g p)]

lemma integrable3_abs_mul_of_integrable_sq {f g : Space3 → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf : Integrable (fun p => (f p) ^ 2)) (hg : Integrable (fun p => (g p) ^ 2)) :
    Integrable (fun p => |f p * g p|) :=
  (integrable3_mul_of_integrable_sq hfm hgm hf hg).abs

lemma sq_integral3_abs_mul_le {f g : Space3 → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf : Integrable (fun p => (f p) ^ 2)) (hg : Integrable (fun p => (g p) ^ 2)) :
    (∫ p : Space3, |f p * g p|) ^ 2 ≤ (∫ p : Space3, (f p) ^ 2) * (∫ p : Space3, (g p) ^ 2) := by
  have hfg := integrable3_abs_mul_of_integrable_sq hfm hgm hf hg
  have hquad (t : ℝ) :
      0 ≤ (∫ p : Space3, (f p) ^ 2) + 2 * t * (∫ p : Space3, |f p * g p|) +
        t ^ 2 * (∫ p : Space3, (g p) ^ 2) := by
    have hpt :
        (fun p : Space3 => (|f p| + t * |g p|) ^ 2) =
          fun p : Space3 => ((f p) ^ 2 + 2 * t * |f p * g p|) + t ^ 2 * (g p) ^ 2 := by
      ext p
      rw [abs_mul]
      nlinarith [sq_abs (f p), sq_abs (g p)]
    have hnn : 0 ≤ ∫ p : Space3, (|f p| + t * |g p|) ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hi12 : Integrable (fun p : Space3 => (f p) ^ 2 + 2 * t * |f p * g p|) :=
      hf.add (hfg.const_mul (2 * t))
    rw [hpt, integral_add hi12 (hg.const_mul (t ^ 2)),
      integral_add hf (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hnn
    linarith
  have hg_nn : 0 ≤ ∫ p : Space3, (g p) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
  · rw [← hg0, mul_zero]
    have hI_nn : 0 ≤ ∫ p : Space3, |f p * g p| := integral_nonneg (fun _ => abs_nonneg _)
    by_contra hlt
    push Not at hlt
    have hI_pos : 0 < ∫ p : Space3, |f p * g p| := by nlinarith
    set A : ℝ := ∫ p : Space3, (f p) ^ 2
    set B : ℝ := ∫ p : Space3, |f p * g p|
    have hbad := hquad (-(A + 1) / (2 * B))
    rw [← hg0] at hbad
    have hcalc : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hI_pos.ne']
    linarith
  · set B : ℝ := ∫ p : Space3, |f p * g p|
    set C : ℝ := ∫ p : Space3, (g p) ^ 2
    have hmul : 0 ≤ ((∫ p : Space3, (f p) ^ 2) + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C :=
      mul_nonneg (hquad (-B / C)) hg_pos.le
    have hident :
        ((∫ p : Space3, (f p) ^ 2) + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C =
          (∫ p : Space3, (f p) ^ 2) * C - B ^ 2 := by
      field_simp [hg_pos.ne']; ring
    linarith

lemma sq_integral3_mul_le {f g : Space3 → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf : Integrable (fun p => (f p) ^ 2)) (hg : Integrable (fun p => (g p) ^ 2)) :
    (∫ p : Space3, f p * g p) ^ 2 ≤ (∫ p : Space3, (f p) ^ 2) * (∫ p : Space3, (g p) ^ 2) := by
  have habs : |∫ p : Space3, f p * g p| ≤ ∫ p : Space3, |f p * g p| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p => f p * g p)
  have hsq : (∫ p : Space3, f p * g p) ^ 2 ≤ (∫ p : Space3, |f p * g p|) ^ 2 := by
    rw [← sq_abs (∫ p : Space3, f p * g p)]
    nlinarith [abs_nonneg (∫ p : Space3, f p * g p)]
  exact hsq.trans (sq_integral3_abs_mul_le hfm hgm hf hg)

/-! ### Concrete 3D Sobolev closures $W^{1,1}_0(\Omega)$ and $H^1_0(\Omega)$ -/

/-- Concrete $W^{1,1}_0(\Omega)$ membership on `Ω ⊆ ℝ³` as the $W^{1,1}(\mathbb{R}^3)$ norm closure
of $C^1_c(\Omega)$ test functions, carrying an explicit weak gradient `dF : Space3 → Space3`. -/
structure MemW11Zero3 (Ω : Set Space3) (F : Space3 → ℝ) (dF : Space3 → Space3) : Prop where
  integrable_val : Integrable F
  integrable_grad : ∀ a : Fin 3, Integrable (fun p => coord3 a (dF p))
  zero_outside : ∀ p, p ∉ Ω → F p = 0 ∧ dF p = zero3
  approx : ∃ ψ : ℕ → Space3 → ℝ,
    (∀ n, IsTestFunction3 Ω (ψ n)) ∧
    Tendsto (fun n => ∫ p : Space3, |ψ n p - F p|) atTop (𝓝 0) ∧
    (∀ a : Fin 3, Tendsto (fun n => ∫ p : Space3,
      |coord3 a (spaceGrad (ψ n) p) - coord3 a (dF p)|) atTop (𝓝 0))

/-- Concrete $H^1_0(\Omega)$ membership on `Ω ⊆ ℝ³` as the $H^1(\mathbb{R}^3)$ norm closure
of $C^1_c(\Omega)$ test functions, carrying an explicit weak gradient `du : Space3 → Space3`. -/
structure MemH1Zero3 (Ω : Set Space3) (u : Space3 → ℝ) (du : Space3 → Space3) : Prop where
  aestronglyMeasurable_val : AEStronglyMeasurable u volume
  aestronglyMeasurable_grad : ∀ a : Fin 3, AEStronglyMeasurable (fun p => coord3 a (du p)) volume
  integrable_sq : Integrable (fun p => (u p) ^ 2)
  integrable_grad_sq : ∀ a : Fin 3, Integrable (fun p => (coord3 a (du p)) ^ 2)
  zero_outside : ∀ p, p ∉ Ω → u p = 0 ∧ du p = zero3
  approx : ∃ φ : ℕ → Space3 → ℝ,
    (∀ n, IsTestFunction3 Ω (φ n)) ∧
    Tendsto (fun n => ∫ p : Space3, (φ n p - u p) ^ 2) atTop (𝓝 0) ∧
    (∀ a : Fin 3, Tendsto (fun n => ∫ p : Space3,
      (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) ^ 2) atTop (𝓝 0))

lemma MemW11Zero3.integrable_dirDeriv {Ω : Set Space3} {F : Space3 → ℝ} {dF : Space3 → Space3}
    (hF : MemW11Zero3 Ω F dF) (v : Space3) :
    Integrable (fun p => euclidDot3 v (dF p)) := by
  have h0 := (hF.integrable_grad ⟨0, by decide⟩).const_mul v.1
  have h1 := (hF.integrable_grad ⟨1, by decide⟩).const_mul v.2.1
  have h2 := (hF.integrable_grad ⟨2, by decide⟩).const_mul v.2.2
  exact ((h0.add h1).add h2).congr (ae_of_all _ (fun _ => rfl))

/-- First 3D integration-by-parts identity: `∫ ⟨v, ∇F⟩ = 0` for all `F ∈ W^{1,1}_0(Ω)`. -/
theorem MemW11Zero3.integral_dirDeriv_eq_zero {Ω : Set Space3} {F : Space3 → ℝ}
    {dF : Space3 → Space3} (hF : MemW11Zero3 Ω F dF) (v : Space3) :
    ∫ p : Space3, euclidDot3 v (dF p) = 0 := by
  rcases hF.approx with ⟨ψ, hψ, _, hg⟩
  let a0 : Fin 3 := ⟨0, by decide⟩
  let a1 : Fin 3 := ⟨1, by decide⟩
  let a2 : Fin 3 := ⟨2, by decide⟩
  have hlim :
      Tendsto (fun n => |(∫ p : Space3, euclidDot3 v (spaceGrad (ψ n) p)) -
        (∫ p : Space3, euclidDot3 v (dF p))|) atTop (𝓝 0) := by
    have hupper :
        Tendsto (fun n =>
          (|v.1| * (∫ p : Space3, |coord3 a0 (spaceGrad (ψ n) p) - coord3 a0 (dF p)|) +
           |v.2.1| * (∫ p : Space3, |coord3 a1 (spaceGrad (ψ n) p) - coord3 a1 (dF p)|)) +
           |v.2.2| * (∫ p : Space3, |coord3 a2 (spaceGrad (ψ n) p) - coord3 a2 (dF p)|))
          atTop (𝓝 0) := by
      simpa using (((hg a0).const_mul |v.1|).add ((hg a1).const_mul |v.2.1|)).add
        ((hg a2).const_mul |v.2.2|)
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hupper
    have hint_ψ : Integrable (fun p => euclidDot3 v (spaceGrad (ψ n) p)) := by
      simpa [fderiv_eq_euclidDot3_spaceGrad] using (hψ n).integrable_fderiv v
    rw [← integral_sub hint_ψ (hF.integrable_dirDeriv v)]
    have h1 :
        |∫ p : Space3, (euclidDot3 v (spaceGrad (ψ n) p) - euclidDot3 v (dF p))| ≤
          ∫ p : Space3, |euclidDot3 v (spaceGrad (ψ n) p) - euclidDot3 v (dF p)| := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm
          (fun p => euclidDot3 v (spaceGrad (ψ n) p) - euclidDot3 v (dF p))
    have hinta (a : Fin 3) :
        Integrable (fun p => |coord3 a (spaceGrad (ψ n) p) - coord3 a (dF p)|) := by
      have hpsi_a : Integrable (fun p => coord3 a (spaceGrad (ψ n) p)) := by
        simpa [coord3_spaceGrad] using (hψ n).integrable_fderiv (unitAxis3 a)
      exact (hpsi_a.sub (hF.integrable_grad a)).abs
    have hi0 := (hinta a0).const_mul |v.1|
    have hi1 := (hinta a1).const_mul |v.2.1|
    have hi2 := (hinta a2).const_mul |v.2.2|
    have h2 :
        ∫ p : Space3, |euclidDot3 v (spaceGrad (ψ n) p) - euclidDot3 v (dF p)| ≤
          ∫ p : Space3,
            ((|v.1| * |coord3 a0 (spaceGrad (ψ n) p) - coord3 a0 (dF p)| +
              |v.2.1| * |coord3 a1 (spaceGrad (ψ n) p) - coord3 a1 (dF p)|) +
              |v.2.2| * |coord3 a2 (spaceGrad (ψ n) p) - coord3 a2 (dF p)|) := by
      refine integral_mono (hint_ψ.sub (hF.integrable_dirDeriv v)).abs ((hi0.add hi1).add hi2)
        (fun p => ?_)
      simp only [a0, a1, a2, coord3_zero_idx, coord3_one_idx, coord3_two_idx]
      have heq :
          euclidDot3 v (spaceGrad (ψ n) p) - euclidDot3 v (dF p) =
            (v.1 * ((spaceGrad (ψ n) p).1 - (dF p).1) +
             v.2.1 * ((spaceGrad (ψ n) p).2.1 - (dF p).2.1)) +
             v.2.2 * ((spaceGrad (ψ n) p).2.2 - (dF p).2.2) := by
        unfold euclidDot3; ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul v.2.2]
      linarith [(abs_add_le (v.1 * ((spaceGrad (ψ n) p).1 - (dF p).1))
        (v.2.1 * ((spaceGrad (ψ n) p).2.1 - (dF p).2.1))).trans
        (by rw [abs_mul, abs_mul])]
    rw [integral3_add₃ hi0 hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul] at h2
    exact h1.trans h2
  have hzero_n (n : ℕ) : ∫ p : Space3, euclidDot3 v (spaceGrad (ψ n) p) = 0 := by
    simpa [fderiv_eq_euclidDot3_spaceGrad] using (hψ n).integral_fderiv_eq_zero v
  have hlim' : Tendsto (fun _ : ℕ => |∫ p : Space3, euclidDot3 v (dF p)|) atTop (𝓝 0) :=
    hlim.congr (fun n => by rw [hzero_n n, zero_sub, abs_neg])
  exact abs_eq_zero.mp (tendsto_nhds_unique hlim' tendsto_const_nhds).symm

private lemma affine3_contDiff (e : Space3) (c₀ : ℝ) :
    ContDiff ℝ 1 (fun p : Space3 => euclidDot3 e p - c₀) :=
  (((contDiff_fst.const_smul e.1).add
    ((contDiff_fst.comp contDiff_snd).const_smul e.2.1)).add
    ((contDiff_snd.comp contDiff_snd).const_smul e.2.2)).sub contDiff_const

private lemma affine3_fderiv (e : Space3) (c₀ : ℝ) (p v : Space3) :
    fderiv ℝ (fun q : Space3 => euclidDot3 e q - c₀) p v = euclidDot3 e v := by
  let L1 : Space3 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Plane
  let L2 : Space3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
  let L3 : Space3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
  have hd : HasFDerivAt (fun q : Space3 => euclidDot3 e q - c₀)
      (e.1 • L1 + e.2.1 • L2 + e.2.2 • L3) p := by
    simpa [euclidDot3, L1, L2, L3, smul_eq_mul] using
      (((L1.hasFDerivAt.const_mul e.1).add (L2.hasFDerivAt.const_mul e.2.1)).add
        (L3.hasFDerivAt.const_mul e.2.2)).sub_const c₀
  rw [hd.fderiv]
  simp [L1, L2, L3, euclidDot3, smul_eq_mul]

private lemma affine3_bound_on_bounded {Ω : Set Space3} (hbdd : Bornology.IsBounded Ω)
    (e : Space3) (c₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Ω, |euclidDot3 e p - c₀| ≤ M := by
  rw [Metric.isBounded_iff_subset_closedBall (zero3 : Space3)] at hbdd
  rcases hbdd with ⟨R, hR⟩
  let R' : ℝ := max R 0
  refine ⟨(|e.1| + |e.2.1| + |e.2.2|) * R' + |c₀|, by positivity, fun p hp => ?_⟩
  have hpball := hR hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right,
    dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hpball
  have hp1 : |p.1| ≤ R' := (le_max_left _ _).trans (hpball.trans (le_max_left R 0))
  have hp23 : max |p.2.1| |p.2.2| ≤ R' := (le_max_right _ _).trans (hpball.trans (le_max_left R 0))
  have hp2 : |p.2.1| ≤ R' := (le_max_left _ _).trans hp23
  have hp3 : |p.2.2| ≤ R' := (le_max_right _ _).trans hp23
  calc
    |euclidDot3 e p - c₀|
        ≤ |e.1 * p.1 + e.2.1 * p.2.1 + e.2.2 * p.2.2| + |c₀| := abs_sub _ _
    _ ≤ |e.1 * p.1| + |e.2.1 * p.2.1| + |e.2.2 * p.2.2| + |c₀| := by
        linarith [abs_add_le (e.1 * p.1 + e.2.1 * p.2.1) (e.2.2 * p.2.2),
          abs_add_le (e.1 * p.1) (e.2.1 * p.2.1)]
    _ = |e.1| * |p.1| + |e.2.1| * |p.2.1| + |e.2.2| * |p.2.2| + |c₀| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ (|e.1| + |e.2.1| + |e.2.2|) * R' + |c₀| := by
        nlinarith [abs_nonneg e.1, abs_nonneg e.2.1, abs_nonneg e.2.2]

/-- Second 3D integration-by-parts identity: for `F ∈ W^{1,1}_0(Ω)` on a bounded `Ω ⊆ ℝ³`
and `ℓ(p) = ⟨e, p⟩ - c₀`, `∫ ℓ(p) ⟨v, ∇F(p)⟩ dp = -⟨e, v⟩ ∫ F(p) dp`. -/
theorem MemW11Zero3.integral_affine_mul_dirDeriv {Ω : Set Space3} (hbdd : Bornology.IsBounded Ω)
    {F : Space3 → ℝ} {dF : Space3 → Space3} (hF : MemW11Zero3 Ω F dF)
    (e : Space3) (c₀ : ℝ) (v : Space3) :
    Integrable (fun p => (euclidDot3 e p - c₀) * euclidDot3 v (dF p)) ∧
      ∫ p : Space3, (euclidDot3 e p - c₀) * euclidDot3 v (dF p) =
        -euclidDot3 e v * ∫ p : Space3, F p := by
  let ℓ : Space3 → ℝ := fun p => euclidDot3 e p - c₀
  have hcont_ℓ : ContDiff ℝ 1 ℓ := affine3_contDiff e c₀
  obtain ⟨M, hM0, hM⟩ := affine3_bound_on_bounded hbdd e c₀
  have hint_prod : Integrable (fun p => ℓ p * euclidDot3 v (dF p)) := by
    refine ((hF.integrable_dirDeriv v).abs.const_mul M).mono'
      (hcont_ℓ.continuous.aestronglyMeasurable.mul (hF.integrable_dirDeriv v).aestronglyMeasurable)
      (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hp : p ∈ Ω
    · simpa [ℓ, abs_mul] using
        mul_le_mul_of_nonneg_right (hM p hp) (abs_nonneg (euclidDot3 v (dF p)))
    · rw [(hF.zero_outside p hp).2, euclidDot3_zero_right, abs_zero, mul_zero]; simp
  refine ⟨hint_prod, ?_⟩
  rcases hF.approx with ⟨ψ, hψ, hv_lim, hg⟩
  have hstep (n : ℕ) :
      ∫ p : Space3, ℓ p * euclidDot3 v (spaceGrad (ψ n) p) =
        -euclidDot3 e v * ∫ p : Space3, ψ n p := by
    have htest : IsTestFunction3 Ω (fun p => ℓ p * ψ n p) :=
      ⟨hcont_ℓ.mul (hψ n).1, (hψ n).2.1.mul_left, tsupport_mul_subset_right.trans (hψ n).2.2⟩
    have h0 := htest.integral_fderiv_eq_zero v
    have hprod (p : Space3) :
        fderiv ℝ (fun q => ℓ q * ψ n q) p v =
          euclidDot3 e v * ψ n p + ℓ p * euclidDot3 v (spaceGrad (ψ n) p) := by
      change fderiv ℝ (ℓ * ψ n) p v = _
      rw [fderiv_mul (hcont_ℓ.differentiable one_ne_zero p) ((hψ n).1.differentiable one_ne_zero p)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [show fderiv ℝ ℓ p v = euclidDot3 e v from affine3_fderiv e c₀ p v,
        fderiv_eq_euclidDot3_spaceGrad (ψ n) p v]
      ring
    have hint1 : Integrable (fun p => euclidDot3 e v * ψ n p) :=
      (hψ n).integrable.const_mul (euclidDot3 e v)
    have hint2 : Integrable (fun p => ℓ p * euclidDot3 v (spaceGrad (ψ n) p)) := by
      have hraw : Integrable (fun p => ℓ p * fderiv ℝ (ψ n) p v) :=
        (hcont_ℓ.continuous.mul ((hψ n).continuous_fderiv_apply v)).integrable_of_hasCompactSupport
          (((hψ n).hasCompactSupport_fderiv v).mul_left)
      exact hraw.congr (ae_of_all _ (fun p => by dsimp only; rw [fderiv_eq_euclidDot3_spaceGrad]))
    simp_rw [hprod] at h0
    rw [integral_add hint1 hint2, integral_const_mul] at h0
    linarith
  have hlim_rhs :
      Tendsto (fun n => -euclidDot3 e v * ∫ p : Space3, ψ n p) atTop
        (𝓝 (-euclidDot3 e v * ∫ p : Space3, F p)) := by
    refine Tendsto.const_mul (-euclidDot3 e v) ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hv_lim ε hε] with n hn
    rw [Real.dist_eq] at hn ⊢
    rw [sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))] at hn
    rw [← integral_sub (hψ n).integrable hF.integrable_val]
    have hle : |∫ p : Space3, (ψ n p - F p)| ≤ ∫ p : Space3, |ψ n p - F p| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p => ψ n p - F p)
    exact lt_of_le_of_lt hle hn
  let a0 : Fin 3 := ⟨0, by decide⟩
  let a1 : Fin 3 := ⟨1, by decide⟩
  let a2 : Fin 3 := ⟨2, by decide⟩
  have hlim_lhs :
      Tendsto (fun n => ∫ p : Space3, ℓ p * euclidDot3 v (spaceGrad (ψ n) p)) atTop
        (𝓝 (∫ p : Space3, ℓ p * euclidDot3 v (dF p))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hupper :
        Tendsto (fun n => M *
          ((|v.1| * (∫ p : Space3, |coord3 a0 (spaceGrad (ψ n) p) - coord3 a0 (dF p)|) +
            |v.2.1| * (∫ p : Space3, |coord3 a1 (spaceGrad (ψ n) p) - coord3 a1 (dF p)|)) +
            |v.2.2| * (∫ p : Space3, |coord3 a2 (spaceGrad (ψ n) p) - coord3 a2 (dF p)|)))
          atTop (𝓝 0) := by
      simpa using ((((hg a0).const_mul |v.1|).add ((hg a1).const_mul |v.2.1|)).add
        ((hg a2).const_mul |v.2.2|)).const_mul M
    filter_upwards [Metric.tendsto_nhds.mp hupper ε hε] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    rw [Real.dist_eq]
    have hint_n : Integrable (fun p => ℓ p * euclidDot3 v (spaceGrad (ψ n) p)) := by
      have hraw : Integrable (fun p => ℓ p * fderiv ℝ (ψ n) p v) :=
        (hcont_ℓ.continuous.mul ((hψ n).continuous_fderiv_apply v)).integrable_of_hasCompactSupport
          (((hψ n).hasCompactSupport_fderiv v).mul_left)
      exact hraw.congr (ae_of_all _ (fun p => by dsimp only; rw [fderiv_eq_euclidDot3_spaceGrad]))
    rw [← integral_sub hint_n hint_prod]
    have h1 :
        |∫ p : Space3, (ℓ p * euclidDot3 v (spaceGrad (ψ n) p) - ℓ p * euclidDot3 v (dF p))| ≤
          ∫ p : Space3, |ℓ p * euclidDot3 v (spaceGrad (ψ n) p) - ℓ p * euclidDot3 v (dF p)| := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm
          (fun p => ℓ p * euclidDot3 v (spaceGrad (ψ n) p) - ℓ p * euclidDot3 v (dF p))
    have hinta (a : Fin 3) :
        Integrable (fun p => |coord3 a (spaceGrad (ψ n) p) - coord3 a (dF p)|) := by
      have hpsi_a : Integrable (fun p => coord3 a (spaceGrad (ψ n) p)) := by
        simpa [coord3_spaceGrad] using (hψ n).integrable_fderiv (unitAxis3 a)
      exact (hpsi_a.sub (hF.integrable_grad a)).abs
    have hi0 := (hinta a0).const_mul |v.1|
    have hi1 := (hinta a1).const_mul |v.2.1|
    have hi2 := (hinta a2).const_mul |v.2.2|
    have h2 :
        ∫ p : Space3, |ℓ p * euclidDot3 v (spaceGrad (ψ n) p) - ℓ p * euclidDot3 v (dF p)| ≤
          ∫ p : Space3, M *
            ((|v.1| * |coord3 a0 (spaceGrad (ψ n) p) - coord3 a0 (dF p)| +
              |v.2.1| * |coord3 a1 (spaceGrad (ψ n) p) - coord3 a1 (dF p)|) +
              |v.2.2| * |coord3 a2 (spaceGrad (ψ n) p) - coord3 a2 (dF p)|) := by
      refine integral_mono (hint_n.sub hint_prod).abs (((hi0.add hi1).add hi2).const_mul M)
        (fun p => ?_)
      by_cases hp : p ∈ Ω
      · simp only [a0, a1, a2, coord3_zero_idx, coord3_one_idx, coord3_two_idx]
        have heq :
            ℓ p * euclidDot3 v (spaceGrad (ψ n) p) - ℓ p * euclidDot3 v (dF p) =
              ℓ p * ((v.1 * ((spaceGrad (ψ n) p).1 - (dF p).1) +
                      v.2.1 * ((spaceGrad (ψ n) p).2.1 - (dF p).2.1)) +
                      v.2.2 * ((spaceGrad (ψ n) p).2.2 - (dF p).2.2)) := by
          unfold euclidDot3; ring
        rw [heq, abs_mul]
        have htri :
            |(v.1 * ((spaceGrad (ψ n) p).1 - (dF p).1) +
              v.2.1 * ((spaceGrad (ψ n) p).2.1 - (dF p).2.1)) +
              v.2.2 * ((spaceGrad (ψ n) p).2.2 - (dF p).2.2)| ≤
              (|v.1| * |(spaceGrad (ψ n) p).1 - (dF p).1| +
               |v.2.1| * |(spaceGrad (ψ n) p).2.1 - (dF p).2.1|) +
               |v.2.2| * |(spaceGrad (ψ n) p).2.2 - (dF p).2.2| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul v.2.2]
          linarith [(abs_add_le (v.1 * ((spaceGrad (ψ n) p).1 - (dF p).1))
            (v.2.1 * ((spaceGrad (ψ n) p).2.1 - (dF p).2.1))).trans (by rw [abs_mul, abs_mul])]
        exact mul_le_mul (hM p hp) htri (abs_nonneg _) hM0
      · rw [((hψ n).zero_outside hp).2, (hF.zero_outside p hp).2]; simp
    rw [integral_const_mul, integral3_add₃ hi0 hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul] at h2
    have hnn_rhs :
        0 ≤ M * (((|v.1| * ∫ p : Space3, |coord3 a0 (spaceGrad (ψ n) p) - coord3 a0 (dF p)|) +
          (|v.2.1| * ∫ p : Space3, |coord3 a1 (spaceGrad (ψ n) p) - coord3 a1 (dF p)|)) +
          (|v.2.2| * ∫ p : Space3, |coord3 a2 (spaceGrad (ψ n) p) - coord3 a2 (dF p)|)) := by
      positivity
    rw [abs_of_nonneg hnn_rhs] at hn
    exact lt_of_le_of_lt (h1.trans h2) hn
  simp_rw [hstep] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-! ### Closure properties of $H^1_0(\Omega)$ on `Space3` -/

private lemma sq_add_integrable3 {a b : Space3 → ℝ}
    (ham : AEStronglyMeasurable a volume) (hbm : AEStronglyMeasurable b volume)
    (ha : Integrable (fun p => (a p) ^ 2)) (hb : Integrable (fun p => (b p) ^ 2)) :
    Integrable (fun p => (a p + b p) ^ 2) := by
  refine ((ha.const_mul 2).add (hb.const_mul 2)).mono' ((ham.add hbm).pow 2)
    (ae_of_all _ (fun p => ?_))
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (a p - b p)]

private lemma sq_sub_integrable3 {a b : Space3 → ℝ}
    (ham : AEStronglyMeasurable a volume) (hbm : AEStronglyMeasurable b volume)
    (ha : Integrable (fun p => (a p) ^ 2)) (hb : Integrable (fun p => (b p) ^ 2)) :
    Integrable (fun p => (a p - b p) ^ 2) := by
  have heq : (fun p => (a p - b p) ^ 2) = fun p => (a p + (-b p)) ^ 2 := by ext p; ring
  rw [heq]
  exact sq_add_integrable3 ham hbm.neg ha (by simpa using hb)

lemma MemH1Zero3.integrable_mul {Ω : Set Space3} {u w : Space3 → ℝ} {du dw : Space3 → Space3}
    (hu : MemH1Zero3 Ω u du) (hw : MemH1Zero3 Ω w dw) :
    Integrable (fun p => u p * w p) :=
  integrable3_mul_of_integrable_sq hu.aestronglyMeasurable_val hw.aestronglyMeasurable_val
    hu.integrable_sq hw.integrable_sq

lemma MemH1Zero3.integrable_grad_dot {Ω : Set Space3} {u w : Space3 → ℝ}
    {du dw : Space3 → Space3} (hu : MemH1Zero3 Ω u du) (hw : MemH1Zero3 Ω w dw) :
    Integrable (fun p => euclidDot3 (du p) (dw p)) := by
  let a0 : Fin 3 := ⟨0, by decide⟩
  let a1 : Fin 3 := ⟨1, by decide⟩
  let a2 : Fin 3 := ⟨2, by decide⟩
  have h0 := integrable3_mul_of_integrable_sq (hu.aestronglyMeasurable_grad a0)
    (hw.aestronglyMeasurable_grad a0) (hu.integrable_grad_sq a0) (hw.integrable_grad_sq a0)
  have h1 := integrable3_mul_of_integrable_sq (hu.aestronglyMeasurable_grad a1)
    (hw.aestronglyMeasurable_grad a1) (hu.integrable_grad_sq a1) (hw.integrable_grad_sq a1)
  have h2 := integrable3_mul_of_integrable_sq (hu.aestronglyMeasurable_grad a2)
    (hw.aestronglyMeasurable_grad a2) (hu.integrable_grad_sq a2) (hw.integrable_grad_sq a2)
  exact ((h0.add h1).add h2).congr (ae_of_all _ (fun _ => rfl))

lemma MemH1Zero3.aestronglyMeasurable_dirDeriv {Ω : Set Space3} {u : Space3 → ℝ}
    {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du) (v : Space3) :
    AEStronglyMeasurable (fun p => euclidDot3 v (du p)) volume := by
  have h0 := (hu.aestronglyMeasurable_grad ⟨0, by decide⟩).const_mul v.1
  have h1 := (hu.aestronglyMeasurable_grad ⟨1, by decide⟩).const_mul v.2.1
  have h2 := (hu.aestronglyMeasurable_grad ⟨2, by decide⟩).const_mul v.2.2
  exact ((h0.add h1).add h2).congr (ae_of_all _ (fun _ => rfl))

lemma MemH1Zero3.integrable_dirDeriv_sq {Ω : Set Space3} {u : Space3 → ℝ}
    {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du) (v : Space3) :
    Integrable (fun p => (euclidDot3 v (du p)) ^ 2) := by
  let a0 : Fin 3 := ⟨0, by decide⟩
  let a1 : Fin 3 := ⟨1, by decide⟩
  let a2 : Fin 3 := ⟨2, by decide⟩
  have h0 := (hu.integrable_grad_sq a0).const_mul (3 * v.1 ^ 2)
  have h1 := (hu.integrable_grad_sq a1).const_mul (3 * v.2.1 ^ 2)
  have h2 := (hu.integrable_grad_sq a2).const_mul (3 * v.2.2 ^ 2)
  refine ((h0.add h1).add h2).mono' ((hu.aestronglyMeasurable_dirDeriv v).pow 2)
    (ae_of_all _ (fun p => ?_))
  simp only [Pi.add_apply, a0, a1, a2, coord3_zero_idx, coord3_one_idx, coord3_two_idx]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  dsimp only [euclidDot3]
  nlinarith [sq_nonneg (v.1 * (du p).1 - v.2.1 * (du p).2.1),
    sq_nonneg (v.1 * (du p).1 - v.2.2 * (du p).2.2),
    sq_nonneg (v.2.1 * (du p).2.1 - v.2.2 * (du p).2.2)]

lemma MemH1Zero3.integrable_mul_dirDeriv {Ω : Set Space3} {u w : Space3 → ℝ}
    {du dw : Space3 → Space3} (hu : MemH1Zero3 Ω u du) (hw : MemH1Zero3 Ω w dw) (v : Space3) :
    Integrable (fun p => u p * euclidDot3 v (dw p)) :=
  integrable3_mul_of_integrable_sq hu.aestronglyMeasurable_val
    (hw.aestronglyMeasurable_dirDeriv v) hu.integrable_sq (hw.integrable_dirDeriv_sq v)

theorem IsTestFunction3.memH1Zero3 {Ω : Set Space3} {φ : Space3 → ℝ} (hφ : IsTestFunction3 Ω φ) :
    MemH1Zero3 Ω φ (spaceGrad φ) where
  aestronglyMeasurable_val := hφ.1.continuous.aestronglyMeasurable
  aestronglyMeasurable_grad := fun a => by
    simpa [coord3_spaceGrad] using (hφ.continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
  integrable_sq := hφ.integrable_sq
  integrable_grad_sq := fun a => by
    simpa [coord3_spaceGrad] using hφ.integrable_fderiv_sq (unitAxis3 a)
  zero_outside := fun p hp => hφ.zero_outside hp
  approx := ⟨fun _ => φ, fun _ => hφ, by simp, fun _ => by simp⟩

theorem MemH1Zero3.smul {Ω : Set Space3} {u : Space3 → ℝ} {du : Space3 → Space3}
    (hu : MemH1Zero3 Ω u du) (c : ℝ) :
    MemH1Zero3 Ω (fun p => c * u p) (fun p => smul3 c (du p)) := by
  rcases hu.approx with ⟨φ, hφ, hv, hg⟩
  refine
    { aestronglyMeasurable_val := hu.aestronglyMeasurable_val.const_mul c
      aestronglyMeasurable_grad := fun a => by
        simpa [coord3_smul3] using (hu.aestronglyMeasurable_grad a).const_mul c
      integrable_sq := by simpa [mul_pow] using hu.integrable_sq.const_mul (c ^ 2)
      integrable_grad_sq := fun a => by
        simpa [coord3_smul3, mul_pow] using (hu.integrable_grad_sq a).const_mul (c ^ 2)
      zero_outside := fun p hp => by
        obtain ⟨h1, h2⟩ := hu.zero_outside p hp
        simp [h1, h2, smul3, zero3]
      approx := ⟨fun n p => c * φ n p, fun n =>
        ⟨contDiff_const.mul (hφ n).1, (hφ n).2.1.mul_left,
          tsupport_mul_subset_right.trans (hφ n).2.2⟩, ?_, fun a => ?_⟩ }
  · have heq : (fun n => ∫ p : Space3, (c * φ n p - c * u p) ^ 2) =
        fun n => c ^ 2 * ∫ p : Space3, (φ n p - u p) ^ 2 := by
      ext n; rw [← integral_const_mul]; congr 1; ext p; ring
    rw [heq]; simpa using hv.const_mul (c ^ 2)
  · have heq :
        (fun n => ∫ p : Space3,
          (coord3 a (spaceGrad (fun q => c * φ n q) p) - coord3 a (smul3 c (du p))) ^ 2) =
        fun n => c ^ 2 * ∫ p : Space3, (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) ^ 2 := by
      ext n; rw [← integral_const_mul]; congr 1; ext p
      rw [coord3_spaceGrad, coord3_spaceGrad, coord3_smul3,
        fderiv_const_mul ((hφ n).1.differentiable one_ne_zero p)]
      simp only [smul_apply, smul_eq_mul]; ring
    rw [heq]; simpa using (hg a).const_mul (c ^ 2)

theorem MemH1Zero3.neg {Ω : Set Space3} {u : Space3 → ℝ} {du : Space3 → Space3}
    (hu : MemH1Zero3 Ω u du) :
    MemH1Zero3 Ω (fun p => -u p) (fun p => neg3 (du p)) := by
  have h := hu.smul (-1)
  have hg : (fun p => smul3 (-1) (du p)) = fun p => neg3 (du p) := by
    ext p <;> simp [smul3, neg3]
  simpa [hg] using h

theorem MemH1Zero3.add {Ω : Set Space3} {u w : Space3 → ℝ} {du dw : Space3 → Space3}
    (hu : MemH1Zero3 Ω u du) (hw : MemH1Zero3 Ω w dw) :
    MemH1Zero3 Ω (fun p => u p + w p) (fun p => add3 (du p) (dw p)) := by
  rcases hu.approx with ⟨φ, hφ, hvu, hgu⟩
  rcases hw.approx with ⟨χ, hχ, hvw, hgw⟩
  refine
    { aestronglyMeasurable_val :=
        (hu.aestronglyMeasurable_val.add hw.aestronglyMeasurable_val).congr
          (ae_of_all _ (fun _ => rfl))
      aestronglyMeasurable_grad := fun a =>
        ((hu.aestronglyMeasurable_grad a).add (hw.aestronglyMeasurable_grad a)).congr
          (ae_of_all _ (fun p => (coord3_add3 a (du p) (dw p)).symm))
      integrable_sq := sq_add_integrable3 hu.aestronglyMeasurable_val hw.aestronglyMeasurable_val
        hu.integrable_sq hw.integrable_sq
      integrable_grad_sq := fun a =>
        (sq_add_integrable3 (hu.aestronglyMeasurable_grad a) (hw.aestronglyMeasurable_grad a)
          (hu.integrable_grad_sq a) (hw.integrable_grad_sq a)).congr
          (ae_of_all _ (fun p => by simp only [coord3_add3]))
      zero_outside := fun p hp => by
        obtain ⟨h1, h2⟩ := hu.zero_outside p hp
        obtain ⟨h3, h4⟩ := hw.zero_outside p hp
        simp [h1, h2, h3, h4, add3, zero3]
      approx := ⟨fun n p => φ n p + χ n p, fun n =>
        ⟨(hφ n).1.add (hχ n).1, (hφ n).2.1.add (hχ n).2.1,
          (tsupport_add (φ n) (χ n)).trans (union_subset (hφ n).2.2 (hχ n).2.2)⟩,
        ?_, fun a => ?_⟩ }
  · have hup :
        Tendsto (fun n => 2 * (∫ p : Space3, (φ n p - u p) ^ 2) +
          2 * (∫ p : Space3, (χ n p - w p) ^ 2)) atTop (𝓝 0) := by
      simpa using (hvu.const_mul 2).add (hvw.const_mul 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu := sq_sub_integrable3 (hφ n).1.continuous.aestronglyMeasurable
      hu.aestronglyMeasurable_val (hφ n).integrable_sq hu.integrable_sq
    have hiw := sq_sub_integrable3 (hχ n).1.continuous.aestronglyMeasurable
      hw.aestronglyMeasurable_val (hχ n).integrable_sq hw.integrable_sq
    have hisum : Integrable (fun p => ((φ n p + χ n p) - (u p + w p)) ^ 2) := by
      have heq : (fun p => ((φ n p + χ n p) - (u p + w p)) ^ 2) =
          fun p => ((φ n p - u p) + (χ n p - w p)) ^ 2 := by ext p; ring
      rw [heq]
      exact sq_add_integrable3
        ((hφ n).1.continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable_val)
        ((hχ n).1.continuous.aestronglyMeasurable.sub hw.aestronglyMeasurable_val) hiu hiw
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiu.const_mul 2) (hiw.const_mul 2)]
    refine integral_mono hisum ((hiu.const_mul 2).add (hiw.const_mul 2)) (fun p => ?_)
    dsimp only; nlinarith [sq_nonneg ((φ n p - u p) - (χ n p - w p))]
  · have hup :
        Tendsto (fun n =>
          2 * (∫ p : Space3, (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) ^ 2) +
          2 * (∫ p : Space3, (coord3 a (spaceGrad (χ n) p) - coord3 a (dw p)) ^ 2))
          atTop (𝓝 0) := by
      simpa using ((hgu a).const_mul 2).add ((hgw a).const_mul 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu : Integrable (fun p => (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) ^ 2) := by
      have h1 : Integrable (fun p => (coord3 a (spaceGrad (φ n) p)) ^ 2) := by
        simpa [coord3_spaceGrad] using (hφ n).integrable_fderiv_sq (unitAxis3 a)
      have hm1 : AEStronglyMeasurable (fun p => coord3 a (spaceGrad (φ n) p)) volume := by
        simpa [coord3_spaceGrad] using ((hφ n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
      exact sq_sub_integrable3 hm1 (hu.aestronglyMeasurable_grad a) h1 (hu.integrable_grad_sq a)
    have hiw : Integrable (fun p => (coord3 a (spaceGrad (χ n) p) - coord3 a (dw p)) ^ 2) := by
      have h1 : Integrable (fun p => (coord3 a (spaceGrad (χ n) p)) ^ 2) := by
        simpa [coord3_spaceGrad] using (hχ n).integrable_fderiv_sq (unitAxis3 a)
      have hm1 : AEStronglyMeasurable (fun p => coord3 a (spaceGrad (χ n) p)) volume := by
        simpa [coord3_spaceGrad] using ((hχ n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
      exact sq_sub_integrable3 hm1 (hw.aestronglyMeasurable_grad a) h1 (hw.integrable_grad_sq a)
    have hgrad_add (p : Space3) :
        coord3 a (spaceGrad (fun q => φ n q + χ n q) p) =
          coord3 a (spaceGrad (φ n) p) + coord3 a (spaceGrad (χ n) p) := by
      rw [coord3_spaceGrad, coord3_spaceGrad, coord3_spaceGrad]
      change fderiv ℝ (φ n + χ n) p (unitAxis3 a) = _
      rw [fderiv_add ((hφ n).1.differentiable one_ne_zero p) ((hχ n).1.differentiable one_ne_zero p)]
      rfl
    have hisum :
        Integrable (fun p =>
          (coord3 a (spaceGrad (fun q => φ n q + χ n q) p) - coord3 a (add3 (du p) (dw p))) ^ 2) := by
      have heq :
          (fun p => (coord3 a (spaceGrad (fun q => φ n q + χ n q) p) -
            coord3 a (add3 (du p) (dw p))) ^ 2) =
          fun p => ((coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) +
            (coord3 a (spaceGrad (χ n) p) - coord3 a (dw p))) ^ 2 := by
        ext p; rw [hgrad_add p, coord3_add3]; ring
      rw [heq]
      have hmφ : AEStronglyMeasurable (fun p => coord3 a (spaceGrad (φ n) p)) volume := by
        simpa [coord3_spaceGrad] using ((hφ n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
      have hmχ : AEStronglyMeasurable (fun p => coord3 a (spaceGrad (χ n) p)) volume := by
        simpa [coord3_spaceGrad] using ((hχ n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
      exact sq_add_integrable3 (hmφ.sub (hu.aestronglyMeasurable_grad a))
        (hmχ.sub (hw.aestronglyMeasurable_grad a)) hiu hiw
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiu.const_mul 2) (hiw.const_mul 2)]
    refine integral_mono hisum ((hiu.const_mul 2).add (hiw.const_mul 2)) (fun p => ?_)
    dsimp only; rw [hgrad_add p, coord3_add3]
    nlinarith [sq_nonneg ((coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) -
      (coord3 a (spaceGrad (χ n) p) - coord3 a (dw p)))]

theorem MemH1Zero3.sub {Ω : Set Space3} {u w : Space3 → ℝ} {du dw : Space3 → Space3}
    (hu : MemH1Zero3 Ω u du) (hw : MemH1Zero3 Ω w dw) :
    MemH1Zero3 Ω (fun p => u p - w p) (fun p => sub3 (du p) (dw p)) := by
  have h := hu.add hw.neg
  have hg : (fun p => add3 (du p) (neg3 (dw p))) = fun p => sub3 (du p) (dw p) := by
    ext p <;> simp [add3, neg3, sub3, sub_eq_add_neg]
  simpa [sub_eq_add_neg, hg] using h

/-- Multiplying `u ∈ H^1_0(Ω)` by an affine coordinate `ℓ(p) = ⟨w, p⟩ - c₀` on a bounded domain
`Ω ⊆ ℝ³` stays in `H^1_0(Ω)` with weak gradient `u w + ℓ ∇u`. -/
theorem MemH1Zero3.affine_mul {Ω : Set Space3} (hbdd : Bornology.IsBounded Ω)
    {u : Space3 → ℝ} {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du)
    (w : Space3) (c₀ : ℝ) :
    MemH1Zero3 Ω (fun p => (euclidDot3 w p - c₀) * u p)
      (fun p => add3 (smul3 (u p) w) (smul3 (euclidDot3 w p - c₀) (du p))) := by
  let ℓ : Space3 → ℝ := fun p => euclidDot3 w p - c₀
  have hcont_ℓ : ContDiff ℝ 1 ℓ := affine3_contDiff w c₀
  obtain ⟨M, hM0, hM⟩ := affine3_bound_on_bounded hbdd w c₀
  rcases hu.approx with ⟨φ, hφ, hv, hg⟩
  have hint_ℓu : Integrable (fun p => (ℓ p * u p) ^ 2) := by
    refine (hu.integrable_sq.const_mul (M ^ 2)).mono'
      ((hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_val).pow 2)
      (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp) 2
      rw [sq_abs] at h1
      have heq : (ℓ p * u p) ^ 2 = (euclidDot3 w p - c₀) ^ 2 * (u p) ^ 2 := by dsimp only [ℓ]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · rw [(hu.zero_outside p hp).1]; simp
  have hgrad_asm (a : Fin 3) :
      AEStronglyMeasurable
        (fun p => coord3 a (add3 (smul3 (u p) w) (smul3 (ℓ p) (du p)))) volume :=
    ((hu.aestronglyMeasurable_val.mul_const (coord3 a w)).add
      (hcont_ℓ.continuous.aestronglyMeasurable.mul (hu.aestronglyMeasurable_grad a))).congr
      (ae_of_all _ (fun p => by simp only [Pi.add_apply, Pi.mul_apply, coord3_add3, coord3_smul3]))
  have hint_ga (a : Fin 3) :
      Integrable (fun p => (coord3 a (add3 (smul3 (u p) w) (smul3 (ℓ p) (du p)))) ^ 2) := by
    refine ((hu.integrable_sq.const_mul (2 * (coord3 a w) ^ 2)).add
      ((hu.integrable_grad_sq a).const_mul (2 * M ^ 2))).mono'
      ((hgrad_asm a).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply, coord3_add3, coord3_smul3]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp) 2
      rw [sq_abs] at h1
      have h2 : (ℓ p * coord3 a (du p)) ^ 2 ≤ M ^ 2 * (coord3 a (du p)) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      nlinarith [sq_nonneg (u p * coord3 a w - ℓ p * coord3 a (du p))]
    · obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
      simp [hu0, hdu0]
  have htest_n (n : ℕ) : IsTestFunction3 Ω (fun q => ℓ q * φ n q) :=
    ⟨hcont_ℓ.mul (hφ n).1, (hφ n).2.1.mul_left, tsupport_mul_subset_right.trans (hφ n).2.2⟩
  refine
    { aestronglyMeasurable_val :=
        (hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_val).congr
          (ae_of_all _ (fun _ => rfl))
      aestronglyMeasurable_grad := hgrad_asm
      integrable_sq := hint_ℓu
      integrable_grad_sq := hint_ga
      zero_outside := fun p hp => by
        obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
        simp [hu0, hdu0, add3, smul3, zero3]
      approx := ⟨fun n p => ℓ p * φ n p, htest_n, ?_, fun a => ?_⟩ }
  · have hup : Tendsto (fun n => M ^ 2 * ∫ p : Space3, (φ n p - u p) ^ 2) atTop (𝓝 0) := by
      simpa using hv.const_mul (M ^ 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu := sq_sub_integrable3 (hφ n).1.continuous.aestronglyMeasurable
      hu.aestronglyMeasurable_val (hφ n).integrable_sq hu.integrable_sq
    have hiℓ := sq_sub_integrable3 (htest_n n).1.continuous.aestronglyMeasurable
      ((hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_val).congr
        (ae_of_all _ (fun _ => rfl)))
      (htest_n n).integrable_sq hint_ℓu
    rw [← integral_const_mul]
    refine integral_mono hiℓ (hiu.const_mul (M ^ 2)) (fun p => ?_)
    dsimp only
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp) 2
      rw [sq_abs] at h1
      have heq : (ℓ p * φ n p - ℓ p * u p) ^ 2 = (ℓ p) ^ 2 * (φ n p - u p) ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · rw [((hφ n).zero_outside hp).1, (hu.zero_outside p hp).1]; simp
  · have hup :
        Tendsto (fun n =>
          2 * (coord3 a w) ^ 2 * (∫ p : Space3, (φ n p - u p) ^ 2) +
          2 * M ^ 2 * (∫ p : Space3, (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) ^ 2))
          atTop (𝓝 0) := by
      simpa using (hv.const_mul (2 * (coord3 a w) ^ 2)).add ((hg a).const_mul (2 * M ^ 2))
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu := sq_sub_integrable3 (hφ n).1.continuous.aestronglyMeasurable
      hu.aestronglyMeasurable_val (hφ n).integrable_sq hu.integrable_sq
    have hmφ : AEStronglyMeasurable (fun p => coord3 a (spaceGrad (φ n) p)) volume := by
      simpa [coord3_spaceGrad] using ((hφ n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
    have hiφ_sq : Integrable (fun p => (coord3 a (spaceGrad (φ n) p)) ^ 2) := by
      simpa [coord3_spaceGrad] using (hφ n).integrable_fderiv_sq (unitAxis3 a)
    have hig := sq_sub_integrable3 hmφ (hu.aestronglyMeasurable_grad a) hiφ_sq (hu.integrable_grad_sq a)
    have hmt : AEStronglyMeasurable (fun p => coord3 a (spaceGrad (fun q => ℓ q * φ n q) p)) volume := by
      simpa [coord3_spaceGrad] using ((htest_n n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
    have hit_sq : Integrable (fun p => (coord3 a (spaceGrad (fun q => ℓ q * φ n q) p)) ^ 2) := by
      simpa [coord3_spaceGrad] using (htest_n n).integrable_fderiv_sq (unitAxis3 a)
    have hilhs := sq_sub_integrable3 hmt (hgrad_asm a) hit_sq (hint_ga a)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiu.const_mul (2 * (coord3 a w) ^ 2)) (hig.const_mul (2 * M ^ 2))]
    refine integral_mono hilhs
      ((hiu.const_mul (2 * (coord3 a w) ^ 2)).add (hig.const_mul (2 * M ^ 2))) (fun p => ?_)
    dsimp only
    have hw_axis : euclidDot3 w (unitAxis3 a) = coord3 a w := by
      fin_cases a <;> simp [euclidDot3, unitAxis3, coord3]
    have hprod :
        coord3 a (spaceGrad (fun q => ℓ q * φ n q) p) =
          φ n p * coord3 a w + ℓ p * coord3 a (spaceGrad (φ n) p) := by
      rw [coord3_spaceGrad, coord3_spaceGrad]
      change fderiv ℝ (ℓ * φ n) p (unitAxis3 a) = _
      rw [fderiv_mul (hcont_ℓ.differentiable one_ne_zero p) ((hφ n).1.differentiable one_ne_zero p)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [show fderiv ℝ ℓ p (unitAxis3 a) = euclidDot3 w (unitAxis3 a) from
        affine3_fderiv w c₀ p (unitAxis3 a), hw_axis]
      ring
    rw [hprod, coord3_add3, coord3_smul3, coord3_smul3]
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp) 2
      rw [sq_abs] at h1
      have h2 : (ℓ p) ^ 2 * (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) ^ 2 ≤
          M ^ 2 * (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      nlinarith [sq_nonneg ((φ n p - u p) * coord3 a w -
        ℓ p * (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)))]
    · rw [((hφ n).zero_outside hp).1, ((hφ n).zero_outside hp).2,
        (hu.zero_outside p hp).1, (hu.zero_outside p hp).2]
      simp

private lemma l2_prod_l1_tendsto3 {α β : ℕ → Space3 → ℝ} {a b : Space3 → ℝ}
    (hαm : ∀ n, AEStronglyMeasurable (α n) volume)
    (hβm : ∀ n, AEStronglyMeasurable (β n) volume)
    (ham : AEStronglyMeasurable a volume) (hbm : AEStronglyMeasurable b volume)
    (hαi : ∀ n, Integrable (fun p => (α n p) ^ 2))
    (hβi : ∀ n, Integrable (fun p => (β n p) ^ 2))
    (hai : Integrable (fun p => (a p) ^ 2)) (hbi : Integrable (fun p => (b p) ^ 2))
    (hα_lim : Tendsto (fun n => ∫ p : Space3, (α n p - a p) ^ 2) atTop (𝓝 0))
    (hβ_lim : Tendsto (fun n => ∫ p : Space3, (β n p - b p) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p : Space3, |α n p * β n p - a p * b p|) atTop (𝓝 0) := by
  have hβ_norm_lim :
      Tendsto (fun n => 2 * (∫ p : Space3, (β n p - b p) ^ 2) + 2 * (∫ p : Space3, (b p) ^ 2))
        atTop (𝓝 (2 * ∫ p : Space3, (b p) ^ 2)) := by
    simpa using (hβ_lim.const_mul 2).add_const (2 * ∫ p : Space3, (b p) ^ 2)
  have hup :
      Tendsto (fun n =>
        Real.sqrt (∫ p : Space3, (α n p - a p) ^ 2) *
          Real.sqrt (2 * (∫ p : Space3, (β n p - b p) ^ 2) + 2 * (∫ p : Space3, (b p) ^ 2)) +
        Real.sqrt (∫ p : Space3, (a p) ^ 2) *
          Real.sqrt (∫ p : Space3, (β n p - b p) ^ 2)) atTop (𝓝 0) := by
    have hs1 : Tendsto (fun n => Real.sqrt (∫ p : Space3, (α n p - a p) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hα_lim
    have hs2 : Tendsto (fun n => Real.sqrt (∫ p : Space3, (β n p - b p) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hβ_lim
    have hsβ := (Real.continuous_sqrt.tendsto _).comp hβ_norm_lim
    simpa using (hs1.mul hsβ).add (hs2.const_mul (Real.sqrt (∫ p : Space3, (a p) ^ 2)))
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) hup
  have hi_αa := sq_sub_integrable3 (hαm n) ham (hαi n) hai
  have hi_βb := sq_sub_integrable3 (hβm n) hbm (hβi n) hbi
  have hi_t1 : Integrable (fun p => |(α n p - a p) * β n p|) :=
    integrable3_abs_mul_of_integrable_sq
      (((hαm n).sub ham).congr (ae_of_all _ (fun _ => rfl))) (hβm n) hi_αa (hβi n)
  have hi_t2 : Integrable (fun p => |a p * (β n p - b p)|) :=
    integrable3_abs_mul_of_integrable_sq
      ham (((hβm n).sub hbm).congr (ae_of_all _ (fun _ => rfl))) hai hi_βb
  have hi_lhs :=
    ((integrable3_mul_of_integrable_sq (hαm n) (hβm n) (hαi n) (hβi n)).sub
      (integrable3_mul_of_integrable_sq ham hbm hai hbi)).abs
  have htri :
      ∫ p : Space3, |α n p * β n p - a p * b p| ≤
        (∫ p : Space3, |(α n p - a p) * β n p|) + (∫ p : Space3, |a p * (β n p - b p)|) := by
    rw [← integral3_add₂ hi_t1 hi_t2]
    refine integral_mono hi_lhs (hi_t1.add hi_t2) (fun p => ?_)
    have heq : α n p * β n p - a p * b p = (α n p - a p) * β n p + a p * (β n p - b p) := by ring
    rw [heq]; exact abs_add_le _ _
  have hβ_le :
      ∫ p : Space3, (β n p) ^ 2 ≤
        2 * (∫ p : Space3, (β n p - b p) ^ 2) + 2 * (∫ p : Space3, (b p) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi_βb.const_mul 2) (hbi.const_mul 2)]
    refine integral_mono (hβi n) ((hi_βb.const_mul 2).add (hbi.const_mul 2)) (fun p => ?_)
    dsimp only; nlinarith [sq_nonneg ((β n p - b p) - b p)]
  have hcs1 :
      ∫ p : Space3, |(α n p - a p) * β n p| ≤
        Real.sqrt (∫ p : Space3, (α n p - a p) ^ 2) *
          Real.sqrt (2 * (∫ p : Space3, (β n p - b p) ^ 2) + 2 * (∫ p : Space3, (b p) ^ 2)) := by
    rw [← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le
      ((sq_integral3_abs_mul_le (((hαm n).sub ham).congr (ae_of_all _ (fun _ => rfl)))
        (hβm n) hi_αa (hβi n)).trans
      (mul_le_mul_of_nonneg_left hβ_le (integral_nonneg (fun _ => sq_nonneg _))))
  have hcs2 :
      ∫ p : Space3, |a p * (β n p - b p)| ≤
        Real.sqrt (∫ p : Space3, (a p) ^ 2) * Real.sqrt (∫ p : Space3, (β n p - b p) ^ 2) := by
    rw [← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le
      (sq_integral3_abs_mul_le ham (((hβm n).sub hbm).congr (ae_of_all _ (fun _ => rfl)))
        hai hi_βb)
  linarith

/-- If `u, w ∈ H^1_0(Ω)` on `Ω ⊆ ℝ³`, then `u * w ∈ W^{1,1}_0(Ω)` with weak gradient `u ∇w + w ∇u`. -/
theorem MemH1Zero3.mul_memW11Zero {Ω : Set Space3} {u w : Space3 → ℝ}
    {du dw : Space3 → Space3} (hu : MemH1Zero3 Ω u du) (hw : MemH1Zero3 Ω w dw) :
    MemW11Zero3 Ω (fun p => u p * w p)
      (fun p => add3 (smul3 (u p) (dw p)) (smul3 (w p) (du p))) := by
  rcases hu.approx with ⟨φ, hφ, hvu, hgu⟩
  rcases hw.approx with ⟨χ, hχ, hvw, hgw⟩
  refine
    { integrable_val := hu.integrable_mul hw
      integrable_grad := fun a =>
        ((integrable3_mul_of_integrable_sq hu.aestronglyMeasurable_val
          (hw.aestronglyMeasurable_grad a) hu.integrable_sq (hw.integrable_grad_sq a)).add
        (integrable3_mul_of_integrable_sq hw.aestronglyMeasurable_val
          (hu.aestronglyMeasurable_grad a) hw.integrable_sq (hu.integrable_grad_sq a))).congr
        (ae_of_all _ (fun p => by simp only [Pi.add_apply, coord3_add3, coord3_smul3]))
      zero_outside := fun p hp => by
        obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
        obtain ⟨hw0, hdw0⟩ := hw.zero_outside p hp
        simp [hu0, hw0, hdu0, hdw0, add3, smul3, zero3]
      approx := ⟨fun n p => φ n p * χ n p, fun n =>
        ⟨(hφ n).1.mul (hχ n).1, (hφ n).2.1.mul_right,
          tsupport_mul_subset_left.trans (hφ n).2.2⟩,
        l2_prod_l1_tendsto3
          (fun n => (hφ n).1.continuous.aestronglyMeasurable)
          (fun n => (hχ n).1.continuous.aestronglyMeasurable)
          hu.aestronglyMeasurable_val hw.aestronglyMeasurable_val
          (fun n => (hφ n).integrable_sq) (fun n => (hχ n).integrable_sq)
          hu.integrable_sq hw.integrable_sq hvu hvw,
        fun a => ?_⟩ }
  have hl1 := l2_prod_l1_tendsto3
    (fun n => (hφ n).1.continuous.aestronglyMeasurable)
    (fun n => by
      simpa [coord3_spaceGrad] using ((hχ n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable)
    hu.aestronglyMeasurable_val (hw.aestronglyMeasurable_grad a)
    (fun n => (hφ n).integrable_sq)
    (fun n => by simpa [coord3_spaceGrad] using (hχ n).integrable_fderiv_sq (unitAxis3 a))
    hu.integrable_sq (hw.integrable_grad_sq a) hvu (hgw a)
  have hl2 := l2_prod_l1_tendsto3
    (fun n => (hχ n).1.continuous.aestronglyMeasurable)
    (fun n => by
      simpa [coord3_spaceGrad] using ((hφ n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable)
    hw.aestronglyMeasurable_val (hu.aestronglyMeasurable_grad a)
    (fun n => (hχ n).integrable_sq)
    (fun n => by simpa [coord3_spaceGrad] using (hφ n).integrable_fderiv_sq (unitAxis3 a))
    hw.integrable_sq (hu.integrable_grad_sq a) hvw (hgu a)
  have hup : Tendsto (fun n =>
      (∫ p : Space3, |φ n p * coord3 a (spaceGrad (χ n) p) - u p * coord3 a (dw p)|) +
      (∫ p : Space3, |χ n p * coord3 a (spaceGrad (φ n) p) - w p * coord3 a (du p)|))
      atTop (𝓝 0) := by
    simpa using hl1.add hl2
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) hup
  have hprod (p : Space3) :
      coord3 a (spaceGrad (fun q => φ n q * χ n q) p) =
        φ n p * coord3 a (spaceGrad (χ n) p) + χ n p * coord3 a (spaceGrad (φ n) p) := by
    rw [coord3_spaceGrad, coord3_spaceGrad, coord3_spaceGrad]
    change fderiv ℝ (φ n * χ n) p (unitAxis3 a) = _
    rw [fderiv_mul ((hφ n).1.differentiable one_ne_zero p) ((hχ n).1.differentiable one_ne_zero p)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hi1 :
      Integrable (fun p => |φ n p * coord3 a (spaceGrad (χ n) p) - u p * coord3 a (dw p)|) :=
    ((integrable3_mul_of_integrable_sq (hφ n).1.continuous.aestronglyMeasurable
      (by simpa [coord3_spaceGrad] using ((hχ n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable)
      (hφ n).integrable_sq
      (by simpa [coord3_spaceGrad] using (hχ n).integrable_fderiv_sq (unitAxis3 a))).sub
      (integrable3_mul_of_integrable_sq hu.aestronglyMeasurable_val
        (hw.aestronglyMeasurable_grad a) hu.integrable_sq (hw.integrable_grad_sq a))).abs
  have hi2 :
      Integrable (fun p => |χ n p * coord3 a (spaceGrad (φ n) p) - w p * coord3 a (du p)|) :=
    ((integrable3_mul_of_integrable_sq (hχ n).1.continuous.aestronglyMeasurable
      (by simpa [coord3_spaceGrad] using ((hφ n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable)
      (hχ n).integrable_sq
      (by simpa [coord3_spaceGrad] using (hφ n).integrable_fderiv_sq (unitAxis3 a))).sub
      (integrable3_mul_of_integrable_sq hw.aestronglyMeasurable_val
        (hu.aestronglyMeasurable_grad a) hw.integrable_sq (hu.integrable_grad_sq a))).abs
  have hilhs :
      Integrable (fun p =>
        |coord3 a (spaceGrad (fun q => φ n q * χ n q) p) -
          coord3 a (add3 (smul3 (u p) (dw p)) (smul3 (w p) (du p)))|) := by
    have hm1 : AEStronglyMeasurable
        (fun p => coord3 a (spaceGrad (fun q => φ n q * χ n q) p)) volume := by
      simpa [coord3_spaceGrad] using
        ((((hφ n).1.mul (hχ n).1).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun p => coord3 a (add3 (smul3 (u p) (dw p)) (smul3 (w p) (du p)))) volume :=
      ((hu.aestronglyMeasurable_val.mul (hw.aestronglyMeasurable_grad a)).add
        (hw.aestronglyMeasurable_val.mul (hu.aestronglyMeasurable_grad a))).congr
      (ae_of_all _ (fun p => by simp only [Pi.add_apply, Pi.mul_apply, coord3_add3, coord3_smul3]))
    refine (hi1.add hi2).mono' (hm1.sub hm2).norm (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs, abs_abs, hprod p, coord3_add3, coord3_smul3, coord3_smul3]
    have heq :
        (φ n p * coord3 a (spaceGrad (χ n) p) + χ n p * coord3 a (spaceGrad (φ n) p)) -
            (u p * coord3 a (dw p) + w p * coord3 a (du p)) =
          (φ n p * coord3 a (spaceGrad (χ n) p) - u p * coord3 a (dw p)) +
            (χ n p * coord3 a (spaceGrad (φ n) p) - w p * coord3 a (du p)) := by ring
    rw [heq]; exact abs_add_le _ _
  rw [← integral_add hi1 hi2]
  refine integral_mono hilhs (hi1.add hi2) (fun p => ?_)
  dsimp only
  rw [hprod p, coord3_add3, coord3_smul3, coord3_smul3]
  have heq :
      (φ n p * coord3 a (spaceGrad (χ n) p) + χ n p * coord3 a (spaceGrad (φ n) p)) -
          (u p * coord3 a (dw p) + w p * coord3 a (du p)) =
        (φ n p * coord3 a (spaceGrad (χ n) p) - u p * coord3 a (dw p)) +
          (χ n p * coord3 a (spaceGrad (φ n) p) - w p * coord3 a (du p)) := by ring
  rw [heq]; exact abs_add_le _ _

private lemma exists_subseq_ae_of_l2_tendsto3 {φ : ℕ → Space3 → ℝ} {u : Space3 → ℝ}
    (hdiff_int : ∀ n, Integrable (fun p => (φ n p - u p) ^ 2))
    (hlim : Tendsto (fun n => ∫ p : Space3, (φ n p - u p) ^ 2) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ p ∂volume, Tendsto (fun k => φ (ns k) p) atTop (𝓝 (u p)) := by
  have hmeas : TendstoInMeasure volume φ atTop u := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hreal :
        Tendsto (fun n => volume.real {p : Space3 | ε ^ 2 ≤ (φ n p - u p) ^ 2}) atTop (𝓝 0) := by
      have hup :
          Tendsto (fun n => (ε ^ 2)⁻¹ * ∫ p : Space3, (φ n p - u p) ^ 2) atTop (𝓝 0) := by
        simpa using hlim.const_mul (ε ^ 2)⁻¹
      refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_) hup
      have hmarkov :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (hdiff_int n) (ε ^ 2)
      exact (le_div_iff₀' hε2).mpr hmarkov |>.trans_eq (by ring)
    have hfin (n : ℕ) : volume {p : Space3 | ε ^ 2 ≤ (φ n p - u p) ^ 2} ≠ ⊤ := by
      intro htop
      have hle :
          ENNReal.ofReal (ε ^ 2) * volume {p : Space3 | ε ^ 2 ≤ (φ n p - u p) ^ 2} ≤
            ∫⁻ p : Space3, ‖(φ n p - u p) ^ 2‖ₑ := by
        have hsub :
            {p : Space3 | ε ^ 2 ≤ (φ n p - u p) ^ 2} ⊆
              {p : Space3 | ENNReal.ofReal (ε ^ 2) ≤ ‖(φ n p - u p) ^ 2‖ₑ} := by
          intro p hp
          simp only [mem_ofPred_eq] at hp ⊢
          rw [Real.enorm_eq_ofReal (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hp
        exact (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal (ε ^ 2))).trans
          (mul_meas_ge_le_lintegral₀ (hdiff_int n).1.enorm (ENNReal.ofReal (ε ^ 2)))
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε2).ne'] at hle
      exact top_le_iff.mp hle |> (hdiff_int n).2.ne
    have henn :
        Tendsto (fun n => volume {p : Space3 | ε ^ 2 ≤ (φ n p - u p) ^ 2}) atTop (𝓝 0) := by
      have hcoe := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      simp only [ENNReal.ofReal_zero] at hcoe
      exact hcoe.congr (fun n => by simp [Measure.real, ENNReal.ofReal_toReal (hfin n)])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henn
      (fun _ => zero_le) (fun n => measure_mono (fun p hp => ?_))
    simp only [mem_ofPred_eq, Real.norm_eq_abs] at hp ⊢
    have h1 := pow_le_pow_left₀ hε.le hp 2
    rwa [sq_abs] at h1
  exact hmeas.exists_seq_tendsto_ae

/-- Fractional-power Sobolev closure in 3D: if `u ∈ H^1_0(Ω)` satisfies `0 ≤ u(p) ≤ M` everywhere
and `1 < s`, then `u ^ s ∈ H^1_0(Ω)` with weak gradient `s u ^ (s - 1) ∇u`. -/
theorem MemH1Zero3.rpow_of_nonneg_bdd {Ω : Set Space3} {u : Space3 → ℝ}
    {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du) {M s : ℝ} (hM : 0 ≤ M) (hs : 1 < s)
    (hu0 : ∀ p, 0 ≤ u p) (huM : ∀ p, u p ≤ M) :
    MemH1Zero3 Ω (fun p => (u p) ^ s)
      (fun p => smul3 (s * (u p) ^ (s - 1)) (du p)) := by
  let Φ : ℝ → ℝ := truncPower M s
  let Φ' : ℝ → ℝ := truncPowerDeriv M s
  let L : ℝ := s * (M + 1) ^ (s - 1)
  have hΦ_c1 : ContDiff ℝ 1 Φ := contDiff_truncPower hM hs
  have hΦ'_cont : Continuous Φ' := continuous_truncPowerDeriv hM hs
  have hΦ_eq_u (p : Space3) : Φ (u p) = (u p) ^ s :=
    truncPower_eq_rpow_on_Icc hs (hu0 p) ((huM p).trans (by linarith))
  have hΦ'_eq_u (p : Space3) : Φ' (u p) = s * (u p) ^ (s - 1) :=
    truncPowerDeriv_eq_rpow_on_Icc hs (hu0 p) ((huM p).trans (by linarith))
  have hval_asm : AEStronglyMeasurable (fun p => (u p) ^ s) volume := by
    have heq : (fun p => (u p) ^ s) = Φ ∘ u := funext (fun p => (hΦ_eq_u p).symm)
    rw [heq]; exact hΦ_c1.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable_val
  have hderiv_u_asm : AEStronglyMeasurable (fun p => s * (u p) ^ (s - 1)) volume := by
    have heq : (fun p => s * (u p) ^ (s - 1)) = Φ' ∘ u := funext (fun p => (hΦ'_eq_u p).symm)
    rw [heq]; exact hΦ'_cont.comp_aestronglyMeasurable hu.aestronglyMeasurable_val
  have hint_val_sq : Integrable (fun p => ((u p) ^ s) ^ 2) := by
    refine (hu.integrable_sq.const_mul (L ^ 2)).mono' (hval_asm.pow 2) (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hΦ_eq_u p]
    have hlip := abs_truncPower_sub_le hM hs (u p) 0
    rw [truncPower_zero, sub_zero, sub_zero, abs_of_nonneg (hu0 p)] at hlip
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [sq_abs, mul_pow] at hsq; exact hsq
  have hga_asm (a : Fin 3) :
      AEStronglyMeasurable (fun p => coord3 a (smul3 (s * (u p) ^ (s - 1)) (du p))) volume :=
    (hderiv_u_asm.mul (hu.aestronglyMeasurable_grad a)).congr
      (ae_of_all _ (fun p => by simp only [Pi.mul_apply, coord3_smul3]))
  have hint_ga_sq (a : Fin 3) :
      Integrable (fun p => (coord3 a (smul3 (s * (u p) ^ (s - 1)) (du p))) ^ 2) := by
    refine ((hu.integrable_grad_sq a).const_mul (L ^ 2)).mono'
      ((hga_asm a).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [coord3_smul3]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hΦ'_eq_u p]
    obtain ⟨h0, h1⟩ := truncPowerDeriv_bounds hM hs (u p)
    have hsq := pow_le_pow_left₀ h0 h1 2
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  rcases hu.approx with ⟨φ, hφ, hv, hg⟩
  have hdiff_int (n : ℕ) : Integrable (fun p => (φ n p - u p) ^ 2) :=
    sq_sub_integrable3 (hφ n).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val
      (hφ n).integrable_sq hu.integrable_sq
  obtain ⟨ns, hns_mono, hae_conv⟩ := exists_subseq_ae_of_l2_tendsto3 hdiff_int hv
  have hns_top : Tendsto ns atTop atTop := hns_mono.tendsto_atTop
  let ψ : ℕ → Space3 → ℝ := fun k p => Φ (φ (ns k) p)
  have hψ_test (k : ℕ) : IsTestFunction3 Ω (ψ k) := by
    refine ⟨hΦ_c1.comp (hφ (ns k)).1, ?_, ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact (hφ (ns k)).2.1 (fun p hp => ?_)
      rw [Function.mem_support] at hp
      refine subset_tsupport _ ?_
      rw [Function.mem_support]
      exact fun h0 => hp (by simp [ψ, Φ, h0, truncPower_zero])
    · refine (closure_minimal (fun p hp => ?_) (isClosed_tsupport (φ (ns k)))).trans (hφ (ns k)).2.2
      rw [Function.mem_support] at hp
      refine subset_tsupport _ ?_
      rw [Function.mem_support]
      exact fun h0 => hp (by simp [ψ, Φ, h0, truncPower_zero])
  have hψ_grad (k : ℕ) (p v : Space3) :
      fderiv ℝ (ψ k) p v = Φ' (φ (ns k) p) * fderiv ℝ (φ (ns k)) p v := by
    have hd1 : HasDerivAt Φ (Φ' (φ (ns k) p)) (φ (ns k) p) :=
      hasDerivAt_truncPower hM hs (φ (ns k) p)
    have hd2 : HasFDerivAt (φ (ns k)) (fderiv ℝ (φ (ns k)) p) p :=
      ((hφ (ns k)).1.differentiable one_ne_zero p).hasFDerivAt
    have hcomp : HasFDerivAt (ψ k) (Φ' (φ (ns k) p) • fderiv ℝ (φ (ns k)) p) p :=
      hd1.comp_hasFDerivAt p hd2
    rw [hcomp.fderiv]
    simp [smul_eq_mul]
  refine
    { aestronglyMeasurable_val := hval_asm
      aestronglyMeasurable_grad := hga_asm
      integrable_sq := hint_val_sq
      integrable_grad_sq := hint_ga_sq
      zero_outside := fun p hp => by
        obtain ⟨hu_out, hdu_out⟩ := hu.zero_outside p hp
        rw [hu_out, hdu_out, Real.zero_rpow (by linarith)]
        simp [smul3, zero3]
      approx := ⟨ψ, hψ_test, ?_, fun a => ?_⟩ }
  · have hup :
        Tendsto (fun k => L ^ 2 * ∫ p : Space3, (φ (ns k) p - u p) ^ 2) atTop (𝓝 0) := by
      simpa using (hv.comp hns_top).const_mul (L ^ 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hup
    have hilhs := sq_sub_integrable3 (hψ_test k).1.continuous.aestronglyMeasurable hval_asm
      (hψ_test k).integrable_sq hint_val_sq
    rw [← integral_const_mul]
    refine integral_mono hilhs ((hdiff_int (ns k)).const_mul (L ^ 2)) (fun p => ?_)
    dsimp only [ψ]
    rw [← hΦ_eq_u p]
    have hlip := abs_truncPower_sub_le hM hs (φ (ns k) p) (u p)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    exact hsq
  · have hdct :
        Tendsto (fun k => ∫ p : Space3, (Φ' (φ (ns k) p) - Φ' (u p)) ^ 2 * (coord3 a (du p)) ^ 2)
          atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ p : Space3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun p => (2 * L) ^ 2 * (coord3 a (du p)) ^ 2)
        (fun k => (((hΦ'_cont.comp (hφ (ns k)).1.continuous).aestronglyMeasurable.sub
          (hΦ'_cont.comp_aestronglyMeasurable hu.aestronglyMeasurable_val)).pow 2).mul
          ((hu.aestronglyMeasurable_grad a).pow 2))
        ((hu.integrable_grad_sq a).const_mul ((2 * L) ^ 2))
        (fun k => ae_of_all _ (fun p => ?_))
        (?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        obtain ⟨ha0, ha1⟩ := truncPowerDeriv_bounds hM hs (φ (ns k) p)
        obtain ⟨hb0, hb1⟩ := truncPowerDeriv_bounds hM hs (u p)
        have hsub : |Φ' (φ (ns k) p) - Φ' (u p)| ≤ 2 * L := by
          calc
            |Φ' (φ (ns k) p) - Φ' (u p)| ≤ |Φ' (φ (ns k) p)| + |Φ' (u p)| := abs_sub _ _
            _ = Φ' (φ (ns k) p) + Φ' (u p) := by rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
            _ ≤ 2 * L := by linarith
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
        rw [sq_abs] at hsq
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · filter_upwards [hae_conv] with p hp
        have hc := (hΦ'_cont.tendsto (u p)).comp hp
        simpa using ((hc.sub_const (Φ' (u p))).pow 2).mul_const ((coord3 a (du p)) ^ 2)
    have hup :
        Tendsto (fun k =>
          2 * L ^ 2 * (∫ p : Space3,
            (coord3 a (spaceGrad (φ (ns k)) p) - coord3 a (du p)) ^ 2) +
          2 * (∫ p : Space3, (Φ' (φ (ns k) p) - Φ' (u p)) ^ 2 * (coord3 a (du p)) ^ 2))
          atTop (𝓝 0) := by
      simpa using (((hg a).comp hns_top).const_mul (2 * L ^ 2)).add (hdct.const_mul 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hup
    have hmφ : AEStronglyMeasurable (fun p => coord3 a (spaceGrad (φ (ns k)) p)) volume := by
      simpa [coord3_spaceGrad] using
        ((hφ (ns k)).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
    have hiφ_sq : Integrable (fun p => (coord3 a (spaceGrad (φ (ns k)) p)) ^ 2) := by
      simpa [coord3_spaceGrad] using (hφ (ns k)).integrable_fderiv_sq (unitAxis3 a)
    have hig := sq_sub_integrable3 hmφ (hu.aestronglyMeasurable_grad a) hiφ_sq (hu.integrable_grad_sq a)
    have hidct :
        Integrable (fun p => (Φ' (φ (ns k) p) - Φ' (u p)) ^ 2 * (coord3 a (du p)) ^ 2) := by
      refine ((hu.integrable_grad_sq a).const_mul ((2 * L) ^ 2)).mono'
        ((((hΦ'_cont.comp (hφ (ns k)).1.continuous).aestronglyMeasurable.sub
          (hΦ'_cont.comp_aestronglyMeasurable hu.aestronglyMeasurable_val)).pow 2).mul
          ((hu.aestronglyMeasurable_grad a).pow 2))
        (ae_of_all _ (fun p => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      obtain ⟨ha0, ha1⟩ := truncPowerDeriv_bounds hM hs (φ (ns k) p)
      obtain ⟨hb0, hb1⟩ := truncPowerDeriv_bounds hM hs (u p)
      have hsub : |Φ' (φ (ns k) p) - Φ' (u p)| ≤ 2 * L := by
        calc
          |Φ' (φ (ns k) p) - Φ' (u p)| ≤ |Φ' (φ (ns k) p)| + |Φ' (u p)| := abs_sub _ _
          _ = Φ' (φ (ns k) p) + Φ' (u p) := by rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
          _ ≤ 2 * L := by linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
      rw [sq_abs] at hsq
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hmψ : AEStronglyMeasurable (fun p => coord3 a (spaceGrad (ψ k) p)) volume := by
      simpa [coord3_spaceGrad] using
        ((hψ_test k).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
    have hiψ_sq : Integrable (fun p => (coord3 a (spaceGrad (ψ k) p)) ^ 2) := by
      simpa [coord3_spaceGrad] using (hψ_test k).integrable_fderiv_sq (unitAxis3 a)
    have hilhs := sq_sub_integrable3 hmψ (hga_asm a) hiψ_sq (hint_ga_sq a)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hig.const_mul (2 * L ^ 2)) (hidct.const_mul 2)]
    refine integral_mono hilhs ((hig.const_mul (2 * L ^ 2)).add (hidct.const_mul 2)) (fun p => ?_)
    dsimp only
    rw [coord3_spaceGrad, hψ_grad k p (unitAxis3 a), ← coord3_spaceGrad, coord3_smul3, ← hΦ'_eq_u p]
    obtain ⟨ha0, ha1⟩ := truncPowerDeriv_bounds hM hs (φ (ns k) p)
    have hsqL : (Φ' (φ (ns k) p)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ ha0 ha1 2
    have hmul := mul_le_mul_of_nonneg_right hsqL
      (sq_nonneg (coord3 a (spaceGrad (φ (ns k)) p) - coord3 a (du p)))
    nlinarith [sq_nonneg (Φ' (φ (ns k) p) * (coord3 a (spaceGrad (φ (ns k)) p) - coord3 a (du p)) -
      (Φ' (φ (ns k) p) - Φ' (u p)) * coord3 a (du p))]

/-! ### Explicit non-vacuity witness on the open 3D unit cube `(0, 1)³` -/

/-- The open three-dimensional unit cube `(0, 1) × (0, 1) × (0, 1) ⊂ ℝ³`. -/
def unitCube3 : Set Space3 :=
  Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)

lemma isOpen_unitCube3 : IsOpen unitCube3 :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

lemma isBounded_unitCube3 : Bornology.IsBounded unitCube3 :=
  Bornology.IsBounded.prod (Metric.isBounded_Ioo 0 1)
    (Bornology.IsBounded.prod (Metric.isBounded_Ioo 0 1) (Metric.isBounded_Ioo 0 1))

/-- $C^1(\mathbb{R})$ compactly supported polynomial bump on `[1/4, 3/4] ⊂ (0, 1)`. -/
def quarticBump1D (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 0
  else if t ≤ 3 / 4 then (t - 1 / 4) ^ 2 * (3 / 4 - t) ^ 2
  else 0

private lemma quarticBump1D_of_le {t : ℝ} (h : t ≤ 1 / 4) : quarticBump1D t = 0 := by
  have hc : (t ≤ 1 / 4) = True := eq_true h
  unfold quarticBump1D; simp only [hc, ↓reduceIte]

private lemma quarticBump1D_of_mid {t : ℝ} (h1 : 1 / 4 < t) (h2 : t ≤ 3 / 4) :
    quarticBump1D t = (t - 1 / 4) ^ 2 * (3 / 4 - t) ^ 2 := by
  unfold quarticBump1D; split_ifs <;> first | rfl | linarith

private lemma quarticBump1D_of_gt {t : ℝ} (h : 3 / 4 < t) : quarticBump1D t = 0 := by
  unfold quarticBump1D; split_ifs <;> first | rfl | linarith

private lemma contDiff_quarticBump1D : ContDiff ℝ 1 quarticBump1D := by
  let d : ℝ → ℝ := fun t =>
    if t ≤ 1 / 4 then 0
    else if t ≤ 3 / 4 then 2 * (t - 1 / 4) * (3 / 4 - t) ^ 2 - 2 * (t - 1 / 4) ^ 2 * (3 / 4 - t)
    else 0
  have hd_le {t : ℝ} (h : t ≤ 1 / 4) : d t = 0 := by
    have hc : (t ≤ 1 / 4) = True := eq_true h
    dsimp only [d]; simp only [hc, ↓reduceIte]
  have hd_mid {t : ℝ} (h1 : 1 / 4 < t) (h2 : t ≤ 3 / 4) :
      d t = 2 * (t - 1 / 4) * (3 / 4 - t) ^ 2 - 2 * (t - 1 / 4) ^ 2 * (3 / 4 - t) := by
    dsimp only [d]; split_ifs <;> first | rfl | linarith
  have hd_gt {t : ℝ} (h : 3 / 4 < t) : d t = 0 := by
    dsimp only [d]; split_ifs <;> first | rfl | linarith
  have hd_cont : Continuous d := by
    have h1 : Continuous (fun t : ℝ =>
        if t ≤ 1 / 4 then (0 : ℝ)
        else 2 * (t - 1 / 4) * (3 / 4 - t) ^ 2 - 2 * (t - 1 / 4) ^ 2 * (3 / 4 - t)) := by
      refine Continuous.if_le continuous_const (by continuity) continuous_id continuous_const
        (fun t ht => ?_)
      subst ht; ring
    have heq : d = fun t : ℝ =>
        if t ≤ 3 / 4 then
          (if t ≤ 1 / 4 then (0 : ℝ)
           else 2 * (t - 1 / 4) * (3 / 4 - t) ^ 2 - 2 * (t - 1 / 4) ^ 2 * (3 / 4 - t))
        else 0 := by
      ext t; dsimp only [d]; split_ifs <;> rfl
    rw [heq]
    refine Continuous.if_le h1 continuous_const continuous_id continuous_const (fun t ht => ?_)
    subst ht; norm_num
  have hpoly_d (x : ℝ) :
      HasDerivAt (fun t : ℝ => (t - 1 / 4) ^ 2 * (3 / 4 - t) ^ 2)
        (2 * (x - 1 / 4) * (3 / 4 - x) ^ 2 - 2 * (x - 1 / 4) ^ 2 * (3 / 4 - x)) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t - 1 / 4) ^ 2) (2 * (x - 1 / 4)) x := by
      have hr := ((hasDerivAt_id' x).sub_const (1 / 4 : ℝ)).pow 2
      exact hr.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => (3 / 4 - t) ^ 2) (-2 * (3 / 4 - x)) x := by
      have hr := ((hasDerivAt_const x (3 / 4 : ℝ)).sub (hasDerivAt_id' x)).pow 2
      exact hr.congr_deriv (by simp only [Pi.sub_apply]; ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hderiv (x : ℝ) : HasDerivAt quarticBump1D (d x) x := by
    by_cases hlt1 : x < 1 / 4
    · have hev : quarticBump1D =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt1] with t ht
        exact quarticBump1D_of_le (le_of_lt ht)
      rw [hd_le hlt1.le]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    push Not at hlt1
    rcases eq_or_lt_of_le hlt1 with rfl | hgt1
    · rw [hd_le le_rfl]
      have hL : HasDerivWithinAt quarticBump1D 0 (Iic (1 / 4)) (1 / 4) :=
        (hasDerivWithinAt_const (1 / 4) (Iic (1 / 4)) (0 : ℝ)).congr
          (fun t ht => quarticBump1D_of_le ht)
          (quarticBump1D_of_le le_rfl)
      have hR : HasDerivWithinAt quarticBump1D 0 (Icc (1 / 4) (3 / 4)) (1 / 4) := by
        have hp := (hpoly_d (1 / 4)).congr_deriv (by ring :
          2 * ((1 / 4 : ℝ) - 1 / 4) * (3 / 4 - 1 / 4) ^ 2 -
            2 * ((1 / 4 : ℝ) - 1 / 4) ^ 2 * (3 / 4 - 1 / 4) = 0)
        refine hp.hasDerivWithinAt.congr (fun t ht => ?_) (by rw [quarticBump1D_of_le le_rfl]; ring)
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · rw [quarticBump1D_of_le le_rfl]; ring
        · exact quarticBump1D_of_mid hgt ht.2
      have hunion : Iic (1 / 4 : ℝ) ∪ Icc (1 / 4) (3 / 4) = Iic (3 / 4) := by
        ext t; simp only [mem_union, mem_Iic, mem_Icc]
        exact ⟨fun h => by rcases h with h | ⟨_, h⟩ <;> linarith,
          fun h => (le_total t (1 / 4)).imp id (fun h1 => ⟨h1, h⟩)⟩
      have hc := hL.union hR
      rw [hunion] at hc
      exact hc.hasDerivAt (Iic_mem_nhds (by norm_num))
    · by_cases hlt3 : x < 3 / 4
      · have hev : quarticBump1D =ᶠ[𝓝 x] fun t => (t - 1 / 4) ^ 2 * (3 / 4 - t) ^ 2 := by
          filter_upwards [Ioo_mem_nhds hgt1 hlt3] with t ht
          exact quarticBump1D_of_mid ht.1 ht.2.le
        rw [hd_mid hgt1 hlt3.le]
        exact (hpoly_d x).congr_of_eventuallyEq hev
      push Not at hlt3
      rcases eq_or_lt_of_le hlt3 with rfl | hgt3
      · have hd3 : d (3 / 4) = 0 := by rw [hd_mid (by norm_num) le_rfl]; ring
        rw [hd3]
        have h3_val : quarticBump1D (3 / 4) = 0 := by
          rw [quarticBump1D_of_mid (by norm_num) le_rfl]; ring
        have hL : HasDerivWithinAt quarticBump1D 0 (Icc (1 / 4) (3 / 4)) (3 / 4) := by
          have hp := (hpoly_d (3 / 4)).congr_deriv (by ring :
            2 * ((3 / 4 : ℝ) - 1 / 4) * (3 / 4 - 3 / 4) ^ 2 -
              2 * ((3 / 4 : ℝ) - 1 / 4) ^ 2 * (3 / 4 - 3 / 4) = 0)
          refine hp.hasDerivWithinAt.congr (fun t ht => ?_) (by rw [h3_val]; ring)
          rcases eq_or_lt_of_le ht.1 with rfl | hgt
          · rw [quarticBump1D_of_le le_rfl]; ring
          · exact quarticBump1D_of_mid hgt ht.2
        have hR : HasDerivWithinAt quarticBump1D 0 (Ici (3 / 4)) (3 / 4) := by
          refine (hasDerivWithinAt_const (3 / 4) (Ici (3 / 4)) (0 : ℝ)).congr (fun t ht => ?_) h3_val
          rcases eq_or_lt_of_le ht.out with rfl | hgt
          · exact h3_val
          · exact quarticBump1D_of_gt hgt
        have hunion : Icc (1 / 4 : ℝ) (3 / 4) ∪ Ici (3 / 4) = Ici (1 / 4) := by
          ext t; simp only [mem_union, mem_Icc, mem_Ici]
          exact ⟨fun h => by rcases h with ⟨h, _⟩ | h <;> linarith,
            fun h => (le_total t (3 / 4)).imp (fun h2 => ⟨h, h2⟩) id⟩
        have hc := hL.union hR
        rw [hunion] at hc
        exact hc.hasDerivAt (Ici_mem_nhds (by norm_num))
      · have hev : quarticBump1D =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt3] with t ht
          exact quarticBump1D_of_gt ht
        rw [hd_gt hgt3]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hderiv x).differentiableAt, ?_⟩
  have heq : deriv quarticBump1D = d := funext (fun x => (hderiv x).deriv)
  rwa [heq]

/-- Explicit nontrivial nonnegative witness in `MemH1Zero3 unitCube3` proving non-vacuity of our
three-dimensional Sobolev space on bounded open domains. -/
theorem exists_positive_memH1Zero3_unitCube3 :
    ∃ (u : Space3 → ℝ) (du : Space3 → Space3),
      IsOpen unitCube3 ∧ Bornology.IsBounded unitCube3 ∧
      MemH1Zero3 unitCube3 u du ∧
      (∀ p, 0 ≤ u p) ∧ (∀ p, u p ≤ 1) ∧ 0 < u (1 / 2, 1 / 2, 1 / 2) := by
  let u : Space3 → ℝ := fun p => quarticBump1D p.1 * quarticBump1D p.2.1 * quarticBump1D p.2.2
  have hu_c1 : ContDiff ℝ 1 u :=
    ((contDiff_quarticBump1D.comp contDiff_fst).mul
      (contDiff_quarticBump1D.comp (contDiff_fst.comp contDiff_snd))).mul
      (contDiff_quarticBump1D.comp (contDiff_snd.comp contDiff_snd))
  have hsupp_1d : Function.support quarticBump1D ⊆ Icc (1 / 4 : ℝ) (3 / 4) := by
    intro t ht
    rw [Function.mem_support] at ht
    by_contra hnot
    rw [mem_Icc, not_and_or] at hnot
    rcases hnot with h1 | h2
    · push Not at h1; exact ht (quarticBump1D_of_le h1.le)
    · push Not at h2; exact ht (quarticBump1D_of_gt h2)
  let K : Set Space3 := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (1 / 4 : ℝ) (3 / 4))
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hsupp_u : Function.support u ⊆ K := by
    intro p hp
    rw [Function.mem_support] at hp
    have h1 : quarticBump1D p.1 ≠ 0 := fun h0 => hp (by simp [u, h0])
    have h2 : quarticBump1D p.2.1 ≠ 0 := fun h0 => hp (by simp [u, h0])
    have h3 : quarticBump1D p.2.2 ≠ 0 := fun h0 => hp (by simp [u, h0])
    exact ⟨hsupp_1d h1, hsupp_1d h2, hsupp_1d h3⟩
  have htsupp : tsupport u ⊆ unitCube3 := by
    refine (closure_minimal hsupp_u hK_closed).trans ?_
    rintro ⟨x, y, z⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have htest : IsTestFunction3 unitCube3 u :=
    ⟨hu_c1, HasCompactSupport.of_support_subset_isCompact hK_compact hsupp_u, htsupp⟩
  have h1d_bounds (t : ℝ) : 0 ≤ quarticBump1D t ∧ quarticBump1D t ≤ 1 := by
    unfold quarticBump1D
    split_ifs with h1 h2
    · exact ⟨le_rfl, by norm_num⟩
    · push Not at h1
      refine ⟨by positivity, ?_⟩
      have ha : (t - 1 / 4) ^ 2 ≤ 1 := by nlinarith
      have hb : (3 / 4 - t) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (t - 1 / 4), sq_nonneg (3 / 4 - t)]
    · exact ⟨le_rfl, by norm_num⟩
  refine ⟨u, spaceGrad u, isOpen_unitCube3, isBounded_unitCube3, htest.memH1Zero3,
    fun p => mul_nonneg (mul_nonneg (h1d_bounds p.1).1 (h1d_bounds p.2.1).1) (h1d_bounds p.2.2).1,
    fun p => ?_, ?_⟩
  · have h12 : quarticBump1D p.1 * quarticBump1D p.2.1 ≤ 1 :=
      (mul_le_of_le_one_right (h1d_bounds p.1).1 (h1d_bounds p.2.1).2).trans (h1d_bounds p.1).2
    exact (mul_le_of_le_one_right
      (mul_nonneg (h1d_bounds p.1).1 (h1d_bounds p.2.1).1) (h1d_bounds p.2.2).2).trans h12
  · dsimp only [u, quarticBump1D]
    norm_num

end

end TruthMines.ThreeDimDirichletEigenvalueRatios
