module

public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.Causality
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.Circularity
public import TruthMines.Results.WeylBlackLens.Statement.Exterior
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Timelikeness of the Killing span (`det G < 0`) and global orbit manifold with horizon boundary

Formalizes §§3.5–3.6 of the smooth manifold-to-Weyl bridge `B1`:

1. Schur-complement Gram identity `det G = g(X, X) * det λ` and exact link to
   `WeylBlackLens.Weyl.lapseSq` and `WeylBlackLens.Weyl.TimeSlices` (`G⁻¹ 0 0 = 1 / g(X, X) < 0`).
2. Explicit smooth extension of the shift vector `ω = λ⁻¹ g(T, Φ)` and `N = g(X, X)` across
   both circle axes (`p²` cancellation) and torus fixed points (`p², q²` cancellation).
3. Integrability `τ ∧ dτ = 0` deduced from 5D vacuum circularity `K₀^♭ ∧ K₁^♭ ∧ K₂^♭ ∧ dK_i^♭ = 0`.
4. Frobenius-leaf invariance of the null locus `Z = {N = 0}` via `d(N / f)|_{ker τ} = 0`,
   Killing-momentum transverse crossing `τ(k) = g(T, k) < 0`, and global timelikeness `N < 0`
   yielding `det G < 0` on regular interior orbits `E \ A`.
5. Global stationary orbit manifold `N₄ = E / ℝ_ξ ≃ₜ Slice` (injectivity, closedness, surjectivity,
   homeomorphism) and horizon collar injectivity via compactness bracketing (§3.6).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Matrix
open scoped Manifold ContDiff Real

namespace TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace

noncomputable section

open TruthMines.Core.Geometry.Lorentzian

/-! ## 1. Schur-complement Killing Gram identities and `WeylBlackLens` lapse link (§3.5) -/

section KillingGram

/-- Extract the `2×2` axial block `λ_{ab} = G_{a+1, b+1}` from a `3×3` Killing Gram matrix `G`. -/
def axialBlock (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => G a.succ b.succ

/-- Extract the `2`-vector of mixed stationary-axial inner products `b_a = G_{0, a+1}`. -/
def mixedVec (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 2 → ℝ :=
  fun a => G 0 a.succ

/-- Shift vector `ω = λ⁻¹ b` defining the axially orthogonal stationary vector
`X = T - ω₀ Φ₁ - ω₁ Φ₂`. -/
def shiftVec (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 2 → ℝ :=
  (axialBlock G)⁻¹ *ᵥ mixedVec G

/-- Squared norm `N = g(X, X) = G₀₀ - b · (λ⁻¹ b)` of the axially orthogonal vector `X`. -/
def orthNormSq (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  G 0 0 - mixedVec G ⬝ᵥ shiftVec G

/-- Coordinate vector `![1, -ω₀, -ω₁]` representing `X = T - ω₀ Φ₁ - ω₁ Φ₂` in the
`(T, Φ₁, Φ₂)` basis. -/
def orthVec (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![1, -shiftVec G 0, -shiftVec G 1]

/-- For symmetric `G` with invertible axial block `λ`, `X = T - ωᵃ Φ_a` is orthogonal to both
axial directions and has squared norm `orthNormSq G`. -/
theorem orthVec_properties (G : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : G.IsSymm)
    (hDet : (axialBlock G).det ≠ 0) :
    (G *ᵥ orthVec G) 1 = 0 ∧
    (G *ᵥ orthVec G) 2 = 0 ∧
    orthVec G ⬝ᵥ (G *ᵥ orthVec G) = orthNormSq G := by
  have hG10 : G 1 0 = G 0 1 := congrFun (congrFun hSymm 0) 1
  have hG20 : G 2 0 = G 0 2 := congrFun (congrFun hSymm 0) 2
  have hmul : axialBlock G *ᵥ shiftVec G = mixedVec G := by
    unfold shiftVec
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDet),
        Matrix.one_mulVec]
  have h1 : (axialBlock G *ᵥ shiftVec G) 0 = G 0 1 := by simpa [mixedVec] using congrFun hmul 0
  have h2 : (axialBlock G *ᵥ shiftVec G) 1 = G 0 2 := by simpa [mixedVec] using congrFun hmul 1
  have heq1 : (G *ᵥ orthVec G) 1 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, orthVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hG10]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, axialBlock, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h1
    linarith
  have heq2 : (G *ᵥ orthVec G) 2 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, orthVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hG20]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, axialBlock, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h2
    linarith
  refine ⟨heq1, heq2, ?_⟩
  simp only [dotProduct, Fin.sum_univ_three, heq1, heq2, mul_zero, add_zero]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, orthVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, orthNormSq,
    mixedVec, Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

/-- Schur-complement determinant formula (§3.5):
`det G = g(X, X) * det λ` for every symmetric `3×3` Killing Gram matrix with invertible `λ`. -/
theorem det_gram_eq_mul (G : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : G.IsSymm)
    (hDet : (axialBlock G).det ≠ 0) :
    G.det = orthNormSq G * (axialBlock G).det := by
  have h10 : G 1 0 = G 0 1 := congrFun (congrFun hSymm 0) 1
  have h20 : G 2 0 = G 0 2 := congrFun (congrFun hSymm 0) 2
  have h21 : G 2 1 = G 1 2 := congrFun (congrFun hSymm 1) 2
  have hinv : (axialBlock G)⁻¹ = ((axialBlock G).det)⁻¹ • !![G 2 2, -G 1 2; -G 2 1, G 1 1] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [axialBlock, h21]
  have hω0 : shiftVec G 0 = (G 2 2 * G 0 1 - G 1 2 * G 0 2) / (axialBlock G).det := by
    unfold shiftVec
    rw [hinv, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mixedVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    field_simp [hDet]
    ring
  have hω1 : shiftVec G 1 = (-G 2 1 * G 0 1 + G 1 1 * G 0 2) / (axialBlock G).det := by
    unfold shiftVec
    rw [hinv, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mixedVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    field_simp [hDet]
  have hlam : (axialBlock G).det = G 1 1 * G 2 2 - G 1 2 * G 2 1 := by
    rw [Matrix.det_fin_two]; rfl
  rw [Matrix.det_fin_three, orthNormSq]
  simp only [dotProduct, Fin.sum_univ_two, mixedVec, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [hω0, hω1, h10, h20, h21]
  rw [h21] at hlam
  field_simp [hDet]
  rw [hlam]
  ring

/-- §3.5 Positivity of the area function `W = -det G` on regular interior orbits:
if `0 < det λ` (§3.2) and `g(X, X) < 0` (§3.5), then `det G < 0` and `W = -det G > 0`. -/
theorem det_gram_neg_of_timelike_and_axial (G : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : G.IsSymm)
    (hLam : 0 < (axialBlock G).det) (hN : orthNormSq G < 0) :
    G.det < 0 ∧ 0 < -G.det := by
  have hdet := det_gram_eq_mul G hSymm hLam.ne'
  constructor
  · rw [hdet]; exact mul_neg_of_neg_of_pos hN hLam
  · rw [hdet]; nlinarith

/-- Direct link to `WeylBlackLens.Weyl.lapseSq` and `Weyl.TimeSlices.temporal`:
for symmetric `G` with `0 < det λ` and `N = orthNormSq G < 0`,
`(G⁻¹) 0 0 = N⁻¹ < 0` and `-(G⁻¹ 0 0)⁻¹ = -N > 0`. -/
theorem inverse_gram_zero_zero_eq_inv_orthNormSq (G : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : G.IsSymm)
    (hLam : 0 < (axialBlock G).det) (hN : orthNormSq G < 0) :
    G⁻¹ 0 0 = (orthNormSq G)⁻¹ ∧ G⁻¹ 0 0 < 0 ∧ -(G⁻¹ 0 0)⁻¹ = -orthNormSq G := by
  have hGdet : G.det = orthNormSq G * (axialBlock G).det := det_gram_eq_mul G hSymm hLam.ne'
  have hGne : G.det ≠ 0 := by rw [hGdet]; exact mul_ne_zero hN.ne hLam.ne'
  have h00 : G⁻¹ 0 0 = (orthNormSq G)⁻¹ := by
    have hcol : G⁻¹ *ᵥ (G *ᵥ orthVec G) = orthVec G := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hGne),
          Matrix.one_mulVec]
    obtain ⟨h1, h2, hdot⟩ := orthVec_properties G hSymm hLam.ne'
    have h0 : (G *ᵥ orthVec G) 0 = orthNormSq G := by
      simp only [dotProduct, Fin.sum_univ_three, h1, h2, mul_zero, add_zero] at hdot
      simp only [orthVec, Matrix.cons_val_zero, one_mul] at hdot
      exact hdot
    have hrow0 : (∑ j : Fin 3, G⁻¹ 0 j * (G *ᵥ orthVec G) j) = orthVec G 0 := congrFun hcol 0
    rw [Fin.sum_univ_three, h0, h1, h2] at hrow0
    simp only [mul_zero, add_zero, orthVec, Matrix.cons_val_zero] at hrow0
    exact eq_inv_of_mul_eq_one_left hrow0
  refine ⟨h00, ?_, ?_⟩
  · rw [h00]; exact inv_neg''.mpr hN
  · rw [h00, inv_inv]

/-- Direct link to `WeylBlackLens.Weyl.TimeSlices.spatial`:
if the `2×2` axial block `λ` is positive semidefinite, then every purely axial vector
`v : Fin 3 → ℝ` with `v 0 = 0` satisfies `0 ≤ v ⬝ᵥ G *ᵥ v`. -/
theorem spatial_nonneg_of_axial_posSemidef (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hPos : ∀ c : Fin 2 → ℝ, 0 ≤ c ⬝ᵥ axialBlock G *ᵥ c) :
    ∀ v : Fin 3 → ℝ, v 0 = 0 → 0 ≤ v ⬝ᵥ G *ᵥ v := by
  intro v hv0
  let c : Fin 2 → ℝ := fun a => v a.succ
  have heq : v ⬝ᵥ G *ᵥ v = c ⬝ᵥ axialBlock G *ᵥ c := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, hv0,
      zero_mul, mul_zero, zero_add, c, axialBlock, Matrix.of_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
  rw [heq]
  exact hPos c

end KillingGram

/-! ## 2. Smooth extension of `ω`, `X`, and `N` across axes and torus fixed points (§3.5) -/

section AxisSmoothExtension

/-- Near a circle axis (`p = 0`), the `p²` factors cancel identically in `λ⁻¹ g(T, Φ)`,
yielding explicit smooth formulas for `ω = (ω₁, ω₂)` and `N = g(X, X)` with positive
denominator `a * c - p² * b² > 0` across `p = 0` (§3.5). -/
theorem circle_axis_smooth_shift (p a b c d e : ℝ) (hp : p ≠ 0)
    (hden : a * c - p ^ 2 * b ^ 2 ≠ 0) :
    let lam : Matrix (Fin 2) (Fin 2) ℝ := !![p ^ 2 * a, p ^ 2 * b; p ^ 2 * b, c]
    let v : Fin 2 → ℝ := ![p ^ 2 * d, e]
    lam.det = p ^ 2 * (a * c - p ^ 2 * b ^ 2) ∧
    lam⁻¹ *ᵥ v = ![(c * d - b * e) / (a * c - p ^ 2 * b ^ 2),
                 (a * e - p ^ 2 * b * d) / (a * c - p ^ 2 * b ^ 2)] := by
  intro lam v
  have hdet : lam.det = p ^ 2 * (a * c - p ^ 2 * b ^ 2) := by
    simp [lam, Matrix.det_fin_two]; ring
  refine ⟨hdet, ?_⟩
  have hinv : lam⁻¹ = (lam.det)⁻¹ • !![c, -(p ^ 2 * b); -(p ^ 2 * b), p ^ 2 * a] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]; simp [lam]
  ext i
  fin_cases i
  · change (lam⁻¹ *ᵥ v) 0 = (c * d - b * e) / (a * c - p ^ 2 * b ^ 2)
    rw [hinv, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    rw [hdet]
    field_simp [hp, hden]
    ring
  · change (lam⁻¹ *ᵥ v) 1 = (a * e - p ^ 2 * b * d) / (a * c - p ^ 2 * b ^ 2)
    rw [hinv, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    rw [hdet]
    field_simp [hp, hden]
    ring

/-- Near a full torus fixed point (`p = 0, q = 0`), both `p²` and `q²` cancel identically in
`λ⁻¹ g(T, Φ)`, giving explicit smooth formulas across the corner (§3.5). -/
theorem torus_fixed_smooth_shift (p q a b c d e : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hden : a * c - p ^ 2 * q ^ 2 * b ^ 2 ≠ 0) :
    let lam : Matrix (Fin 2) (Fin 2) ℝ := !![p ^ 2 * a, p ^ 2 * q ^ 2 * b; p ^ 2 * q ^ 2 * b, q ^ 2 * c]
    let v : Fin 2 → ℝ := ![p ^ 2 * d, q ^ 2 * e]
    lam.det = p ^ 2 * q ^ 2 * (a * c - p ^ 2 * q ^ 2 * b ^ 2) ∧
    lam⁻¹ *ᵥ v = ![(c * d - q ^ 2 * b * e) / (a * c - p ^ 2 * q ^ 2 * b ^ 2),
                 (a * e - p ^ 2 * b * d) / (a * c - p ^ 2 * q ^ 2 * b ^ 2)] := by
  intro lam v
  have hdet : lam.det = p ^ 2 * q ^ 2 * (a * c - p ^ 2 * q ^ 2 * b ^ 2) := by
    simp [lam, Matrix.det_fin_two]; ring
  refine ⟨hdet, ?_⟩
  have hinv : lam⁻¹ = (lam.det)⁻¹ • !![q ^ 2 * c, -(p ^ 2 * q ^ 2 * b);
      -(p ^ 2 * q ^ 2 * b), p ^ 2 * a] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]; simp [lam]
  ext i
  fin_cases i
  · change (lam⁻¹ *ᵥ v) 0 = (c * d - q ^ 2 * b * e) / (a * c - p ^ 2 * q ^ 2 * b ^ 2)
    rw [hinv, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    rw [hdet]
    field_simp [hp, hq, hden]
    ring
  · change (lam⁻¹ *ᵥ v) 1 = (a * e - p ^ 2 * b * d) / (a * c - p ^ 2 * q ^ 2 * b ^ 2)
    rw [hinv, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    rw [hdet]
    field_simp [hp, hq, hden]
    ring

end AxisSmoothExtension

/-! ## 3. Integrability `τ ∧ dτ = 0` and Frobenius-leaf invariance of `{N = 0}` (§3.5) -/

section FrobeniusNullLeaf

/-- The wedge 3-form `(τ ∧ dτ)(u, v, w) = τ(u) dτ(v, w) + τ(v) dτ(w, u) + τ(w) dτ(u, v)`. -/
def wedge3 {V : Type*} (τ : V → ℝ) (dτ : V → V → ℝ) (u v w : V) : ℝ :=
  τ u * dτ v w + τ v * dτ w u + τ w * dτ u v

/-- §3.5 Circularity implies `τ ∧ dτ = 0`:
if `τ` and the skew 2-form `dτ` are horizontal for `Φ₁, Φ₂` (`τ(Φ_a) = 0`, `dτ(Φ_a, ·) = 0`),
the axial Gram determinant `det(ω_{a+1}(Φ_{b+1})) ≠ 0`, and the circularity 5-form
`τ ∧ ω₁ ∧ ω₂ ∧ dτ` vanishes on `![Φ₁, Φ₂, u, v, w]`, then `(τ ∧ dτ)(u, v, w) = 0`. -/
theorem tau_wedge_dtau_eq_zero {V : Type*}
    (τ ω₁ ω₂ : V → ℝ) (dτ : V → V → ℝ) (hskew : ∀ x y, dτ x y = - dτ y x)
    (Φ₁ Φ₂ u v w : V)
    (hτ1 : τ Φ₁ = 0) (hτ2 : τ Φ₂ = 0)
    (hd1 : ∀ x, dτ Φ₁ x = 0) (hd2 : ∀ x, dτ Φ₂ x = 0)
    (hLamDet : (!![ω₁ Φ₁, ω₁ Φ₂; ω₂ Φ₁, ω₂ Φ₂] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0)
    (hCirc : wedge5 τ ω₁ ω₂ dτ ![Φ₁, Φ₂, u, v, w] = 0) :
    wedge3 τ dτ u v w = 0 := by
  have hd1r : ∀ x, dτ x Φ₁ = 0 := fun x => by rw [hskew, hd1, neg_zero]
  have hd2r : ∀ x, dτ x Φ₂ = 0 := fun x => by rw [hskew, hd2, neg_zero]
  let vec : Fin 5 → V := ![Φ₁, Φ₂, u, v, w]
  let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![ω₁ Φ₁, ω₁ Φ₂; ω₂ Φ₁, ω₂ Φ₂]
  have hval : wedge5 τ ω₁ ω₂ dτ vec = 2 * Λ.det * wedge3 τ dτ u v w := by
    unfold wedge5
    let good : Finset (Equiv.Perm (Fin 5)) :=
      Finset.univ.filter fun σ => (σ 1).val < 2 ∧ (σ 2).val < 2
    have hfin5_ge2 : ∀ x : Fin 5, 2 ≤ x.val → x ∈ ({2, 3, 4} : Finset (Fin 5)) := by
      intro x hx; fin_cases x <;> simp at hx ⊢
    have hfin5_lt2 : ∀ x : Fin 5, x.val < 2 → x = 0 ∨ x = 1 := by
      intro x hx; fin_cases x <;> simp at hx ⊢
    have hzero_bad : ∀ σ : Equiv.Perm (Fin 5), σ ∉ good →
        (Equiv.Perm.sign σ : ℝ) * τ (vec (σ 0)) * ω₁ (vec (σ 1)) * ω₂ (vec (σ 2)) *
          dτ (vec (σ 3)) (vec (σ 4)) = 0 := by
      intro σ hσ
      have hbad : (σ 0).val < 2 ∨ (σ 3).val < 2 ∨ (σ 4).val < 2 := by
        by_contra hnone
        push Not at hnone
        have hS : ({σ 0, σ 3, σ 4} : Finset (Fin 5)) ⊆ {2, 3, 4} := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hfin5_ge2 _ hnone.1
          · exact hfin5_ge2 _ hnone.2.1
          · exact hfin5_ge2 _ hnone.2.2
        have hcard3 : ({σ 0, σ 3, σ 4} : Finset (Fin 5)).card = 3 := by
          have h03 : σ 0 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
          have h04 : σ 0 ≠ σ 4 := fun h => absurd (σ.injective h) (by decide)
          have h34 : σ 3 ≠ σ 4 := fun h => absurd (σ.injective h) (by decide)
          simp [h03, h04, h34]
        have heq3 : ({σ 0, σ 3, σ 4} : Finset (Fin 5)) = {2, 3, 4} :=
          Finset.eq_of_subset_of_card_le hS (by rw [hcard3]; decide)
        have hlt2 : ∀ k : Fin 5, k ≠ 0 → k ≠ 3 → k ≠ 4 → (σ k).val < 2 := by
          intro k hk0 hk3 hk4
          by_contra hge
          push Not at hge
          have hmem : σ k ∈ ({2, 3, 4} : Finset (Fin 5)) := hfin5_ge2 (σ k) hge
          rw [← heq3] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h
          · exact hk0 (σ.injective h)
          · exact hk3 (σ.injective h)
          · exact hk4 (σ.injective h)
        exact hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hlt2 1 (by decide) (by decide) (by decide),
          hlt2 2 (by decide) (by decide) (by decide)⟩)
      rcases hbad with h0 | h3 | h4
      · rcases hfin5_lt2 (σ 0) h0 with h | h <;> simp [h, vec, hτ1, hτ2]
      · rcases hfin5_lt2 (σ 3) h3 with h | h <;> simp [h, vec, hd1, hd2]
      · rcases hfin5_lt2 (σ 4) h4 with h | h <;> simp [h, vec, hd1r, hd2r]
    rw [← Finset.sum_subset (Finset.subset_univ good) (fun σ _ hσ => hzero_bad σ hσ)]
    let emb : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) → Equiv.Perm (Fin 5) := fun ⟨ρ, τp⟩ =>
      { toFun := fun x =>
          match x with
          | ⟨1, _⟩ => ⟨(ρ 0).val, by omega⟩
          | ⟨2, _⟩ => ⟨(ρ 1).val, by omega⟩
          | ⟨0, _⟩ => ⟨(τp 0).val + 2, by omega⟩
          | ⟨3, _⟩ => ⟨(τp 1).val + 2, by omega⟩
          | ⟨4, _⟩ => ⟨(τp 2).val + 2, by omega⟩
        invFun := fun y =>
          if h : y.val < 2 then
            if ρ.symm ⟨y.val, h⟩ = 0 then 1 else 2
          else
            match τp.symm ⟨y.val - 2, by omega⟩ with
            | ⟨0, _⟩ => 0
            | ⟨1, _⟩ => 3
            | ⟨2, _⟩ => 4
        left_inv := fun x => by
          fin_cases x <;> simp only []
          · have hlt : ¬ ((τp 0).val + 2 < 2) := by omega
            have hsub : (⟨(τp 0).val + 2 - 2, by have := (τp 0).isLt; omega⟩ : Fin 3) = τp 0 :=
              Fin.ext (Nat.add_sub_cancel (τp 0).val 2)
            simp only [hlt, ↓reduceDIte, hsub, Equiv.symm_apply_apply]; rfl
          · have hlt : (ρ 0).val < 2 := (ρ 0).isLt
            simp [hlt]
          · have hlt : (ρ 1).val < 2 := (ρ 1).isLt
            simp [hlt]
          · have hlt : ¬ ((τp 1).val + 2 < 2) := by omega
            have hsub : (⟨(τp 1).val + 2 - 2, by have := (τp 1).isLt; omega⟩ : Fin 3) = τp 1 :=
              Fin.ext (Nat.add_sub_cancel (τp 1).val 2)
            simp only [hlt, ↓reduceDIte, hsub, Equiv.symm_apply_apply]; rfl
          · have hlt : ¬ ((τp 2).val + 2 < 2) := by omega
            have hsub : (⟨(τp 2).val + 2 - 2, by have := (τp 2).isLt; omega⟩ : Fin 3) = τp 2 :=
              Fin.ext (Nat.add_sub_cancel (τp 2).val 2)
            simp only [hlt, ↓reduceDIte, hsub, Equiv.symm_apply_apply]; rfl
        right_inv := fun y => by
          by_cases hy : y.val < 2
          · simp only [hy, ↓reduceDIte]
            cases hρ : ρ.symm ⟨y.val, hy⟩ using Fin.cases with
            | zero =>
                simp only [↓reduceIte]
                have hρ' := congrArg ρ hρ
                rw [Equiv.apply_symm_apply] at hρ'
                exact Fin.ext (congrArg Fin.val hρ').symm
            | succ j =>
                fin_cases j
                simp only [Fin.succ_ne_zero, ↓reduceIte]
                have hρ' := congrArg ρ hρ
                rw [Equiv.apply_symm_apply] at hρ'
                exact Fin.ext (congrArg Fin.val hρ').symm
          · simp only [hy, ↓reduceDIte]
            have hy2 : 2 ≤ y.val := by omega
            cases hτp : τp.symm ⟨y.val - 2, by omega⟩ using Fin.cases with
            | zero =>
                have hτ' := congrArg τp hτp
                rw [Equiv.apply_symm_apply] at hτ'
                have hv := congrArg Fin.val hτ'
                dsimp at hv
                apply Fin.ext; dsimp; omega
            | succ j =>
                fin_cases j
                · have hτ' := congrArg τp hτp
                  rw [Equiv.apply_symm_apply] at hτ'
                  have hv := congrArg Fin.val hτ'
                  dsimp at hv
                  apply Fin.ext; dsimp; omega
                · have hτ' := congrArg τp hτp
                  rw [Equiv.apply_symm_apply] at hτ'
                  have hv := congrArg Fin.val hτ'
                  dsimp at hv
                  apply Fin.ext; dsimp; omega }
    have hemb_inj : Function.Injective emb := by
      rintro ⟨ρ₁, τ₁⟩ ⟨ρ₂, τ₂⟩ heq
      ext x
      · fin_cases x
        · exact congrArg (fun σ => (σ 1).val) heq
        · exact congrArg (fun σ => (σ 2).val) heq
      · fin_cases x
        · have h : (τ₁ 0).val + 2 = (τ₂ 0).val + 2 := congrArg (fun σ => (σ 0).val) heq
          exact Nat.add_right_cancel h
        · have h : (τ₁ 1).val + 2 = (τ₂ 1).val + 2 := congrArg (fun σ => (σ 3).val) heq
          exact Nat.add_right_cancel h
        · have h : (τ₁ 2).val + 2 = (τ₂ 2).val + 2 := congrArg (fun σ => (σ 4).val) heq
          exact Nat.add_right_cancel h
    have hemb_img : Finset.univ.image emb = good := by
      ext σ
      simp only [Finset.mem_image, Finset.mem_univ, true_and, good, Finset.mem_filter]
      constructor
      · rintro ⟨⟨ρ, τp⟩, rfl⟩
        exact ⟨(ρ 0).isLt, (ρ 1).isLt⟩
      · rintro ⟨h1, h2⟩
        have hge2 : ∀ k : Fin 5, k ≠ 1 → k ≠ 2 → 2 ≤ (σ k).val := by
          intro k hk1 hk2
          by_contra hlt
          push Not at hlt
          have hS : ({σ 1, σ 2, σ k} : Finset (Fin 5)) ⊆ {0, 1} := by
            intro x hx
            have hxlt : x.val < 2 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            rcases hfin5_lt2 x hxlt with rfl | rfl <;> simp
          have hcard : ({σ 1, σ 2, σ k} : Finset (Fin 5)).card = 3 := by
            have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
            have h1k : σ 1 ≠ σ k := fun h => hk1 (σ.injective h).symm
            have h2k : σ 2 ≠ σ k := fun h => hk2 (σ.injective h).symm
            simp [h12, h1k, h2k]
          have hle := Finset.card_le_card hS
          rw [hcard] at hle; norm_num at hle
        have hρ_inj : Function.Injective
            (fun i : Fin 2 => if i = 0 then (⟨(σ 1).val, h1⟩ : Fin 2) else ⟨(σ 2).val, h2⟩) := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exfalso
            have hv : (σ 1).val = (σ 2).val := by simpa using congrArg Fin.val hij
            exact absurd (σ.injective (Fin.ext hv)) (by decide)
          · exfalso
            have hv : (σ 2).val = (σ 1).val := by simpa using congrArg Fin.val hij
            exact absurd (σ.injective (Fin.ext hv)) (by decide)
          · rfl
        let ρ : Equiv.Perm (Fin 2) :=
          Equiv.ofBijective _ ⟨hρ_inj, Finite.injective_iff_surjective.mp hρ_inj⟩
        let idx3 : Fin 3 → Fin 5 := ![0, 3, 4]
        have hidx3_ge : ∀ i : Fin 3, 2 ≤ (σ (idx3 i)).val := fun i => by
          fin_cases i <;> exact hge2 _ (by decide) (by decide)
        let f3 : Fin 3 → Fin 3 := fun i => ⟨(σ (idx3 i)).val - 2, by
          have := hidx3_ge i; omega⟩
        have hf3_inj : Function.Injective f3 := by
          intro i j hij
          have hi := hidx3_ge i
          have hj := hidx3_ge j
          have hv : (σ (idx3 i)).val = (σ (idx3 j)).val := by
            have := congrArg Fin.val hij; dsimp [f3] at this; omega
          have hidx := σ.injective (Fin.ext hv)
          fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hidx (by decide)
        let τp : Equiv.Perm (Fin 3) :=
          Equiv.ofBijective f3 ⟨hf3_inj, Finite.injective_iff_surjective.mp hf3_inj⟩
        refine ⟨(ρ, τp), ?_⟩
        ext x
        fin_cases x
        · have hge : 2 ≤ (σ 0).val := hidx3_ge 0
          exact Nat.sub_add_cancel hge
        · rfl
        · rfl
        · have hge : 2 ≤ (σ 3).val := hidx3_ge 1
          exact Nat.sub_add_cancel hge
        · have hge : 2 ≤ (σ 4).val := hidx3_ge 2
          exact Nat.sub_add_cancel hge
    have hsign : ∀ p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3),
        Equiv.Perm.sign (emb p) = Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 := by
      decide
    rw [← hemb_img, Finset.sum_image (fun x _ y _ h => hemb_inj h), Fintype.sum_prod_type]
    let v3 : Fin 3 → V := ![u, v, w]
    have htau_sum : ∀ ρ : Equiv.Perm (Fin 2),
        (∑ τp : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign (emb (ρ, τp)) : ℝ) *
            τ (vec (emb (ρ, τp) 0)) * ω₁ (vec (emb (ρ, τp) 1)) * ω₂ (vec (emb (ρ, τp) 2)) *
            dτ (vec (emb (ρ, τp) 3)) (vec (emb (ρ, τp) 4))) =
        ((Equiv.Perm.sign ρ : ℝ) * ω₁ (vec ⟨(ρ 0).val, by omega⟩) *
          ω₂ (vec ⟨(ρ 1).val, by omega⟩)) * (2 * wedge3 τ dτ u v w) := by
      intro ρ
      have hvec3 : ∀ j : Fin 3, vec ⟨j.val + 2, by omega⟩ = v3 j := fun j => by
        fin_cases j <;> rfl
      have h3sum : (∑ τp : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign τp : ℝ) * τ (v3 (τp 0)) * dτ (v3 (τp 1)) (v3 (τp 2))) =
          2 * wedge3 τ dτ u v w := by
        let p0 : Equiv.Perm (Fin 3) := 1
        let p1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        let p2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
        let p3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
        let p5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have huniv3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
            {p0, p1, p2, p3, p4, p5} := by decide
        rw [huniv3]
        simp only [Finset.sum_insert (by decide : p0 ∉ ({p1, p2, p3, p4, p5} : Finset _)),
          Finset.sum_insert (by decide : p1 ∉ ({p2, p3, p4, p5} : Finset _)),
          Finset.sum_insert (by decide : p2 ∉ ({p3, p4, p5} : Finset _)),
          Finset.sum_insert (by decide : p3 ∉ ({p4, p5} : Finset _)),
          Finset.sum_insert (by decide : p4 ∉ ({p5} : Finset _)),
          Finset.sum_singleton]
        have hs0 : Equiv.Perm.sign p0 = 1 := by decide
        have hs1 : Equiv.Perm.sign p1 = -1 := by decide
        have hs2 : Equiv.Perm.sign p2 = 1 := by decide
        have hs3 : Equiv.Perm.sign p3 = -1 := by decide
        have hs4 : Equiv.Perm.sign p4 = 1 := by decide
        have hs5 : Equiv.Perm.sign p5 = -1 := by decide
        rw [hs0, hs1, hs2, hs3, hs4, hs5]
        have hv00 : p0 0 = 0 := by decide
        have hv01 : p0 1 = 1 := by decide
        have hv02 : p0 2 = 2 := by decide
        have hv10 : p1 0 = 0 := by decide
        have hv11 : p1 1 = 2 := by decide
        have hv12 : p1 2 = 1 := by decide
        have hv20 : p2 0 = 1 := by decide
        have hv21 : p2 1 = 2 := by decide
        have hv22 : p2 2 = 0 := by decide
        have hv30 : p3 0 = 1 := by decide
        have hv31 : p3 1 = 0 := by decide
        have hv32 : p3 2 = 2 := by decide
        have hv40 : p4 0 = 2 := by decide
        have hv41 : p4 1 = 0 := by decide
        have hv42 : p4 2 = 1 := by decide
        have hv50 : p5 0 = 2 := by decide
        have hv51 : p5 1 = 1 := by decide
        have hv52 : p5 2 = 0 := by decide
        rw [hv00, hv01, hv02, hv10, hv11, hv12, hv20, hv21, hv22,
            hv30, hv31, hv32, hv40, hv41, hv42, hv50, hv51, hv52]
        have hvu : v3 0 = u := rfl
        have hvv : v3 1 = v := rfl
        have hvw : v3 2 = w := rfl
        rw [hvu, hvv, hvw]
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, wedge3]
        rw [hskew w v, hskew u w, hskew v u]
        ring
      calc ∑ τp : Equiv.Perm (Fin 3),
            (Equiv.Perm.sign (emb (ρ, τp)) : ℝ) *
              τ (vec (emb (ρ, τp) 0)) * ω₁ (vec (emb (ρ, τp) 1)) * ω₂ (vec (emb (ρ, τp) 2)) *
              dτ (vec (emb (ρ, τp) 3)) (vec (emb (ρ, τp) 4))
          = ((Equiv.Perm.sign ρ : ℝ) * ω₁ (vec ⟨(ρ 0).val, by omega⟩) *
              ω₂ (vec ⟨(ρ 1).val, by omega⟩)) *
            (∑ τp : Equiv.Perm (Fin 3),
              (Equiv.Perm.sign τp : ℝ) * τ (v3 (τp 0)) * dτ (v3 (τp 1)) (v3 (τp 2))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun τp _ => ?_
              rw [hsign (ρ, τp)]
              have he0 : vec (emb (ρ, τp) 0) = v3 (τp 0) := hvec3 (τp 0)
              have he3 : vec (emb (ρ, τp) 3) = v3 (τp 1) := hvec3 (τp 1)
              have he4 : vec (emb (ρ, τp) 4) = v3 (τp 2) := hvec3 (τp 2)
              rw [he0, he3, he4]
              simp only [Units.val_mul, Int.cast_mul, emb, Equiv.coe_fn_mk]
              ring
        _ = _ := by rw [h3sum]
    simp_rw [htau_sum, ← Finset.sum_mul]
    have h2sum : (∑ ρ : Equiv.Perm (Fin 2),
        (Equiv.Perm.sign ρ : ℝ) * ω₁ (vec ⟨(ρ 0).val, by omega⟩) *
          ω₂ (vec ⟨(ρ 1).val, by omega⟩)) = Λ.det := by
      have huniv2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
      rw [huniv2, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
          Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      simp [Λ, vec, Matrix.det_fin_two]
      ring
    rw [h2sum]
    ring
  rw [hval] at hCirc
  exact (mul_eq_zero.mp hCirc).resolve_left (mul_ne_zero two_ne_zero hLamDet)

/-- §3.5 Frobenius-leaf constancy of `N / f`:
along any curve `γ : ℝ → ℝ` (parametrized on an interval `[a, b]`) tangent to a Frobenius
leaf (`du(γ') = 0`), the Cartan relation `dN(γ') = (N / f) * df(γ')` forces
`d/dt (N / f) = 0`, so `N(γ a) = 0` propagates to `N(γ t) = 0` on all of `[a, b]`. -/
theorem null_locus_propagates_along_frobenius_leaf {a b : ℝ}
    (N f N' f' : ℝ → ℝ)
    (hf : ∀ t ∈ Icc a b, f t ≠ 0)
    (hN : ∀ t ∈ Icc a b, HasDerivAt N (N' t) t)
    (hF : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hCartan : ∀ t ∈ Icc a b, N' t = (N t / f t) * f' t)
    (hZero : N a = 0) :
    ∀ t ∈ Icc a b, N t = 0 := by
  let g : ℝ → ℝ := fun t => N t / f t
  have hg_deriv : ∀ t ∈ Icc a b, HasDerivAt g 0 t := by
    intro t ht
    have hft := hf t ht
    have hd := (hN t ht).div (hF t ht) hft
    have hval : (N' t * f t - N t * f' t) / f t ^ 2 = 0 := by
      rw [hCartan t ht]
      field_simp [hft]
      ring
    rwa [hval] at hd
  have hg_const : ∀ t ∈ Icc a b, g t = g a := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · rfl
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt
        (fun s hs => (hg_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => (hg_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).differentiableAt.differentiableWithinAt)
      have h0 : deriv g c = 0 := (hg_deriv c ⟨hc.1.le, hc.2.le.trans ht.2⟩).deriv
      rw [h0] at hslope
      have hsub : g t - g a = 0 :=
        (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      linarith
  intro t ht
  have hgt : N t / f t = 0 := by
    have := hg_const t ht
    simp only [g, hZero, zero_div] at this
    exact this
  exact (div_eq_zero_iff.mp hgt).resolve_right (hf t ht)

/-- §3.5 Killing-momentum transverse crossing:
along a null geodesic with tangent `k` satisfying `g(Φ₁, k) = 0`, `g(Φ₂, k) = 0`, and
`g(T, k) < 0`, the pairing `τ(k) = g(X, k)` equals `g(T, k) < 0`, strictly nonzero and
of constant sign across any null Frobenius leaf. -/
theorem killing_momentum_transverse_crossing {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → V → ℝ) (hlin : ∀ u v w a b, g (u - a • v - b • w) = fun k => g u k - a * g v k - b * g w k)
    (T_vec Φ₁ Φ₂ k : V) (ω₁ ω₂ : ℝ)
    (hΦ₁ : g Φ₁ k = 0) (hΦ₂ : g Φ₂ k = 0) (hT : g T_vec k < 0) :
    g (T_vec - ω₁ • Φ₁ - ω₂ • Φ₂) k = g T_vec k ∧
    g (T_vec - ω₁ • Φ₁ - ω₂ • Φ₂) k < 0 := by
  have heq : g (T_vec - ω₁ • Φ₁ - ω₂ • Φ₂) k = g T_vec k := by
    rw [hlin]
    dsimp only
    rw [hΦ₁, hΦ₂]
    ring
  exact ⟨heq, heq.symm ▸ hT⟩

/-- §3.5 Global negativity of `N = g(X, X)` on a connected exterior `E`:
once the null locus `{p ∈ E | N p = 0}` is empty and `N p_∞ < 0` at some asymptotic point,
`N p < 0` holds everywhere on `E`. -/
theorem orthNormSq_neg_everywhere {X : Type*} [TopologicalSpace X]
    {E : Set X} (hConn : IsPreconnected E)
    (N : X → ℝ) (hCont : ContinuousOn N E)
    (hNoZero : ∀ p ∈ E, N p ≠ 0)
    {p_inf : X} (hp_inf : p_inf ∈ E) (hNegInf : N p_inf < 0) :
    ∀ p ∈ E, N p < 0 := by
  intro p hp
  by_contra hge
  push Not at hge
  have hpos : 0 < N p := lt_of_le_of_ne hge (Ne.symm (hNoZero p hp))
  obtain ⟨q, hqE, hq0⟩ := hConn.intermediate_value hp_inf hp hCont ⟨hNegInf.le, hpos.le⟩
  exact hNoZero q hqE hq0

end FrobeniusNullLeaf

/-! ## 4. Global orbit manifold `N₄ = E / ℝ_ξ ≃ₜ Slice` and horizon collar (§3.6) -/

section GlobalOrbitManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- §3.6 Injectivity of the slice projection `Slice → E / ℝ_ξ`:
Let `Slice ⊆ M` be a `G_grp`-invariant chronologically achronal slice. Suppose that for every
`p ∈ Slice` and every `s > 0`, `Ψ_ξ s p` is `G_grp`-equivalent to a point chronologically to
the future of `p` (coming from the timelike `X`-orbit). Then no two distinct points of `Slice`
lie in the same `ℝ_ξ`-orbit. -/
theorem slice_projection_injective
    {G_grp : Type*} (Φ : G_grp → M → M)
    (Ψ_ξ : ℝ → M → M) (hZero : ∀ x, Ψ_ξ 0 x = x)
    (hNeg : ∀ s x, Ψ_ξ (-s) (Ψ_ξ s x) = x)
    (Slice : Set M) (hAch : IsChronologicallyAchronal T Slice)
    (hInv : ∀ g : G_grp, MapsTo (Φ g) Slice Slice)
    (hTimelikeOrbit : ∀ p ∈ Slice, ∀ s : ℝ, 0 < s →
      ∃ g : G_grp, T.Chronological p (Φ g (Ψ_ξ s p)))
    {p q : M} (hp : p ∈ Slice) (hq : q ∈ Slice) {s : ℝ} (hs : Ψ_ξ s p = q) :
    p = q := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hpos : 0 < -s := neg_pos.mpr hlt
    obtain ⟨g, hchron⟩ := hTimelikeOrbit q hq (-s) hpos
    have hcancel : Ψ_ξ (-s) q = p := by rw [← hs, hNeg]
    rw [hcancel] at hchron
    exact absurd hchron (hAch q hq (Φ g p) (hInv g hp))
  · simpa [hZero p] using hs
  · obtain ⟨g, hchron⟩ := hTimelikeOrbit p hp s hgt
    rw [hs] at hchron
    exact absurd hchron (hAch p hp (Φ g q) (hInv g hq))

/-- §3.6 Closedness of the image of any closed subset `F ⊆ Slice` in `E / ℝ_ξ`:
using an asymptotic point `q₀ ∈ Slice ∩ M_ext`, chronological achronality of `Slice` bounds the
flow time `s` uniformly near any limit point in `DOC`. -/
theorem slice_subset_closed_image
    {Ψ_ξ : ℝ → M → M} {M_ext : Set M} (h : StationaryAction T Ψ_ξ M_ext)
    (Slice : Set M) (hAch : IsChronologicallyAchronal T Slice)
    {q₀ : M} (hq₀S : q₀ ∈ Slice) (hq₀Ext : q₀ ∈ M_ext)
    {F : Set (domainOfOuterCommunications T M_ext)}
    (hF_sub : ∀ x ∈ F, x.1 ∈ Slice) (hF_closed : IsClosed F) :
    IsClosed ((Quotient.mk h.orbitSetoid) '' F) := by
  rw [← isOpen_compl_iff, isOpen_coinduced, isOpen_iff_mem_nhds]
  intro p hpnot
  have hnot_s : ∀ s : ℝ, (⟨Ψ_ξ s p.1, h.doc_invariant s p.2⟩ :
      domainOfOuterCommunications T M_ext) ∉ F := by
    intro s hsF
    apply hpnot
    refine ⟨⟨Ψ_ξ s p.1, h.doc_invariant s p.2⟩, hsF, Quotient.sound ⟨-s, ?_⟩⟩
    exact h.neg_cancel s p.1
  rcases p.2 with ⟨⟨a, ha, hap⟩, ⟨b, hb, hpb⟩⟩
  let U : Set (domainOfOuterCommunications T M_ext) :=
    Subtype.val ⁻¹' ({x | T.Chronological a x} ∩ {x | T.Chronological x b})
  have hU_open : IsOpen U := by
    refine IsOpen.preimage continuous_subtype_val ?_
    have hOa : IsOpen {x | T.Chronological a x} := by
      convert T.isOpen_chronologicalFuture {a} using 1
      ext x; simp [TimeOrientation.chronologicalFuture]
    have hOb : IsOpen {x | T.Chronological x b} := by
      convert T.isOpen_chronologicalPast {b} using 1
      ext x; simp [TimeOrientation.chronologicalPast]
    exact hOa.inter hOb
  have hpU : p ∈ U := ⟨hap, hpb⟩
  obtain ⟨S₁, hS₁⟩ := h.asymptotic_timelike a ha q₀ hq₀Ext
  obtain ⟨S₂, hS₂⟩ := h.asymptotic_timelike q₀ hq₀Ext b hb
  let C : ℝ := max 0 (max S₁ S₂)
  have hbound : ∀ x ∈ U, ∀ s : ℝ, (⟨Ψ_ξ s x.1, h.doc_invariant s x.2⟩ :
      domainOfOuterCommunications T M_ext) ∈ F → s ∈ Icc (-C) C := by
    intro x hx s hsF
    have hsS : Ψ_ξ s x.1 ∈ Slice := hF_sub _ hsF
    have hle1 : s ≤ S₁ := by
      by_contra hgt
      push Not at hgt
      have h1 : T.Chronological q₀ (Ψ_ξ s a) := hS₁ s hgt.le
      have h2 : T.Chronological (Ψ_ξ s a) (Ψ_ξ s x.1) := h.preserves_chronological s a x.1 hx.1
      exact hAch q₀ hq₀S (Ψ_ξ s x.1) hsS (h1.trans h2)
    have hle2 : -s ≤ S₂ := by
      by_contra hgt
      push Not at hgt
      have h1 : T.Chronological b (Ψ_ξ (-s) q₀) := hS₂ (-s) hgt.le
      have h2 : T.Chronological (Ψ_ξ s x.1) (Ψ_ξ s b) := h.preserves_chronological s x.1 b hx.2
      have h3 : T.Chronological (Ψ_ξ s b) (Ψ_ξ s (Ψ_ξ (-s) q₀)) :=
        h.preserves_chronological s b (Ψ_ξ (-s) q₀) h1
      have hcancel : Ψ_ξ s (Ψ_ξ (-s) q₀) = q₀ := by
        rw [← h.add, add_neg_cancel, h.zero]
      rw [hcancel] at h3
      exact hAch (Ψ_ξ s x.1) hsS q₀ hq₀S (h2.trans h3)
    exact ⟨by have : -C ≤ -S₂ := neg_le_neg (le_trans (le_max_right S₁ S₂) (le_max_right 0 _)); linarith,
           le_trans hle1 (le_trans (le_max_left S₁ S₂) (le_max_right 0 _))⟩
  let act : ℝ × domainOfOuterCommunications T M_ext → domainOfOuterCommunications T M_ext :=
    fun z => ⟨Ψ_ξ z.1 z.2.1, h.doc_invariant z.1 z.2.2⟩
  have hact_cont : Continuous act :=
    Continuous.subtype_mk (h.continuous_act.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) _
  have hopen_comp : IsOpen (act ⁻¹' Fᶜ) := hF_closed.isOpen_compl.preimage hact_cont
  have hcov : ∀ s ∈ Icc (-C) C, ∃ W : Set ℝ, ∃ Us : Set (domainOfOuterCommunications T M_ext),
      IsOpen W ∧ IsOpen Us ∧ s ∈ W ∧ p ∈ Us ∧ ∀ t ∈ W, ∀ x ∈ Us, act (t, x) ∉ F := by
    intro s _
    obtain ⟨W, Us, hWo, hUso, hsW, hpUs, hsub⟩ := isOpen_prod_iff.mp hopen_comp s p (hnot_s s)
    exact ⟨W, Us, hWo, hUso, hsW, hpUs, fun t ht x hx => hsub ⟨ht, hx⟩⟩
  choose W Us hWo hUso hsW hpUs hdisj using hcov
  let idx := {s : ℝ // s ∈ Icc (-C) C}
  obtain ⟨Sfin, hSfin⟩ := isCompact_Icc.elim_finite_subcover (fun i : idx => W i.1 i.2)
    (fun i => hWo i.1 i.2) (fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, hsW s hs⟩)
  let U' : Set (domainOfOuterCommunications T M_ext) := U ∩ ⋂ i ∈ Sfin, Us i.1 i.2
  have hU'o : IsOpen U' := hU_open.inter (isOpen_biInter_finset fun i _ => hUso i.1 i.2)
  have hpU' : p ∈ U' := ⟨hpU, mem_iInter₂.mpr fun i _ => hpUs i.1 i.2⟩
  refine Filter.mem_of_superset (hU'o.mem_nhds hpU') ?_
  intro x hxU' hxmem
  rcases hxmem with ⟨y, hyF, hyx⟩
  obtain ⟨s, hs⟩ := Quotient.exact hyx
  have hact_eq : act (-s, x) = y := by
    ext
    change Ψ_ξ (-s) x.1 = y.1
    rw [← hs, h.neg_cancel]
  have hmemF : act (-s, x) ∈ F := hact_eq.symm ▸ hyF
  have hsIcc : -s ∈ Icc (-C) C := hbound x hxU'.1 (-s) hmemF
  have hsW' : -s ∈ ⋃ i ∈ Sfin, W i.1 i.2 := hSfin hsIcc
  simp only [mem_iUnion] at hsW'
  obtain ⟨i, hiF, hsi⟩ := hsW'
  exact hdisj i.1 i.2 (-s) hsi x (mem_iInter₂.mp hxU'.2 i hiF) hmemF

/-- §3.6 Global orbit manifold homeomorphism `Slice ≃ₜ DOC / ℝ_ξ`:
when `DOC` is connected and the achronal slice `Slice ⊆ DOC` projects injectively onto an open
nonempty subset of `DOC / ℝ_ξ` and meets `M_ext`, the projection is a homeomorphism
`Slice ≃ₜ DOC / ℝ_ξ`. -/
def sliceHomeomorphOrbitQuotient
    {Ψ_ξ : ℝ → M → M} {M_ext : Set M} (h : StationaryAction T Ψ_ξ M_ext)
    [PreconnectedSpace (domainOfOuterCommunications T M_ext)]
    (Slice : Set M) (hSlice_sub : Slice ⊆ domainOfOuterCommunications T M_ext)
    (hAch : IsChronologicallyAchronal T Slice)
    (hSlice_closed : IsClosed {x : domainOfOuterCommunications T M_ext | x.1 ∈ Slice})
    {q₀ : M} (hq₀S : q₀ ∈ Slice) (hq₀Ext : q₀ ∈ M_ext)
    (hInj : ∀ p ∈ Slice, ∀ q ∈ Slice, ∀ s : ℝ, Ψ_ξ s p = q → p = q)
    (hOpenImg : IsOpen ((Quotient.mk h.orbitSetoid) ''
      {x : domainOfOuterCommunications T M_ext | x.1 ∈ Slice})) :
    {x : domainOfOuterCommunications T M_ext // x.1 ∈ Slice} ≃ₜ Quotient h.orbitSetoid := by
  let S : Set (domainOfOuterCommunications T M_ext) := {x | x.1 ∈ Slice}
  let f : S → Quotient h.orbitSetoid := fun x => Quotient.mk h.orbitSetoid x.1
  have hf_cont : Continuous f := continuous_quot_mk.comp continuous_subtype_val
  have hf_inj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    obtain ⟨s, hs⟩ := Quotient.exact heq
    have hxy : x.1 = y.1 := hInj x.1 hx y.1 hy s hs
    exact Subtype.ext (Subtype.ext hxy)
  have hImgClosed : IsClosed ((Quotient.mk h.orbitSetoid) '' S) :=
    slice_subset_closed_image h Slice hAch hq₀S hq₀Ext (fun _ hx => hx) hSlice_closed
  have hImgNonempty : ((Quotient.mk h.orbitSetoid) '' S).Nonempty :=
    ⟨Quotient.mk h.orbitSetoid ⟨q₀, hSlice_sub hq₀S⟩, ⟨⟨q₀, hSlice_sub hq₀S⟩, hq₀S, rfl⟩⟩
  have hQuotConn : IsPreconnected (univ : Set (Quotient h.orbitSetoid)) := by
    have hsurj : range (Quotient.mk h.orbitSetoid) = univ :=
      range_eq_univ.mpr Quotient.exists_rep
    rw [← hsurj, ← image_univ]
    exact isPreconnected_univ.image (Quotient.mk h.orbitSetoid)
      (continuous_quotient_mk' (s := h.orbitSetoid)).continuousOn
  have hImgUniv : (Quotient.mk h.orbitSetoid) '' S = univ := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hQuotConn
      ((Quotient.mk h.orbitSetoid) '' S) ((Quotient.mk h.orbitSetoid) '' S)ᶜ
      hImgClosed hOpenImg.isClosed_compl (by simp) (by simp) with h1 | h2
    · exact eq_univ_of_univ_subset h1
    · exfalso
      obtain ⟨z, hz⟩ := hImgNonempty
      exact (h2 (mem_univ z)) hz
  have hf_surj : Function.Surjective f := by
    intro y
    have hy : y ∈ (Quotient.mk h.orbitSetoid) '' S := by rw [hImgUniv]; exact mem_univ y
    obtain ⟨x, hxS, rfl⟩ := hy
    exact ⟨⟨x, hxS⟩, rfl⟩
  have hf_closed : IsClosedMap f := by
    intro K hK
    have hK_img : IsClosed (Subtype.val '' K : Set (domainOfOuterCommunications T M_ext)) :=
      hSlice_closed.isClosedEmbedding_subtypeVal.isClosedMap K hK
    have hsub : ∀ x ∈ (Subtype.val '' K : Set (domainOfOuterCommunications T M_ext)), x.1 ∈ Slice := by
      rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
    have hcl := slice_subset_closed_image h Slice hAch hq₀S hq₀Ext hsub hK_img
    have heq : f '' K = (Quotient.mk h.orbitSetoid) '' (Subtype.val '' K) := by
      ext y; simp [f]
    rwa [heq]
  let e : S ≃ Quotient h.orbitSetoid := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact
    { toEquiv := e
      continuous_toFun := hf_cont
      continuous_invFun := continuous_iff_isClosed.mpr fun K hK => by
        change IsClosed (e.symm ⁻¹' K)
        rw [← e.image_eq_preimage_symm]
        exact hf_closed K hK }

omit [TopologicalSpace M] in
/-- §3.6 Horizon collar compactness bracketing and quotient injectivity:
if `f : (0, δ) × H → ℝ` is continuous on the connected collar `(0, δ) × H`, picks out the
unique `Slice`-intersection `F (f ℓ z) ℓ z ∈ Slice` along an equivariant Gaussian-null collar
`F v ℓ z = Ψ_ξ v (F 0 ℓ z)`, never hits `Slice` at the cuts `v = a` or `v = b` (`a < b`), and
takes a value in `(a, b)` at some point, then `a < f ℓ z < b` everywhere on `(0, δ) × H`,
and injectivity of `F` on `(a, b) × (0, δ) × H` makes the projected collar injective. -/
theorem horizon_collar_quotient_injective
    {H : Type*} [TopologicalSpace H] [PreconnectedSpace H]
    {δ a b : ℝ}
    (Ψ_ξ : ℝ → M → M) (Slice : Set M)
    (F : ℝ → ℝ → H → M)
    (hEquiv : ∀ v ℓ z, F v ℓ z = Ψ_ξ v (F 0 ℓ z))
    (hAdd : ∀ s t x, Ψ_ξ (s + t) x = Ψ_ξ s (Ψ_ξ t x))
    (f : Ioo 0 δ × H → ℝ) (hf_cont : Continuous f)
    (hf_mem : ∀ p : Ioo 0 δ × H, F (f p) p.1.1 p.2 ∈ Slice)
    (hNoA : ∀ p : Ioo 0 δ × H, F a p.1.1 p.2 ∉ Slice)
    (hNoB : ∀ p : Ioo 0 δ × H, F b p.1.1 p.2 ∉ Slice)
    (hInit : ∃ p₀ : Ioo 0 δ × H, a < f p₀ ∧ f p₀ < b)
    (hF_inj : ∀ v₁ v₂ : ℝ, v₁ ∈ Ioo a b → v₂ ∈ Ioo a b →
      ∀ p₁ p₂ : Ioo 0 δ × H, F v₁ p₁.1.1 p₁.2 = F v₂ p₂.1.1 p₂.2 → p₁ = p₂)
    (hSliceInj : ∀ x ∈ Slice, ∀ y ∈ Slice, ∀ s : ℝ, Ψ_ξ s x = y → x = y) :
    (∀ p : Ioo 0 δ × H, a < f p ∧ f p < b) ∧
    (∀ p₁ p₂ : Ioo 0 δ × H, (∃ s : ℝ, Ψ_ξ s (F 0 p₁.1.1 p₁.2) = F 0 p₂.1.1 p₂.2) → p₁ = p₂) := by
  have hneA : ∀ p, f p ≠ a := fun p heq => hNoA p (heq ▸ hf_mem p)
  have hneB : ∀ p, f p ≠ b := fun p heq => hNoB p (heq ▸ hf_mem p)
  have : PreconnectedSpace (Ioo 0 δ) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  obtain ⟨p₀, ha₀, hb₀⟩ := hInit
  have hbracket : ∀ p : Ioo 0 δ × H, a < f p ∧ f p < b := by
    intro p
    constructor
    · by_contra hle
      push Not at hle
      obtain ⟨q, _, hq⟩ := isPreconnected_univ.intermediate_value
        (mem_univ p) (mem_univ p₀) hf_cont.continuousOn ⟨hle, ha₀.le⟩
      exact hneA q hq
    · by_contra hge
      push Not at hge
      obtain ⟨q, _, hq⟩ := isPreconnected_univ.intermediate_value
        (mem_univ p₀) (mem_univ p) hf_cont.continuousOn ⟨hb₀.le, hge⟩
      exact hneB q hq
  refine ⟨hbracket, ?_⟩
  rintro p₁ p₂ ⟨s, hs⟩
  have hrel : Ψ_ξ (f p₂ + s - f p₁) (F (f p₁) p₁.1.1 p₁.2) = F (f p₂) p₂.1.1 p₂.2 := by
    rw [hEquiv (f p₁), hEquiv (f p₂), ← hAdd]
    have h1 : f p₂ + s - f p₁ + f p₁ = f p₂ + s := by ring
    rw [h1, hAdd, hs]
  have heq : F (f p₁) p₁.1.1 p₁.2 = F (f p₂) p₂.1.1 p₂.2 :=
    hSliceInj _ (hf_mem p₁) _ (hf_mem p₂) _ hrel
  exact hF_inj (f p₁) (f p₂) (hbracket p₁) (hbracket p₂) p₁ p₂ heq

end GlobalOrbitManifold

end

end TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
