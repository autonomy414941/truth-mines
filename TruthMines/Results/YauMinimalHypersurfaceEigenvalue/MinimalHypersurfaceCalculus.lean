module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.MinimalHypersurfaceCalculus

/-!
# Coordinate-Exact `C²` Embedded Minimal Hypersurfaces in `S^{m+1}` and Submanifold Divergence Calculus

Develops the pure-kernel geometric foundation for closed connected embedded `C²` minimal
hypersurfaces `Σ^m = {x ∈ S^{m+1} | Φ(x) = 0} ⊂ ℝ^{m+2}` (`EmbeddedMinimalSphereHypersurface m`):

1. **Euclidean vectors/matrices and continuous-function surface functionals**:
   - Standard Euclidean norm/dot product (`vecNormSq`, `vecDot`), Frobenius norm/trace (`matFrobSq`,
     `matTrace`), finite-sum Cauchy-Schwarz (`finset_cauchy_schwarz_sq`), and positive linear
     surface-integral functionals `SurfaceIntegralFunctional Sigma` on compact spaces `Sigma`.
2. **Coordinate-exact `C²` embedded minimal hypersurfaces and compact carrier spaces**:
   - Proves from `hasDerivAt_val` and `grad_continuous` via one-dimensional mean-value segments
     that `Phi.val` is continuous (`TwiceDiffAmbientFunction.continuous_val`), and deduces that
     every `S : EmbeddedMinimalSphereHypersurface m` has a compact carrier space
     `S.carrier = {x : Fin (m + 2) → ℝ // vecNormSq x = 1 ∧ S.Phi.val x = 0}`, together with
     Takahashi's coordinate eigenfunction identity `Δ_Σ x_a + m x_a = 0`.
3. **Ambient `HasContPartialsOn` calculus, Weingarten Jacobian, and Green's divergence identity**:
   - Establishes `HasContPartialsOn` closure, the coordinate-step multivariate Mean Value Theorem
     `exists_coord_mvt_box`, `C¹` regularity on `regularOpenSet S.Phi`, the Weingarten normal
     Jacobian `weingarten_normal_jacobian_of_unit`, `projectorDeriv_tangential_contraction`, and
     the pointwise Green tangential divergence identity `pointwise_green_divergence_identity`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-- Frobenius norm squared `∑ i, ∑ j, (S i j)²` of a `d × d` real matrix. -/
def matFrobSq {d : ℕ} (S : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (S i j) ^ 2

/-- Trace `∑ i, S i i` of a `d × d` real matrix. -/
def matTrace {d : ℕ} (S : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, S i i

lemma vecNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma matFrobSq_nonneg {d : ℕ} (S : Fin d → Fin d → ℝ) : 0 ≤ matFrobSq S :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Lagrange Cauchy-Schwarz inequality on any `Finset`:
`(∑ i ∈ s, a i * b i)² ≤ (∑ i ∈ s, (a i)²) * (∑ i ∈ s, (b i)²)`. -/
theorem finset_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hid :
      (∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2) =
        2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) -
          (∑ i ∈ s, a i * b i) ^ 2) := by
    have hexp :
        ∀ i j : ι,
          (a i * b j - a j * b i) ^ 2 =
            (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 -
              2 * ((a i * b i) * (a j * b j)) := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA :
        (∑ i ∈ s, ∑ j ∈ s, (a i) ^ 2 * (b j) ^ 2) =
          (∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    have hB' :
        (∑ i ∈ s, ∑ j ∈ s, (a j) ^ 2 * (b i) ^ 2) =
          (∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
    have hC :
        (∑ i ∈ s, ∑ j ∈ s, 2 * ((a i * b i) * (a j * b j))) =
          2 * (∑ i ∈ s, a i * b i) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [sq, ← Finset.sum_mul]
    rw [hA, hB', hC]
    ring
  linarith

lemma vecDot_sq_le_normSq_mul {n : ℕ} (u v : Fin n → ℝ) :
    (vecDot u v) ^ 2 ≤ vecNormSq u * vecNormSq v :=
  finset_cauchy_schwarz_sq Finset.univ u v

/-- Ambient matrix representation `A_{ij}(x)` of the second fundamental form of `{Φ = 0} ⊂ S^{m+1}`
(extended by zero on `span{x, n(x)}`):
`A_{ij}(x) = (-(P_x (D²Φ(x)) P_x)_{ij} + ⟨∇Φ(x), x⟩ (P_x)_{ij}) / ‖∇^{S} Φ(x)‖`. -/
noncomputable def shapeOperatorEntry {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ)
    (i j : Fin (m + 2)) : ℝ :=
  (-(∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
      tangentialProjectorEntry Phi x i k * Phi.hess x k l *
        tangentialProjectorEntry Phi x l j) +
    (∑ k : Fin (m + 2), Phi.grad x k * x k) * tangentialProjectorEntry Phi x i j) /
  Real.sqrt (vecNormSq (sphereGradientVec Phi x))

/-- Squared norm `|A(x)|² = ∑_{i,j} A_{ij}(x)²` of the second fundamental form on `Σ^m ⊂ S^{m+1}`. -/
noncomputable def shapeOperatorFrobSq {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) : ℝ :=
  ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (shapeOperatorEntry Phi x i j) ^ 2

/-- Coordinate linear function `x ↦ x_a` on `ℝ^d` as a `TwiceDiffAmbientFunction d`. -/
def ambientCoordFunction {d : ℕ} (a : Fin d) : TwiceDiffAmbientFunction d where
  val := fun x => x a
  grad := fun _ i => if i = a then 1 else 0
  hess := fun _ _ _ => 0
  grad_continuous := continuous_const
  hess_continuous := continuous_const
  hess_symm := fun _ _ _ => rfl
  hasDerivAt_val := fun x v => by
    have hlin : HasDerivAt (fun t : ℝ => x a + t * v a) (v a) 0 := by
      have hm := (hasDerivAt_id' (0 : ℝ)).mul_const (v a)
      exact ((hasDerivAt_const (0 : ℝ) (x a)).add hm).congr_deriv (by ring)
    have hsum : (∑ i : Fin d, (if i = a then (1 : ℝ) else 0) * v i) = v a := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ i ∈ Finset.univ.erase a, (if i = a then (1 : ℝ) else 0) * v i = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        simp [Finset.ne_of_mem_erase hi]
      rw [hoff, add_zero]; simp
    rw [hsum]
    exact hlin
  hasDerivAt_grad := fun _ _ _ => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) _

/-- **Takahashi Coordinate Eigenvalue Verification**:
For any defining function `Phi` and coordinate `a : Fin (m + 2)`, the ambient coordinate function
`f_a(x) = x_a` satisfies `Δ_Σ f_a(x) + m f_a(x) = 0` identically, confirming the exact sign and
normalization `λ = m` of `minimalSurfaceLaplaceBeltrami`. -/
theorem takahashi_coordinate_eigenvalue_identity {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (a : Fin (m + 2)) (x : Fin (m + 2) → ℝ) :
    minimalSurfaceLaplaceBeltrami Phi (ambientCoordFunction a) x +
      (m : ℝ) * (ambientCoordFunction a).val x = 0 := by
  unfold minimalSurfaceLaplaceBeltrami ambientCoordFunction
  dsimp only
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, zero_sub]
  have hsum : (∑ i : Fin (m + 2), (if i = a then (1 : ℝ) else 0) * x i) = x a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hoff : ∑ i ∈ Finset.univ.erase a, (if i = a then (1 : ℝ) else 0) * x i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [Finset.ne_of_mem_erase hi]
    rw [hoff, add_zero]; simp
  rw [hsum]
  ring

lemma tangentialProjector_basic_props {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x)) :
    (∀ i j : Fin (m + 2),
      tangentialProjectorEntry Phi x i j = tangentialProjectorEntry Phi x j i) ∧
    (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), tangentialProjectorEntry Phi x i j * x j = 0) ∧
    (∀ i : Fin (m + 2),
      ∑ j : Fin (m + 2),
        tangentialProjectorEntry Phi x i j * sphereUnitNormalVec Phi x j = 0) ∧
    (∀ i j : Fin (m + 2),
      ∑ k : Fin (m + 2),
        tangentialProjectorEntry Phi x i k * tangentialProjectorEntry Phi x k j =
          tangentialProjectorEntry Phi x i j) ∧
    (∑ i : Fin (m + 2), tangentialProjectorEntry Phi x i i) = (m : ℝ) := by
  obtain ⟨hnu1, hnux⟩ := sphereUnitNormal_normSq_and_orth Phi hx1 hreg
  set nu := sphereUnitNormalVec Phi x
  have hdelta_row :
      ∀ (v : Fin (m + 2) → ℝ) (i : Fin (m + 2)),
        (∑ j : Fin (m + 2), (if i = j then (1 : ℝ) else 0) * v j) = v i := by
    intro v i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then (1 : ℝ) else 0) * v j = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hij]
    rw [hoff, add_zero]; simp
  have hsymm :
      ∀ i j : Fin (m + 2),
        tangentialProjectorEntry Phi x i j = tangentialProjectorEntry Phi x j i := by
    intro i j
    unfold tangentialProjectorEntry
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]; ring
  have hPx :
      ∀ i : Fin (m + 2), ∑ j : Fin (m + 2), tangentialProjectorEntry Phi x i j * x j = 0 := by
    intro i
    have hpt :
        ∀ j : Fin (m + 2),
          tangentialProjectorEntry Phi x i j * x j =
            (if i = j then (1 : ℝ) else 0) * x j - x i * (x j) ^ 2 - nu i * (nu j * x j) := by
      intro j; unfold tangentialProjectorEntry; dsimp [nu]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hdelta_row x i, ← Finset.mul_sum]
    change x i - x i * vecNormSq x - nu i * vecDot nu x = 0
    rw [hx1, hnux]; ring
  have hPnu :
      ∀ i : Fin (m + 2), ∑ j : Fin (m + 2), tangentialProjectorEntry Phi x i j * nu j = 0 := by
    intro i
    have hpt :
        ∀ j : Fin (m + 2),
          tangentialProjectorEntry Phi x i j * nu j =
            (if i = j then (1 : ℝ) else 0) * nu j - x i * (nu j * x j) - nu i * (nu j) ^ 2 := by
      intro j; unfold tangentialProjectorEntry; dsimp [nu]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hdelta_row nu i, ← Finset.mul_sum]
    change nu i - x i * vecDot nu x - nu i * vecNormSq nu = 0
    rw [hnu1, hnux]; ring
  have hidem :
      ∀ i j : Fin (m + 2),
        ∑ k : Fin (m + 2),
          tangentialProjectorEntry Phi x i k * tangentialProjectorEntry Phi x k j =
            tangentialProjectorEntry Phi x i j := by
    intro i j
    have hpt :
        ∀ k : Fin (m + 2),
          tangentialProjectorEntry Phi x i k * tangentialProjectorEntry Phi x k j =
            (if j = k then (1 : ℝ) else 0) * tangentialProjectorEntry Phi x i k -
              x j * (tangentialProjectorEntry Phi x i k * x k) -
              nu j * (tangentialProjectorEntry Phi x i k * nu k) := by
      intro k
      rw [hsymm k j]
      conv_lhs =>
        arg 2
        unfold tangentialProjectorEntry
      dsimp [nu]
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · simp [hjk]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hdelta_row (tangentialProjectorEntry Phi x i) j,
      ← Finset.mul_sum, hPx i, hPnu i]
    ring
  have htr : (∑ i : Fin (m + 2), tangentialProjectorEntry Phi x i i) = (m : ℝ) := by
    have hpt :
        ∀ i : Fin (m + 2),
          tangentialProjectorEntry Phi x i i = 1 - (x i) ^ 2 - (nu i) ^ 2 := by
      intro i; unfold tangentialProjectorEntry; dsimp [nu]; simp; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    change ((m + 2 : ℕ) : ℝ) * 1 - vecNormSq x - vecNormSq nu = (m : ℝ)
    rw [hx1, hnu1]; push_cast; ring
  exact ⟨hsymm, hPx, hPnu, hidem, htr⟩

lemma shapeOperator_basic_props {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0) :
    (∀ i j : Fin (m + 2),
      shapeOperatorEntry S.Phi x i j = shapeOperatorEntry S.Phi x j i) ∧
    (∀ i j : Fin (m + 2),
      ∑ k : Fin (m + 2),
        tangentialProjectorEntry S.Phi x i k * shapeOperatorEntry S.Phi x k j =
          shapeOperatorEntry S.Phi x i j) ∧
    (∀ i j : Fin (m + 2),
      ∑ k : Fin (m + 2),
        shapeOperatorEntry S.Phi x i k * tangentialProjectorEntry S.Phi x k j =
          shapeOperatorEntry S.Phi x i j) ∧
    (∑ i : Fin (m + 2), shapeOperatorEntry S.Phi x i i) = 0 := by
  have hreg := S.hRegular x hx1 hx0
  have hmin := S.hMinimal x hx1 hx0
  obtain ⟨hPsym, _, _, hPidem, hPtr⟩ := tangentialProjector_basic_props S.Phi hx1 hreg
  set P := tangentialProjectorEntry S.Phi x
  set nu := sphereUnitNormalVec S.Phi x
  set wn := Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))
  have hAsym :
      ∀ i j : Fin (m + 2),
        shapeOperatorEntry S.Phi x i j = shapeOperatorEntry S.Phi x j i := by
    intro i j
    unfold shapeOperatorEntry
    have hquad :
        (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P i k * S.Phi.hess x k l * P l j) =
          ∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P j k * S.Phi.hess x k l * P l i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [hPsym i l, hPsym k j, S.Phi.hess_symm x l k]
      ring
    change (-(∑ k, ∑ l, P i k * S.Phi.hess x k l * P l j) +
        (∑ k, S.Phi.grad x k * x k) * P i j) / wn =
      (-(∑ k, ∑ l, P j k * S.Phi.hess x k l * P l i) +
        (∑ k, S.Phi.grad x k * x k) * P j i) / wn
    rw [hquad, hPsym i j]
  have hPA :
      ∀ i j : Fin (m + 2),
        ∑ k : Fin (m + 2), P i k * shapeOperatorEntry S.Phi x k j =
          shapeOperatorEntry S.Phi x i j := by
    intro i j
    change (∑ k : Fin (m + 2), P i k *
        ((-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * S.Phi.hess x r l * P l j) +
          (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * P k j) / wn)) =
      (-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P i r * S.Phi.hess x r l * P l j) +
        (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * P i j) / wn
    have hpt :
        ∀ k : Fin (m + 2),
          P i k *
            ((-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * S.Phi.hess x r l * P l j) +
              (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * P k j) / wn) =
          (-(∑ r : Fin (m + 2), ∑ l : Fin (m + 2), (P i k * P k r) * (S.Phi.hess x r l * P l j)) +
            (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * (P i k * P k j)) / wn := by
      intro k
      have h1 :
          P i k * (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * S.Phi.hess x r l * P l j) =
            ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), (P i k * P k r) * (S.Phi.hess x r l * P l j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => by ring)
      rw [mul_div_assoc', mul_add, mul_neg, h1]
      ring
    simp_rw [hpt, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
      Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hPidem i j]
    have hdouble :
        (∑ k : Fin (m + 2), ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
          (P i k * P k r) * (S.Phi.hess x r l * P l j)) =
          ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P i r * S.Phi.hess x r l * P l j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [← Finset.sum_mul, hPidem i r]; ring
    simp_rw [Finset.mul_sum]
    rw [hdouble]
  have hAP :
      ∀ i j : Fin (m + 2),
        ∑ k : Fin (m + 2), shapeOperatorEntry S.Phi x i k * P k j =
          shapeOperatorEntry S.Phi x i j := by
    intro i j
    have hpt :
        ∀ k : Fin (m + 2),
          shapeOperatorEntry S.Phi x i k * P k j = P j k * shapeOperatorEntry S.Phi x k i := by
      intro k; rw [hAsym i k, hPsym k j]; ring
    simp_rw [hpt]
    rw [hPA j i, hAsym j i]
  have hAtr : (∑ i : Fin (m + 2), shapeOperatorEntry S.Phi x i i) = 0 := by
    have htrP_hess :
        (∑ i : Fin (m + 2), ∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
          P i k * S.Phi.hess x k l * P l i) =
          (∑ k : Fin (m + 2), S.Phi.hess x k k) -
            (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), x k * S.Phi.hess x k l * x l) -
            (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), nu k * S.Phi.hess x k l * nu l) := by
      have hswap :
          (∑ i : Fin (m + 2), ∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
            P i k * S.Phi.hess x k l * P l i) =
          ∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P l k * S.Phi.hess x k l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hp :
            ∀ i : Fin (m + 2),
              P i k * S.Phi.hess x k l * P l i = (P l i * P i k) * S.Phi.hess x k l := by
          intro i; ring
        simp_rw [hp, ← Finset.sum_mul, hPidem l k]
      rw [hswap]
      have hexp :
          ∀ k l : Fin (m + 2),
            P l k * S.Phi.hess x k l =
              (if l = k then S.Phi.hess x k l else 0) -
                x k * S.Phi.hess x k l * x l -
                nu k * S.Phi.hess x k l * nu l := by
        intro k l
        dsimp [P]
        unfold tangentialProjectorEntry
        dsimp [nu]
        by_cases hlk : l = k
        · subst hlk; simp; ring
        · simp [hlk]; ring
      simp_rw [hexp, Finset.sum_sub_distrib]
      have hdiag :
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), if l = k then S.Phi.hess x k l else 0) =
            ∑ k : Fin (m + 2), S.Phi.hess x k k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp
      rw [hdiag]
    unfold shapeOperatorEntry
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    change (-(∑ i, ∑ k, ∑ l, P i k * S.Phi.hess x k l * P l i) +
        (∑ k, S.Phi.grad x k * x k) * (∑ i, P i i)) / wn = 0
    rw [htrP_hess, hPtr]
    have hnum :
        -((∑ k : Fin (m + 2), S.Phi.hess x k k) -
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), x k * S.Phi.hess x k l * x l) -
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), nu k * S.Phi.hess x k l * nu l)) +
          (∑ k : Fin (m + 2), S.Phi.grad x k * x k) * (m : ℝ) =
        scaledMeanCurvatureExpr S.Phi x := by
      unfold scaledMeanCurvatureExpr; dsimp [nu]; ring
    rw [hnum, hmin, zero_div]
  exact ⟨hAsym, hPA, hAP, hAtr⟩

/-- Exists a positive `ℓ^∞`-radius around every `x ∈ regularOpenSet Phi` contained in
`regularOpenSet Phi`. -/
lemma exists_box_in_regularOpenSet {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx : x ∈ regularOpenSet Phi) :
    ∃ r > (0 : ℝ), ∀ y : Fin (m + 2) → ℝ,
      (∀ k : Fin (m + 2), |y k - x k| ≤ r) → y ∈ regularOpenSet Phi := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_regularOpenSet Phi) x hx
  refine ⟨ε / 2, by positivity, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro k
  rw [Real.dist_eq]
  linarith [hy k]

/-- Ambient tangential gradient `g(x) = P_x ∇f(x)` in `ℝ^{m+2}`. -/
noncomputable def tangentialGradVec {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2))
    (x : Fin (m + 2) → ℝ) (a : Fin (m + 2)) : ℝ :=
  ∑ b : Fin (m + 2), tangentialProjectorEntry Phi x a b * f.grad x b

/-- Ambient matrix representation of the covariant Riemannian Hessian `Hess_Σ(f)(x)` on
`Σ^m ⊂ S^{m+1}`:
`H_Σ(f) = P_x (D²f(x)) P_x + ⟨ν(x), ∇f(x)⟩ A_x - ⟨x, ∇f(x)⟩ P_x`. -/
noncomputable def minimalSurfaceHessianEntry {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2))
    (x : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  (∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
    tangentialProjectorEntry Phi x a r * f.hess x r l * tangentialProjectorEntry Phi x l b) +
  (∑ r : Fin (m + 2), sphereUnitNormalVec Phi x r * f.grad x r) * shapeOperatorEntry Phi x a b -
  (∑ r : Fin (m + 2), x r * f.grad x r) * tangentialProjectorEntry Phi x a b

/-- Ambient tangential Jacobian `(D^Σ V(x))_{a b} = ∑ c, (∂_c V_a(x)) * (P_x)_{c b}`. -/
noncomputable def tangentialJacobianEntry {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    (DV : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (x : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  ∑ c : Fin (m + 2), DV x a c * tangentialProjectorEntry Phi x c b

/-- Ambient tangential divergence `div_Σ V(x) = ∑ a, ∑ b, (P_x)_{a b} * ∂_b V_a(x)`. -/
noncomputable def tangentialDivExpr {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    (DV : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (x : Fin (m + 2) → ℝ) : ℝ :=
  ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), tangentialProjectorEntry Phi x a b * DV x a b

/-- Closed-form ambient partial derivative `J_{a b}(y) = ∂_b (tangentialGradVec Phi f y a)`. -/
noncomputable def ambientGradJacobian {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  ∑ c : Fin (m + 2),
    (ambientProjectorDeriv Phi y a c b * f.grad y c +
      tangentialProjectorEntry Phi y a c * f.hess y c b)

lemma tangentialGradVec_hasContPartialsOn {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2)) (a : Fin (m + 2)) :
    ContinuousOn (fun y => tangentialGradVec Phi f y a) (regularOpenSet Phi) ∧
    HasContPartialsOn (regularOpenSet Phi)
      (fun y => tangentialGradVec Phi f y a)
      (fun y b => ambientGradJacobian Phi f y a b) := by
  let U := regularOpenSet Phi
  have hB := ambient_basic_hasContPartialsOn Phi
  have hfg : ∀ c : Fin (m + 2), ContinuousOn (fun y => f.grad y c) U :=
    fun c => ((continuous_apply c).comp f.grad_continuous).continuousOn
  refine ⟨?_, ?_⟩
  · unfold tangentialGradVec
    exact continuousOn_finsetSum Finset.univ (fun c _ => ((hB.2.2.2 a c).1).mul (hfg c))
  · unfold tangentialGradVec ambientGradJacobian
    exact HasContPartialsOn.finsetSum Finset.univ (fun c _ =>
      ((hB.2.2.2 a c).2).mul (hB.2.2.2 a c).1 (hfg c)
        (twiceDiff_grad_hasContPartialsOn f U c))

/-- Universal trace-Jacobian identity `div_Σ V(x) = ∑ a, (D^Σ V(x))_{a a}` whenever `P_x` is
symmetric (`P_x a b = P_x b a`). -/
lemma tangentialDivExpr_eq_trace_jacobian {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    (DV : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x)) :
    tangentialDivExpr Phi DV x = ∑ a : Fin (m + 2), tangentialJacobianEntry Phi DV x a a := by
  have hPsym := (tangentialProjector_basic_props Phi hx1 hreg).1
  unfold tangentialDivExpr tangentialJacobianEntry
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [hPsym a b]; ring

/-- **Pointwise Weingarten Normal-Jacobian Identity `(D^Σ ν)_{a b} = -A_{a b}`**:
At every point `x` of `S : EmbeddedMinimalSphereHypersurface m` (`vecNormSq x = 1`,
`S.Phi.val x = 0`), the tangential Jacobian of `sphereUnitNormalVec S.Phi` equals minus the shape
operator `-shapeOperatorEntry S.Phi x`. -/
theorem weingarten_normal_jacobian_of_unit {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x))
    (a b : Fin (m + 2)) :
    tangentialJacobianEntry Phi (ambientUnitNormalDeriv Phi) x a b =
      -shapeOperatorEntry Phi x a b := by
  let P := tangentialProjectorEntry Phi x
  let nu := sphereUnitNormalVec Phi x
  let wn := Real.sqrt (vecNormSq (sphereGradientVec Phi x))
  have hwn_pos : 0 < wn := Real.sqrt_pos.mpr hreg
  have hwn_ne : wn ≠ 0 := ne_of_gt hwn_pos
  obtain ⟨hPsym, hPx, hPnu, _, _⟩ :
      (∀ i j : Fin (m + 2), P i j = P j i) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * nu j = 0) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
      (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
    tangentialProjector_basic_props Phi hx1 hreg
  have hw_eq : ∀ r : Fin (m + 2), sphereGradientVec Phi x r = wn * nu r := by
    intro r; dsimp [nu, wn]; unfold sphereUnitNormalVec
    rw [mul_div_cancel₀ _ hwn_ne]
  have hPx_col : (∑ c : Fin (m + 2), x c * P c b) = 0 := by
    have hp : ∀ c : Fin (m + 2), x c * P c b = P b c * x c := fun c => by rw [hPsym b c]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), hPx b]
  have hPnu_col : (∑ c : Fin (m + 2), nu c * P c b) = 0 := by
    have hp : ∀ c : Fin (m + 2), nu c * P c b = P b c * nu c := fun c => by rw [hPsym b c]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), hPnu b]
  have hgrad_P : (∑ c : Fin (m + 2), Phi.grad x c * P c b) = 0 := by
    have hp : ∀ c : Fin (m + 2),
        Phi.grad x c * P c b =
          wn * (nu c * P c b) + (∑ r : Fin (m + 2), Phi.grad x r * x r) * (x c * P c b) := by
      intro c
      have hsG : Phi.grad x c =
          sphereGradientVec Phi x c + (∑ r : Fin (m + 2), Phi.grad x r * x r) * x c := by
        unfold sphereGradientVec; ring
      rw [hsG, hw_eq c]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hPnu_col, hPx_col]; ring
  have hdw_P :
      ∀ r : Fin (m + 2),
        (∑ c : Fin (m + 2), ambientSphereGradDeriv Phi x r c * P c b) =
          (∑ c : Fin (m + 2), Phi.hess x r c * P c b) -
            x r * (∑ k : Fin (m + 2), ∑ c : Fin (m + 2), x k * Phi.hess x k c * P c b) -
            (∑ k : Fin (m + 2), Phi.grad x k * x k) * P r b := by
    intro r
    unfold ambientSphereGradDeriv
    have hddot :
        ∀ c : Fin (m + 2),
          (∑ k : Fin (m + 2), (Phi.hess x k c * x k + Phi.grad x k * (if c = k then 1 else 0))) =
            (∑ k : Fin (m + 2), x k * Phi.hess x k c) + Phi.grad x c := by
      intro c
      rw [Finset.sum_add_distrib]
      have h1 : (∑ k : Fin (m + 2), Phi.hess x k c * x k) =
          ∑ k : Fin (m + 2), x k * Phi.hess x k c :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have h2 : (∑ k : Fin (m + 2), Phi.grad x k * (if c = k then (1 : ℝ) else 0)) =
          Phi.grad x c := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
        have hoff : ∑ k ∈ Finset.univ.erase c,
            Phi.grad x k * (if c = k then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero (fun k hk => by simp [Ne.symm (Finset.ne_of_mem_erase hk)])
        rw [hoff, add_zero]; simp
      rw [h1, h2]
    have hpt :
        ∀ c : Fin (m + 2),
          (Phi.hess x r c -
            (((∑ k : Fin (m + 2), (Phi.hess x k c * x k + Phi.grad x k * (if c = k then 1 else 0))) * x r) +
              (∑ k : Fin (m + 2), Phi.grad x k * x k) * (if c = r then 1 else 0))) * P c b =
          Phi.hess x r c * P c b -
            x r * ((∑ k : Fin (m + 2), x k * Phi.hess x k c * P c b) + Phi.grad x c * P c b) -
            (∑ k : Fin (m + 2), Phi.grad x k * x k) * (if c = r then P r b else 0) := by
      intro c
      rw [hddot c]
      by_cases hcr : c = r
      · subst hcr; simp
        have hs1 : (∑ k : Fin (m + 2), x k * Phi.hess x k c) * x c * P c b =
            x c * ∑ k : Fin (m + 2), x k * Phi.hess x k c * P c b := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        linarith
      · simp [hcr]
        have hs1 : (∑ k : Fin (m + 2), x k * Phi.hess x k c) * x r * P c b =
            x r * ∑ k : Fin (m + 2), x k * Phi.hess x k c * P c b := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        linarith
    rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_add_distrib, hgrad_P, add_zero, Finset.sum_comm]
    have hdelta : (∑ c : Fin (m + 2), if c = r then P r b else 0) = P r b := by simp
    rw [← Finset.mul_sum, hdelta]
  have hx_nu : (∑ r : Fin (m + 2), nu r * x r) = 0 := by
    dsimp [nu]; unfold sphereUnitNormalVec sphereGradientVec
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    have hnum :
        (∑ r : Fin (m + 2),
          (Phi.grad x r - (∑ k : Fin (m + 2), Phi.grad x k * x k) * x r) * x r) = 0 := by
      have hp : ∀ r : Fin (m + 2),
          (Phi.grad x r - (∑ k : Fin (m + 2), Phi.grad x k * x k) * x r) * x r =
            Phi.grad x r * x r - (∑ k : Fin (m + 2), Phi.grad x k * x k) * (x r) ^ 2 :=
        fun _ => by ring
      simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ r, Phi.grad x r * x r) - (∑ k, Phi.grad x k * x k) * vecNormSq x = 0
      rw [hx1]; ring
    rw [hnum, zero_div]
  have hdwn_P :
      (∑ c : Fin (m + 2),
        ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
          (2 * wn)) * P c b) =
      ∑ r : Fin (m + 2), ∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b := by
    have h1 :
        ∀ c : Fin (m + 2),
          ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
            (2 * wn)) * P c b =
          ∑ r : Fin (m + 2), nu r * (ambientSphereGradDeriv Phi x r c * P c b) := by
      intro c
      simp_rw [hw_eq]
      have hnum :
          (∑ r : Fin (m + 2), 2 * (wn * nu r) * ambientSphereGradDeriv Phi x r c) =
            (2 * wn) * ∑ r : Fin (m + 2), nu r * ambientSphereGradDeriv Phi x r c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hwn_ne), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_comm]
    have h2 :
        ∀ r : Fin (m + 2),
          (∑ c : Fin (m + 2), nu r * (ambientSphereGradDeriv Phi x r c * P c b)) =
            (∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b) -
              (nu r * x r) * (∑ k : Fin (m + 2), ∑ c : Fin (m + 2), x k * Phi.hess x k c * P c b) -
              (∑ k : Fin (m + 2), Phi.grad x k * x k) * (nu r * P r b) := by
      intro r
      rw [← Finset.mul_sum, hdw_P r]
      have hm : nu r * (∑ c : Fin (m + 2), Phi.hess x r c * P c b) =
          ∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    rw [Finset.sum_congr rfl (fun r _ => h2 r), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hx_nu, zero_mul, sub_zero, ← Finset.mul_sum, hPnu_col, mul_zero, sub_zero]
  unfold tangentialJacobianEntry ambientUnitNormalDeriv
  change (∑ c : Fin (m + 2),
    ((ambientSphereGradDeriv Phi x a c * wn -
      sphereGradientVec Phi x a *
        ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
          (2 * wn))) / wn ^ 2) * P c b) = -shapeOperatorEntry Phi x a b
  have hpull :
      (∑ c : Fin (m + 2),
        ((ambientSphereGradDeriv Phi x a c * wn -
          sphereGradientVec Phi x a *
            ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn))) / wn ^ 2) * P c b) =
      (wn * (∑ c : Fin (m + 2), ambientSphereGradDeriv Phi x a c * P c b) -
        (wn * nu a) *
          (∑ c : Fin (m + 2),
            ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn)) * P c b)) / wn ^ 2 := by
    rw [hw_eq a]
    have hp : ∀ c : Fin (m + 2),
        ((ambientSphereGradDeriv Phi x a c * wn -
          (wn * nu a) *
            ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn))) / wn ^ 2) * P c b =
        (wn * (ambientSphereGradDeriv Phi x a c * P c b) -
          (wn * nu a) *
            (((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn)) * P c b)) * (wn ^ 2)⁻¹ :=
      fun _ => by rw [div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), ← Finset.sum_mul, ← div_eq_mul_inv,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hpull, hdw_P a, hdwn_P]
  unfold shapeOperatorEntry
  change (wn * ((∑ c, Phi.hess x a c * P c b) -
        x a * (∑ r, ∑ c, x r * Phi.hess x r c * P c b) -
        (∑ k, Phi.grad x k * x k) * P a b) -
      (wn * nu a) * (∑ r, ∑ c, nu r * Phi.hess x r c * P c b)) / wn ^ 2 =
    -((-(∑ r, ∑ c, P a r * Phi.hess x r c * P c b) +
      (∑ k, Phi.grad x k * x k) * P a b) / wn)
  have hP_expand :
      (∑ r : Fin (m + 2), ∑ c : Fin (m + 2), P a r * Phi.hess x r c * P c b) =
        (∑ c : Fin (m + 2), Phi.hess x a c * P c b) -
          x a * (∑ r : Fin (m + 2), ∑ c : Fin (m + 2), x r * Phi.hess x r c * P c b) -
          nu a * (∑ r : Fin (m + 2), ∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b) := by
    have hrow :
        ∀ r : Fin (m + 2),
          (∑ c : Fin (m + 2), P a r * Phi.hess x r c * P c b) =
            (if a = r then ∑ c : Fin (m + 2), Phi.hess x r c * P c b else 0) -
              x a * (∑ c : Fin (m + 2), x r * Phi.hess x r c * P c b) -
              nu a * (∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b) := by
      intro r
      have hPr : P a r = (if a = r then 1 else 0) - x a * x r - nu a * nu r := rfl
      rw [hPr]
      by_cases har : a = r
      · subst har; simp [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      · simp [har, Finset.mul_sum]; rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_congr rfl (fun r _ => hrow r), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hdelta :
        (∑ r : Fin (m + 2), if a = r then ∑ c : Fin (m + 2), Phi.hess x r c * P c b else 0) =
          ∑ c : Fin (m + 2), Phi.hess x a c * P c b := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ r ∈ Finset.univ.erase a,
          (if a = r then ∑ c : Fin (m + 2), Phi.hess x r c * P c b else 0) = 0 :=
        Finset.sum_eq_zero (fun r hr => by simp [Ne.symm (Finset.ne_of_mem_erase hr)])
      rw [hoff, add_zero]; simp
    rw [hdelta]
  rw [hP_expand]
  field_simp [hwn_ne]; ring

theorem pointwise_weingarten_normal_jacobian {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0)
    (a b : Fin (m + 2)) :
    tangentialJacobianEntry S.Phi (ambientUnitNormalDeriv S.Phi) x a b =
      -shapeOperatorEntry S.Phi x a b :=
  weingarten_normal_jacobian_of_unit S.Phi hx1 (S.hRegular x hx1 hx0) a b

/-- Tangential derivative of `ambientProjectorDeriv` at any unit-sphere point `x` in `regularOpenSet Phi`. -/
lemma projectorDeriv_tangential_contraction {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x))
    (a c b : Fin (m + 2)) :
    (∑ d : Fin (m + 2), ambientProjectorDeriv Phi x a c d * tangentialProjectorEntry Phi x d b) =
      -(tangentialProjectorEntry Phi x a b * x c + x a * tangentialProjectorEntry Phi x c b) +
        (shapeOperatorEntry Phi x a b * sphereUnitNormalVec Phi x c +
          sphereUnitNormalVec Phi x a * shapeOperatorEntry Phi x c b) := by
  let P := tangentialProjectorEntry Phi x
  let A := shapeOperatorEntry Phi x
  let nu := sphereUnitNormalVec Phi x
  unfold ambientProjectorDeriv
  have hp :
      ∀ d : Fin (m + 2),
        (0 - ((if d = a then 1 else 0) * x c + x a * (if d = c then 1 else 0)) -
          (ambientUnitNormalDeriv Phi x a d * nu c +
            nu a * ambientUnitNormalDeriv Phi x c d)) * P d b =
        -(if d = a then x c * P a b else 0) -
          (if d = c then x a * P c b else 0) -
          nu c * (ambientUnitNormalDeriv Phi x a d * P d b) -
          nu a * (ambientUnitNormalDeriv Phi x c d * P d b) := by
    intro d
    by_cases hda : d = a <;> by_cases hdc : d = c
    · subst hda; subst hdc; simp; ring
    · subst hda; simp [hdc]; ring
    · subst hdc; simp [hda]; ring
    · simp [hda, hdc]; ring
  change (∑ d, (0 - ((if d = a then 1 else 0) * x c + x a * (if d = c then 1 else 0)) -
      (ambientUnitNormalDeriv Phi x a d * nu c +
        nu a * ambientUnitNormalDeriv Phi x c d)) * P d b) = _
  rw [Finset.sum_congr rfl (fun d _ => hp d), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hd1 : (∑ d : Fin (m + 2), if d = a then x c * P a b else 0) = x c * P a b := by simp
  have hd2 : (∑ d : Fin (m + 2), if d = c then x a * P c b else 0) = x a * P c b := by simp
  have hw1 : (∑ d : Fin (m + 2), ambientUnitNormalDeriv Phi x a d * P d b) = -A a b :=
    weingarten_normal_jacobian_of_unit Phi hx1 hreg a b
  have hw2 : (∑ d : Fin (m + 2), ambientUnitNormalDeriv Phi x c d * P d b) = -A c b :=
    weingarten_normal_jacobian_of_unit Phi hx1 hreg c b
  rw [Finset.sum_neg_distrib, hd1, hd2, hw1, hw2]; ring

/-- Pointwise divergence identity `div_Σ(∇_Σ f)(x) = Δ_Σ f(x)` at every `x ∈ S.carrier`. -/
lemma tangentialDiv_ambientGradJacobian_eq_laplaceBeltrami {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) (f : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0) :
    tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x =
      minimalSurfaceLaplaceBeltrami S.Phi f x := by
  have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
  let P := tangentialProjectorEntry S.Phi x
  let A := shapeOperatorEntry S.Phi x
  let nu := sphereUnitNormalVec S.Phi x
  let g := tangentialGradVec S.Phi f x
  let H := minimalSurfaceHessianEntry S.Phi f x
  let Dg := tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x
  obtain ⟨hPsym, hPx, hPnu, hPidem, hPtr⟩ :
      (∀ i j : Fin (m + 2), P i j = P j i) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * nu j = 0) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
      (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
    tangentialProjector_basic_props S.Phi hx1 hreg
  obtain ⟨hAsym, _, hAP, hAtr⟩ :
      (∀ i j : Fin (m + 2), A i j = A j i) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * A k j = A i j) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), A i k * P k j = A i j) ∧
      (∑ i : Fin (m + 2), A i i) = 0 :=
    shapeOperator_basic_props S hx1 hx0
  have hAnu : ∀ c : Fin (m + 2), (∑ a : Fin (m + 2), A a c * nu a) = 0 := by
    intro c
    have hp : ∀ a : Fin (m + 2), A a c * nu a = ∑ k : Fin (m + 2), A c k * (P k a * nu a) := by
      intro a
      rw [hAsym a c, ← hAP c a, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    simp_rw [hp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.mul_sum, hPnu k, mul_zero])
  have hgx : (∑ a : Fin (m + 2), x a * g a) = 0 := by
    dsimp [g]; unfold tangentialGradVec
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hp : ∀ c : Fin (m + 2),
        (∑ a : Fin (m + 2), x a * (P a c * f.grad x c)) =
          (∑ a : Fin (m + 2), P c a * x a) * f.grad x c := by
      intro c; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => by rw [hPsym c a]; ring)
    rw [Finset.sum_congr rfl (fun c _ => hp c)]
    refine Finset.sum_eq_zero (fun c _ => by rw [hPx c, zero_mul])
  have hDg :
      ∀ a b : Fin (m + 2),
        Dg a b = H a b + nu a * (∑ c : Fin (m + 2), A b c * g c) - x a * g b := by
    intro a b
    have hdP_P :
        ∀ c : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) =
            -(P a b * x c + x a * P c b) + (A a b * nu c + nu a * A c b) := fun c =>
      projectorDeriv_tangential_contraction S.Phi hx1 hreg a c b
    have hA_gf :
        (∑ c : Fin (m + 2), A c b * f.grad x c) = ∑ k : Fin (m + 2), A b k * g k := by
      dsimp [g]; unfold tangentialGradVec
      have hrhs :
          (∑ k : Fin (m + 2), A b k * ∑ c : Fin (m + 2), P k c * f.grad x c) =
            ∑ c : Fin (m + 2), (∑ k : Fin (m + 2), A b k * P k c) * f.grad x c := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hrhs]
      refine Finset.sum_congr rfl (fun c _ => by rw [hAP b c, hAsym b c])
    have hP_gf : (∑ c : Fin (m + 2), P c b * f.grad x c) = g b := by
      dsimp [g]; unfold tangentialGradVec
      refine Finset.sum_congr rfl (fun c _ => by rw [hPsym c b])
    dsimp [Dg]; unfold tangentialJacobianEntry ambientGradJacobian
    change (∑ d, (∑ c, (ambientProjectorDeriv S.Phi x a c d * f.grad x c +
        P a c * f.hess x c d)) * P d b) = _
    have hswap :
        (∑ d : Fin (m + 2),
          (∑ c : Fin (m + 2), (ambientProjectorDeriv S.Phi x a c d * f.grad x c +
            P a c * f.hess x c d)) * P d b) =
        (∑ c : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) * f.grad x c) +
          (∑ c : Fin (m + 2), ∑ d : Fin (m + 2), P a c * f.hess x c d * P d b) := by
      simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun _ _ => by ring))
      · rw [Finset.sum_comm]
    rw [hswap]
    have hfirst :
        (∑ c : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) * f.grad x c) =
        -(∑ c : Fin (m + 2), x c * f.grad x c) * P a b - x a * g b +
          (∑ c : Fin (m + 2), nu c * f.grad x c) * A a b +
          nu a * (∑ k : Fin (m + 2), A b k * g k) := by
      simp_rw [hdP_P]
      have hp : ∀ c : Fin (m + 2),
          (-(P a b * x c + x a * P c b) + (A a b * nu c + nu a * A c b)) * f.grad x c =
            -P a b * (x c * f.grad x c) - x a * (P c b * f.grad x c) +
              A a b * (nu c * f.grad x c) + nu a * (A c b * f.grad x c) :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hP_gf, hA_gf]
      ring
    rw [hfirst]
    dsimp [H]; unfold minimalSurfaceHessianEntry
    change (-(∑ c, x c * f.grad x c) * P a b - x a * g b +
        (∑ c, nu c * f.grad x c) * A a b + nu a * (∑ k, A b k * g k)) +
      (∑ c, ∑ d, P a c * f.hess x c d * P d b) =
      ((∑ r, ∑ l, P a r * f.hess x r l * P l b) +
        (∑ r, nu r * f.grad x r) * A a b - (∑ r, x r * f.grad x r) * P a b) +
      nu a * (∑ c, A b c * g c) - x a * g b
    ring
  have htrH : matTrace H = minimalSurfaceLaplaceBeltrami S.Phi f x := by
    unfold matTrace
    have htrP_hess :
        (∑ a : Fin (m + 2), ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
          P a r * f.hess x r l * P l a) =
        (∑ r : Fin (m + 2), f.hess x r r) -
          (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), x r * f.hess x r l * x l) -
          (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), nu r * f.hess x r l * nu l) := by
      have h1 :
          (∑ a : Fin (m + 2), ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
            P a r * f.hess x r l * P l a) =
          ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P l r * f.hess x r l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hp : ∀ a : Fin (m + 2), P a r * f.hess x r l * P l a = (P l a * P a r) * f.hess x r l :=
          fun _ => by ring
        rw [Finset.sum_congr rfl (fun a _ => hp a), ← Finset.sum_mul, hPidem l r]
      rw [h1]
      have h2 :
          ∀ r l : Fin (m + 2),
            P l r * f.hess x r l =
              (if l = r then f.hess x r l else 0) -
                x r * f.hess x r l * x l - nu r * f.hess x r l * nu l := by
        intro r l
        have hPlr : P l r = (if l = r then 1 else 0) - x l * x r - nu l * nu r := rfl
        rw [hPlr]
        by_cases hlr : l = r
        · subst hlr; simp; ring
        · simp [hlr]; ring
      simp_rw [h2, Finset.sum_sub_distrib]
      have hdiag :
          (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), if l = r then f.hess x r l else 0) =
            ∑ r : Fin (m + 2), f.hess x r r :=
        Finset.sum_congr rfl (fun r _ => by simp)
      rw [hdiag]
    dsimp [H]; unfold minimalSurfaceHessianEntry
    change (∑ a, ((∑ r, ∑ l, P a r * f.hess x r l * P l a) +
        (∑ r, nu r * f.grad x r) * A a a - (∑ r, x r * f.grad x r) * P a a)) = _
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htrP_hess, hAtr, hPtr]
    unfold minimalSurfaceLaplaceBeltrami
    dsimp [nu]
    have hgx_f : (∑ r : Fin (m + 2), x r * f.grad x r) = ∑ r : Fin (m + 2), f.grad x r * x r :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hgx_f]; ring
  rw [tangentialDivExpr_eq_trace_jacobian S.Phi _ hx1 hreg]
  change (∑ a : Fin (m + 2), Dg a a) = _
  simp_rw [hDg]
  have hAnu_g : (∑ a : Fin (m + 2), nu a * (∑ c : Fin (m + 2), A a c * g c)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hp : ∀ c : Fin (m + 2), (∑ a : Fin (m + 2), nu a * (A a c * g c)) =
        (∑ a : Fin (m + 2), A a c * nu a) * g c := by
      intro c; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_congr rfl (fun c _ => hp c)]
    refine Finset.sum_eq_zero (fun c _ => by rw [hAnu c, zero_mul])
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hAnu_g, hgx]
  change matTrace H + 0 - 0 = _
  rw [htrH]; ring

/-- **Pointwise Green First-Order Tangential Divergence Identity**:
For `W_{f, h}(y) = f(y) ∇_Σ h(y)`, `W_{f, h}` is tangent to `S.carrier`, has continuous partials on
`regularOpenSet S.Phi`, and satisfies
`div_Σ(f ∇_Σ h)(x) = ⟨∇_Σ f(x), ∇_Σ h(x)⟩ + f(x) Δ_Σ h(x)` at every `x ∈ S.carrier`. -/
theorem pointwise_green_divergence_identity {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (f h : TwiceDiffAmbientFunction (m + 2)) :
    ∃ DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ,
      (∀ a : Fin (m + 2),
        HasContPartialsOn (regularOpenSet S.Phi)
          (fun y => f.val y * tangentialGradVec S.Phi h y a)
          (fun y b => DW y a b)) ∧
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
        (∀ a : Fin (m + 2),
          (∑ b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b *
              (f.val x * tangentialGradVec S.Phi h x b)) =
          f.val x * tangentialGradVec S.Phi h x a) ∧
        tangentialDivExpr S.Phi DW x =
          (∑ a : Fin (m + 2),
            tangentialGradVec S.Phi f x a * tangentialGradVec S.Phi h x a) +
          f.val x * minimalSurfaceLaplaceBeltrami S.Phi h x) := by
  let U := regularOpenSet S.Phi
  let DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
    fun y a b => f.grad y b * tangentialGradVec S.Phi h y a +
      f.val y * ambientGradJacobian S.Phi h y a b
  refine ⟨DW, ?_, ?_⟩
  · intro a
    exact (twiceDiff_val_hasContPartialsOn f U).mul
      f.continuous_val.continuousOn
      (tangentialGradVec_hasContPartialsOn S.Phi h a).1
      (tangentialGradVec_hasContPartialsOn S.Phi h a).2
  · intro x hx1 hx0
    have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
    obtain ⟨_, _, _, hPidem, _⟩ := tangentialProjector_basic_props S.Phi hx1 hreg
    have hdiv_h := tangentialDiv_ambientGradJacobian_eq_laplaceBeltrami S h hx1 hx0
    refine ⟨?_, ?_⟩
    · intro a
      unfold tangentialGradVec
      have h1 :
          (∑ b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b *
              (f.val x * ∑ c : Fin (m + 2), tangentialProjectorEntry S.Phi x b c * h.grad x c)) =
          f.val x * ∑ c : Fin (m + 2),
            (∑ b : Fin (m + 2),
              tangentialProjectorEntry S.Phi x a b * tangentialProjectorEntry S.Phi x b c) *
              h.grad x c := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl (fun c _ => by rw [hPidem a c])
    · unfold tangentialDivExpr
      dsimp [DW]
      have hp :
          ∀ a b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b *
              (f.grad x b * tangentialGradVec S.Phi h x a +
                f.val x * ambientGradJacobian S.Phi h x a b) =
            (tangentialProjectorEntry S.Phi x a b * f.grad x b) * tangentialGradVec S.Phi h x a +
              f.val x * (tangentialProjectorEntry S.Phi x a b * ambientGradJacobian S.Phi h x a b) :=
        fun _ _ => by ring
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      change (∑ a, tangentialGradVec S.Phi f x a * tangentialGradVec S.Phi h x a) +
          f.val x * tangentialDivExpr S.Phi (ambientGradJacobian S.Phi h) x = _
      rw [hdiv_h]

namespace HasContPartialsOn

lemma add {n : ℕ} {U : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → ℝ}
    {gF gG : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) (hG : HasContPartialsOn U G gG) :
    HasContPartialsOn U (fun y => F y + G y) (fun y k => gF y k + gG y k) where
  grad_contOn := fun i => (hF.grad_contOn i).add (hG.grad_contOn i)
  hasDerivAt_line := fun y hy u => by
    refine ((hF.hasDerivAt_line y hy u).add (hG.hasDerivAt_line y hy u)).congr_deriv ?_
    simp_rw [add_mul, Finset.sum_add_distrib]

lemma neg {n : ℕ} {U : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {gF : (Fin n → ℝ) → Fin n → ℝ} (hF : HasContPartialsOn U F gF) :
    HasContPartialsOn U (fun y => -F y) (fun y k => -gF y k) where
  grad_contOn := fun i => (hF.grad_contOn i).neg
  hasDerivAt_line := fun y hy u => by
    refine (hF.hasDerivAt_line y hy u).neg.congr_deriv ?_
    simp_rw [neg_mul, Finset.sum_neg_distrib]

end HasContPartialsOn

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
