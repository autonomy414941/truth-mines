import TruthMines.ChernMinimalHypersurfaceSecondGap.QuarticOmoriYauCascadeEngine
import Mathlib.Analysis.Matrix.Spectrum

/-!
# General-Orthonormal-Frame 5-Jet Geometrization of CSC Minimal Hypersurfaces in `𝕊ⁿ⁺¹(1)`

Eliminates both the principal-frame assumption and all pre-packaged Simons / Peng–Terng curvature
identities from the geometric input of our Chern Second Gap pinching pipeline:

1. **`GaussCodazziCSCMinimalJet n S`**: encodes the 5-jet `(h₂, h₃, h₄, h₅)` of the second
   fundamental form in an **arbitrary** parallel-at-`p` orthonormal frame of a minimal hypersurface
   `X : Mⁿ → 𝕊ⁿ⁺¹(1)` with constant squared norm `|h|² = S`, assuming **only**:
   - symmetry of `h₂` and Codazzi symmetry of the first three indices of `h₃, h₄, h₅`;
   - Ricci commutation for `∇²h` (`ricci_comm_2`), its first covariant derivative
     (`ricci_comm_2_deriv`), and Ricci commutation for `∇³h` (`ricci_comm_3`), with intrinsic
     curvature given by the Gauss equation `gaussCurvR h₂`;
   - vanishing trace `tr(h) = 0` and its covariant derivatives (`minimal_covariant_1/2/3`);
   - constant squared norm `|h|² = S` and its covariant derivatives (`const_norm_1/2/3`,
     `const_grad_laplacian`).
2. **Pure-Kernel Derivation of Simons and Peng–Terng Identities in Arbitrary Frames**:
   - `simons_laplacian`: `∑_l h₄(i, j, l, l) = (n - S) h₂(i, j)`;
   - `norm_h3_sq`: `|∇h|² = ∑_{i,j,k} h₃(i, j, k)² = S (S - n)`;
   - `simons_laplacian_deriv`: `∑_l h₅(i, j, l, l, m) = (n - S) h₃(i, j, m)`;
   - `peng_terng_grad_orth`: `∑_{i,j,k} h₃(i, j, k) h₄(i, j, k, m) = 0`;
   - `peng_terng_fourth_norm`:
     `|∇²h|² = (S - 2 n - 3)(S - n) S + 3 (genTermA - 2 genTermB)`.
3. **Spectral Frame Diagonalization (`toPrincipalJet`) and General-Frame Pinching Models**:
   applies `Matrix.IsHermitian.eigenvectorUnitary` to rotate any `GaussCodazziCSCMinimalJet n S`
   into a verified `CSCMinimalHypersurfaceJet n S`, proves `O(n)`-frame invariance of `f₃, f₄`,
   `quarticPotential`, `|∇ F_{μ0, μ1}|`, and `Δ F_{μ0, μ1}`, defines `GaussCodazziCompactModel n S`
   and `GaussCodazziCompleteModel n S`, and verifies three non-vacuous 5-jet models including an
   explicitly non-diagonal `(3/5, 4/5)`-rotated 4D Clifford torus (`h₂(0, 1) = 24 / 25 ≠ 0`) and
   Cartan's 3D isoparametric minimal hypersurface (`n = 3, S = 6`, exact 60-arm 5-tensor).
-/

set_option autoImplicit false

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

open scoped BigOperators Topology

/-! ## Section 1: Gauss Curvature Tensor and General-Orthonormal-Frame 5-Jet -/

/-- Intrinsic Riemann curvature tensor `R_{abcd}` in an arbitrary orthonormal frame via the Gauss
equation for a hypersurface in the unit sphere `𝕊ⁿ⁺¹(1)`:
`R_{abcd} = (δ_{ac} δ_{bd} - δ_{ad} δ_{bc}) + (h_{ac} h_{bd} - h_{ad} h_{bc})`. -/
def gaussCurvR {n : ℕ} (h2 : Fin n → Fin n → ℝ) (a b c d : Fin n) : ℝ :=
  (kroneckerReal a c * kroneckerReal b d - kroneckerReal a d * kroneckerReal b c) +
    (h2 a c * h2 b d - h2 a d * h2 b c)

/-- First covariant derivative `∇_m R_{abcd}` of the Gauss curvature tensor in an arbitrary
parallel-at-`p` orthonormal frame. -/
def gaussCurvR1 {n : ℕ} (h2 : Fin n → Fin n → ℝ) (h3 : Fin n → Fin n → Fin n → ℝ)
    (a b c d m : Fin n) : ℝ :=
  h3 a c m * h2 b d + h2 a c * h3 b d m - h3 a d m * h2 b c - h2 a d * h3 b c m

/-- **General-Orthonormal-Frame 5-Jet of a CSC Minimal Hypersurface in `𝕊ⁿ⁺¹(1)`**:
assumes **no** principal-curvature diagonalization of `h₂` and **no** Simons or Peng–Terng formulas,
recording only Gauss–Codazzi–Ricci commutation and covariant derivatives of `tr(h) = 0` and
`|h|² = S`. -/
structure GaussCodazziCSCMinimalJet (n : ℕ) (S : ℝ) where
  h2 : Fin n → Fin n → ℝ
  h3 : Fin n → Fin n → Fin n → ℝ
  h4 : Fin n → Fin n → Fin n → Fin n → ℝ
  h5 : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ
  h2_symm : ∀ i j : Fin n, h2 i j = h2 j i
  minimal_trace : ∑ i : Fin n, h2 i i = 0
  norm_sq : ∑ i : Fin n, ∑ j : Fin n, (h2 i j) ^ 2 = S
  codazzi_symm_left : ∀ i j k : Fin n, h3 i j k = h3 j i k
  codazzi_symm_right : ∀ i j k : Fin n, h3 i j k = h3 i k j
  h4_symm_12 : ∀ i j k l : Fin n, h4 i j k l = h4 j i k l
  h4_symm_23 : ∀ i j k l : Fin n, h4 i j k l = h4 i k j l
  h5_symm_12 : ∀ i j k l m : Fin n, h5 i j k l m = h5 j i k l m
  h5_symm_23 : ∀ i j k l m : Fin n, h5 i j k l m = h5 i k j l m
  ricci_comm_2 :
    ∀ i j k l : Fin n,
      h4 i j k l - h4 i j l k =
        (∑ p : Fin n, h2 p j * gaussCurvR h2 p i k l) +
          (∑ p : Fin n, h2 i p * gaussCurvR h2 p j k l)
  ricci_comm_2_deriv :
    ∀ i j k l m : Fin n,
      h5 i j k l m - h5 i j l k m =
        (∑ p : Fin n, (h3 p j m * gaussCurvR h2 p i k l +
          h2 p j * gaussCurvR1 h2 h3 p i k l m)) +
        (∑ p : Fin n, (h3 i p m * gaussCurvR h2 p j k l +
          h2 i p * gaussCurvR1 h2 h3 p j k l m))
  ricci_comm_3 :
    ∀ i j k l m : Fin n,
      h5 i j k l m - h5 i j k m l =
        (∑ p : Fin n, h3 p j k * gaussCurvR h2 p i l m) +
        (∑ p : Fin n, h3 i p k * gaussCurvR h2 p j l m) +
        (∑ p : Fin n, h3 i j p * gaussCurvR h2 p k l m)
  minimal_covariant_1 : ∀ k : Fin n, ∑ i : Fin n, h3 i i k = 0
  minimal_covariant_2 : ∀ k l : Fin n, ∑ i : Fin n, h4 i i k l = 0
  minimal_covariant_3 : ∀ k l m : Fin n, ∑ i : Fin n, h5 i i k l m = 0
  const_norm_1 : ∀ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, h2 i j * h3 i j k = 0
  const_norm_2 :
    ∀ k l : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, h2 i j * h4 i j k l) +
        (∑ i : Fin n, ∑ j : Fin n, h3 i j k * h3 i j l) = 0
  const_norm_3 :
    ∀ k l m : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, h2 i j * h5 i j k l m) +
        (∑ i : Fin n, ∑ j : Fin n, h3 i j m * h4 i j k l) +
        (∑ i : Fin n, ∑ j : Fin n, h3 i j k * h4 i j l m) +
        (∑ i : Fin n, ∑ j : Fin n, h3 i j l * h4 i j k m) = 0
  const_grad_laplacian :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (h4 i j k l) ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, h3 i j k * h5 i j k l l) = 0

namespace GaussCodazziCSCMinimalJet

/-! ## Section 2: Derivation of Simons and Peng–Terng Identities in Arbitrary Frames -/

theorem h3_symm_13 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) (i j k : Fin n) :
    G.h3 i j k = G.h3 k j i := by
  rw [G.codazzi_symm_right i j k, G.codazzi_symm_left i k j, G.codazzi_symm_right k i j]

theorem h3_trace_right {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) (i : Fin n) :
    (∑ l : Fin n, G.h3 i l l) = 0 := by
  have hrew : (∑ l : Fin n, G.h3 i l l) = ∑ l : Fin n, G.h3 l l i :=
    Finset.sum_congr rfl fun l _ => by rw [G.codazzi_symm_left i l l, G.codazzi_symm_right l i l]
  rw [hrew, G.minimal_covariant_1 i]

/-- Ricci contraction `∑_l R_{plkl} = (n - 1) δ_{pk} - ∑_l h_{pl} h_{lk}` of `gaussCurvR`. -/
theorem sum_gaussCurvR_ricci {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) (p k : Fin n) :
    (∑ l : Fin n, gaussCurvR G.h2 p l k l) =
      ((n : ℝ) - 1) * kroneckerReal p k - ∑ l : Fin n, G.h2 p l * G.h2 l k := by
  unfold gaussCurvR
  simp only [kroneckerReal_self, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, G.minimal_trace, mul_zero, zero_sub]
  have h1 : (∑ _l : Fin n, kroneckerReal p k) = (n : ℝ) * kroneckerReal p k := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h2 : (∑ l : Fin n, kroneckerReal p l * kroneckerReal l k) = kroneckerReal p k :=
    sum_kroneckerReal_mul p (fun l => kroneckerReal l k)
  rw [h1, h2]
  ring

/-- **General-Frame Simons Laplacian Identity**:
`∑_l h_{ijll} = (n - S) h_{ij}` proved purely from `ricci_comm_2`, Codazzi symmetry,
`minimal_covariant_2`, `minimal_trace`, and `norm_sq`. -/
theorem simons_laplacian {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) (i j : Fin n) :
    (∑ l : Fin n, G.h4 i j l l) = ((n : ℝ) - S) * G.h2 i j := by
  have hpt : ∀ l : Fin n,
      G.h4 i j l l = G.h4 l l i j +
        ((∑ p : Fin n, G.h2 p l * gaussCurvR G.h2 p i j l) +
          (∑ p : Fin n, G.h2 i p * gaussCurvR G.h2 p l j l)) := by
    intro l
    have h1 : G.h4 i j l l = G.h4 i l j l := G.h4_symm_23 i j l l
    have h2 : G.h4 i l l j = G.h4 l l i j := by
      rw [G.h4_symm_12 i l l j, G.h4_symm_23 l i l j]
    have hrc := G.ricci_comm_2 i l j l
    rw [h1, ← h2]
    linarith
  simp_rw [hpt, Finset.sum_add_distrib, G.minimal_covariant_2 i j, zero_add]
  have hB :
      (∑ l : Fin n, ∑ p : Fin n, G.h2 i p * gaussCurvR G.h2 p l j l) =
        ((n : ℝ) - 1) * G.h2 i j -
          ∑ p : Fin n, ∑ l : Fin n, G.h2 i p * G.h2 p l * G.h2 l j := by
    rw [Finset.sum_comm]
    have hinner :
        (∑ p : Fin n, ∑ l : Fin n, G.h2 i p * gaussCurvR G.h2 p l j l) =
          ∑ p : Fin n, G.h2 i p * (((n : ℝ) - 1) * kroneckerReal p j -
            ∑ l : Fin n, G.h2 p l * G.h2 l j) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum, G.sum_gaussCurvR_ricci p j]
    rw [hinner]
    have hsplit :
        (∑ p : Fin n, G.h2 i p * (((n : ℝ) - 1) * kroneckerReal p j -
            ∑ l : Fin n, G.h2 p l * G.h2 l j)) =
          ((n : ℝ) - 1) * (∑ p : Fin n, G.h2 i p * kroneckerReal p j) -
            ∑ p : Fin n, ∑ l : Fin n, G.h2 i p * G.h2 p l * G.h2 l j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => by ring
      · refine Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit, sum_mul_kroneckerReal j (fun p => G.h2 i p)]
  have hA :
      (∑ l : Fin n, ∑ p : Fin n, G.h2 p l * gaussCurvR G.h2 p i j l) =
        G.h2 i j - S * G.h2 i j +
          ∑ p : Fin n, ∑ l : Fin n, G.h2 i p * G.h2 p l * G.h2 l j := by
    unfold gaussCurvR
    have hexp :
        (∑ l : Fin n, ∑ p : Fin n,
          G.h2 p l * ((kroneckerReal p j * kroneckerReal i l -
            kroneckerReal p l * kroneckerReal i j) +
            (G.h2 p j * G.h2 i l - G.h2 p l * G.h2 i j))) =
        (∑ l : Fin n, kroneckerReal i l * (∑ p : Fin n, kroneckerReal j p * G.h2 p l)) -
          kroneckerReal i j * (∑ l : Fin n, ∑ p : Fin n, kroneckerReal l p * G.h2 p l) +
          (∑ l : Fin n, ∑ p : Fin n, G.h2 i l * G.h2 l p * G.h2 p j) -
          (∑ p : Fin n, ∑ l : Fin n, (G.h2 p l) ^ 2) * G.h2 i j := by
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun p l => (G.h2 p l) ^ 2 * G.h2 i j)]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
      rw [kroneckerReal_comm p j, kroneckerReal_comm p l, G.h2_symm p l]
      ring
    rw [hexp]
    simp_rw [sum_kroneckerReal_mul]
    rw [G.minimal_trace, G.norm_sq, mul_zero, sub_zero, G.h2_symm j i]
    have hcub :
        (∑ l : Fin n, ∑ p : Fin n, G.h2 i l * G.h2 l p * G.h2 p j) =
          ∑ p : Fin n, ∑ l : Fin n, G.h2 i p * G.h2 p l * G.h2 l j := by
      rw [Finset.sum_comm]
    rw [hcub]
    ring
  rw [hA, hB]
  ring

/-- **Squared Gradient Norm of the Second Fundamental Form**:
`|∇h|² = ∑_{i,j,k} h_{ijk}² = S (S - n)` derived in an arbitrary orthonormal frame from
`simons_laplacian`, `const_norm_2`, and `norm_sq`. -/
theorem norm_h3_sq {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (G.h3 i j k) ^ 2) = S * (S - (n : ℝ)) := by
  have hsum :
      (∑ k : Fin n, ((∑ i : Fin n, ∑ j : Fin n, G.h2 i j * G.h4 i j k k) +
        (∑ i : Fin n, ∑ j : Fin n, (G.h3 i j k) ^ 2))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simpa [sq] using G.const_norm_2 k k
  rw [Finset.sum_add_distrib] at hsum
  have hfirst :
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, G.h2 i j * G.h4 i j k k) =
        ((n : ℝ) - S) * S := by
    calc
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, G.h2 i j * G.h4 i j k k)
          = ∑ i : Fin n, ∑ j : Fin n, G.h2 i j * (∑ k : Fin n, G.h4 i j k k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin n, ∑ j : Fin n, ((n : ℝ) - S) * (G.h2 i j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [G.simons_laplacian i j]; ring
      _ = ((n : ℝ) - S) * S := by
            simp_rw [← Finset.mul_sum, G.norm_sq]
  have hsec :
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (G.h3 i j k) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (G.h3 i j k) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hfirst, hsec] at hsum
  linarith

/-- **Differentiated General-Frame Simons Identity**:
`∑_l h_{ijllm} = (n - S) h_{ijm}` derived purely from `ricci_comm_2_deriv`, Codazzi symmetry,
`minimal_covariant_3`, `minimal_trace`, `minimal_covariant_1`, `norm_sq`, and `const_norm_1`. -/
theorem simons_laplacian_deriv {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S)
    (i j m : Fin n) :
    (∑ l : Fin n, G.h5 i j l l m) = ((n : ℝ) - S) * G.h3 i j m := by
  have hpt : ∀ l : Fin n,
      G.h5 i j l l m = G.h5 l l i j m +
        ((∑ p : Fin n, G.h3 p l m * gaussCurvR G.h2 p i j l) +
         (∑ p : Fin n, G.h2 p l * gaussCurvR1 G.h2 G.h3 p i j l m) +
         (∑ p : Fin n, G.h3 i p m * gaussCurvR G.h2 p l j l) +
         (∑ p : Fin n, G.h2 i p * gaussCurvR1 G.h2 G.h3 p l j l m)) := by
    intro l
    have h1 : G.h5 i j l l m = G.h5 i l j l m := G.h5_symm_23 i j l l m
    have h2 : G.h5 i l l j m = G.h5 l l i j m := by
      rw [G.h5_symm_12 i l l j m, G.h5_symm_23 l i l j m]
    have hrc := G.ricci_comm_2_deriv i l j l m
    simp only [Finset.sum_add_distrib] at hrc
    rw [h1, ← h2]
    linarith
  simp_rw [hpt, Finset.sum_add_distrib, G.minimal_covariant_3 i j m, zero_add]
  have hcn1 : (∑ l : Fin n, ∑ p : Fin n, G.h2 p l * G.h3 p l m) = 0 := by
    rw [Finset.sum_comm]
    exact G.const_norm_1 m
  have hS1 :
      (∑ l : Fin n, ∑ p : Fin n, G.h3 p l m * gaussCurvR G.h2 p i j l) =
        G.h3 i j m + ∑ p : Fin n, ∑ l : Fin n, G.h2 i p * G.h3 p l m * G.h2 l j := by
    unfold gaussCurvR
    have hexp :
        (∑ l : Fin n, ∑ p : Fin n,
          G.h3 p l m * ((kroneckerReal p j * kroneckerReal i l -
            kroneckerReal p l * kroneckerReal i j) +
            (G.h2 p j * G.h2 i l - G.h2 p l * G.h2 i j))) =
        (∑ l : Fin n, kroneckerReal i l * (∑ p : Fin n, kroneckerReal j p * G.h3 p l m)) -
          kroneckerReal i j * (∑ l : Fin n, ∑ p : Fin n, kroneckerReal l p * G.h3 p l m) +
          (∑ l : Fin n, ∑ p : Fin n, G.h3 p l m * G.h2 p j * G.h2 i l) -
          (∑ l : Fin n, ∑ p : Fin n, G.h2 p l * G.h3 p l m) * G.h2 i j := by
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
      rw [kroneckerReal_comm p j, kroneckerReal_comm p l]
      ring
    rw [hexp]
    simp_rw [sum_kroneckerReal_mul]
    rw [G.minimal_covariant_1 m, hcn1, mul_zero, zero_mul, sub_zero, sub_zero,
      G.codazzi_symm_left j i m]
    congr 1
    change (∑ p : Fin n, ∑ l : Fin n, G.h3 l p m * G.h2 l j * G.h2 i p) = _
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
    rw [G.codazzi_symm_left l p m]
    ring
  have hS2 :
      (∑ l : Fin n, ∑ p : Fin n, G.h2 p l * gaussCurvR1 G.h2 G.h3 p i j l m) =
        (∑ p : Fin n, ∑ l : Fin n, G.h2 i p * G.h2 p l * G.h3 l j m) +
          (∑ p : Fin n, ∑ l : Fin n, G.h3 i p m * G.h2 p l * G.h2 l j) -
          S * G.h3 i j m := by
    unfold gaussCurvR1
    have hexp :
        (∑ l : Fin n, ∑ p : Fin n,
          G.h2 p l * (G.h3 p j m * G.h2 i l + G.h2 p j * G.h3 i l m -
            G.h3 p l m * G.h2 i j - G.h2 p l * G.h3 i j m)) =
        (∑ l : Fin n, ∑ p : Fin n, G.h2 p l * G.h3 p j m * G.h2 i l) +
          (∑ l : Fin n, ∑ p : Fin n, G.h2 p l * G.h2 p j * G.h3 i l m) -
          (∑ l : Fin n, ∑ p : Fin n, G.h2 p l * G.h3 p l m) * G.h2 i j -
          (∑ p : Fin n, ∑ l : Fin n, (G.h2 p l) ^ 2) * G.h3 i j m := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun p l => (G.h2 p l) ^ 2)]
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => by ring
    rw [hexp, hcn1, G.norm_sq, zero_mul, sub_zero]
    have hc1 :
        (∑ l : Fin n, ∑ p : Fin n, G.h2 p l * G.h3 p j m * G.h2 i l) =
          ∑ p : Fin n, ∑ l : Fin n, G.h2 i p * G.h2 p l * G.h3 l j m := by
      change (∑ p : Fin n, ∑ l : Fin n, G.h2 l p * G.h3 l j m * G.h2 i p) = _
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
      rw [G.h2_symm l p]; ring
    have hc2 :
        (∑ l : Fin n, ∑ p : Fin n, G.h2 p l * G.h2 p j * G.h3 i l m) =
          ∑ p : Fin n, ∑ l : Fin n, G.h3 i p m * G.h2 p l * G.h2 l j := by
      change (∑ p : Fin n, ∑ l : Fin n, G.h2 l p * G.h2 l j * G.h3 i p m) = _
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
      rw [G.h2_symm l p]; ring
    rw [hc1, hc2]
  have hS3 :
      (∑ l : Fin n, ∑ p : Fin n, G.h3 i p m * gaussCurvR G.h2 p l j l) =
        ((n : ℝ) - 1) * G.h3 i j m -
          ∑ p : Fin n, ∑ l : Fin n, G.h3 i p m * G.h2 p l * G.h2 l j := by
    rw [Finset.sum_comm]
    have hinner :
        (∑ p : Fin n, ∑ l : Fin n, G.h3 i p m * gaussCurvR G.h2 p l j l) =
          ∑ p : Fin n, G.h3 i p m * (((n : ℝ) - 1) * kroneckerReal p j -
            ∑ l : Fin n, G.h2 p l * G.h2 l j) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum, G.sum_gaussCurvR_ricci p j]
    rw [hinner]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hkr :
        (∑ p : Fin n, G.h3 i p m * (((n : ℝ) - 1) * kroneckerReal p j)) =
          ((n : ℝ) - 1) * (∑ p : Fin n, G.h3 i p m * kroneckerReal p j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hkr, sum_mul_kroneckerReal j (fun p => G.h3 i p m)]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => by ring
  have hS4 :
      (∑ l : Fin n, ∑ p : Fin n, G.h2 i p * gaussCurvR1 G.h2 G.h3 p l j l m) =
        -(∑ p : Fin n, ∑ l : Fin n, G.h2 i p * G.h3 p l m * G.h2 l j) -
          (∑ p : Fin n, ∑ l : Fin n, G.h2 i p * G.h2 p l * G.h3 l j m) := by
    rw [Finset.sum_comm]
    unfold gaussCurvR1
    have hinner : ∀ p : Fin n,
        (∑ l : Fin n, G.h2 i p * (G.h3 p j m * G.h2 l l + G.h2 p j * G.h3 l l m -
          G.h3 p l m * G.h2 l j - G.h2 p l * G.h3 l j m)) =
        -(∑ l : Fin n, G.h2 i p * G.h3 p l m * G.h2 l j) -
          (∑ l : Fin n, G.h2 i p * G.h2 p l * G.h3 l j m) := by
      intro p
      have hx :
          (∑ l : Fin n, G.h2 i p * (G.h3 p j m * G.h2 l l + G.h2 p j * G.h3 l l m -
            G.h3 p l m * G.h2 l j - G.h2 p l * G.h3 l j m)) =
          G.h2 i p * G.h3 p j m * (∑ l : Fin n, G.h2 l l) +
            G.h2 i p * G.h2 p j * (∑ l : Fin n, G.h3 l l m) -
            (∑ l : Fin n, G.h2 i p * G.h3 p l m * G.h2 l j) -
            (∑ l : Fin n, G.h2 i p * G.h2 p l * G.h3 l j m) := by
        simp_rw [Finset.mul_sum]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hx, G.minimal_trace, G.minimal_covariant_1 m, mul_zero, mul_zero]
      ring
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hS1, hS2, hS3, hS4]
  ring

/-- **General-Frame Peng–Terng Gradient Orthogonality**:
`∑_{i,j,k} h_{ijk} h_{ijkm} = 0` derived purely from `const_norm_3`, `simons_laplacian`,
`simons_laplacian_deriv`, and `const_norm_1` with zero Peng–Terng hypotheses. -/
theorem peng_terng_grad_orth {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) (m : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, G.h3 i j k * G.h4 i j k m) = 0 := by
  have hsum :
      (∑ k : Fin n,
        ((∑ i : Fin n, ∑ j : Fin n, G.h2 i j * G.h5 i j k k m) +
         (∑ i : Fin n, ∑ j : Fin n, G.h3 i j m * G.h4 i j k k) +
         (∑ i : Fin n, ∑ j : Fin n, G.h3 i j k * G.h4 i j k m) +
         (∑ i : Fin n, ∑ j : Fin n, G.h3 i j k * G.h4 i j k m))) = 0 :=
    Finset.sum_eq_zero fun k _ => G.const_norm_3 k k m
  simp only [Finset.sum_add_distrib] at hsum
  have h1 :
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, G.h2 i j * G.h5 i j k k m) = 0 := by
    calc
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, G.h2 i j * G.h5 i j k k m)
          = ∑ i : Fin n, ∑ j : Fin n, G.h2 i j * (∑ k : Fin n, G.h5 i j k k m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ((n : ℝ) - S) * (∑ i : Fin n, ∑ j : Fin n, G.h2 i j * G.h3 i j m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [G.simons_laplacian_deriv i j m]; ring
      _ = 0 := by rw [G.const_norm_1 m, mul_zero]
  have h2 :
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, G.h3 i j m * G.h4 i j k k) = 0 := by
    calc
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, G.h3 i j m * G.h4 i j k k)
          = ∑ i : Fin n, ∑ j : Fin n, G.h3 i j m * (∑ k : Fin n, G.h4 i j k k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ((n : ℝ) - S) * (∑ i : Fin n, ∑ j : Fin n, G.h2 i j * G.h3 i j m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [G.simons_laplacian i j]; ring
      _ = 0 := by rw [G.const_norm_1 m, mul_zero]
  have h3 :
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, G.h3 i j k * G.h4 i j k m) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, G.h3 i j k * G.h4 i j k m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h1, h2, h3] at hsum
  linarith

/-- Frame-invariant cubic contraction `A = ∑_{j,k,p} (∑_i h_{pi} h_{ijk})²`
(equal to `∑_{i,j,k} λ_i² h_{ijk}²` in any principal frame). -/
def genTermA {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, (∑ i : Fin n, G.h2 p i * G.h3 i j k) ^ 2

/-- Frame-invariant cubic contraction
`B = ∑_{k,i,j,i',j'} h_{ii'} h_{jj'} h_{ijk} h_{i'j'k}`
(equal to `∑_{i,j,k} λ_i λ_j h_{ijk}²` in any principal frame). -/
def genTermB {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ i' : Fin n, ∑ j' : Fin n,
    G.h2 i i' * G.h2 j j' * G.h3 i j k * G.h3 i' j' k

/-- First fourth-order Gauss–Ricci contraction:
`T₁ = ∑_{i,j,k,l,p} h_{ijk} h_{pjl} R_{pikl} = |∇h|² + genTermB`. -/
theorem peng_terng_T1_eq {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
      G.h3 i j k * G.h3 p j l * gaussCurvR G.h2 p i k l) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (G.h3 i j k) ^ 2) + G.genTermB := by
  rw [Finset.sum_comm]
  have hper_j : ∀ j : Fin n,
      (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        G.h3 i j k * G.h3 p j l * gaussCurvR G.h2 p i k l) =
      (∑ i : Fin n, ∑ k : Fin n, (G.h3 i j k) ^ 2) +
        (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h2 i l * G.h2 k p * G.h3 i k j * G.h3 l p j) := by
    intro j
    unfold gaussCurvR
    have hsplit :
        (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h3 i j k * G.h3 p j l *
            ((kroneckerReal p k * kroneckerReal i l - kroneckerReal p l * kroneckerReal i k) +
             (G.h2 p k * G.h2 i l - G.h2 p l * G.h2 i k))) =
        (∑ i : Fin n, ∑ k : Fin n,
          G.h3 i j k * (∑ l : Fin n, kroneckerReal i l *
            (∑ p : Fin n, kroneckerReal k p * G.h3 p j l))) -
        ((∑ i : Fin n, ∑ k : Fin n, kroneckerReal i k * G.h3 i j k) *
          (∑ l : Fin n, ∑ p : Fin n, kroneckerReal l p * G.h3 p j l)) +
        (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h2 i l * G.h2 k p * G.h3 i k j * G.h3 l p j) -
        ((∑ i : Fin n, ∑ k : Fin n, G.h2 i k * G.h3 i k j) *
          (∑ l : Fin n, ∑ p : Fin n, G.h2 l p * G.h3 l p j)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun p _ => ?_
      have hs1 : G.h3 i k j = G.h3 i j k := G.codazzi_symm_right i k j
      have hs2 : G.h3 l p j = G.h3 p j l := by
        rw [G.codazzi_symm_left l p j, G.codazzi_symm_right p l j]
      have hs3 : G.h2 k p = G.h2 p k := G.h2_symm k p
      have hs4 : G.h2 l p = G.h2 p l := G.h2_symm l p
      rw [hs1, hs2, hs3, hs4, kroneckerReal_comm p k, kroneckerReal_comm p l]
      ring
    rw [hsplit]
    simp_rw [sum_kroneckerReal_mul]
    have htr : (∑ i : Fin n, G.h3 i j i) = 0 := by
      have hr : (∑ i : Fin n, G.h3 i j i) = ∑ i : Fin n, G.h3 i i j :=
        Finset.sum_congr rfl fun i _ => G.codazzi_symm_right i j i
      rw [hr, G.minimal_covariant_1 j]
    rw [htr, G.const_norm_1 j, zero_mul, sub_zero, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [G.h3_symm_13 k j i]; ring
  simp_rw [hper_j, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

/-- Second fourth-order Gauss–Ricci contraction:
`T₂ = ∑_{i,j,k,l,p} h_{ijk} h_{pj} (∇_l R_{pikl}) = genTermB - genTermA`. -/
theorem peng_terng_T2_eq {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
      G.h3 i j k * G.h2 p j * gaussCurvR1 G.h2 G.h3 p i k l l) =
      G.genTermB - G.genTermA := by
  have hpull_k :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        G.h3 i j k * G.h2 p j * gaussCurvR1 G.h2 G.h3 p i k l l) =
      ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        G.h3 i j k * G.h2 p j * gaussCurvR1 G.h2 G.h3 p i k l l := by
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hpull_k]
  have hper_k : ∀ k : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        G.h3 i j k * G.h2 p j * gaussCurvR1 G.h2 G.h3 p i k l l) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        G.h2 i l * G.h2 j p * G.h3 i j k * G.h3 l p k) -
      (∑ i : Fin n, ∑ p : Fin n, (∑ j : Fin n, G.h2 p j * G.h3 j i k) ^ 2) := by
    intro k
    unfold gaussCurvR1
    have hvan1 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h3 i j k * G.h2 p j * G.h2 p k * G.h3 i l l) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [← Finset.mul_sum, G.h3_trace_right i, mul_zero]
    have hvan2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h3 i j k * G.h2 p j * G.h2 i k * G.h3 p l l) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [← Finset.mul_sum, G.h3_trace_right p, mul_zero]
    have hsq_exp :
        (∑ i : Fin n, ∑ p : Fin n, (∑ j : Fin n, G.h2 p j * G.h3 j i k) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h2 p j * G.h2 p l * G.h3 j i k * G.h3 l i k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        (∑ p : Fin n, (∑ j : Fin n, G.h2 p j * G.h3 j i k) ^ 2)
            = ∑ p : Fin n, ∑ j : Fin n, ∑ l : Fin n,
                G.h2 p j * G.h2 p l * G.h3 j i k * G.h3 l i k := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
              G.h2 p j * G.h2 p l * G.h3 j i k * G.h3 l i k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h3 i j k * G.h2 p j *
            (G.h3 p k l * G.h2 i l + G.h2 p k * G.h3 i l l -
             G.h3 p l l * G.h2 i k - G.h2 p l * G.h3 i k l)) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h2 i l * G.h2 j p * G.h3 i j k * G.h3 l p k) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h3 i j k * G.h2 p j * G.h2 p k * G.h3 i l l) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h3 i j k * G.h2 p j * G.h2 i k * G.h3 p l l) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h2 p j * G.h2 p l * G.h3 j i k * G.h3 l i k) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun p _ => ?_
      have hs1 : G.h2 j p = G.h2 p j := G.h2_symm j p
      have hs2 : G.h3 l p k = G.h3 p k l := by
        rw [G.codazzi_symm_left l p k, G.codazzi_symm_right p l k]
      have hs3 : G.h3 j i k = G.h3 i j k := G.codazzi_symm_left j i k
      have hs4 : G.h3 l i k = G.h3 i k l := by
        rw [G.codazzi_symm_left l i k, G.codazzi_symm_right i l k]
      rw [hs1, hs2, hs3, hs4]
      ring
    rw [hsplit, hvan1, hvan2, ← hsq_exp]
    ring
  simp_rw [hper_k, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  rfl

/-- Third fourth-order Gauss–Ricci contraction:
`T₃ = ∑_{i,j,k,l,p} h_{ijk} h_{ijp} R_{plkl} = (n - 1) |∇h|² - genTermA`. -/
theorem peng_terng_T3_eq {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
      G.h3 i j k * G.h3 i j p * gaussCurvR G.h2 p l k l) =
      ((n : ℝ) - 1) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (G.h3 i j k) ^ 2) - G.genTermA := by
  have hper_ij : ∀ i j : Fin n,
      (∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        G.h3 i j k * G.h3 i j p * gaussCurvR G.h2 p l k l) =
      ((n : ℝ) - 1) * (∑ k : Fin n, (G.h3 i j k) ^ 2) -
        (∑ l : Fin n, (∑ k : Fin n, G.h2 l k * G.h3 k i j) ^ 2) := by
    intro i j
    have hric :
        (∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          G.h3 i j k * G.h3 i j p * gaussCurvR G.h2 p l k l) =
        ∑ k : Fin n, ∑ p : Fin n,
          G.h3 i j k * G.h3 i j p *
            (((n : ℝ) - 1) * kroneckerReal p k - ∑ l : Fin n, G.h2 p l * G.h2 l k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum, G.sum_gaussCurvR_ricci p k]
    rw [hric]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkr :
          (∑ p : Fin n, G.h3 i j k * G.h3 i j p * (((n : ℝ) - 1) * kroneckerReal p k)) =
            ((n : ℝ) - 1) * G.h3 i j k * (∑ p : Fin n, G.h3 i j p * kroneckerReal p k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hkr, sum_mul_kroneckerReal k (fun p => G.h3 i j p)]
      ring
    · calc
        (∑ k : Fin n, ∑ p : Fin n, G.h3 i j k * G.h3 i j p *
            (∑ l : Fin n, G.h2 p l * G.h2 l k))
            = ∑ l : Fin n, ∑ k : Fin n, ∑ p : Fin n,
                G.h2 l k * G.h2 l p * G.h3 k i j * G.h3 p i j := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext p
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
              have hs1 : G.h2 p l = G.h2 l p := G.h2_symm p l
              have hs2 : G.h3 i j k = G.h3 k i j := by
                rw [G.h3_symm_13 i j k, G.codazzi_symm_right k j i]
              have hs3 : G.h3 i j p = G.h3 p i j := by
                rw [G.h3_symm_13 i j p, G.codazzi_symm_right p j i]
              rw [hs1, hs2, hs3]
              ring
        _ = ∑ l : Fin n, (∑ k : Fin n, G.h2 l k * G.h3 k i j) ^ 2 := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
  simp_rw [hper_ij, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

/-- **General-Frame Peng–Terng Fourth-Order Squared-Norm Identity**:
`|∇²h|² = (S - 2 n - 3)(S - n) S + 3 (genTermA - 2 genTermB)` derived purely from
`ricci_comm_2_deriv`, `ricci_comm_3`, `simons_laplacian_deriv`, `norm_h3_sq`, and
`const_grad_laplacian` with **no** principal-frame assumption and **no** Peng–Terng axioms. -/
theorem peng_terng_fourth_norm {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (G.h4 i j k l) ^ 2) =
      (S - 2 * (n : ℝ) - 3) * (S - (n : ℝ)) * S + 3 * (G.genTermA - 2 * G.genTermB) := by
  have hpt : ∀ i j k l : Fin n,
      G.h3 i j k * G.h5 i j k l l =
        G.h3 i j k * G.h5 i j l l k +
        (∑ p : Fin n, G.h3 i j k * G.h3 p j l * gaussCurvR G.h2 p i k l) +
        (∑ p : Fin n, G.h3 i j k * G.h3 i p l * gaussCurvR G.h2 p j k l) +
        (∑ p : Fin n, G.h3 i j k * G.h2 p j * gaussCurvR1 G.h2 G.h3 p i k l l) +
        (∑ p : Fin n, G.h3 i j k * G.h2 i p * gaussCurvR1 G.h2 G.h3 p j k l l) +
        (∑ p : Fin n, G.h3 i j k * G.h3 p j l * gaussCurvR G.h2 p i k l) +
        (∑ p : Fin n, G.h3 i j k * G.h3 i p l * gaussCurvR G.h2 p j k l) +
        (∑ p : Fin n, G.h3 i j k * G.h3 i j p * gaussCurvR G.h2 p l k l) := by
    intro i j k l
    have hrc2 := G.ricci_comm_2_deriv i j k l l
    have hrc3 := G.ricci_comm_3 i j l k l
    have hm2 := congrArg (fun z => G.h3 i j k * z) hrc2
    have hm3 := congrArg (fun z => G.h3 i j k * z) hrc3
    simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_add_distrib] at hm2 hm3
    have h1 : ∀ p : Fin n,
        G.h3 i j k * (G.h3 p j l * gaussCurvR G.h2 p i k l) =
          G.h3 i j k * G.h3 p j l * gaussCurvR G.h2 p i k l := fun _ => by ring
    have h2 : ∀ p : Fin n,
        G.h3 i j k * (G.h2 p j * gaussCurvR1 G.h2 G.h3 p i k l l) =
          G.h3 i j k * G.h2 p j * gaussCurvR1 G.h2 G.h3 p i k l l := fun _ => by ring
    have h3 : ∀ p : Fin n,
        G.h3 i j k * (G.h3 i p l * gaussCurvR G.h2 p j k l) =
          G.h3 i j k * G.h3 i p l * gaussCurvR G.h2 p j k l := fun _ => by ring
    have h4 : ∀ p : Fin n,
        G.h3 i j k * (G.h2 i p * gaussCurvR1 G.h2 G.h3 p j k l l) =
          G.h3 i j k * G.h2 i p * gaussCurvR1 G.h2 G.h3 p j k l l := fun _ => by ring
    have h5 : ∀ p : Fin n,
        G.h3 i j k * (G.h3 i j p * gaussCurvR G.h2 p l k l) =
          G.h3 i j k * G.h3 i j p * gaussCurvR G.h2 p l k l := fun _ => by ring
    simp_rw [h1, h2, h3, h4] at hm2
    simp_rw [h1, h3, h5] at hm3
    linarith
  have hsym_T1 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        G.h3 i j k * G.h3 i p l * gaussCurvR G.h2 p j k l) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        G.h3 i j k * G.h3 p j l * gaussCurvR G.h2 p i k l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun p _ => ?_
    rw [G.codazzi_symm_left i j k, G.codazzi_symm_left i p l]
  have hsym_T2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        G.h3 i j k * G.h2 i p * gaussCurvR1 G.h2 G.h3 p j k l l) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        G.h3 i j k * G.h2 p j * gaussCurvR1 G.h2 G.h3 p i k l l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun p _ => ?_
    rw [G.codazzi_symm_left i j k, G.h2_symm i p]
  have hsim0 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, G.h3 i j k * G.h5 i j l l k) =
        ((n : ℝ) - S) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (G.h3 i j k) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, G.simons_laplacian_deriv i j k]
    ring
  have hlap :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, G.h3 i j k * G.h5 i j k l l) =
        (2 * (n : ℝ) + 3 - S) * S * (S - (n : ℝ)) + 6 * G.genTermB - 3 * G.genTermA := by
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hsim0, hsym_T1, hsym_T2, G.peng_terng_T1_eq, G.peng_terng_T2_eq, G.peng_terng_T3_eq,
      G.norm_h3_sq]
    ring
  have hcg := G.const_grad_laplacian
  linarith

end GaussCodazziCSCMinimalJet


/-! ## Section 3: Spectral Orthogonal Frame Diagonalization (`toPrincipalJet`) -/

/-- Orthogonal principal-eigenvector frame diagonalizing `G.h2`. -/
structure OrthogonalDiagFrame {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) where
  U : Fin n → Fin n → ℝ
  lam : Fin n → ℝ
  col_orth : ∀ i j : Fin n, (∑ a : Fin n, U a i * U a j) = kroneckerReal i j
  row_orth : ∀ a b : Fin n, (∑ i : Fin n, U a i * U b i) = kroneckerReal a b
  eigen_col : ∀ a i : Fin n, (∑ b : Fin n, G.h2 a b * U b i) = lam i * U a i

namespace GaussCodazziCSCMinimalJet

/-- Canonical real spectral diagonalization of `G.h2` via `Matrix.IsHermitian.eigenvectorUnitary`. -/
noncomputable def canonicalDiagFrame {n : ℕ} {S : ℝ}
    (G : GaussCodazziCSCMinimalJet n S) : OrthogonalDiagFrame G := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => G.h2 a b
  have hA : A.IsHermitian := by
    ext a b
    exact G.h2_symm b a
  let Uu := hA.eigenvectorUnitary
  let Umat : Matrix (Fin n) (Fin n) ℝ := (Uu : Matrix (Fin n) (Fin n) ℝ)
  have hstar_mul : star Umat * Umat = 1 := Unitary.coe_star_mul_self Uu
  have hmul_star : Umat * star Umat = 1 := Unitary.coe_mul_star_self Uu
  have hconj : star Umat * A * Umat = Matrix.diagonal hA.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have heig_mat : A * Umat = Umat * Matrix.diagonal hA.eigenvalues := by
    calc
      A * Umat = (Umat * star Umat) * (A * Umat) := by rw [hmul_star, Matrix.one_mul]
      _ = Umat * (star Umat * A * Umat) := by simp only [Matrix.mul_assoc]
      _ = Umat * Matrix.diagonal hA.eigenvalues := by rw [hconj]
  refine
    { U := fun a i => Umat a i
      lam := hA.eigenvalues
      col_orth := fun i j => ?_
      row_orth := fun a b => ?_
      eigen_col := fun a i => ?_ }
  · have h := congrFun (congrFun hstar_mul i) j
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, kroneckerReal] using h
  · have h := congrFun (congrFun hmul_star a) b
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, kroneckerReal] using h
  · have h := congrFun (congrFun heig_mat a) i
    simpa [A, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, mul_comm] using h

end GaussCodazziCSCMinimalJet

namespace OrthogonalDiagFrame

theorem eigen_row {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (b i : Fin n) :
    (∑ a : Fin n, F.U a i * G.h2 a b) = F.lam i * F.U b i := by
  calc
    (∑ a : Fin n, F.U a i * G.h2 a b) = ∑ a : Fin n, G.h2 b a * F.U a i := by
      refine Finset.sum_congr rfl fun a _ => by rw [G.h2_symm b a, mul_comm]
    _ = F.lam i * F.U b i := F.eigen_col b i

theorem h2_decomp {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (a b : Fin n) :
    G.h2 a b = ∑ i : Fin n, F.U a i * F.U b i * F.lam i := by
  calc
    G.h2 a b = ∑ c : Fin n, G.h2 a c * kroneckerReal c b := by
      rw [sum_mul_kroneckerReal b (fun c => G.h2 a c)]
    _ = ∑ c : Fin n, G.h2 a c * (∑ i : Fin n, F.U c i * F.U b i) := by
      refine Finset.sum_congr rfl fun c _ => by rw [F.row_orth c b]
    _ = ∑ i : Fin n, F.U b i * (∑ c : Fin n, G.h2 a c * F.U c i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ i : Fin n, F.U a i * F.U b i * F.lam i := by
      refine Finset.sum_congr rfl fun i _ => by rw [F.eigen_col a i]; ring

theorem h2_diag_entry {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i j : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * G.h2 a b) =
      F.lam i * kroneckerReal i j := by
  calc
    (∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * G.h2 a b)
        = ∑ a : Fin n, F.U a i * (∑ b : Fin n, G.h2 a b * F.U b j) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = F.lam j * (∑ a : Fin n, F.U a i * F.U a j) := by
          simp_rw [F.eigen_col]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = F.lam i * kroneckerReal i j := by
          rw [F.col_orth i j]
          by_cases h : i = j
          · subst h; ring
          · simp [kroneckerReal, h]

theorem sum_lam_eq_zero {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) :
    (∑ i : Fin n, F.lam i) = 0 := by
  calc
    (∑ i : Fin n, F.lam i)
        = ∑ i : Fin n, F.lam i * kroneckerReal i i := by simp [kroneckerReal_self]
    _ = ∑ i : Fin n, F.lam i * (∑ a : Fin n, F.U a i * F.U a i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [F.col_orth i i]
    _ = ∑ a : Fin n, ∑ i : Fin n, F.U a i * F.U a i * F.lam i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ a : Fin n, G.h2 a a := by
          refine Finset.sum_congr rfl fun a _ => (F.h2_decomp a a).symm
    _ = 0 := G.minimal_trace

/-- Fundamental 1-index orthogonal Parseval identity for `F.U`:
`∑_i (∑_a U_{ai} x_a) (∑_b U_{bi} y_b) = ∑_a x_a y_a`. -/
theorem orth_inner_vec {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (x y : Fin n → ℝ) :
    (∑ i : Fin n, (∑ a : Fin n, F.U a i * x a) * (∑ b : Fin n, F.U b i * y b)) =
      ∑ a : Fin n, x a * y a := by
  calc
    (∑ i : Fin n, (∑ a : Fin n, F.U a i * x a) * (∑ b : Fin n, F.U b i * y b))
        = ∑ a : Fin n, x a * (∑ b : Fin n, (∑ i : Fin n, F.U a i * F.U b i) * y b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ a : Fin n, x a * y a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [F.row_orth a]
          rw [sum_kroneckerReal_mul]

theorem orth_inner_2 {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (X Y : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * X a b) *
      (∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * Y a b)) =
    ∑ a : Fin n, ∑ b : Fin n, X a b * Y a b := by
  have h1 : ∀ i j : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * X a b) =
        ∑ a : Fin n, F.U a i * (∑ b : Fin n, F.U b j * X a b) := fun i j => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∀ i j : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * Y a b) =
        ∑ a : Fin n, F.U a i * (∑ b : Fin n, F.U b j * Y a b) := fun i j => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  simp_rw [F.orth_inner_vec]
  rw [Finset.sum_comm]
  simp_rw [F.orth_inner_vec]

theorem orth_inner_3 {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (X Y : Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F.U a i * F.U b j * F.U c k * X a b c) *
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F.U a i * F.U b j * F.U c k * Y a b c)) =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, X a b c * Y a b c := by
  have hpull : ∀ (Z : Fin n → Fin n → Fin n → ℝ) (i j k : Fin n),
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F.U a i * F.U b j * F.U c k * Z a b c) =
        ∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * (∑ c : Fin n, F.U c k * Z a b c) := by
    intro Z i j k
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  simp_rw [hpull X, hpull Y]
  have hcomm :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * (∑ c : Fin n, F.U c k * X a b c)) *
        (∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * (∑ c : Fin n, F.U c k * Y a b c))) =
      ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * (∑ c : Fin n, F.U c k * X a b c)) *
        (∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * (∑ c : Fin n, F.U c k * Y a b c)) := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hcomm]
  simp_rw [F.orth_inner_2]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  simp_rw [F.orth_inner_vec]

theorem orth_norm_4 {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (X : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        F.U a i * F.U b j * F.U c k * F.U d l * X a b c d) ^ 2) =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, (X a b c d) ^ 2 := by
  have hpull : ∀ i j k l : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        F.U a i * F.U b j * F.U c k * F.U d l * X a b c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        F.U a i * F.U b j * F.U c k * (∑ d : Fin n, F.U d l * X a b c d) := by
    intro i j k l
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hpull, sq]
  have hcomm :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          F.U a i * F.U b j * F.U c k * (∑ d : Fin n, F.U d l * X a b c d)) *
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          F.U a i * F.U b j * F.U c k * (∑ d : Fin n, F.U d l * X a b c d))) =
      ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          F.U a i * F.U b j * F.U c k * (∑ d : Fin n, F.U d l * X a b c d)) *
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          F.U a i * F.U b j * F.U c k * (∑ d : Fin n, F.U d l * X a b c d)) := by
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hcomm]
  simp_rw [F.orth_inner_3]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  simp_rw [F.orth_inner_vec]

theorem sum_lam_sq_eq_S {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) :
    (∑ i : Fin n, (F.lam i) ^ 2) = S := by
  have h2norm := F.orth_inner_2 G.h2 G.h2
  simp_rw [F.h2_diag_entry, ← sq] at h2norm
  have hlhs :
      (∑ i : Fin n, ∑ j : Fin n, (F.lam i * kroneckerReal i j) ^ 2) =
        ∑ i : Fin n, (F.lam i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow :
        (∑ j : Fin n, (F.lam i * kroneckerReal i j) ^ 2) =
          ∑ j : Fin n, kroneckerReal i j * (F.lam i) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => by
        by_cases h : i = j
        · subst h; simp [kroneckerReal]
        · simp [kroneckerReal, h]
    rw [hrow, sum_kroneckerReal_mul]
  rw [hlhs, G.norm_sq] at h2norm
  exact h2norm

/-- Third-order tensor rotated into the principal eigenvector frame `F.U`. -/
def rotH3 {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i j k : Fin n) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F.U a i * F.U b j * F.U c k * G.h3 a b c

/-- Fourth-order tensor rotated into the principal eigenvector frame `F.U`. -/
def rotH4 {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i j k l : Fin n) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
    F.U a i * F.U b j * F.U c k * F.U d l * G.h4 a b c d

theorem lam_mul_rotH3_left {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i j k : Fin n) :
    F.lam i * F.rotH3 i j k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        F.U a i * F.U b j * F.U c k * (∑ p : Fin n, G.h2 a p * G.h3 p b c) := by
  let val : Fin n → ℝ := fun p => ∑ b : Fin n, ∑ c : Fin n, F.U b j * F.U c k * G.h3 p b c
  have h1 : F.rotH3 i j k = ∑ p : Fin n, F.U p i * val p := by
    unfold rotH3
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [val]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  calc
    F.lam i * F.rotH3 i j k
        = ∑ p : Fin n, (F.lam i * F.U p i) * val p := by
          rw [h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ p : Fin n, (∑ a : Fin n, F.U a i * G.h2 a p) * val p := by
          refine Finset.sum_congr rfl fun p _ => by rw [F.eigen_row p i]
    _ = ∑ a : Fin n, ∑ p : Fin n, F.U a i * G.h2 a p * val p := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          F.U a i * F.U b j * F.U c k * (∑ p : Fin n, G.h2 a p * G.h3 p b c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [val]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun p _ => by ring

theorem rotH3_symm_left {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i j k : Fin n) :
    F.rotH3 i j k = F.rotH3 j i k := by
  unfold rotH3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [G.codazzi_symm_left a b c]; ring

theorem rotH3_symm_right {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i j k : Fin n) :
    F.rotH3 i j k = F.rotH3 i k j := by
  unfold rotH3
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [G.codazzi_symm_right a b c]; ring

theorem lam_mul_rotH3_mid {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i j k : Fin n) :
    F.lam j * F.rotH3 i j k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        F.U a i * F.U b j * F.U c k * (∑ q : Fin n, G.h2 b q * G.h3 a q c) := by
  rw [F.rotH3_symm_left i j k, F.lam_mul_rotH3_left j i k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have hs : (∑ p : Fin n, G.h2 b p * G.h3 p a c) = ∑ q : Fin n, G.h2 b q * G.h3 a q c :=
    Finset.sum_congr rfl fun q _ => by rw [G.codazzi_symm_left q a c]
  rw [hs]; ring

theorem rot_gaussCurvR {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i' i k l : Fin n) :
    (∑ p : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      F.U p i' * F.U a i * F.U c k * F.U d l * gaussCurvR G.h2 p a c d) =
    (kroneckerReal i' k * kroneckerReal i l - kroneckerReal i' l * kroneckerReal i k) *
      (1 + F.lam i' * F.lam i) := by
  have hkr2 : ∀ x y : Fin n,
      (∑ p : Fin n, ∑ c : Fin n, F.U p x * F.U c y * kroneckerReal p c) =
        kroneckerReal x y := by
    intro x y
    have h1 :
        (∑ p : Fin n, ∑ c : Fin n, F.U p x * F.U c y * kroneckerReal p c) =
          ∑ p : Fin n, F.U p x * (∑ c : Fin n, kroneckerReal p c * F.U c y) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [h1]
    simp_rw [sum_kroneckerReal_mul]
    exact F.col_orth x y
  unfold gaussCurvR
  have hsplit :
      (∑ p : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        F.U p i' * F.U a i * F.U c k * F.U d l *
          ((kroneckerReal p c * kroneckerReal a d - kroneckerReal p d * kroneckerReal a c) +
           (G.h2 p c * G.h2 a d - G.h2 p d * G.h2 a c))) =
      (∑ p : Fin n, ∑ c : Fin n, F.U p i' * F.U c k * kroneckerReal p c) *
        (∑ a : Fin n, ∑ d : Fin n, F.U a i * F.U d l * kroneckerReal a d) -
      (∑ p : Fin n, ∑ d : Fin n, F.U p i' * F.U d l * kroneckerReal p d) *
        (∑ a : Fin n, ∑ c : Fin n, F.U a i * F.U c k * kroneckerReal a c) +
      (∑ p : Fin n, ∑ c : Fin n, F.U p i' * F.U c k * G.h2 p c) *
        (∑ a : Fin n, ∑ d : Fin n, F.U a i * F.U d l * G.h2 a d) -
      (∑ p : Fin n, ∑ d : Fin n, F.U p i' * F.U d l * G.h2 p d) *
        (∑ a : Fin n, ∑ c : Fin n, F.U a i * F.U c k * G.h2 a c) := by
    have hprod1 : ∀ (M1 M2 : Fin n → Fin n → ℝ),
        (∑ p : Fin n, ∑ c : Fin n, F.U p i' * F.U c k * M1 p c) *
          (∑ a : Fin n, ∑ d : Fin n, F.U a i * F.U d l * M2 a d) =
        ∑ p : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (F.U p i' * F.U c k * M1 p c) * (F.U a i * F.U d l * M2 a d) := by
      intro M1 M2
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    have hprod2 : ∀ (M1 M2 : Fin n → Fin n → ℝ),
        (∑ p : Fin n, ∑ d : Fin n, F.U p i' * F.U d l * M1 p d) *
          (∑ a : Fin n, ∑ c : Fin n, F.U a i * F.U c k * M2 a c) =
        ∑ p : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (F.U p i' * F.U d l * M1 p d) * (F.U a i * F.U c k * M2 a c) := by
      intro M1 M2
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hprod1, hprod2, hprod1, hprod2]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun d _ => by ring
  rw [hsplit, hkr2 i' k, hkr2 i l, hkr2 i' l, hkr2 i k,
    F.h2_diag_entry i' k, F.h2_diag_entry i l, F.h2_diag_entry i' l, F.h2_diag_entry i k]
  ring

theorem rotH4_symm_base {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i j k l : Fin n) :
    F.rotH4 i j k l = F.rotH4 j i k l := by
  unfold rotH4
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [G.h4_symm_12 a b c d]; ring

theorem rotH4_symm_codazzi {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i j k l : Fin n) :
    F.rotH4 i j k l = F.rotH4 i k j l := by
  unfold rotH4
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  rw [G.h4_symm_23 a b c d]; ring

theorem rot_ricci_comm {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (i j k l : Fin n) :
    F.rotH4 i j k l - F.rotH4 i j l k =
      (F.lam i - F.lam j) *
        (kroneckerReal i k * kroneckerReal j l - kroneckerReal i l * kroneckerReal j k) *
        (1 + F.lam i * F.lam j) := by
  have hlhs :
      F.rotH4 i j k l - F.rotH4 i j l k =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          F.U a i * F.U b j * F.U c k * F.U d l * (G.h4 a b c d - G.h4 a b d c) := by
    unfold rotH4
    have hswap :
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          F.U a i * F.U b j * F.U c l * F.U d k * G.h4 a b c d) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          F.U a i * F.U b j * F.U c k * F.U d l * G.h4 a b d c := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hswap]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hlhs]
  simp_rw [G.ricci_comm_2, mul_add, Finset.sum_add_distrib]
  have hpart_aux : ∀ x y : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        F.U a x * F.U b y * F.U c k * F.U d l *
          (∑ p : Fin n, G.h2 p b * gaussCurvR G.h2 p a c d)) =
      F.lam y *
        ((kroneckerReal y k * kroneckerReal x l - kroneckerReal y l * kroneckerReal x k) *
          (1 + F.lam y * F.lam x)) := by
    intro x y
    calc
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        F.U a x * F.U b y * F.U c k * F.U d l *
          (∑ p : Fin n, G.h2 p b * gaussCurvR G.h2 p a c d))
          = ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ p : Fin n,
              (∑ b : Fin n, G.h2 p b * F.U b y) *
                (F.U a x * F.U c k * F.U d l * gaussCurvR G.h2 p a c d) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun b _ => by ring
      _ = F.lam y *
            (∑ p : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
              F.U p y * F.U a x * F.U c k * F.U d l * gaussCurvR G.h2 p a c d) := by
            simp_rw [F.eigen_col]
            conv_lhs => arg 2; ext a; arg 2; ext c; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      _ = F.lam y *
            ((kroneckerReal y k * kroneckerReal x l - kroneckerReal y l * kroneckerReal x k) *
              (1 + F.lam y * F.lam x)) := by
            rw [F.rot_gaussCurvR y x k l]
  have hpart2 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        F.U a i * F.U b j * F.U c k * F.U d l *
          (∑ p : Fin n, G.h2 a p * gaussCurvR G.h2 p b c d)) =
      F.lam i *
        ((kroneckerReal i k * kroneckerReal j l - kroneckerReal i l * kroneckerReal j k) *
          (1 + F.lam i * F.lam j)) := by
    rw [Finset.sum_comm]
    have hrew :
        (∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          F.U a i * F.U b j * F.U c k * F.U d l *
            (∑ p : Fin n, G.h2 a p * gaussCurvR G.h2 p b c d)) =
        ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          F.U b j * F.U a i * F.U c k * F.U d l *
            (∑ p : Fin n, G.h2 p a * gaussCurvR G.h2 p b c d) := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      have hs : (∑ p : Fin n, G.h2 a p * gaussCurvR G.h2 p b c d) =
          ∑ p : Fin n, G.h2 p a * gaussCurvR G.h2 p b c d :=
        Finset.sum_congr rfl fun p _ => by rw [G.h2_symm a p]
      rw [hs]; ring
    rw [hrew, hpart_aux j i]
  rw [hpart_aux i j, hpart2]
  ring

theorem rot_minimal_1 {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (k : Fin n) :
    (∑ i : Fin n, F.rotH3 i i k) = 0 := by
  unfold rotH3
  calc
    (∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      F.U a i * F.U b i * F.U c k * G.h3 a b c)
        = ∑ a : Fin n, ∑ b : Fin n,
            (∑ i : Fin n, F.U a i * F.U b i) * (∑ c : Fin n, F.U c k * G.h3 a b c) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ c : Fin n, F.U c k * (∑ a : Fin n, G.h3 a a c) := by
          have hrow : ∀ a : Fin n,
              (∑ b : Fin n, (∑ i : Fin n, F.U a i * F.U b i) *
                (∑ c : Fin n, F.U c k * G.h3 a b c)) =
              ∑ c : Fin n, F.U c k * G.h3 a a c := by
            intro a
            simp_rw [F.row_orth a]
            rw [sum_kroneckerReal_mul]
          simp_rw [hrow]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := by simp [G.minimal_covariant_1]

theorem rot_const_scalar_1 {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (k : Fin n) :
    (∑ i : Fin n, F.lam i * F.rotH3 i i k) = 0 := by
  unfold rotH3
  calc
    (∑ i : Fin n, F.lam i *
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F.U a i * F.U b i * F.U c k * G.h3 a b c))
        = ∑ a : Fin n, ∑ b : Fin n,
            (∑ i : Fin n, F.U a i * F.U b i * F.lam i) *
              (∑ c : Fin n, F.U c k * G.h3 a b c) := by
          have h1 : ∀ i : Fin n,
              F.lam i * (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
                F.U a i * F.U b i * F.U c k * G.h3 a b c) =
              ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
                (F.U a i * F.U b i * F.lam i) * (F.U c k * G.h3 a b c) := by
            intro i
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ c : Fin n, F.U c k * (∑ a : Fin n, ∑ b : Fin n, G.h2 a b * G.h3 a b c) := by
          simp_rw [← F.h2_decomp, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => by
              rw [G.h2_symm b a, G.codazzi_symm_left b a c]; ring
    _ = 0 := by simp [G.const_norm_1]

theorem rot_minimal_2 {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (k l : Fin n) :
    (∑ i : Fin n, F.rotH4 i i k l) = 0 := by
  unfold rotH4
  calc
    (∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      F.U a i * F.U b i * F.U c k * F.U d l * G.h4 a b c d)
        = ∑ a : Fin n, ∑ b : Fin n,
            (∑ i : Fin n, F.U a i * F.U b i) *
              (∑ c : Fin n, ∑ d : Fin n, F.U c k * F.U d l * G.h4 a b c d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ c : Fin n, ∑ d : Fin n, F.U c k * F.U d l * (∑ a : Fin n, G.h4 a a c d) := by
          have hrow : ∀ a : Fin n,
              (∑ b : Fin n, (∑ i : Fin n, F.U a i * F.U b i) *
                (∑ c : Fin n, ∑ d : Fin n, F.U c k * F.U d l * G.h4 a b c d)) =
              ∑ c : Fin n, ∑ d : Fin n, F.U c k * F.U d l * G.h4 a a c d := by
            intro a
            simp_rw [F.row_orth a]
            rw [sum_kroneckerReal_mul]
          simp_rw [hrow]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := by simp [G.minimal_covariant_2]

theorem rot_const_scalar_2 {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (k l : Fin n) :
    (∑ i : Fin n, F.lam i * F.rotH4 i i k l) =
      -∑ i : Fin n, ∑ j : Fin n, F.rotH3 i j k * F.rotH3 i j l := by
  have hlhs :
      (∑ i : Fin n, F.lam i * F.rotH4 i i k l) =
        ∑ c : Fin n, ∑ d : Fin n, F.U c k * F.U d l *
          (∑ a : Fin n, ∑ b : Fin n, G.h2 a b * G.h4 a b c d) := by
    unfold rotH4
    calc
      (∑ i : Fin n, F.lam i *
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          F.U a i * F.U b i * F.U c k * F.U d l * G.h4 a b c d))
          = ∑ a : Fin n, ∑ b : Fin n,
              (∑ i : Fin n, F.U a i * F.U b i * F.lam i) *
                (∑ c : Fin n, ∑ d : Fin n, F.U c k * F.U d l * G.h4 a b c d) := by
            have h1 : ∀ i : Fin n,
                F.lam i * (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
                  F.U a i * F.U b i * F.U c k * F.U d l * G.h4 a b c d) =
                ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
                  (F.U a i * F.U b i * F.lam i) * (F.U c k * F.U d l * G.h4 a b c d) := by
              intro i
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ c : Fin n, ∑ d : Fin n, F.U c k * F.U d l *
            (∑ a : Fin n, ∑ b : Fin n, G.h2 a b * G.h4 a b c d) := by
            simp_rw [← F.h2_decomp, Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
  have hrhs :
      (∑ i : Fin n, ∑ j : Fin n, F.rotH3 i j k * F.rotH3 i j l) =
        ∑ c : Fin n, ∑ d : Fin n, F.U c k * F.U d l *
          (∑ a : Fin n, ∑ b : Fin n, G.h3 a b c * G.h3 a b d) := by
    have hpull : ∀ m i j : Fin n,
        F.rotH3 i j m =
          ∑ a : Fin n, ∑ b : Fin n, F.U a i * F.U b j * (∑ c : Fin n, F.U c m * G.h3 a b c) := by
      intro m i j
      unfold rotH3
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hpull k, hpull l]
    rw [F.orth_inner_2]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  rw [hlhs, hrhs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have heq :
      (∑ a : Fin n, ∑ b : Fin n, G.h2 a b * G.h4 a b c d) =
        -(∑ a : Fin n, ∑ b : Fin n, G.h3 a b c * G.h3 a b d) := by
    linarith [G.const_norm_2 c d]
  rw [heq]; ring

theorem rot_peng_terng_grad_orth {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (l : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F.rotH3 i j k * F.rotH4 i j k l) = 0 := by
  have hpull : ∀ i j k : Fin n,
      F.rotH4 i j k l =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          F.U a i * F.U b j * F.U c k * (∑ d : Fin n, F.U d l * G.h4 a b c d) := by
    intro i j k
    unfold rotH4
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hpull]
  unfold rotH3
  rw [F.orth_inner_3]
  calc
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, G.h3 a b c * (∑ d : Fin n, F.U d l * G.h4 a b c d))
        = ∑ d : Fin n, F.U d l *
            (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, G.h3 a b c * G.h4 a b c d) := by
          simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    _ = 0 := by simp [G.peng_terng_grad_orth]

theorem rot_peng_terng_fourth_norm {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) :
    (n : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (F.rotH4 i j k l) ^ 2) =
      (((2 * (n : ℝ) + 3) * (S - (n : ℝ)) - ((n : ℝ) + 3) * S) * (S - (n : ℝ)) * S) +
        3 * (n : ℝ) *
          ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F.lam i) ^ 2 * (F.rotH3 i j k) ^ 2) -
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              F.lam i * F.lam j * (F.rotH3 i j k) ^ 2)) := by
  have h4eq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (F.rotH4 i j k l) ^ 2) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, (G.h4 a b c d) ^ 2 :=
    F.orth_norm_4 G.h4
  have hAeq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F.lam i) ^ 2 * (F.rotH3 i j k) ^ 2) =
        G.genTermA := by
    have hrw : ∀ i j k : Fin n,
        (F.lam i) ^ 2 * (F.rotH3 i j k) ^ 2 =
          (F.lam i * F.rotH3 i j k) * (F.lam i * F.rotH3 i j k) := fun _ _ _ => by ring
    simp_rw [hrw, F.lam_mul_rotH3_left]
    rw [F.orth_inner_3]
    simp_rw [← sq]
    unfold GaussCodazziCSCMinimalJet.genTermA
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have hBeq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F.lam i * F.lam j * (F.rotH3 i j k) ^ 2) =
        G.genTermB := by
    have hrw : ∀ i j k : Fin n,
        F.lam i * F.lam j * (F.rotH3 i j k) ^ 2 =
          (F.lam i * F.rotH3 i j k) * (F.lam j * F.rotH3 i j k) := fun _ _ _ => by ring
    simp_rw [hrw, F.lam_mul_rotH3_left, F.lam_mul_rotH3_mid]
    rw [F.orth_inner_3]
    unfold GaussCodazziCSCMinimalJet.genTermB
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    calc
      (∑ a : Fin n, ∑ b : Fin n,
        (∑ p : Fin n, G.h2 a p * G.h3 p b c) * (∑ q : Fin n, G.h2 b q * G.h3 a q c))
          = ∑ p : Fin n, ∑ b : Fin n, ∑ a : Fin n, ∑ q : Fin n,
              G.h2 p a * G.h2 b q * G.h3 p b c * G.h3 a q c := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => ?_
            rw [G.h2_symm a p]; ring
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ i' : Fin n, ∑ j' : Fin n,
            G.h2 i i' * G.h2 j j' * G.h3 i j c * G.h3 i' j' c := rfl
  rw [h4eq, hAeq, hBeq, G.peng_terng_fourth_norm]
  ring

/-- Rotate `G : GaussCodazziCSCMinimalJet n S` into a verified principal-frame 4-jet
`CSCMinimalHypersurfaceJet n S` via the orthogonal eigenvector frame `F`. -/
def toPrincipalJet {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) : CSCMinimalHypersurfaceJet n S where
  lam := F.lam
  h3 := F.rotH3
  h4 := F.rotH4
  minimal_trace := F.sum_lam_eq_zero
  norm_sq := F.sum_lam_sq_eq_S
  codazzi_symm_left := F.rotH3_symm_left
  codazzi_symm_right := F.rotH3_symm_right
  h4_symm_base := F.rotH4_symm_base
  h4_symm_codazzi := F.rotH4_symm_codazzi
  ricci_comm := F.rot_ricci_comm
  minimal_covariant_first := F.rot_minimal_1
  const_scalar_first := F.rot_const_scalar_1
  minimal_covariant_second := F.rot_minimal_2
  const_scalar_second := F.rot_const_scalar_2
  peng_terng_grad_orth := F.rot_peng_terng_grad_orth
  peng_terng_fourth_norm := F.rot_peng_terng_fourth_norm

end OrthogonalDiagFrame

/-- Canonical spectral principal-frame 4-jet extracted from any general-orthonormal-frame 5-jet
`G : GaussCodazziCSCMinimalJet n S`. -/
noncomputable def GaussCodazziCSCMinimalJet.toPrincipalJet {n : ℕ} {S : ℝ}
    (G : GaussCodazziCSCMinimalJet n S) : CSCMinimalHypersurfaceJet n S :=
  G.canonicalDiagFrame.toPrincipalJet

/-! ## Section 4: Frame-Invariant Trace Potentials and General-Frame Pinching Models -/

namespace GaussCodazziCSCMinimalJet

/-- Frame-invariant cubic trace `f₃ = tr(h³) = ∑_{i,j,k} h_{ij} h_{jk} h_{ki}`. -/
def f3 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, G.h2 i j * G.h2 j k * G.h2 k i

/-- Frame-invariant quartic trace `f₄ = tr(h⁴) = ∑_{i,j,k,l} h_{ij} h_{jk} h_{kl} h_{li}`. -/
def f4 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    G.h2 i j * G.h2 j k * G.h2 k l * G.h2 l i

/-- Covariant gradient `(∇ f₃)_m = 3 ∑_{i,j,k} h_{ij} h_{jk} h_{kim}` in an arbitrary orthonormal frame. -/
def gradF3 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) (m : Fin n) : ℝ :=
  3 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, G.h2 i j * G.h2 j k * G.h3 k i m

/-- Covariant gradient `(∇ f₄)_m = 4 ∑_{i,j,k,l} h_{ij} h_{jk} h_{kl} h_{lim}` in an arbitrary
orthonormal frame. -/
def gradF4 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) (m : Fin n) : ℝ :=
  4 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    G.h2 i j * G.h2 j k * G.h2 k l * G.h3 l i m

/-- Frame-invariant quadratic-cubic contraction `C = ∑_{a,a',b,c} h_{aa'} h_{abc} h_{a'bc}`
(equal to `∑_{i,j,k} λ_i h_{ijk}²` in any principal frame). -/
def genTermC {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (∑ p : Fin n, G.h2 a p * G.h3 p b c) * G.h3 a b c

/-- Rough Laplacian `Δ f₃` of `f₃ = tr(h³)` in an arbitrary orthonormal frame. -/
def lapF3 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  3 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    G.h2 i j * G.h2 j k * (∑ l : Fin n, G.h4 k i l l)) +
  6 * G.genTermC

/-- Rough Laplacian `Δ f₄` of `f₄ = tr(h⁴)` in an arbitrary orthonormal frame. -/
def lapF4 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    G.h2 i j * G.h2 j k * G.h2 k l * (∑ m : Fin n, G.h4 l i m m)) +
  8 * G.genTermA + 4 * G.genTermB

theorem lapF3_eq {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) :
    G.lapF3 = -3 * (S - (n : ℝ)) * G.f3 + 6 * G.genTermC := by
  unfold lapF3 f3
  have hsim :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        G.h2 i j * G.h2 j k * (∑ l : Fin n, G.h4 k i l l)) =
      ((n : ℝ) - S) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        G.h2 i j * G.h2 j k * G.h2 k i) := by
    simp_rw [G.simons_laplacian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [hsim]
  ring

theorem lapF4_eq {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) :
    G.lapF4 = -4 * (S - (n : ℝ)) * G.f4 + 8 * G.genTermA + 4 * G.genTermB := by
  unfold lapF4 f4
  have hsim :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        G.h2 i j * G.h2 j k * G.h2 k l * (∑ m : Fin n, G.h4 l i m m)) =
      ((n : ℝ) - S) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        G.h2 i j * G.h2 j k * G.h2 k l * G.h2 l i) := by
    simp_rw [G.simons_laplacian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hsim]
  ring

end GaussCodazziCSCMinimalJet

/-- Quartic auxiliary potential `F_{μ0, μ1}` defined directly on general-frame 5-jets without
diagonalization. -/
noncomputable def genQuarticPotential (S μ0 μ1 : ℝ) {n : ℕ}
    (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  (S / 4) * G.f4 - (μ0 / 6) * G.f3 ^ 2 - (μ1 / (12 * S ^ 3)) * G.f3 ^ 4

/-- Covariant gradient `∇_m F_{μ0, μ1}` defined directly on general-frame 5-jets. -/
noncomputable def genQuarticGrad (S μ0 μ1 : ℝ) {n : ℕ}
    (G : GaussCodazziCSCMinimalJet n S) (m : Fin n) : ℝ :=
  (S / 4) * G.gradF4 m - (μ0 / 3) * G.f3 * G.gradF3 m -
    (μ1 / (3 * S ^ 3)) * G.f3 ^ 3 * G.gradF3 m

/-- Rough Laplacian `Δ F_{μ0, μ1}` defined directly on general-frame 5-jets. -/
noncomputable def genQuarticLaplacian (S μ0 μ1 : ℝ) {n : ℕ}
    (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  (S / 4) * G.lapF4 -
    (μ0 / 6) * (2 * G.f3 * G.lapF3 + 2 * (∑ m : Fin n, (G.gradF3 m) ^ 2)) -
    (μ1 / (12 * S ^ 3)) *
      (4 * G.f3 ^ 3 * G.lapF3 + 12 * G.f3 ^ 2 * (∑ m : Fin n, (G.gradF3 m) ^ 2))

namespace OrthogonalDiagFrame

theorem h2_sq_decomp {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (a c : Fin n) :
    (∑ b : Fin n, G.h2 a b * G.h2 b c) =
      ∑ p : Fin n, F.U a p * F.U c p * (F.lam p) ^ 2 := by
  calc
    (∑ b : Fin n, G.h2 a b * G.h2 b c)
        = ∑ b : Fin n, G.h2 a b * (∑ p : Fin n, F.U b p * F.U c p * F.lam p) := by
          refine Finset.sum_congr rfl fun b _ => by rw [← F.h2_decomp b c]
    _ = ∑ p : Fin n, (F.U c p * F.lam p) * (∑ b : Fin n, G.h2 a b * F.U b p) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ p : Fin n, F.U a p * F.U c p * (F.lam p) ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => by rw [F.eigen_col a p]; ring

theorem h2_cube_decomp {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (a d : Fin n) :
    (∑ b : Fin n, ∑ c : Fin n, G.h2 a b * G.h2 b c * G.h2 c d) =
      ∑ p : Fin n, F.U a p * F.U d p * (F.lam p) ^ 3 := by
  have h1 :
      (∑ b : Fin n, ∑ c : Fin n, G.h2 a b * G.h2 b c * G.h2 c d) =
        ∑ c : Fin n, (∑ b : Fin n, G.h2 a b * G.h2 b c) * G.h2 c d := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
  rw [h1]
  calc
    (∑ c : Fin n, (∑ b : Fin n, G.h2 a b * G.h2 b c) * G.h2 c d)
        = ∑ c : Fin n, (∑ p : Fin n, F.U a p * F.U c p * (F.lam p) ^ 2) * G.h2 c d := by
          refine Finset.sum_congr rfl fun c _ => by rw [F.h2_sq_decomp a c]
    _ = ∑ p : Fin n, (F.U a p * (F.lam p) ^ 2) * (∑ c : Fin n, F.U c p * G.h2 c d) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ p : Fin n, F.U a p * F.U d p * (F.lam p) ^ 3 := by
          refine Finset.sum_congr rfl fun p _ => by rw [F.eigen_row d p]; ring

theorem h2_fourth_decomp {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (a e : Fin n) :
    (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, G.h2 a b * G.h2 b c * G.h2 c d * G.h2 d e) =
      ∑ p : Fin n, F.U a p * F.U e p * (F.lam p) ^ 4 := by
  have h1 :
      (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, G.h2 a b * G.h2 b c * G.h2 c d * G.h2 d e) =
        ∑ d : Fin n, (∑ b : Fin n, ∑ c : Fin n, G.h2 a b * G.h2 b c * G.h2 c d) * G.h2 d e := by
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp_rw [Finset.sum_mul]
  rw [h1]
  calc
    (∑ d : Fin n, (∑ b : Fin n, ∑ c : Fin n, G.h2 a b * G.h2 b c * G.h2 c d) * G.h2 d e)
        = ∑ d : Fin n, (∑ p : Fin n, F.U a p * F.U d p * (F.lam p) ^ 3) * G.h2 d e := by
          refine Finset.sum_congr rfl fun d _ => by rw [F.h2_cube_decomp a d]
    _ = ∑ p : Fin n, (F.U a p * (F.lam p) ^ 3) * (∑ d : Fin n, F.U d p * G.h2 d e) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ p : Fin n, F.U a p * F.U e p * (F.lam p) ^ 4 := by
          refine Finset.sum_congr rfl fun p _ => by rw [F.eigen_row e p]; ring

theorem f3_eq_toPrincipal {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) :
    G.f3 = F.toPrincipalJet.f3 := by
  unfold GaussCodazziCSCMinimalJet.f3 CSCMinimalHypersurfaceJet.f3 toPrincipalJet
  dsimp only
  simp_rw [F.h2_cube_decomp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (∑ i : Fin n, F.U i p * F.U i p * (F.lam p) ^ 3) =
      (∑ i : Fin n, F.U i p * F.U i p) * (F.lam p) ^ 3 := (Finset.sum_mul _ _ _).symm
  rw [h1, F.col_orth p p, kroneckerReal_self, one_mul]

theorem f4_eq_toPrincipal {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) :
    G.f4 = F.toPrincipalJet.f4 := by
  unfold GaussCodazziCSCMinimalJet.f4 CSCMinimalHypersurfaceJet.f4 toPrincipalJet
  dsimp only
  simp_rw [F.h2_fourth_decomp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (∑ i : Fin n, F.U i p * F.U i p * (F.lam p) ^ 4) =
      (∑ i : Fin n, F.U i p * F.U i p) * (F.lam p) ^ 4 := (Finset.sum_mul _ _ _).symm
  rw [h1, F.col_orth p p, kroneckerReal_self, one_mul]

theorem gradF3_rot_eq {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (q : Fin n) :
    (∑ m : Fin n, F.U m q * G.gradF3 m) = F.toPrincipalJet.gradF3 q := by
  unfold GaussCodazziCSCMinimalJet.gradF3 CSCMinimalHypersurfaceJet.gradF3 toPrincipalJet rotH3
  dsimp only
  have h1 : ∀ m : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, G.h2 i j * G.h2 j k * G.h3 k i m) =
      ∑ p : Fin n, (F.lam p) ^ 2 *
        (∑ k : Fin n, ∑ i : Fin n, F.U k p * F.U i p * G.h3 k i m) := by
    intro m
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, G.h2 i j * G.h2 j k * G.h3 k i m)
          = ∑ i : Fin n, ∑ k : Fin n,
              (∑ j : Fin n, G.h2 i j * G.h2 j k) * G.h3 k i m := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin n, ∑ k : Fin n,
            (∑ p : Fin n, F.U i p * F.U k p * (F.lam p) ^ 2) * G.h3 k i m := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
              rw [F.h2_sq_decomp i k]
      _ = ∑ p : Fin n, (F.lam p) ^ 2 *
            (∑ k : Fin n, ∑ i : Fin n, F.U k p * F.U i p * G.h3 k i m) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  calc
    (∑ m : Fin n, F.U m q *
      (3 * ∑ p : Fin n, (F.lam p) ^ 2 *
        (∑ k : Fin n, ∑ i : Fin n, F.U k p * F.U i p * G.h3 k i m)))
        = 3 * ∑ p : Fin n, (F.lam p) ^ 2 *
            (∑ k : Fin n, ∑ i : Fin n, ∑ m : Fin n,
              F.U k p * F.U i p * F.U m q * G.h3 k i m) := by
          have hm : ∀ m : Fin n,
              F.U m q * (3 * ∑ p : Fin n, (F.lam p) ^ 2 *
                (∑ k : Fin n, ∑ i : Fin n, F.U k p * F.U i p * G.h3 k i m)) =
              ∑ p : Fin n, ∑ k : Fin n, ∑ i : Fin n,
                3 * (F.lam p) ^ 2 * (F.U k p * F.U i p * F.U m q * G.h3 k i m) := by
            intro m
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun i _ => by ring
          simp_rw [hm]
          conv_rhs => simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun m _ => by ring
    _ = 3 * ∑ i : Fin n, (F.lam i) ^ 2 *
          (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            F.U a i * F.U b i * F.U c q * G.h3 a b c) := rfl

theorem gradF4_rot_eq {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) (q : Fin n) :
    (∑ m : Fin n, F.U m q * G.gradF4 m) = F.toPrincipalJet.gradF4 q := by
  unfold GaussCodazziCSCMinimalJet.gradF4 CSCMinimalHypersurfaceJet.gradF4 toPrincipalJet rotH3
  dsimp only
  have h1 : ∀ m : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        G.h2 i j * G.h2 j k * G.h2 k l * G.h3 l i m) =
      ∑ p : Fin n, (F.lam p) ^ 3 *
        (∑ l : Fin n, ∑ i : Fin n, F.U l p * F.U i p * G.h3 l i m) := by
    intro m
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        G.h2 i j * G.h2 j k * G.h2 k l * G.h3 l i m)
          = ∑ i : Fin n, ∑ l : Fin n,
              (∑ j : Fin n, ∑ k : Fin n, G.h2 i j * G.h2 j k * G.h2 k l) * G.h3 l i m := by
            refine Finset.sum_congr rfl fun i _ => ?_
            conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => by simp_rw [Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ l : Fin n,
            (∑ p : Fin n, F.U i p * F.U l p * (F.lam p) ^ 3) * G.h3 l i m := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
              rw [F.h2_cube_decomp i l]
      _ = ∑ p : Fin n, (F.lam p) ^ 3 *
            (∑ l : Fin n, ∑ i : Fin n, F.U l p * F.U i p * G.h3 l i m) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  calc
    (∑ m : Fin n, F.U m q *
      (4 * ∑ p : Fin n, (F.lam p) ^ 3 *
        (∑ l : Fin n, ∑ i : Fin n, F.U l p * F.U i p * G.h3 l i m)))
        = 4 * ∑ p : Fin n, (F.lam p) ^ 3 *
            (∑ l : Fin n, ∑ i : Fin n, ∑ m : Fin n,
              F.U l p * F.U i p * F.U m q * G.h3 l i m) := by
          have hm : ∀ m : Fin n,
              F.U m q * (4 * ∑ p : Fin n, (F.lam p) ^ 3 *
                (∑ l : Fin n, ∑ i : Fin n, F.U l p * F.U i p * G.h3 l i m)) =
              ∑ p : Fin n, ∑ l : Fin n, ∑ i : Fin n,
                4 * (F.lam p) ^ 3 * (F.U l p * F.U i p * F.U m q * G.h3 l i m) := by
            intro m
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun i _ => by ring
          simp_rw [hm]
          conv_rhs => simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun m _ => by ring
    _ = 4 * ∑ i : Fin n, (F.lam i) ^ 3 *
          (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            F.U a i * F.U b i * F.U c q * G.h3 a b c) := rfl

theorem sum_gradF3_sq_eq_toPrincipal {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) :
    (∑ m : Fin n, (G.gradF3 m) ^ 2) = ∑ q : Fin n, (F.toPrincipalJet.gradF3 q) ^ 2 := by
  simp_rw [← F.gradF3_rot_eq, sq]
  exact (F.orth_inner_vec G.gradF3 G.gradF3).symm

theorem genTermC_eq_toPrincipal {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) :
    G.genTermC = F.toPrincipalJet.termC := by
  unfold CSCMinimalHypersurfaceJet.termC toPrincipalJet GaussCodazziCSCMinimalJet.genTermC
  dsimp only
  have hrw : ∀ i j k : Fin n,
      F.lam i * (F.rotH3 i j k) ^ 2 = (F.lam i * F.rotH3 i j k) * F.rotH3 i j k :=
    fun _ _ _ => by ring
  simp_rw [hrw, F.lam_mul_rotH3_left]
  unfold rotH3
  exact (F.orth_inner_3 _ _).symm

theorem lapF3_eq_toPrincipal {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) :
    G.lapF3 = F.toPrincipalJet.lapF3 := by
  rw [G.lapF3_eq, F.toPrincipalJet.lapF3_eq, F.f3_eq_toPrincipal, F.genTermC_eq_toPrincipal]

theorem lapF4_eq_toPrincipal {n : ℕ} {S : ℝ} {G : GaussCodazziCSCMinimalJet n S}
    (F : OrthogonalDiagFrame G) :
    G.lapF4 = F.toPrincipalJet.lapF4 := by
  have hAeq : G.genTermA = F.toPrincipalJet.termA := by
    unfold CSCMinimalHypersurfaceJet.termA toPrincipalJet
    dsimp only
    have hrw : ∀ i j k : Fin n,
        (F.lam i) ^ 2 * (F.rotH3 i j k) ^ 2 =
          (F.lam i * F.rotH3 i j k) * (F.lam i * F.rotH3 i j k) := fun _ _ _ => by ring
    simp_rw [hrw, F.lam_mul_rotH3_left]
    rw [F.orth_inner_3]
    simp_rw [← sq]
    unfold GaussCodazziCSCMinimalJet.genTermA
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have hBeq : G.genTermB = F.toPrincipalJet.termB := by
    unfold CSCMinimalHypersurfaceJet.termB toPrincipalJet
    dsimp only
    have hrw : ∀ i j k : Fin n,
        F.lam i * F.lam j * (F.rotH3 i j k) ^ 2 =
          (F.lam i * F.rotH3 i j k) * (F.lam j * F.rotH3 i j k) := fun _ _ _ => by ring
    simp_rw [hrw, F.lam_mul_rotH3_left, F.lam_mul_rotH3_mid]
    rw [F.orth_inner_3]
    unfold GaussCodazziCSCMinimalJet.genTermB
    symm
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => ?_
    rw [G.h2_symm a p]; ring
  rw [G.lapF4_eq, F.toPrincipalJet.lapF4_eq, F.f4_eq_toPrincipal, hAeq, hBeq]

end OrthogonalDiagFrame

theorem genQuarticPotential_eq_toPrincipal {n : ℕ} {S : ℝ}
    (G : GaussCodazziCSCMinimalJet n S) (μ0 μ1 : ℝ) :
    genQuarticPotential S μ0 μ1 G = quarticPotential S μ0 μ1 G.toPrincipalJet := by
  unfold genQuarticPotential quarticPotential GaussCodazziCSCMinimalJet.toPrincipalJet
  rw [G.canonicalDiagFrame.f3_eq_toPrincipal, G.canonicalDiagFrame.f4_eq_toPrincipal]

theorem quarticGrad_toPrincipal_eq_rot {n : ℕ} {S : ℝ}
    (G : GaussCodazziCSCMinimalJet n S) (μ0 μ1 : ℝ) (q : Fin n) :
    quarticGrad S μ0 μ1 G.toPrincipalJet q =
      ∑ m : Fin n, G.canonicalDiagFrame.U m q * genQuarticGrad S μ0 μ1 G m := by
  let F := G.canonicalDiagFrame
  change quarticGrad S μ0 μ1 F.toPrincipalJet q =
    ∑ m : Fin n, F.U m q * genQuarticGrad S μ0 μ1 G m
  unfold quarticGrad genQuarticGrad
  rw [← F.f3_eq_toPrincipal, ← F.gradF4_rot_eq q, ← F.gradF3_rot_eq q]
  simp_rw [Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem quarticGrad_toPrincipal_zero_of_gen {n : ℕ} {S : ℝ}
    (G : GaussCodazziCSCMinimalJet n S) (μ0 μ1 : ℝ)
    (h0 : ∀ m : Fin n, genQuarticGrad S μ0 μ1 G m = 0) (q : Fin n) :
    quarticGrad S μ0 μ1 G.toPrincipalJet q = 0 := by
  rw [quarticGrad_toPrincipal_eq_rot G μ0 μ1 q]
  simp [h0]

theorem genQuarticLaplacian_eq_toPrincipal {n : ℕ} {S : ℝ}
    (G : GaussCodazziCSCMinimalJet n S) (μ0 μ1 : ℝ) :
    genQuarticLaplacian S μ0 μ1 G = quarticLaplacian S μ0 μ1 G.toPrincipalJet := by
  let F := G.canonicalDiagFrame
  change genQuarticLaplacian S μ0 μ1 G = quarticLaplacian S μ0 μ1 F.toPrincipalJet
  unfold genQuarticLaplacian quarticLaplacian
  rw [F.f3_eq_toPrincipal, F.lapF3_eq_toPrincipal, F.lapF4_eq_toPrincipal,
    F.sum_gradF3_sq_eq_toPrincipal]

/-- **Closed (Compact) General-Frame CSC Minimal Hypersurface Model in `𝕊ⁿ⁺¹(1)`**:
requires **no** principal-frame diagonalization and **no** Simons or Peng–Terng hypotheses,
operating directly on arbitrary-orthonormal-frame 5-jets `GaussCodazziCSCMinimalJet n S`. -/
structure GaussCodazziCompactModel (n : ℕ) (S : ℝ) : Type 1 where
  Point : Type
  nonempty_point : Nonempty Point
  jet : Point → GaussCodazziCSCMinimalJet n S
  attains_quartic_max :
    ∀ μ0 μ1 : ℝ, ∃ pMax : Point,
      (∀ p : Point,
        genQuarticPotential S μ0 μ1 (jet p) ≤ genQuarticPotential S μ0 μ1 (jet pMax)) ∧
      (∀ m : Fin n, genQuarticGrad S μ0 μ1 (jet pMax) m = 0) ∧
      genQuarticLaplacian S μ0 μ1 (jet pMax) ≤ 0

/-- **Complete General-Frame CSC Minimal Hypersurface Model in `𝕊ⁿ⁺¹(1)`**:
Omori–Yau generalized maximum-principle model in arbitrary orthonormal frames, with **no**
principal-frame assumption and **no** Simons or Peng–Terng hypotheses. -/
structure GaussCodazziCompleteModel (n : ℕ) (S : ℝ) : Type 1 where
  Point : Type
  nonempty_point : Nonempty Point
  jet : Point → GaussCodazziCSCMinimalJet n S
  omori_yau_quartic_limit :
    ∀ μ0 μ1 : ℝ, ∃ (GLim : GaussCodazziCSCMinimalJet n S) (seq : ℕ → Point),
      Filter.Tendsto (fun r => (jet (seq r)).f3) Filter.atTop (𝓝 GLim.f3) ∧
      Filter.Tendsto (fun r => (jet (seq r)).f4) Filter.atTop (𝓝 GLim.f4) ∧
      (∀ p : Point, genQuarticPotential S μ0 μ1 (jet p) ≤ genQuarticPotential S μ0 μ1 GLim) ∧
      (∀ m : Fin n, genQuarticGrad S μ0 μ1 GLim m = 0) ∧
      genQuarticLaplacian S μ0 μ1 GLim ≤ 0

/-- Every closed general-frame model canonically embeds into a complete general-frame model. -/
def GaussCodazziCompactModel.toCompleteModel {n : ℕ} {S : ℝ}
    (M : GaussCodazziCompactModel n S) : GaussCodazziCompleteModel n S where
  Point := M.Point
  nonempty_point := M.nonempty_point
  jet := M.jet
  omori_yau_quartic_limit := fun μ0 μ1 => by
    rcases M.attains_quartic_max μ0 μ1 with ⟨pMax, hSup, hGrad, hLap⟩
    exact ⟨M.jet pMax, fun _ => pMax, tendsto_const_nhds, tendsto_const_nhds, hSup, hGrad, hLap⟩

/-- Spectral diagonalization reduction from a closed general-frame 5-jet model to a
principal-frame 4-jet model. -/
noncomputable def GaussCodazziCompactModel.toPrincipalCompactModel {n : ℕ} {S : ℝ}
    (M : GaussCodazziCompactModel n S) : CompactCSCMinimalHypersurfaceModel n S where
  Point := M.Point
  nonempty_point := M.nonempty_point
  jet := fun p => (M.jet p).toPrincipalJet
  attains_quartic_max := fun μ0 μ1 => by
    rcases M.attains_quartic_max μ0 μ1 with ⟨pMax, hSup, hGrad, hLap⟩
    refine ⟨pMax, fun p => ?_, fun q => ?_, ?_⟩
    · rw [← genQuarticPotential_eq_toPrincipal (M.jet p) μ0 μ1,
        ← genQuarticPotential_eq_toPrincipal (M.jet pMax) μ0 μ1]
      exact hSup p
    · exact quarticGrad_toPrincipal_zero_of_gen (M.jet pMax) μ0 μ1 hGrad q
    · rw [← genQuarticLaplacian_eq_toPrincipal (M.jet pMax) μ0 μ1]
      exact hLap

/-- Spectral diagonalization reduction from a complete general-frame 5-jet model to a
principal-frame 4-jet model. -/
noncomputable def GaussCodazziCompleteModel.toPrincipalCompleteModel {n : ℕ} {S : ℝ}
    (M : GaussCodazziCompleteModel n S) : CompleteCSCMinimalHypersurfaceModel n S where
  Point := M.Point
  nonempty_point := M.nonempty_point
  jet := fun p => (M.jet p).toPrincipalJet
  omori_yau_quartic_limit := fun μ0 μ1 => by
    rcases M.omori_yau_quartic_limit μ0 μ1 with ⟨GLim, seq, hf3, hf4, hSup, hGrad, hLap⟩
    refine ⟨GLim.toPrincipalJet, seq, ?_, ?_, fun p => ?_, fun q => ?_, ?_⟩
    · have hfn : (fun r => (M.jet (seq r)).toPrincipalJet.f3) = (fun r => (M.jet (seq r)).f3) :=
        funext fun r => ((M.jet (seq r)).canonicalDiagFrame.f3_eq_toPrincipal).symm
      have hlim : GLim.toPrincipalJet.f3 = GLim.f3 :=
        (GLim.canonicalDiagFrame.f3_eq_toPrincipal).symm
      rw [hfn, hlim]
      exact hf3
    · have hfn : (fun r => (M.jet (seq r)).toPrincipalJet.f4) = (fun r => (M.jet (seq r)).f4) :=
        funext fun r => ((M.jet (seq r)).canonicalDiagFrame.f4_eq_toPrincipal).symm
      have hlim : GLim.toPrincipalJet.f4 = GLim.f4 :=
        (GLim.canonicalDiagFrame.f4_eq_toPrincipal).symm
      rw [hfn, hlim]
      exact hf4
    · rw [← genQuarticPotential_eq_toPrincipal (M.jet p) μ0 μ1,
        ← genQuarticPotential_eq_toPrincipal GLim μ0 μ1]
      exact hSup p
    · exact quarticGrad_toPrincipal_zero_of_gen GLim μ0 μ1 hGrad q
    · rw [← genQuarticLaplacian_eq_toPrincipal GLim μ0 μ1]
      exact hLap

/-! ## Section 5: Non-Vacuous General-Frame 5-Jet Witnesses (Including Non-Diagonal & Cartan 5-Jets) -/

/-- First general-frame 5-jet witness: totally geodesic equator `𝕊ⁿ(1) ⊂ 𝕊ⁿ⁺¹(1)` (`S = 0`). -/
def equator5Jet (n : ℕ) : GaussCodazziCSCMinimalJet n 0 where
  h2 := fun _ _ => 0
  h3 := fun _ _ _ => 0
  h4 := fun _ _ _ _ => 0
  h5 := fun _ _ _ _ _ => 0
  h2_symm := fun _ _ => rfl
  minimal_trace := by simp
  norm_sq := by simp
  codazzi_symm_left := fun _ _ _ => rfl
  codazzi_symm_right := fun _ _ _ => rfl
  h4_symm_12 := fun _ _ _ _ => rfl
  h4_symm_23 := fun _ _ _ _ => rfl
  h5_symm_12 := fun _ _ _ _ _ => rfl
  h5_symm_23 := fun _ _ _ _ _ => rfl
  ricci_comm_2 := fun _ _ _ _ => by simp [gaussCurvR]
  ricci_comm_2_deriv := fun _ _ _ _ _ => by simp [gaussCurvR, gaussCurvR1]
  ricci_comm_3 := fun _ _ _ _ _ => by simp [gaussCurvR]
  minimal_covariant_1 := fun _ => by simp
  minimal_covariant_2 := fun _ _ => by simp
  minimal_covariant_3 := fun _ _ _ => by simp
  const_norm_1 := fun _ => by simp
  const_norm_2 := fun _ _ => by simp
  const_norm_3 := fun _ _ _ => by simp
  const_grad_laplacian := by simp

/-- Compact general-frame model for the totally geodesic equator `𝕊ⁿ(1) ⊂ 𝕊ⁿ⁺¹(1)` (`S = 0`). -/
def equatorGaussCodazziCompactModel (n : ℕ) : GaussCodazziCompactModel n 0 where
  Point := Unit
  nonempty_point := ⟨()⟩
  jet := fun _ => equator5Jet n
  attains_quartic_max := fun μ0 μ1 => by
    refine ⟨(), fun _ => le_rfl, fun m => ?_, ?_⟩
    · simp [genQuarticGrad, GaussCodazziCSCMinimalJet.gradF3, GaussCodazziCSCMinimalJet.gradF4,
        GaussCodazziCSCMinimalJet.f3, equator5Jet]
    · simp [genQuarticLaplacian, GaussCodazziCSCMinimalJet.lapF3, GaussCodazziCSCMinimalJet.lapF4,
        GaussCodazziCSCMinimalJet.gradF3, GaussCodazziCSCMinimalJet.f3,
        GaussCodazziCSCMinimalJet.genTermA, GaussCodazziCSCMinimalJet.genTermB,
        GaussCodazziCSCMinimalJet.genTermC, equator5Jet]

/-- Integer numerator matrix (`25 * h_{ij}`) for the `(3/5, 4/5)` Pythagorean `SO(2)`-rotated
4D minimal Clifford torus `𝕊²(√(1/2)) × 𝕊²(√(1/2)) ⊂ 𝕊⁵(1)` (`n = 4`, `S = 4`). -/
def rotCliffordH2Int : Fin 4 → Fin 4 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => -7
  | ⟨0, _⟩, ⟨1, _⟩ => 24
  | ⟨1, _⟩, ⟨0, _⟩ => 24
  | ⟨1, _⟩, ⟨1, _⟩ => 7
  | ⟨2, _⟩, ⟨2, _⟩ => 25
  | ⟨3, _⟩, ⟨3, _⟩ => -25
  | _, _ => 0

private def kronecker4Int (i j : Fin 4) : ℤ :=
  if i = j then 1 else 0

private def sum4Int (g : Fin 4 → ℤ) : ℤ :=
  g 0 + g 1 + g 2 + g 3

private theorem sum4_cast (g : Fin 4 → ℤ) :
    (∑ i : Fin 4, (g i : ℝ)) = ((sum4Int g : ℤ) : ℝ) := by
  simp only [Fin.sum_univ_four, sum4Int]
  push_cast; rfl

private def rotCliffordRInt (a b c d : Fin 4) : ℤ :=
  625 * (kronecker4Int a c * kronecker4Int b d - kronecker4Int a d * kronecker4Int b c) +
    (rotCliffordH2Int a c * rotCliffordH2Int b d - rotCliffordH2Int a d * rotCliffordH2Int b c)

private theorem rot_clifford_int_checks :
    (∀ i j : Fin 4, rotCliffordH2Int i j = rotCliffordH2Int j i) ∧
    (sum4Int (fun i => rotCliffordH2Int i i) = 0) ∧
    (sum4Int (fun i => sum4Int (fun j => (rotCliffordH2Int i j) ^ 2)) = 2500) ∧
    (∀ i j k l : Fin 4,
      sum4Int (fun p =>
        rotCliffordH2Int p j * rotCliffordRInt p i k l +
        rotCliffordH2Int i p * rotCliffordRInt p j k l) = 0) := by
  decide

/-- Second general-frame 5-jet witness: the `(3/5, 4/5)`-rotated 4D minimal Clifford torus
in an **explicitly non-principal** orthonormal frame (`h₂(0, 1) = 24 / 25 ≠ 0`, `n = 4`, `S = 4`). -/
noncomputable def rotatedClifford4d5Jet : GaussCodazziCSCMinimalJet 4 4 :=
  let hc := rot_clifford_int_checks
  have hkr : ∀ a b : Fin 4, (kronecker4Int a b : ℝ) = kroneckerReal a b := by
    intro a b; unfold kronecker4Int kroneckerReal; split_ifs <;> simp
  have hR : ∀ a b c d : Fin 4,
      gaussCurvR (fun x y => (rotCliffordH2Int x y : ℝ) / 25) a b c d =
        (rotCliffordRInt a b c d : ℝ) / 625 := by
    intro a b c d
    unfold gaussCurvR rotCliffordRInt
    push_cast
    rw [hkr a c, hkr b d, hkr a d, hkr b c]
    ring
  { h2 := fun i j => (rotCliffordH2Int i j : ℝ) / 25
    h3 := fun _ _ _ => 0
    h4 := fun _ _ _ _ => 0
    h5 := fun _ _ _ _ _ => 0
    h2_symm := fun i j => by rw [hc.1 i j]
    minimal_trace := by
      rw [← Finset.sum_div, sum4_cast]
      have h0 : ((sum4Int (fun i => rotCliffordH2Int i i) : ℤ) : ℝ) = 0 := by
        exact_mod_cast hc.2.1
      rw [h0]; norm_num
    norm_sq := by
      have hrew :
          (∑ i : Fin 4, ∑ j : Fin 4, ((rotCliffordH2Int i j : ℝ) / 25) ^ 2) =
            ((sum4Int (fun i => sum4Int (fun j => (rotCliffordH2Int i j) ^ 2)) : ℤ) : ℝ) / 625 := by
        simp only [Fin.sum_univ_four, sum4Int]
        push_cast; ring
      rw [hrew]
      have h1 :
          ((sum4Int (fun i => sum4Int (fun j => (rotCliffordH2Int i j) ^ 2)) : ℤ) : ℝ) = 2500 := by
        exact_mod_cast hc.2.2.1
      rw [h1]; norm_num
    codazzi_symm_left := fun _ _ _ => rfl
    codazzi_symm_right := fun _ _ _ => rfl
    h4_symm_12 := fun _ _ _ _ => rfl
    h4_symm_23 := fun _ _ _ _ => rfl
    h5_symm_12 := fun _ _ _ _ _ => rfl
    h5_symm_23 := fun _ _ _ _ _ => rfl
    ricci_comm_2 := fun i j k l => by
      simp_rw [hR]
      have hrew :
          (∑ p : Fin 4, ((rotCliffordH2Int p j : ℝ) / 25) * ((rotCliffordRInt p i k l : ℝ) / 625)) +
            (∑ p : Fin 4, ((rotCliffordH2Int i p : ℝ) / 25) * ((rotCliffordRInt p j k l : ℝ) / 625)) =
          ((sum4Int (fun p =>
            rotCliffordH2Int p j * rotCliffordRInt p i k l +
            rotCliffordH2Int i p * rotCliffordRInt p j k l) : ℤ) : ℝ) / 15625 := by
        simp only [Fin.sum_univ_four, sum4Int]
        push_cast; ring
      rw [hrew]
      have h0 :
          ((sum4Int (fun p =>
            rotCliffordH2Int p j * rotCliffordRInt p i k l +
            rotCliffordH2Int i p * rotCliffordRInt p j k l) : ℤ) : ℝ) = 0 := by
        exact_mod_cast hc.2.2.2 i j k l
      rw [h0]; norm_num
    ricci_comm_2_deriv := fun _ _ _ _ _ => by simp [gaussCurvR1]
    ricci_comm_3 := fun _ _ _ _ _ => by simp
    minimal_covariant_1 := fun _ => by simp
    minimal_covariant_2 := fun _ _ => by simp
    minimal_covariant_3 := fun _ _ _ => by simp
    const_norm_1 := fun _ => by simp
    const_norm_2 := fun _ _ => by simp
    const_norm_3 := fun _ _ _ => by simp
    const_grad_laplacian := by simp }

/-- Certifies that `rotatedClifford4d5Jet` is genuinely non-diagonal (`h₂(0, 1) = 24 / 25 ≠ 0`),
demonstrating that `GaussCodazziCSCMinimalJet` does not assume a principal frame. -/
theorem rotatedClifford4d5Jet_not_diagonal :
    rotatedClifford4d5Jet.h2 0 1 ≠ 0 := by
  have h24 : rotCliffordH2Int 0 1 = 24 := by decide
  change ((rotCliffordH2Int 0 1 : ℝ) / 25) ≠ 0
  rw [h24]
  norm_num

/-- Compact general-frame model for the non-diagonally framed 4D minimal Clifford torus. -/
noncomputable def rotatedClifford4dCompactModel : GaussCodazziCompactModel 4 4 where
  Point := Unit
  nonempty_point := ⟨()⟩
  jet := fun _ => rotatedClifford4d5Jet
  attains_quartic_max := fun μ0 μ1 => by
    have hh3 : ∀ i j k : Fin 4, rotatedClifford4d5Jet.h3 i j k = 0 := fun _ _ _ => rfl
    have hh4 : ∀ i j k l : Fin 4, rotatedClifford4d5Jet.h4 i j k l = 0 := fun _ _ _ _ => rfl
    have hg3 : ∀ m : Fin 4, rotatedClifford4d5Jet.gradF3 m = 0 := by
      intro m; simp [GaussCodazziCSCMinimalJet.gradF3, hh3]
    have hg4 : ∀ m : Fin 4, rotatedClifford4d5Jet.gradF4 m = 0 := by
      intro m; simp [GaussCodazziCSCMinimalJet.gradF4, hh3]
    have hl3 : rotatedClifford4d5Jet.lapF3 = 0 := by
      simp [GaussCodazziCSCMinimalJet.lapF3, GaussCodazziCSCMinimalJet.genTermC, hh3, hh4]
    have hl4 : rotatedClifford4d5Jet.lapF4 = 0 := by
      simp [GaussCodazziCSCMinimalJet.lapF4, GaussCodazziCSCMinimalJet.genTermA,
        GaussCodazziCSCMinimalJet.genTermB, hh3, hh4]
    refine ⟨(), fun _ => le_rfl, fun m => ?_, ?_⟩
    · simp [genQuarticGrad, hg3, hg4]
    · simp [genQuarticLaplacian, hl3, hl4, hg3]
def cartanH5Int : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 3
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 3
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 5
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 5
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => -4
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => -2
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => -4
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => -4
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => -4
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => -4
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 5
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => -4
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => -2
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => -4
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => -4
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => -4
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => -2
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => -6
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => -6
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -2
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => -4
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => -4
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => -4
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -2
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => -4
  | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 5
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => -4
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => -4
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => -4
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => -4
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -2
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => -4
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 5
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 5
  | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 3
  | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 3
  | _, _, _, _, _ => 0

private def kronecker3Int (i j : Fin 3) : ℤ :=
  if i = j then 1 else 0

private def sum3Int' (g : Fin 3 → ℤ) : ℤ :=
  g 0 + g 1 + g 2

private def cartanH2Int (i j : Fin 3) : ℤ :=
  if i = j then cartanLamInt i else 0

private def cartanRInt (a b c d : Fin 3) : ℤ :=
  (kronecker3Int a c * kronecker3Int b d - kronecker3Int a d * kronecker3Int b c) +
    3 * (cartanH2Int a c * cartanH2Int b d - cartanH2Int a d * cartanH2Int b c)

private def cartanR1Int (a b c d m : Fin 3) : ℤ :=
  3 * (cartanH3Int a c m * cartanH2Int b d + cartanH2Int a c * cartanH3Int b d m -
    cartanH3Int a d m * cartanH2Int b c - cartanH2Int a d * cartanH3Int b c m)

private theorem cartan5_symm_and_trace_checks :
    (∀ i j : Fin 3, cartanH2Int i j = cartanH2Int j i) ∧
    (sum3Int' (fun i => cartanH2Int i i) = 0) ∧
    (sum3Int' (fun i => sum3Int' (fun j => (cartanH2Int i j) ^ 2)) = 2) ∧
    (∀ i j k : Fin 3, cartanH3Int i j k = cartanH3Int j i k) ∧
    (∀ i j k : Fin 3, cartanH3Int i j k = cartanH3Int i k j) ∧
    (∀ i j k l : Fin 3, cartanH4Int i j k l = cartanH4Int j i k l) ∧
    (∀ i j k l : Fin 3, cartanH4Int i j k l = cartanH4Int i k j l) ∧
    (∀ i j k l m : Fin 3, cartanH5Int i j k l m = cartanH5Int j i k l m) ∧
    (∀ i j k l m : Fin 3, cartanH5Int i j k l m = cartanH5Int i k j l m) ∧
    (∀ k : Fin 3, sum3Int' (fun i => cartanH3Int i i k) = 0) ∧
    (∀ k l : Fin 3, sum3Int' (fun i => cartanH4Int i i k l) = 0) ∧
    (∀ k l m : Fin 3, sum3Int' (fun i => cartanH5Int i i k l m) = 0) := by
  decide

private theorem cartan5_ricci_checks :
    (∀ i j k l : Fin 3,
      cartanH4Int i j k l - cartanH4Int i j l k =
        sum3Int' (fun p => cartanH2Int p j * cartanRInt p i k l) +
        sum3Int' (fun p => cartanH2Int i p * cartanRInt p j k l)) ∧
    (∀ i j k l m : Fin 3,
      cartanH5Int i j k l m - cartanH5Int i j l k m =
        sum3Int' (fun p => cartanH3Int p j m * cartanRInt p i k l +
          cartanH2Int p j * cartanR1Int p i k l m) +
        sum3Int' (fun p => cartanH3Int i p m * cartanRInt p j k l +
          cartanH2Int i p * cartanR1Int p j k l m)) ∧
    (∀ i j k l m : Fin 3,
      cartanH5Int i j k l m - cartanH5Int i j k m l =
        sum3Int' (fun p => cartanH3Int p j k * cartanRInt p i l m) +
        sum3Int' (fun p => cartanH3Int i p k * cartanRInt p j l m) +
        sum3Int' (fun p => cartanH3Int i j p * cartanRInt p k l m)) := by
  decide

private theorem cartan5_norm_and_pot_checks :
    (∀ k : Fin 3,
      sum3Int' (fun i => sum3Int' (fun j => cartanH2Int i j * cartanH3Int i j k)) = 0) ∧
    (∀ k l : Fin 3,
      sum3Int' (fun i => sum3Int' (fun j => cartanH2Int i j * cartanH4Int i j k l)) +
      sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j k * cartanH3Int i j l)) = 0) ∧
    (∀ k l m : Fin 3,
      sum3Int' (fun i => sum3Int' (fun j => cartanH2Int i j * cartanH5Int i j k l m)) +
      sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j m * cartanH4Int i j k l)) +
      sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j k * cartanH4Int i j l m)) +
      sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j l * cartanH4Int i j k m)) = 0) ∧
    (sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun l =>
      (cartanH4Int i j k l) ^ 2 + cartanH3Int i j k * cartanH5Int i j k l l)))) = 0) ∧
    (sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k =>
      cartanH2Int i j * cartanH2Int j k * cartanH2Int k i))) = 0) ∧
    (sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun l =>
      cartanH2Int i j * cartanH2Int j k * cartanH2Int k l * cartanH2Int l i)))) = 2) ∧
    (∀ m : Fin 3,
      sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k =>
        cartanH2Int i j * cartanH2Int j k * cartanH3Int k i m))) = 0) ∧
    (∀ m : Fin 3,
      sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun l =>
        cartanH2Int i j * cartanH2Int j k * cartanH2Int k l * cartanH3Int l i m)))) = 0) ∧
    (sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun p =>
      (sum3Int' (fun i => cartanH2Int p i * cartanH3Int i j k)) ^ 2))) = 4) ∧
    (sum3Int' (fun k => sum3Int' (fun i => sum3Int' (fun j =>
      sum3Int' (fun i' => sum3Int' (fun j' =>
        cartanH2Int i i' * cartanH2Int j j' * cartanH3Int i j k * cartanH3Int i' j' k))))) = -2) := by
  decide

/-- Algebraic constructor for the full 5-jet of Cartan's 3D isoparametric minimal hypersurface
`SO(3) / (ℤ₂ × ℤ₂) ⊂ 𝕊⁴(1)` (`n = 3`, `S = 6`) from any `r` with `r * r = 3`. -/
def cartan5JetOfSq (r : ℝ) (hr : r * r = 3) : GaussCodazziCSCMinimalJet 3 6 :=
  let hs := cartan5_symm_and_trace_checks
  let hrc := cartan5_ricci_checks
  let hn := cartan5_norm_and_pot_checks
  have hkr : ∀ a b : Fin 3, (kronecker3Int a b : ℝ) = kroneckerReal a b := by
    intro a b; unfold kronecker3Int kroneckerReal; split_ifs <;> simp
  have hR : ∀ a b c d : Fin 3,
      gaussCurvR (fun x y => (cartanH2Int x y : ℝ) * r) a b c d = (cartanRInt a b c d : ℝ) := by
    intro a b c d
    unfold gaussCurvR cartanRInt
    push_cast
    rw [hkr a c, hkr b d, hkr a d, hkr b c]
    calc
      (kroneckerReal a c * kroneckerReal b d - kroneckerReal a d * kroneckerReal b c) +
        ((cartanH2Int a c : ℝ) * r * ((cartanH2Int b d : ℝ) * r) -
          (cartanH2Int a d : ℝ) * r * ((cartanH2Int b c : ℝ) * r))
          = (kroneckerReal a c * kroneckerReal b d - kroneckerReal a d * kroneckerReal b c) +
              (r * r) * ((cartanH2Int a c : ℝ) * (cartanH2Int b d : ℝ) -
                (cartanH2Int a d : ℝ) * (cartanH2Int b c : ℝ)) := by ring
      _ = _ := by rw [hr]
  have hR1 : ∀ a b c d m : Fin 3,
      gaussCurvR1 (fun x y => (cartanH2Int x y : ℝ) * r)
        (fun x y z => (cartanH3Int x y z : ℝ) * r) a b c d m = (cartanR1Int a b c d m : ℝ) := by
    intro a b c d m
    unfold gaussCurvR1 cartanR1Int
    push_cast
    calc
      (cartanH3Int a c m : ℝ) * r * ((cartanH2Int b d : ℝ) * r) +
        (cartanH2Int a c : ℝ) * r * ((cartanH3Int b d m : ℝ) * r) -
        (cartanH3Int a d m : ℝ) * r * ((cartanH2Int b c : ℝ) * r) -
        (cartanH2Int a d : ℝ) * r * ((cartanH3Int b c m : ℝ) * r)
          = (r * r) * ((cartanH3Int a c m : ℝ) * (cartanH2Int b d : ℝ) +
              (cartanH2Int a c : ℝ) * (cartanH3Int b d m : ℝ) -
              (cartanH3Int a d m : ℝ) * (cartanH2Int b c : ℝ) -
              (cartanH2Int a d : ℝ) * (cartanH3Int b c m : ℝ)) := by ring
      _ = _ := by rw [hr]
  { h2 := fun i j => (cartanH2Int i j : ℝ) * r
    h3 := fun i j k => (cartanH3Int i j k : ℝ) * r
    h4 := fun i j k l => (cartanH4Int i j k l : ℝ) * r
    h5 := fun i j k l m => (cartanH5Int i j k l m : ℝ) * r
    h2_symm := fun i j => by rw [hs.1 i j]
    minimal_trace := by
      have hrew : (∑ i : Fin 3, (cartanH2Int i i : ℝ) * r) =
          ((sum3Int' (fun i => cartanH2Int i i) : ℤ) : ℝ) * r := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => cartanH2Int i i) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hs.2.1, zero_mul]
    norm_sq := by
      have hrew :
          (∑ i : Fin 3, ∑ j : Fin 3, ((cartanH2Int i j : ℝ) * r) ^ 2) =
            ((sum3Int' (fun i => sum3Int' (fun j => (cartanH2Int i j) ^ 2)) : ℤ) : ℝ) * (r * r) := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, hr, show ((sum3Int' (fun i => sum3Int' (fun j => (cartanH2Int i j) ^ 2)) : ℤ) : ℝ) = 2 from
        by exact_mod_cast hs.2.2.1]
      norm_num
    codazzi_symm_left := fun i j k => by rw [hs.2.2.2.1 i j k]
    codazzi_symm_right := fun i j k => by rw [hs.2.2.2.2.1 i j k]
    h4_symm_12 := fun i j k l => by rw [hs.2.2.2.2.2.1 i j k l]
    h4_symm_23 := fun i j k l => by rw [hs.2.2.2.2.2.2.1 i j k l]
    h5_symm_12 := fun i j k l m => by rw [hs.2.2.2.2.2.2.2.1 i j k l m]
    h5_symm_23 := fun i j k l m => by rw [hs.2.2.2.2.2.2.2.2.1 i j k l m]
    ricci_comm_2 := fun i j k l => by
      simp_rw [hR]
      have hid : ((cartanH4Int i j k l - cartanH4Int i j l k : ℤ) : ℝ) =
          ((sum3Int' (fun p => cartanH2Int p j * cartanRInt p i k l) +
            sum3Int' (fun p => cartanH2Int i p * cartanRInt p j k l) : ℤ) : ℝ) := by
        exact_mod_cast hrc.1 i j k l
      have hl : (cartanH4Int i j k l : ℝ) * r - (cartanH4Int i j l k : ℝ) * r =
          ((cartanH4Int i j k l - cartanH4Int i j l k : ℤ) : ℝ) * r := by push_cast; ring
      have hrw :
          (∑ p : Fin 3, (cartanH2Int p j : ℝ) * r * (cartanRInt p i k l : ℝ)) +
            (∑ p : Fin 3, (cartanH2Int i p : ℝ) * r * (cartanRInt p j k l : ℝ)) =
          ((sum3Int' (fun p => cartanH2Int p j * cartanRInt p i k l) +
            sum3Int' (fun p => cartanH2Int i p * cartanRInt p j k l) : ℤ) : ℝ) * r := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hl, hrw, hid]
    ricci_comm_2_deriv := fun i j k l m => by
      simp_rw [hR, hR1]
      have hid : ((cartanH5Int i j k l m - cartanH5Int i j l k m : ℤ) : ℝ) =
          ((sum3Int' (fun p => cartanH3Int p j m * cartanRInt p i k l +
              cartanH2Int p j * cartanR1Int p i k l m) +
            sum3Int' (fun p => cartanH3Int i p m * cartanRInt p j k l +
              cartanH2Int i p * cartanR1Int p j k l m) : ℤ) : ℝ) := by
        exact_mod_cast hrc.2.1 i j k l m
      have hl : (cartanH5Int i j k l m : ℝ) * r - (cartanH5Int i j l k m : ℝ) * r =
          ((cartanH5Int i j k l m - cartanH5Int i j l k m : ℤ) : ℝ) * r := by push_cast; ring
      have hrw :
          (∑ p : Fin 3, ((cartanH3Int p j m : ℝ) * r * (cartanRInt p i k l : ℝ) +
              (cartanH2Int p j : ℝ) * r * (cartanR1Int p i k l m : ℝ))) +
            (∑ p : Fin 3, ((cartanH3Int i p m : ℝ) * r * (cartanRInt p j k l : ℝ) +
              (cartanH2Int i p : ℝ) * r * (cartanR1Int p j k l m : ℝ))) =
          ((sum3Int' (fun p => cartanH3Int p j m * cartanRInt p i k l +
              cartanH2Int p j * cartanR1Int p i k l m) +
            sum3Int' (fun p => cartanH3Int i p m * cartanRInt p j k l +
              cartanH2Int i p * cartanR1Int p j k l m) : ℤ) : ℝ) * r := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hl, hrw, hid]
    ricci_comm_3 := fun i j k l m => by
      simp_rw [hR]
      have hid : ((cartanH5Int i j k l m - cartanH5Int i j k m l : ℤ) : ℝ) =
          ((sum3Int' (fun p => cartanH3Int p j k * cartanRInt p i l m) +
            sum3Int' (fun p => cartanH3Int i p k * cartanRInt p j l m) +
            sum3Int' (fun p => cartanH3Int i j p * cartanRInt p k l m) : ℤ) : ℝ) := by
        exact_mod_cast hrc.2.2 i j k l m
      have hl : (cartanH5Int i j k l m : ℝ) * r - (cartanH5Int i j k m l : ℝ) * r =
          ((cartanH5Int i j k l m - cartanH5Int i j k m l : ℤ) : ℝ) * r := by push_cast; ring
      have hrw :
          (∑ p : Fin 3, (cartanH3Int p j k : ℝ) * r * (cartanRInt p i l m : ℝ)) +
            (∑ p : Fin 3, (cartanH3Int i p k : ℝ) * r * (cartanRInt p j l m : ℝ)) +
            (∑ p : Fin 3, (cartanH3Int i j p : ℝ) * r * (cartanRInt p k l m : ℝ)) =
          ((sum3Int' (fun p => cartanH3Int p j k * cartanRInt p i l m) +
            sum3Int' (fun p => cartanH3Int i p k * cartanRInt p j l m) +
            sum3Int' (fun p => cartanH3Int i j p * cartanRInt p k l m) : ℤ) : ℝ) * r := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hl, hrw, hid]
    minimal_covariant_1 := fun k => by
      have hrew : (∑ i : Fin 3, (cartanH3Int i i k : ℝ) * r) =
          ((sum3Int' (fun i => cartanH3Int i i k) : ℤ) : ℝ) * r := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => cartanH3Int i i k) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hs.2.2.2.2.2.2.2.2.2.1 k, zero_mul]
    minimal_covariant_2 := fun k l => by
      have hrew : (∑ i : Fin 3, (cartanH4Int i i k l : ℝ) * r) =
          ((sum3Int' (fun i => cartanH4Int i i k l) : ℤ) : ℝ) * r := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => cartanH4Int i i k l) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hs.2.2.2.2.2.2.2.2.2.2.1 k l, zero_mul]
    minimal_covariant_3 := fun k l m => by
      have hrew : (∑ i : Fin 3, (cartanH5Int i i k l m : ℝ) * r) =
          ((sum3Int' (fun i => cartanH5Int i i k l m) : ℤ) : ℝ) * r := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => cartanH5Int i i k l m) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hs.2.2.2.2.2.2.2.2.2.2.2 k l m, zero_mul]
    const_norm_1 := fun k => by
      have hrew :
          (∑ i : Fin 3, ∑ j : Fin 3, ((cartanH2Int i j : ℝ) * r) * ((cartanH3Int i j k : ℝ) * r)) =
            ((sum3Int' (fun i => sum3Int' (fun j => cartanH2Int i j * cartanH3Int i j k)) : ℤ) : ℝ) *
              (r * r) := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => sum3Int' (fun j =>
            cartanH2Int i j * cartanH3Int i j k)) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hn.1 k, zero_mul]
    const_norm_2 := fun k l => by
      have hrew :
          (∑ i : Fin 3, ∑ j : Fin 3, ((cartanH2Int i j : ℝ) * r) * ((cartanH4Int i j k l : ℝ) * r)) +
            (∑ i : Fin 3, ∑ j : Fin 3, ((cartanH3Int i j k : ℝ) * r) * ((cartanH3Int i j l : ℝ) * r)) =
          ((sum3Int' (fun i => sum3Int' (fun j => cartanH2Int i j * cartanH4Int i j k l)) +
            sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j k * cartanH3Int i j l)) : ℤ) : ℝ) *
            (r * r) := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => sum3Int' (fun j => cartanH2Int i j * cartanH4Int i j k l)) +
            sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j k * cartanH3Int i j l)) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hn.2.1 k l, zero_mul]
    const_norm_3 := fun k l m => by
      have hrew :
          (∑ i : Fin 3, ∑ j : Fin 3, ((cartanH2Int i j : ℝ) * r) * ((cartanH5Int i j k l m : ℝ) * r)) +
            (∑ i : Fin 3, ∑ j : Fin 3, ((cartanH3Int i j m : ℝ) * r) * ((cartanH4Int i j k l : ℝ) * r)) +
            (∑ i : Fin 3, ∑ j : Fin 3, ((cartanH3Int i j k : ℝ) * r) * ((cartanH4Int i j l m : ℝ) * r)) +
            (∑ i : Fin 3, ∑ j : Fin 3, ((cartanH3Int i j l : ℝ) * r) * ((cartanH4Int i j k m : ℝ) * r)) =
          ((sum3Int' (fun i => sum3Int' (fun j => cartanH2Int i j * cartanH5Int i j k l m)) +
            sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j m * cartanH4Int i j k l)) +
            sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j k * cartanH4Int i j l m)) +
            sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j l * cartanH4Int i j k m)) : ℤ) : ℝ) *
            (r * r) := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => sum3Int' (fun j => cartanH2Int i j * cartanH5Int i j k l m)) +
            sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j m * cartanH4Int i j k l)) +
            sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j k * cartanH4Int i j l m)) +
            sum3Int' (fun i => sum3Int' (fun j => cartanH3Int i j l * cartanH4Int i j k m)) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hn.2.2.1 k l m, zero_mul]
    const_grad_laplacian := by
      have hrew :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            ((cartanH4Int i j k l : ℝ) * r) ^ 2) +
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            ((cartanH3Int i j k : ℝ) * r) * ((cartanH5Int i j k l l : ℝ) * r)) =
          ((sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun l =>
            (cartanH4Int i j k l) ^ 2 + cartanH3Int i j k * cartanH5Int i j k l l)))) : ℤ) : ℝ) *
            (r * r) := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun l =>
            (cartanH4Int i j k l) ^ 2 + cartanH3Int i j k * cartanH5Int i j k l l)))) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hn.2.2.2.1, zero_mul] }

/-- Third general-frame 5-jet witness: Cartan's 3D minimal isoparametric hypersurface
`SO(3) / (ℤ₂ × ℤ₂) ⊂ 𝕊⁴(1)` (`n = 3`, `S = 2 n = 6`, `|∇h|² = 18 > 0`, 60 nonzero fifth-order
covariant derivatives). -/
noncomputable def cartan3d5Jet : GaussCodazziCSCMinimalJet 3 6 :=
  cartan5JetOfSq (Real.sqrt 3) (Real.mul_self_sqrt (by norm_num))

/-- Compact general-frame model for Cartan's 3D minimal isoparametric hypersurface (`n = 3`, `S = 6`). -/
noncomputable def cartan3dGaussCodazziCompactModel : GaussCodazziCompactModel 3 6 where
  Point := Unit
  nonempty_point := ⟨()⟩
  jet := fun _ => cartan3d5Jet
  attains_quartic_max := fun μ0 μ1 => by
    let r := Real.sqrt 3
    have hr : r * r = 3 := Real.mul_self_sqrt (by norm_num)
    have hr4 : r ^ 4 = 9 := by
      calc r ^ 4 = (r * r) * (r * r) := by ring
        _ = 9 := by rw [hr]; norm_num
    let hn := cartan5_norm_and_pot_checks
    have hf3 : cartan3d5Jet.f3 = 0 := by
      unfold GaussCodazziCSCMinimalJet.f3 cartan3d5Jet cartan5JetOfSq
      dsimp only
      have hrew :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            ((cartanH2Int i j : ℝ) * r) * ((cartanH2Int j k : ℝ) * r) * ((cartanH2Int k i : ℝ) * r)) =
          ((sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k =>
            cartanH2Int i j * cartanH2Int j k * cartanH2Int k i))) : ℤ) : ℝ) * r ^ 3 := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k =>
            cartanH2Int i j * cartanH2Int j k * cartanH2Int k i))) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hn.2.2.2.2.1, zero_mul]
    have hf4 : cartan3d5Jet.f4 = 18 := by
      unfold GaussCodazziCSCMinimalJet.f4 cartan3d5Jet cartan5JetOfSq
      dsimp only
      have hrew :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            ((cartanH2Int i j : ℝ) * r) * ((cartanH2Int j k : ℝ) * r) *
            ((cartanH2Int k l : ℝ) * r) * ((cartanH2Int l i : ℝ) * r)) =
          ((sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun l =>
            cartanH2Int i j * cartanH2Int j k * cartanH2Int k l * cartanH2Int l i)))) : ℤ) : ℝ) * r ^ 4 := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, hr4, show ((sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun l =>
            cartanH2Int i j * cartanH2Int j k * cartanH2Int k l * cartanH2Int l i)))) : ℤ) : ℝ) = 2 from
        by exact_mod_cast hn.2.2.2.2.2.1]
      norm_num
    have hg3 : ∀ m : Fin 3, cartan3d5Jet.gradF3 m = 0 := by
      intro m
      unfold GaussCodazziCSCMinimalJet.gradF3 cartan3d5Jet cartan5JetOfSq
      dsimp only
      have hrew :
          3 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            ((cartanH2Int i j : ℝ) * r) * ((cartanH2Int j k : ℝ) * r) * ((cartanH3Int k i m : ℝ) * r)) =
          3 * (((sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k =>
            cartanH2Int i j * cartanH2Int j k * cartanH3Int k i m))) : ℤ) : ℝ) * r ^ 3) := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k =>
            cartanH2Int i j * cartanH2Int j k * cartanH3Int k i m))) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hn.2.2.2.2.2.2.1 m, zero_mul, mul_zero]
    have hg4 : ∀ m : Fin 3, cartan3d5Jet.gradF4 m = 0 := by
      intro m
      unfold GaussCodazziCSCMinimalJet.gradF4 cartan3d5Jet cartan5JetOfSq
      dsimp only
      have hrew :
          4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            ((cartanH2Int i j : ℝ) * r) * ((cartanH2Int j k : ℝ) * r) *
            ((cartanH2Int k l : ℝ) * r) * ((cartanH3Int l i m : ℝ) * r)) =
          4 * (((sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun l =>
            cartanH2Int i j * cartanH2Int j k * cartanH2Int k l * cartanH3Int l i m)))) : ℤ) : ℝ) * r ^ 4) := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, show ((sum3Int' (fun i => sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun l =>
            cartanH2Int i j * cartanH2Int j k * cartanH2Int k l * cartanH3Int l i m)))) : ℤ) : ℝ) = 0 from
        by exact_mod_cast hn.2.2.2.2.2.2.2.1 m, zero_mul, mul_zero]
    have hA : cartan3d5Jet.genTermA = 36 := by
      unfold GaussCodazziCSCMinimalJet.genTermA cartan3d5Jet cartan5JetOfSq
      dsimp only
      have hrew :
          (∑ j : Fin 3, ∑ k : Fin 3, ∑ p : Fin 3,
            (∑ i : Fin 3, ((cartanH2Int p i : ℝ) * r) * ((cartanH3Int i j k : ℝ) * r)) ^ 2) =
          ((sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun p =>
            (sum3Int' (fun i => cartanH2Int p i * cartanH3Int i j k)) ^ 2))) : ℤ) : ℝ) * r ^ 4 := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, hr4, show ((sum3Int' (fun j => sum3Int' (fun k => sum3Int' (fun p =>
            (sum3Int' (fun i => cartanH2Int p i * cartanH3Int i j k)) ^ 2))) : ℤ) : ℝ) = 4 from
        by exact_mod_cast hn.2.2.2.2.2.2.2.2.1]
      norm_num
    have hB : cartan3d5Jet.genTermB = -18 := by
      unfold GaussCodazziCSCMinimalJet.genTermB cartan3d5Jet cartan5JetOfSq
      dsimp only
      have hrew :
          (∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ i' : Fin 3, ∑ j' : Fin 3,
            ((cartanH2Int i i' : ℝ) * r) * ((cartanH2Int j j' : ℝ) * r) *
            ((cartanH3Int i j k : ℝ) * r) * ((cartanH3Int i' j' k : ℝ) * r)) =
          ((sum3Int' (fun k => sum3Int' (fun i => sum3Int' (fun j =>
            sum3Int' (fun i' => sum3Int' (fun j' =>
              cartanH2Int i i' * cartanH2Int j j' * cartanH3Int i j k * cartanH3Int i' j' k))))) : ℤ) : ℝ) *
            r ^ 4 := by
        simp only [Fin.sum_univ_three, sum3Int']; push_cast; ring
      rw [hrew, hr4, show ((sum3Int' (fun k => sum3Int' (fun i => sum3Int' (fun j =>
            sum3Int' (fun i' => sum3Int' (fun j' =>
              cartanH2Int i i' * cartanH2Int j j' * cartanH3Int i j k * cartanH3Int i' j' k))))) : ℤ) : ℝ) = -2 from
        by exact_mod_cast hn.2.2.2.2.2.2.2.2.2]
      norm_num
    have hl4 : cartan3d5Jet.lapF4 = 0 := by
      rw [cartan3d5Jet.lapF4_eq, hf4, hA, hB]
      norm_num
    refine ⟨(), fun _ => le_rfl, fun m => ?_, ?_⟩
    · simp [genQuarticGrad, hg3, hg4]
    · simp [genQuarticLaplacian, hf3, hl4, hg3]

end TruthMines.ChernMinimalHypersurfaceSecondGap
