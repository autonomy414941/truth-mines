import Mathlib.Data.Matrix.Block
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.HodgeWeilEightfoldBarriers.WeilDiscriminantReduction

/-!
# Even-Dimensional Whitney–Cusp Stabilization Sign Rigidity and Eightfold Cancellation Barrier

A central symplectic/Floer-theoretic route attempted for the algebraicity of Weil classes on split
abelian eightfolds (`2n = 8`, real ambient dimension `16`, real middle-dimensional Lagrangian branes
of dimension `d = 8`; see the October 6, 2026 withdrawal notice of *Algebraicity of Weil classes on
split abelian eightfolds* and its dependent Kuga–Satake and K3-product manuscripts) constructs an
immersed Lagrangian brane `f₁` with negative signed double-point index `I(f₁) = -m < 0` and attempts
to cancel those double points by inserting `m` reverse cusp-stabilization traces before invoking
Eliashberg–Murphy / Whitney double-point cancellation (which requires total signed double-point
count `I = 0`).

This module derives the exact `2d × 2d` two-branch Jacobian determinant of the canonical
`d`-dimensional Whitney–cusp double-point immersion `F_{ε,r} : R^d → R^d × R^d` (`d = m + 1`) from
first principles over any commutative ring `R`, establishing a sharp dimension-parity dichotomy:

1. **Exact polynomial Taylor linearization and closed-form `2(m+1) × 2(m+1)` Jacobian determinant
   (`whitneyCuspImmersion_double_point`, `whitneyCuspImmersion_first_order_taylor`,
   `det_whitneyCuspDoublePointFrame`)**:
   for `F_{ε,r}(s, y) = ((s² - r², y), (ε s (s² - r²), ε s y))`, the antipodal cusp sheets `(+r, 0)`
   and `(-r, 0)` meet transversely at the origin with combined `2(m+1) × 2(m+1)` tangent-frame
   determinant
   `det(whitneyCuspDoublePointFrame m ε r) = 8 * (-2)^m * ε^(m + 1) * r^(m + 3)`.
2. **Odd-dimension sign-flip capability (`whitneyCusp_det_neg_eps_of_even_transverse`)**:
   when `d = m + 1 = 2k + 1` is odd (`m = 2k`, e.g. `d = 3` Lagrangians in complex threefolds),
   reversing the stabilization parameter `ε ↦ -ε` negates the two-branch Jacobian determinant.
3. **Even-dimension sign rigidity and eightfold Eliashberg–Murphy barrier
   (`whitneyCusp_det_neg_eps_of_odd_transverse`,
   `whitneyCusp_det_source_reversal_invariant_of_odd_transverse`,
   `eightfold_lagrangian_cusp_det_strictly_neg`,
   `even_dim_cusp_stabilizations_cannot_zero_negative_index`)**:
   when `d = m + 1 = 2k` is even (`m = 2k - 1`, in particular `d = 8`, `m = 7` for Lagrangian
   branes in a split abelian eightfold), the Jacobian determinant is strictly invariant under both
   target stabilization reversal `ε ↦ -ε` and source cusp-sheet reversal `(s ↦ -s, +r ↔ -r)`. Over
   `ℝ`, at `d = 8` (`m = 7`), `det = -1024 · ε^8 · r^10 < 0` for all `ε, r ≠ 0`; inserting any
   numbers `k_fwd, k_rev : ℕ` of forward and reverse cusp-stabilization traces into `I₀ = -n_neg`
   (`n_neg > 0`) yields `I_new = -n_neg - k_fwd - k_rev < 0` (and `-2 * n_neg ≠ 0` at
   `k_fwd = 0, k_rev = n_neg`), never satisfying the `I = 0` cancellation hypothesis.
-/

set_option autoImplicit false

namespace TruthMines.HodgeWeilEightfoldBarriers

open Matrix

/-- Coordinates `(s, y)` on `R × (Fin m → R) ≅ R^(m+1)` indexed by `Fin (m + 1)`, with `0` as the
cusp-sheet coordinate `s` and `j.succ` as the `m` transverse coordinates `y_j`. -/
def splitCoord {R : Type*} {m : ℕ} (v : Fin (m + 1) → R) : R × (Fin m → R) :=
  (v 0, fun j => v j.succ)

/-- Packs `(s, y) ∈ R × (Fin m → R)` into `Fin (m + 1) → R`. -/
def joinCoord {R : Type*} {m : ℕ} (s : R) (y : Fin m → R) : Fin (m + 1) → R :=
  Fin.cases s y

/-- Canonical `(m + 1)`-dimensional Whitney–cusp double-point birth/stabilization immersion
`F_{ε,r} : R^(m+1) → R^(m+1) × R^(m+1)`, given in coordinates `(s, y)` by
`((s² - r², y), (ε s (s² - r²), ε s y))`. -/
def whitneyCuspImmersion {R : Type*} [CommRing R] (m : ℕ) (ε r : R)
    (v : Fin (m + 1) → R) : (Fin (m + 1) → R) × (Fin (m + 1) → R) :=
  let s := v 0
  let y : Fin m → R := fun j => v j.succ
  (joinCoord (s ^ 2 - r ^ 2) y,
   joinCoord (ε * s * (s ^ 2 - r ^ 2)) (fun j => ε * s * y j))

/-- Basepoint `(s₀, 0) ∈ R^(m+1)` on the cusp sheet `s = s₀`, `y = 0`. -/
def cuspSheetPoint {R : Type*} [Zero R] (m : ℕ) (s₀ : R) : Fin (m + 1) → R :=
  Fin.cases s₀ (fun _ => 0)

/-- Both antipodal cusp-sheet points `(+r, 0)` and `(-r, 0)` map to the origin `(0, 0)`, forming a
double point of `whitneyCuspImmersion m ε r`. -/
theorem whitneyCuspImmersion_double_point {R : Type*} [CommRing R] (m : ℕ) (ε r : R) :
    whitneyCuspImmersion m ε r (cuspSheetPoint m r) = (0, 0) ∧
      whitneyCuspImmersion m ε r (cuspSheetPoint m (-r)) = (0, 0) := by
  constructor
  · ext i <;> refine Fin.cases ?_ ?_ i <;> simp [whitneyCuspImmersion, cuspSheetPoint, joinCoord]
  · ext i <;> refine Fin.cases ?_ ?_ i <;> simp [whitneyCuspImmersion, cuspSheetPoint, joinCoord]

/-- Diagonal entries of the top `(m + 1) × (m + 1)` tangent block at sheet `s₀`:
`(2 s₀, 1, ..., 1)`. -/
def cuspTopDiag {R : Type*} [CommRing R] (m : ℕ) (s₀ : R) : Fin (m + 1) → R :=
  Fin.cases (2 * s₀) (fun _ => 1)

/-- Diagonal entries of the bottom `(m + 1) × (m + 1)` tangent block at sheet `s₀ ∈ {+r, -r}`
(where `s₀² = r²`): `(2 ε r², ε s₀, ..., ε s₀)`. -/
def cuspBotDiag {R : Type*} [CommRing R] (m : ℕ) (ε r s₀ : R) : Fin (m + 1) → R :=
  Fin.cases (2 * ε * r ^ 2) (fun _ => ε * s₀)

/-- Exact polynomial Taylor identity certifying that `(cuspTopDiag m s₀, cuspBotDiag m ε r s₀)` is
the literal first-order differential of `whitneyCuspImmersion m ε r` at `(s₀, 0)` whenever
`s₀² = r²` (i.e. `s₀ = +r` or `s₀ = -r`). -/
theorem whitneyCuspImmersion_first_order_taylor {R : Type*} [CommRing R]
    (m : ℕ) (ε r s₀ t : R) (hs₀ : s₀ ^ 2 = r ^ 2) (δ : Fin (m + 1) → R) :
    whitneyCuspImmersion m ε r (cuspSheetPoint m s₀ + t • δ) =
      (fun i => t * (cuspTopDiag m s₀ i * δ i) +
          t ^ 2 * (Fin.cases (δ 0 ^ 2) (fun _ => (0 : R)) i),
       fun i => t * (cuspBotDiag m ε r s₀ i * δ i) +
          t ^ 2 * (Fin.cases (3 * ε * s₀ * δ 0 ^ 2 + t * (ε * δ 0 ^ 3))
            (fun j => ε * δ 0 * δ j.succ) i)) := by
  ext i
  · refine Fin.cases ?_ ?_ i
    · simp only [whitneyCuspImmersion, cuspSheetPoint, joinCoord, cuspTopDiag, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Fin.cases_zero]
      linear_combination hs₀
    · intro j
      simp [whitneyCuspImmersion, cuspSheetPoint, joinCoord, cuspTopDiag]
  · refine Fin.cases ?_ ?_ i
    · simp only [whitneyCuspImmersion, cuspSheetPoint, joinCoord, cuspBotDiag, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Fin.cases_zero]
      linear_combination (ε * (s₀ + 3 * t * δ 0)) * hs₀
    · intro j
      simp only [whitneyCuspImmersion, cuspSheetPoint, joinCoord, cuspBotDiag, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Fin.cases_zero, Fin.cases_succ]
      ring

/-- Combined `2(m + 1) × 2(m + 1)` two-branch tangent-frame matrix of `whitneyCuspImmersion m ε r`
at the antipodal double-point branches `(+r, 0)` (left columns) and `(-r, 0)` (right columns). -/
def whitneyCuspDoublePointFrame {R : Type*} [CommRing R] (m : ℕ) (ε r : R) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) R :=
  Matrix.fromBlocks
    (Matrix.diagonal (cuspTopDiag m r))
    (Matrix.diagonal (cuspTopDiag m (-r)))
    (Matrix.diagonal (cuspBotDiag m ε r r))
    (Matrix.diagonal (cuspBotDiag m ε r (-r)))

/-- **Closed-Form `2(m + 1) × 2(m + 1)` Whitney–Cusp Double-Point Determinant**: over any
commutative ring `R` and in every dimension `d = m + 1 ≥ 1`,
`det(whitneyCuspDoublePointFrame m ε r) = 8 * (-2)^m * ε^(m + 1) * r^(m + 3)`. -/
theorem det_whitneyCuspDoublePointFrame {R : Type*} [CommRing R] (m : ℕ) (ε r : R) :
    (whitneyCuspDoublePointFrame m ε r).det =
      8 * (-2 : R) ^ m * ε ^ (m + 1) * r ^ (m + 3) := by
  let c : Fin (m + 1) → R := Fin.cases 1 (fun _ => -1)
  let U : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) R :=
    Matrix.fromBlocks 1 (Matrix.diagonal c) 0 1
  have htop_zero :
      Matrix.diagonal (cuspTopDiag m r) * Matrix.diagonal c +
        Matrix.diagonal (cuspTopDiag m (-r)) = 0 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    convert Matrix.diagonal_zero using 1
    congr 1
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [cuspTopDiag, c]
    · intro j; simp [cuspTopDiag, c]
  let botDiff : Fin (m + 1) → R := Fin.cases (4 * ε * r ^ 2) (fun _ => -2 * ε * r)
  have hbot_eq :
      Matrix.diagonal (cuspBotDiag m ε r r) * Matrix.diagonal c +
        Matrix.diagonal (cuspBotDiag m ε r (-r)) = Matrix.diagonal botDiff := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    congr 1
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [cuspBotDiag, c, botDiff]; ring
    · intro j; simp [cuspBotDiag, c, botDiff]; ring
  have hmul : whitneyCuspDoublePointFrame m ε r * U =
      Matrix.fromBlocks
        (Matrix.diagonal (cuspTopDiag m r))
        0
        (Matrix.diagonal (cuspBotDiag m ε r r))
        (Matrix.diagonal botDiff) := by
    simp only [whitneyCuspDoublePointFrame, U, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.mul_one, add_zero, htop_zero, hbot_eq]
  have hdetU : U.det = 1 := by
    simp [U, Matrix.det_fromBlocks_zero₂₁]
  have hdetTop : (Matrix.diagonal (cuspTopDiag m r)).det = 2 * r := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [cuspTopDiag]
  have hdetBot : (Matrix.diagonal botDiff).det =
      4 * ε * r ^ 2 * (-2 * ε * r) ^ m := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [botDiff]
  calc
    (whitneyCuspDoublePointFrame m ε r).det
        = (whitneyCuspDoublePointFrame m ε r).det * U.det := by rw [hdetU, mul_one]
    _ = (whitneyCuspDoublePointFrame m ε r * U).det := (det_mul _ _).symm
    _ = (Matrix.diagonal (cuspTopDiag m r)).det * (Matrix.diagonal botDiff).det := by
        rw [hmul, Matrix.det_fromBlocks_zero₁₂]
    _ = (2 * r) * (4 * ε * r ^ 2 * (-2 * ε * r) ^ m) := by rw [hdetTop, hdetBot]
    _ = (2 * r) * (4 * ε * r ^ 2 * ((-2 : R) ^ m * ε ^ m * r ^ m)) := by
        have hpow : (-2 * ε * r) ^ m = (-2 : R) ^ m * ε ^ m * r ^ m := by
          rw [mul_pow, mul_pow]
        rw [hpow]
    _ = 8 * (-2 : R) ^ m * ε ^ (m + 1) * r ^ (m + 3) := by
        rw [pow_succ, pow_add]
        ring

/-- **Odd-Dimension Sign Flip** (`d = 2k + 1`, `m = 2k`, e.g. `d = 3` Lagrangians in complex
threefolds): negating the stabilization parameter `ε ↦ -ε` flips the two-branch Jacobian
determinant sign. -/
theorem whitneyCusp_det_neg_eps_of_even_transverse {R : Type*} [CommRing R]
    (k : ℕ) (ε r : R) :
    (whitneyCuspDoublePointFrame (2 * k) (-ε) r).det =
      -(whitneyCuspDoublePointFrame (2 * k) ε r).det := by
  rw [det_whitneyCuspDoublePointFrame, det_whitneyCuspDoublePointFrame]
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [hodd.neg_pow]
  ring

/-- **Even-Dimension Stabilization Sign Rigidity** (`d = 2k + 2`, `m = 2k + 1`, e.g. `d = 8` with
`k = 3`, `m = 7` on split abelian eightfolds): negating `ε ↦ -ε` leaves the two-branch Jacobian
determinant identically unchanged. -/
theorem whitneyCusp_det_neg_eps_of_odd_transverse {R : Type*} [CommRing R]
    (k : ℕ) (ε r : R) :
    (whitneyCuspDoublePointFrame (2 * k + 1) (-ε) r).det =
      (whitneyCuspDoublePointFrame (2 * k + 1) ε r).det := by
  rw [det_whitneyCuspDoublePointFrame, det_whitneyCuspDoublePointFrame]
  have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
  rw [heven.neg_pow]

/-- Source cusp-sheet reversal operator on `Fin (m + 1) ⊕ Fin (m + 1)`: exchanges the two branches
`(+r, 0) ↔ (-r, 0)` while reversing the cusp parameter `δs ↦ -δs` on both branches. -/
def cuspSourceReversalMatrix {R : Type*} [CommRing R] (m : ℕ) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) R :=
  let flipS : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.diagonal (Fin.cases (-1 : R) (fun _ => 1))
  Matrix.fromBlocks 0 flipS flipS 0

/-- **Even-Dimension Source Branch-Reversal Rigidity**: in every even manifold dimension
`d = 2k + 2` (`m = 2k + 1`), applying `cuspSourceReversalMatrix` (reversing the cusp traversal
direction `s ↦ -s` and swapping the two sheets) preserves the two-branch Jacobian determinant
without sign change. -/
theorem whitneyCusp_det_source_reversal_invariant_of_odd_transverse
    {R : Type*} [CommRing R] (k : ℕ) (ε r : R) :
    (whitneyCuspDoublePointFrame (2 * k + 1) ε r *
        cuspSourceReversalMatrix (2 * k + 1)).det =
      (whitneyCuspDoublePointFrame (2 * k + 1) ε r).det := by
  let flipS : Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) R :=
    Matrix.diagonal (Fin.cases (-1 : R) (fun _ => 1))
  have hrev_eq : (cuspSourceReversalMatrix (R := R) (2 * k + 1)) =
      Matrix.fromBlocks flipS 0 0 flipS *
        Matrix.fromBlocks (0 : Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) R) 1 1 0 := by
    simp only [cuspSourceReversalMatrix, flipS, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  have hdet_flip : flipS.det = -1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp
  have hdet_rev : (cuspSourceReversalMatrix (R := R) (2 * k + 1)).det = 1 := by
    rw [hrev_eq, det_mul, Matrix.det_fromBlocks_zero₁₂, hdet_flip, det_blockSwap_fin]
    have heven : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    rw [heven.neg_one_pow]
    ring
  rw [det_mul, hdet_rev, mul_one]

/-- **Split Abelian Eightfold Lagrangian Cusp Strict Negativity (`d = 8`, `m = 7` in `ℝ^16`)**:
for every nonzero stabilization parameter `ε ≠ 0` and nonzero sheet radius `r ≠ 0`, both the
forward (`+ε`) and reverse (`-ε`) Whitney–cusp double-point frames in middle real dimension `8`
have the exact same strictly negative determinant `-1024 · ε^8 · r^10 < 0`. -/
theorem eightfold_lagrangian_cusp_det_strictly_neg {ε r : ℝ} (hε : ε ≠ 0) (hr : r ≠ 0) :
    (whitneyCuspDoublePointFrame 7 ε r).det = -1024 * ε ^ 8 * r ^ 10 ∧
      (whitneyCuspDoublePointFrame 7 (-ε) r).det = -1024 * ε ^ 8 * r ^ 10 ∧
      (whitneyCuspDoublePointFrame 7 ε r).det < 0 ∧
      (whitneyCuspDoublePointFrame 7 (-ε) r).det < 0 := by
  have hpos_ε : 0 < ε ^ 8 := by
    have hsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    have h8 : ε ^ 8 = (ε ^ 2) ^ 4 := by ring
    rw [h8]
    exact pow_pos hsq 4
  have hpos_r : 0 < r ^ 10 := by
    have hsq : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have h10 : r ^ 10 = (r ^ 2) ^ 5 := by ring
    rw [h10]
    exact pow_pos hsq 5
  have hdet_pos : (whitneyCuspDoublePointFrame 7 ε r).det = -1024 * ε ^ 8 * r ^ 10 := by
    rw [det_whitneyCuspDoublePointFrame]
    ring
  have hdet_neg : (whitneyCuspDoublePointFrame 7 (-ε) r).det = -1024 * ε ^ 8 * r ^ 10 := by
    have hinv := whitneyCusp_det_neg_eps_of_odd_transverse 3 ε r
    simpa [hdet_pos] using hinv
  have hlt : -1024 * ε ^ 8 * r ^ 10 < 0 := by
    have hmul : 0 < ε ^ 8 * r ^ 10 := mul_pos hpos_ε hpos_r
    linarith
  exact ⟨hdet_pos, hdet_neg, by linarith, by linarith⟩

/-- Signed double-point index update when inserting `k_fwd` forward (`+ε`) and `k_rev` reverse
(`-ε`) Whitney–cusp double-point traces into an immersed brane of initial signed double-point
index `I₀`, weighting each local trace by the orientation sign of its Jacobian determinant. -/
noncomputable def stabilizedDoublePointIndex (m : ℕ) (ε r : ℝ)
    (I₀ : ℤ) (k_fwd k_rev : ℕ) : ℤ :=
  let sgnFwd : ℤ := if 0 < (whitneyCuspDoublePointFrame m ε r).det then 1 else -1
  let sgnRev : ℤ := if 0 < (whitneyCuspDoublePointFrame m (-ε) r).det then 1 else -1
  I₀ + (k_fwd : ℤ) * sgnFwd + (k_rev : ℤ) * sgnRev

/-- **Even-Dimensional Eliashberg–Murphy Double-Point Cancellation Barrier**: on any middle-dimensional
Lagrangian brane of dimension `d = 8` (`m = 7`) in a `16`-real-dimensional split abelian eightfold
with negative initial double-point count `I₀ = -(n_neg : ℤ)` (`n_neg > 0`), inserting any numbers
`k_fwd, k_rev : ℕ` of forward and reverse Whitney–cusp stabilization traces keeps the signed count
strictly negative (`≤ -n_neg < 0`, and equal to `-2 * n_neg` at `k_fwd = 0, k_rev = n_neg`), so the
`I = 0` hypothesis required for double-point cancellation is never met. -/
theorem even_dim_cusp_stabilizations_cannot_zero_negative_index
    {ε r : ℝ} (hε : ε ≠ 0) (hr : r ≠ 0)
    {n_neg : ℕ} (hn : 0 < n_neg) (k_fwd k_rev : ℕ) :
    stabilizedDoublePointIndex 7 ε r (-(n_neg : ℤ)) k_fwd k_rev =
        -((n_neg + k_fwd + k_rev : ℕ) : ℤ) ∧
      stabilizedDoublePointIndex 7 ε r (-(n_neg : ℤ)) k_fwd k_rev < 0 ∧
      stabilizedDoublePointIndex 7 ε r (-(n_neg : ℤ)) 0 n_neg = -2 * (n_neg : ℤ) := by
  obtain ⟨_, _, hlt_fwd, hlt_rev⟩ := eightfold_lagrangian_cusp_det_strictly_neg hε hr
  have hf_not_pos : ¬ 0 < (whitneyCuspDoublePointFrame 7 ε r).det := not_lt.mpr (le_of_lt hlt_fwd)
  have hr_not_pos : ¬ 0 < (whitneyCuspDoublePointFrame 7 (-ε) r).det :=
    not_lt.mpr (le_of_lt hlt_rev)
  have hval : stabilizedDoublePointIndex 7 ε r (-(n_neg : ℤ)) k_fwd k_rev =
      -((n_neg + k_fwd + k_rev : ℕ) : ℤ) := by
    unfold stabilizedDoublePointIndex
    simp only [hf_not_pos, hr_not_pos, ↓reduceIte]
    push_cast
    ring
  have hval_m : stabilizedDoublePointIndex 7 ε r (-(n_neg : ℤ)) 0 n_neg = -2 * (n_neg : ℤ) := by
    unfold stabilizedDoublePointIndex
    simp only [hf_not_pos, hr_not_pos, ↓reduceIte]
    ring
  refine ⟨hval, ?_, hval_m⟩
  rw [hval]
  omega

end TruthMines.HodgeWeilEightfoldBarriers
