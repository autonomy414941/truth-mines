import TruthMines.HadamardMaximalDeterminant.FourierDiagonalization
import Mathlib.Data.ZMod.Basic

/-!
# Exact determinants of even-order bicirculants

For two integral circulants A, B, the absolute determinant of the standard
two-block construction equals the absolute determinant of AᵀA + BᵀB.
Compute the latter by Fourier diagonalization in ℤ/pℤ. We only require
orthogonality of the character table and invertibility of its order, so
the modulus need not be prime.
-/

set_option autoImplicit false

namespace TruthMines.HadamardMaximalDeterminant

open Matrix

variable {m p : ℕ} [NeZero m]

def evenBicirculant (a b : Fin m → ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ :=
  reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (circulant a) (circulant b) (circulant b)ᵀ (-(circulant a)ᵀ))

omit [NeZero m] in
theorem isSignMatrix_evenBicirculant {a b : Fin m → ℤ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1) :
    IsSignMatrix (evenBicirculant a b) := by
  intro i j
  dsimp only [evenBicirculant, reindex_apply, submatrix_apply]
  rcases (finSumFinEquiv (m := m) (n := m)).symm i with i | i <;>
    rcases (finSumFinEquiv (m := m) (n := m)).symm j with j | j
  · exact ha (j - i)
  · exact hb (j - i)
  · exact hb (i - j)
  · change -a (i - j) = 1 ∨ -a (i - j) = -1
    rcases ha (i - j) with h | h <;> simp [h]

def gramSum (a b : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  (circulant a)ᵀ * circulant a + (circulant b)ᵀ * circulant b

theorem natAbs_det_evenBicirculant (a b : Fin m → ℤ) :
    (evenBicirculant a b).det.natAbs = (gramSum a b).det.natAbs := by
  let X := fromBlocks (circulant a) (circulant b) (circulant b)ᵀ (-(circulant a)ᵀ)
  have h : X * Xᵀ = fromBlocks (gramSum a b) 0 0 (gramSum a b) := by
    have hc := congrArg Matrix.transpose (circulant_mul_comm a b)
    rw [transpose_mul, transpose_mul] at hc
    unfold X gramSum
    rw [fromBlocks_transpose, transpose_neg, transpose_transpose, transpose_transpose,
      fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, circulant_mul_comm a b, add_neg_cancel, hc, add_neg_cancel,
      circulant_mul_transpose_self, circulant_mul_transpose_self, add_comm]
  have hd := congrArg Matrix.det h
  rw [det_mul, det_transpose, det_fromBlocks_zero₂₁] at hd
  unfold evenBicirculant
  rw [det_reindex_self]
  change X.det.natAbs = _
  have hn := congrArg Int.natAbs hd
  rw [Int.natAbs_mul, Int.natAbs_mul] at hn
  exact Nat.pow_left_injective (n := 2) (by decide) (by simpa only [sq] using hn)

namespace ModularFourier

def character (w : ZMod p) (j : Fin m) : ZMod p := w ^ j.val

omit [NeZero m] in
theorem character_add {w : ZMod p} (hw : w ^ m = 1) (i j : Fin m) :
    character w (i + j) = character w i * character w j := by
  unfold character
  rw [Fin.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) m, pow_add, pow_mul, hw, one_pow, mul_one]

def table (m : ℕ) [NeZero m] (w : ZMod p) : Matrix (Fin m) (Fin m) (ZMod p) :=
  Matrix.of fun i j => character w (i * j)

theorem isUnit_det_table {w : ZMod p} (hw : w ^ m = 1) (hm : IsUnit (m : ZMod p))
    (hs : ∀ i : Fin m, ∑ k : Fin m, character w (i * k) = if i = 0 then (m : ZMod p) else 0) :
    IsUnit (table m w).det := by
  let W : Matrix (Fin m) (Fin m) (ZMod p) := Matrix.of fun i j => character w (-(i * j))
  have h : table m w * W = (m : ZMod p) • (1 : Matrix (Fin m) (Fin m) (ZMod p)) := by
    ext i j
    simp only [table, W, mul_apply, of_apply, ← character_add hw, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    have he (k : Fin m) : i * k + -(k * j) = (i - j) * k := by rw [sub_mul, mul_comm k, sub_eq_add_neg]
    simp only [he, hs, sub_eq_zero]
    split <;> simp
  apply isUnit_of_mul_isUnit_left (y := W.det)
  rw [← det_mul, h, det_smul, det_one, mul_one]
  exact hm.pow _

def transform (w : ZMod p) (a : Fin m → ℤ) (u : Fin m) : ZMod p :=
  ∑ j : Fin m, (a j : ZMod p) * character w (j * u)

theorem mul_table {w : ZMod p} (hw : w ^ m = 1) (a : Fin m → ℤ) :
    (Int.castRingHom (ZMod p)).mapMatrix (circulant a) * table m w =
      table m w * diagonal (transform w a) := by
  ext i u
  rw [mul_apply, Matrix.mul_diagonal]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
    circulant, table, of_apply, transform, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_
  change (a (j - i) : ZMod p) * character w (j * u) =
    character w (i * u) * ((a (j - i) : ZMod p) * character w ((j - i) * u))
  rw [mul_left_comm, ← character_add hw, show i * u + (j - i) * u = j * u by rw [sub_mul, add_sub_cancel]]

def powerSpectrum (w : ZMod p) (a : Fin m → ℤ) (u : Fin m) : ZMod p :=
  transform w (fun i => a (-i)) u * transform w a u

theorem det_gramSum {w : ZMod p} (hw : w ^ m = 1) (hu : IsUnit (table m w).det)
    (a b : Fin m → ℤ) :
    ((gramSum a b).det : ZMod p) = ∏ u, (powerSpectrum w a u + powerSpectrum w b u) := by
  let f := (Int.castRingHom (ZMod p)).mapMatrix (m := Fin m)
  have h (x : Fin m → ℤ) : f ((circulant x)ᵀ * circulant x) * table m w =
      table m w * diagonal (powerSpectrum w x) := by
    unfold f
    rw [circulant_transpose, map_mul, Matrix.mul_assoc, mul_table hw, ← Matrix.mul_assoc,
      mul_table hw, Matrix.mul_assoc, diagonal_mul_diagonal]
    rfl
  change (Int.castRingHom (ZMod p)) (gramSum a b).det = _
  rw [RingHom.map_det]
  apply hu.mul_right_cancel
  change (f (gramSum a b)).det * _ = _
  rw [← det_mul, gramSum, map_add, Matrix.add_mul, h, h, ← Matrix.mul_add,
    diagonal_add, det_mul, det_diagonal, mul_comm]

end ModularFourier

/-- A coarse size bound suffices to lift a single residue to ℤ. -/
theorem IsSignMatrix.det_le_factorial {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsSignMatrix M) : M.det.natAbs ≤ n.factorial := by
  let f : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  have he (i j) : f (M i j) = 1 := by
    rcases hM i j with h | h <;> rw [h] <;> rfl
  have hp (σ : Equiv.Perm (Fin n)) : (∏ i, M (σ i) i).natAbs = 1 := by
    change f _ = 1
    rw [map_prod]
    simp [he]
  rw [det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  simp only [Int.cast_id, Int.natAbs_mul, Int.units_natAbs, hp, mul_one]
  simp [Fintype.card_perm]

theorem exact_evenBicirculant {a b : Fin m → ℤ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    {D : ℕ} (hsize : D + (m + m).factorial < p)
    (hres : ((gramSum a b).det : ZMod p) = (D : ZMod p)) :
    (evenBicirculant a b).det.natAbs = D := by
  have hbnd := (isSignMatrix_evenBicirculant ha hb).det_le_factorial
  rw [natAbs_det_evenBicirculant] at hbnd ⊢
  have hdvd : (p : ℤ) ∣ (D : ℤ) - (gramSum a b).det := by
    apply Int.ModEq.dvd
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simpa only [Int.cast_natCast] using hres
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    ((Int.natAbs_sub_le _ _).trans_lt (by simp only [Int.natAbs_natCast]; omega))
  rw [← sub_eq_zero.mp hz, Int.natAbs_natCast]

end TruthMines.HadamardMaximalDeterminant
