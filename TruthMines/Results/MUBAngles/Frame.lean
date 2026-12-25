module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

open Matrix
open scoped Matrix ComplexOrder

variable {X : Type*} [Fintype X] {d : ℕ}

/-- A Gram matrix of d orthonormal bases, each phased towards the same marked ray.
Only the tight frame and row sum identities, and Hermitian symmetry, will be used. -/
structure Frame (d : ℕ) (G : Matrix X X ℂ) : Prop where
  herm : G.IsHermitian
  tight : ∀ i j, ∑ k, G i k * G k j = d * G i j
  rows : ∀ i, ∑ k, G i k = (d : ℂ)

def centered (d : ℕ) (G : Matrix X X ℂ) : Matrix X X ℂ :=
  Matrix.of fun i j => G i j - (d : ℂ)⁻¹

variable {G T : Matrix X X ℂ}

private lemma Frame.cols (h : Frame d G) (j : X) : ∑ k, G k j = (d : ℂ) := by
  calc
    _ = star (∑ k, G j k) := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun k _ => (congrArg (fun M => M k j) h.herm.eq).symm
    _ = _ := by rw [h.rows, star_natCast]

private lemma Frame.center_herm (h : Frame d G) : (centered d G).IsHermitian := by
  apply Matrix.ext
  intro i j
  have he : star (G j i) = G i j := congrArg (fun M => M i j) h.herm.eq
  simp [centered, he]

private lemma Frame.center_sq (h : Frame d G) (hd : (d : ℂ) ≠ 0)
    (hc : Fintype.card X = d^2) :
    centered d G * centered d G = (d : ℂ) • centered d G := by
  ext i j
  simp only [Matrix.mul_apply, centered, of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.tight, h.rows, h.cols, Finset.sum_const,
    Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_pow, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Pair the centered frames. Transposition turns the diagonal into the row sums
of a Schur product. -/
def cross (d : ℕ) (G T : Matrix X X ℂ) := centered d G * (centered d T)ᵀ

lemma Frame.diag_cross (h : Frame d G) (t : Frame d T) (hd : (d : ℂ) ≠ 0)
    (hc : Fintype.card X = d^2) (i : X) :
    cross d G T i i = (∑ j, G i j * T i j) - 1 := by
  simp only [cross, Matrix.mul_apply, transpose_apply, centered, of_apply,
    sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    h.rows, t.rows, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_pow]
  field_simp
  ring

/-- The cross trace controls all entries, by an exact Hilbert–Schmidt identity. -/
private lemma frame_energy {A B : Matrix X X ℂ} {c : ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h₁ : A*A = c • A) (h₂ : B*B = c • B) :
    ((A * B)ᴴ * (A * B)).trace = c * (c * (A * B).trace) := by
  rw [conjTranspose_mul, hA.eq, hB.eq, Matrix.mul_assoc, ← Matrix.mul_assoc A, h₁,
    Matrix.smul_mul, trace_mul_comm B, Matrix.smul_mul, Matrix.mul_assoc A, h₂,
    Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]

lemma Frame.energy (h : Frame d G) (t : Frame d T) (hd : (d : ℂ) ≠ 0)
    (hc : Fintype.card X = d^2) :
    ((cross d G T)ᴴ * cross d G T).trace = d * (d * (cross d G T).trace) := by
  apply frame_energy h.center_herm t.center_herm.transpose (h.center_sq hd hc)
  rw [← transpose_mul, t.center_sq hd hc, transpose_smul]

/-- Opposite diagonals force both Gram pairings to vanish identically. -/
theorem cross_zero {G' T' : Matrix X X ℂ} (hd : (d : ℂ) ≠ 0) (hc : Fintype.card X = d^2)
    (h : Frame d G) (t : Frame d T) (h' : Frame d G') (t' : Frame d T')
    (hs : ∀ i, cross d G T i i = -cross d G' T' i i) :
    cross d G T = 0 := by
  have htrace : (cross d G T).trace = -(cross d G' T').trace := by
    simp only [Matrix.trace, diag_apply, hs, Finset.sum_neg_distrib]
  have hzero : ((cross d G T)ᴴ * cross d G T).trace +
      ((cross d G' T')ᴴ * cross d G' T').trace = 0 := by
    rw [h.energy t hd hc, h'.energy t' hd hc, htrace]
    ring
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (posSemidef_conjTranspose_mul_self _).trace_nonneg
      (posSemidef_conjTranspose_mul_self _).trace_nonneg).mp hzero).1

end TruthMines.Results.MUBAngles
