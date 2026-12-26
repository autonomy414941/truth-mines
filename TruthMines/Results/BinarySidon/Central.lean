module

public import TruthMines.Results.BinarySidon.Invariant
public import TruthMines.Results.BinarySidon.Support

/-!
# Enlarging a typical subspace to the image of a central projection
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {n : ℕ} {P Y Z D : Cube n}

theorem fixed_support (hZ : Fixed Z) (hP : Proj P) (h : P * Z = Z) (hy : Z * Y = P) :
    Fixed P := by
  intro σ
  let e := shuffle σ
  let P' := P.submatrix e e
  have he : Z.submatrix e e = Z := hZ σ
  have ht : P'ᵀ = P' := by simp only [P', transpose_submatrix, hP.symm]
  have h1 : P' * Z = Z := by
    calc P' * Z = P' * Z.submatrix e e := by rw [he]
         _ = Z := by rw [show P' = P.submatrix e e from rfl, submatrix_mul_equiv, h, he]
  have h2 : Z * Y.submatrix e e = P' := by
    calc Z * Y.submatrix e e = Z.submatrix e e * Y.submatrix e e := by rw [he]
         _ = P' := by rw [submatrix_mul_equiv, hy]
  have a : P * P' = P' := by rw [← h2, ← Matrix.mul_assoc, h]
  have b : P' * P = P := by rw [← hy, ← Matrix.mul_assoc, h1]
  exact ((hP.right ht a).symm.trans b)

theorem fixes_all
    (h : ∀ t : Class n, P * (block t * D) = block t * D) :
    ∀ A : Cube n, Fixed A → P * (A * D) = A * D := by
  intro A ha
  obtain ⟨c, hc⟩ := ha.expand
  rw [hc, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun t _ ↦ by rw [smul_mul_assoc, mul_smul_comm, h]

structure Central (P : Cube n) : Prop extends Proj P where
  fixed : Fixed P
  comm : ∀ A : Cube n, Fixed A → P * A = A * P

/-- The subspace spanned by the images of range(D) under the invariant
algebra is reducing for every member, since the algebra is transpose closed.
The support of a Gram sum gives its projector. -/
theorem central_proj (hd : Fixed D) :
    ∃ P : Cube n, Central P ∧ P * D = D ∧ P.trace ≤ ((n : ℝ) + 1)^4 * D.rank := by
  let B (t : Class n) := block t * D
  let G (t : Class n) := B t * (B t)ᵀ
  let Z := ∑ t, G t
  have hb (t) : Fixed (B t) := (fixed_block t).mul hd
  have hz : Fixed Z := fixed_sum fun t ↦ (hb t).mul (hb t).trans
  have hs : Z.PosSemidef := by
    apply posSemidef_sum
    intro t _
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (B t)
  obtain ⟨P, Y, hp, h, hy, ht⟩ := support_proj hs.1
  have hall := fixes_all (fixes_gram B h)
  have he (A : Cube n) (ha : Fixed A) : P * (A * P) = A * P := by
    have hg (t) : P * (A * G t) = A * G t := by
      have hh : P * (A * B t) = A * B t := by
        simpa only [Matrix.mul_assoc, B] using hall _ (ha.mul (fixed_block t))
      rw [show G t = B t * (B t)ᵀ from rfl, ← Matrix.mul_assoc A, ← Matrix.mul_assoc, hh, Matrix.mul_assoc]
    have hZ : P * (A * Z) = A * Z := by
      simp only [Z, Finset.mul_sum, hg]
    calc
      P * (A * P) = P * (A * (Z * Y)) := by rw [hy]
      _ = A * P := by rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc, hy]
  have hc (A : Cube n) (ha : Fixed A) : P * A = A * P := by
    have e := congrArg Matrix.transpose (he _ ha.trans)
    rw [transpose_mul, transpose_mul, hp.symm, transpose_transpose, Matrix.mul_assoc, he A ha] at e
    exact e.symm
  refine ⟨P, ⟨hp, fixed_support hz hp h hy, hc⟩, ?_, ?_⟩
  · have h1 : Fixed (1 : Cube n) := fun σ ↦ submatrix_one_equiv (shuffle σ)
    simpa only [one_mul] using hall 1 h1
  · have hr (t) : (G t).rank ≤ D.rank :=
      (rank_mul_le_left (B t) _).trans (rank_mul_le_right (block t) D)
    have hbound : Z.rank ≤ (n + 1)^4 * D.rank := by
      refine (rank_sum univ G).trans ((sum_le_sum fun t _ ↦ hr t).trans_eq ?_)
      simp [Class]
    rw [ht]
    exact_mod_cast hbound

end TruthMines.Results.BinarySidon
