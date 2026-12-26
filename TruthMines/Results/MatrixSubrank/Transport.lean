module

public import TruthMines.Results.MatrixSubrank.Flags

/-! Transport a diagonal restriction to a pair of dual generic bases. -/

@[expose] public section

open Finset Module
open scoped Matrix

namespace TruthMines.Results.MatrixSubrank
noncomputable section

variable {K F : Type} [Field K] [Field F] {n r : ℕ}

abbrev Sq (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

def observe (c : Fin n × Fin n → F) : Sq n F →ₗ[F] F where
  toFun P := ∑ a, P a.1 a.2 * c a
  map_add' P Q := by simp [add_mul,sum_add_distrib]
  map_smul' t P := by simp [mul_sum,mul_assoc]

/-- A diagonal restriction. The first input is stored transposed to
make the contracted index the row in both families. -/
def Diagonal (A B : Fin r → Sq n K) (c : Fin r → Fin n × Fin n → K) : Prop :=
  ∀ i j t, observe (c t) ((A i)ᵀ * B j) =
    if i = t then if j = t then 1 else 0 else 0

variable {A B : Fin r → Sq n K} {c : Fin r → Fin n × Fin n → K}

theorem Diagonal.separated (h : Diagonal A B c) : Separated A B := by
  intro x y he t
  let X := ∑ i, x i • A i
  let Y := ∑ i, y i • B i
  have hx (j a) : X j a = row A j x a := by
    simp [X,Matrix.sum_apply,row_apply]
  have hy (j a) : Y j a = row B j y a := by
    simp [Y,Matrix.sum_apply,row_apply]
  have hz : Xᵀ * Y = 0 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply sum_eq_zero
    intro j _
    rw [Matrix.transpose_apply,hx,hy]
    rcases he j with hj|hj <;> simp [hj]
  have ht := congrArg (observe (c t)) hz
  unfold Diagonal at h
  simp only [X,Y,Matrix.transpose_sum,Matrix.transpose_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,map_sum,map_smul,h,map_zero,smul_eq_mul] at ht
  simpa [mul_ite,ite_mul,sum_ite_irrel,or_comm] using ht

theorem Diagonal.change (h : Diagonal A B c) (f : K →+* F) (G : Sq n F)
    (hu : IsUnit G.det) :
    Diagonal (fun i => G * (A i).map f) (fun j => G⁻¹ᵀ * (B j).map f)
      (fun t a => f (c t a)) := by
  intro i j t
  have he : (G * (A i).map f)ᵀ * (G⁻¹ᵀ * (B j).map f) = ((A i)ᵀ * B j).map f := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Gᵀ,← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul G hu,Matrix.transpose_one,Matrix.one_mul,
      Matrix.map_mul,Matrix.transpose_map]
  rw [he]
  simpa only [observe,LinearMap.coe_mk,AddHom.coe_mk,Matrix.map_apply,map_sum,map_mul,
    apply_ite f,map_zero,map_one] using congrArg f (h i j t)

theorem diagonal_bound (h : Diagonal A B c) :
    2*r ≤ n*(n+1) ∧ (0 < n → Even n → 2*r < n*(n+1)) := by
  obtain ⟨F,inst,f,G,hg,hu⟩ := generic_basis K (Fin n)
  have he := flag_estimate (mobile_act hg A) (mobile_act (dual_free hg hu) B)
    (h.change f G hu).separated
  simpa only [Fintype.card_fin] using he

end
end TruthMines.Results.MatrixSubrank
