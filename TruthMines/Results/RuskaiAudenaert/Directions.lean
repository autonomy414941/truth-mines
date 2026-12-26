module

public import TruthMines.Results.RuskaiAudenaert.Splits
public import TruthMines.Results.AlmostHadamardAmplification.FourierAndRealFactors

/-!
# Dimension of the space of two-sided perturbations

Quotient by the sum of the two null spaces. A Hermitian form on that quotient
pulls back to a Hermitian direction killing both null spaces. The partial trace
costs at most the real dimension of the input Hermitian matrices.
-/
@[expose] public noncomputable section

namespace TruthMines.Results.RuskaiAudenaert

open Matrix Set Module
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

open TruthMines.Results.AlmostHadamardAmplification

variable {m n f : ℕ}

def directions (A B : Choi m n) : Submodule ℝ (Choi m n) where
  carrier := {H | H.IsHermitian ∧ marginal H = 0 ∧ null A ≤ null H ∧ null B ≤ null H}
  zero_mem' := by
    refine ⟨isHermitian_zero, map_zero _, fun x _ => ?_, fun x _ => ?_⟩ <;>
      rw [mem_null, zero_mulVec]
  add_mem' {H K} h k := by
    refine ⟨h.1.add k.1, by rw [map_add, h.2.1, k.2.1, add_zero], ?_, ?_⟩
    · intro x hx
      rw [mem_null, add_mulVec, mem_null.mp (h.2.2.1 hx), mem_null.mp (k.2.2.1 hx), add_zero]
    · intro x hx
      rw [mem_null, add_mulVec, mem_null.mp (h.2.2.2 hx), mem_null.mp (k.2.2.2 hx), add_zero]
  smul_mem' r {H} h := by
    refine ⟨(hermitianSubmodule _).smul_mem r h.1, by rw [map_smul, h.2.1, smul_zero], ?_, ?_⟩
    · intro x hx
      rw [mem_null, smul_mulVec, mem_null.mp (h.2.2.1 hx), smul_zero]
    · intro x hx
      rw [mem_null, smul_mulVec, mem_null.mp (h.2.2.2 hx), smul_zero]

private theorem quotient_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Submodule ℂ (ι → ℂ)) (f : ℕ) (hf : finrank ℂ ((ι → ℂ) ⧸ J) = f) :
    ∃ (V : Matrix (Fin f) ι ℂ) (N : Matrix ι (Fin f) ℂ),
      V * N = 1 ∧ ∀ x ∈ J, V *ᵥ x = 0 := by
  subst f
  let e := (finBasis ℂ ((ι → ℂ) ⧸ J)).equivFun
  let L := e.toLinearMap.comp J.mkQ
  have sur : Function.Surjective L := e.surjective.comp J.mkQ_surjective
  obtain ⟨R, hr⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  refine ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' R, ?_, ?_⟩
  · apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
    exact DFunLike.congr_fun hr _
  · intro x hx
    have hz : J.mkQ x = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    rw [LinearMap.toMatrix'_mulVec, show L x = e (J.mkQ x) from rfl, hz, map_zero]

private abbrev Herm (d : ℕ) := hermitianSubmodule (Fin d)

private def pull (V : Matrix (Fin f) (Fin m × Fin n) ℂ) : Herm f →ₗ[ℝ] Choi m n where
  toFun Z := Vᴴ * Z.val * V
  map_add' X Y := by simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t X := by simp only [RingHom.id_apply, SetLike.val_smul, Matrix.mul_smul, Matrix.smul_mul]

private theorem pull_injective (V : Matrix (Fin f) (Fin m × Fin n) ℂ)
    {N : Matrix (Fin m × Fin n) (Fin f) ℂ} (h : V * N = 1) :
    Function.Injective (pull V) := by
  have left (Z : Herm f) : Nᴴ * pull V Z * N = Z.val := by
    change Nᴴ * (Vᴴ * Z.val * V) * N = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, h, conjTranspose_one, one_mul,
      Matrix.mul_assoc, h, mul_one]
  intro X Y e
  apply Subtype.ext
  rw [← left X, e, left]

private def constraint (V : Matrix (Fin f) (Fin m × Fin n) ℂ) : Herm f →ₗ[ℝ] Herm m :=
  (marginal.comp (pull V)).codRestrict _ (fun Z =>
    marginal_hermitian (isHermitian_conjTranspose_mul_mul V Z.property))

private theorem enough (A B : Choi m n) (hm : 0 < m)
    (gt : m < finrank ℂ (((Fin m × Fin n) → ℂ) ⧸ (null A ⊔ null B))) :
    1 < finrank ℝ (directions A B) := by
  let J := null A ⊔ null B
  let d := finrank ℂ (((Fin m × Fin n) → ℂ) ⧸ J)
  obtain ⟨V, N, inv, kill⟩ := quotient_matrix J d rfl
  let L := constraint V
  have inside (Z : LinearMap.ker L) : pull V Z.val ∈ directions A B := by
    have hz : marginal (pull V Z.val) = 0 :=
      congrArg Subtype.val (show L Z.val = 0 from Z.property)
    have h : J ≤ null (pull V Z.val) := by
      intro x hx
      change (Vᴴ * Z.val.val * V) *ᵥ x = 0
      rw [← mulVec_mulVec, kill x hx, mulVec_zero]
    exact ⟨isHermitian_conjTranspose_mul_mul V Z.val.property, hz,
      le_trans le_sup_left h, le_trans le_sup_right h⟩
  let F := ((pull V).comp L.ker.subtype).codRestrict _ inside
  have inj : Function.Injective F := fun _ _ h =>
    Subtype.ext (pull_injective V inv (congrArg Subtype.val h))
  have hr : finrank ℝ L.range ≤ m ^ 2 := by
    rw [← finrank_hermitianSubmodule]
    exact Submodule.finrank_le _
  have dim := L.finrank_range_add_finrank_ker
  change finrank ℝ L.range + finrank ℝ L.ker = finrank ℝ (Herm d) at dim
  rw [finrank_hermitianSubmodule] at dim
  have : m + 1 ≤ d := gt
  have hsq : m^2 + 1 < d^2 := by nlinarith
  exact lt_of_lt_of_le (by omega) (LinearMap.finrank_le_finrank_of_injective inj)

theorem directions_dim {P A : Choi m n} (hm : 0 < m) (ha : A ∈ splits P)
    (gt : P.rank + m < A.rank + (P-A).rank) :
    1 < finrank ℝ (directions A (P-A)) := by
  apply enough _ _ hm
  have he : null A ⊓ null (P-A) = null P := by
    rw [← null_add ha.1 ha.2.1, add_sub_cancel]
  have hi := Submodule.finrank_sup_add_finrank_inf_eq (null A) (null (P-A))
  rw [he] at hi
  have hq := (null A ⊔ null (P-A)).finrank_quotient_add_finrank
  rw [finrank_pi] at hq
  have := rank_null A
  have := rank_null (P-A)
  have := rank_null P
  omega

end TruthMines.Results.RuskaiAudenaert
