module

public import TruthMines.Results.RuskaiAudenaert.Rank

/-!
# Feasible directions for the positive cone

A Hermitian perturbation killing the null space is a two-sided feasible direction.
Factor it through the positive matrix, then estimate in the operator norm.
-/
@[expose] public noncomputable section

namespace TruthMines.Results.RuskaiAudenaert

open Matrix Set Module
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A H : Mat ι}

/-- A linear right inverse on the range extended to the full space. -/
private theorem generalized_inverse (A : Mat ι) :
    ∃ J : Mat ι, ∀ x, A *ᵥ J *ᵥ A *ᵥ x = A *ᵥ x := by
  let f := A.mulVecLin
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  refine ⟨LinearMap.toMatrix' (s.comp p), fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  have h : p (A *ᵥ x) = f.rangeRestrict x := DFunLike.congr_fun hp (f.rangeRestrict x)
  rw [h]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))

private theorem factor (ha : A.IsHermitian) (hh : H.IsHermitian) (h : null A ≤ null H) :
    ∃ Z : Mat ι, Z.IsHermitian ∧ A * Z * A = H := by
  obtain ⟨J, hj⟩ := generalized_inverse A
  have he : H * J * A = H := by
    apply ext_of_mulVec_single
    intro i
    generalize (Pi.single i 1 : ι → ℂ) = x
    have hz : x - J *ᵥ A *ᵥ x ∈ null A := by rw [mem_null, mulVec_sub, hj, sub_self]
    have hm := mem_null.mp (h hz)
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec, mulVec_mulVec] at hm
    exact hm.symm
  have hf := congrArg conjTranspose he
  rw [conjTranspose_mul, conjTranspose_mul, ha.eq, hh.eq, ← Matrix.mul_assoc] at hf
  refine ⟨Jᴴ * H * J, isHermitian_conjTranspose_mul_mul J hh, ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hf, he]

private theorem small_at_one (U : Mat ι) (hu : U.IsHermitian) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → (1 + t • U).PosSemidef := by
  have hp : 0 < ‖U‖ + 1 := by positivity
  refine ⟨_, one_div_pos.mpr hp, ?_⟩
  intro t ht hb
  have h : t * ‖U‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht).trans
      ((le_div_iff₀ hp).mp hb)
  have he := IsSelfAdjoint.le_algebraMap_norm_self (-U) (show IsSelfAdjoint U from hu).neg
  rw [norm_neg, Algebra.algebraMap_eq_smul_one, neg_le_iff_add_nonneg] at he
  have hs := (Matrix.PosSemidef.one (n := ι) (R := ℂ)).smul (sub_nonneg.mpr h)
  convert hs.add (he.posSemidef.smul ht) using 1
  module

theorem small_step (ha : A.PosSemidef) (hh : H.IsHermitian) (h : null A ≤ null H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → (A + t • H).PosSemidef := by
  obtain ⟨Z, hz, he⟩ := factor ha.isHermitian hh h
  let R := CFC.sqrt A
  have hr : Rᴴ = R := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hr' : R * R = A := CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have hu : (R * Z * R).IsHermitian := by
    change (R * Z * R)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, hr, hz.eq, Matrix.mul_assoc]
  obtain ⟨δ, hd, hd'⟩ := small_at_one _ hu
  refine ⟨δ, hd, fun t ht ht' => ?_⟩
  have hk := (hd' t ht ht').mul_mul_conjTranspose_same R
  rw [hr, mul_add, add_mul, mul_one, hr', mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hr', Matrix.mul_assoc _ R R, hr', he] at hk
  exact hk

end TruthMines.Results.RuskaiAudenaert
