module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Rational trace estimates after extension of scalars

Split the range by a rational projection and transport the idempotent
to compare the estimate with rank over the given coefficient field.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open Matrix
open scoped Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Split the range and kernel over the rationals. This is the sole place
where the order matters for splitting. -/
theorem split_symmetric (A : Matrix I I ℚ) (hs : Aᵀ = A) :
    ∃ P L : Matrix I I ℚ, P = A * L ∧ P * A = A ∧ A * P = A ∧ Pᵀ = P := by
  let u := A.toLin'
  have hi : u.range ⊓ u.ker = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨⟨y, hy⟩, h⟩ := Submodule.mem_inf.mp hx
    change A *ᵥ y = x at hy
    change A *ᵥ x = 0 at h
    apply dotProduct_self_eq_zero.mp
    have hxy : x ⬝ᵥ A *ᵥ y = 0 := by
      rw [dotProduct_mulVec, ← hs, vecMul_transpose, h, zero_dotProduct]
    rwa [hy] at hxy
  have hc : IsCompl u.range u.ker := by
    refine ⟨disjoint_iff.mpr hi, codisjoint_iff.mpr ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    have hz := Submodule.finrank_sup_add_finrank_inf_eq u.range u.ker
    rw [hi, finrank_bot, add_zero, LinearMap.finrank_range_add_finrank_ker] at hz
    exact hz
  let p := u.range.projection u.ker hc
  obtain ⟨s, hs'⟩ := LinearMap.exists_rightInverse_of_surjective u.rangeRestrict
    u.range_rangeRestrict
  let P := LinearMap.toMatrix' p
  let L := LinearMap.toMatrix' (s ∘ₗ u.range.projectionOnto u.ker hc)
  have hpl : P = A * L := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul, toLin'_toMatrix', toLin'_toMatrix']
    apply LinearMap.ext
    intro y
    exact (congrArg Subtype.val (LinearMap.congr_fun hs'
      (u.range.projectionOnto u.ker hc y))).symm
  have hpa : P * A = A := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul, toLin'_toMatrix']
    exact LinearMap.ext fun y => Submodule.projection_apply_of_mem_left hc ⟨y, rfl⟩
  have hap : A * P = A := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul, toLin'_toMatrix']
    apply LinearMap.ext
    intro y
    have hz := LinearMap.mem_ker.mp (Submodule.sub_projection_mem hc y)
    exact (sub_eq_zero.mp ((map_sub u y (p y)).symm.trans hz)).symm
  refine ⟨P, L, hpl, hpa, hap, ?_⟩
  have hpt : Pᵀ * A = A := by simpa only [transpose_mul, hs] using congrArg transpose hap
  have hpp : Pᵀ * P = P := by rw [hpl, ← mul_assoc, ← hpl, hpt, ← hpl]
  exact (congrArg transpose hpp).symm.trans (by rw [transpose_mul, transpose_transpose, hpp])

theorem matrix_idempotent_trace {K : Type*} [Field K] (P : Matrix I I K)
    (hp : P * P = P) : P.trace = (P.rank : K) := by
  have hq : LinearMap.IsProj P.toLin'.range P.toLin' := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    rintro x ⟨y, rfl⟩
    exact LinearMap.congr_fun ((toLin'_mul P P).symm.trans (congrArg Matrix.toLin' hp)) y
  rw [← trace_toLin'_eq, hq.trace, Matrix.rank, toLin'_apply']

omit [DecidableEq I] in
theorem trace_inner (P A : Matrix I I ℚ) :
    (Pᵀ * A).trace = ∑ x : I × I, P x.1 x.2 * A x.1 x.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply]

/-- Rational Cauchy bound for the rank over any characteristic-zero
coefficient field. Only the idempotent, not positivity, is transported. -/
theorem trace_rank_bound {K : Type*} [Field K] [CharZero K] (A : Matrix I I ℚ) (hs : Aᵀ = A) :
    (A.trace)^2 ≤ ((A.map (Rat.castHom K)).rank : ℚ) *
      ∑ x : I × I, (A x.1 x.2)^2 := by
  obtain ⟨P, L, hpl, hpa, hap, hpt⟩ := split_symmetric A hs
  have hp : P * P = P := by
    calc
      _ = P * (A * L) := congrArg (P * ·) hpl
      _ = P := by rw [← mul_assoc, hpa, ← hpl]
  have ht := matrix_idempotent_trace P hp
  have hq : P.rank = (P.map (Rat.castHom K)).rank := by
    have hk := matrix_idempotent_trace (P.map (Rat.castHom K))
      (by rw [← Matrix.map_mul, hp])
    apply Nat.cast_injective (R := K)
    rw [← hk, ← AddMonoidHom.map_trace, ht, map_natCast]
  have hr : P.rank ≤ (A.map (Rat.castHom K)).rank := by
    rw [hq, hpl, Matrix.map_mul]
    exact rank_mul_le_left _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : I × I => P x.1 x.2) (fun x => A x.1 x.2)
  have hpp : (∑ x : I × I, (P x.1 x.2)^2) = (P.rank : ℚ) := by
    simp_rw [pow_two]
    rw [← trace_inner, hpt, hp, ht]
  rw [← trace_inner, hpt, hpa, hpp] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end
end TruthMines.Results.LefschetzPrimitiveLifting
