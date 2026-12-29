/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Glue
public import TruthMines.Results.TripleProductBasic.Statement.Physical

/-!
# The radical character and affine support
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Rotating the top radical

The first row of the radical transforms on the right by the
inverse matrix. Pairing it with the normalized row is equivalent
to pairing the original row with the rotated direction.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

private lemma lower_fixed (u : Upper v) (hu : u.val.val 1 2 = 0) (j : Fin 2) (l : B) :
    u.val.val j.succ l = (1 : Matrix B B (LocalField v)) j.succ l := by
  by_cases h : l ≤ j.succ
  · rw [Upper.lower u h,Matrix.one_apply]
  · have hx := (by decide : ∀ (j : Fin 2) (l : B), ¬l ≤ j.succ → j.succ = 1 ∧ l = 2) j l h
    rw [hx.1,hx.2,hu,Matrix.one_apply_ne (by decide)]

variable (r : Rotation v) (i : B) (u : Upper v) (hu : u.val.val 1 2 = 0)

private lemma first_fixed (l : B) : (block v r i * u.val).val 0 l = u.val.val 0 l := by
  simp [Units.val_mul,Matrix.mul_apply,block_first]

include hu in
private lemma lower_rotated (j : Fin 2) (l : B) :
    (block v r i * u.val * block v r⁻¹ i).val j.succ l =
    (1 : Matrix B B (LocalField v)) j.succ l := by
  have he (b : B) : (block v r i * u.val).val j.succ b = (block v r i).val j.succ b := by
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_succ,block_left,zero_mul,zero_add]
    simp only [lower_fixed u hu,Matrix.one_apply]
    induction b using Fin.cases <;> simp [block_left]
  have hi : block v r i * block v r⁻¹ i = 1 := by
    rw [block_inv,Pi.inv_apply,mul_inv_cancel]
  rw [Units.val_mul,Matrix.mul_apply]
  simp_rw [he]
  rw [← Matrix.mul_apply,← Units.val_mul,hi]
  rfl

private lemma first_rotated :
    (block v r i * u.val * block v r⁻¹ i).val 0 0 = 1 := by
  rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [first_fixed,block_left,mul_zero,sum_const_zero,add_zero,block_first,
    ite_true,mul_one,Upper.lower u (by decide : (0 : B) ≤ 0)]

include hu in
public lemma rotated_upper :
    ∃ u' : Upper v, u'.val * block v r i = block v r i * u.val ∧ u'.val.val 1 2 = 0 ∧
      u'.val.val 0 1 = ∑ j : Fin 2, ((r.1 i)⁻¹).val.val j 0 * u.val.val 0 j.succ := by
  let g := block v r i * u.val * block v r⁻¹ i
  have hg : g ∈ Gn.N 3 (LocalField v) := by
    apply (Gn.mem_N _).mpr
    intro a b h
    induction a using Fin.cases
    · have hb : b = 0 := by omega
      rw [hb,Matrix.one_apply_eq]
      exact first_rotated r i u
    · exact lower_rotated r i u hu _ _
  refine ⟨⟨g,hg⟩,?_,?_,?_⟩
  · change g * _ = _
    dsimp only [g]
    rw [block_inv,Pi.inv_apply,inv_mul_cancel_right]
  · exact (lower_rotated r i u hu 0 2).trans (Matrix.one_apply_ne (by decide))
  · change (block v r i * u.val * block v r⁻¹ i).val 0 (0 : Fin 2).succ = _
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_succ,block_first,ite_eq_right (by decide),
      mul_zero,zero_add]
    apply sum_congr rfl
    intro j _
    rw [first_fixed,block_lower,mul_comm]
    rfl

end Geometry

end

/-!
## The original paired character on all row directions

The top unipotent transforms exactly with the pairing of (3.6.4)
in the paired row coordinates.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

public lemma inverse_phase (χ : Scale v) (z : LocalField v) :
    phase v (opposite v χ) (-z) = phase v χ z := by
  change (Place.fin v).psi ((-χ.val.val) * (-z)) = (Place.fin v).psi (χ.val.val * z)
  rw [neg_mul_neg]

public lemma Extends.character {F : Bundle v} {b : Physical v} {χ : Scale v}
    (h : Extends F b) (hf : radical v (opposite v χ) F) : physicalRadical v χ b := by
  intro p g u hu
  by_cases hp : p ∈ openOrbit v
  swap
  · rw [h.2 _ _ hp,h.2 _ _ hp,mul_zero]
  obtain ⟨T,κ,w,d,r,rfl⟩ := hp
  choose u' h₁ h₂ h₃ using fun i => rotated_upper r i (u i) (hu i)
  have he : block v r * (fun i => (u i).val * g i) =
      (fun i => (u' i).val * (block v r * g) i) := by
    funext i
    rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,← h₁,mul_assoc]
  rw [h.1,h.1,he,prolong,prolong]
  by_cases hi : 0 ≤ T ∧ 0 ≤ κ
  swap
  · rw [ite_eq_right hi,ite_eq_right hi,mul_zero]
  have hc : charge v (opposite v χ) (fun i => (T i).toNat) u' =
      phase v (opposite v χ) (-(∑ i, ∑ j : Fin 2, (turn v (coordinates v T κ w d) r).1 i j *
        (u i).val.val 0 j.succ)) := by
    unfold charge
    congr 2
    apply sum_congr rfl
    intro i _
    rw [Int.toNat_of_nonneg (hi.1 i),h₃,mul_sum]
    exact sum_congr rfl fun j _ => by rw [turn_row]; ac_rfl
  rw [ite_eq_left hi,ite_eq_left hi,hf _ _ _ _ _ u' h₂,hc,inverse_phase]
  ac_rfl

end Geometry

end

/-!
## Support on the integral model in all coordinates

Every tensor entry is controlled even away from the normalized
four-dimensional subspace.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

open IsUltrametricDist

private lemma norm_tensor (r : Rotation v) (a b : Corner) : ‖tensorMatrix v r a b‖ ≤ 1 := by
  rw [tensorMatrix,Matrix.of_apply,norm_prod]
  rw [Fin.prod_univ_three]
  have h (i : B) := finitePlaceIntegralEntryNorm v (r.1 i).property (a i) (b i)
  exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (h 2)).trans (mul_le_of_le_one_right (norm_nonneg _) (h 1))).trans (h 0)

private lemma matrix_test (r : Rotation v) (i : B) (g : FinitePlaceGL 3 v)
    (hd : ‖(block v r i * g).val.det‖ = 1)
    (hu : ∀ j : B, j ≠ 0 → ∀ l, ‖(block v r i * g).val j l‖ ≤ 1) :
    ‖g.val.det‖ = 1 ∧ ∀ j : B, j ≠ 0 → ∀ l, ‖g.val j l‖ ≤ 1 := by
  constructor
  · rwa [Units.val_mul,Matrix.det_mul,norm_mul,
      finitePlaceIntegralSubgroup_norm_det v (block_compact r i),one_mul] at hd
  · intro j hj l
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    have he : g = block v r⁻¹ i * (block v r i * g) := by
      rw [block_inv,Pi.inv_apply,inv_mul_cancel_left]
    rw [he,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_succ,block_left,zero_mul,zero_add]
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro b _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (finitePlaceIntegralEntryNorm v (block_compact r⁻¹ i) a.succ b.succ)).trans
      (hu b.succ (Fin.succ_ne_zero b) l)

public lemma Extends.support {F : Bundle v} {b : Physical v}
    (h : Extends F b) (hf : integralModel v F) : physicalSupport v b := by
  intro p g hn
  have hp : p ∈ openOrbit v := by_contra fun hh => hn (h.2 p g hh)
  refine ⟨hp,?_⟩
  obtain ⟨T,κ,w,d,r,rfl⟩ := hp
  rw [h.1,prolong] at hn
  split at hn
  swap
  · exact (hn rfl).elim
  next hi =>
    obtain ⟨hd,hg⟩ := hf _ _ _ _ _ (right_ne_zero_of_mul hn)
    refine ⟨?_,?_,fun i => matrix_test r i _ (hg i).1 (hg i).2⟩
    · intro i j
      rw [turn_row,norm_mul,norm_power]
      apply (mul_le_of_le_one_left (zpow_pos v.step_pos _).le
        (finitePlaceIntegralEntryNorm v ((r.1 i)⁻¹).property j 0)).trans
      exact zpow_le_one_of_nonpos₀ v.one_lt_step.le (neg_nonpos.mpr (hi.1 i))
    · intro a
      rw [turn_tensor,norm_mul,(Place.mem_subgroup_fin v _).mp r.2.property,one_mul]
      apply (norm_add_le_max _ _).trans
      apply max_le
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_tensor r top a)).trans hd
      · apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
        intro i _
        rw [norm_mul,norm_entry]
        apply (mul_le_of_le_one_right (zpow_pos v.step_pos _).le
          (norm_tensor r (tip i) a)).trans
        exact zpow_le_one_of_nonpos₀ v.one_lt_step.le (neg_nonpos.mpr (hi.2 i))

end Geometry

end

end TruthMines.Results.TripleProductBasic
