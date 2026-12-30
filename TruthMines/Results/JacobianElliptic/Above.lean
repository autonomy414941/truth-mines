module

public import TruthMines.Results.JacobianElliptic.Level

/-!
# Uniqueness of a balanced Jacobian face with a fixed ratio above a varying face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

theorem strict_above (hr : 0<r) (hl : u*s<r*v)
    (hp : Sharp r s d P) (hq : Sharp r s j Q)
    (he : r+s=d+j) (hn : 0<(face r s d P).natDegree)
    (h₁ : Sharp u v a P) (h₂ : Sharp u v e Q) (hm : 0 < n)
    (h : (n:ℤ)*d=(m:ℤ)*j) (h' : (n:ℤ)*a=(m:ℤ)*e) :
    u+v<a+e := by
  obtain ⟨x,hx,hx'⟩ := top_point hp.top
  obtain ⟨y,hy,hy'⟩ := top_point hq.top
  have hx₁ := h₁.lim _ hx
  have hy₁ := h₂.lim _ hy
  have h₀ : u*d+(r*v-u*s)≤r*a := by
    unfold weight at hx₁ hx'
    have ht : 1≤((face r s d P).natDegree:ℤ) := by omega
    linarith only [mul_le_mul_of_nonneg_left hx₁ hr.le,congrArg (u*·) hx',
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hl.le)]
  have hk : u*j≤r*e := by
    unfold weight at hy₁ hy'
    linarith only [mul_le_mul_of_nonneg_left hy₁ hr.le,congrArg (u*·) hy',
      mul_nonneg (sub_nonneg.mpr hl.le) (Int.natCast_nonneg (face r s j Q).natDegree)]
  have h₃ := hk.lt_of_ne (by
    intro ht
    have h₄ : u*d=r*a := by
      apply mul_left_cancel₀ (show (n:ℤ)≠0 by exact_mod_cast hm.ne')
      linear_combination u*h-r*h'+(m:ℤ)*ht
    omega)
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith only [h₀,h₃,congrArg (u*·) he]

theorem perturb (hr : 0<r) (hl : s<r*i) (hp : Sharp r s d P) (hq : Sharp r s j Q)
    (hn : 0<(face r s d P).natDegree) (hz : (face r s j Q).natDegree=0)
    (hm : 0 < n) (h : (n:ℤ)*d=(m:ℤ)*j) :
    ∃ u v, 0<u ∧ u*s<r*v ∧ v<u*i ∧ vWeight u v (Q^m)<vWeight u v (P^n) := by
  let N := max 2 (vWeight 0 1 Q+1)
  have hN : 2≤N := le_max_left _ _
  have hN' : vWeight 0 1 Q<N := (lt_add_one _).trans_le (le_max_right _ _)
  have hN₀ : 0<N := by omega
  have hq' : Bound (N*r) (N*s+1) (N*j) Q := by
    intro p hpp
    have e := hq.lim p hpp
    have h₁ := (weight_le_vWeight hpp).trans_lt hN'
    unfold weight at h₁
    rcases e.eq_or_lt with he|he
    · have hd := Polynomial.le_natDegree_of_ne_zero (face_spot hr hpp he)
      rw [hz] at hd
      unfold weight at he ⊢
      rw [Nat.eq_zero_of_le_zero hd,Nat.cast_zero,mul_zero,add_zero] at he ⊢
      rw [mul_assoc,he]
    unfold weight at he ⊢
    linarith only [h₁,mul_le_mul_of_nonneg_left (show r*p.1+s*p.2+1≤j by omega) hN₀.le]
  refine ⟨N*r,N*s+1,mul_pos hN₀ hr,by linarith only [hr],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (show s+1≤r*i by omega) hN₀.le,hN]
  obtain ⟨x,hx,he⟩ := top_point hp.top
  have ht : N*d<vWeight (N*r) (N*s+1) P := by
    apply lt_of_lt_of_le _ (weight_le_vWeight hx)
    unfold weight at he ⊢
    linarith only [congrArg (N*·) he,Int.ofNat_lt.mpr hn]
  rw [wt_sharp ((sharp_exact (mul_pos hN₀ hr).ne' (N*s+1) hp.ne).pow n)]
  apply lt_of_le_of_lt (vWeight_le_of_bound (pow_ne_zero _ hq.ne) (hq'.pow m))
  linarith only [mul_lt_mul_of_pos_left ht (show 0<(n:ℤ) by exact_mod_cast hm),congrArg (N*·) h]

end
end TruthMines.JacobianElliptic
