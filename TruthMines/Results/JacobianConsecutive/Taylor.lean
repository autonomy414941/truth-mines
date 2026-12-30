module

public import TruthMines.Results.JacobianConsecutive.Binary


/-!
# Taylor expansion with a polynomial remainder in the two numerators
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s b d : ℤ} {Z T V : LaurentPolyY K}

/-- The quadratic remainder, for a polynomial of degree at most m+1. -/
def rem2 : ℕ → (ℕ → K) → LaurentPolyY K → LaurentPolyY K →
    LaurentPolyY K → LaurentPolyY K
  | 0,_,_,_,_ => 0
  | n+1,a,T,V,Z => T^n * val n (grad (fun i => a (i+1))) Z +
      V * rem2 n (fun i => a (i+1)) T V Z

theorem rem2_bound (ht : Bound r s b T) (hv : Bound r s (b+d) V) (hz : Bound r s d Z)
    (hd : 0 ≤ d) (m : ℕ) (a : ℕ → K) :
    Bound r s (((m:ℤ)-1)*(b+d)) (rem2 m a T V Z) := by
  induction m generalizing a with
  | zero => rw [rem2]; exact bound_zero _ _ _
  | succ m ih =>
    rw [rem2]
    apply Bound.add
    · exact ((ht.pow m).mul (val_bound hz hd m _)).weaken (by push_cast; linarith)
    exact (hv.mul (ih _)).weaken (by push_cast; linarith)

theorem bin_expand (m : ℕ) (a : ℕ → K) (T V Z : LaurentPolyY K) :
    bin (m+1) a T V = T^(m+1) * val (m+1) a Z +
      T^m * val m (grad a) Z * (V-Z*T) + rem2 m a T V Z * (V-Z*T)^2 := by
  induction m generalizing a with
  | zero =>
    rw [bin,bin,val_step,rem2]
    simp only [val,grad,Finset.sum_range_one,Nat.cast_zero,zero_add,one_mul,pow_zero,
      mul_one]
    ring
  | succ n ih =>
    rw [bin,ih,rem2,val_step Z (n+1) a,grad_step]
    simp only [pow_succ]
    ring

theorem val_expand (m : ℕ) (a : ℕ → K) (Z L : LaurentPolyY K) :
    val (m+1) a (Z+L) = val (m+1) a Z + val m (grad a) Z * L +
      rem2 m a 1 (Z+L) Z * L^2 := by
  have hh := bin_expand m a 1 (1*(Z+L)) Z
  rw [bin_eval] at hh
  simpa only [one_pow,one_mul,mul_one,add_sub_cancel_left] using hh

theorem shift_top {e : ℤ} (hz : Bound r s d Z) (hl : Bound r s e V)
    (he : e < d) (hd : 0 < d) (m : ℕ) (a : ℕ → K) :
    face r s (m*d+e) (val (m+1) a (Z+V) - val (m+1) a Z) =
      Polynomial.C (grad a m) * face r s d Z ^ m * face r s e V := by
  have hb := rem2_bound (bound_one r s)
    ((hz.add (hl.weaken he.le)).weaken (show d ≤ 0+d by omega)) hz hd.le m a
  have hv := hb.mul (hl.pow 2)
  have ht := hv.face_zero (show ((m:ℤ)-1)*(0+d)+(↑(2:ℕ):ℤ)*e < m*d+e by
    norm_num; linarith)
  rw [val_expand,show ∀ x y z : LaurentPolyY K, x+y+z-x = y+z by intros; ring,face_add,
    ht,add_zero,(val_bound hz hd.le m (grad a)).face_mul hl,val_top hz hd]

end
end TruthMines.JacobianConsecutive
