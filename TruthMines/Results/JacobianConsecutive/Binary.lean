module

public import TruthMines.Results.JacobianConsecutive.Value


/-!
# Clearing the denominators of the common polynomial
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s d b : ℤ} {Z T V : LaurentPolyY K}

/-- The polynomial evaluated at the formal ratio V/T, multiplied by T^n. -/
def bin : ℕ → (ℕ → K) → LaurentPolyY K → LaurentPolyY K → LaurentPolyY K
  | 0,a,_,_ => C (a 0)
  | n+1,a,T,V => C (a 0)*T^(n+1) + V*bin n (fun i => a (i+1)) T V

theorem bin_map (f : LaurentPolyY K →+* LaurentPolyY K)
    (hf : ∀ t, f (C t) = C t) (n : ℕ) (a : ℕ → K) (T V : LaurentPolyY K) :
    f (bin n a T V) = bin n a (f T) (f V) := by
  induction n generalizing a with
  | zero => rw [bin,bin,hf]
  | succ n ih => rw [bin,bin,map_add,map_mul,map_mul,map_pow,hf,ih]

theorem bin_scale (n : ℕ) (a : ℕ → K) (T V L : LaurentPolyY K) :
    bin n a (L*T) (L*V) = L^n * bin n a T V := by
  induction n generalizing a with
  | zero => simp only [bin,pow_zero,one_mul]
  | succ n ih => rw [bin,bin,ih,mul_pow,pow_succ L]; ring

theorem bin_bound (ht : Bound r s b T) (hv : Bound r s (b+d) V) (hd : 0 ≤ d)
    (n : ℕ) (a : ℕ → K) : Bound r s (n*(b+d)) (bin n a T V) := by
  induction n generalizing a with
  | zero => rw [bin,Nat.cast_zero,zero_mul]; exact bound_C _ _ _
  | succ n ih =>
    rw [bin]
    refine (((ht.weaken (show b ≤ b+d by omega)).pow _).scale _).add ?_
    exact (hv.mul (ih _)).weaken (by push_cast; linarith)

theorem bin_modify (n k : ℕ) (hk : k ≤ n) (a : ℕ → K) (t : K) (T V : LaurentPolyY K) :
    bin n (fun i => a i - if i=k then t else 0) T V =
      bin n a T V - C t*T^(n-k)*V^k := by
  induction n generalizing k a with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp only [bin,ite_true,Nat.sub_zero,pow_zero,mul_one]
    exact map_sub (algebraMap K (LaurentPolyY K)) _ _
  | succ n ih =>
    cases k with
    | zero =>
      simp only [bin,ite_true,Nat.succ_ne_zero,ite_false,sub_zero,Nat.sub_zero,pow_zero,
        mul_one]
      rw [show C (a 0-t) = C (a 0)-C t from map_sub (algebraMap K (LaurentPolyY K)) _ _]
      ring
    | succ k =>
      rw [bin,bin]
      simp only [Nat.succ_inj,Nat.succ_sub_succ_eq_sub,Nat.zero_ne_add_one,ite_false,sub_zero]
      rw [ih k (by omega),pow_succ V]
      ring

theorem bin_eval (n : ℕ) (a : ℕ → K) (T Z : LaurentPolyY K) :
    bin n a T (T*Z) = T^n * val n a Z := by
  induction n generalizing a with
  | zero => simp [bin,val]
  | succ n ih => rw [bin,ih,val_step,pow_succ]; ring

theorem bin_face (ht : Bound r s b T) (hv : Bound r s (b+d) V) (hd : 0 < d)
    (n : ℕ) (a : ℕ → K) :
    face r s (n*(b+d)) (bin n a T V) = Polynomial.C (a n) * face r s (b+d) V ^ n := by
  induction n generalizing a with
  | zero => rw [bin,Nat.cast_zero,zero_mul,face_C,pow_zero,mul_one]
  | succ n ih =>
    have hh := (ht.pow (n+1)).scale (a 0)
    have low := hh.face_zero (show ((↑(n+1):ℤ)*b) < (↑(n+1):ℤ)*(b+d) from
      mul_lt_mul_of_pos_left (by omega) (by omega))
    rw [bin,face_add,low,zero_add,show (↑(n+1):ℤ)*(b+d)=b+d+n*(b+d) by push_cast; ring,
      hv.face_mul (bin_bound ht hv hd.le _ _),ih,pow_succ]
    ring

end
end TruthMines.JacobianConsecutive
