module

public import TruthMines.Results.JacobianConsecutive.Divide
public import TruthMines.Results.JacobianConsecutive.Gain


/-!
# The polynomial correction at a positive order
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L k : ℤ} {P Q Z : LaurentPolyY K} {a : ℕ → K}

variable {I : ℤ} {b : K}

theorem grad_nonzero [CharZero K] {n : ℕ} (h : a (n+1) ≠ 0) : grad a n ≠ 0 := by
  rw [grad]
  exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) h

theorem Window.correct [CharZero K] (h : Window m r s u v d D L) (hk : 0 < k)
    (hi : r*I+s=d) (hi' : u*I+v=D)
    (hp : Bound u v (m*D) P) (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hb : b ≠ 0) (fz : face r s d Z = Polynomial.C b * Polynomial.X)
    (hn : a (m+1) ≠ 0) :
    ∃ J, Bound r s (d-k) J ∧ Bound u v D J ∧
      Cap r s (m*d-k) (m-2) (err m a P (Z+J)) := by
  cases m with
  | zero => have := h.hm; omega
  | succ n =>
    let c := grad (grad a) n * b ^ n
    have hc : c ≠ 0 := mul_ne_zero (grad_nonzero (grad_nonzero hn)) (pow_ne_zero _ hb)
    have ha : Bound u v (↑(n+1:ℕ)*D) (err (n+1) a P Z) :=
      hp.sub (val_bound hz' h.hD.le _ _)
    have wt : r*(n*I)+s*n = n*d := by linear_combination (n:ℤ)*hi
    have wt' : u*(n*I)+v*n = n*D := by linear_combination (n:ℤ)*hi'
    obtain ⟨J,hj,hj',he⟩ := divide_layer ha hc (n*I) n r s (↑(n+1:ℕ)*d-k)
    rw [wt,show ↑(n+1:ℕ)*d-k-n*d = d-k by push_cast; ring] at hj
    rw [wt',show ↑(n+1:ℕ)*D-n*D = D by push_cast; ring] at hj'
    refine ⟨J,hj,hj',?_⟩
    rw [show (↑(n+1:ℕ):ℤ)-2 = n-1 by omega]
    apply cap_replace h.hr.ne' he
    have ht := shift_top hz hj (by omega) h.hd n (grad a)
    rw [fz,mul_pow,← map_pow,← mul_assoc,← map_mul] at ht
    have bm := bound_monom r s (n*I) n c
    have fm := bm.face_mul hj
    rw [face_monom,wt] at fm
    rw [show (↑(n+1:ℕ):ℤ)*d-k = n*d+(d-k) by push_cast; ring]
    rw [show err (n+1) a P (Z+J) =
      err (n+1) a P Z - (val (n+1) (grad a) (Z+J) - val (n+1) (grad a) Z) by
        unfold err; ring,face_sub,ht,face_sub,fm]

theorem Window.shift_band (h : Window m r s u v d D L) (hk : 0 < k)
    (hp : Bound r s (m*d) P) (hz : Bound r s d Z)
    {J : LaurentPolyY K} (hj : Bound r s (d-k) J)
    (ha : Above r s u v (m*d-k) L (err m a P Z))
    (hc : Cap r s (m*d-k) (m-2) (err m a P (Z+J))) :
    Band r s u v (m*d) L k (m-2) (err m a P (Z+J)) := by
  have hf := hz.add (hj.weaken (by omega : d-k ≤ d))
  refine ⟨hp.sub (val_bound hf h.hd.le _ _),?_⟩
  rintro ⟨i,j⟩ hi hh
  rcases hh.eq_or_lt with he|he
  · exact .inr ⟨he.symm,hc _ hi he.symm⟩
  have hlim := val_shift hz hj (by omega) h.hd.le m (grad a)
  change m*d-k < r*i+s*j at he
  have heq : err m a P (Z+J) = err m a P Z -
      (val m (grad a) (Z+J)-val m (grad a) Z) := by unfold err; ring
  rw [Finsupp.mem_support_iff,heq,coeff_sub,coeff_absent hlim (by linarith :
    ((m:ℤ)-1)*d+(d-k) < r*i+s*j),sub_zero] at hi
  exact .inl (ha (i,j) (Finsupp.mem_support_iff.mpr hi) he)

theorem shift_work {J : LaurentPolyY K} (hk : 0 < k) (hd : 0 < d)
    (hp : Bound r s (m*d) P) (hz : Bound r s d Z) (hj : Bound r s (d-k) J)
    (hs : Bound r s ((m+1)*d-k) (work m a P Q Z)) :
    Bound r s ((m+1)*d-k) (work m a P Q (Z+J)) := by
  rw [show work m a P Q (Z+J) = work m a P Q Z - P*J +
    (val (m+1) a (Z+J) - val (m+1) a Z) by unfold work; ring]
  exact (hs.sub ((hp.mul hj).weaken (by linarith))).add
    ((val_shift hz hj (by omega) hd.le _ a).weaken (by push_cast; linarith))

end
end TruthMines.JacobianConsecutive
