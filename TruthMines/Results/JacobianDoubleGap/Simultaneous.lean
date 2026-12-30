module

public import TruthMines.Results.JacobianDoubleGap.Fit

/-!
# One choice of both polynomials before branching
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K} {x y : RatY K}

variable [CharZero K]

theorem Strict.full_degree (h : Strict m b r s d P Q B)
    (hi : I.natDegree≤m+1)
    (hl : Small r s (-1) (lowForm I (inc P) (first P Q) (second P Q))) :
    I.natDegree=m+1 := by
  by_contra hn
  have ht := h.deviation hl
  let v₀ := singleScale (K:=K) r s h.hd.le
  have hw : v₀.ok 1 (second P Q) := h.weights_slope.1.lim.weaken (by rw [one_mul])
  have hg : Small r s (((m:ℤ)-1)*d) (ev (second P Q) I.derivative) :=
    v₀.grow (v₀.d_eval hw _) (show (I.natDegree:ℤ)-1≤m-1 by omega)
  have hp : Sharp r s (m*d) P := ⟨h.hp,h.fp.ne h.hb⟩
  apply (hp.inc_order h.hr.ne').high
  rw [show inc P=residual I (inc P) (second P Q)+ev (second P Q) I.derivative by
    rw [residual,sub_add_cancel]]
  exact (ht.weaken (by have := h.md;have := h.hd;omega)).add
    (hg.weaken (by linarith [h.hd]))

theorem Strict.extra_degree (h : Strict m b r s d P Q B)
    (hl : Small r s (-1) (lowForm I (inc P) (first P Q) (second P Q)))
    (hu : Small r s (-1) (highForm I J (inc P) (inc Q) (second P Q))) :
    (extra I J).natDegree≤m-2 := by
  have hh := hu.dy h.hr.ne'
  rw [high_dy _ _ _ _ h.first_den.ne] at hh
  have ht : Small r s (m*d-s-1)
      (2*lowForm I (inc P) (first P Q) (second P Q)*inc (pderivY P)) :=
    ((hl.times 2).mul (small_inc h.first_den.lim)).weaken (by omega)
  have he := ht.sub (hh.weaken (by have := h.md;omega : -1-s≤m*d-s-1))
  rw [sub_sub_cancel,mul_comm _ (ham X _)] at he
  have hy := (he.weaken (by omega : m*d-s-1≤d-s+(m*d-d-1))).cancel
    h.hr.ne' h.weights_slope.2
  have hx := hy.sub (((h.deviation hl).pow 2).weaken
    (by norm_num;have := h.md;have := h.hd;omega))
  rw [add_sub_cancel_left] at hx
  by_contra! hn
  have hm := h.hm
  have hg : extra I J ≠ 0 := by intro he;rw [he,Polynomial.natDegree_zero] at hn;omega
  apply (h.weights_slope.1.eval h.hr.ne' h.hd hg).high
  have hq := mul_le_mul_of_nonneg_right
    (show (m:ℤ)-1≤(extra I J).natDegree by omega) h.hd.le
  exact hx.weaken (by linarith)

variable [IsAlgClosed K]

theorem Strict.lo_fit (h : Strict m b r s d P Q B) (hh : d<(r+s)*b) :
    ∃ I : Polynomial K, I.natDegree=m+1 ∧
      Small r s (-1) (lowForm I (inc P) (first P Q) (second P Q)) := by
  let f := fun I : Polynomial K => lowForm (-I) (inc P) (first P Q) (second P Q)
  have h₀ : Small r s (↑(m+1:ℕ)*d) (f 0) := by
    simp only [f,lowForm,neg_zero,map_zero,add_zero]
    exact (h.first_small.sub ((small_inc h.hp).mul h.weights_slope.1.lim)).weaken
      (by push_cast;linarith)
  have he : ∀ I J, f (I+J)=f I-ev (second P Q) J := by
    intro I J
    simp only [f,lowForm,map_neg,map_add];ring
  obtain ⟨I,hi,hl⟩ := h.fit hh f (by omega : m+1≤2*m+1)
    (fun I hi => .low (by rw [Polynomial.natDegree_neg];exact hi)) he h₀
  exact ⟨-I,h.full_degree (by rw [Polynomial.natDegree_neg];exact hi) hl,hl⟩

theorem Strict.simultaneous (h : Strict m b r s d P Q B) (hh : d<(r+s)*b) :
    ∃ I J, Matches m r s d I J (inc P) (inc Q) (first P Q) (second P Q) := by
  obtain ⟨I,hi,hl⟩ := h.lo_fit hh
  let f := fun J => highForm I J (inc P) (inc Q) (second P Q)
  have h₀ : Small r s (↑(2*m+1:ℕ)*d) (f 0) := by
    simp only [f,highForm,map_zero,sub_zero]
    have ht := h.weights_slope.1.lim
    have hp := small_inc h.hp
    apply Small.add
    · apply Small.sub
      · exact ((small_inc h.hq).times 2).weaken (by push_cast;linarith)
      exact ((hp.pow 2).mul ht).weaken (by push_cast;linarith)
    exact ((hp.times 2).mul (ht.eval h.hd.le hi.le)).weaken (by push_cast;linarith)
  have he : ∀ A J, f (A+J)=f A-ev (second P Q) J := by
    intro A J
    simp only [f,highForm,map_add];ring
  obtain ⟨J,hj,hu⟩ := h.fit hh f (le_rfl : 2*m+1≤2*m+1) (fun J hj => .high hi.le hj) he h₀
  exact ⟨I,J,h.hr.ne',by have := h.hm;omega,h.hd,hi,hj,h.extra_degree hl hu,
    small_inc h.hp,h.weights_slope.1,(h.deviation hl).weaken (by omega),
    hl.weaken (by omega),hu.weaken (by omega)⟩

end
end TruthMines.JacobianDoubleGap
