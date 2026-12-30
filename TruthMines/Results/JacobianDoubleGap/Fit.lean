module

public import TruthMines.Results.JacobianDoubleGap.Correction

/-!
# Fitting a polynomial down through weight zero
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

variable [CharZero K] [IsAlgClosed K]

/-- Reduce one layer, including the constant when the order is zero. -/
theorem Strict.fit_step (h : Strict m b r s d P Q B) (hh : d<(r+s)*b)
    (f : Polynomial K → RatY K) (hn : n≤2*m+1)
    (hp : ∀ I : Polynomial K, I.natDegree≤n → Admissible m P Q (f I))
    (hf : ∀ I J, f (I+J)=f I-ev (second P Q) J)
    (hi : I.natDegree≤n) (hj : 0≤j) (ht : j≤n*d) (hx : Small r s j (f I)) :
    ∃ J : Polynomial K, J.natDegree≤n ∧ Small r s (j-1) (f J) := by
  by_cases hc : Small r s (j-1) (f I)
  · exact ⟨I,hi,hc⟩
  have ha := hp I hi
  have ho : OrderAt r s j (f I) := ⟨hx,hc⟩
  have hd : d∣j := by
    rcases hj.eq_or_lt with e|e
    · rw [← e];exact dvd_zero _
    exact h.integer hh ha e ho
  obtain ⟨k,hk⟩ := hd
  obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le
    (nonneg_of_mul_nonneg_right (show 0≤d*k by omega) h.hd)
  have hl : l≤n := by
    apply Int.ofNat_le.mp
    apply le_of_mul_le_mul_left _ h.hd
    linarith
  rw [hk] at ho ⊢
  obtain ⟨c,he⟩ := h.monomial ho ha (hl.trans hn)
  refine ⟨I+Polynomial.monomial l c,(Polynomial.natDegree_add_le _ _).trans
    (max_le hi ((Polynomial.natDegree_monomial_le _).trans hl)),?_⟩
  rw [hf];exact he

theorem Strict.fit (h : Strict m b r s d P Q B) (hh : d<(r+s)*b)
    (f : Polynomial K → RatY K) (hn : n≤2*m+1)
    (hp : ∀ I : Polynomial K, I.natDegree≤n → Admissible m P Q (f I))
    (hf : ∀ I J, f (I+J)=f I-ev (second P Q) J)
    (hx : Small r s (n*d) (f 0)) :
    ∃ J : Polynomial K, J.natDegree≤n ∧ Small r s (-1) (f J) := by
  have aux : ∀ (j : ℕ) (I : Polynomial K), (j:ℤ)≤n*d → I.natDegree≤n →
      Small r s j (f I) → ∃ J : Polynomial K, J.natDegree≤n ∧ Small r s (-1) (f J) := by
    intro j
    induction j with
    | zero =>
      intro I ht hi hy
      simpa only [Nat.cast_zero,zero_sub] using
        h.fit_step hh f hn hp hf hi (Int.natCast_nonneg 0) ht hy
    | succ j ih =>
      intro I ht hi hy
      obtain ⟨J,hj,hz⟩ := h.fit_step hh f hn hp hf hi (Int.natCast_nonneg (j+1)) ht hy
      exact ih J (by omega) hj (hz.weaken (by omega))
  obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le (mul_nonneg (Int.natCast_nonneg n) h.hd.le)
  exact aux j 0 hj.ge (by simp) (hx.weaken hj.le)

end
end TruthMines.JacobianDoubleGap
