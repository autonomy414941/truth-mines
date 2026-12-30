module

public import TruthMines.Results.JacobianDoubleGap.Next

/-!
# The inherited restrictions after taking a root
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

theorem Strict.zero_index (h : Strict m b r s d P Q B)
    (hz : B.rootMultiplicity 0 = k) : ∃ I, r*I+s*k = d := by
  obtain ⟨i,_,hi⟩ := first_point (h.fp.ne h.hb) (h.fp.low h.hb)
  obtain ⟨j,_,hj⟩ := first_point (h.fq.ne h.hb) (h.fq.low h.hb)
  refine ⟨j-2*i,?_⟩
  rw [hz] at hi hj
  push_cast at hi hj
  linear_combination hj-2*hi

variable [CharZero K]

theorem Strict.follow (h : Strict m b r s d P Q B)
    (hz : B.rootMultiplicity z = k) (hk : 0 < k) :
    ∃ u v I, ∃ t : Turn r s u v z, Entry m k u v d I (t.f P) (t.f Q) := by
  have hl : k ≤ b := by rw [← hz,← h.deg]; exact mult_le h.hb z
  have step : ∃ u v I, ∃ t : Turn r s u v z,
      u*I+v*k=d ∧ (u=r ∨ (u=1 ∧ r*k ≤ b)) := by
    by_cases he : z=0
    · subst z
      obtain ⟨I,hi⟩ := h.zero_index hz
      exact ⟨r,s,I,Turn.atZero h.hr s,hi,.inl rfl⟩
    exact ⟨1,r+s-1,d-(r+s-1)*k,Turn.translated h.hr s z,
      by ring,.inr ⟨rfl,by rw [← hz];exact h.cost he⟩⟩
  obtain ⟨u,v,I,t,hi,hw⟩ := step
  have hq : Bound r s (↑(2*m+1:ℕ)*d) Q := by
    rw [show (↑(2*m+1:ℕ):ℤ)*d=2*(m*d)+d by push_cast;ring];exact h.hq
  have hpq : Pair 2 (2+1) P Q := ⟨⟨by decide,by decide,by decide⟩,h.pair.unit⟩
  have w : Vertex u v I k m (2*m+1) (t.f P) (t.f Q) :=
    ⟨⟨h.pair.idx,(t.pair hpq).unit⟩,t.hu,t.bottom h.hp h.fp h.hb hz hi,t.bottom hq h.fq h.hb hz hi⟩
  have hx (hj : 0 ≤ (k:ℤ)-I) : r*((k:ℤ)-I) ≤ (r+s)*b-d := by
    have he : u*((k:ℤ)-I) = (r+s)*k-d := by
      rw [← t.sum]
      linear_combination -hi
    have he' : 0 ≤ r+s := by
      have h₁ := mul_nonneg t.hu.le hj
      exact (pos_of_mul_pos_left (show 0 < (r+s)*k by linarith [h.hd])
        (Int.natCast_nonneg k)).le
    rcases hw with h₁|⟨h₁,h₂⟩
    · rw [h₁] at he
      linarith [mul_le_mul_of_nonneg_left (show (k:ℤ) ≤ b by omega) he']
    have h₃ := mul_le_mul_of_nonneg_left h₂ he'
    have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ r by have := h.hr; omega) h.hd.le
    rw [h₁,one_mul] at he
    linarith [congrArg (r*·) he]
  refine ⟨u,v,I,t,w,hi,h.hm,hk,h.hd,?_,?_,?_⟩
  · by_cases h₀ : 0 ≤ (k:ℤ)-I
    · apply le_of_mul_le_mul_left _ h.hr
      linarith [hx h₀,h.budget]
    have := h.hm
    omega
  · intro l hl' hll
    exact h.cop l hl' ((mul_le_mul_of_nonneg_left hll h.hr.le).trans (hx (by omega)))
  intro _
  rw [t.sum]
  exact h.room

theorem Strict.descend [IsAlgClosed K] (g : Strict m b r s d P Q B) (hh : d < (r+s)*b) :
    ∃ (z : K) (k : ℕ) (u v I : ℤ) (t : Turn r s u v z),
      B.rootMultiplicity z = k ∧ (I < k) ∧ Entry m k u v d I (t.f P) (t.f Q) := by
  obtain ⟨z,hz⟩ := g.high hh
  have hk : 0 < B.rootMultiplicity z := by
    by_contra! hn
    rw [show B.rootMultiplicity z=0 by omega,Nat.cast_zero,mul_zero] at hz
    have := g.hd
    omega
  obtain ⟨u,v,I,t,h⟩ := g.follow rfl hk
  refine ⟨z,_,u,v,I,t,rfl,?_,h⟩
  rw [← t.sum] at hz
  apply lt_of_mul_lt_mul_left _ t.hu.le
  linarith [h.ht]

end
end TruthMines.JacobianDoubleGap
