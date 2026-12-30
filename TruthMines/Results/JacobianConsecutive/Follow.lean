module

public import TruthMines.Results.JacobianConsecutive.Turn
public import TruthMines.Results.JacobianConsecutive.Branch


/-!
# Following any root while preserving the arithmetic restrictions
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

theorem first_point {N : ℕ} (hf : face r s d P ≠ 0)
    (hl : (face r s d P).natTrailingDegree = N) :
    ∃ i, (i,N) ∈ P.coeff.support ∧ r*i+s*N = d := by
  apply point_of_face_coeff
  rw [← hl]
  exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hf

theorem Turn.bottom (t : Turn r s u v z)
    (hp : Bound r s (m*d) P) (fp : Power r s d m P B)
    (hb : B ≠ 0) (hz : B.rootMultiplicity z = k) (he : u*I+v*k=d) :
    Bottom u v (m*I) (m*k) (t.f P) := by
  have ht := t.leading hp
  have hf : face u v (m*d) (t.f P) ≠ 0 := by
    rw [ht,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
    exact fp.ne hb
  have hl : (face u v (m*d) (t.f P)).natTrailingDegree = m*k := by
    rw [ht,← Polynomial.rootMultiplicity_eq_natTrailingDegree,fp.mult hb,hz]
  have hw : u*(m*I)+v*↑(m*k:ℕ) = m*d := by rw [scaled,he]
  obtain ⟨i,hi,hI⟩ := first_point hf hl
  have hx : i=m*I := mul_left_cancel₀ t.hu.ne' (by linarith)
  subst i
  refine ⟨Finsupp.mem_support_iff.mp hi,by rw [hw];exact t.push hp,?_⟩
  intro p hq hh
  have hc : (face u v (m*d) (t.f P)).coeff p.2 ≠ 0 := by
    rw [coeff_face t.hu.ne' (show u*p.1+v*p.2 = m*d from hh.trans hw)]
    exact Finsupp.mem_support_iff.mp hq
  rw [← hl]
  exact Polynomial.natTrailingDegree_le_of_ne_zero hc

theorem Stage.zero_index (h : Stage m b r s d P Q B)
    (hz : B.rootMultiplicity 0 = k) : ∃ I, r*I+s*k = d := by
  obtain ⟨i,_,hi⟩ := first_point (h.fp.ne h.hb) (h.fp.low h.hb)
  obtain ⟨j,_,hj⟩ := first_point (h.fq.ne h.hb) (h.fq.low h.hb)
  refine ⟨j-i,?_⟩
  rw [hz] at hi hj
  push_cast at hi hj
  linear_combination hj-hi

variable [CharZero K]

theorem Stage.follow (h : Stage m b r s d P Q B)
    (hz : B.rootMultiplicity z = k) (hk : 0 < k) :
    ∃ u v I, ∃ t : Turn r s u v z, Branch m k u v d I (t.f P) (t.f Q) := by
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
  have hq : Bound r s (↑(m+1:ℕ)*d) Q := by rw [Nat.cast_succ];exact h.hq
  have w : Vertex u v I k m (m+1) (t.f P) (t.f Q) :=
    ⟨t.pair h.pair,t.hu,t.bottom h.hp h.fp h.hb hz hi,t.bottom hq h.fq h.hb hz hi⟩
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
  refine ⟨u,v,I,t,w,hi,hk,h.hd,?_,?_,?_⟩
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

end
end TruthMines.JacobianConsecutive
