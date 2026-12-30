module

public import TruthMines.Results.JacobianConsecutive.Follow
public import TruthMines.Results.JacobianConsecutive.Orders
public import TruthMines.Results.JacobianConsecutive.Bands


/-!
# Transport of a positive relative weight across a vertex
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

def rel (m : ℕ) (r s d : ℤ) (p : ℤ × ℕ) := weight r s p-(m+1)*(m*d-s)

theorem rel_transfer {p : ℤ × ℕ} {j : ℤ}
    (hu : 0 < u) (hi : u*I+v*b=D) (he : r*I+s*b=d)
    (hp : rel m u v D p = j)
    (hh : D*((p.2:ℤ)-(m+1)*(m*b-1)) = j*b) :
    D*rel m r s d p = d*j := by
  have h₀ : r*D-u*d = (r*v-u*s)*b := by rw [← hi,← he]; ring
  have hx : r*rel m u v D p - u*rel m r s d p =
      (r*v-u*s)*((p.2:ℤ)-(m+1)*(m*b-1)) := by
    unfold rel
    linear_combination weights r s u v p - (m:ℤ)*(m+1)*h₀
  apply mul_left_cancel₀ hu.ne'
  rw [hp] at hx
  linear_combination -D*hx - (r*v-u*s)*hh + j*h₀

theorem top_point {F : LaurentPolyY K} {w : ℤ} (h : face r s w F ≠ 0) :
    ∃ i, (i,(face r s w F).natDegree) ∈ F.coeff.support ∧
      weight r s (i,(face r s w F).natDegree) = w := by
  apply point_of_face_coeff
  rw [Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h

variable {j : ℤ} [CharZero K]

theorem Branch.upper (h : Branch m b u v D I P Q) (he : r*I+s*b=d)
    (g : Stage m b r s d P Q B) (e : Excess m r s d j a P Q) :
    ∃ p ∈ (num m a P Q).coeff.support, d*rel m u v D p = D*j := by
  obtain ⟨i,hi,hx⟩ := top_point e.ne
  refine ⟨_,hi,rel_transfer g.hr he h.ht ?_ (g.degree_num e)⟩
  rw [rel,hx,add_sub_cancel_left]

theorem Branch.keep_fit (h : Branch m b u v D I P Q) (he : r*I+s*b=d)
    (g : Stage m b r s d P Q B) (ho : Fitted m u v D a P Q) :
    Fitted m r s d a P Q := by
  intro p hp
  by_contra! hx
  obtain ⟨l,e⟩ := excess_of_point g.hr hp hx
  obtain ⟨q,hq,hq'⟩ := h.upper he g e
  have hh : rel m u v D q ≤ 0 := sub_nonpos.mpr (ho q hq)
  exact (mul_pos h.hd e.pos).not_ge (hq' ▸ mul_nonpos_of_nonneg_of_nonpos g.hd.le hh)

theorem Stage.lower (g : Stage m b r s d P Q B) (e : Excess m r s d j a P Q)
    (hz : B.rootMultiplicity z = k) (hk : 0 < k) (t : Turn r s u v z) :
    ∃ p ∈ (num m a (t.f P) (t.f Q)).coeff.support,
      rel m u v d p = j ∧ d*((p.2:ℤ)-(m+1)*(m*k-1)) = j*k := by
  have hf := (t.push_num e.top).2
  have ne : face u v ((m+1)*(m*d-v)+j) (num m a (t.f P) (t.f Q)) ≠ 0 := by
    rw [hf,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
    exact e.ne
  obtain ⟨i,hi,hi'⟩ := first_point ne rfl
  refine ⟨_,hi,?_,?_⟩
  · exact sub_eq_iff_eq_add'.mpr hi'
  simp only [hf,← Polynomial.rootMultiplicity_eq_natTrailingDegree]
  exact g.order_num e hz hk

/-- In both directions the same ratio is forced, even if the leading
coefficient vanishes at some other root. -/
theorem Branch.pass (h : Branch m b u v D I P Q) (he : r*I+s*b=d)
    (g : Stage m b r s d P Q B) (hj : 0 < j)
    (ho : Bound u v ((m+1)*(m*D-v)+j) (num m a P Q))
    (hp : ∃ p ∈ (num m a P Q).coeff.support,
      rel m u v D p = j ∧ D*((p.2:ℤ)-(m+1)*(m*b-1)) = j*b) :
    ∃ l, Excess m r s d l a P Q ∧ D*l=d*j := by
  obtain ⟨p,hp,h₁,h₂⟩ := hp
  have hx := rel_transfer h.hu h.ht he h₁ h₂
  have hh : 0 < rel m r s d p :=
    pos_of_mul_pos_right (by rw [hx];exact mul_pos g.hd hj) h.hd.le
  obtain ⟨l,e⟩ := excess_of_point g.hr hp (sub_pos.mp hh)
  obtain ⟨q,hq,hy⟩ := h.upper he g e
  have hp' : rel m r s d p ≤ l := sub_le_iff_le_add'.mpr (e.top _ hp)
  have hq' : rel m u v D q ≤ j := sub_le_iff_le_add'.mpr (ho _ hq)
  exact ⟨l,e,le_antisymm (hy ▸ mul_le_mul_of_nonneg_left hq' g.hd.le)
    (hx ▸ mul_le_mul_of_nonneg_left hp' h.hd.le)⟩

end
end TruthMines.JacobianConsecutive
