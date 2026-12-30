module

public import TruthMines.Results.JacobianDoubleGap.Follow
public import TruthMines.Results.JacobianDoubleGap.Rise

/-!
# Transport of the relative weight across the common vertex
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

/-- A leading term at the chosen root, with its prescribed order. -/
structure Anchor (m n b : ℕ) (u v D j : ℤ) (F : LaurentPolyY K) : Prop where
  pos : 0<j
  top : Bound u v (n*(m*D-v)+j) F
  point : ∃ p ∈ F.coeff.support,
    relative m n u v D p=j ∧ D*((p.2:ℤ)-n*(m*b-1))=j*b

theorem relative_transfer {p : ℤ × ℕ}
    (hu : 0<u) (hi : u*i+v*b=D) (he : r*i+s*b=d)
    (hp : relative m n u v D p=j)
    (hh : D*((p.2:ℤ)-n*(m*b-1))=j*b) :
    D*relative m n r s d p=d*j := by
  have h₀ : r*D-u*d = (r*v-u*s)*b := by rw [← hi,← he];ring
  have hx : r*relative m n u v D p - u*relative m n r s d p =
      (r*v-u*s)*((p.2:ℤ)-n*(m*b-1)) := by
    unfold relative
    linear_combination weights r s u v p - (m:ℤ)*n*h₀
  apply mul_left_cancel₀ hu.ne'
  rw [hp] at hx
  linear_combination -D*hx - (r*v-u*s)*hh + j*h₀

variable [CharZero K]

omit [CharZero K] in
theorem Entry.mb (h : Entry m b u v D i P Q) : 0<m*b :=
  Nat.mul_pos (by have := h.hm;omega) h.pos

theorem Entry.first_den (h : Entry m b u v D i P Q) :
    Sharp u v (m*D-v) (pderivY P) := by
  refine ⟨dy_limit h.hp,?_⟩
  rw [face_dy h.hp,Polynomial.derivative_ne_zero]
  have hx : (face u v (m*D) P).coeff (m*b) ≠ 0 := by
    rw [coeff_face h.hu.ne' (show u*(m*i)+v*↑(m*b:ℕ)=m*D by rw [scaled,h.ht])]
    exact h.turn.p.tip
  exact (h.mb.trans_le (Polynomial.le_natDegree_of_ne_zero hx)).ne'

theorem Entry.upper_point (h : Entry m b u v D i P Q) (hd : r*i+s*b=d)
    (g : Strict m b r s d P Q B) (ha : Admissible m P Q x)
    (he : inc ((pderivY P)^n)*x=inc F) (e : Rise m n r s d j F) :
    ∃ p ∈ F.coeff.support, d*relative m n u v D p=D*j := by
  obtain ⟨l,hl,hx⟩ := top_point e.exactWt.top
  refine ⟨_,hl,relative_transfer g.hr hd h.ht ?_ (g.degree_num ha he e)⟩
  rw [relative,hx,add_sub_cancel_left]

theorem Entry.keep (h : Entry m b u v D i P Q) (hd : r*i+s*b=d)
    (g : Strict m b r s d P Q B) (ha : Admissible m P Q x)
    (ho : Small u v 0 x) : Small r s 0 x := by
  obtain ⟨n,F,hf⟩ := ha.clear g.first_den.ne
  have ht := ho.clear h.hu.ne' (h.first_den.pow n) hf
  refine ⟨_,_,_,g.first_den.pow n,hf,?_⟩
  rw [add_zero] at ht ⊢
  intro p hp
  by_contra! hx
  obtain ⟨l,e⟩ := rise_of_point g.hr hp hx
  obtain ⟨q,hq,hq'⟩ := h.upper_point hd g ha hf e
  have hh : relative m n u v D q ≤ 0 := sub_nonpos.mpr (ht q hq)
  exact (mul_pos h.hd e.pos).not_ge (hq' ▸ mul_nonpos_of_nonneg_of_nonpos g.hd.le hh)

theorem Strict.anchor (g : Strict m b r s d P Q B) (ha : Admissible m P Q x)
    (he : inc ((pderivY P)^n)*x=inc F) (e : Rise m n r s d j F)
    (hz : B.rootMultiplicity z=k) (hk : 0<k) (t : Turn r s u v z) :
    Anchor m n k u v d j (t.L^n*t.f F) := by
  obtain ⟨hb,hf⟩ := change_bound t e.exactWt.lim
  have hn : face u v (n*(m*d-v)+j) (t.L^n*t.f F) ≠ 0 := by
    rw [hf,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
    exact e.exactWt.top
  obtain ⟨l,hl,hl'⟩ := first_point hn rfl
  refine ⟨e.pos,hb,_,hl,sub_eq_iff_eq_add'.mpr hl',?_⟩
  simp only [hf,← Polynomial.rootMultiplicity_eq_natTrailingDegree]
  exact g.order_num ha he e hz hk

theorem Entry.pass (h : Entry m b u v D i P Q) (hd : r*i+s*b=d)
    (g : Strict m b r s d P Q B) (ha : Admissible m P Q x)
    (he : inc ((pderivY P)^n)*x=inc F) (e : Anchor m n b u v D j F) :
    ∃ l, Rise m n r s d l F ∧ D*l=d*j := by
  obtain ⟨p,hp,h₁,h₂⟩ := e.point
  have hx := relative_transfer h.hu h.ht hd h₁ h₂
  have hh : 0<relative m n r s d p :=
    pos_of_mul_pos_right (by rw [hx];exact mul_pos g.hd e.pos) h.hd.le
  obtain ⟨l,hf⟩ := rise_of_point g.hr hp (sub_pos.mp hh)
  obtain ⟨q,hq,hy⟩ := h.upper_point hd g ha he hf
  have hp' : relative m n r s d p ≤ l := sub_le_iff_le_add'.mpr (hf.exactWt.lim _ hp)
  have hq' : relative m n u v D q ≤ j := sub_le_iff_le_add'.mpr (e.top _ hq)
  exact ⟨l,hf,le_antisymm (hy ▸ mul_le_mul_of_nonneg_left hq' g.hd.le)
    (hx ▸ mul_le_mul_of_nonneg_left hp' h.hd.le)⟩

end
end TruthMines.JacobianDoubleGap
