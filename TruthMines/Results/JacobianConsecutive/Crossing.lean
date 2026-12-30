module

public import TruthMines.Results.JacobianConsecutive.Passage
public import TruthMines.Results.JacobianConsecutive.Threshold


/-!
# Two thresholds for descent through a common vertex
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- A witness below height N for every violation of the bound o/2. -/
def Witness (u v o N : ℤ) (F : LaurentPolyY K) : Prop :=
  ∀ p ∈ F.coeff.support, o < 2*weight u v p →
    ∃ q ∈ F.coeff.support, weight u v p ≤ weight u v q ∧ (q.2:ℤ) < N

/-- At an outgoing face we control even its highest transverse exponent. -/
def Short (r s w N : ℤ) (F : LaurentPolyY K) : Prop :=
  ∀ {t}, w < 2*t → Bound r s t F → face r s t F ≠ 0 →
    ((face r s t F).natDegree:ℤ) < N

/-- Relative to a transverse exponent N the threshold can move by at
most half the slope change. The two applications use N=mb-1 and N=mb. -/
structure Crossing (u v r s o w N : ℤ) : Prop where
  hu : 0 < u
  hr : 0 < r
  hs : u*s < r*v
  lower : (r*v-u*s)*(2*N-1) ≤ r*o-u*w
  upper : r*o-u*w ≤ (r*v-u*s)*(2*N)

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}
variable {p q : ℤ × ℕ} {F : LaurentPolyY K} {o w N : ℤ}

theorem Crossing.back (h : Crossing u v r s o w N) (hl : Witness u v o N F)
    (hw : ∀ p ∈ F.coeff.support, 2*weight r s p ≤ w) :
    ∀ p ∈ F.coeff.support, 2*weight u v p ≤ o := by
  intro p hp
  by_contra! hh
  obtain ⟨q,hq,h₁,h₂⟩ := hl p hp hh
  have hx := mul_le_mul_of_nonneg_left (show (q.2:ℤ) ≤ N-1 by omega) (sub_pos.mpr h.hs).le
  have hy := mul_lt_mul_of_pos_left (show o < 2*weight u v q by omega) h.hr
  have hz := mul_le_mul_of_nonneg_left (hw q hq) h.hu.le
  linarith only [weights r s u v q,h.lower,h.hs,hx,hy,hz]

theorem Crossing.short (h : Crossing u v r s o w N) (hl : Witness u v o N F) :
    Short r s w N F := by
  intro t ht hb hf
  obtain ⟨i,hi,he⟩ := top_point hf
  let p := (i,(face r s t F).natDegree)
  change (p.2:ℤ) < N
  by_contra! hn
  have hh : o < 2*weight u v p := by
    have hx := mul_le_mul_of_nonneg_left hn (sub_pos.mpr h.hs).le
    have hy := mul_lt_mul_of_pos_left ht h.hu
    apply lt_of_mul_lt_mul_left _ h.hr.le
    change weight r s p=t at he
    linarith only [weights r s u v p,h.upper,hx,hy,congrArg (u*·) he]
  obtain ⟨q,hq,h₁,h₂⟩ := hl p hi hh
  have hx := mul_lt_mul_of_pos_left (h₂.trans_le hn) (sub_pos.mpr h.hs)
  change weight r s p=t at he
  have hy := mul_le_mul_of_nonneg_left ((hb q hq).trans_eq he.symm) h.hu.le
  have hz := mul_le_mul_of_nonneg_left h₁ h.hr.le
  linarith only [weights r s u v p,weights r s u v q,hx,hy,hz]

theorem Low.witness (hl : Low m b u v D F) :
    Witness u v (limit m u v D) ((m:ℤ)*b-1) F := by
  intro p hp hh
  obtain ⟨q,hq,h₁,h₂⟩ := hl p hp hh
  exact ⟨q,hq,h₁,by rw [← Nat.cast_mul];omega⟩

theorem Branch.derivative_cross (h : Branch m b u v D I P Q)
    (hr : 0 < r) (hs : u*s < v*r) (he : r*I+s*b=d) :
    Crossing u v r s (limit m u v D) (limit m r s d) ((m:ℤ)*b-1) := by
  have h₀ : u*s < r*v := by rwa [mul_comm r]
  have hx := h.angle he
  have hm := congrArg ((m:ℤ)*·) hx
  have h₁ : 0 ≤ r*max (u+v) 0-u*max (r+s) 0 ∧
      r*max (u+v) 0-u*max (r+s) 0 ≤ r*v-u*s := by
    rw [mul_max_of_nonneg _ _ hr.le,mul_max_of_nonneg _ _ h.hu.le,mul_zero,mul_zero]
    have hh : r*(u+v) = u*(r+s)+(r*v-u*s) := by ring
    omega
  unfold limit
  exact ⟨h.hu,hr,h₀,by linarith only [hm,h₁.2],by linarith only [hm,h₁.1]⟩

theorem Branch.remainder_cross (h : Branch m b u v D I P Q)
    (hr : 0 < r) (hs : u*s < v*r) (he : r*I+s*b=d) :
    Crossing u v r s (2*(m*D)) (2*(m*d)) ((m:ℤ)*b) := by
  have h₀ : u*s < r*v := by rwa [mul_comm r]
  have hm := congrArg ((m:ℤ)*·) (h.angle he)
  exact ⟨h.hu,hr,h₀,by linarith only [hm,h₀],by linarith only [hm]⟩

end
end TruthMines.JacobianConsecutive
