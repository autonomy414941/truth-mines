module

public import TruthMines.Results.JacobianDoubleGap.Strict

/-!
# Transporting an integer cutoff given in thirds across a vertex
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

/-- Raw cutoffs in thirds. The strict inequality on an integer weight t
is equivalent to a strict inequality on 3t before division. -/
structure Third (u v r s o w j : ℤ) : Prop where
  hu : 0<u
  hr : 0<r
  hs : u*s<r*v
  lower : (r*v-u*s)*(3*j-1) ≤ r*o-u*w
  upper : r*o-u*w ≤ (r*v-u*s)*(3*j)

variable {o : ℤ}

theorem Third.back (h : Third u v r s o w j)
    (hl : Witness u v (2*(o/3)) j F) (hw : Bound r s (w/3) F) :
    Bound u v (o/3) F := by
  intro p hp
  by_contra! hh
  obtain ⟨q,hq,h₁,h₂⟩ := hl p hp (by omega)
  have hx := mul_le_mul_of_nonneg_left (show (q.2:ℤ)≤j-1 by omega) (sub_pos.mpr h.hs).le
  have hy := mul_lt_mul_of_pos_left (show o<3*weight u v q by omega) h.hr
  have hz := mul_le_mul_of_nonneg_left (show 3*weight r s q≤w by have := hw q hq;omega) h.hu.le
  linarith only [weights r s u v q,h.lower,h.hs,hx,hy,hz]

theorem Third.short (h : Third u v r s o w j)
    (hl : Witness u v (2*(o/3)) j F) : Short r s (2*(w/3)) j F := by
  intro t ht hb hf
  obtain ⟨i,hi,he⟩ := top_point hf
  let p := (i,(face r s t F).natDegree)
  change (p.2:ℤ)<j
  by_contra! hn
  have hh : o<3*weight u v p := by
    have hx := mul_le_mul_of_nonneg_left hn (sub_pos.mpr h.hs).le
    have hy := mul_lt_mul_of_pos_left (show w<3*t by omega) h.hu
    apply lt_of_mul_lt_mul_left _ h.hr.le
    change weight r s p=t at he
    linarith only [weights r s u v p,h.upper,hx,hy,congrArg (u*·) he]
  obtain ⟨q,hq,h₁,h₂⟩ := hl p hi (by omega)
  have hx := mul_lt_mul_of_pos_left (h₂.trans_le hn) (sub_pos.mpr h.hs)
  change weight r s p=t at he
  have hy := mul_le_mul_of_nonneg_left ((hb q hq).trans_eq he.symm) h.hu.le
  have hz := mul_le_mul_of_nonneg_left h₁ h.hr.le
  linarith only [weights r s u v p,weights r s u v q,hx,hy,hz]

def raw (m : ℕ) (r s d : ℤ) := 3*(3*(m*d-s))-max (r+s) 0

theorem Entry.cross₂ (h : Entry m b u v D i P Q) (hr : 0<r)
    (hs : u*s<v*r) (he : r*i+s*b=d) :
    Third u v r s (raw m u v D) (raw m r s d) (3*(m*b-1)) := by
  have h₀ : u*s < r*v := by rwa [mul_comm r]
  have hm := congrArg ((m:ℤ)*·) (h.angle he)
  have h₁ : 0≤r*max (u+v) 0-u*max (r+s) 0 ∧
      r*max (u+v) 0-u*max (r+s) 0≤r*v-u*s := by
    rw [mul_max_of_nonneg _ _ hr.le,mul_max_of_nonneg _ _ h.hu.le,mul_zero,mul_zero]
    have hh : r*(u+v)=u*(r+s)+(r*v-u*s) := by ring
    omega
  unfold raw
  exact ⟨h.hu,hr,h₀,by linarith only [hm,h₁.2],by linarith only [hm,h₁.1]⟩

theorem Entry.cross₁ (h : Entry m b u v D i P Q) (hr : 0<r)
    (hs : u*s<v*r) (he : r*i+s*b=d) :
    Crossing u v r s (2*(m*D-v)) (2*(m*d-s)) (m*b-1) := by
  have h₀ : u*s < r*v := by rwa [mul_comm r]
  have hm := congrArg ((m:ℤ)*·) (h.angle he)
  exact ⟨h.hu,hr,h₀,by linarith only [hm,h₀],by linarith only [hm]⟩

theorem Entry.cross_fiber (h : Entry m b u v D i P Q) (hr : 0<r)
    (hs : u*s<v*r) (he : r*i+s*b=d) :
    Crossing u v r s (2*(m*D)) (2*(m*d)) (m*b) := by
  have h₀ : u*s < r*v := by rwa [mul_comm r]
  have hm := congrArg ((m:ℤ)*·) (h.angle he)
  exact ⟨h.hu,hr,h₀,by linarith only [hm,h₀],by linarith only [hm]⟩

end
end TruthMines.JacobianDoubleGap
