module

public import TruthMines.Results.JacobianConsecutive.Stop
public import TruthMines.Results.JacobianConsecutive.Last


/-!
# Bounds for all powers at the two kinds of stop
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- Simultaneously propagate the error of H and the errors of division
by P-c for every power of the single chosen polynomial. -/
structure OnBranch (m b : ℕ) (u v D : ℤ) (a : ℕ → K) (P Q H : LaurentPolyY K) : Prop where
  tight : Tight m u v D (defect P Q H)
  powers : ∀ {R J : LaurentPolyY K} {c : K} {i : ℕ},
    work m a P Q H ^ i = (P-C c)*J+R →
    Witness u v (2*(m*D)) ((m:ℤ)*b) R → Bound u v (m*D) R

def FacePowers (m b : ℕ) (r s d : ℤ) (a : ℕ → K) (P Q H : LaurentPolyY K) : Prop :=
  ∀ {R J : LaurentPolyY K} {c : K} {i : ℕ},
    work m a P Q H ^ i = (P-C c)*J+R →
    Short r s (2*(m*d)) ((m:ℤ)*b) R → Bound r s (m*d) R

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

theorem Branch.combine (h : Branch m b u v D I P Q)
    (hr : 0 < r) (hs : u*s < v*r) (he : r*I+s*b=d)
    (ht : Tight m u v D (defect P Q H)) (hf : FacePowers m b r s d a P Q H) :
    OnBranch m b u v D a P Q H := by
  refine ⟨ht,?_⟩
  intro R J c i hq hw p hp
  have x := h.remainder_cross hr hs he
  have hb := hf hq (x.short hw)
  have hl := x.back hw (fun q hq => mul_le_mul_of_nonneg_left (hb q hq) (by decide)) p hp
  omega

private theorem zero_cap (hr : 0 < r) (hu : 0 < u)
    (he : r*I+s*b=d) (ht : u*I+v*b=D) (hd : d ≤ 0) (hD : 0 < D)
    (hp : Bound u v (m*D) P) (hq : Bound r s (m*d) P) :
    Bound b (-I) 0 P := by
  intro p h
  rcases le_total (p.2:ℤ) ((m:ℤ)*b) with hj|hj
  · have hh := mul_le_mul_of_nonpos_left hj hd
    have hx := mul_le_mul_of_nonneg_left (hq p h) (Int.natCast_nonneg b)
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh,hx,weights b (-I) r s p,congrArg (·*(p.2:ℤ)) he]
  have hh := mul_le_mul_of_nonneg_left hj hD.le
  have hx := mul_le_mul_of_nonneg_left (hp p h) (Int.natCast_nonneg b)
  apply le_of_mul_le_mul_left _ hu
  linarith only [hh,hx,weights b (-I) u v p,congrArg (·*(p.2:ℤ)) ht]

theorem Branch.mb (h : Branch m b u v D I P Q) : 0 < m*b :=
  Nat.mul_pos (by have := h.hm;omega) h.pos

variable [CharZero K]

theorem Branch.finite (h : Branch m b u v D I P Q)
    (w : Edge r s d b m (m+1) P Q) (he : r*I+s*b=d) (hd : d ≤ 0)
    (hl : Low m b u v D (defect P Q H)) :
    OnBranch m b u v D a P Q H := by
  have hr : (0:ℤ) < b := by exact_mod_cast h.pos
  have hs : u*(-I) < v*b := by linarith [h.ht,h.hd]
  have hi : (b:ℤ)+ -I ≤ 0 := by
    by_contra! hn
    obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le hn.le
    have hx : d+r*j=(r+s)*b := by linear_combination -he-r*hj
    exact hd.not_gt (w.positive (by omega) h.pos hx).1
  have hp := zero_cap w.hr h.hu he h.ht hd h.hd h.hp w.v.bp
  have hq := zero_cap w.hr h.hu he h.ht hd h.hd
    (show Bound u v (↑(m+1:ℕ)*D) Q by rw [Nat.cast_succ];exact h.hq) w.v.bq
  have h₀ : (b:ℤ)*I+ -I*b=0 := by ring
  have dp : (face b (-I) 0 P).natDegree = m*b := by
    have t := visible_right hr h₀.symm hs (by simpa only [scaled] using h.turn.p.bound)
      (by rw [mul_zero];exact hp) (by rw [mul_zero];exact hq) h.turn.p.tip h.turn.q.tip
    simpa only [mul_zero] using t.dp
  have hc := h.derivative_cross hr hs h₀
  obtain ⟨ht,hw⟩ := at_zero_weight (a:=a) hr hi hp hq dp h.mb (hc.short hl.witness)
  apply h.combine hr hs h₀ (hc.back hl.witness ht)
  intro R J c i hj hshort
  rw [mul_zero] at hshort ⊢
  exact short_power hr le_rfl hp dp h.mb hw hj hshort

theorem Branch.pole (h : Branch m b u v D I P Q)
    (w : Edge r s d b m (m+1) P Q) (hs : u*s < v*r)
    (he : r*I+s*b=d) (hd : 0 < d) (ht : ((m:ℤ)+↑(m+1:ℕ))*d=r+s)
    (ho : Fitted m u v D a P Q) (hl : Low m b u v D (defect P Q H)) :
    OnBranch m b u v D a P Q H := by
  obtain ⟨hx,hw⟩ := h.close w hs he hd ht ho hl
  apply h.combine w.hr hs he hx
  intro R J c i hj hshort
  exact short_power w.hr (mul_nonneg (Int.natCast_nonneg m) hd.le)
    w.v.bp w.v.dp h.mb hw hj hshort

end
end TruthMines.JacobianConsecutive
