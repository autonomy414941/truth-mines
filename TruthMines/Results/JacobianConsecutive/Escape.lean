module

public import TruthMines.Results.JacobianConsecutive.Window


/-!
# The two error terms in the expansion at a local polynomial
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L k M : ℤ} {P Q Z : LaurentPolyY K} {a : ℕ → K}

theorem Band.head {w o N : ℤ} {F : LaurentPolyY K}
    (h : Band r s u v w o k N F) (hk : 0 < k)
    (hr : 0 < r) (hs : u*s < r*v) (he : r*o=u*w) :
    Cap r s w 0 F := by
  intro i hi hw
  rcases h.cut i hi (by omega) with h'|⟨h',_⟩
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
    rw [← weights,hw,mul_zero,← he]
    have := mul_le_mul_of_nonneg_left h' hr.le
    omega
  omega

theorem Window.defect_band (h : Window m r s u v d D L) (hk : 0 < k)
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (ha : Band r s u v (m*d) L k (m-2+M) (err m a P Z))
    (hb : Bound r s ((m+1)*d-k) (work m a P Q Z))
    (hc : Cap r s ((m+1)*d-k-s) M (pderivY (work m a P Q Z))) :
    Band r s u v (m*d+(d-s)) (L+(D-v)) k (m-2+M) (defect P Q Z) := by
  rw [defect_eq m a]
  apply Band.add
  · exact (ha.mul_regular (dy_limit hz) (dy_limit hz') (h.transverse hz')).recast
      rfl le_rfl (by omega)
  have h₀ := h.hm
  refine ⟨(dy_limit hb).weaken (by linarith),?_⟩
  intro i hi hh
  have he : weight r s i = (m+1)*d-k-s :=
    le_antisymm (dy_limit hb i hi) (by linarith)
  have := hc i hi he
  exact .inr ⟨by linarith,by omega⟩

theorem Window.first_error (h : Window m r s u v d D L) (hk : 0 < k)
    (hp : Bound r s (m*d) P) (hp' : Bound u v (m*D) P)
    (ha : Band r s u v (m*d) L k (m-2+M) (err m a P Z))
    (hb : Band r s u v (m*d+(d-s)) (L+(D-v)) k (m-2+M) (defect P Q Z)) :
    Band r s u v ((m+1)*(m*d-s)+(m+1)*d) ((m+1)*(m*D-v)) k
      ((m+1)*(m-1)+M-1) ((pderivY P)^m * err m a P Z * defect P Q Z) := by
  have ca := ha.head hk h.hr h.hs h.scale
  have cb := hb.head hk h.hr h.hs (by linear_combination h.scale + h.slope)
  rw [mul_assoc,mul_comm ((pderivY P)^m)]
  apply ((ha.mul hb ca cb).mul_regular ((dy_limit hp).pow m)
    ((dy_limit hp').pow m) (h.dy_pow hp')).recast
  · ring
  · linarith [h.room,h.hD]
  · linarith

theorem Window.second_error (h : Window m r s u v d D L) (hk : 0 < k)
    (hp : Bound r s (m*d) P) (hp' : Bound u v (m*D) P)
    (hq : Bound r s ((m+1)*d) Q) (hq' : Bound u v ((m+1)*D) Q)
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hb : Band r s u v (m*d+(d-s)) (L+(D-v)) k (m-2+M) (defect P Q Z)) :
    Band r s u v ((m+1)*(m*d-s)+(m+1)*d) ((m+1)*(m*D-v)) k
      ((m+1)*(m-1)+M-1) (rem2 m a (pderivY P) (pderivY Q) Z * (defect P Q Z)^2) := by
  have cb := hb.head hk h.hr h.hs (by linear_combination h.scale + h.slope)
  have bq : Bound r s (m*d-s+d) (pderivY Q) := (dy_limit hq).weaken (by linarith)
  have bq' : Bound u v (m*D-v+D) (pderivY Q) := (dy_limit hq').weaken (by linarith)
  rw [mul_comm (rem2 ..),pow_two]
  apply ((hb.mul hb cb cb).mul_regular (rem2_bound (dy_limit hp) bq hz h.hd.le _ _)
    (rem2_bound (dy_limit hp') bq' hz' h.hD.le _ _) (h.quadratic hp' hq' hz')).recast
  · ring
  · linarith [h.room,h.hD]
  · linarith

end
end TruthMines.JacobianConsecutive
