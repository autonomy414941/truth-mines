module

public import TruthMines.Results.JacobianDoubleGap.Comparison

/-!
# Advancing both bounds by a transverse correction
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}
variable {t z i j l n e f : ℤ} {T Y U V : LaurentPolyY K} {x y : RatY K}

theorem AtPole.upper_lim (h : AtPole m r s u v d D L i a b l I J P Q T F x) (hz : Bound r s d Z) :
    Bound r s (2*(m*d)+d) (upper I J P Q Z) := by
  apply Bound.sub
  · apply Bound.add
    · exact (times_bound h.hq 2).sub (((h.hp.pow 2).mul hz).weaken (by norm_num))
    rw [mul_assoc]
    exact (times_bound (h.hp.mul (subAt_bound hz h.hd.le h.hi.le)) 2).weaken
      (by push_cast;linarith)
  exact (subAt_bound hz h.hd.le h.hj).weaken (by push_cast;linarith)

variable [CharZero K]

theorem AtPole.drop (h : AtPole m r s u v d D L i a b l I J P Q T F x) {c : K}
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hc : c≠0) (fz : face r s d Z=Polynomial.C c * Polynomial.X)
    (hn : Cap r s (d+a) l (F-Z*T))
    (ha : Band r s u v (m*d) L k (m-2) (diff I P Z))
    (hk : 0<k) (hk' : k<m*d+d) :
    Bound r s (2*(m*d)+d-k-1) (upper I J P Q Z) := by
  have hl := h.comparison hz hz' hc fz hn ha hk hk'
  have hm : 0≤(m:ℤ)*d := mul_nonneg (by positivity) h.hd.le
  have ht := hl.eliminate h.hr h.hu h.hs (by omega)
    (by have := h.pos;have := h.room;omega) (by omega)
    (times_bound (h.upper_lim hz) 2) (h.fit.times 2)
  apply Small.down _ h.hr.ne'
  apply Small.unscale h.hr.ne' 2
  simpa only [map_mul,map_ofNat] using small_inc ht

theorem AtPole.gain (h : AtPole m r s u v d D L i a b l I J P Q T F x) {c t : K}
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hc : c≠0) (fz : face r s d Z=Polynomial.C c * Polynomial.X)
    (ht : t≠0) (fa : face r s (m*d) (diff I P Z)=Polynomial.C t)
    (ha : Band r s u v (m*d) L k (m-2) (diff I P Z))
    (hk : 0<k) (hk' : k<m*d+d)
    (hs : Bound r s (2*(m*d)+d-k-1) (upper I J P Q Z)) :
    Above r s u v (m*d-(k+1)) L (diff I P Z) := by
  obtain ⟨Y,R,eq,hy,hy',hr⟩ := ha.split
  have hm := h.hm
  have hd := h.hd
  have hmd := mul_le_mul_of_nonneg_right (show (3:ℤ)≤m by omega) hd.le
  have cap : Cap r s (m*d-k) (m-2) R := by
    intro p hp hw
    by_cases ho : weight u v p ≤ L
    · have hb : Bound u v ((m*D-D)/2) (monom p.1 p.2 (1:K)) :=
        (bound_monom _ _ _ _ _).weaken (ho.trans (by have := h.room;have := h.pos;omega))
      apply h.capA hb (by omega) p _ hw
      simp [Finsupp.mem_support_iff,coeff_monom]
    have hn : Y.coeff p=0 := by
      by_contra hb
      exact ho (hy' _ (Finsupp.mem_support_iff.mpr hb))
    have hh : p ∈ (diff I P Z).coeff.support := by
      rw [Finsupp.mem_support_iff,eq,coeff_add,hn,zero_add];exact Finsupp.mem_support_iff.mp hp
    exact ((ha.cut p hh hw.ge).resolve_left ho).2
  have hg := subAt_bound hz h.hd.le h.hg
  have hx : ((↑(m-2:ℕ)):ℤ)*d<m*d+(m*d-k) := by
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat];linarith
  obtain ⟨h₁,h₂⟩ := vary (E:=energy I J P Z) rfl eq ha.bound fa hy hr (by omega) hg hx
  have he : Bound u v 0 (3*laurentBracket P (upper I J P Q Z) +
      laurentBracket (energy I J P Z-Y^3) Z) := by
    obtain ⟨q,hq⟩ := h.jac
    rw [laurentBracket_sub_left,← add_sub_assoc,← energy_bracket,hq]
    exact (times_bound (bound_C _ _ _) 6).sub
      (((hy'.pow 3).bracket hz').weaken (by norm_num;have := h.incoming;omega))
  have hg' := (times_bound (h.hp.bracket hs) 3).weaken
    (show _ ≤ 2*(m*d)+(m*d-k)+d-(r+s)-1 by omega)
  have hl := clean_flux h.toTerminal hz hc fz (by omega) h₁ (cap_transfer h.hr.ne' cap h₂) hg' he
  have hi := Inside.pull h.toTerminal hl (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)) h₂
    (o:=L) (by linarith [h.scale])
  intro p hp hw
  by_contra! hn
  have hy0 : Y.coeff p = 0 := by
    by_contra hb
    exact hn.not_ge (hy' _ (Finsupp.mem_support_iff.mpr hb))
  rw [Finsupp.mem_support_iff,eq,coeff_add,hy0,zero_add] at hp
  have hh := Finsupp.mem_support_iff.mpr hp
  have := hr _ hh
  exact hn.not_ge (hi _ hh (by omega))

end
end TruthMines.JacobianDoubleGap
