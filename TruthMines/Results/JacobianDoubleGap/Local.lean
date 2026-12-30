module

public import TruthMines.Results.JacobianDoubleGap.Correct

/-!
# Constructing the local polynomial through the first interval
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

/-- A local approximation. The bound on the second expression starts
after the first correction. -/
structure LocalJet (m : ℕ) (r s u v d D L a l k : ℤ) (I J : Polynomial K)
    (P Q T F Z : LaurentPolyY K) : Prop where
  hz : Bound r s d Z
  hz' : Bound u v D Z
  fz : ∃ c, c≠0 ∧ face r s d Z=Polynomial.C c*Polynomial.X
  fa : ∃ t, t≠0 ∧ face r s (m*d) (diff I P Z)=Polynomial.C t
  hn : Cap r s (d+a) l (F-Z*T)
  ha : Above r s u v (m*d-k) L (diff I P Z)
  hs : 1<k → Bound r s (2*(m*d)+d-k) (upper I J P Q Z)

variable [CharZero K]

theorem AtPole.step (h : AtPole m r s u v d D L i a b l I J P Q T F x)
    (g : LocalJet m r s u v d D L a l k I J P Q T F Z)
    (hk : 0<k) (hk' : k<m*d+d) :
    ∃ Y, LocalJet m r s u v d D L a l (k+1) I J P Q T F Y := by
  obtain ⟨c,hc,fz⟩ := g.fz
  obtain ⟨t,ht,fa⟩ := g.fa
  obtain ⟨Y,hy,hy',ha⟩ := h.correct g.hz g.hz' hc fz hk g.ha
  have hw := g.hz.add (hy.weaken (by omega : d-k≤d))
  have ho := g.hz'.add hy'
  have fw : face r s d (Z+Y)=Polynomial.C c*Polynomial.X := by
    rw [face_add,hy.face_zero (by omega),add_zero,fz]
  have fw' : face r s (m*d) (diff I P (Z+Y))=Polynomial.C t := by
    rw [diff,face_sub,subAt_val _ h.degree.le,val_top hw h.hd,fw]
    rw [diff,face_sub,subAt_val _ h.degree.le,val_top g.hz h.hd,fz] at fa
    exact fa
  have hn : Cap r s (d+a) l (F-(Z+Y)*T) := by
    apply cap_replace h.hr.ne' g.hn
    rw [show F-(Z+Y)*T=F-Z*T-Y*T by ring,face_sub,(hy.mul h.pt.lim).face_zero (by omega),sub_zero]
  have hs := h.drop hw ho hc fw hn ha hk hk'
  exact ⟨Z+Y,hw,ho,⟨_,hc,fw⟩,⟨_,ht,fw'⟩,hn,
    h.gain hw ho hc fw ht fw' ha hk hk' hs,fun _ => hs.weaken (by omega)⟩

theorem AtPole.local_jet (h : AtPole m r s u v d D L i a b l I J P Q T F x) :
    ∃ Z, LocalJet m r s u v d D L a l (m*d+d) I J P Q T F Z := by
  have steps : ∀ n : ℕ, (n:ℤ)+1≤m*d+d →
      ∃ Z, LocalJet m r s u v d D L a l (n+1) I J P Q T F Z := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero,zero_add]
      obtain ⟨Z,hz,hz',fz,fa,hn⟩ := h.start
      refine ⟨Z,hz,hz',fz,fa,hn,?_,by omega⟩
      obtain ⟨t,_,ft⟩ := fa
      have hb : Bound r s (m*d) (diff I P Z) := h.hp.sub (subAt_bound hz h.hd.le h.degree.le)
      intro p hp hw
      exact h.scalar_inside ft _ hp (by have := hb _ hp;omega)
    | succ n ih =>
      intro hh
      obtain ⟨Z,g⟩ := ih (by omega)
      rw [Nat.cast_succ]
      exact h.step g (by omega) (by omega)
  have hm := h.hm
  have hd := h.hd
  have hmd : 0<(m:ℤ)*d := mul_pos (by omega) hd
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0≤(m:ℤ)*d+d-1 by omega)
  have he : (n:ℤ)+1=m*d+d := by omega
  exact he ▸ steps n he.le

end
end TruthMines.JacobianDoubleGap
