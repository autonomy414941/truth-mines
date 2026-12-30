module

public import TruthMines.Results.JacobianConsecutive.Correct
public import TruthMines.Results.JacobianConsecutive.Eliminate


/-!
# Constructing a local polynomial through the last positive weight
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- Data at a terminal direction and its predecessor. -/
structure Pole (m : ℕ) (r s u v d D L I : ℤ) (a : ℕ → K)
    (P Q : LaurentPolyY K) : Prop extends Window m r s u v d D L where
  hi : r*I+s=d
  hi' : u*I+v=D
  hp : Bound r s (m*d) P
  hp' : Bound u v (m*D) P
  hq : Bound r s ((m+1)*d) Q
  hq' : Bound u v ((m+1)*D) Q
  hf : ((face r s (m*d-s) (pderivY P)).natDegree:ℤ) = m-1
  hu' : Bound u v ((m+1)*(m*D-v)) (num m a P Q)
  hn : a (m+1) ≠ 0
  jac : ∃ c, laurentBracket P Q = C c

/-- An approximation through the first k layers at the pole. -/
structure Jet (m : ℕ) (r s u v d D L k : ℤ) (a : ℕ → K)
    (P Q Z : LaurentPolyY K) : Prop where
  hz : Bound r s d Z
  hz' : Bound u v D Z
  fz : ∃ b, b ≠ 0 ∧ face r s d Z = Polynomial.C b * Polynomial.X
  fa : ∃ t, t ≠ 0 ∧ face r s (m*d) (err m a P Z) = Polynomial.C t
  ha : Above r s u v (m*d-k) L (err m a P Z)
  hs : Bound r s ((m+1)*d-k) (work m a P Q Z)

variable {m : ℕ} {r s u v d D L k : ℤ} {P Q Z : LaurentPolyY K} {a : ℕ → K}
variable {I : ℤ}

theorem Pole.start (h : Pole m r s u v d D L I a P Q)
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (fz : ∃ b, b ≠ 0 ∧ face r s d Z = Polynomial.C b * Polynomial.X)
    (fa : ∃ t, t ≠ 0 ∧ face r s (m*d) (err m a P Z) = Polynomial.C t)
    (hs : Bound r s ((m+1)*d-1) (work m a P Q Z)) :
    Jet m r s u v d D L 1 a P Q Z := by
  refine ⟨hz,hz',fz,fa,?_,hs⟩
  obtain ⟨t,_,ht⟩ := fa
  have ha : Bound r s (m*d) (err m a P Z) :=
    h.hp.sub (val_bound hz h.hd.le _ _)
  have hb : Cap r s (m*d) 0 (err m a P Z) := by
    apply cap_of_face h.hr.ne'
    rw [ht,Polynomial.natDegree_C,Nat.cast_zero]
  intro p hp hh
  have he : weight r s p = m*d := by have := ha _ hp; omega
  have hp' : (p.2:ℤ) = 0 := by have := hb p hp he; omega
  have hx := weights r s u v p
  rw [hp',mul_zero,he,← h.scale] at hx
  apply le_of_mul_le_mul_left _ h.hr
  omega

theorem Pole.step [CharZero K] (h : Pole m r s u v d D L I a P Q)
    (hk : 0 < k) (ht : k < (m+1)*d) (j : Jet m r s u v d D L k a P Q Z) :
    ∃ W, Jet m r s u v d D L (k+1) a P Q W := by
  obtain ⟨b,hb,fz⟩ := j.fz
  obtain ⟨t,hn,fa⟩ := j.fa
  obtain ⟨c,hc⟩ := h.jac
  obtain ⟨J,hj,hj',hjc⟩ := h.toWindow.correct hk h.hi h.hi' h.hp' j.hz j.hz' hb fz h.hn
  have hz := j.hz.add (hj.weaken (by omega : d-k ≤ d))
  have hz' := j.hz'.add hj'
  have fz' : face r s d (Z+J) = Polynomial.C b * Polynomial.X := by
    rw [face_add,hj.face_zero (by omega),add_zero,fz]
  have fa' : face r s (m*d) (err m a P (Z+J)) = Polynomial.C t := by
    rw [err,face_sub,val_top hz h.hd,fz']
    rw [err,face_sub,val_top j.hz h.hd,fz] at fa
    exact fa
  have ba := h.toWindow.shift_band hk h.hp j.hz hj j.ha hjc
  have bs := shift_work hk h.hd h.hp j.hz hj j.hs
  have hs := h.toWindow.drop hk h.hp h.hp' h.hq h.hq' hz hz' ht h.hf h.hu' ba bs
  refine ⟨Z+J,hz,hz',⟨b,hb,fz'⟩,⟨t,hn,fa'⟩,
    h.toWindow.gain hk ht h.hp hz hz' ba hs hc hb hn fz' fa',?_⟩
  exact hs.weaken (by omega)

theorem Pole.finish [CharZero K] (h : Pole m r s u v d D L I a P Q)
    (j : Jet m r s u v d D L 1 a P Q Z) :
    ∃ W, Bound r s d W ∧ Bound u v D W ∧ Bound r s 0 (work m a P Q W) ∧
      Above r s u v (-s) (L+D-v) (defect P Q W) := by
  have steps : ∀ i : ℕ, (i:ℤ)+1 ≤ (m+1)*d →
      ∃ W, Jet m r s u v d D L (i+1) a P Q W := by
    intro i
    induction i with
    | zero => intro _; exact ⟨Z,by simpa using j⟩
    | succ i ih =>
      intro hi
      obtain ⟨W,hw⟩ := ih (by omega)
      rw [Nat.cast_succ]
      exact h.step (by omega) (by omega) hw
  have hpos : 0 < ((m:ℤ)+1)*d := mul_pos (by omega) h.hd
  obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ((m:ℤ)+1)*d-1 by omega)
  have hie : (i:ℤ)+1 = (m+1)*d := by omega
  obtain ⟨W,hw⟩ := steps i hie.le
  have hs := hw.hs
  rw [hie,sub_self] at hs
  refine ⟨W,hw.hz,hw.hz',hs,?_⟩
  rw [defect_eq m a]
  intro p hp hh
  have hnot : p ∉ (pderivY (work m a P Q W)).coeff.support := by
    intro h'
    have := dy_limit hs _ h'
    omega
  have ha : p ∈ (err m a P W * pderivY W).coeff.support := by
    rw [Finsupp.notMem_support_iff] at hnot
    rwa [Finsupp.mem_support_iff,coeff_add,hnot,add_zero,← Finsupp.mem_support_iff] at hp
  obtain ⟨f,hf,g,hg,rfl,-⟩ := exists_add_of_mem_support_mul ha
  rw [weight_add] at hh ⊢
  have b := dy_limit hw.hz g hg
  have c := hw.ha f hf (by linarith)
  have e := dy_limit hw.hz' g hg
  omega

end
end TruthMines.JacobianConsecutive
