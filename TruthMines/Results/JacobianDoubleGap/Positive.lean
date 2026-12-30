module

public import TruthMines.Results.JacobianDoubleGap.Defects
public import TruthMines.Results.JacobianDoubleGap.Shape
public import TruthMines.Results.JacobianDoubleGap.SecondStop

/-!
# Both estimates at the constant-bracket face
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

variable [CharZero K]

theorem Entry.pole (h : Entry m 1 u v D i P Q)
    (w : Edge r s d 1 m (2*m+1) P Q) (hs : u*s<v*r)
    (he : r*i+s*↑(1:ℕ)=d) (hd : 0<d) (ht : ((m:ℤ)+↑(2*m+1:ℕ))*d=r+s)
    (hf : Fits m u v D I J P Q) :
    AtPole m r s u v d D (u*d) i (3*(m*d-s)) (3*(m*D-v)) (3*(m-1))
      I J P Q (pderivY P^3) (cross P Q) (second P Q) ∧
      Pivot r s u v (m*d-s) (m*D-v) (m-1) (pderivY P) := by
  obtain ⟨_,hr,g⟩ := h.last w hs he hd ht
  have hi : r*i+s=d := by simpa only [Nat.cast_one,mul_one] using he
  have ho : u*i+v=D := by simpa only [Nat.cast_one,mul_one] using h.ht
  have dp : (face r s (m*d) P).natDegree=m := by simpa only [mul_one] using w.v.dp
  have hq : Bound r s (2*(m*d)+d) Q := by
    rw [show 2*((m:ℤ)*d)+d=↑(2*m+1:ℕ)*d by push_cast;ring]
    exact w.v.bq
  have ht' := g.denominator w.v.bp h.hp dp
  have hp := ht'.sharp g.hr.ne'
  have hn : inc (pderivY P^3)*second P Q=inc (cross P Q) := by
    rw [map_pow];exact second_clear hp.ne Q
  refine ⟨⟨g,hi,ho,w.v.bp,h.hp,hq,g.shape hr w.hg hi w.v.bp hq dp w.pair,?_,?_,hn,
    ⟨?_,?_,?_⟩,hf.hi,hf.hj,hf.hg,hf.ha,hf.hiFit⟩,ht'⟩
  · obtain ⟨c,_,hc⟩ := w.pair.unit
    exact ⟨c,hc⟩
  · simpa only [Nat.cast_ofNat] using ht'.pow g.hr g.hs 3
  · exact ⟨1,_,by rw [pow_one];exact hn⟩
  · rw [one_mul];exact small_second hp w.v.bp hq
  rw [one_mul];exact hf.hw.lim

theorem Entry.stop (h : Entry m b u v D i P Q)
    (w : Edge r s d b m (2*m+1) P Q) (hs : u*s<v*r)
    (he : r*i+s*b=d) (hd : 0<d) (ht : ((m:ℤ)+↑(2*m+1:ℕ))*d=r+s)
    (hf : Fits m u v D I J P Q) (hl : BelowBoth m b u v D P Q V H) :
    Close m u v D P Q V H ∧ Bound r s 0 (lower I P V H) ∧
      (Bound u v 0 (lower I P V H) → Bound r s 0 (upper I J P Q H)) := by
  have hb := (h.last w hs he hd ht).1
  subst b
  obtain ⟨g,hT⟩ := h.pole w hs he hd ht hf
  obtain ⟨Z,hz⟩ := g.local_jet
  obtain ⟨h₁,h₂⟩ := g.match_second (H:=H) hz
    (by simpa only [Nat.cast_one,mul_one,remainder₂,cut₂] using hl.second)
  obtain ⟨h₃,h₄⟩ := g.match_first (V:=V) hz hT
    (by simpa only [Nat.cast_one,mul_one] using hl.first) h₁
  refine ⟨⟨h₃,h₂⟩,h₄,?_⟩
  intro hlo
  obtain ⟨hh,⟨c,hc,fc⟩,⟨t,hnt,ft⟩⟩ := g.match_faces hz h₁
  have hδ := small_delta (m:=m) (d:=D) (H:=H) h.first_den h₂
  have hh' : Bound u v D H := by
    have hv := hf.hw.lim.sub (hδ.weaken g.hD.le)
    rw [sub_sub_cancel] at hv
    exact hv.down h.hu.ne'
  obtain ⟨q,hq⟩ := g.jac
  exact second_stop g.toTerminal hf w.v.bp hh hh' hc fc hnt ft hδ
    (low_to_fraction h.first_den h₃ hlo) hq


theorem Entry.stop_second (h : Entry m b u v D i P Q)
    (w : Edge r s d b m (2*m+1) P Q) (hs : u*s<v*r)
    (he : r*i+s*b=d) (hd : 0<d) (ht : ((m:ℤ)+↑(2*m+1:ℕ))*d=r+s)
    (hf : Fits m u v D I J P Q)
    (hl : Witness u v (2*cut₂ m u v D) (3*(m*b-1)) (remainder₂ P Q H)) :
    Bound u v (cut₂ m u v D) (remainder₂ P Q H) := by
  have hb := (h.last w hs he hd ht).1
  subst b
  obtain ⟨g,_⟩ := h.pole w hs he hd ht hf
  obtain ⟨Z,hz⟩ := g.local_jet
  exact (g.match_second (H:=H) hz
    (by simpa only [Nat.cast_one,mul_one,remainder₂,cut₂] using hl)).2

end
end TruthMines.JacobianDoubleGap
