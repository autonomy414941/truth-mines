module

public import TruthMines.Results.JacobianIntermediate.Meet

/-!
# Crossings on routes to poles of Q
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k l : ℕ} {B : ℕ → Polynomial K} {z c : K} {A : ℕ → Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K} {r s D w : ℤ}
variable {j : ℤ} {W' : Place K}

namespace Pole
variable (L : Pole P Q)

/-- Equal total degrees force a crossing on the way to unequal weights. -/
theorem meeting (hf : F≠0) (hg : G≠0) (ht : F.totalDegree=G.totalDegree)
    (hl : L.wt F<L.wt G) :
    ∃ r s w : ℤ, 0<r ∧ r*L.s<L.r*s ∧ s≤r*L.t ∧
      Sharp r s w (L.f F) ∧ Sharp r s w (L.f G) ∧
      (face r s w (L.f G)).rootMultiplicity 0 < (face r s w (L.f F)).rootMultiplicity 0 := by
  have hu := L.upper hf
  rw [ht] at hu
  have hs : L.s<L.r*L.t := by
    apply L.cap.lt_of_ne
    intro he
    unfold Route.wt at hl
    rw [he,wt_sharp (scale_sharp L.pos hu),wt_sharp (scale_sharp L.pos (L.upper hg))] at hl
    exact lt_irrefl _ hl
  exact approach_up L.pos hs hu.ne (L.upper hg).ne hl
    (by rw [wt_sharp (L.upper hg),wt_sharp hu])

theorem different (ht : ¬P.totalDegree ∣ Q.totalDegree) (n : ℕ) :
    vWeight 1 L.t (L.f P^n) ≠ vWeight 1 L.t (L.f Q) := by
  have hp : P≠0 := fun e => L.first.ne ((congrArg L.f e).trans (map_zero _))
  have hq : Q≠0 := fun e => L.nonzero ((congrArg L.f e).trans (map_zero _))
  rw [wt_sharp ((L.upper hp).pow n),wt_sharp (L.upper hq)]
  intro he
  apply ht
  refine ⟨n,Int.ofNat_inj.mp ?_⟩
  rw [Nat.cast_mul]
  exact mul_left_cancel₀ L.scale.ne' (by linarith only [he])

/-- The sign at a place of the transverse line is forced by the last
nonzero indices in the same two leading forms at every crossing. -/
theorem sign [CharZero K] (ht : ¬P.totalDegree ∣ Q.totalDegree)
    (ha : Leading A d m k) (hb : Leading B d n l)
    (he : form P A d F G=Q*form P B d F G)
    (hr : 0<r) (hs : r*L.s<L.r*s) (hs' : s≤r*L.t)
    (hf : Sharp r s w (L.f F)) (hg : Sharp r s w (L.f G))
    (hw : W'.val (face r s w (L.f G)) < W'.val (face r s w (L.f F))) :
    l<k ↔ W'.val Polynomial.X<0 := by
  have hp := sharp_exact hr.ne' s L.first.ne
  obtain ⟨hd,hn,hz⟩ := above_zero L.pos hr hs L.first L.varying hp
  have hq := sharp_exact hr.ne' s L.nonzero
  have hj := higher_pos L.pos hr hs.le (L.sharp (show Q≠0 by
    exact fun e => L.nonzero ((congrArg L.f e).trans (map_zero _)))) L.positive
  obtain ⟨hm,he',e⟩ := equality_at_meet ha hb he L.constants hp hd hq hj hf hg hw
  have heq := hq
  rw [he'] at heq
  obtain ⟨hl,h₀⟩ := late hr hs' L.pair hp heq hd (Nat.sub_pos_of_lt hm) hn
    (L.different ht _)
  rw [← he'] at h₀
  have hh := compare_at_meet ha hb hf.top hg.top hl hz hq.top h₀ hw e
  have hh' : (n:ℤ)-m<0 := sub_neg.mpr (Int.ofNat_lt.mpr hm)
  constructor
  · intro h
    have hv := mul_pos (sub_pos.mpr (Int.ofNat_lt.mpr h)) (sub_pos.mpr hw)
    rw [hh] at hv
    exact neg_of_mul_pos_right hv hh'.le
  intro h
  have hv := mul_pos_of_neg_of_neg hh' h
  rw [← hh] at hv
  exact Int.ofNat_lt.mp (sub_pos.mp (pos_of_mul_pos_left hv (sub_pos.mpr hw).le))

end Pole

/-- No rational coordinate of equal numerator and denominator degrees
can tend to zero and infinity along two poles after degree reduction. -/
theorem no_opposite [CharZero K] [IsAlgClosed K]
    (ht : ¬P.totalDegree ∣ Q.totalDegree) (hf : F≠0) (hg : G≠0)
    (htot : F.totalDegree=G.totalDegree) (hB : form P B d F G≠0)
    (he : form P A d F G=Q*form P B d F G)
    {L M : Pole P Q} (hl : L.wt F<L.wt G) (hm : M.wt G<M.wt F) : False := by
  obtain ⟨m,k,ha⟩ := leading_exists (show form P A d F G≠0 by
    rw [he];exact mul_ne_zero L.lens.q_ne hB)
  obtain ⟨n,l,hb⟩ := leading_exists hB
  obtain ⟨r,s,w,hr,hs,hs',hf',hg',hx⟩ := L.meeting hf hg htot hl
  obtain ⟨U,hu,hu'⟩ := Place.away hg'.top hx
  have hk := mt (L.sign ht ha hb he hr hs hs' hf' hg' hu).mp hu'.not_gt
  obtain ⟨r,s,w,hr,hs,hs',hg',hf',hx⟩ := M.meeting hg hf htot.symm hm
  have h := M.sign (W':=Place.finite 0) ht ha hb he hr hs hs' hf' hg'
    (neg_lt_neg (Int.ofNat_lt.mpr hx))
  rw [Place.at_zero] at h
  exact hk (h.mpr (by decide))

end
end TruthMines.JacobianIntermediate
