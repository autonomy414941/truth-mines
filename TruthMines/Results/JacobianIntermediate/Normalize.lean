module

public import TruthMines.Results.JacobianIntermediate.Adjust
public import TruthMines.Results.JacobianIntermediate.Crossing
public import TruthMines.Results.JacobianIntermediate.Presentation
public import TruthMines.Results.JacobianIntermediate.Unbounded

/-!
# Choosing zero and infinity on the intermediate line
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}
variable {x y t u v : Plane K}

variable [CharZero K] [IsAlgClosed K] {L M N : Pole P Q}

private theorem incompatible (ht : ¬P.totalDegree ∣ Q.totalDegree)
    (h : Larger P Q x) (hl : L.order x<0) (hm : 0<M.order x)
    (hh : totalWeight.rat x=0) : False := by
  obtain ⟨F,G,hf,hg,_,he⟩ := fraction h.ne
  obtain ⟨A,B,d,H⟩ := presentation L.lens h hg he
  rw [totalWeight.rat_eq hf hg he] at hh
  rw [L.order_eq hf hg he] at hl
  rw [M.order_eq hf hg he] at hm
  have htot : F.totalDegree=G.totalDegree := Int.ofNat_inj.mp (sub_eq_zero.mp hh)
  exact no_opposite ht hf hg htot H.denominator H.equation
    (L:=L) (M:=M) (sub_neg.mp hl) (sub_pos.mp hm)

private theorem shifted (ht : ¬P.totalDegree ∣ Q.totalDegree)
    (h : Larger P Q x) (hm : 0<M.order x) (hn : N.order (x-1)<0)
    (hh : totalWeight.rat x<0) : False := by
  apply incompatible ht h.shift hn (M:=M)
  · rw [M.subtract_one h.ne hm.ne',max_eq_left hm.le]
    exact hm
  rw [totalWeight.rat_sub_one h.ne hh.ne,max_eq_right hh.le]

/-- A third observed value would yield two opposite directions with
equal total degrees, in one of three fractional linear coordinates. -/
theorem no_third (ht : ¬P.totalDegree ∣ Q.totalDegree)
    (h : Larger P Q x) (hl : L.order x<0) (hm : 0<M.order x)
    (hn : N.order x=0) : False := by
  obtain ⟨y,hy,hy',hw⟩ := N.adjust h hn
  have h' := h.div hy hy'
  have hl' : L.order (x/y)<0 := by rw [L.divide_base h.ne hy hy'];exact hl
  have hm' : 0<M.order (x/y) := by rw [M.divide_base h.ne hy hy'];exact hm
  rcases lt_trichotomy (totalWeight.rat (x/y)) 0 with e|e|e
  · exact shifted ht h' hm' hw e
  · exact incompatible ht h' hl' hm' e
  have hn' : N.order (x/y)=0 := by rw [N.divide_base h.ne hy hy'];exact hn
  apply shifted ht h'.inv (M:=L) (N:=N)
  · rw [L.invert h'.ne]
    exact neg_pos.mpr hl'
  · rw [N.inverse_at_one h' hn']
    exact hw
  rw [totalWeight.rat_inv h'.ne]
  exact neg_neg_of_pos e

/-- Choose the coordinate so that every observed pole of Q is a
strict zero or pole of the coordinate, and at least one is a pole. -/
theorem normalize (hj : IsPlanarKellerPair P Q) (ht : ¬P.totalDegree ∣ Q.totalDegree)
    (h : Larger P Q x) :
    ∃ y, Larger P Q y ∧ (∀ L : Pole P Q, L.order y≠0) ∧ (∃ L : Pole P Q, 0<L.order y) := by
  have hex : ∃ y, Larger P Q y ∧ ∀ L : Pole P Q, L.order y≠0 := by
    by_contra! he
    obtain ⟨L,hl⟩ := he x h
    obtain ⟨a,ha,ha',hta⟩ := L.adjust h hl
    have ht' := (h.div ha ha').shift
    obtain ⟨M,hm⟩ := he _ ht'.inv
    obtain ⟨b,hb,hb',htb⟩ := M.adjust ht'.inv hm
    have hu := ht'.inv.div hb hb'
    obtain ⟨N,hn⟩ := he _ hu.shift
    have hp : 0<L.order ((x/a-1)⁻¹/b) := by
      rw [L.divide_base ht'.inv.ne hb hb',L.invert ht'.ne]
      exact neg_pos.mpr hta
    apply no_third ht hu.shift htb (M:=L) _ hn
    rw [L.subtract_one hu.ne hp.ne',max_eq_left hp.le]
    exact hp
  obtain ⟨y,hy,hh⟩ := hex
  obtain ⟨L⟩ := has_pole hj
  rcases lt_or_gt_of_ne (hh L) with he|he
  · refine ⟨y⁻¹,hy.inv,fun M => ?_,L,?_⟩
    · rw [M.invert hy.ne]
      exact neg_ne_zero.mpr (hh M)
    rw [L.invert hy.ne]
    exact neg_pos.mpr he
  exact ⟨y,hy,hh,L,he⟩

end
end TruthMines.JacobianIntermediate
