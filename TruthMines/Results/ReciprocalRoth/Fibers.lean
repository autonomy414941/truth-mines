module

public import TruthMines.Results.ReciprocalRoth.Projective
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Multiplicity of the projective normal form

The numerator determines L up to sign. With L fixed, the differences
x−y and y−z have prescribed sum and product.
-/

@[expose] public section

namespace TruthMines.Results.ReciprocalRoth

open Finset

variable {F : Type*} [Field F]

def lhsGap (p : F × F × F) := p.1 - p.2.1
def rhsGap (p : F × F × F) := p.2.1 - p.2.2
def entry (c : F) (p : F × F × F) := lower c p.1 p.2.1 p.2.2
def encode (c : F) (p : F × F × F) := params c p.1 p.2.1 p.2.2

def Regular (c : F) (p : F × F × F) : Prop :=
  p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ entry c p ≠ 0

private theorem product_eq {c l : F} {p : F × F × F} (h : entry c p = l) :
    lhsGap p * rhsGap p = l - c := by
  subst l
  simp [entry, lower, lhsGap, rhsGap]

private theorem sum_eq {c l : F} {p m : F × F × F} (hp : Regular c p)
    (h : entry c p = l) (he : encode c p = m) :
    lhsGap p + rhsGap p = (m.2.1 - m.1) * l / (l - c) := by
  have hn : l - c ≠ 0 := by
    rw [← product_eq h]
    exact mul_ne_zero (sub_ne_zero.mpr hp.1) (sub_ne_zero.mpr hp.2.1)
  have hl : lower c p.1 p.2.1 p.2.2 = l := h
  have hl' : l ≠ 0 := h ▸ hp.2.2
  subst m
  rw [eq_div_iff hn]
  simp only [lhsGap, rhsGap, encode, params, hl]
  field_simp
  ring

private theorem at_fixed_entry [DecidableEq F] (s : Finset (F × F × F)) (c l : F)
    (m : F × F × F) (hs : ∀ p ∈ s, Regular c p ∧ encode c p = m ∧ entry c p = l) :
    s.card ≤ 2 := by
  obtain h | ⟨p, hp⟩ := s.eq_empty_or_nonempty
  · simp [h]
  have sums (u) (hu : u ∈ s) :=
    sum_eq (hs u hu).1 (hs u hu).2.2 (hs u hu).2.1
  have prods (u) (hu : u ∈ s) := product_eq (hs u hu).2.2
  refine le_trans (card_le_card_of_injOn (t := {lhsGap p, rhsGap p}) lhsGap ?_ ?_) card_le_two
  · intro u hu
    have hs' := (sums u hu).trans (sums p hp).symm
    have hp' := (prods u hu).trans (prods p hp).symm
    have e : (lhsGap u - lhsGap p) * (lhsGap u - rhsGap p) = 0 := by
      linear_combination lhsGap u * hs' - hp'
    simpa [sub_eq_zero] using mul_eq_zero.mp e
  · intro u hu v hv e
    have eb : rhsGap u = rhsGap v := by
      have hh := (sums u hu).trans (sums v hv).symm
      rw [e] at hh
      exact add_left_cancel hh
    have et := congrArg (fun w : F × F × F => w.2.1)
      ((hs u hu).2.1.trans (hs v hv).2.1.symm)
    change u.1 - c * rhsGap u / entry c u = v.1 - c * rhsGap v / entry c v at et
    rw [eb, (hs u hu).2.2, (hs v hv).2.2] at et
    have ex := sub_left_inj.mp et
    unfold lhsGap at e
    rw [ex] at e
    have ey := sub_right_inj.mp e
    unfold rhsGap at eb
    rw [ey] at eb
    exact Prod.ext ex (Prod.ext ey (sub_right_inj.mp eb))

theorem fiber_bound [DecidableEq F] (s : Finset (F × F × F)) {c : F} (hc : c ≠ 0)
    (m : F × F × F) (hs : ∀ p ∈ s, Regular c p ∧ encode c p = m) :
    s.card ≤ 4 := by
  obtain h | ⟨p, hp⟩ := s.eq_empty_or_nonempty
  · simp [h]
  let r := entry c p
  have hmap : Set.MapsTo (entry c) (↑s) (↑({r, -r} : Finset F)) := by
    intro u hu
    have eq := congrArg (fun w : F × F × F => w.2.2) ((hs p hp).2.trans (hs u hu).2.symm)
    change c ^ 3 / r ^ 2 = c ^ 3 / entry c u ^ 2 at eq
    have hr : r ≠ 0 := (hs p hp).1.2.2
    have e := (div_eq_div_iff (pow_ne_zero 2 hr) (pow_ne_zero 2 (hs u hu).1.2.2)).mp eq
    have e' := mul_left_cancel₀ (pow_ne_zero 3 hc) e
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp e'
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _l ∈ ({r, -r} : Finset F), 2 := by
      refine sum_le_sum fun l _ => at_fixed_entry _ c l m ?_
      intro u hu
      obtain ⟨hus, hel⟩ := mem_filter.mp hu
      exact ⟨(hs u hus).1, (hs u hus).2, hel⟩
    _ ≤ 4 := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right 2 card_le_two

end TruthMines.Results.ReciprocalRoth
