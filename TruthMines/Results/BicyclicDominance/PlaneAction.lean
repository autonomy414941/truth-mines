module

public import TruthMines.Results.BicyclicDominance.Directions
public import TruthMines.Results.BicyclicDominance.Orders

/-!
# Translations and line sums in the first square
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

abbrev FirstSquare (p s : ℕ) [Fact p.Prime] := Columns p s 1 1 2

def shift (s : ℕ) (g : Plane p) : AddMonoid.End (FirstSquare p s) :=
  rotate p s 1 1 2 ^ g.1.val * blocks 1 1 2 ((1 + Y p s)^g.2.val)

private theorem rot_comm (Z : Mat p s) :
    Commute (rotate p s 1 1 2) (blocks 1 1 2 Z) := rfl

private theorem commute_polynomial {R : Type} [Ring R] {d : ℕ} (S X A T : R) (E : Fin d → R)
    (hr : Commute S X) (ha : Commute S A) (ht : Commute S T) (he : ∀ i, Commute S (E i)) :
    Commute S (A * (X-1) - (T + ∑ i, E i * (X-1)^(i.val+2))) := by
  have hx := hr.sub_right (Commute.one_right S)
  exact (ha.mul_right hx).sub_right
    (ht.add_right (Commute.sum_right _ _ _ fun i _ ↦ (he i).mul_right (hx.pow_right _)))

theorem shift_comm {d : ℕ} (A H C : Mat p s) (E : Fin d → Mat p s) (g : Plane p) :
    Commute (shift s g) (operator A H C E 1 1 2) := by
  have hr : Commute (shift s g) (rotate p s 1 1 2) :=
    ((Commute.refl _).pow_left _).mul_left (rot_comm _).symm
  have hc (Z : Mat p s) : Commute (shift s g) (blocks 1 1 2 Z) :=
    ((rot_comm _).pow_left _).mul_left
      ((((Commute.one_left _).add_left
        (show Commute (Y p s) Z from Algebra.commutes _ _)).pow_left _).map _)
  exact commute_polynomial (shift s g) (rotate p s 1 1 2) (blocks 1 1 2 A)
    (blocks 1 1 2 (Y p s * H + (p : Mat p s)*C)) (fun i ↦ blocks 1 1 2 (E i))
    hr (hc _) (hc _) (fun i ↦ hc _)

theorem shift_x (p s : ℕ) [Fact p.Prime] :
    shift s (p := p) (1,0) = rotate p s 1 1 2 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp [shift, ZMod.val_one]

theorem shift_y (p s : ℕ) [Fact p.Prime] :
    shift s (p := p) (0,1) = 1 + blocks 1 1 2 (Y p s) := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp [shift, ZMod.val_one]

def pack : (Plane p → Vectors p s) →+ FirstSquare p s where
  toFun f x := ∑ j : ZMod p, act 1 2 ((1 + Y p s)^j.val)
    (QuotientAddGroup.mk' (shortRelations p s 1 2)
      (f (ZMod.ringEquivCongr (pow_one p) x, -j)))
  map_zero' := by funext x; simp
  map_add' _ _ := by funext x; simp [sum_add_distrib]

theorem pack_mat (Z : Mat p s) (f : Plane p → Vectors p s) :
    blocks 1 1 2 Z (pack f) = pack (fun g ↦ Z *ᵥ f g) := by
  funext x
  rw [blocks_apply]
  simp only [pack, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum]
  refine sum_congr rfl (fun j _ ↦ ?_)
  have h : Commute (1 + Y p s) Z := (Commute.one_left Z).add_left (Algebra.commutes _ _)
  rw [commute_on ((h.pow_left _).symm.map (act 1 2)), act_mk]

private theorem period (x y : ZMod p) :
    act 1 2 ((1 + Y p s)^x.val) * act 1 2 ((1 + Y p s)^y.val) =
      act 1 2 ((1 + Y p s)^(x+y).val) := by
  have h : act 1 2 (omegaAt 1 (Y p s)) = 0 := killed le_sup_left
  rw [omegaAt, pow_one, map_sub, map_pow, map_one, sub_eq_zero] at h
  rw [← map_mul, ← pow_add, ZMod.val_add, map_pow, map_pow]
  generalize x.val + y.val = n
  conv_lhs => arg 2; rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem shift_pack (g : Plane p) (f : Plane p → Vectors p s) :
    shift s g (pack f) = pack (fun x ↦ f (x+g)) := by
  funext x
  rw [shift, end_mul, rotate_power, blocks_apply]
  simp only [pack, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_add, map_natCast,
    ZMod.natCast_zmod_val]
  apply Fintype.sum_equiv (Equiv.addLeft g.2)
  intro j
  rw [← end_mul, period, Equiv.coe_addLeft]
  obtain ⟨a,b⟩ := g
  simp only [Prod.mk_add_mk, neg_add_rev, add_assoc, neg_add_cancel, add_zero]

def scan (l : Dir p) : AddMonoid.End (FirstSquare p s) := ∑ z, shift s (along l z)

theorem scan_comm {d : ℕ} (A H C : Mat p s) (E : Fin d → Mat p s) (l : Dir p) :
    Commute (scan l) (operator A H C E 1 1 2) :=
  by
    show _ * _ = _ * _
    apply AddMonoid.End.ext
    intro x
    rw [end_mul, end_mul, scan, end_sum, end_sum, map_sum]
    exact sum_congr rfl fun z _ ↦ commute_on (shift_comm A H C E _) _

theorem scan_pack (l u : Dir p) (F : ZMod p → Vectors p s) (hz : ∑ z, F z = 0) :
    scan u (pack (F ∘ line l)) = if l = u then pack (p • (F ∘ line l)) else 0 := by
  simp only [scan, end_sum, shift_pack, Function.comp_apply]
  rw [← map_sum]
  split
  · next h =>
    subst u
    congr 1
    funext g
    rw [Finset.sum_apply]
    simp only [same_line, sum_const, card_univ, ZMod.card, Pi.smul_apply, Function.comp_apply]
  · next h =>
    rw [← map_zero pack]
    congr 1
    funext g
    rw [Finset.sum_apply, cross_line h, hz]
    rfl

end TruthMines.Results.BicyclicDominance
