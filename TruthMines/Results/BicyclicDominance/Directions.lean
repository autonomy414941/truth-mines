module

public import TruthMines.Results.BicyclicDominance.Statement
public import TruthMines.Results.BicyclicCoinvariants.Frobenius
public import Mathlib.Tactic.Ring

/-!
# Balanced lifts on the lines of the affine plane
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

abbrev Plane (p : ℕ) := ZMod p × ZMod p
abbrev Dir (p : ℕ) := Option (ZMod p)

def dx : Dir p → ZMod p
  | none => 1
  | some t => t

def dy : Dir p → ZMod p
  | none => 0
  | some _ => 1

def line (l : Dir p) : Plane p →+ ZMod p where
  toFun g := dx l * g.1 + dy l * g.2
  map_zero' := by simp
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add]; ring

def along (l : Dir p) (z : ZMod p) : Plane p := (dy l * z, -dx l * z)

theorem line_x (l : Dir p) : line l (1,0) = dx l := by simp [line]

theorem line_y (l : Dir p) : line l (0,1) = dy l := by simp [line]

theorem same_line (l : Dir p) (g : Plane p) (z : ZMod p) :
    line l (g + along l z) = line l g := by
  rw [map_add]
  simp only [line, along, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  ring

theorem cross_line {l u : Dir p} (h : l ≠ u) (g : Plane p) (F : ZMod p → Vectors p s) :
    ∑ z, F (line l (g + along u z)) = ∑ z, F z := by
  have hne : dx l * dy u - dy l * dx u ≠ 0 := by
    cases l <;> cases u <;> simp_all [dx, dy, sub_ne_zero]
  let e := (Equiv.mulLeft₀ _ hne).trans (Equiv.addLeft (line l g))
  refine (sum_congr rfl (fun z _ ↦ congrArg F (show line l (g + along u z) = e z from ?_))).trans
    (e.sum_comp F)
  change _ = line l g + (dx l * dy u - dy l * dx u) * z
  rw [map_add]
  simp only [line, along, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  ring

/-- Reduction at (p,y). -/
def red : Vectors p s →+ Fiber p s where
  toFun v i := (PadicInt.toZMod.comp PowerSeries.constantCoeff) (v i)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem red_mat (A : Mat p s) (v : Vectors p s) :
    red (A *ᵥ v) = residue A *ᵥ red v :=
  funext fun i ↦ RingHom.map_mulVec (PadicInt.toZMod.comp PowerSeries.constantCoeff) A v i

private theorem sum_field (hp : 3 ≤ p) : ∑ i : ZMod p, i = 0 := by
  have h : ∑ i : ZMod p, -i = ∑ i : ZMod p, i := Equiv.sum_comp (Equiv.neg (ZMod p)) id
  rw [sum_neg_distrib] at h
  have hz : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by simp, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  apply (mul_eq_zero.mp (show (2 : ZMod p) * ∑ i : ZMod p, i = 0 from ?_)).resolve_left hz
  rw [two_mul, ← neg_eq_iff_add_eq_zero]
  exact h

theorem balanced (hp : 3 ≤ p) (w v : Fiber p s) :
    ∃ F : ZMod p → Vectors p s, (∑ z, F z = 0) ∧ ∀ z, red (F z) = w + z • v := by
  let f (z : ZMod p) : Vectors p s := fun i ↦ ((w + z • v) i).val
  have hf (z : ZMod p) : red (f z) = w + z • v := by
    funext i
    change (PadicInt.toZMod.comp PowerSeries.constantCoeff) (↑((w + z • v) i).val : Series p) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  have he : red (∑ z, f z) = 0 := by
    rw [map_sum]
    simp only [hf, sum_add_distrib, sum_const, card_univ, ZMod.card, ← sum_smul,
      sum_field hp, zero_smul, add_zero]
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  refine ⟨fun z ↦ f z - if z = 0 then ∑ i, f i else 0, by simp [sum_sub_distrib], ?_⟩
  intro z
  by_cases hz : z = 0 <;> simp [hz, hf, he]

end TruthMines.Results.BicyclicDominance
