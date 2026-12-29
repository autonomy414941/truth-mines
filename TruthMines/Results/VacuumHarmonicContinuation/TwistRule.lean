module

public import TruthMines.Results.VacuumHarmonicContinuation.SlotLie
public import TruthMines.Results.VacuumCumulativeContinuation.ChartPrincipal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Lorentz covariance of the Ricci commutator -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

def twist (W : Arr 4) (A : Arr r) : Arr (r+2) := fun I =>
  slots (bend (entries W) (I 0) (I 1)) A (Fin.tail (Fin.tail I))

theorem twist_head (W : Arr 4) (A : Arr r) (i j : Idx) (I : Fin r → Idx) :
    twist W A (Fin.cons i (Fin.cons j I)) = slots (bend (entries W) i j) A I := by
  simp only [twist,show (1:Fin (r+2)) = (0:Fin (r+1)).succ from rfl,
    Fin.cons_zero,Fin.cons_succ,Fin.tail_cons]

theorem bend_frame (G : Axes) (hs : skew G) (W : Arr 4) (a b i j : Idx) :
    bend (entries (slots G W)) a b i j =
      bracket G (bend (entries W) a b) i j +
      (∑ k, G a k * bend (entries W) k b i j) +
      (∑ k, G b k * bend (entries W) a k i j) := by
  rw [slots_entries]
  unfold bracket bend replace
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination - entries W k i a b * hs j k

theorem slots_first (B C : Axes) (A : Arr r) (I : Fin r → Idx) :
    slots (B+C) A I = slots B A I + slots C A I := by
  simp only [slots,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem slots_first_fin (B : Idx → Axes) (u : Idx → ℝ)
    (A : Arr r) (I : Fin r → Idx) :
    slots (fun i j => ∑ k, u k * B k i j) A I = ∑ k, u k * slots (B k) A I := by
  unfold slots
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (f := fun k a =>
    ∑ j, u k * (B k (I a) j * A (Function.update I a j)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem twist_natural {G : Axes} (hs : skew G) (W : Arr 4) (A : Arr r)
    (M : Fin (r+2) → Idx) :
    twist (slots G W) A M + twist W (slots G A) M = slots G (twist W A) M := by
  suffices ∀ (i j : Idx) (I : Fin r → Idx),
      twist (slots G W) A (Fin.cons i (Fin.cons j I)) +
          twist W (slots G A) (Fin.cons i (Fin.cons j I)) =
        slots G (twist W A) (Fin.cons i (Fin.cons j I)) by
    simpa only [Fin.cons_self_tail] using this (M 0) (Fin.tail M 0) (Fin.tail (Fin.tail M))
  intro i j I
  let B := bend (entries W)
  have he : bend (entries (slots G W)) i j =
      bracket G (B i j) + (fun x y => ∑ k, G i k * B k j x y) +
      (fun x y => ∑ k, G j k * B i k x y) :=
    funext fun x => funext fun y => bend_frame G hs W i j x y
  have ha (k : Idx) : row (row (twist W A) i) k = slots (B i k) A :=
    funext (twist_head W A i k)
  rw [twist_head,twist_head,he,slots_first,slots_first,slots_first_fin (fun k => B k j),
    slots_first_fin (B i),slots_cons,slots_cons,ha]
  simp only [row,twist_head]
  unfold B
  rw [← slots_bracket]
  ring

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
