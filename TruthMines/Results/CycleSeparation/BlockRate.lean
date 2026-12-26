module

public import TruthMines.Results.CycleSeparation.Core
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-coordinate recursion

Write N for the number of ordinary letters. If the varying side has
deficit e and the alphabet of layers has deficit u, in units of boxes
the block loses (N+1)/8 + 12 N e + N² u/4 from the volume bound.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

def blockValue (N e u : ℝ) :=
  ((N+1)^3 - (N+1))/8 - 12*N*e - N^2*u/4

namespace Plan

variable {G I : Type} [AddCommGroup G] [Fintype I] [Fintype G] (a : Plan G I)

theorem block_rate {e u : ℝ}
    (stripe : Full (Option (I × Bool)) (Fintype.card I + 1/2 - e))
    (coreRate : Full a.Labels ((Fintype.card a.Labels : ℝ)/2 - u)) :
    Rate (A := D) (X := Letter G) (fun _ => True) (blockValue (8*Fintype.card G) e u) := by
  have t := plus_rates (R := fun _ => True) (a.border_rate stripe) (a.layers.lift coreRate)
    (fun _ => a.disjoint) (fun _ _ => trivial) (fun _ _ => trivial)
  have size : Fintype.card (Orbits (G × V) 2) = (4 * Fintype.card G)^2 := by
    unfold Orbits
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_prod G V,cardV]
    congr 1
    omega
  have l := congrArg (Nat.cast : ℕ → ℝ) a.label_count
  push_cast at l
  rw [size,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at t
  convert t using 1
  unfold blockValue
  linear_combination -8 * (Fintype.card G : ℝ)^2 * l

theorem single_rate {e u r : ℝ} (one : 1 ≤ r)
    (stripe : Full (Option (I × Bool)) (Fintype.card I + 1/2 - e))
    (coreRate : Full a.Labels ((Fintype.card a.Labels : ℝ)/2 - u))
    (bound : r^3 ≤ blockValue (8 * Fintype.card G) e u) :
    Full (Fin (8 * Fintype.card G + 1)) r := by
  have size : Fintype.card (Letter G) = 8 * Fintype.card G + 1 := by
    unfold Letter
    rw [Fintype.card_option,Fintype.card_prod G V,cardV,mul_comm]
  apply Full.equiv _ (Fintype.equivFinOfCardEq size)
  refine ungroup (A := D) (by simp [D]) one (pair none (some (0,0))) (pair_inj (by simp)) ?_
  rw [Fintype.card_fin]
  exact (a.block_rate stripe coreRate).weaken (pow_nonneg (zero_le_one.trans one) _) bound

end Plan

variable {Copies : Type} [Fintype Copies]

theorem copy_rate (hc : Fintype.card Copies = 1048576) :
    Full (Option (Copies × Bool)) ((Fintype.card Copies : ℝ) + 1/2 - 1/10000) := by
  have size : Fintype.card (Option (Copies × Bool)) = 2097153 := by
    rw [Fintype.card_option, Fintype.card_prod, hc, Fintype.card_bool]
  obtain ⟨r,h,hr⟩ := rate_lower (Fintype.card (Option (Copies × Bool)))
  have g := h.equiv (Fintype.equivFin _).symm
  rw [size] at hr
  rw [hc]
  exact Rate.weaken g (by norm_num) (le_trans (by norm_num) hr)

theorem label_deficit {G : Type} [AddCommGroup G] [Fintype G] (a : Plan G Copies) (hc : Fintype.card Copies = 1048576) :
    Fintype.card a.Labels + 805306375 = 8 * Fintype.card G := by
  have h := a.label_count
  rw [Fintype.card_prod (Fin 96) Copies,Fintype.card_fin,hc] at h
  rw [mul_comm 8]
  exact h

end TruthMines.Results.CycleSeparation
