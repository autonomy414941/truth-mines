module

public import TruthMines.Results.VacuumHarmonicContinuation.ClockJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two differentiated curvature actions on a clock jet -/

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

theorem twist_add_left (X Y : Arr 4) (A : Arr r) :
    twist (X+Y) A = twist X A + twist Y A := by
  funext I
  have h (a b : Idx) :
      bend (entries (X+Y)) a b = bend (entries X) a b + bend (entries Y) a b := by
    funext i j
    simp [entries,bend,mul_add]
  simp only [twist,h,slots_first,Pi.add_apply]

theorem twist_add_right (W : Arr 4) (A B : Arr r) :
    twist W (A+B) = twist W A + twist W B := by
  funext I
  simp only [twist,slots_add,Pi.add_apply]

theorem twist_rotate_left (G : Axes) (X : Arr 5) (A : Arr r) (e : Idx) :
    twist (rotateHead G X e) A = fun K => ∑ j, G e j * twist (row X j) A K := by
  funext I
  have h (a b : Idx) : bend (entries (rotateHead G X e)) a b =
      fun i k => ∑ j, G e j * bend (entries (row X j)) a b i k := by
    funext i k
    simp only [bend,entries,rotateHead,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold twist
  rw [h]
  exact slots_first_fin (fun j => bend (entries (row X j)) _ _) _ _ _

theorem twist_rotate_right (G : Axes) (W : Arr 4) (B : Arr (r+1)) (e : Idx) :
    twist W (rotateHead G B e) = fun K => ∑ j, G e j * twist W (row B j) K :=
  funext fun _ => slots_fin _ (row B) (G e) _

def slice (A : Arr (r+2)) (i j : Idx) := row (row A i) j

theorem secondCommute (h : Region g U) (hp : p ∈ U) (n : ℕ) (d e : Idx) :
    curl (slice (T g (n+4) p) d e) =
      twist (slice (field g 2 p) d e) (T g n p) +
      twist (row (field g 1 p) e) (row (T g (n+1) p) d) +
      twist (row (field g 1 p) d) (row (T g (n+1) p) e) +
      twist (field g 0 p) (slice (T g (n+2) p) d e) := by
  have hs := skew_gamma h hp d
  have he := (((stepT h hp (n+3) d).cut e).alt).unique
    ((((stepW h hp 1 d).cut e).act (stepT h hp n d) hs).add
      ((stepW h hp 0 d).act ((stepT h hp (n+1) d).cut e) hs))
    ((h.domain.eventually_mem hp).mono fun _ hq => firstCommute h hq n e)
  rw [curl_add,curl_rotate,twist_add_left,twist_rotate_left,twist_add_right,twist_rotate_right] at he
  funext I
  have he' := congrFun he I
  simp only [firstCommute h hp n,Pi.add_apply,mul_add,Finset.sum_add_distrib] at he'
  simp only [slice,Pi.add_apply]
  linarith only [he']

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
