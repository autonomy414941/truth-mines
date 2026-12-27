module

public import TruthMines.Results.VacuumCumulativeContinuation.Rotations
public import TruthMines.Results.VacuumCumulativeContinuation.Commutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First curvature derivative and the signed cubic -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.Results.VacuumCumulativeContinuation.Polar

def tidal (E B : STF) (a b : Idx) : Pair :=
  let W := expand (pair E B)
  readPair (replace (bend W a b) W)

/-- The divergence at fixed frame, before varying the derivative slots.
The signed cubic correction leaves precisely two magnetic factors. -/
theorem principal (E B : STF) (V : Idx → Pair) (H : Idx → Idx → Pair)
    (hv : source V = 0) (hh : ∀ a, source (H a) = 0)
    (hc : ∀ a b, H a b = H b a + tidal E B a b)
    (D F : STF) (ht : V 0 = blocks D F) :
    (∑ a, ∑ d, work (V d) (H a d) a) +
      2*changeCubic (blocks E B) (V 0) = 12 * cycle D.val B.val B.val := by
  have h (d : Idx) : ∑ a, work (V d) (H a d) a =
      pairDot (V d) (drive (square (blocks E B)) d) := by
    trans ∑ a, (work (V d) (H d a) a + work (V d) (tidal E B a d) a)
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hc a d,work_add]
    rw [Finset.sum_add_distrib,work_source,hh,work_source (V d) (fun a => tidal E B a d)]
    have eq : source (fun a => tidal E B a d) = drive (square (blocks E B)) d :=
      commutator_source E B d
    have z : pairDot (V d) 0 = 0 := by simp [pairDot,inn]
    rw [eq,z,zero_add]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [drive_sum _ _ hv,ht,corrected_drive]
  simp only [blocks]
  ring

def coordWork (X D : Pair) (C : Axes) (a : Idx) :=
  work X D a + ∑ b, C b a * flow X b

/-- Rotation terms cancel without a bound on the spatial connection. -/
theorem cancel_rot (E B : STF) (v u : Triple) (Y : Pair) (a : Idx) :
    let X := blocks E B
    coordWork X (Y + act v u X) (generator v u) a =
      work X Y a + coordWork X (tilt u X) (generator 0 u) a := by
  intro X
  unfold coordWork
  rw [split_act,work_add,work_add,split_gen v u]
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  linarith only [show work X (rot v X) a + ∑ b, generator v 0 b a * flow X b = 0
    from work_rot E B v a]

theorem mix_split (V : Idx → Pair) (v u : Triple) (i : Idx) :
    mix (generator v u) V i =
    mix (generator v 0) V i + mix (generator 0 u) V i := by
  unfold mix
  rw [split_gen v u]
  simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

end TruthMines.Results.VacuumCumulativeContinuation
