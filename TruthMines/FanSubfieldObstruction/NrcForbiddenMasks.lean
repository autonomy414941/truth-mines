import TruthMines.FanSubfieldObstruction.GlynnChartMasks
import TruthMines.FanSubfieldObstruction.GlynnPackedField
import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks
import TruthMines.FanSubfieldObstruction.NrcRationalLines
import TruthMines.FanSubfieldObstruction.NrcCoverData

/-!
# Simultaneous 729-bit zero masks of the 210 forbidden quartic forms

One bit per row in each of the three pivot charts (`pivot ∈ {6, 7, 8}`) records
where the five-point quartic interpolation residual `lineResidual` vanishes on
each of the `210` six-sets away from the lift center.
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset GlynnBoundary GlynnPacked GlynnChartCover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def nrcHeadLabel (s : Fin 210) : Fin 10 := Fin.ofNat 10 (GlynnMinorData.sixHead s.val)
def nrcTailRow (s : Fin 210) : Fin 252 := Fin.ofNat 252 (GlynnMinorData.sixTail s.val)

/-- Normalized six-point minor linear form on rational normal quartic heights. -/
def nrcForbiddenForm (s : Fin 210) (h : Fin 10 → F9) : F9 :=
  lineResidual h (nrcTailRow s) (nrcHeadLabel s)

theorem nrcHead_notMem : ∀ s : Fin 210,
    (nrcHeadLabel s).succ ∉ (row (nrcTailRow s)).val := by
  decide +kernel

def nrcZeros (p : Fin 3) (dir : Bool) (s : Fin 210) : BitVec 729 :=
  BitVec.ofNat 729 (NrcCoverData.zeroPlane (210 * planeGroup p dir + s.val))

private def chartRowCode (p : Fin 3) (dir : Bool) (a : Fin 729) : Nat :=
  if dir then GlynnChartCover.direction p a else GlynnChartCover.origin p a

private def column (p : Fin 3) (dir : Bool) (j : Fin 10) : Row 729 :=
  let k := (planeGroup p dir * 10 + j.val) * 4
  let v := fun i => BitVec.ofNat 729 (GlynnCoverMasks.heightPlane (k + i))
  ((v 0, v 1), (v 2, v 3))

private def coefficient (s : Fin 210) (i : Fin 10) : F9 :=
  fin9ToF9 (Fin.ofNat 9 (NrcCoverData.coefficient (10 * s.val + i.val)))

private theorem coefficient_eq :
    ∀ (s : Fin 210) (i : Fin 10), coefficient s i = nrcForbiddenForm s (Pi.single i 1) := by
  apply GlynnSplitInputs.of_blocks
  intro b
  fin_cases b <;> decide +kernel

private def functional (s : Fin 210) : (Fin 10 → F9) →ₗ[F9] F9 where
  toFun := nrcForbiddenForm s
  map_add' a b := by
    simp [nrcForbiddenForm, lineResidual, mul_add, sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [nrcForbiddenForm, lineResidual, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ c, ← mul_sum, mul_sub]

private theorem functional_eq (s : Fin 210) (h : Fin 10 → F9) :
    ∑ j, coefficient s j * h j = nrcForbiddenForm s h := by
  have decomp : (∑ j : Fin 10, h j • (Pi.single j (1 : F9))) = h := by
    funext k
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, mul_ite]
  calc
    _ = ∑ j, functional s (h j • (Pi.single j (1 : F9))) := by
      simp only [LinearMap.map_smul, coefficient_eq, smul_eq_mul]
      exact sum_congr rfl fun j _ => mul_comm _ _
    _ = functional s h := by rw [← map_sum, decomp]
    _ = _ := rfl

private theorem column_eq : ∀ p dir j a,
    read (column p dir j) a = GlynnChartCover.height (chartRowCode p dir a) j := by
  intro p dir j
  fin_cases p <;> cases dir <;> fin_cases j <;> decide +kernel

private def zeroBits (r : Row 729) : BitVec 729 :=
  ~~~(r.1.1 ||| r.1.2 ||| r.2.1 ||| r.2.2)

private theorem zeroBits_iff (r : Row 729) (i : Fin 729) :
    (zeroBits r).getLsbD i.val = true ↔ read r i = 0 := by
  simp only [zeroBits, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and,
    BitVec.getLsbD_or, GlynnPacked.read, trit]
  cases r.1.1.getLsbD i.val <;> cases r.1.2.getLsbD i.val <;>
    cases r.2.1.getLsbD i.val <;> cases r.2.2.getLsbD i.val <;> decide

private theorem nrcZeros_eq : ∀ p dir s,
    nrcZeros p dir s = zeroBits (product (coefficient s) (column p dir)) := by
  intro p dir
  fin_cases p <;> cases dir <;> decide +kernel

theorem nrcZeros_iff (p : Fin 3) (dir : Bool) (s : Fin 210) (a : Fin 729) :
    (nrcZeros p dir s).getLsbD a.val = true ↔
      nrcForbiddenForm s (GlynnChartCover.height (chartRowCode p dir a)) = 0 := by
  rw [nrcZeros_eq, zeroBits_iff, read_product]
  simp_rw [column_eq]
  rw [functional_eq]

end TruthMines.FanSubfieldObstruction.NrcSecant
