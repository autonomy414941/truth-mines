import TruthMines.FanSubfieldObstruction.GlynnChartMasks
import TruthMines.FanSubfieldObstruction.GlynnPackedField

/-!
# Simultaneous tests of the 210 forbidden forms

One bit per row in a pivot chart records where a specified six-point minor
vanishes. Multiplication of the ten height columns by the interpolation
functional verifies all 729 bits of a row at once.
-/

namespace TruthMines.FanSubfieldObstruction.GlynnChartCover

open Finset GlynnBoundary GlynnPacked

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowCode (p : Fin 3) (dir : Bool) (a : Fin 729) :=
  if dir then direction p a else origin p a

private def column (p : Fin 3) (dir : Bool) (j : Fin 10) : Row 729 :=
  let k := (planeGroup p dir * 10 + j.val)*4
  let v := fun i => BitVec.ofNat 729 (GlynnCoverMasks.heightPlane (k+i))
  ((v 0,v 1),(v 2,v 3))

private def coefficient (s : Fin 210) (i : Fin 10) : F9 :=
  fin9ToF9 (Fin.ofNat 9 (GlynnCoverMasks.coefficient (10*s.val+i.val)))

private theorem coefficient_eq : ∀ s i, coefficient s i = forbiddenForm s (Pi.single i 1) := by
  intro s
  fin_cases s <;> decide +kernel

private def functional (s : Fin 210) : (Fin 10 → F9) →ₗ[F9] F9 where
  toFun := forbiddenForm s
  map_add' a b := by
    simp [forbiddenForm, residualHeight, mul_add, sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [forbiddenForm, residualHeight, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ c, ← mul_sum, mul_sub]

private theorem functional_eq (s : Fin 210) (h : Fin 10 → F9) :
    ∑ j, coefficient s j * h j = forbiddenForm s h := by
  have decomp : (∑ j, h j • (Pi.single j (1 : F9))) = h := by
    funext k
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, mul_ite]
  calc
    _ = ∑ j, functional s (h j • (Pi.single j (1 : F9))) := by
      simp only [LinearMap.map_smul, coefficient_eq, smul_eq_mul]
      exact sum_congr rfl (fun j _ => mul_comm _ _)
    _ = functional s h := by rw [← map_sum, decomp]
    _ = _ := rfl

private theorem column_eq : ∀ p dir j a, read (column p dir j) a = height (rowCode p dir a) j := by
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

private theorem zeros_eq : ∀ p dir s, zeros p dir s = zeroBits (product (coefficient s) (column p dir)) := by
  intro p dir
  fin_cases p <;> cases dir <;> decide +kernel

theorem zeros_iff (p : Fin 3) (dir : Bool) (s : Fin 210) (a : Fin 729) :
    (zeros p dir s).getLsbD a.val = true ↔ forbiddenForm s (height (rowCode p dir a)) = 0 := by
  rw [zeros_eq, zeroBits_iff, read_product]
  simp_rw [column_eq]
  rw [functional_eq]

end TruthMines.FanSubfieldObstruction.GlynnChartCover
