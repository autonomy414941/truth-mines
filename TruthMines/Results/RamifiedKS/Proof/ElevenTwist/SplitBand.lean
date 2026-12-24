module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Laurent

/-!
# Bounded projections onto the two parts of a seam

The matching equation takes its regular part from the outside
coordinates and its polar part from the inside coordinates.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def parts : L ≃L[ℂ] A × A :=
  (ContinuousLinearEquiv.ofBijective addParts
    (LinearMap.ker_eq_bot.mpr addParts_bijective.1)
    (LinearMap.range_eq_top.mpr addParts_bijective.2)).symm

@[simp] theorem parts_add (f : A × A) : parts (addParts f) = f :=
  parts.apply_symm_apply f

@[simp] theorem add_parts (f : L) : addParts (parts f) = f :=
  parts.symm_apply_apply f

def regular : L →L[ℂ] A := (ContinuousLinearMap.fst ℂ A A).comp parts.toContinuousLinearMap
def polar : L →L[ℂ] A := (ContinuousLinearMap.snd ℂ A A).comp parts.toContinuousLinearMap

@[simp] theorem reg_add (x : A × A) : regular (addParts x) = x.1 := congrArg Prod.fst (parts_add x)
@[simp] theorem pol_add (x : A × A) : polar (addParts x) = x.2 := congrArg Prod.snd (parts_add x)

def inc : A →L[ℂ] L := atLeft.codRestrict L.toSubmodule left_mem

theorem inc_eq (f : A) : inc f = addParts (f,0) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro k
  change f.val (left k) = join (f,0) k
  rw [join_val]
  simp

@[simp] theorem reg_inc (f : A) : regular (inc f) = f := by rw [inc_eq,reg_add]
@[simp] theorem pol_inc (f : A) : polar (inc f) = 0 := by rw [inc_eq,pol_add]

def negative : L →L[ℂ] L := ContinuousLinearMap.id ℂ L - inc.comp regular

theorem negative_def (x : L) : negative x = x - inc (regular x) := rfl

theorem negative_add (x : L) : negative x = addParts (0,polar x) := by
  apply parts.injective
  rw [negative_def,map_sub,inc_eq,parts_add,parts_add]
  exact Prod.ext (sub_self _) (sub_zero _)

@[simp] theorem reg_negative (x : L) : regular (negative x) = 0 := by
  rw [negative_add,reg_add]

@[simp] theorem pol_negative (x : L) : polar (negative x) = polar x := by
  rw [negative_add,pol_add]

def positiveCoord : L := ⟨p,p_mem⟩
def negativeCoord : L := ⟨q,q_mem⟩

theorem prod_const : positiveCoord * negativeCoord = algebraMap ℂ L ((1:ℂ)/4) :=
  Subtype.ext (ContinuousMap.ext relation)

theorem inc_Z : inc Z = positiveCoord := rfl
theorem inc_one : inc 1 = 1 := rfl

theorem unique_decomposition (x : L) : x = addParts (regular x, polar x) := (add_parts x).symm

theorem on_band (x : L) (z : Band) :
    x.val z = (regular x).val (left z) + q z * (polar x).val (right z) :=
  (congrArg (fun f : L => f.val z) (unique_decomposition x)).trans
    (join_val (regular x) (polar x) z)

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
