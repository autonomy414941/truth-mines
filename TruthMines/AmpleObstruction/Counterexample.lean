module

public import TruthMines.AmpleObstruction.Conflict
public import TruthMines.AmpleObstruction.Transfer
public import TruthMines.AmpleObstruction.Inverse

/-!
# A finite ample class without a representation map

This answers the question of Chalopin, Chepoi, Moran and Warmuth,
*Unlabeled sample compression schemes and corner peelings for ample
and maximum classes*, Section 1.1.3. We use their union non-clash
definition. The conclusion concerns representation maps.
-/

@[expose] public section

namespace TruthMines.AmpleObstruction

open Finset

private theorem inner_nonempty : inner.Nonempty := by
  have hx : word 1 ∈ firstClass := by
    rw [firstClass, mem_encoded]
    decide +kernel
  refine ⟨putRow false (word 1) (fun _ => false), ?_⟩
  apply joint_of_row (a := false) (fun _ => first_live)
  · rwa [read_put]
  · rintro ⟨j, hj⟩
    rw [read_other] at hj
    exact Bool.false_ne_true hj

/-- Some nonempty finite class attains equality in Pajor's inequality
but no bijection with its shattered sets separates every two concepts
on the union of their codes. -/
theorem exists_ample_without_representation :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (C : Finset (Finset X)),
      C.Nonempty ∧ C.card = C.shatterer.card ∧ ¬∃ r, Represents C r := by
  classical
  let I := Option (Alphabet inner)
  let A := fan I outer inner
  have ha : Ample A := fan_ample I outer_ample inner_ample inner_subset
  refine ⟨I × Site, inferInstance, inferInstance, family A, ?_, Ample.card A ha, ?_⟩
  · obtain ⟨z, hz⟩ := inner_nonempty
    have hc : rows (fun _ : I => z) ∈ A :=
      ⟨fun _ => inner_subset hz, fun _ _ hn _ => (hn hz).elim⟩
    exact ⟨supp (rows (fun _ : I => z)), mem_family.mpr (by rw [mask_supp]; exact hc)⟩
  · rintro ⟨r, hr⟩
    obtain ⟨_, ht⟩ := hr.table
    obtain ⟨p, hp⟩ := fan_transfer inner_subset inner_nonempty ht
    exact no_relative p hp

end TruthMines.AmpleObstruction
