module

public import TruthMines.Results.ZetaMultiplicity.StronglyReal
public import TruthMines.Results.ZetaMultiplicity.ProjectiveFrobenius

/-! # The Frobenius pair in the even special linear group -/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

theorem FrobeniusPair.of_map {G Γ : Type} [Group G] [Group Γ] {C U : Subgroup G}
    {f : G →* Γ} (h : FrobeniusPair (C.map f) (U.map f)) (hi : Function.Injective f) :
    FrobeniusPair C U := by
  constructor
  · intro c hc
    apply Subgroup.mem_normalizer_iff.mpr
    intro u
    rw [← Subgroup.mem_map_iff_mem hi, ← Subgroup.mem_map_iff_mem hi (x := c*u*c⁻¹),
      map_mul, map_mul, map_inv]
    exact Subgroup.mem_normalizer_iff.mp
      (h.normalizes ((Subgroup.mem_map_iff_mem hi).mpr hc)) _
  · intro c u hc hn hu he
    apply hi
    rw [map_one]
    exact h.free ((Subgroup.mem_map_iff_mem hi).mpr hc)
      (fun he => hn (hi (he.trans (map_one f).symm))) ((Subgroup.mem_map_iff_mem hi).mpr hu)
      (by rw [← map_mul, ← map_mul, he])

namespace Split

variable {F : Type} [Field F] [CharP F 2]

theorem frobenius : FrobeniusPair (torus F) (Odd.translations F) :=
  (Odd.affine_pair (le_refl (Odd.T F))).of_map Odd.proj_injective

end Split

end TruthMines.ZetaMultiplicity
