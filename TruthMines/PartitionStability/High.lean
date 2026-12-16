import TruthMines.CubicStrength.Extension
import TruthMines.PartitionStability.Multiplication

/-! Split each basis element into a high part and a linear combination
of at most codim U fixed elements. Triple products of high parts vanish. -/

open Finset Module TruthMines.InseparableSlice TruthMines.CubicStrength

namespace TruthMines.PartitionStability

noncomputable section

variable {ι K A : Type} [Fintype ι] [Field K] [CommRing A] [Algebra K A]

theorem high_parts (b : ι → A) (U : Submodule K (ι → K))
    (hu : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, assemble K b x * assemble K b y * assemble K b z = 0) :
    ∃ (h : ι → A) (v : Fin (codim U) → A) (c : ι → Fin (codim U) → K),
      (∀ j, b j = h j + ∑ k, c j k • v k) ∧ ∀ i j k, h i * h j * h k = 0 := by
  let V := (ι → K) ⧸ U
  have he : codim U = finrank K V := by
    have := U.finrank_quotient_add_finrank
    rw [finrank_pi] at this
    unfold codim V
    omega
  rw [he]
  let e := (finBasis K V).equivFun
  let f := e.toLinearMap.comp U.mkQ
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp U.mkQ_surjective))
  let p := Pi.basisFun K ι
  let z (j : ι) := p j - s (f (p j))
  have hz (j : ι) : z j ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ _ = 0
    apply e.injective
    rw [map_zero,show z j = _ from rfl,map_sub,map_sub,sub_eq_zero]
    exact (LinearMap.congr_fun hs (f (p j))).symm
  let B := Pi.basisFun K (Fin (finrank K V))
  refine ⟨fun j => assemble K b (z j),fun k => assemble K b (s (B k)),fun j => f (p j),?_,
    fun i j k => hu _ (hz i) _ (hz j) _ (hz k)⟩
  intro j
  have hh : ∑ k, f (p j) k • B k = f (p j) := by
    simpa only [B,Pi.basisFun_equivFun,LinearEquiv.refl_symm,LinearEquiv.refl_apply] using
      (B.equivFun_symm_apply (f (p j))).symm
  have hb : assemble K b (p j) = b j := by
    classical
    simp [assemble,p,Pi.basisFun_apply,Pi.single_apply,ite_smul]
  have hv := congrArg (fun x => assemble K b (s x)) hh
  simp only [map_sum,map_smul] at hv
  simp only [z,map_sub,hb,hv,sub_add_cancel]

end
end TruthMines.PartitionStability
