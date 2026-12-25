/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.RestrictedProduct

/-! # Coordinate masks and convergence in the genuine adelic GL group -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Set Filter Topology
open TruthMines.Core.NumberTheory.Arith
open scoped RestrictedProduct Classical
namespace TruthMines.Core.NumberTheory.Automorphic
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Retain exactly the prescribed coordinates of a restricted adelic
matrix, replacing the remaining coordinates by the identity. -/
def maskPlaces (x : RestrictedAdelicGL n K) (s : Set (Place K)) : RestrictedAdelicGL n K :=
  ⟨fun v => if v ∈ s then x v else 1, by
    filter_upwards [x.property] with v hv
    split <;> first | exact hv | exact (placeGLSubgroup n v).one_mem⟩

@[simp] theorem maskPlaces_apply (x : RestrictedAdelicGL n K) (s : Set (Place K)) (v : Place K) :
    maskPlaces x s v = if v∈s then x v else 1 := rfl

/-- Coordinatewise eventual agreement of masks implies convergence in the
actual restricted-product topology. All masked matrices remain integral
at every place where the original matrix was integral. -/
theorem tendsto_maskPlaces {ι : Type*} {l : Filter ι} (x : RestrictedAdelicGL n K)
    (s : ι→Set (Place K)) (t : Set (Place K))
    (h : ∀ v : Place K, ∀ᶠ i in l, v∈s i ↔ v∈t) :
    Tendsto (fun i=>maskPlaces x (s i)) l (𝓝 (maskPlaces x t)) := by
  classical
  apply (RProd.tendsto_iff (placeGLSubgroup_isOpen n)).mpr
  refine ⟨fun v => ?_, {v | x v ∈ placeGLSubgroup n v}, x.property, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [h v] with i hi
    simp only [maskPlaces_apply,hi]
  · exact .of_forall fun i v hv => by
      rw [maskPlaces_apply]
      split <;> first | exact hv | exact (placeGLSubgroup n v).one_mem


end TruthMines.Core.NumberTheory.Automorphic
end
