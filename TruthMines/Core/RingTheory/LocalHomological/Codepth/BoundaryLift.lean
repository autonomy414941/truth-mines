module

public import TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
public import Mathlib.RingTheory.Flat.CategoryTheory

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape
open TruthMines.Core.RingTheory.LocalHomological

variable {R : Type u} [CommRing R]

/-- A cycle in a degree of a coefficient complex, tensored with a flat
module, lifts through its actual cycle submodule. If the coefficient
map kills the corresponding homology layer, the mapped cycle lifts
through the incoming differential. -/
theorem lift_mapped_boundary (K : Cpx R) (i : ℤ)
    (M N : ModuleCat.{u} R) [Module.Flat R M] [Module.Flat R N] (f : M ⟶ N)
    (hzero : K.homology i ◁ f = 0)
    (x : ↑(K.X i ⊗ M)) (hx : (K.d i (i+1) ▷ M).hom x = 0) :
    ∃ w : ↑(K.X (i-1) ⊗ N),
      (K.d (i-1) i ▷ N).hom w = (K.X i ◁ f).hom x := by
  let S := ShortComplex.mk (K.iCycles i) (K.d i (i+1)) (K.iCycles_d i (i+1))
  have hs : S.Exact := S.exact_of_f_is_kernel (K.cyclesIsKernel i (i+1) (by simp))
  have hs' := Module.Flat.rTensor_shortComplex_exact M S hs
  have he : Function.Exact (K.iCycles i ▷ M).hom (K.d i (i+1) ▷ M).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hs'
  obtain ⟨y, hy⟩ := (he x).mp hx
  let z := (K.cycles i ◁ f).hom y
  have hz : (K.homologyπ i ▷ N).hom z = 0 := by
    change ((K.cycles i ◁ f) ≫ (K.homologyπ i ▷ N)).hom y = 0
    rw [whisker_exchange, hzero, comp_zero]
    rfl
  let T := ShortComplex.mk (K.toCycles (i-1) i) (K.homologyπ i)
    (K.toCycles_comp_homologyπ (i-1) i)
  have ht : T.Exact := T.exact_of_g_is_cokernel (K.homologyIsCokernel (i-1) i (by simp))
  have ht' := Module.Flat.rTensor_shortComplex_exact N T ht
  have he' : Function.Exact (K.toCycles (i-1) i ▷ N).hom (K.homologyπ i ▷ N).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht'
  obtain ⟨w, hw⟩ := (he' z).mp hz
  refine ⟨w, ?_⟩
  calc
    (K.d (i-1) i ▷ N).hom w =
        (K.iCycles i ▷ N).hom ((K.toCycles (i-1) i ▷ N).hom w) := by
      rw [← K.toCycles_i, comp_whiskerRight]
      rfl
    _ = (K.iCycles i ▷ N).hom z := by rw [hw]
    _ = (K.X i ◁ f).hom ((K.iCycles i ▷ M).hom y) := by
      change ((K.cycles i ◁ f) ≫ (K.iCycles i ▷ N)).hom y =
        ((K.iCycles i ▷ M) ≫ (K.X i ◁ f)).hom y
      rw [whisker_exchange]
    _ = (K.X i ◁ f).hom x := by rw [hy]

end TruthMines.Core.RingTheory.LocalHomological.Codepth
