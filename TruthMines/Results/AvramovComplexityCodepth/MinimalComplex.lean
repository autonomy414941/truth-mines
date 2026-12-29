module

public import TruthMines.Results.AvramovComplexityCodepth.MaximalTensorMaps
public import TruthMines.Core.RingTheory.LocalHomological.ResidueComparison
public import Mathlib.LinearAlgebra.DirectSum.Basis

@[expose] public noncomputable section

universe u

namespace TruthMines.Results.AvramovComplexityCodepth

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
open TruthMines.Core.CategoryTheory
open scoped TensorProduct Pointwise

variable {R : Type u} [CommRing R] [IsLocalRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- All the differentials of the actual complex have maximal-ideal image. -/
def MinimalComplex (K : Cpx R) : Prop := ∀ i j, MaximalImage (K.d i j)

theorem maximalImage_add {M N : ModuleCat.{u} R} {f g : M ⟶ N}
    (hf : MaximalImage f) (hg : MaximalImage g) : MaximalImage (f+g) := by
  intro x
  exact Submodule.add_mem _ (hf x) (hg x)

theorem maximalImage_sign {M N : ModuleCat.{u} R} {f : M ⟶ N}
    (a : Units ℤ) (hf : MaximalImage f) : MaximalImage (a • f) := by
  intro x
  change (a:ℤ) • f.hom x ∈ _
  rcases Int.units_eq_one_or a with rfl | rfl
  · simpa using hf x
  · simpa using (maximalIdeal R • (⊤ : Submodule R N)).neg_mem (hf x)

theorem maximalImage_of_components (K L : Cpx R) (n : ℤ)
    {M : ModuleCat.{u} R} (f : (tensor K L).X n ⟶ M)
    (hf : ∀ i j (h : i+j=n), MaximalImage (inclusion K L i j n h ≫ f)) :
    MaximalImage f := by
  let S : Submodule R M := maximalIdeal R • ⊤
  let q : (tensor K L).X n ⟶ ModuleCat.of R S :=
    HomologicalComplex.mapBifunctorDesc (fun i j hij =>
      ModuleCat.ofHom ((inclusion K L i j n hij ≫ f).hom.codRestrict S (hf i j hij)))
  have hq : q ≫ ModuleCat.ofHom S.subtype = f := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    change i+j=n at hij
    change (inclusion K L i j n hij ≫ q) ≫ ModuleCat.ofHom S.subtype = _
    dsimp [q]
    rw [HomologicalComplex.ι_mapBifunctorDesc]
    rfl
  intro x
  rw [← hq]
  exact (q.hom x).property

theorem minimalComplex_tensor (K L : Cpx R) (hK : MinimalComplex K)
    (hL : MinimalComplex L) : MinimalComplex (tensor K L) := by
  intro n m
  by_cases h : n+1=m
  · subst m
    apply maximalImage_of_components
    intro i j hij
    rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
    rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (up ℤ).Rel i (i+1) by simp)
      j (n+1) (show i+1+j=n+1 by omega),
      HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ i (show (up ℤ).Rel j (j+1) by simp)
      (n+1) (show i+(j+1)=n+1 by omega)]
    exact maximalImage_add
      (maximalImage_sign _ (maximalImage_comp (maximalImage_whiskerRight _ (hK i (i+1))) _))
      (maximalImage_sign _ (maximalImage_comp (maximalImage_whiskerLeft _ (hL j (j+1))) _))
  · rw [(tensor K L).shape n m (by simpa [ComplexShape.up_Rel])]
    exact maximalImage_zero _ _

theorem minimalComplex_shift (K : Cpx R) (hK : MinimalComplex K) (a : ℤ) :
    MinimalComplex (K⟦a⟧) := by
  intro i j
  rw [CochainComplex.shiftFunctor_obj_d']
  exact maximalImage_sign _ (hK _ _)

theorem minimalComplex_brutalGE (K : Cpx R) (hK : MinimalComplex K) (n : ℤ) :
    MinimalComplex (TruthMines.Core.CategoryTheory.brutalGE K n) := by
  intro i j
  by_cases hi : n ≤ i
  · by_cases hj : n ≤ j
    · rw [brutalGE_d_eq K n i j hi hj]
      exact maximalImage_precomp _ (maximalImage_comp (hK i j) _)
    · rw [(CochainComplex.isZero_of_isStrictlyGE (brutalGE K n) n j (by omega)).eq_of_tgt
        ((brutalGE K n).d i j) 0]
      exact maximalImage_zero _ _
  · rw [(CochainComplex.isZero_of_isStrictlyGE (brutalGE K n) n i (by omega)).eq_of_src
      ((brutalGE K n).d i j) 0]
    exact maximalImage_zero _ _

theorem minimalComplex_brutalLE (K : Cpx R) (hK : MinimalComplex K) (n : ℤ) :
    MinimalComplex (TruthMines.Core.CategoryTheory.brutalLE K n) := by
  intro i j
  by_cases hi : i ≤ n
  · by_cases hj : j ≤ n
    · rw [brutalLE_d_eq K n i j hi hj]
      exact maximalImage_precomp _ (maximalImage_comp (hK i j) _)
    · rw [(CochainComplex.isZero_of_isStrictlyLE (brutalLE K n) n j (by omega)).eq_of_tgt
        ((brutalLE K n).d i j) 0]
      exact maximalImage_zero _ _
  · rw [(CochainComplex.isZero_of_isStrictlyLE (brutalLE K n) n i (by omega)).eq_of_src
      ((brutalLE K n).d i j) 0]
    exact maximalImage_zero _ _

variable [IsNoetherianRing R]

theorem minimalComplex_resolution (X : FiniteMod R) : MinimalComplex X.freeCpx.obj := by
  intro i j
  apply maximalImage_of_residueZero
  change ModuleCat.of R (ResidueField R) ◁ X.freeCpx.obj.d i j = 0
  apply (cancel_mono (β_ (ModuleCat.of R (ResidueField R)) _).hom).1
  rw [BraidedCategory.braiding_naturality_right, zero_comp]
  have h : X.freeCpx.obj.d i j ▷ ModuleCat.of R (ResidueField R) = 0 := by
    apply extend_whiskerRight_zero
    intro a b
    apply whiskerRight_zero_of_left
    exact X.residueComplex_d_zero a b
  rw [h, comp_zero]

theorem free_of_zero (M : ModuleCat.{u} R) (h : IsZero M) : Module.Free R M := by
  letI := ModuleCat.subsingleton_of_isZero h
  infer_instance

theorem freeComplex_term (K : FiniteFreeComplex R) (i : ℤ) : Module.Free R (K.obj.X i) := by
  by_cases h : 0 < i
  · exact free_of_zero _ (K.zero i h)
  · have he : -(((-i).toNat:ℕ):ℤ)=i := by omega
    rw [← he]
    exact Module.Free.of_equiv (K.termIso (-i).toNat).toLinearEquiv.symm

theorem free_tensor (K L : Cpx R) (hK : ∀ i, Module.Free R (K.X i))
    (hL : ∀ i, Module.Free R (L.X i)) (n : ℤ) :
    Module.Free R ((tensor K L).X n) := by
  let I := {p : ℤ × ℤ // p.1+p.2=n}
  let Z : I → ModuleCat.{u} R := fun p => K.X p.1.1 ⊗ L.X p.1.2
  letI (p : I) : Module.Free R (Z p) := by
    letI := hK p.1.1
    letI := hL p.1.2
    change Module.Free R ((K.X p.1.1) ⊗[R] (L.X p.1.2))
    infer_instance
  change Module.Free R (∐ Z : ModuleCat R)
  exact Module.Free.of_equiv (ModuleCat.coprodIsoDirectSum Z).toLinearEquiv.symm

end TruthMines.Results.AvramovComplexityCodepth
