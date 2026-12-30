module

public import TruthMines.Core.RingTheory.LocalHomological.ComplexExact

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
open scoped BigOperators

variable {R : Type u} [CommRing R]

/-- Projection onto a single bidegree of the native tensor totalization. -/
def componentProjection (K L : Cpx R) (i j n : ℤ) (h : i + j = n) :
    (tensor K L).X n ⟶ K.X i ⊗ L.X j :=
  HomologicalComplex.mapBifunctorDesc (fun a b hab =>
    if ha : a = i then
      (K.XIsoOfEq ha).hom ⊗ₘ
        (L.XIsoOfEq (by change a + b = n at hab; omega)).hom
    else 0)

@[reassoc]
theorem inclusion_componentProjection (K L : Cpx R) (i j n : ℤ) (h : i+j=n)
    (a b : ℤ) (hab : a+b=n) :
    inclusion K L a b n hab ≫ componentProjection K L i j n h =
      if ha : a=i then
        (K.XIsoOfEq ha).hom ⊗ₘ (L.XIsoOfEq (by omega)).hom else 0 :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ hab

@[reassoc (attr := simp)]
theorem inclusion_componentProjection_self (K L : Cpx R) (i j n : ℤ) (h : i+j=n) :
    inclusion K L i j n h ≫ componentProjection K L i j n h = 𝟙 _ := by
  rw [inclusion_componentProjection, dite_eq_left rfl]
  simp

@[reassoc]
theorem inclusion_componentProjection_other (K L : Cpx R) (i j n : ℤ) (h : i+j=n)
    (a b : ℤ) (hab : a+b=n) (ha : a≠i) :
    inclusion K L a b n hab ≫ componentProjection K L i j n h = 0 := by
  rw [inclusion_componentProjection, dite_eq_right ha]

/-- A tensor totalization with one finitely supported factor is reconstructed
by its actual bidegree projections and inclusions. -/
theorem component_reconstruction (K L : Cpx R) (s : Finset ℤ)
    (hz : ∀ i, i ∉ s → IsZero (K.X i)) (n : ℤ) :
    (∑ i ∈ s, componentProjection K L i (n-i) n (by omega) ≫
      inclusion K L i (n-i) n (by omega)) = 𝟙 ((tensor K L).X n) := by
  classical
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b hab
  change a+b=n at hab
  rw [Preadditive.comp_sum, Category.comp_id]
  by_cases ha : a ∈ s
  · rw [Finset.sum_eq_single a]
    · have hb : n-a=b := by omega
      subst b
      rw [inclusion_componentProjection_self_assoc]
    · intro i hi hne
      rw [inclusion_componentProjection_other_assoc K L i (n-i) n (by omega)
        a b hab (Ne.symm hne), zero_comp]
    · intro h
      exact (h ha).elim
  · exact (summand_zero_left K L a b (hz a ha)).eq_of_src _ _

/-- A map in the second factor acts componentwise on the bidegree
projection. -/
theorem componentProjection_map (K L L' : Cpx R) (f : L ⟶ L')
    (i j n : ℤ) (h : i+j=n) :
    (map (𝟙 K) f).f n ≫ componentProjection K L' i j n h =
      componentProjection K L i j n h ≫ (K.X i ◁ f.f j) := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b hab
  change a+b=n at hab
  change inclusion K L a b n hab ≫ _ = _
  rw [← componentMap_actual, inclusion_componentMap_assoc,
    HomologicalComplex.id_f, id_tensorHom]
  by_cases ha : a=i
  · subst a
    have hb : b=j := by omega
    subst b
    simp
  · rw [inclusion_componentProjection_other K L' i j n h a b hab ha, comp_zero,
      inclusion_componentProjection_other_assoc K L i j n h a b hab ha, zero_comp]

/-- The total differential has only the two adjacent bidegree
components, with the native cochain totalization sign. -/
theorem componentProjection_d (K L : Cpx R) (i₀ i j₀ j n : ℤ)
    (hi : i₀+1=i) (hj : j₀+1=j) (h : i+j=n+1) :
    (tensor K L).d n (n+1) ≫ componentProjection K L i j (n+1) h =
      componentProjection K L i₀ j n (by omega) ≫ (K.d i₀ i ▷ L.X j) +
      ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (i,j₀) •
        (componentProjection K L i j₀ n (by omega) ≫ (K.X i ◁ L.d j₀ j)) := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b hab
  change a+b=n at hab
  change inclusion K L a b n hab ≫ _ = inclusion K L a b n hab ≫ _
  rw [HomologicalComplex.mapBifunctor.d_eq]
  simp only [Preadditive.comp_add, Preadditive.add_comp,
    HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
  rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel a (a+1) by simp)
      b (n+1) (show a+1+b=n+1 by omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ a (show (ComplexShape.up ℤ).Rel b (b+1) by simp)
      (n+1) (show a+(b+1)=n+1 by omega)]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  have hsign : ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (a,b) = 1 := rfl
  rw [hsign, one_smul]
  by_cases ha : a+1=i
  · have ha₀ : i₀=a := by omega
    have hb : j=b := by omega
    subst i
    subst i₀
    subst j
    subst b
    simp [inclusion_componentProjection_other, inclusion_componentProjection_other_assoc,
      show a ≠ a+1 by omega]
  · by_cases ha' : a=i
    · have hb : j=b+1 := by omega
      have hb₀ : j₀=b := by omega
      subst i
      subst j
      subst j₀
      subst a
      simp [inclusion_componentProjection_other, inclusion_componentProjection_other_assoc,
        show i₀+1+1 ≠ i₀+1 by omega, show i₀+1 ≠ i₀ by omega]
    · simp [inclusion_componentProjection_other, inclusion_componentProjection_other_assoc,
        ha, ha', show a ≠ i₀ by omega]

end TruthMines.Core.RingTheory.LocalHomological.Codepth
