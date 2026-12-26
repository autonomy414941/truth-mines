/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.Algebra.Homology.ConcreteCategory

/-! Comparison of the cohomology of the genuine Hom complex of a
projective resolution with derived-category Ext. In positive
degrees the canonical class of a cocycle is the native
`ProjectiveResolution.extMk`; all maps and boundaries are the
actual differentials of the Hom complex. -/

@[expose] public noncomputable section

open CategoryTheory Abelian Limits HomologicalComplex

namespace TruthMines.Core.CategoryTheory.ProjectiveExtComparison

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]
  [Linear ℤ C] [EnoughProjectives C] {X : C} (P : ProjectiveResolution X) (Y : C)

set_option backward.isDefEq.respectTransparency false

abbrev projectiveHomComplex : CochainComplex (ModuleCat ℤ) ℕ :=
  P.complex.linearYonedaObj ℤ Y

/-- The genuine morphism represented by an element of the Hom-complex
cycle object. -/
abbrev projectiveCycle (n : ℕ) (z : (projectiveHomComplex P Y).cycles n) :
    P.complex.X n ⟶ Y := (projectiveHomComplex P Y).iCycles n z

omit [HasExt C] [EnoughProjectives C] in
theorem projectiveCycle_zero (n : ℕ) (z : (projectiveHomComplex P Y).cycles n) :
    P.complex.d (n+1) n ≫ projectiveCycle P Y n z = 0 := by
  have h := ConcreteCategory.congr_hom ((projectiveHomComplex P Y).iCycles_d n (n+1)) z
  exact h

omit [Linear ℤ C] [EnoughProjectives C] in
theorem projectiveExtMk_congr {n : ℕ} {f g : P.complex.X n ⟶ Y}
    (h : f = g) (hf : P.complex.d (n+1) n ≫ f = 0)
    (hg : P.complex.d (n+1) n ≫ g = 0) :
    P.extMk f (n+1) rfl hf = P.extMk g (n+1) rfl hg := by
  subst g
  rfl

/-- The additive map to native Ext on actual cycles. -/
def projectiveCycleToExtAdd (n : ℕ) :
    (projectiveHomComplex P Y).cycles n →+ Abelian.Ext X Y n where
  toFun := fun z => P.extMk (projectiveCycle P Y n z) (n+1) rfl
    (projectiveCycle_zero P Y n z)
  map_zero' := by
    exact (projectiveExtMk_congr P Y (map_zero ((projectiveHomComplex P Y).iCycles n).hom)
      _ (by simp)).trans (P.extMk_zero _ _)
  map_add' := by
    intro z w
    rw [P.add_extMk]
    exact projectiveExtMk_congr P Y
      (map_add ((projectiveHomComplex P Y).iCycles n).hom z w) _ _

/-- The ordinary integral-module morphism to native Ext on cycles. -/
def projectiveCycleToExt (n : ℕ) :
    (projectiveHomComplex P Y).cycles n ⟶ ModuleCat.of ℤ (Abelian.Ext X Y n) :=
  ModuleCat.ofHom {
    toFun := projectiveCycleToExtAdd P Y n
    map_add' := map_add _
    map_smul' := by
      intro c z
      rw [RingHom.id_apply]
      exact (congrArg (projectiveCycleToExtAdd P Y n)
        (int_smul_eq_zsmul _ c z)).trans
        ((map_zsmul (projectiveCycleToExtAdd P Y n) c z).trans
          (int_smul_eq_zsmul _ c (projectiveCycleToExtAdd P Y n z)).symm) }

theorem projectiveCycleToExt_apply (n : ℕ) (z : (projectiveHomComplex P Y).cycles n) :
    projectiveCycleToExt P Y n z = P.extMk (projectiveCycle P Y n z)
      (n+1) rfl (projectiveCycle_zero P Y n z) := rfl

theorem projectiveBoundaryToExt_zero (n : ℕ) :
    (projectiveHomComplex P Y).toCycles n (n+1) ≫ projectiveCycleToExt P Y (n+1) = 0 := by
  ext g
  rw [ModuleCat.comp_apply, projectiveCycleToExt_apply]
  apply (P.extMk_eq_zero_iff _ _ _ _ n rfl).2
  refine ⟨g, ?_⟩
  exact (ConcreteCategory.congr_hom ((projectiveHomComplex P Y).toCycles_i n (n+1)) g).symm

/-- The canonical map on positive-degree cohomology. -/
def projectiveHomologyToExt (n : ℕ) :
    (projectiveHomComplex P Y).homology (n+1) ⟶ ModuleCat.of ℤ (Abelian.Ext X Y (n+1)) :=
  ((projectiveHomComplex P Y).homologyIsCokernel (i := n) (j := n+1) (by simp)).desc
    (CokernelCofork.ofπ _ (projectiveBoundaryToExt_zero P Y n))

@[reassoc (attr := simp)]
theorem projectiveHomologyToExt_π (n : ℕ) :
    (projectiveHomComplex P Y).homologyπ (n+1) ≫ projectiveHomologyToExt P Y n =
      projectiveCycleToExt P Y (n+1) :=
  ((projectiveHomComplex P Y).homologyIsCokernel (i := n) (j := n+1) (by simp)).fac
    _ WalkingParallelPair.one

theorem projectiveCycleToExt_surjective (n : ℕ) :
    Function.Surjective (projectiveCycleToExt P Y n) := by
  intro e
  obtain ⟨f,hf,rfl⟩ := P.extMk_surjective e (n+1) rfl
  let z := (projectiveHomComplex P Y).cyclesMk f (n+1) (by simp) hf
  refine ⟨z, ?_⟩
  rw [projectiveCycleToExt_apply]
  apply projectiveExtMk_congr P Y
  exact (projectiveHomComplex P Y).i_cyclesMk (i := n) f (n+1) (by simp) hf

instance projectiveHomologyToExt_epi (n : ℕ) : Epi (projectiveHomologyToExt P Y n) := by
  rw [ModuleCat.epi_iff_surjective]
  intro e
  obtain ⟨z,rfl⟩ := projectiveCycleToExt_surjective P Y (n+1) e
  exact ⟨(projectiveHomComplex P Y).homologyπ (n+1) z,
    ConcreteCategory.congr_hom (projectiveHomologyToExt_π P Y n) z⟩

instance projectiveHomologyToExt_mono (n : ℕ) : Mono (projectiveHomologyToExt P Y n) := by
  rw [ModuleCat.mono_iff_injective]
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨z,rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((projectiveHomComplex P Y).homologyπ (n+1))).1 inferInstance x
  have hz : projectiveCycleToExt P Y (n+1) z = 0 :=
    (ConcreteCategory.congr_hom (projectiveHomologyToExt_π P Y n) z).symm.trans hx
  rw [projectiveCycleToExt_apply] at hz
  obtain ⟨g,hg⟩ := (P.extMk_eq_zero_iff _ _ _ _ n rfl).1 hz
  have h : (projectiveHomComplex P Y).toCycles n (n+1) g = z := by
    apply (ModuleCat.mono_iff_injective ((projectiveHomComplex P Y).iCycles (n+1))).1 inferInstance
    rw [← ConcreteCategory.comp_apply, toCycles_i]
    exact hg
  rw [← h, ← ConcreteCategory.comp_apply, toCycles_comp_homologyπ]
  rfl

/-- Positive-degree projective-resolution Ext comparison in the
ordinary integral module category. -/
def projectiveHomologyExtIso (n : ℕ) :
    (projectiveHomComplex P Y).homology (n+1) ≅ ModuleCat.of ℤ (Abelian.Ext X Y (n+1)) :=
  @asIso _ _ _ _ (projectiveHomologyToExt P Y n) (isIso_of_mono_of_epi _)

/-- The actual coefficient morphism on the Hom complex. -/
def projectiveHomMap {Z : C} (f : Y ⟶ Z) :
    projectiveHomComplex P Y ⟶ projectiveHomComplex P Z where
  f i := ((CategoryTheory.linearYoneda ℤ C).map f).app (Opposite.op (P.complex.X i))
  comm' i j hij := by
    ext x
    change P.complex.d j i ≫ (x ≫ f) = (P.complex.d j i ≫ x) ≫ f
    exact (Category.assoc _ _ _).symm

theorem projectiveCycleToExt_natural {Z : C} (f : Y ⟶ Z) (n : ℕ)
    (z : (projectiveHomComplex P Y).cycles n) :
    projectiveCycleToExt P Z n (cyclesMap (projectiveHomMap P Y f) n z) =
      (projectiveCycleToExt P Y n z).comp (Abelian.Ext.mk₀ f) (add_zero n) := by
  rw [projectiveCycleToExt_apply, projectiveCycleToExt_apply, P.extMk_comp_mk₀]
  apply projectiveExtMk_congr P Z
  have h := ConcreteCategory.congr_hom (cyclesMap_i (projectiveHomMap P Y f) n) z
  simp only [ConcreteCategory.comp_apply] at h
  change projectiveCycle P Z n (cyclesMap (projectiveHomMap P Y f) n z) =
    projectiveCycle P Y n z ≫ f at h
  exact h

theorem projectiveHomologyToExt_natural {Z : C} (f : Y ⟶ Z) (n : ℕ)
    (x : (projectiveHomComplex P Y).homology (n+1)) :
    projectiveHomologyToExt P Z n (homologyMap (projectiveHomMap P Y f) (n+1) x) =
      (projectiveHomologyToExt P Y n x).comp (Abelian.Ext.mk₀ f) (add_zero (n+1)) := by
  obtain ⟨z,rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((projectiveHomComplex P Y).homologyπ (n+1))).1 inferInstance x
  have hm := ConcreteCategory.congr_hom (homologyπ_naturality (projectiveHomMap P Y f) (n+1)) z
  simp only [ConcreteCategory.comp_apply] at hm
  rw [hm]
  have hz := ConcreteCategory.congr_hom (projectiveHomologyToExt_π P Z n)
    (cyclesMap (projectiveHomMap P Y f) (n+1) z)
  have hy := ConcreteCategory.congr_hom (projectiveHomologyToExt_π P Y n) z
  simp only [ConcreteCategory.comp_apply] at hz hy
  rw [hz, hy]
  exact projectiveCycleToExt_natural P Y f (n+1) z

end TruthMines.Core.CategoryTheory.ProjectiveExtComparison
