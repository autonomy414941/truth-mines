module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Transport of Ext classes with endpoint comparisons

The exact functor map on Ext, precomposition and postcomposition in degree
zero, and their coherence are the categorical ingredients used by the
pro-étale cohomology pullback. Working in arbitrary abelian categories
keeps the large sheaf-category presentations out of these calculations.
The endpoint maps need not be isomorphisms. In contrast to the specialized
HKR bundle trace and extension transports, both endpoint maps and the
exact functor are arbitrary here.
-/

@[expose] public section

open CategoryTheory Abelian Limits
universe w w'
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

section EndpointTransport

variable {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D] [HasExt.{w} C] [HasExt.{w'} D]
variable (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
variable {A B : C} {P Q : D}

/-- Apply an exact functor and the two supplied endpoint comparisons to an Ext class,
allowing different source and target Ext universes. -/
def extMapEndpoints (c : P ⟶ L.obj A) (d : L.obj B ⟶ Q) (n : ℕ) :
    Ext.{w} A B n →+ Ext.{w'} P Q n where
  toFun x := ((Ext.mk₀ c).comp (x.mapExactFunctor L) (zero_add n)).comp
    (Ext.mk₀ d) (add_zero n)
  map_zero' := by simp only [Ext.mapExactFunctor_zero, Ext.comp_zero, Ext.zero_comp]
  map_add' x y := by simp only [Ext.mapExactFunctor_add, Ext.comp_add, Ext.add_comp]

@[simp]
theorem extMapEndpoints_apply (c : P ⟶ L.obj A) (d : L.obj B ⟶ Q) (n : ℕ)
    (x : Ext.{w} A B n) :
    extMapEndpoints L c d n x =
    ((Ext.mk₀ c).comp (x.mapExactFunctor L) (zero_add n)).comp (Ext.mk₀ d) (add_zero n) := rfl

end EndpointTransport

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasExt.{w} C] [HasExt.{w} D] [HasExt.{w} E]
variable (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
variable {A B : C} {P Q : D}

theorem extMapEndpoints_postcomp (c : P ⟶ L.obj A) (d : L.obj B ⟶ Q)
    (s : B ⟶ B) (t : Q ⟶ Q) (h : L.map s ≫ d = d ≫ t)
    {n : ℕ} (x : Ext.{w} A B n) :
    extMapEndpoints L c d n (x.comp (Ext.mk₀ s) (add_zero n)) =
      (extMapEndpoints L c d n x).comp (Ext.mk₀ t) (add_zero n) := by
  simp only [extMapEndpoints_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]

/-- Naturality in degree-zero maps of the final coefficient object. -/
theorem extMapEndpoints_change (c : P ⟶ L.obj A) (d : L.obj B ⟶ Q)
    {B' : C} {Q' : D} (d' : L.obj B' ⟶ Q') (s : B ⟶ B') (t : Q ⟶ Q')
    (h : L.map s ≫ d' = d ≫ t) {n : ℕ} (x : Ext.{w} A B n) :
    extMapEndpoints L c d' n (x.comp (Ext.mk₀ s) (add_zero n)) =
      (extMapEndpoints L c d n x).comp (Ext.mk₀ t) (add_zero n) := by
  simp only [extMapEndpoints_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]

/-- The endpoint transport in degree zero is ordinary composition of morphisms. -/
theorem extMapEndpoints_mk₀ (c : P ⟶ L.obj A) (d : L.obj B ⟶ Q) (h : A ⟶ B) :
    extMapEndpoints L c d 0 (Ext.mk₀ h) = Ext.mk₀ (c ≫ L.map h ≫ d) := by
  simp only [extMapEndpoints_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Category.assoc]

theorem extMapEndpoints_iso
    {M : C ⥤ D} [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (e : L ≅ M) (c : P ⟶ M.obj A) (d : M.obj B ⟶ Q) {n : ℕ}
    (x : Ext.{w} A B n) :
    extMapEndpoints L (c ≫ e.inv.app A) (e.hom.app B ≫ d) n x =
      extMapEndpoints M c d n x := by
  simp only [extMapEndpoints_apply]
  rw [Ext.comp_assoc_of_third_deg_zero, ← Ext.mk₀_comp_mk₀ (e.hom.app B) d]
  rw [← Ext.comp_assoc_of_second_deg_zero (x.mapExactFunctor L) (Ext.mk₀ (e.hom.app B))
    (Ext.mk₀ d) (add_zero n)]
  rw [Ext.mapExactFunctor_comp_mk₀_natTransApp x e.hom]
  rw [← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (c ≫ e.inv.app A))
    ((Ext.mk₀ (e.hom.app A)).comp (x.mapExactFunctor M) (zero_add n))
    (Ext.mk₀ d) (zero_add n)]
  simp

theorem extMapEndpoints_id {F : C ⥤ C} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (e : F ≅ 𝟭 C) {n : ℕ} (x : Ext.{w} A B n) :
    extMapEndpoints F (e.inv.app A) (e.hom.app B) n x = x := by
  simpa using extMapEndpoints_iso F e (𝟙 A) (𝟙 B) x

theorem extMapEndpoints_comp
    (M : D ⥤ E) [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (c : P ⟶ L.obj A) (d : L.obj B ⟶ Q) {P' Q' : E}
    (c' : P' ⟶ M.obj P) (d' : M.obj Q ⟶ Q') {n : ℕ} (x : Ext.{w} A B n) :
    extMapEndpoints M c' d' n (extMapEndpoints L c d n x) =
      extMapEndpoints (L ⋙ M) (c' ≫ M.map c) (M.map d ≫ d') n x := by
  simp only [extMapEndpoints_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_mapExactFunctor, Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
