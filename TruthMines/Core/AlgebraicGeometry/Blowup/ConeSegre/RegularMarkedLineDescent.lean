/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BasisModuleHom
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSectionZeroIdeal
/-! # Descent of marked regular lines
A line map matching a fixed marked section is unique on a frame where the
coordinate of the mark is a nonzero divisor. The mark is not assumed to
generate the line: in the application it vanishes on the hyperplane.
No reduced or integral hypothesis is used. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v
open scoped nonZeroDivisors
private theorem equiv_ext_regular_mark {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (b : R ≃ₗ[R] M) (s : M) (hs : b.symm s ∈ nonZeroDivisors R)
    (f g : M ≃ₗ[R] N) (eq : f s = g s) : f = g := by
  let t := f.symm.trans b.symm
  have h (v : M) : b.symm v • b 1 = v := by
    rw [←b.map_smul,smul_eq_mul,mul_one,b.apply_symm_apply]
  have hh := congrArg t eq
  rw [←h s,map_smul,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  have he : t (f (b 1)) = t (g (b 1)) := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp hs).1
    rw [mul_sub,sub_eq_zero]; exact hh
  ext x
  rw [←h x,map_smul,map_smul,t.injective he]

variable {X : Scheme.{u}} {M N : X.Modules} {ι : Type v}
  (B : ι → X.Opens) (b : Opens.IsBasis (Set.range B)) (s : Γ(M,⊤)) (a : Γ(N,⊤))

/-- Local isomorphisms on all subopens of a basis chart, expressed in
sections of the ambient modules rather than chosen trivializations. -/
structure MarkedOpenComparison (W : X.Opens) where
  iso : ∀ V : X.Opens, V ≤ W → Γ(M,V) ≃ₗ[Γ(X,V)] Γ(N,V)
  natural : ∀ {V T : X.Opens} (hV : V ≤ W) (q : T ≤ V) (x : Γ(M,V)),
    N.presheaf.map (homOfLE q).op (iso V hV x) = iso T (q.trans hV) (M.presheaf.map (homOfLE q).op x)
  mark : ∀ (V : X.Opens) (hV : V ≤ W),
    iso V hV (VectorSection.sectionValue s V) = VectorSection.sectionValue a V

variable (c : ∀ i, MarkedOpenComparison s a (B i))
  (frame : ∀ i, Γ(X,B i) ≃ₗ[Γ(X,B i)] Γ(M,B i))
  (reg : ∀ i, (frame i).symm (VectorSection.sectionValue s (B i)) ∈ nonZeroDivisors Γ(X,B i))
include frame reg in
private theorem agree_on_basis (i j : ι) (h : B j ≤ B i) :
    (c i).iso (B j) h = (c j).iso (B j) le_rfl :=
  equiv_ext_regular_mark (frame j) _ (reg j) _ _ (((c i).mark _ h).trans ((c j).mark _ le_rfl).symm)

def regularBasisTransformation :
    (inducedFunctor B).op ⋙ M.presheaf ⟶ (inducedFunctor B).op ⋙ N.presheaf where
  app i := AddCommGrpCat.ofHom ((c i.unop).iso _ le_rfl).toLinearMap.toAddMonoidHom
  naturality := by
    intro i j f; ext x
    let l : B j.unop ≤ B i.unop := leOfHom ((inducedFunctor B).map f.unop)
    have w := (c i.unop).natural (V := B i.unop) le_rfl l x
    rw [agree_on_basis B s a c frame reg _ _ l] at w
    exact w.symm

/-- A unique regular mark on genuine frames glues the local isomorphisms
to an actual global isomorphism of module sheaves. -/
def isoOfRegularMark : M ≅ N := by
  let u := regularBasisTransformation B s a c frame reg
  have lin (i : ι) (r : Γ(X,B i)) (x : Γ(M,B i)) :
      u.app (op i) (r • x) = r • (show Γ(N,B i) from u.app (op i) x) :=
    ((c i).iso _ le_rfl).map_smul r x
  let m := ChartDescent.moduleMapOfBasis B b M N u lin
  have hm : IsIso m := by
    let k := (SheafOfModules.toSheaf X.ringCatSheaf).map m
    have hk : IsIso k := by
      apply TopCat.Sheaf.isIso_iff_isIso_basis (B := B) b
      intro i
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      have e := ChartDescent.moduleMapOfBasis_app B b M N u lin i
      change Function.Bijective (m.app (B i))
      rw [e]
      exact ((c i).iso _ le_rfl).bijective
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    have : IsIso k.hom := (ObjectProperty.isIso_hom_iff k).mpr hk
    exact (NatTrans.isIso_iff_isIso_app k.hom).mp this (op V)
  exact @asIso _ _ _ _ m hm
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
