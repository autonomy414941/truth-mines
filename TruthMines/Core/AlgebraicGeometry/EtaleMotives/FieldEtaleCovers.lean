module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldAffineEtaleSite
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Covering families in the field Galois equivalence

Over a field every topological point of an étale scheme admits a lift to
the geometric point associated to a separable closure. A family of
étale morphisms is a cover exactly when it is jointly surjective on
geometric points. The equivalence of the native affine étale site with
finite continuous Galois sets therefore identifies its covering families
with jointly surjective families of equivariant functions.

This is the covering-family comparison used to pass from étale sheaves
over a field to discrete Galois sets and modules (Stacks Project,
Section 59.56).
-/

@[expose] public section

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped FintypeCatDiscrete

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u v

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- The actual small étale topology over a field detects covering families
by joint surjectivity on the chosen separable geometric fibre. -/
theorem fieldEtale_cover_iff_geometric {I : Type v}
    {W : (Spec (CommRingCat.of K)).Etale}
    {Z : I → (Spec (CommRingCat.of K)).Etale} (f : ∀ i, Z i ⟶ W) :
    Sieve.ofArrows Z f ∈ (Spec (CommRingCat.of K)).smallEtaleTopology W ↔
      ∀ p : geometricPoint K Ω ⟶ (Scheme.Etale.forget _).obj W,
        ∃ i, ∃ q : geometricPoint K Ω ⟶ (Scheme.Etale.forget _).obj (Z i),
          q ≫ (Scheme.Etale.forget _).map (f i) = p := by
  classical
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
  let q0 : (geometricPoint K Ω).left := (default : Spec (CommRingCat.of Ω))
  constructor
  · intro h p
    obtain ⟨i, x, hx⟩ := Set.mem_iUnion.mp (h (p.left q0))
    change (f i).left x = p.left q0 at hx
    obtain ⟨l, hl, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (f i).left p.left x hx
    have hcomm : l ≫ (Z i).hom = (geometricPoint K Ω).hom := by
      calc
        _ = l ≫ (f i).left ≫ W.hom := congrArg (fun a ↦ l ≫ a)
          ((Scheme.Etale.forget _).map (f i)).w.symm
        _ = _ := by
          rw [← Category.assoc, hl]
          exact p.w
    refine ⟨i, Over.homMk l hcomm, ?_⟩
    ext : 1
    exact hl
  · intro h w
    let s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) := (geometricPoint K Ω).hom
    obtain ⟨l, hl, hw⟩ := Scheme.exists_fac_of_etale_of_isSepClosed W.hom s w
      (Subsingleton.elim (α := (Spec (CommRingCat.of K))) _ _)
    let p : geometricPoint K Ω ⟶ (Scheme.Etale.forget _).obj W := Over.homMk l hl
    obtain ⟨i, q, hq⟩ := h p
    refine Set.mem_iUnion.mpr ⟨i, q.left q0, ?_⟩
    have hh := congrArg (fun t ↦ t.left q0) hq
    exact hh.trans hw

/-- The natural Galois equivalence on the native affine étale site maps and
reflects covers: the images of the equivariant maps jointly cover the target
finite Galois set. -/
theorem affineEtale_cover_iff_galois {I : Type v}
    {W : (Spec (CommRingCat.of K)).AffineEtale}
    {Z : I → (Spec (CommRingCat.of K)).AffineEtale} (f : ∀ i, Z i ⟶ W) :
    Sieve.ofArrows Z f ∈ Scheme.AffineEtale.topology _ W ↔
      ∀ b : ((affineEtaleGaloisEquiv K Ω).functor.obj W).obj.V,
        ∃ i, ∃ a : ((affineEtaleGaloisEquiv K Ω).functor.obj (Z i)).obj.V,
          ((affineEtaleGaloisEquiv K Ω).functor.map (f i)).hom.hom a = b := by
  classical
  rw [Scheme.AffineEtale.topology, Functor.mem_inducedTopology_iff_of_isCoverDense,
    Sieve.functorPushforward_ofArrows, fieldEtale_cover_iff_geometric K Ω]
  let F := affineEtaleToFiniteScheme K
  let E := finiteEtaleSchemeGaloisEquivalence K Ω
  let e (X : (Spec (CommRingCat.of K)).AffineEtale) := schemePointsEquiv K Ω (F.obj X)
  change (∀ p : geometricPoint K Ω ⟶ (F.obj W).obj,
    ∃ i, ∃ q : geometricPoint K Ω ⟶ (F.obj (Z i)).obj, q ≫ (F.map (f i)).hom = p) ↔
    (∀ b : (E.functor.obj (F.obj W)).obj.V,
      ∃ i, ∃ a : (E.functor.obj (F.obj (Z i))).obj.V,
        (E.functor.map (F.map (f i))).hom.hom a = b)
  constructor
  · intro h b
    obtain ⟨i, q, hq⟩ := h (e W b)
    let a := (e (Z i)).symm q
    refine ⟨i, a, (e W).injective ?_⟩
    calc
      _ = e (Z i) a ≫ (F.map (f i)).hom := schemePointsEquiv_natural K Ω (F.map (f i)) a
      _ = q ≫ (F.map (f i)).hom := by rw [Equiv.apply_symm_apply]
      _ = _ := hq
  · intro h p
    let b := (e W).symm p
    obtain ⟨i, a, ha⟩ := h b
    refine ⟨i, e (Z i) a, ?_⟩
    calc
      _ = e W ((E.functor.map (F.map (f i))).hom.hom a) :=
        (schemePointsEquiv_natural K Ω (F.map (f i)) a).symm
      _ = _ := by rw [ha]; exact (e W).apply_symm_apply p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
