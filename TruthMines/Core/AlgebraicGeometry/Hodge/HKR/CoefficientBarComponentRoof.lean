module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahMapRoof
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-! # A projected coefficient bar roof in native Ext

A nonprojective resolution cannot be fed to `ProjectiveResolution.extMk`.
The independent bar roof is compared with the honest projective source;
the two legs and the representative are retained explicitly. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex DerivedCategory
open CochainComplex CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open Atiyah
universe u v
variable {C : Type u} [Category.{v} C] [CategoryTheory.Abelian C] [HasExt C]
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : C} (B : ChainComplex C ℕ) (ε : B ⟶ (ChainComplex.single₀ C).obj X)

def extendedAugmentation : B.extend ComplexShape.embeddingDownNat ⟶ (CochainComplex.singleFunctor C 0).obj X :=
  extendMap ε ComplexShape.embeddingDownNat ≫ (extendSingleIso _ X 0 0 rfl).hom

instance [QuasiIso ε] : QuasiIso (extendedAugmentation B ε) := by
  dsimp only [extendedAugmentation]
  infer_instance

/-- The representative in negative cochain degrees of an ordinary
degree-n map annihilating the bar differential. -/
def barSingleCocycle (n : ℕ) (v : B.X n ⟶ Y) (hv : B.d (n+1) n ≫ v = 0) :
    Cocycle (B.extend ComplexShape.embeddingDownNat) ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ) :=
  Cocycle.toSingleMk ((B.extendXIso ComplexShape.embeddingDownNat (i := n) (i' := -(n : ℤ)) rfl).hom ≫ v)
    (neg_add_cancel _) (-(n+1 : ℕ)) (by omega) (by
      rw [B.extend_d_eq ComplexShape.embeddingDownNat (i := n+1) (j := n) (i' := -((n+1 : ℕ) : ℤ)) (j' := -(n : ℤ)) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, hv, comp_zero])

omit [HasExt C] in
/-- Precomposition with a chain map really induces precomposition with
its native negative-cochain extension. -/
theorem barSingleCocycle_precomp {A : ChainComplex C ℕ} (g : A ⟶ B) (n : ℕ)
    (v : B.X n ⟶ Y) (hv : B.d (n+1) n ≫ v = 0)
    (hc : A.d (n+1) n ≫ (g.f n ≫ v) = 0) :
    (barSingleCocycle B n v hv).precomp (extendMap g ComplexShape.embeddingDownNat) =
      barSingleCocycle A n (g.f n ≫ v) hc := by
  unfold barSingleCocycle
  rw [← Cocycle.toSingleMk_precomp]
  congr 1
  rw [extendMap_f g ComplexShape.embeddingDownNat (i := n) (i' := -(n : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem projectedBarRoof [QuasiIso ε] (P : ProjectiveResolution X) (c : P.complex ⟶ B)
    (h : Homotopy (c ≫ ε) P.π) (n : ℕ) (v : B.X n ⟶ Y) (hv : B.d (n+1) n ≫ v = 0)
    (hc : P.complex.d (n+1) n ≫ (c.f n ≫ v) = 0) :
    (P.extMk (c.f n ≫ v) (n+1) rfl hc).hom =
      inv (Q.map (extendedAugmentation B ε)) ≫ ShiftedHom.map
        (Cocycle.equivHomShift.symm (barSingleCocycle B n v hv)) Q := by
  let e := ComplexShape.embeddingDownNat
  let g := extendMap c e
  have ha := Q_map_eq_of_homotopy C (h.extend e)
  have hp : Q.map g ≫ Q.map (extendedAugmentation B ε) = Q.map P.π' := by
    change Q.map (extendMap c e) ≫ Q.map (extendMap ε e ≫ _) = Q.map (extendMap P.π e ≫ _)
    rw [Q.map_comp, ← Category.assoc, ← Q.map_comp, ← extendMap_comp, ha, Q.map_comp]
  have hs : (barSingleCocycle B n v hv).precomp g = resolutionCocycle P (c.f n ≫ v) hc :=
    barSingleCocycle_precomp B c n v hv hc
  have hg : Q.map g ≫ ShiftedHom.map (Cocycle.equivHomShift.symm (barSingleCocycle B n v hv)) Q =
      ShiftedHom.map (Cocycle.equivHomShift.symm (resolutionCocycle P (c.f n ≫ v) hc)) Q := by
    change Q.map g ≫ (Q.map _ ≫ _) = Q.map _ ≫ _
    rw [← Q.map_comp_assoc, ← Cocycle.equivHomShift_symm_precomp, hs]
    rfl
  rw [extMk_roof, ← cancel_epi (Q.map P.π'), IsIso.hom_inv_id_assoc,
    ← hp, Category.assoc, IsIso.hom_inv_id_assoc, hg]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
