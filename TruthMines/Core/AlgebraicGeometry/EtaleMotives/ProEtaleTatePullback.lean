module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricTateBasis
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Pullback of the actual geometric Tate coefficient sheaves

The maps are induced by restriction of units on the actual base-change
schemes. Their compatibility with the power maps gives an inverse-limit
map, and then a map on the rationalized Tate coefficient sheaf.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- Restriction of genuine units along the actual base-change projections. -/
def gmProEtaleToPush : gmProEtaleSheaf Y ⟶ (pushImage g).obj (gmProEtaleSheaf X) :=
  ⟨{
    app := fun U =>
      (gmCommGrpPresheaf.{u} ⋙ CommGrpCat.toAddCommGrp.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u+1}).map (pullback.fst U.unop.hom g).op
    naturality := by
      intro U V h
      let P : Scheme.{u}ᵒᵖ ⥤ Ab.{u+1} :=
        gmCommGrpPresheaf.{u} ⋙ CommGrpCat.toAddCommGrp.{u} ⋙
          AddCommGrpCat.uliftFunctor.{u+1}
      change P.map h.unop.left.op ≫ P.map (pullback.fst V.unop.hom g).op =
        P.map (pullback.fst U.unop.hom g).op ≫ P.map ((proBase g).map h.unop).left.op
      rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
      congr 1
      exact congrArg Quiver.Hom.op ((baseProjection g).naturality h.unop).symm
  }⟩

instance pushImage_additive : (pushImage g).Additive where
  map_add := by
    intros
    ext U a
    rfl

lemma gmProEtaleToPush_power (n : ℕ) :
    gmProEtalePower Y n ≫ gmProEtaleToPush g =
      gmProEtaleToPush g ≫ (pushImage g).map (gmProEtalePower X n) := by
  rw [gmProEtalePower, gmProEtalePower, (pushImage g).map_nsmul,
    (pushImage g).map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

def muPushKernelIso (n : ℕ) :
    (pushImage g).obj (muProEtaleSheaf X n) ≅ kernel ((pushImage g).map (gmProEtalePower X n)) := by
  letI : PreservesLimitsOfSize.{0,0} (pushImage g) := (invAdj g).rightAdjoint_preservesLimits
  exact PreservesKernel.iso (pushImage g) _

/-- Actual restriction of roots of unity through the universal kernels. -/
def muProEtaleToPush (n : ℕ) :
    muProEtaleSheaf Y n ⟶ (pushImage g).obj (muProEtaleSheaf X n) :=
  kernel.lift ((pushImage g).map (gmProEtalePower X n)) (muProEtaleInclusion Y n ≫ gmProEtaleToPush g) (by
    rw [Category.assoc, ← gmProEtaleToPush_power, ← Category.assoc]
    rw [kernel.condition, Limits.zero_comp]) ≫ (muPushKernelIso g n).inv

@[reassoc (attr := simp)]
lemma muProEtaleToPush_inclusion (n : ℕ) :
    muProEtaleToPush g n ≫ (pushImage g).map (muProEtaleInclusion X n) =
      muProEtaleInclusion Y n ≫ gmProEtaleToPush g := by
  let _ : PreservesLimitsOfSize.{0,0} (pushImage g) := (invAdj g).rightAdjoint_preservesLimits
  rw [muProEtaleToPush, Category.assoc, muPushKernelIso, PreservesKernel.iso_inv_ι, kernel.lift_ι]

theorem muProEtaleToPush_transition (q m d : ℕ) (h : q = m*d) :
    muProEtaleTransition Y q m d h ≫ muProEtaleToPush g m =
      muProEtaleToPush g q ≫ (pushImage g).map (muProEtaleTransition X q m d h) := by
  let _ : PreservesLimitsOfSize.{0,0} (pushImage g) := (invAdj g).rightAdjoint_preservesLimits
  apply (cancel_mono ((pushImage g).map (muProEtaleInclusion X m))).mp
  calc
    _ = (muProEtaleInclusion Y q ≫ gmProEtaleToPush g) ≫
        (pushImage g).map (gmProEtalePower X d) := by
      rw [Category.assoc, muProEtaleToPush_inclusion, ← Category.assoc,
        muProEtaleTransition_inclusion, Category.assoc, gmProEtaleToPush_power,
        ← Category.assoc]
    _ = _ := by
      rw [← muProEtaleToPush_inclusion, Category.assoc, Category.assoc,
        ← (pushImage g).map_comp (muProEtaleTransition X q m d h) (muProEtaleInclusion X m),
        muProEtaleTransition_inclusion, (pushImage g).map_comp]

variable (l : ℕ)

/-- The true map on the inverse system of finite roots-of-unity sheaves. -/
def finiteMuToPush : finiteMuDiagram Y l ⟶ finiteMuDiagram X l ⋙ pushImage g where
  app n := muProEtaleToPush g (l^n.unop)
  naturality m n h := muProEtaleToPush_transition g _ _ _ (by
    rw [← pow_add, Nat.add_sub_of_le (leOfHom h.unop)])

/-- The genuine integral coefficient pullback, using the limit preserved
by the right adjoint. -/
def integralTateToPush : integralTateSheaf Y l ⟶ (pushImage g).obj (integralTateSheaf X l) := by
  letI : PreservesLimitsOfSize.{0,0} (pushImage g) := (invAdj g).rightAdjoint_preservesLimits
  exact (isLimitOfPreserves (pushImage g) (limit.isLimit (finiteMuDiagram X l))).lift
    { pt := integralTateSheaf Y l
      π := { app := fun n => limit.π (finiteMuDiagram Y l) n ≫ (finiteMuToPush g l).app n
             naturality := by
               intro m n h
               change 𝟙 (integralTateSheaf Y l) ≫
                   (limit.π (finiteMuDiagram Y l) n ≫ (finiteMuToPush g l).app n) =
                 (limit.π (finiteMuDiagram Y l) m ≫ (finiteMuToPush g l).app m) ≫
                   (finiteMuDiagram X l ⋙ pushImage g).map h
               rw [Category.id_comp, Category.assoc, ← (finiteMuToPush g l).naturality h,
                 ← Category.assoc, limit.w] } }

@[reassoc (attr := simp)]
theorem integralTateToPush_π (n : ℕᵒᵖ) :
    integralTateToPush g l ≫ (pushImage g).map (limit.π (finiteMuDiagram X l) n) =
      limit.π (finiteMuDiagram Y l) n ≫ muProEtaleToPush g (l^n.unop) := by
  let _ : PreservesLimitsOfSize.{0,0} (pushImage g) := (invAdj g).rightAdjoint_preservesLimits
  unfold integralTateToPush
  exact (isLimitOfPreserves (pushImage g) (limit.isLimit (finiteMuDiagram X l))).fac _ n

/-- Rationalization of the genuine integral Tate pullback, gluing every
localization stage. No colimit preservation by the right adjoint is needed. -/
def rationalTateToPush : rationalTateSheaf Y l ⟶ (pushImage g).obj (rationalTateSheaf X l) :=
  colimit.desc _
    { pt := (pushImage g).obj (rationalTateSheaf X l)
      ι :=
        { app := fun n => integralTateToPush g l ≫ (pushImage g).map
            (colimit.ι (sheafPrimeLocalization X l (integralTateSheaf X l)) n)
          naturality := by
            intro m n h
            change ((l^(n-m)) • 𝟙 (integralTateSheaf Y l)) ≫
                integralTateToPush g l ≫ (pushImage g).map
                  (colimit.ι (sheafPrimeLocalization X l (integralTateSheaf X l)) n) =
              (integralTateToPush g l ≫ (pushImage g).map
                  (colimit.ι (sheafPrimeLocalization X l (integralTateSheaf X l)) m)) ≫ 𝟙 _
            rw [Category.comp_id, Preadditive.nsmul_comp, Category.id_comp,
              ← Preadditive.comp_nsmul, ← (pushImage g).map_nsmul]
            have e := colimit.w (sheafPrimeLocalization X l (integralTateSheaf X l)) h
            change ((l^(n-m)) • 𝟙 (integralTateSheaf X l)) ≫
              colimit.ι (sheafPrimeLocalization X l (integralTateSheaf X l)) n =
                colimit.ι (sheafPrimeLocalization X l (integralTateSheaf X l)) m at e
            rw [Preadditive.nsmul_comp, Category.id_comp] at e
            rw [e] } }

@[reassoc (attr := simp)]
theorem rationalTateToPush_ι (n : ℕ) :
    colimit.ι (sheafPrimeLocalization Y l (integralTateSheaf Y l)) n ≫
        rationalTateToPush g l =
      integralTateToPush g l ≫ (pushImage g).map
        (colimit.ι (sheafPrimeLocalization X l (integralTateSheaf X l)) n) :=
  colimit.ι_desc _ _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
