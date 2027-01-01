module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleKummerConnecting

/-!
# Naturality of the genuine integral and rational Kummer classes

The multiplicative-group root-limit pullback is induced by actual
restriction of units and the limit preserved by the right adjoint.
The Kummer exact sequence is compatible with the exact inverse
image functor. The connecting classes commute with that pullback
in genuine Ext sheaf cohomology, including after rationalization.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry Abelian

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (l : ℕ)

/-- Actual pullback of the compatible unit tower through the genuine
limit preserved by the direct-image right adjoint. -/
def gmRootToPush : gmRootLimit Y l ⟶ (pushImage g).obj (gmRootLimit X l) := by
  letI : PreservesLimitsOfSize.{0,0} (pushImage g) := (invAdj g).rightAdjoint_preservesLimits
  exact (isLimitOfPreserves (pushImage g) (limit.isLimit (gmPowerDiagram X l))).lift
    { pt := gmRootLimit Y l
      π := { app := fun n => limit.π (gmPowerDiagram Y l) n ≫ gmProEtaleToPush g
             naturality := by
               intro m n h
               change 𝟙 (gmRootLimit Y l) ≫ (limit.π (gmPowerDiagram Y l) n ≫
                   gmProEtaleToPush g) =
                 (limit.π (gmPowerDiagram Y l) m ≫ gmProEtaleToPush g) ≫
                   (pushImage g).map (gmProEtalePower X (l^(m.unop-n.unop)))
               rw [Category.id_comp, Category.assoc, ← gmProEtaleToPush_power,
                 ←Category.assoc]
               exact congrArg (fun k => k ≫ gmProEtaleToPush g) (limit.w (gmPowerDiagram Y l) h).symm } }

@[reassoc (attr := simp)]
theorem gmRootToPush_π (n : ℕᵒᵖ) :
    gmRootToPush g l ≫ (pushImage g).map (limit.π (gmPowerDiagram X l) n) =
      limit.π (gmPowerDiagram Y l) n ≫ gmProEtaleToPush g := by
  let _ : PreservesLimitsOfSize.{0,0} (pushImage g) := (invAdj g).rightAdjoint_preservesLimits
  unfold gmRootToPush
  exact (isLimitOfPreserves (pushImage g) (limit.isLimit (gmPowerDiagram X l))).fac _ n

/-- Pullback on the genuine root limit commutes with its projection. -/
theorem gmRootToPush_projection :
    gmRootToPush g l ≫ (pushImage g).map (gmRootProjection X l) =
      gmRootProjection Y l ≫ gmProEtaleToPush g :=
  gmRootToPush_π g l (op 0)

/-- Pullback on the actual root limit respects the integral Tate
kernel inclusion in the genuine Kummer sequence. -/
theorem integralTateToGmRoot_toPush :
    integralTateToGmRoot Y l ≫ gmRootToPush g l =
      integralTateToPush g l ≫ (pushImage g).map (integralTateToGmRoot X l) := by
  let _ : PreservesLimitsOfSize.{0,0} (pushImage g) := (invAdj g).rightAdjoint_preservesLimits
  apply (isLimitOfPreserves (pushImage g) (limit.isLimit (gmPowerDiagram X l))).hom_ext
  intro n
  change (integralTateToGmRoot Y l ≫ gmRootToPush g l) ≫
      (pushImage g).map (limit.π (gmPowerDiagram X l) n) =
    (integralTateToPush g l ≫ (pushImage g).map (integralTateToGmRoot X l)) ≫
      (pushImage g).map (limit.π (gmPowerDiagram X l) n)
  rw [Category.assoc, gmRootToPush_π, ← Category.assoc, integralTateToGmRoot_π,
    Category.assoc, Category.assoc, ← (pushImage g).map_comp, integralTateToGmRoot_π,
    (pushImage g).map_comp]
  change (limit.π (finiteMuDiagram Y l) n ≫ muProEtaleInclusion Y (l^n.unop)) ≫
      gmProEtaleToPush g =
    integralTateToPush g l ≫ ((pushImage g).map (limit.π (finiteMuDiagram X l) n) ≫
      (pushImage g).map (muProEtaleInclusion X (l^n.unop)))
  calc
    _ = limit.π (finiteMuDiagram Y l) n ≫
        (muProEtaleInclusion Y (l^n.unop) ≫ gmProEtaleToPush g) := Category.assoc _ _ _
    _ = limit.π (finiteMuDiagram Y l) n ≫
        (muProEtaleToPush g (l^n.unop) ≫ (pushImage g).map (muProEtaleInclusion X (l^n.unop))) := by
      rw [muProEtaleToPush_inclusion]
    _ = (limit.π (finiteMuDiagram Y l) n ≫ muProEtaleToPush g (l^n.unop)) ≫
        (pushImage g).map (muProEtaleInclusion X (l^n.unop)) := (Category.assoc _ _ _).symm
    _ = _ := by
      rw [← integralTateToPush_π g l n, Category.assoc]

/-- Actual inverse-image comparison of the two integral Kummer
complexes, not just maps of their cohomology groups. -/
def integralKummerPullbackHom :
    (integralProEtaleKummerComplex Y l).map (invImage g) ⟶
      integralProEtaleKummerComplex X l where
  τ₁ := transpose g (integralTateToPush g l)
  τ₂ := transpose g (gmRootToPush g l)
  τ₃ := transpose g (gmProEtaleToPush g)
  comm₁₂ := by
    change transpose g (integralTateToPush g l) ≫ integralTateToGmRoot X l =
      (invImage g).map (integralTateToGmRoot Y l) ≫ transpose g (gmRootToPush g l)
    apply ((invAdj g).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      transpose, Equiv.apply_symm_apply, transpose, Equiv.apply_symm_apply]
    exact (integralTateToGmRoot_toPush g l).symm
  comm₂₃ := by
    change transpose g (gmRootToPush g l) ≫ gmRootProjection X l =
      (invImage g).map (gmRootProjection Y l) ≫ transpose g (gmProEtaleToPush g)
    apply ((invAdj g).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      transpose, Equiv.apply_symm_apply, transpose, Equiv.apply_symm_apply]
    exact gmRootToPush_projection g l

/-- Native cohomological pullback with genuine multiplicative-group
coefficients. -/
def gmProEtaleCohomPullback (q : ℕ) :
    (gmProEtaleSheaf Y).H q →+ (gmProEtaleSheaf X).H q :=
  extMapEndpoints (invImage g) (constantBack g) (transpose g (gmProEtaleToPush g)) q

/-- The actual localization map of Tate coefficient sheaves commutes
with the inverse-image comparisons. -/
theorem integralToRationalTateSheaf_forward :
    (invImage g).map (integralToRationalTateSheaf Y l) ≫ transpose g (rationalTateToPush g l) =
      transpose g (integralTateToPush g l) ≫ integralToRationalTateSheaf X l := by
  apply ((invAdj g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    transpose, Equiv.apply_symm_apply, transpose, Equiv.apply_symm_apply]
  exact rationalTateToPush_ι g l 0

variable (hl : 0 < l) (hu : IsUnit (l : Γ(Y, ⊤)))

include g hu in
/-- Invertibility of the coefficient prime pulls back along every
scheme morphism. -/
lemma kummerUnit_pullback : IsUnit (l : Γ(X, ⊤)) := by
  simpa using hu.map g.appTop.hom

/-- The actual all-degree integral Kummer connecting class commutes
with geometric pullback. This uses naturality of the actual short
exact sequence Ext classes under the exact inverse image. -/
theorem integralKummerConnecting_natural (q : ℕ) (x : (gmProEtaleSheaf Y).H q) :
    extMapEndpoints (invImage g) (constantBack g) (transpose g (integralTateToPush g l)) (q+1) (integralProEtaleKummerConnecting Y l hl hu q x) =
      integralProEtaleKummerConnecting X l hl (kummerUnit_pullback g l hu) q
        (gmProEtaleCohomPullback g q x) := by
  let S := integralProEtaleKummerComplex Y l
  let T := integralProEtaleKummerComplex X l
  let hS : S.ShortExact := integralProEtaleKummer_shortExact Y l hl hu
  let hT : T.ShortExact := integralProEtaleKummer_shortExact X l hl (kummerUnit_pullback g l hu)
  let L := invImage g
  let c := constantBack g
  let f := integralKummerPullbackHom g l
  change extMapEndpoints L c f.τ₁ (q+1) (x.comp hS.extClass rfl) =
    (extMapEndpoints L c f.τ₃ q x).comp hT.extClass rfl
  simp only [extMapEndpoints_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  rw [← Ext.comp_assoc (Ext.mk₀ c) (x.mapExactFunctor L) (hS.map_of_exact L).extClass
    (zero_add q) rfl (by omega)]
  rw [Ext.comp_assoc_of_third_deg_zero,
    ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact L) hT f,
    ← Ext.comp_assoc_of_second_deg_zero]

/-- The actual rational Kummer connecting class commutes with
geometric pullback in every degree. -/
theorem rationalKummerConnecting_natural (q : ℕ) (x : (gmProEtaleSheaf Y).H q) :
    extMapEndpoints (invImage g) (constantBack g) (transpose g (rationalTateToPush g l)) (q+1) (rationalProEtaleKummerConnecting Y l hl hu q x) =
      rationalProEtaleKummerConnecting X l hl (kummerUnit_pullback g l hu) q
        (gmProEtaleCohomPullback g q x) := by
  change extMapEndpoints (invImage g) (constantBack g) (transpose g (rationalTateToPush g l))
      (q+1) ((integralProEtaleKummerConnecting Y l hl hu q x).comp
        (Ext.mk₀ (integralToRationalTateSheaf Y l)) (add_zero (q+1))) =
    Sheaf.H.map (integralToRationalTateSheaf X l) (q+1) _
  rw [extMapEndpoints_change (invImage g) (constantBack g)
    (transpose g (integralTateToPush g l)) (transpose g (rationalTateToPush g l)) _
    _ (integralToRationalTateSheaf_forward g l)]
  change Sheaf.H.map (integralToRationalTateSheaf X l) (q+1)
    (extMapEndpoints (invImage g) (constantBack g) (transpose g (integralTateToPush g l)) (q+1) (integralProEtaleKummerConnecting Y l hl hu q x)) = _
  rw [integralKummerConnecting_natural g l hl hu]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
