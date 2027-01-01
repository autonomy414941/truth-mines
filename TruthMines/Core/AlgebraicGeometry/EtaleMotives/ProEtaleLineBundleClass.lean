module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleTensorClass
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricKummerClass

/-!
# Integral, finite, rational and geometric first Chern classes

Apply the actual Kummer connecting maps to the native degree-one
cohomology class of a genuine rank-one scheme module. In the
geometric setting the resulting class lies in the existing twist-one
Galois invariant module of degree two.
-/

@[expose] public section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

universe u
noncomputable section
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (M : X.Modules)

section Chern

variable (hM : IsRankOneSchemeModule M) (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : Γ(X,⊤)))

/-- The integral first Chern class of the actual rank-one module in
genuine pro-étale Tate cohomology. -/
def integralLineBundleChern : (integralTateSheaf X l).H 2 :=
  integralProEtaleKummerConnecting X l hl hu 1 (lineBundleProEtaleClass M hM)

/-- Its finite Kummer first Chern class. -/
def finiteLineBundleChern (n : ℕ) : (muProEtaleSheaf X (l^n)).H 2 :=
  finiteProEtaleKummerConnecting X l hl hu n 1 (lineBundleProEtaleClass M hM)

/-- Its rational first Chern class, using the actual Tate sheaf
localization. -/
def rationalLineBundleChern : (rationalTateSheaf X l).H 2 :=
  rationalProEtaleKummerConnecting X l hl hu 1 (lineBundleProEtaleClass M hM)

/-- All finite reductions of the genuine integral first Chern class
are the genuine finite Kummer first Chern classes. -/
theorem integralLineBundleChern_reduce (n : ℕ) :
    Sheaf.H.map (limit.π (finiteMuDiagram X l) (op n)) 2
      (integralLineBundleChern M hM l hl hu) = finiteLineBundleChern M hM l hl hu n :=
  integralKummerConnecting_reduce X l hl hu n 1 _

theorem integralLineBundleChern_iso {N : X.Modules} (e : M ≅ N)
    (hN : IsRankOneSchemeModule N) :
    integralLineBundleChern M hM l hl hu = integralLineBundleChern N hN l hl hu := by
  rw [integralLineBundleChern, integralLineBundleChern, lineBundleProEtaleClass_iso e hM hN]

theorem rationalLineBundleChern_iso {N : X.Modules} (e : M ≅ N)
    (hN : IsRankOneSchemeModule N) :
    rationalLineBundleChern M hM l hl hu = rationalLineBundleChern N hN l hl hu := by
  rw [rationalLineBundleChern, rationalLineBundleChern, lineBundleProEtaleClass_iso e hM hN]

theorem integralLineBundleChern_trivial
    (e : SheafOfModules.unit X.ringCatSheaf ≅ (M : SheafOfModules X.ringCatSheaf)) :
    integralLineBundleChern M hM l hl hu = 0 := by
  rw [integralLineBundleChern, lineBundleProEtaleClass_trivial M hM e, map_zero]

theorem rationalLineBundleChern_trivial
    (e : SheafOfModules.unit X.ringCatSheaf ≅ (M : SheafOfModules X.ringCatSheaf)) :
    rationalLineBundleChern M hM l hl hu = 0 := by
  rw [rationalLineBundleChern, lineBundleProEtaleClass_trivial M hM e, map_zero]

theorem finiteLineBundleChern_iso {N : X.Modules} (e : M ≅ N)
    (hN : IsRankOneSchemeModule N) (n : ℕ) :
    finiteLineBundleChern M hM l hl hu n = finiteLineBundleChern N hN l hl hu n :=
  congrArg (fun x => finiteProEtaleKummerConnecting X l hl hu n 1 x)
    (lineBundleProEtaleClass_iso e hM hN)

theorem finiteLineBundleChern_trivial
    (e : SheafOfModules.unit X.ringCatSheaf ≅ (M : SheafOfModules X.ringCatSheaf)) (n : ℕ) :
    finiteLineBundleChern M hM l hl hu n = 0 := by
  rw [finiteLineBundleChern, lineBundleProEtaleClass_trivial M hM e, map_zero]

theorem finiteLineBundleChern_transition (m n : ℕ) (h : m ≤ n) :
    Sheaf.H.map (muProEtaleTransition X (l^n) (l^m) (l^(n-m))
      (tatePrimePowerSplit l m n h)) 2 (finiteLineBundleChern M hM l hl hu n) =
      finiteLineBundleChern M hM l hl hu m :=
  finiteKummerConnecting_reduce X l hl hu m n h 1 _

theorem integralLineBundleChern_localize :
    Sheaf.H.map (integralToRationalTateSheaf X l) 2 (integralLineBundleChern M hM l hl hu) =
      rationalLineBundleChern M hM l hl hu := rfl


/-- The known first Chern class additivity for the actual sheaf
tensor product, in native integral Tate cohomology. -/
theorem integralLineBundleChern_tensor_add (N : X.Modules) (hN : IsRankOneSchemeModule N) :
    integralLineBundleChern (sheafTensor X.sheaf M N) (isRankOneSchemeModule_tensor hM hN) l hl hu =
      integralLineBundleChern M hM l hl hu + integralLineBundleChern N hN l hl hu := by
  exact (congrArg (fun x => (integralProEtaleKummerConnecting X l hl hu 1) x)
    (lineBundleProEtaleClass_tensor_add M N hM hN)).trans
      (map_add (integralProEtaleKummerConnecting X l hl hu 1) _ _)

theorem finiteLineBundleChern_tensor_add (N : X.Modules) (hN : IsRankOneSchemeModule N) (n : ℕ) :
    finiteLineBundleChern (sheafTensor X.sheaf M N) (isRankOneSchemeModule_tensor hM hN) l hl hu n =
      finiteLineBundleChern M hM l hl hu n + finiteLineBundleChern N hN l hl hu n := by
  exact (congrArg (fun x => (finiteProEtaleKummerConnecting X l hl hu n 1) x)
    (lineBundleProEtaleClass_tensor_add M N hM hN)).trans
      (map_add (finiteProEtaleKummerConnecting X l hl hu n 1) _ _)

theorem rationalLineBundleChern_tensor_add (N : X.Modules) (hN : IsRankOneSchemeModule N) :
    rationalLineBundleChern (sheafTensor X.sheaf M N) (isRankOneSchemeModule_tensor hM hN) l hl hu =
      rationalLineBundleChern M hM l hl hu + rationalLineBundleChern N hN l hl hu := by
  exact (congrArg (fun x => (rationalProEtaleKummerConnecting X l hl hu 1) x)
    (lineBundleProEtaleClass_tensor_add M N hM hN)).trans
      (map_add (rationalProEtaleKummerConnecting X l hl hu 1) _ _)

end Chern

section Geometry
variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (l : ℕ) [Fact l.Prime] [NeZero (l : Ω)]
variable {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of K))
variable (L : Y.Modules) (hL : IsRankOneSchemeModule L)

/-- The first Chern class of a base-defined rank-one scheme module on
the geometric base change, in the actual twist-one invariant module
of degree two. -/
def geometricLineBundleChern : geometricTateInvariants K Ω f l 2 1 :=
  geometricKummerInvariantClass K Ω l f 1 (lineBundleProEtaleClass L hL)

theorem geometricLineBundleChern_actual :
    Sheaf.H.map (geometricRationalTateBasis K Ω l f).hom 2
        (geometricLineBundleChern K Ω l f L hL).val =
      geometricRationalKummerClass K Ω l f 1 (lineBundleProEtaleClass L hL) :=
  geometricKummerInvariantClass_actual K Ω l f 1 _

theorem geometricLineBundleChern_iso {L' : Y.Modules} (e : L ≅ L')
    (hL' : IsRankOneSchemeModule L') :
    geometricLineBundleChern K Ω l f L hL = geometricLineBundleChern K Ω l f L' hL' := by
  rw [geometricLineBundleChern, geometricLineBundleChern, lineBundleProEtaleClass_iso e hL hL']

theorem geometricLineBundleChern_trivial
    (e : SheafOfModules.unit Y.ringCatSheaf ≅ (L : SheafOfModules Y.ringCatSheaf)) :
    geometricLineBundleChern K Ω l f L hL = 0 := by
  rw [geometricLineBundleChern, lineBundleProEtaleClass_trivial L hL e, map_zero]

/-- The actual geometric Galois invariant first Chern class is
additive under the genuine sheaf tensor product. -/
theorem geometricLineBundleChern_tensor_add (L' : Y.Modules) (hL' : IsRankOneSchemeModule L') :
    geometricLineBundleChern K Ω l f (sheafTensor Y.sheaf L L')
      (isRankOneSchemeModule_tensor hL hL') =
      geometricLineBundleChern K Ω l f L hL + geometricLineBundleChern K Ω l f L' hL' := by
  exact (congrArg (fun x => (geometricKummerInvariantClass K Ω l f 1) x)
    (lineBundleProEtaleClass_tensor_add L L' hL hL')).trans
      (map_add (geometricKummerInvariantClass K Ω l f 1) _ _)

end Geometry

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
