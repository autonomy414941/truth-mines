import CasselsGeometricLocalResidualScratch

set_option autoImplicit false
noncomputable section

namespace CasselsLocalScalarFiniteDescentScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassRationalAngularScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open CasselsTwistedLineCochainScratch CasselsGeometricLineScalarCocycleScratch
open CasselsFiniteWeierstrassLineDivisorScratch CasselsWeierstrassGeometricLineDivisorScratch
open CasselsWeierstrassProjectiveDivisorExactScratch CasselsGeometricLocalResidualScratch
open CasselsWeierstrassLineNaturalityScratch
open CasselsNativeScalarLiftScratch CasselsScalarObstructionLiftScratch
open scoped Classical

variable {K F T : Type} [Field K] [Field F] [Field T] [Algebra K F] [Algebra K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (W.baseChange T)

local instance : (W.baseChange T).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K T)).IsElliptic

theorem map_constant_natural (ν : F →ₐ[K] T) (x : Fˣ) :
    Units.map (functionFieldMap W ν).toMonoidHom
      (Units.map (algebraMap F L).toMonoidHom x) =
    Units.map (algebraMap T M).toMonoidHom (Units.map ν.toMonoidHom x) := by
  apply Units.ext
  exact functionFieldMap_coefficient W ν x.val

/-- Constants descend in any characteristic-zero extension. This
does not assume an algebraic extension over the equation's base:
the origin angular coefficient already commutes with scalar change. -/
theorem scalarUnit_descends_by_angular [CharZero F] [CharZero T]
    (ν : F →ₐ[K] T) (f : Lˣ) (c : Tˣ)
    (h : Units.map (functionFieldMap W ν).toMonoidHom f =
      Units.map (algebraMap T M).toMonoidHom c) :
    ∃ b : Fˣ, Units.map (algebraMap F L).toMonoidHom b = f := by
  let b := coefficient W f
  have he := coefficient_natural W ν f
  have hc : coefficient W (Units.map (algebraMap T M).toMonoidHom c) = c :=
    coefficient_constant W c
  rw [h] at he
  have hcb : Units.map ν.toMonoidHom b = c := he.symm.trans hc
  refine ⟨b, Units.ext ((functionFieldMap W ν).injective ?_)⟩
  exact congrArg Units.val ((map_constant_natural W ν b).trans ((congrArg _ hcb).trans h.symm))

section Cover

variable {D H : Type} [Group D] [Group H]
variable (σ : D →* Gal(F/K)) (τ : H →* Gal(T/K))
variable (j : H →* D) (ν : F →ₐ[K] T)
variable (hν : ∀ h, ν.comp (σ (j h)).toAlgHom = (τ h).toAlgHom.comp ν)

def rationalCoverCoeff (a : PointCocycle (F := F) W σ) :
    res j (twistUnitRep W σ a) ⟶ twistUnitRep W τ (a.push W σ τ j ν hν) :=
  Rep.ofHom ⟨(Units.map (functionFieldMap W ν).toMonoidHom).toAdditive.toIntLinearMap,fun g => by
    apply LinearMap.ext
    intro x
    apply congrArg Additive.ofMul
    apply Units.ext
    exact twistMap_push W σ τ j ν hν a g (show Additive Lˣ from x).toMul.val⟩

theorem localLinePrimitive_push (a b : PointCocycle (F := F) W σ)
    (Q : (W.baseChange F).Point) (g : H) :
    Units.map (functionFieldMap W ν).toMonoidHom (localLinePrimitive W σ a b Q (j g)) =
      localLinePrimitive W τ (a.push W σ τ j ν hν) (b.push W σ τ j ν hν) (Point.map ν Q) g := by
  have hP : Point.map ν (pointCoeff W (σ (j g)) Q) =
      pointCoeff W (τ g) (Point.map ν Q) := by
    change Point.map ν (Point.map (σ (j g)).toAlgHom Q) =
      Point.map (τ g).toAlgHom (Point.map ν Q)
    rw [Point.map_map,Point.map_map,hν]
  unfold localLinePrimitive
  rw [map_mul,lineUnit_natural,lineUnit_natural,map_neg,hP]
  rfl

theorem fixedTwistPoint_push (a : PointCocycle (F := F) W σ)
    (Q : (W.baseChange F).Point)
    (hQ : ∀ g, a.toFun g + pointCoeff W (σ g) Q = Q) :
    ∀ g, (a.push W σ τ j ν hν).toFun g + pointCoeff W (τ g) (Point.map ν Q) =
      Point.map ν Q := by
  intro g
  have h := congrArg (Point.map (W' := W) ν) (hQ (j g))
  rw [map_add] at h
  change Point.map ν (a.toFun (j g)) + Point.map ν (Point.map (σ (j g)).toAlgHom Q) = _ at h
  rw [Point.map_map,hν,← Point.map_map] at h
  exact h

private theorem d₁_map_inflation {G J : Type} [Group G] [Group J]
    (q : J →* G) {B : Rep ℤ G} {C : Rep ℤ J} (i : res q B ⟶ C)
    (ℓ : G → B) (g h : J) :
    d₁ (action C) (fun s => i.hom (ℓ (q s))) g h =
      i.hom (d₁ (action B) ℓ (q g) (q h)) := by
  simp only [d₁,action_apply,map_mul,map_add,map_sub]
  have he : i.hom (B.ρ (q g) (ℓ (q h))) = C.ρ g (i.hom (ℓ (q h))) :=
    hom_comm_apply i g (ℓ (q h))
  rw [he]

variable [CharZero F] [CharZero T] [IsAlgClosed T]

include hν in
/-- The geometric scalar preimage descends to the actual finite
coefficient field. In particular one may use the finite upper
completion and the actual absolute decomposition cover. -/
theorem exists_scalar_class_of_geometric_cover
    (hj : Function.Surjective j) (a b : PointCocycle (F := F) W σ)
    (R : (W.baseChange F).Point)
    (hR : ∀ g, b.toFun g + pointCoeff W (σ g) R = R)
    (f : cocycles₂ (twistUnitRep W σ a)) (t : D → D → Fˣ)
    (hf : ∀ g h, f (g,h) = Additive.ofMul (lineCochain W σ a b g h /
      Units.map (algebraMap F L).toMonoidHom (t g h))) :
    ∃ z : H2 (scalarUnitRep σ),
      ((groupCohomology.functor ℤ D 2).map (scalarCoefficient W σ a)) z =
        H2π (twistUnitRep W σ a) f := by
  let a' := a.push W σ τ j ν hν
  let b' := b.push W σ τ j ν hν
  let R' := Point.map ν R
  let i := rationalCoverCoeff W σ τ j ν hν a
  let s := Units.map (functionFieldMap W ν).toMonoidHom
  let B := twistUnitRep W σ a
  let U := twistUnitRep W τ a'
  let f' := mapCocycles₂ j i f
  let ℓ (g : D) : B := Additive.ofMul (localLinePrimitive W σ a b R g)
  let ℓ' (g : H) : U := Additive.ofMul (localLinePrimitive W τ a' b' R' g)
  have hℓ (g : H) : i.hom (ℓ (j g)) = ℓ' g :=
    congrArg Additive.ofMul (localLinePrimitive_push W σ τ j ν hν a b R g)
  have hℓ' : (fun g => i.hom (ℓ (j g))) = ℓ' := funext hℓ
  have hf' (g h : H) : projectivePrincipal (W.baseChange T) (f' (g,h)) =
      d₁ (twistedDivAction W τ a') (fun g => pointDiv (W.baseChange T) (-b'.toFun g)) g h := by
    have hv : f' (g,h) = i.hom (f (j g,j h)) := rfl
    rw [hv,hf]
    change projectivePrincipal (W.baseChange T) (Additive.ofMul
      (s (lineCochain W σ a b (j g) (j h) / inclUnits W (t (j g) (j h))))) = _
    rw [map_div,lineCochain_push W σ τ j ν hν,map_constant_natural W ν,ofMul_div,map_sub,
      lineCochain_principal]
    let u : scalarUnitRep τ := Additive.ofMul (Units.map ν.toMonoidHom (t (j g) (j h)))
    have hu := principal_scalarCoefficient W τ a' u
    change d₁ (twistedDivAction W τ a') (fun g => pointDiv (W.baseChange T) (-b'.toFun g)) g h -
      projectivePrincipal (W.baseChange T) ((scalarCoefficient W τ a').hom u) = _
    rw [hu,sub_zero]
  obtain ⟨z',hz'⟩ := exists_geometric_local_scalar W τ a' b' R'
    (fixedTwistPoint_push W σ τ j ν hν b R hR) f' hf'
  have hc (g h : D) : ∃ x : scalarUnitRep σ,
      (scalarCoefficient W σ a).hom x = f (g,h) - d₁ (action B) ℓ g h := by
    obtain ⟨g,rfl⟩ := hj g
    obtain ⟨h,rfl⟩ := hj h
    let p := f (j g,j h) - d₁ (action B) ℓ (j g) (j h)
    have hp : i.hom p = (scalarCoefficient W τ a').hom (z' (g,h)) := by
      change i.hom (f (j g,j h) - d₁ (action B) ℓ (j g) (j h)) = _
      rw [map_sub,← d₁_map_inflation j i ℓ g h,hℓ',hz' g h]
      rfl
    have hu : s (show Additive Lˣ from p).toMul =
        inclUnits W (show Additive Tˣ from z' (g,h)).toMul :=
      congrArg (fun y : U => (show Additive Mˣ from y).toMul) hp
    obtain ⟨q,hq⟩ := scalarUnit_descends_by_angular W ν _ _ hu
    exact ⟨Additive.ofMul q,congrArg Additive.ofMul hq⟩
  obtain ⟨u,hu⟩ := exists_scalar_cocycle_of_values
    (scalarCoefficient W σ a) (scalarCoefficient_injective W σ a) f ℓ hc
  exact ⟨H2π _ u,scalar_class_of_cochain (scalarCoefficient W σ a) u f ℓ hu⟩

#print axioms scalarUnit_descends_by_angular
#print axioms exists_scalar_class_of_geometric_cover

end Cover
end CasselsLocalScalarFiniteDescentScratch
