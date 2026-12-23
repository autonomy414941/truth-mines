import CasselsGeometricLineScalarCocycleScratch
import CasselsNativeScalarLiftScratch

set_option autoImplicit false
noncomputable section

namespace CasselsGeometricLocalResidualScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open CasselsTwistedLineCochainScratch CasselsGeometricLineScalarCocycleScratch
open CasselsFiniteWeierstrassLineDivisorScratch CasselsWeierstrassGeometricLineDivisorScratch
open CasselsWeierstrassProjectiveDivisorExactScratch CasselsDegreeZeroOmitPointScratch
open CasselsNativeScalarLiftScratch CasselsScalarObstructionLiftScratch
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {Γ : Type} [Group Γ]
variable (σ : Γ →* Gal(F/K))

local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField V
local notation "E" => Affine.Point V
local notation "G" => Gal(F/K)
local notation "D₀" => AddMonoidHom.ker (degree E)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

/-- Product of two actual elliptic line units. The point R is a
fixed point of the second twist, not of the first twist. -/
def localLinePrimitive (a b : PointCocycle (F := F) W σ) (R : E) (g : Γ) : Lˣ :=
  lineUnit V (-b.toFun g) R * lineUnit V (pointCoeff W (σ g) R) (a.toFun g)

variable (a : PointCocycle (F := F) W σ)

def twistUnitRep : Rep ℤ Γ :=
  letI := restrictedRationalUnitAction W σ a
  Rep.ofMulDistribMulAction Γ Lˣ

abbrev scalarUnitRep := res σ (Rep.ofAlgebraAutOnUnits K F)

/-- Inclusion of actual constants in the genuine twisted rational-unit
representation. -/
def scalarCoefficient : scalarUnitRep σ ⟶ twistUnitRep W σ a :=
  Rep.ofHom ⟨(Units.map (algebraMap F L).toMonoidHom).toAdditive.toIntLinearMap,fun g => by
    apply LinearMap.ext
    intro x
    let y : Fˣ := (show Additive Fˣ from x).toMul
    apply congrArg Additive.ofMul
    apply Units.ext
    exact (twistMap_constant W σ a g y.val).symm⟩

abbrev inclUnits : Fˣ →* Lˣ := Units.map (algebraMap F L).toMonoidHom

theorem scalarCoefficient_injective : Function.Injective (scalarCoefficient W σ a).hom := by
  let A := scalarUnitRep σ
  let B := twistUnitRep W σ a
  intro x y h
  apply (show Function.Injective (Additive.toMul : A → Fˣ) from fun _ _ e => congrArg Additive.ofMul e)
  apply Units.ext
  apply (algebraMap F L).injective
  exact congrArg (fun s : B => (show Additive Lˣ from s).toMul.val) h

/-- If the rational cocycle corrected by a rational coboundary has
scalar values, those exact scalar values constitute a scalar cocycle. -/
theorem exists_scalar_cocycle_of_values {G' : Type} [Group G'] {A B : Rep ℤ G'}
    (i : A ⟶ B) (hi : Function.Injective i.hom)
    (f : cocycles₂ B) (ℓ : G' → B)
    (he : ∀ g h, ∃ u : A, i.hom u = f (g,h) - d₁ (action B) ℓ g h) :
    ∃ z : cocycles₂ A, ∀ g h, i.hom (z (g,h)) = f (g,h) - d₁ (action B) ℓ g h := by
  choose z hz using he
  refine ⟨⟨fun p => z p.1 p.2,(native_cocycle_iff_d2 A _).2 (fun g h k => ?_)⟩,hz⟩
  apply hi
  change i.hom (d₂ (action A) z g h k) = i.hom 0
  rw [map_zero,← d2_projection i z]
  have he' : (fun s t => i.hom (z s t)) = fun s t => f (s,t) - d₁ (action B) ℓ s t :=
    funext (fun s => funext (hz s))
  rw [he',d₂_sub,d₂_d₁,(native_cocycle_iff_d2 B f).1 f.prop g h k,sub_zero]

section Geometric

variable [IsAlgClosed F]

private theorem d₁_d₀ {G' D : Type} [Group G'] [AddCommGroup D]
    (ρ : G' →* AddMonoid.End D) (z : D) (g h : G') :
    d₁ ρ (fun g => ρ g z - z) g h = 0 := by
  simp only [d₁,map_sub,map_mul]
  change ρ g (ρ h z) - ρ g z - (ρ g (ρ h z) - z) + (ρ g z - z) = 0
  abel

private theorem d₁_sub {G' D : Type} [Group G'] [AddCommGroup D]
    (ρ : G' →* AddMonoid.End D) (f t : G' → D) (g h : G') :
    d₁ ρ (fun g => f g - t g) g h = d₁ ρ f g h - d₁ ρ t g h := by
  simp only [d₁,map_sub]
  abel

/-- When the second twist is locally trivial, its divisor lift
differs from a divisor coboundary by the principal divisor of the
explicit line product. -/
theorem localLinePrimitive_principal (b : PointCocycle (F := F) W σ) (R : E)
    (hR : ∀ g, b.toFun g + pointCoeff W (σ g) R = R) (g : Γ) :
    projectivePrincipal V (Additive.ofMul (localLinePrimitive W σ a b R g)) =
      pointDiv V (-b.toFun g) - (twistedDivAction W σ a g (pointDiv V R) - pointDiv V R) := by
  let Q := pointCoeff W (σ g) R
  have hq : -b.toFun g + R = Q := by
    rw [← hR g]
    abel
  rw [localLinePrimitive,ofMul_mul,map_add,lineUnit_projectivePrincipal,lineUnit_projectivePrincipal,
    hq,twistedDivAction_pointDiv]
  change pointDiv V (-b.toFun g) + pointDiv V R - pointDiv V Q +
    (pointDiv V Q + pointDiv V (a.toFun g) - pointDiv V (Q + a.toFun g)) =
    pointDiv V (-b.toFun g) - (pointDiv V (a.toFun g + Q) - pointDiv V (a.toFun g) - pointDiv V R)
  rw [add_comm Q (a.toFun g)]
  abel

theorem principal_scalarCoefficient (x : scalarUnitRep σ) :
    projectivePrincipal V ((scalarCoefficient W σ a).hom x) = 0 := by
  let y : Fˣ := (show Additive Fˣ from x).toMul
  change projectivePrincipal V (Additive.ofMul (inclUnits W y)) = 0
  exact (projectivePrincipal_zero_iff_constants V _).2 ⟨y,rfl⟩

private theorem projectedAction_rep (g : Γ) (x : twistUnitRep W σ a) :
    projectivePrincipal V (action (twistUnitRep W σ a) g x) =
      twistedDivAction W σ a g (projectivePrincipal V x) := by
  letI := restrictedRationalUnitAction W σ a
  exact projected_action W σ a g (show Additive Lˣ from x).toMul

/-- Both the corrected 2-cocycle and the explicit divisor correction
are genuine. Their difference is a scalar 2-cocycle, giving the
local preimage in ordinary degree-two cohomology. -/
theorem exists_geometric_local_scalar (b : PointCocycle (F := F) W σ) (R : E)
    (hR : ∀ g, b.toFun g + pointCoeff W (σ g) R = R)
    (f : cocycles₂ (twistUnitRep W σ a))
    (hf : ∀ g h, projectivePrincipal V (f (g,h)) =
      d₁ (twistedDivAction W σ a) (fun g => pointDiv V (-b.toFun g)) g h) :
    ∃ z : cocycles₂ (scalarUnitRep σ),
      ∀ g h,
        (scalarCoefficient W σ a).hom (z (g,h)) =
          f (g,h) - d₁ (action (twistUnitRep W σ a))
            (fun s => Additive.ofMul (localLinePrimitive W σ a b R s)) g h := by
  let A := scalarUnitRep σ
  let B := twistUnitRep W σ a
  let i := scalarCoefficient W σ a
  let P : B →+ D₀ := projectivePrincipal V
  let α := twistedDivAction W σ a
  let L₁ (g : Γ) : B := Additive.ofMul (localLinePrimitive W σ a b R g)
  let f' (g h : Γ) : B := f (g,h) - d₁ (action B) L₁ g h
  let D (g : Γ) := pointDiv V (-b.toFun g)
  let Q := pointDiv V R
  have hP (g h : Γ) : P (f' g h) = 0 := by
    change P (f (g,h) - d₁ (action B) L₁ g h) = 0
    have hf' : P (f (g,h)) = d₁ α D g h := hf g h
    rw [map_sub,hf',← d₁_map (action B) α P (projectedAction_rep W σ a) L₁ g h]
    have hL : (fun g => P (L₁ g)) = fun g => D g - (α g Q - Q) :=
      funext (localLinePrimitive_principal W σ a b R hR)
    rw [hL,d₁_sub,d₁_d₀,sub_zero,sub_self]
  have hz (g h : Γ) : ∃ z : A, i.hom z = f' g h :=
    (projectivePrincipal_zero_iff_constants V (show Additive Lˣ from f' g h).toMul).1 (hP g h)
  exact exists_scalar_cocycle_of_values i (scalarCoefficient_injective W σ a) f L₁ hz

theorem scalar_class_of_cochain {G' : Type} [Group G'] {A B : Rep ℤ G'}
    (i : A ⟶ B) (z : cocycles₂ A) (f : cocycles₂ B) (ℓ : G' → B)
    (hz : ∀ g h, i.hom (z (g,h)) = f (g,h) - d₁ (action B) ℓ g h) :
    ((groupCohomology.functor ℤ G' 2).map i) (H2π A z) = H2π B f := by
  let p := mapCocycles₂ (MonoidHom.id G') i z
  have he : H2π B p = H2π B f := by
    apply (H2π_eq_iff p f).2
    refine ⟨fun g => -ℓ g,funext fun ⟨g,h⟩ => ?_⟩
    change d₁ (action B) (fun g => -ℓ g) g h = i.hom (z (g,h)) - f (g,h)
    simp only [hz,d₁,map_neg]
    abel
  exact (H2π_comp_map_apply (MonoidHom.id G') i z).trans he

/-- The line-product formula gives a scalar class mapping to the
given class of the twisted function-field cocycle. -/
theorem exists_geometric_local_scalar_class (b : PointCocycle (F := F) W σ) (R : E)
    (hR : ∀ g, b.toFun g + pointCoeff W (σ g) R = R)
    (f : cocycles₂ (twistUnitRep W σ a))
    (hf : ∀ g h, projectivePrincipal V (f (g,h)) =
      d₁ (twistedDivAction W σ a) (fun g => pointDiv V (-b.toFun g)) g h) :
    ∃ z : H2 (scalarUnitRep σ),
      ((groupCohomology.functor ℤ Γ 2).map (scalarCoefficient W σ a)) z =
        H2π (twistUnitRep W σ a) f := by
  obtain ⟨z,hz⟩ := exists_geometric_local_scalar W σ a b R hR f hf
  exact ⟨H2π _ z,scalar_class_of_cochain (scalarCoefficient W σ a) z f _ hz⟩

#print axioms localLinePrimitive_principal
#print axioms exists_geometric_local_scalar_class

end Geometric

section Angular

variable [CharZero F]

/-- Angular evaluation at an actual twisted rational point is a
retraction of the actual constant-coefficient representation. -/
def angularCoefficient (Q : E)
    (hQ : ∀ g, a.toFun g + pointCoeff W (σ g) Q = Q) :
    twistUnitRep W σ a ⟶ scalarUnitRep σ :=
  Rep.ofHom ⟨(angularAt W Q).toAdditive.toIntLinearMap,fun g => by
    apply LinearMap.ext
    intro x
    exact congrArg Additive.ofMul
      (angularAt_equivariant W σ a g Q (hQ g) (show Additive Lˣ from x).toMul)⟩

theorem scalar_angular_retract (Q : E)
    (hQ : ∀ g, a.toFun g + pointCoeff W (σ g) Q = Q) :
    scalarCoefficient W σ a ≫ angularCoefficient W σ a Q hQ = 𝟙 (scalarUnitRep σ) := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro x
  exact congrArg Additive.ofMul (angularAt_constant W Q (show Additive Fˣ from x).toMul)

private theorem splitModule_injective {A B : ModuleCat ℤ}
    (i : A ⟶ B) (e : B ⟶ A) (h : i ≫ e = 𝟙 A) : Function.Injective i := by
  intro x y he
  have hx : e (i x) = x := congrArg (fun m : A ⟶ A => m x) h
  have hy : e (i y) = y := congrArg (fun m : A ⟶ A => m y) h
  exact hx.symm.trans ((congrArg e he).trans hy)

theorem scalarH2_injective (Q : E)
    (hQ : ∀ g, a.toFun g + pointCoeff W (σ g) Q = Q) :
    Function.Injective ((groupCohomology.functor ℤ Γ 2).map (scalarCoefficient W σ a)) := by
  let H := groupCohomology.functor ℤ Γ 2
  let i := scalarCoefficient W σ a
  let e := angularCoefficient W σ a Q hQ
  have h : H.map i ≫ H.map e = 𝟙 (H.obj (scalarUnitRep σ)) := by
    rw [← H.map_comp,scalar_angular_retract,H.map_id]
  exact splitModule_injective (H.map i) (H.map e) h

/-- In the scalar image, angular evaluation at any twisted
rational point recovers the same scalar cohomology class. -/
theorem angularH2_recovers (Q : E)
    (hQ : ∀ g, a.toFun g + pointCoeff W (σ g) Q = Q)
    (z : H2 (scalarUnitRep σ)) :
    ((groupCohomology.functor ℤ Γ 2).map (angularCoefficient W σ a Q hQ))
      (((groupCohomology.functor ℤ Γ 2).map (scalarCoefficient W σ a)) z) = z := by
  let H := groupCohomology.functor ℤ Γ 2
  let i := scalarCoefficient W σ a
  let e := angularCoefficient W σ a Q hQ
  have h : H.map i ≫ H.map e = 𝟙 (H.obj (scalarUnitRep σ)) := by
    rw [← H.map_comp,scalar_angular_retract,H.map_id]
  exact congrArg (fun m : H.obj (scalarUnitRep σ) ⟶ H.obj (scalarUnitRep σ) => m z) h

#print axioms scalarH2_injective
#print axioms angularH2_recovers

end Angular

end CasselsGeometricLocalResidualScratch
