import CasselsFiniteLineScalarBoundaryScratch
import CasselsGeometricLocalResidualScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateDiagonalLineScratch

open WeierstrassCurve Affine
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsTwistedLineCochainScratch CasselsGeometricLineScalarCocycleScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open CasselsWeierstrassGeometricLineDivisorScratch CasselsWeierstrassProjectiveDivisorExactScratch
open CasselsFiniteWeierstrassLineDivisorScratch CasselsRationalConstantsDescentScratch
open CasselsWeierstrassLineNaturalityScratch
open CasselsNormalEmbeddingComparisonScratch
open CasselsScalarObstructionLiftScratch CasselsNativeScalarLiftScratch
open CasselsGeometricLocalResidualScratch
open CategoryTheory Rep groupCohomology
open scoped Classical

private def unitCoboundary {G U : Type} [Group G] [CommGroup U]
    [MulDistribMulAction G U] (p : G → U) (g h : G) : U :=
  (g • p h) / p (g*h) * p g

private theorem map_unitCoboundary {G H U V : Type} [Group G] [Group H]
    [CommGroup U] [CommGroup V] [MulDistribMulAction G U] [MulDistribMulAction H V]
    (q : H →* G) (i : U →* V) (p : G → U)
    (hi : ∀ g x, i (q g • x) = g • i x) (g h : H) :
    i (unitCoboundary p (q g) (q h)) = unitCoboundary (fun g => i (p (q g))) g h := by
  simp only [unitCoboundary,map_mul,map_div,hi]

private theorem tag_unitCoboundary {G U : Type} [Group G] [CommGroup U]
    [MulDistribMulAction G U] (p : G → U) (g h : G) :
    Additive.ofMul (unitCoboundary p g h) =
       d₁ (action (Rep.ofMulDistribMulAction G U)) (fun g => Additive.ofMul (p g)) g h := by
  simp only [unitCoboundary,ofMul_mul,ofMul_div,d₁]
  rfl

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {Γ : Type} [Group Γ] (σ : Γ →* Gal(F/K))
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

def diagonalPrimitive (a : PointCocycle W σ) (g : Γ) : Lˣ :=
  lineUnit V (a.toFun g) (-a.toFun g)

private theorem positive_divisor_is_cocycle [IsAlgClosed F] (a : PointCocycle W σ)
    (g h : Γ) :
    d₁ (twistedDivAction W σ a) (fun s => pointDiv V (a.toFun s)) g h = 0 := by
  rw [d₁,twistedDivAction_pointDiv,← a.mul']
  abel

private theorem diagonalPrimitive_principal [IsAlgClosed F] (a : PointCocycle W σ)
    (g : Γ) :
    projectivePrincipal V (Additive.ofMul (diagonalPrimitive W σ a g)) =
      pointDiv V (a.toFun g) + pointDiv V (-a.toFun g) := by
  have hz : pointDiv V (0 : Affine.Point (W.baseChange F)) = 0 := Subtype.ext (sub_self _)
  rw [diagonalPrimitive,lineUnit_projectivePrincipal,add_neg_cancel,hz,sub_zero]

private theorem diagonal_principal_cancellation [IsAlgClosed F] (a : PointCocycle W σ) (g h : Γ) :
    letI := restrictedRationalUnitAction W σ a
    projectivePrincipal V
      (Additive.ofMul (lineCochain W σ a a g h / unitCoboundary (diagonalPrimitive W σ a) g h)) = 0 := by
  letI := restrictedRationalUnitAction W σ a
  have hu : projectivePrincipal V (Additive.ofMul (unitCoboundary (diagonalPrimitive W σ a) g h)) =
      d₁ (twistedDivAction W σ a) (fun s =>
        projectivePrincipal V (Additive.ofMul (diagonalPrimitive W σ a s))) g h := by
    simp only [unitCoboundary,ofMul_mul,ofMul_div,map_sub,map_add,projected_action,d₁]
  rw [ofMul_div,map_sub,lineCochain_principal,hu]
  let D (s : Γ) := pointDiv V (a.toFun s)
  let E (s : Γ) := pointDiv V (-a.toFun s)
  let α := twistedDivAction W σ a
  rw [show (fun s => projectivePrincipal V (Additive.ofMul (diagonalPrimitive W σ a s))) =
    (fun s => D s + E s) from funext (diagonalPrimitive_principal W σ a)]
  have hadd : d₁ α (fun s => D s + E s) g h = d₁ α D g h + d₁ α E g h := by
    simp only [d₁,map_add]
    abel
  rw [hadd,positive_divisor_is_cocycle W σ a g h,zero_add]
  exact sub_self _

private theorem diagonal_scalar_geom [IsAlgClosed F] (a : PointCocycle W σ) (g h : Γ) :
    letI := restrictedRationalUnitAction W σ a
    ∃ t : Fˣ, Units.map (algebraMap F L).toMonoidHom t =
      lineCochain W σ a a g h / unitCoboundary (diagonalPrimitive W σ a) g h := by
  letI := restrictedRationalUnitAction W σ a
  exact (projectivePrincipal_zero_iff_constants V _).1 (diagonal_principal_cancellation W σ a g h)

section Finite

variable {T : Type} [Field T] [Algebra K T] [IsGalois K T] [IsAlgClosed T] [IsGalois K F]
local notation "G" => Gal(F/K)
local notation "H" => Gal(T/K)
local notation "M" => Affine.FunctionField (W.baseChange T)

/-- At the diagonal, the two line cochains differ from the
coboundary of the vertical-line 1-cochain by actual base-field constants. -/
theorem exists_diagonal_scalar (ν : F →ₐ[K] T)
    (a : PointCocycle W (MonoidHom.id G)) :
    letI := rationalUnitAction W a
    ∃ t : G → G → Fˣ, ∀ g h,
      lineCochain W (MonoidHom.id G) a a g h /
        Units.map (algebraMap F L).toMonoidHom (t g h) =
      unitCoboundary (diagonalPrimitive W (MonoidHom.id G) a) g h := by
  letI := rationalUnitAction W a
  let q := restrictAlong ν
  let hq (g : H) : ν.comp (q g).toAlgHom = g.toAlgHom.comp ν :=
    AlgHom.ext (restrictAlong_commutes ν g)
  let a' := a.push W (MonoidHom.id G) (MonoidHom.id H) q ν hq
  letI := rationalUnitAction W a'
  let i := Units.map (functionFieldMap W ν).toMonoidHom
  let l := lineCochain W (MonoidHom.id G) a a
  let l' := lineCochain W (MonoidHom.id H) a' a'
  let p := diagonalPrimitive W (MonoidHom.id G) a
  let p' := diagonalPrimitive W (MonoidHom.id H) a'
  have hp (s : H) : i (p (q s)) = p' s := by
    change i (lineUnit V (a.toFun (q s)) (-a.toFun (q s))) =
      lineUnit (W.baseChange T) (a'.toFun s) (-a'.toFun s)
    rw [lineUnit_natural,map_neg]
    rfl
  have he (s : H) (u : Lˣ) : i (q s • u) = s • i u :=
    Units.ext (twistMap_push W (MonoidHom.id G) (MonoidHom.id H) q ν hq a s u.val)
  have hn (g h : H) :
      i (l (q g) (q h) / unitCoboundary p (q g) (q h)) =
        l' g h / unitCoboundary p' g h := by
    have hl : i (l (q g) (q h)) = l' g h :=
      lineCochain_push W (MonoidHom.id G) (MonoidHom.id H) q ν hq a a g h
    rw [map_div,hl,map_unitCoboundary q i p he,show (fun s => i (p (q s))) = p' from funext hp]
  have hr (g h : G) : ∃ t : Fˣ,
      Units.map (algebraMap F L).toMonoidHom t = l g h / unitCoboundary p g h := by
    obtain ⟨g,rfl⟩ := restrictAlong_surjective ν g
    obtain ⟨h,rfl⟩ := restrictAlong_surjective ν h
    obtain ⟨t,ht⟩ := diagonal_scalar_geom W (MonoidHom.id H) a' g h
    exact scalarUnit_descends W ν _ t ((hn g h).trans ht.symm)
  choose t ht using hr
  refine ⟨t,fun g h => ?_⟩
  rw [ht]
  exact div_div_cancel _ _

private def nativeCoboundary {J : Type} [Group J] (B : Rep.{0,0,0} ℤ J) (u : J → B) :
    cocycles₂ B :=
  ⟨fun p => d₁ (action B) u p.1 p.2,
    (native_cocycle_iff_d2 B _).2 (d₂_d₁ (action B) u)⟩

private theorem nativeCoboundary_zero {J : Type} [Group J] (B : Rep.{0,0,0} ℤ J)
    (u : J → B) : H2π B (nativeCoboundary B u) = 0 := by
  exact (H2π_eq_zero_iff _).2 ⟨u,funext fun p => rfl⟩

/-- For the actual vertical-line choice at the diagonal, the corrected
global rational cocycle has zero cohomology class. -/
theorem exists_diagonal_line_coboundary (ν : F →ₐ[K] T) (a : PointCocycle W (MonoidHom.id G)) :
    let B := twistUnitRep W (MonoidHom.id G) a
    ∃ (t : G → G → Fˣ) (f : cocycles₂ B),
      (∀ g h, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a a g h /
        Units.map (algebraMap F L).toMonoidHom (t g h))) ∧ H2π B f = 0 := by
  letI := rationalUnitAction W a
  let p := diagonalPrimitive W (MonoidHom.id G) a
  let B := twistUnitRep W (MonoidHom.id G) a
  let u (g : G) : B := Additive.ofMul (p g)
  obtain ⟨t,ht⟩ := exists_diagonal_scalar W ν a
  refine ⟨t,nativeCoboundary B u,fun g h => ?_,nativeCoboundary_zero B u⟩
  exact (tag_unitCoboundary p g h).symm.trans (congrArg Additive.ofMul (ht g h).symm)

end Finite

#print axioms exists_diagonal_line_coboundary

end CasselsTateDiagonalLineScratch
