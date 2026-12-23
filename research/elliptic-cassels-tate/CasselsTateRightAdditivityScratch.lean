import CasselsTateDiagonalLineScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateRightAdditivityScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open CasselsTwistedLineCochainScratch CasselsGeometricLineScalarCocycleScratch
open CasselsFiniteWeierstrassLineDivisorScratch CasselsWeierstrassLineNaturalityScratch
open CasselsWeierstrassGeometricLineDivisorScratch CasselsWeierstrassProjectiveDivisorExactScratch
open CasselsWeierstrassDivisorActionsScratch CasselsRationalConstantsDescentScratch
open CasselsNormalEmbeddingComparisonScratch CasselsGeometricLocalResidualScratch
open CasselsScalarObstructionLiftScratch CasselsNativeScalarLiftScratch
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {Γ : Type} [Group Γ] (σ : Γ →* Gal(F/K))

local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

/-- Addition of actual point cocycles for the same scalar action. -/
def addPointCocycle (b c : PointCocycle W σ) : PointCocycle W σ where
  toFun g := b.toFun g + c.toFun g
  mul' g h := by
    rw [b.mul',c.mul',map_add]
    abel

/-- The geometric correction arises from the actual chord through
the two negative points in the second slot. -/
def rightAdditionPrimitive (b c : PointCocycle W σ) (g : Γ) : Lˣ :=
  (lineUnit V (-b.toFun g) (-c.toFun g))⁻¹

private theorem rightAdditionPrimitive_map {T H : Type} [Field T] [Algebra K T] [Group H]
    (τ : H →* Gal(T/K)) (p : H →* Γ) (ν : F →ₐ[K] T)
    (hν : ∀ g, ν.comp (σ (p g)).toAlgHom = (τ g).toAlgHom.comp ν)
    (b c : PointCocycle W σ) (g : H) :
    Units.map (functionFieldMap W ν).toMonoidHom (rightAdditionPrimitive W σ b c (p g)) =
      rightAdditionPrimitive W τ (b.push W σ τ p ν hν) (c.push W σ τ p ν hν) g := by
  rw [rightAdditionPrimitive,map_inv,lineUnit_natural,map_neg,map_neg]
  rfl

private theorem addPoint_push {T H : Type} [Field T] [Algebra K T] [Group H]
    (τ : H →* Gal(T/K)) (p : H →* Γ) (ν : F →ₐ[K] T)
    (hν : ∀ g, ν.comp (σ (p g)).toAlgHom = (τ g).toAlgHom.comp ν)
    (b c : PointCocycle W σ) :
    (addPointCocycle W σ b c).push W σ τ p ν hν =
      addPointCocycle W τ (b.push W σ τ p ν hν) (c.push W σ τ p ν hν) := by
  have he : ∀ g, Point.map (W' := W) ν (b.toFun (p g) + c.toFun (p g)) =
      Point.map (W' := W) ν (b.toFun (p g)) + Point.map (W' := W) ν (c.toFun (p g)) :=
    fun g => map_add (Point.map (W' := W) ν) _ _
  cases b
  cases c
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1
  exact funext he

private def unitBoundary {G U : Type} [Group G] [CommGroup U] [MulDistribMulAction G U]
    (u : G → U) (g h : G) : U :=
  (g • u h) / u (g*h) * u g

private theorem map_unitBoundary {G H U Z : Type} [Group G] [Group H]
    [CommGroup U] [CommGroup Z] [MulDistribMulAction G U] [MulDistribMulAction H Z]
    (q : H →* G) (i : U →* Z) (p : G → U)
    (hi : ∀ g x, i (q g • x) = g • i x) (g h : H) :
    i (unitBoundary p (q g) (q h)) = unitBoundary (fun g => i (p (q g))) g h := by
  simp only [unitBoundary,map_mul,map_div,hi]

private theorem tag_unitBoundary {G U : Type} [Group G] [CommGroup U]
    [MulDistribMulAction G U] (p : G → U) (g h : G) :
    Additive.ofMul (unitBoundary p g h) =
      d₁ (action (Rep.ofMulDistribMulAction G U)) (fun g => Additive.ofMul (p g)) g h := by
  simp only [unitBoundary,ofMul_mul,ofMul_div,d₁]
  rfl

private theorem rightAdditionPrimitive_principal [IsAlgClosed F]
    (b c : PointCocycle W σ) (g : Γ) :
    projectivePrincipal V (Additive.ofMul (rightAdditionPrimitive W σ b c g)) =
      pointDiv V (-(addPointCocycle W σ b c).toFun g) -
        (pointDiv V (-b.toFun g) + pointDiv V (-c.toFun g)) := by
  rw [rightAdditionPrimitive,ofMul_inv,map_neg,lineUnit_projectivePrincipal]
  change -(pointDiv V (-b.toFun g) + pointDiv V (-c.toFun g) -
        pointDiv V (-b.toFun g + -c.toFun g)) =
    pointDiv V (-(b.toFun g + c.toFun g)) - _
  rw [neg_add]
  abel

private theorem rightAddition_geom_scalar [IsAlgClosed F]
    (a b c : PointCocycle W σ) (g h : Γ) :
    letI := restrictedRationalUnitAction W σ a
    ∃ t : Fˣ, Units.map (algebraMap F L).toMonoidHom t =
      lineCochain W σ a (addPointCocycle W σ b c) g h /
      (lineCochain W σ a b g h * lineCochain W σ a c g h) /
      unitBoundary (rightAdditionPrimitive W σ b c) g h := by
  letI := restrictedRationalUnitAction W σ a
  let p := rightAdditionPrimitive W σ b c
  let f := lineCochain W σ a (addPointCocycle W σ b c) g h
  let l := lineCochain W σ a b g h * lineCochain W σ a c g h
  let P := projectivePrincipal V
  have hd : P (Additive.ofMul (unitBoundary p g h)) =
      d₁ (twistedDivAction W σ a) (fun s => P (Additive.ofMul (p s))) g h := by
    have hh : P (Additive.ofMul (g • p h)) =
        twistedDivAction W σ a g (P (Additive.ofMul (p h))) := projected_action W σ a g (p h)
    simp only [unitBoundary,ofMul_div,ofMul_mul,map_add,map_sub,d₁,hh]
  apply (projectivePrincipal_zero_iff_constants V _).1
  change P (Additive.ofMul (f / l / unitBoundary p g h)) = 0
  rw [ofMul_div,ofMul_div,map_sub,map_sub,hd]
  dsimp only [P,f,l]
  simp only [ofMul_mul,map_add,lineCochain_principal,p,rightAdditionPrimitive_principal,d₁,map_sub]
  abel

section Finite

variable {T : Type} [Field T] [Algebra K T] [IsGalois K F] [IsGalois K T] [IsAlgClosed T]
local notation "G" => Gal(F/K)
local notation "H" => Gal(T/K)
local notation "M" => Affine.FunctionField (W.baseChange T)

private theorem rightAddition_finiteScalar (ν : F →ₐ[K] T)
    (a b c : PointCocycle W (MonoidHom.id G)) :
    letI := rationalUnitAction W a
    ∃ t : G → G → Fˣ, ∀ g h,
      Units.map (algebraMap F L).toMonoidHom (t g h) =
      lineCochain W (MonoidHom.id G) a (addPointCocycle W (MonoidHom.id G) b c) g h /
        (lineCochain W (MonoidHom.id G) a b g h * lineCochain W (MonoidHom.id G) a c g h) /
        unitBoundary (rightAdditionPrimitive W (MonoidHom.id G) b c) g h := by
  letI := rationalUnitAction W a
  let q := restrictAlong ν
  let hq (g : H) : ν.comp (q g).toAlgHom = g.toAlgHom.comp ν :=
    AlgHom.ext (restrictAlong_commutes ν g)
  let a' := a.push W (MonoidHom.id G) (MonoidHom.id H) q ν hq
  let b' := b.push W (MonoidHom.id G) (MonoidHom.id H) q ν hq
  let c' := c.push W (MonoidHom.id G) (MonoidHom.id H) q ν hq
  letI := rationalUnitAction W a'
  let i := Units.map (functionFieldMap W ν).toMonoidHom
  let l := lineCochain W (MonoidHom.id G) a
  let l' := lineCochain W (MonoidHom.id H) a'
  let s := addPointCocycle W (MonoidHom.id G) b c
  let s' := addPointCocycle W (MonoidHom.id H) b' c'
  let p := rightAdditionPrimitive W (MonoidHom.id G) b c
  let p' := rightAdditionPrimitive W (MonoidHom.id H) b' c'
  have he (g : H) (u : Lˣ) : i (q g • u) = g • i u :=
    Units.ext (twistMap_push W (MonoidHom.id G) (MonoidHom.id H) q ν hq a g u.val)
  have hp (g : H) : i (p (q g)) = p' g :=
    rightAdditionPrimitive_map W (MonoidHom.id G) (MonoidHom.id H) q ν hq b c g
  have hf (x : PointCocycle W (MonoidHom.id G)) (g h : H) :
      i (l x (q g) (q h)) = l' (x.push W (MonoidHom.id G) (MonoidHom.id H) q ν hq) g h :=
    lineCochain_push W (MonoidHom.id G) (MonoidHom.id H) q ν hq a x g h
  have hS : s.push W (MonoidHom.id G) (MonoidHom.id H) q ν hq = s' :=
    addPoint_push W (MonoidHom.id G) (MonoidHom.id H) q ν hq b c
  have hr (g h : G) : ∃ t : Fˣ, Units.map (algebraMap F L).toMonoidHom t =
      l s g h / (l b g h * l c g h) / unitBoundary p g h := by
    obtain ⟨g,rfl⟩ := restrictAlong_surjective ν g
    obtain ⟨h,rfl⟩ := restrictAlong_surjective ν h
    obtain ⟨t,ht⟩ := rightAddition_geom_scalar W (MonoidHom.id H) a' b' c' g h
    have hh : i (l s (q g) (q h) / (l b (q g) (q h) * l c (q g) (q h)) /
        unitBoundary p (q g) (q h)) =
        l' s' g h / (l' b' g h * l' c' g h) / unitBoundary p' g h := by
      rw [map_div,map_div,map_mul,hf,hf,hf,hS,map_unitBoundary q i p he,funext hp]
    exact scalarUnit_descends W ν _ t (hh.trans ht.symm)
  choose t ht using hr
  exact ⟨t,ht⟩

private theorem scalar_ratio_calc {U B : Type} [CommGroup U] [CommGroup B]
    (j : U →* B) (t t₀ t₁ s : U) (l l₀ l₁ d : B)
    (hs : j s = l / (l₀*l₁) / d) :
    Additive.ofMul (j (s*t₀*t₁/t)) =
      Additive.ofMul (l/j t) - (Additive.ofMul (l₀/j t₀) + Additive.ofMul (l₁/j t₁)) -
        Additive.ofMul d := by
  simp only [map_div,map_mul,hs,ofMul_div,ofMul_mul]
  abel

/-- After right-slot addition, the difference of the three genuine
corrected cohomology classes comes from a single global scalar
Brauer class. Reciprocity therefore kills the difference of their sums. -/
theorem rightAddition_global_scalar (ν : F →ₐ[K] T)
    (a b c : PointCocycle W (MonoidHom.id G)) :
    let s := addPointCocycle W (MonoidHom.id G) b c
    let B := twistUnitRep W (MonoidHom.id G) a
    let f (u : PointCocycle W (MonoidHom.id G)) (t : G → G → Fˣ) (z : cocycles₂ B) :=
      ∀ g h, z (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a u g h /
        Units.map (algebraMap F L).toMonoidHom (t g h))
    ∀ (z z₀ z₁ : cocycles₂ B) (t t₀ t₁ : G → G → Fˣ),
      f s t z → f b t₀ z₀ → f c t₁ z₁ →
      ∃ x : H2 (scalarUnitRep (MonoidHom.id G)),
        ((groupCohomology.functor ℤ G 2).map (scalarCoefficient W (MonoidHom.id G) a)) x =
          H2π B (z - (z₀ + z₁)) := by
  letI := rationalUnitAction W a
  intro s B f z z₀ z₁ t t₀ t₁ ht ht₀ ht₁
  let A := scalarUnitRep (MonoidHom.id G)
  let i := scalarCoefficient W (MonoidHom.id G) a
  let j := Units.map (algebraMap F L).toMonoidHom
  let p := rightAdditionPrimitive W (MonoidHom.id G) b c
  let u (g : G) : B := Additive.ofMul (p g)
  let l := lineCochain W (MonoidHom.id G) a
  obtain ⟨r,hr⟩ := rightAddition_finiteScalar W ν a b c
  have hh (g h : G) : ∃ x : A,
      i.hom x = (z - (z₀+z₁)) (g,h) - d₁ (action B) u g h := by
    refine ⟨Additive.ofMul (r g h * t₀ g h * t₁ g h / t g h),?_⟩
    have h0 := scalar_ratio_calc j (t g h) (t₀ g h) (t₁ g h) (r g h)
      (l s g h) (l b g h) (l c g h) (unitBoundary p g h) (hr g h)
    exact h0.trans (congrArg₂ (· - ·) (congrArg₂ (· - ·) (ht g h).symm
      (congrArg₂ (· + ·) (ht₀ g h).symm (ht₁ g h).symm)) (tag_unitBoundary p g h))
  obtain ⟨sc,hsc⟩ := exists_scalar_cocycle_of_values i
    (scalarCoefficient_injective W (MonoidHom.id G) a) (z - (z₀+z₁)) u hh
  exact ⟨H2π A sc,scalar_class_of_cochain i sc _ u hsc⟩

end Finite

#print axioms rightAddition_global_scalar

end CasselsTateRightAdditivityScratch
