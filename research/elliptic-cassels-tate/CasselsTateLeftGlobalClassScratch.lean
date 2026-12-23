import CasselsTateLeftGeometricScalarScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateLeftGlobalClassScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassProductTwistScratch CasselsWeierstrassProductTwistAdditionScratch
open CasselsWeierstrassProductAdditionScratch CasselsTateLeftGeometricScalarScratch
open CasselsTateRightAdditivityScratch CasselsGeometricLocalResidualScratch
open CasselsTateGeneralGaugeCoverScratch
open CasselsGeometricLineScalarCocycleScratch CasselsTwistedLineCochainScratch
open CasselsScalarObstructionLiftScratch CasselsNativeScalarLiftScratch
open CasselsLocalScalarFiniteDescentScratch
open scoped Classical

variable {K F G : Type} [Field K] [Field F] [CharZero F] [Algebra K F] [Group G]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (σ : G →* Gal(F/K))
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (WeierstrassCurve.baseChange (W.baseChange F) (Affine.FunctionField (W.baseChange F)))

attribute [local instance] baseProductAlg baseProductTower productBaseK productBaseTowerF productBaseTowerL
attribute [local instance] funSMulF funSMulK firstBaseSMul secondBaseSMul prodSMulK
local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

def productUnitRep (a c : PointCocycle W σ) : Rep ℤ G :=
  twistUnitRep W (twistAutHom W σ c) (productCocycle W σ a c)

def firstProductCoeff (a c : PointCocycle W σ) :
    res (MonoidHom.id G) (twistUnitRep W σ a) ⟶ productUnitRep W σ a c :=
  rationalCoverCoeff W σ (twistAutHom W σ c) (MonoidHom.id G)
    (IsScalarTower.toAlgHom K F L) (productConstant_equivariant W σ c) a

def secondProductCoeff (a c : PointCocycle W σ) :
    res (MonoidHom.id G) (twistUnitRep W σ c) ⟶ productUnitRep W σ a c :=
  Rep.ofHom ⟨(secondUnits (F := F) W).toAdditive.toIntLinearMap, fun g => by
    apply LinearMap.ext
    intro y
    apply congrArg Additive.ofMul
    apply Units.ext
    exact (productTwist_second W σ a c g ((show Additive Lˣ from y).toMul.val)).symm⟩

def addProductCoeff (a c : PointCocycle W σ) :
    res (MonoidHom.id G) (twistUnitRep W σ (addPointCocycle W σ a c)) ⟶ productUnitRep W σ a c :=
  Rep.ofHom ⟨(addUnits (F := F) W).toAdditive.toIntLinearMap, fun g => by
    apply LinearMap.ext
    intro y
    apply congrArg Additive.ofMul
    apply Units.ext
    exact (productTwist_add W σ a c g ((show Additive Lˣ from y).toMul.val)).symm⟩

def productScalarCoeff (a c : PointCocycle W σ) :
    res (MonoidHom.id G) (scalarUnitRep σ) ⟶ productUnitRep W σ a c :=
  Rep.ofHom ⟨(Units.map (algebraMap F M).toMonoidHom).toAdditive.toIntLinearMap, fun g => by
    apply LinearMap.ext
    intro y
    apply congrArg Additive.ofMul
    apply Units.ext
    let x := (show Additive Fˣ from y).toMul.val
    change algebraMap F M (σ g x) = productTwistMap W σ a c g (algebraMap F M x)
    change secondFactor V (algebraMap F L (σ g x)) =
      productTwistMap W σ a c g (secondFactor V (algebraMap F L x))
    rw [productTwist_second,twistMap_constant]⟩

private theorem productScalarCoeff_injective (a c : PointCocycle W σ) :
    Function.Injective (productScalarCoeff W σ a c).hom :=
  Units.map_injective (algebraMap F M).injective

private theorem tagBoundary {D U : Type} [Group D] [CommGroup U] [MulDistribMulAction D U]
    (p : D → U) (g h : D) :
    Additive.ofMul (unitBoundary p g h) =
      d₁ (action (Rep.ofMulDistribMulAction D U)) (fun g => Additive.ofMul (p g)) g h := by
  simp only [unitBoundary,ofMul_mul,ofMul_div,d₁]
  rfl

private theorem scalar_ratio {U B : Type} [CommGroup U] [CommGroup B]
    (j : U →* B) (t t₀ t₁ s : U) (l l₀ l₁ d : B)
    (hs : j s = l / (l₀*l₁) / d) :
    Additive.ofMul (j (s*t₀*t₁/t)) =
      Additive.ofMul (l/j t) - (Additive.ofMul (l₀/j t₀) + Additive.ofMul (l₁/j t₁)) -
        Additive.ofMul d := by
  simp only [map_div,map_mul,hs,ofMul_div,ofMul_mul]
  abel

/-- The three actual classes entering left additivity differ by
one global scalar class after legitimate pullback to the product. -/
theorem leftAddition_global_scalar
    (a b c : PointCocycle W σ) :
    let B := productUnitRep W σ a c
    let a' := addPointCocycle W σ a c
    let m := Units.map (algebraMap F L).toMonoidHom
    ∀ (f : cocycles₂ (twistUnitRep W σ a'))
      (f₀ : cocycles₂ (twistUnitRep W σ a)) (f₁ : cocycles₂ (twistUnitRep W σ c))
      (t t₀ t₁ : G → G → Fˣ),
      (∀ g h, f (g,h) = Additive.ofMul (lineCochain W σ a' b g h / m (t g h))) →
      (∀ g h, f₀ (g,h) = Additive.ofMul (lineCochain W σ a b g h / m (t₀ g h))) →
      (∀ g h, f₁ (g,h) = Additive.ofMul (lineCochain W σ c b g h / m (t₁ g h))) →
      ∃ x : H2 (scalarUnitRep σ),
        groupCohomology.map (MonoidHom.id G) (productScalarCoeff W σ a c) 2 x =
          H2π B
            (mapCocycles₂ (MonoidHom.id G) (addProductCoeff W σ a c) f -
              (mapCocycles₂ (MonoidHom.id G) (firstProductCoeff W σ a c) f₀ +
                mapCocycles₂ (MonoidHom.id G) (secondProductCoeff W σ a c) f₁)) := by
  intro B a' m f f₀ f₁ t t₀ t₁ hf hf₀ hf₁
  let u := leftSquare W σ b
  letI : MulDistribMulAction G Mˣ :=
    restrictedRationalUnitAction W (twistAutHom W σ c) (productCocycle W σ a c)
  let l := addUnits (F := F) W
  let l₀ := firstUnits (F := F) W
  let l₁ := secondUnits (F := F) W
  let i := productScalarCoeff W σ a c
  let S := scalarUnitRep σ
  let j := Units.map (algebraMap F M).toMonoidHom
  let p (g : G) : B := Additive.ofMul (u g)
  let z := mapCocycles₂ (MonoidHom.id G) (addProductCoeff W σ a c) f
  let z₀ := mapCocycles₂ (MonoidHom.id G) (firstProductCoeff W σ a c) f₀
  let z₁ := mapCocycles₂ (MonoidHom.id G) (secondProductCoeff W σ a c) f₁
  have hj (v : Fˣ) : l (m v) = j v :=
    Units.ext ((productAddPullback V).commutes v.val)
  have hj₀ (v : Fˣ) : l₀ (m v) = j v :=
    Units.ext ((firstFactor V).commutes v.val)
  have hj₁ (v : Fˣ) : l₁ (m v) = j v := rfl
  have hz (g h : G) : z (g,h) = Additive.ofMul (l (lineCochain W σ a' b g h) / j (t g h)) := by
    change Additive.ofMul (l (show Additive Lˣ from f (g,h)).toMul) = _
    rw [hf]
    change Additive.ofMul (l (lineCochain W σ a' b g h / m (t g h))) = _
    rw [map_div,hj]
  have hz₀ (g h : G) : z₀ (g,h) = Additive.ofMul (l₀ (lineCochain W σ a b g h) / j (t₀ g h)) := by
    change Additive.ofMul (l₀ (show Additive Lˣ from f₀ (g,h)).toMul) = _
    rw [hf₀]
    change Additive.ofMul (l₀ (lineCochain W σ a b g h / m (t₀ g h))) = _
    rw [map_div,hj₀]
  have hz₁ (g h : G) : z₁ (g,h) = Additive.ofMul (l₁ (lineCochain W σ c b g h) / j (t₁ g h)) := by
    change Additive.ofMul (l₁ (show Additive Lˣ from f₁ (g,h)).toMul) = _
    rw [hf₁]
    change Additive.ofMul (l₁ (lineCochain W σ c b g h / m (t₁ g h))) = _
    rw [map_div,hj₁]
  have hh (g h : G) : ∃ x : S, i.hom x = (z-(z₀+z₁)) (g,h) - d₁ (action B) p g h := by
    obtain ⟨r,hr⟩ := leftDefect_global_scalar W σ a b c g h
    refine ⟨Additive.ofMul (r * t₀ g h * t₁ g h / t g h),?_⟩
    have H := scalar_ratio j (t g h) (t₀ g h) (t₁ g h) r
      (l (lineCochain W σ a' b g h)) (l₀ (lineCochain W σ a b g h))
      (l₁ (lineCochain W σ c b g h)) (unitBoundary u g h) hr
    exact H.trans (congrArg₂ (·-·) (congrArg₂ (·-·) (hz g h).symm
      (congrArg₂ (·+·) (hz₀ g h).symm (hz₁ g h).symm)) (tagBoundary u g h))
  obtain ⟨sc,hsc⟩ := exists_scalar_cocycle_of_values i (productScalarCoeff_injective W σ a c)
    (z-(z₀+z₁)) p hh
  exact ⟨H2π S sc,scalar_class_of_cochain i sc _ p hsc⟩

def LeftH2Scalar (a c : PointCocycle W σ)
    (z : H2 (twistUnitRep W σ (addPointCocycle W σ a c)))
    (z₀ : H2 (twistUnitRep W σ a)) (z₁ : H2 (twistUnitRep W σ c))
    (x : H2 (scalarUnitRep σ)) : Prop :=
  groupCohomology.map (MonoidHom.id G) (productScalarCoeff W σ a c) 2 x =
    groupCohomology.map (MonoidHom.id G) (addProductCoeff W σ a c) 2 z -
      (groupCohomology.map (MonoidHom.id G) (firstProductCoeff W σ a c) 2 z₀ +
        groupCohomology.map (MonoidHom.id G) (secondProductCoeff W σ a c) 2 z₁)

def LeftClassScalar (a c : PointCocycle W σ)
    (f : cocycles₂ (twistUnitRep W σ (addPointCocycle W σ a c)))
    (f₀ : cocycles₂ (twistUnitRep W σ a)) (f₁ : cocycles₂ (twistUnitRep W σ c))
    (x : H2 (scalarUnitRep σ)) : Prop :=
  LeftH2Scalar W σ a c
    (H2π (twistUnitRep W σ (addPointCocycle W σ a c)) f)
    (H2π (twistUnitRep W σ a) f₀) (H2π (twistUnitRep W σ c) f₁) x

/-- The three actual line cochains together with a chosen class for
their global defect. -/
structure LeftPacket (a c : PointCocycle W σ) where
  total : cocycles₂ (twistUnitRep W σ (addPointCocycle W σ a c))
  first : cocycles₂ (twistUnitRep W σ a)
  second : cocycles₂ (twistUnitRep W σ c)
  globalClass : H2 (scalarUnitRep σ)
  is_global : LeftClassScalar W σ a c total first second globalClass

theorem leftAddition_global_H2
    (a b c : PointCocycle W σ) :
    let B := productUnitRep W σ a c
    let a' := addPointCocycle W σ a c
    let m := Units.map (algebraMap F L).toMonoidHom
    ∀ (f : cocycles₂ (twistUnitRep W σ a'))
      (f₀ : cocycles₂ (twistUnitRep W σ a)) (f₁ : cocycles₂ (twistUnitRep W σ c))
      (t t₀ t₁ : G → G → Fˣ),
      (∀ g h, f (g,h) = Additive.ofMul (lineCochain W σ a' b g h / m (t g h))) →
      (∀ g h, f₀ (g,h) = Additive.ofMul (lineCochain W σ a b g h / m (t₀ g h))) →
      (∀ g h, f₁ (g,h) = Additive.ofMul (lineCochain W σ c b g h / m (t₁ g h))) →
      ∃ x : H2 (scalarUnitRep σ), LeftClassScalar W σ a c f f₀ f₁ x := by
  intro B a' m f f₀ f₁ t t₀ t₁ hf hf₀ hf₁
  obtain ⟨x,hx⟩ := leftAddition_global_scalar W σ a b c f f₀ f₁ t t₀ t₁ hf hf₀ hf₁
  let P := H2π B
  let A := addProductCoeff W σ a c
  let A₀ := firstProductCoeff W σ a c
  let A₁ := secondProductCoeff W σ a c
  let p : cocycles₂ B := mapCocycles₂ (MonoidHom.id G) A f
  let p₀ : cocycles₂ B := mapCocycles₂ (MonoidHom.id G) A₀ f₀
  let p₁ : cocycles₂ B := mapCocycles₂ (MonoidHom.id G) A₁ f₁
  have h₀ : P (p-(p₀+p₁)) = P p-P (p₀+p₁) := P.hom.map_sub _ _
  have h₁ : P p-P (p₀+p₁) = P p-(P p₀+P p₁) :=
    congrArg (fun x : H2 B => P p-x) (P.hom.map_add _ _)
  have hA := (H2π_comp_map_apply (MonoidHom.id G) A f).symm
  have hB := (H2π_comp_map_apply (MonoidHom.id G) A₀ f₀).symm
  have hC := (H2π_comp_map_apply (MonoidHom.id G) A₁ f₁).symm
  have h₂ := congrArg₂ (fun x y : H2 B => x-y) hA (congrArg₂ (fun x y : H2 B => x+y) hB hC)
  exact ⟨x,hx.trans (h₀.trans (h₁.trans h₂))⟩

#print axioms leftAddition_global_H2

#print axioms leftAddition_global_scalar

end CasselsTateLeftGlobalClassScratch
