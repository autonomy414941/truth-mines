import CasselsNativeScalarLocalizationScratch
import CasselsActualCompletionLineClassScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativeLineScalarNaturalityScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassCompletionTwistScratch CasselsGeometricLocalResidualScratch
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsActualCompletionLineClassScratch CasselsNativeScalarLocalizationScratch
open CasselsCompletionScalarInflationScratch CasselsBrauerCompletionBaseChangeScratch

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (w : Place L)
local notation "G" => Gal(L/K)
local notation "D" => stabilizer G w
local notation "A" => Rep.ofAlgebraAutOnUnits K L
local notation "E" => w.Completion

attribute [local instance] completionAlg

theorem nativeRestriction_then_transport {v : Place K} (h : w.comap (algebraMap K L) = v) :
    letI := Place.mapAlgebra (algebraMap K L) h
    groupCohomology.map (stabilizer G w).subtype (scalarCompletionCoeff (K := K) w) 2 ≫
      (completionScalarTransport h).hom = relativeLocalizationAt w v h := by
  let a := Place.mapAlgebra (algebraMap K L) h
  let γ := completionScalarTransport h
  let f := relativeLocalizationAt w v h
  calc
    _ = (f ≫ γ.inv) ≫ γ.hom :=
      congrArg (fun t => t ≫ γ.hom) (localization_to_native w h).symm
    _ = f := by rw [Category.assoc,γ.inv_hom_id,Category.comp_id]

section Generic

variable {G₀ D₀ : Type} [Group G₀] [Group D₀]
variable {A₀ B₀ : Rep.{0,0,0} ℤ G₀} {A₁ B₁ : Rep.{0,0,0} ℤ D₀}
variable (p : D₀ →* G₀) (u : res p A₀ ⟶ A₁) (v : res p B₀ ⟶ B₁)
variable (i : A₀ ⟶ B₀) (j : A₁ ⟶ B₁)

private theorem map_difference_of_scalar
    (hij : ∀ x : A₀, v.hom (i.hom x) = j.hom (u.hom x))
    (f f' : cocycles₂ B₀) (c : cocycles₂ A₀)
    (h : ∀ q, i.hom (c q) = f' q - f q) :
    mapCocycles₂ p v f' - mapCocycles₂ p v f =
      mapCocycles₂ (MonoidHom.id D₀) j (mapCocycles₂ p u c) := by
  apply Subtype.ext
  funext q
  let xy := (p q.1,p q.2)
  change v.hom (f' xy) - v.hom (f xy) = j.hom (u.hom (c xy))
  exact ((map_sub v.hom _ _).symm.trans (congrArg v.hom (h xy).symm)).trans (hij (c xy))

end Generic

open CasselsLocalScalarFiniteDescentScratch

section AbstractSquare

variable {J H : Type} [Group J] [Group H]
variable {A₀ B₀ : Rep.{0,0,0} ℤ J} {C₀ T₀ : Rep.{0,0,0} ℤ H}

def ScalarSquare (p : H →* J) (i : A₀ ⟶ B₀) (j : C₀ ⟶ T₀)
    (u : res p A₀ ⟶ C₀) (k : res p B₀ ⟶ T₀) : Prop :=
  groupCohomology.map (MonoidHom.id J) i 2 ≫ groupCohomology.map p k 2 =
    groupCohomology.map p u 2 ≫ groupCohomology.map (MonoidHom.id H) j 2

end AbstractSquare

section Cover

variable {K₀ F T : Type} [Field K₀] [Field F] [Field T] [Algebra K₀ F] [Algebra K₀ T]
variable {J H : Type} [Group J] [Group H]
variable (W₀ : WeierstrassCurve.Affine K₀) [W₀.IsElliptic]
variable (σ : J →* Gal(F/K₀)) (τ : H →* Gal(T/K₀))
variable (p : H →* J) (ν : F →ₐ[K₀] T)
variable (hv : ∀ g, ν.comp (σ (p g)).toAlgHom = (τ g).toAlgHom.comp ν)
variable (a₀ : PointCocycle W₀ σ)

def scalarOnCover : res p (scalarUnitRep σ) ⟶ scalarUnitRep τ :=
  Rep.ofHom ⟨(Units.map ν.toMonoidHom).toAdditive.toIntLinearMap,fun g => by
    apply LinearMap.ext
    intro x
    let z := (show Additive Fˣ from x).toMul
    exact congrArg Additive.ofMul (Units.ext (DFunLike.congr_fun (hv g) z.val))⟩

private theorem cover_scalar_value (x : scalarUnitRep σ) :
    let i := scalarCoefficient W₀ σ a₀
    let j := scalarCoefficient W₀ τ (a₀.push W₀ σ τ p ν hv)
    let cW := rationalCoverCoeff W₀ σ τ p ν hv a₀
    cW.hom (i.hom x) = j.hom ((scalarOnCover σ τ p ν hv).hom x) := by
  exact congrArg Additive.ofMul
    (CasselsLocalScalarFiniteDescentScratch.map_constant_natural W₀ ν (show Additive Fˣ from x).toMul)

theorem cover_line_scalar_difference
    (f f' : cocycles₂ (twistUnitRep W₀ σ a₀)) (c : cocycles₂ (scalarUnitRep σ))
    (h : ∀ q, (scalarCoefficient W₀ σ a₀).hom (c q) = f' q - f q) :
    let cW := rationalCoverCoeff W₀ σ τ p ν hv a₀
    let F₀ := mapCocycles₂ p cW f
    let F₁ := mapCocycles₂ p cW f'
    let z := mapCocycles₂ p (scalarOnCover σ τ p ν hv) c
    let i := scalarCoefficient W₀ τ (a₀.push W₀ σ τ p ν hv)
    F₁ - F₀ = mapCocycles₂ (MonoidHom.id H) i z :=
  map_difference_of_scalar p (scalarOnCover σ τ p ν hv) (rationalCoverCoeff W₀ σ τ p ν hv a₀)
    (scalarCoefficient W₀ σ a₀) (scalarCoefficient W₀ τ (a₀.push W₀ σ τ p ν hv))
    (cover_scalar_value W₀ σ τ p ν hv a₀) f f' c h

theorem cover_H2_scalar_square :
    let i := scalarCoefficient W₀ σ a₀
    let j := scalarCoefficient W₀ τ (a₀.push W₀ σ τ p ν hv)
    let u := scalarOnCover σ τ p ν hv
    let k := rationalCoverCoeff W₀ σ τ p ν hv a₀
    groupCohomology.map (MonoidHom.id J) i 2 ≫ groupCohomology.map p k 2 =
      groupCohomology.map p u 2 ≫ groupCohomology.map (MonoidHom.id H) j 2 := by
  dsimp only
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr rfl
  apply LinearMap.ext
  intro x
  exact cover_scalar_value W₀ σ τ p ν hv a₀ x

end Cover

variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (a : PointCocycle W (MonoidHom.id G))

theorem scalarOnCover_completion_eq :
    scalarOnCover (MonoidHom.id G) (completionAutHom (K := K) w)
      (stabilizer G w).subtype (completionInclusion (K := K) w)
      (completionInclusion_equivariant (K := K) w) =
        scalarCompletionCoeff (K := K) w := by
  apply Rep.hom_ext
  rfl

theorem completion_H2_scalar_square
    (a₁ : PointCocycle W (MonoidHom.id G)) :
    ScalarSquare (stabilizer G w).subtype
      (scalarCoefficient W (MonoidHom.id G) a₁)
      (scalarCoefficient W (completionAutHom (K := K) w) (localCocycle W a₁ w))
      (scalarCompletionCoeff (K := K) w) (completionLineCoeff W w a₁) := by
  have h := cover_H2_scalar_square W (MonoidHom.id G) (completionAutHom (K := K) w)
    (stabilizer G w).subtype (completionInclusion (K := K) w)
    (completionInclusion_equivariant (K := K) w) a₁
  dsimp only at h
  rw [scalarOnCover_completion_eq w] at h
  exact h

#print axioms cover_line_scalar_difference
#print axioms nativeRestriction_then_transport
#print axioms scalarOnCover_completion_eq
#print axioms completion_H2_scalar_square

end CasselsNativeLineScalarNaturalityScratch
