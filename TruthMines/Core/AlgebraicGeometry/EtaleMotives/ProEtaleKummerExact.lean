module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineKummerRootTower
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleKummerLimit

/-!
# The genuine integral Kummer short exact sequence

Use the actual affine cover adjoining all compatible roots, over
each affine in an open cover. Their resulting composite is an
actual cover on the small pro-étale site. This proves the epimorphic
projection of the genuine multiplicative-group root limit.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{u}) (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : Γ(X, ⊤)))

section AffineRefinement

variable {X} (U : X.ProEt) {V : Scheme.{u}} [IsAffine V]
variable (v : V ⟶ U.left) [WeaklyEtale v]
variable (u₀ : (gmProEtaleSheaf X).obj.obj (op U))

omit [IsAffine V] [WeaklyEtale v] in
include hu U v in
/-- Invertibility pulls back to the actual affine open. -/
lemma affineRootCoverPrimeUnit : IsUnit (l : Γ(V, ⊤)) := by
  have h := hu.map ((v ≫ U.hom).appTop.hom)
  simpa using h

/-- The actual unit in the affine base ring. -/
abbrev affineRootCoverScalar : Γ(V, ⊤)ˣ :=
  Units.map v.appTop.hom.toMonoidHom (Additive.toMul u₀.down)

/-- The algebra of the true affine compatible-root cover. -/
abbrev affineRootCoverRing : Type u :=
  affineRootTowerAlgebra (Γ(V, ⊤)) l hl (affineRootCoverPrimeUnit l hu U v)
    (affineRootCoverScalar U v u₀)

local notation "B" => affineRootCoverRing l hl hu U v u₀

/-- The true affine cover, regarded as a morphism to the affine base. -/
abbrev affineRootCoverToAffine : Spec (CommRingCat.of B) ⟶ V :=
  Spec.map (CommRingCat.ofHom (algebraMap (Γ(V, ⊤)) B)) ≫ V.isoSpec.inv

instance : WeaklyEtale (affineRootCoverToAffine l hl hu U v u₀) := by
  let _ : WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap (Γ(V, ⊤)) B))) :=
    affineRootTowerSpec_weaklyEtale _ _ _ _ _
  dsimp only [affineRootCoverToAffine]
  infer_instance

instance : Surjective (affineRootCoverToAffine l hl hu U v u₀) := by
  let _ : Surjective (Spec.map (CommRingCat.ofHom (algebraMap (Γ(V, ⊤)) B))) :=
    affineRootTowerSpec_surjective _ _ _ _ _
  dsimp only [affineRootCoverToAffine]
  infer_instance

instance : QuasiCompact (affineRootCoverToAffine l hl hu U v u₀) := by
  dsimp only [affineRootCoverToAffine]
  infer_instance

/-- The affine compatible-root cover is an actual small pro-étale
object, via composition with the given morphisms of schemes. -/
def affineRootCoverObject : X.ProEt :=
  MorphismProperty.Over.mk ⊤
    ((affineRootCoverToAffine l hl hu U v u₀ ≫ v) ≫ U.hom) (by
      let _ : WeaklyEtale U.hom := U.prop
      infer_instance)

/-- Its genuine morphism to the object where the original unit lives. -/
def affineRootCoverArrow : affineRootCoverObject l hl hu U v u₀ ⟶ U :=
  MorphismProperty.Over.homMk (affineRootCoverToAffine l hl hu U v u₀ ≫ v) rfl

set_option maxHeartbeats 600000 in
/-- On the actual affine cover, the original unit lifts to a section
of the genuine compatible-unit limit. -/
theorem affineRootCoverArrow_in_image :
    Presheaf.imageSieve (gmRootProjection X l).hom u₀
      (affineRootCoverArrow l hl hu U v u₀) := by
  let Z := affineRootCoverObject l hl hu U v u₀
  let g := affineRootCoverArrow l hl hu U v u₀
  let hR := affineRootCoverPrimeUnit l hu U v
  let a := affineRootCoverScalar U v u₀
  let e : CommRingCat.of B ⟶ Γ(Spec (CommRingCat.of B), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv
  let t (n : ℕ) : Γ(Spec (CommRingCat.of B), ⊤)ˣ :=
    Units.map e.hom.toMonoidHom (affineRootTowerUnit (Γ(V, ⊤)) l hl hR a n)
  have ht (m n : ℕ) (h : m ≤ n) : t n ^ l^(n-m) = t m := by
    let mE := Units.map e.hom.toMonoidHom
    have hh := affineRootTowerUnit_power (Γ(V, ⊤)) l hl hR a m n h
    calc
      _ = mE (affineRootTowerUnit (Γ(V, ⊤)) l hl hR a n ^ l^(n-m)) :=
        (map_pow mE _ _).symm
      _ = _ := congrArg mE hh
  have ht' : ∀ m n : ℕ, m ≤ n → t n ^ l^(n-m) = t m := ht
  refine ⟨gmRootSectionFromUnits X l (op Z) t ht', ?_⟩
  change (limit.π (gmPowerDiagram X l) (op 0)).hom.app (op Z)
    (gmRootSectionFromUnits X l (op Z) t ht') =
      (gmProEtaleSheaf X).obj.map g.op u₀
  rw [gmRootSectionFromUnits_π X l (op Z) t ht' (op 0)]
  apply ULift.ext
  apply Additive.toMul.injective
  apply Units.ext
  change e.hom (affineRootTowerUnit (Γ(V, ⊤)) l hl hR a 0 : B) =
    g.left.appTop.hom ((Additive.toMul u₀.down : Γ(U.left, ⊤)ˣ) : Γ(U.left, ⊤))
  rw [affineRootTowerUnit_initial (Γ(V, ⊤)) l hl hR a]
  have hg_app : g.left.appTop = v.appTop ≫ V.isoSpec.inv.appTop ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (Γ(V, ⊤)) B))).appTop := by
    change ((Spec.map (CommRingCat.ofHom (algebraMap (Γ(V, ⊤)) B)) ≫
      V.isoSpec.inv) ≫ v).appTop = _
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  have hiso : V.isoSpec.inv.appTop = (Scheme.ΓSpecIso (CommRingCat.of (Γ(V, ⊤)))).inv := by
    have h₂ : V.isoSpec.hom.appTop = (Scheme.ΓSpecIso (CommRingCat.of (Γ(V, ⊤)))).hom :=
      Scheme.toSpecΓ_appTop V
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (Γ(V, ⊤)))).hom, Iso.hom_inv_id,
      ← h₂, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
    rfl
  rw [hg_app, hiso]
  change (CommRingCat.ofHom (algebraMap (Γ(V, ⊤)) B) ≫ e).hom (a : Γ(V, ⊤)) =
    ((Scheme.ΓSpecIso (CommRingCat.of (Γ(V, ⊤)))).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (Γ(V, ⊤)) B))).appTop).hom (a : Γ(V, ⊤))
  exact congrArg (fun k : CommRingCat.of (Γ(V, ⊤)) ⟶ Γ(Spec (CommRingCat.of B), ⊤) =>
    k.hom (a : Γ(V, ⊤))) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap (Γ(V, ⊤)) B)))

end AffineRefinement

include hl hu in
/-- Every unit on every actual pro-étale object admits local compatible
roots of all powers of the coefficient prime. -/
theorem gmRootProjection_locallySurjective :
    Sheaf.IsLocallySurjective (gmRootProjection X l) := by
  constructor
  intro U u
  let 𝒰 := U.left.affineCover
  let E : Scheme.Cover Scheme.proetalePrecoverage U.left :=
    𝒰.weaken (Scheme.zariskiPrecoverage_le_propQCPrecoverage (P := @WeaklyEtale))
  let _ : ∀ i : E.I₀, IsAffine (E.X i) := fun i => inferInstanceAs (IsAffine (𝒰.X i))
  let _ : ∀ i : E.I₀, WeaklyEtale (E.f i) := fun i =>
    inferInstanceAs (WeaklyEtale (𝒰.f i))
  let q (i : E.I₀) := affineRootCoverToAffine l hl hu U (E.f i) u
  let F (i : E.I₀) : Scheme.Cover.{u} Scheme.proetalePrecoverage (E.X i) := by
    exact Precoverage.ZeroHypercover.singleton (q i)
      (Scheme.Hom.singleton_mem_propQCPrecoverage (inferInstanceAs (WeaklyEtale (q i))))
  let C := E.bind F
  let Z (j : C.I₀) : X.ProEt := affineRootCoverObject l hl hu U (E.f j.1) u
  let g (j : C.I₀) : Z j ⟶ U := affineRootCoverArrow l hl hu U (E.f j.1) u
  have hmem : Sieve.ofArrows Z g ∈ Scheme.ProEt.topology X U := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    change C.presieve₀ ∈ Scheme.proetalePrecoverage U.left
    exact C.mem₀
  refine GrothendieckTopology.superset_covering _ ?_ hmem
  rintro V f ⟨_, h, _, ⟨j⟩, rfl⟩
  exact Sieve.downward_closed _ (affineRootCoverArrow_in_image l hl hu U (E.f j.1) u) h

include hl hu in
/-- The actual integral projection is an epimorphism of sheaves. -/
theorem gmRootProjection_epi : Epi (gmRootProjection X l) := by
  let _ := gmRootProjection_locallySurjective X l hl hu
  exact Sheaf.epi_of_isLocallySurjective _

/-- The standard integral Kummer complex on the genuine pro-étale site. -/
def integralProEtaleKummerComplex : ShortComplex (proAb X) :=
  ShortComplex.mk (integralTateToGmRoot X l) (gmRootProjection X l)
    (integralTateToGmRoot_condition X l)

include hl hu in
/-- The integral Kummer sequence is genuinely short exact, via the
actual root tower cover and the actual kernel theorem. -/
theorem integralProEtaleKummer_shortExact :
    (integralProEtaleKummerComplex X l).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (integralTateIsRootKernel X l)
  mono_f := inferInstanceAs (Mono (integralTateToGmRoot X l))
  epi_g := gmRootProjection_epi X l hl hu

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
