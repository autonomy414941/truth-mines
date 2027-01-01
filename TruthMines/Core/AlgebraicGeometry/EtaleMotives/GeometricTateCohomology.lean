module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricTateGalois

/-!
# The genuine geometric Tate cohomology action

The cyclotomic scalar comparison passes from the finite roots-of-unity
sheaves to the actual inverse limit, its rationalization, and genuine
cohomology in every degree. A choice of compatible primitive roots
identifies the result with the usual scalar-twisted representation.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry Abelian

noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Basis

variable {K : Type} [Field K] [IsSepClosed K] {Y : Scheme.{0}}
variable (p : Y ⟶ Spec (CommRingCat.of K)) (l : ℕ) [Fact l.Prime] [NeZero (l : K)]
variable (ζ : ∀ n : ℕ, rootsOfUnity (l^n) K)
variable (hζ : ∀ n, IsPrimitiveRoot (ζ n : Kˣ) (l^n))
variable (hc : ∀ m n : ℕ, ∀ h : m ≤ n,
  rootsPowerOfEq (l^n) (l^m) (l^(n-m))
    (tatePrimePowerSplit l m n h) (ζ n) = ζ m)

/-- The canonical integral comparison on every finite reduction. -/
@[reassoc]
theorem integralGeometricTateIso_π (n : ℕᵒᵖ) :
    (integralGeometricTateIso p l ζ hζ hc).hom ≫ limit.π (finiteMuDiagram Y l) n =
      (integralAdicCone l Y).π.app n ≫
        (finiteTateBasisIso p (l^n.unop)
          (by exact_mod_cast pow_ne_zero n.unop (NeZero.ne (l : K))) (ζ n.unop) (hζ n.unop)).hom := by
  rw [integralGeometricTateIso, Iso.trans_hom, Category.assoc,
    HasLimit.isoOfNatIso_hom_π, ← Category.assoc, integralFiniteConstantIso,
    Iso.symm_hom, limit.isoLimitCone_inv_π]
  rfl

/-- The canonical rational comparison on every localization stage. -/
@[reassoc]
theorem rationalGeometricTateIso_ι (n : ℕ) :
    (rationalLocalizationCocone l Y).ι.app n ≫ (rationalGeometricTateIso p l ζ hζ hc).hom =
      (integralGeometricTateIso p l ζ hζ hc).hom ≫
        colimit.ι (sheafPrimeLocalization Y l (integralTateSheaf Y l)) n := by
  rw [rationalGeometricTateIso, Iso.trans_hom, Iso.symm_hom]
  have e := colimit.isoColimitCocone_ι_hom
    (⟨rationalLocalizationCocone l Y, rationalLocalizationIsColimit l Y⟩ :
      ColimitCocone (integralLocalizationDiagram l Y)) n
  change colimit.ι (integralLocalizationDiagram l Y) n ≫ (rationalLocalizationIso l Y).hom =
    (rationalLocalizationCocone l Y).ι.app n at e
  rw [← e, Category.assoc, Iso.hom_inv_id_assoc, HasColimit.ι_isoOfNatIso_hom]
  change (𝟙 _ ≫ (integralGeometricTateIso p l ζ hζ hc).hom) ≫ _ = _
  rw [Category.id_comp]

end Basis

section CohomologyPullback

variable {X Y : Scheme.{0}} (g : X ⟶ Y) (l : ℕ)

/-- Genuine integral Tate cohomology pullback, defined on the native Ext
cohomology of the actual root-limit sheaf. -/
def integralTateCohomPullback (n : ℕ) :
    (integralTateSheaf Y l).H n →+ (integralTateSheaf X l).H n :=
  extMapEndpoints (invImage g) (constantBack g) (transpose g (integralTateToPush g l)) n

/-- Genuine rational Tate cohomology pullback, defined on the native Ext
cohomology of the actual rationalized root-limit sheaf. -/
def rationalTateCohomPullback (n : ℕ) :
    (rationalTateSheaf Y l).H n →+ (rationalTateSheaf X l).H n :=
  extMapEndpoints (invImage g) (constantBack g) (transpose g (rationalTateToPush g l)) n

end CohomologyPullback

section ScalarComparison

variable {Y : Scheme.{0}} (g : Y ⟶ Y)
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {T : proAb Y} (e : adicCoeff R Y ≅ T) (t : T ⟶ (pushImage g).obj T) (c : R)

set_option maxHeartbeats 600000 in
private theorem cohomologyOfScalarComparison
    (ht : e.hom ≫ t = coefficientScalar R Y c ≫ coefficientToPush R g ≫
      (pushImage g).map e.hom) (n : ℕ) (x : CoeffCohomology R Y n) :
    extMapEndpoints (invImage g) (constantBack g) (transpose g t) n (Sheaf.H.map e.hom n x) =
      Sheaf.H.map e.hom n (c • cohomPullback R g n x) := by
  have h : (invImage g).map e.hom ≫ transpose g t =
      coefficientForward R g ≫ coefficientScalar R Y c ≫ e.hom := by
    apply ((invAdj g).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      coefficientForward, transpose, Equiv.apply_symm_apply, transpose, Equiv.apply_symm_apply,
      (pushImage g).map_comp]
    rw [← Category.assoc, ← coefficientToPush_scalar, Category.assoc]
    exact ht
  have he := extMapEndpoints_change (invImage g) (constantBack g)
    (coefficientForward R g ≫ coefficientScalar R Y c) (transpose g t)
    e.hom e.hom (by simpa only [Category.assoc] using h) x
  change extMapEndpoints (invImage g) (constantBack g) (transpose g t) n
    (x.comp (Ext.mk₀ e.hom) (add_zero n)) = _
  rw [he, cohomPullback_apply]
  change _ = (((extMapEndpoints (invImage g) (constantBack g) (coefficientForward R g) n x).comp
    (Ext.mk₀ (coefficientScalar R Y c)) (add_zero n)).comp (Ext.mk₀ e.hom) (add_zero n))
  simp only [extMapEndpoints_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

end ScalarComparison

section Galois

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
variable (l : ℕ) [Fact l.Prime] [NeZero (l : Ω)]
variable (ζ : ∀ n : ℕ, rootsOfUnity (l^n) Ω)
variable (hζ : ∀ n, IsPrimitiveRoot (ζ n : Ωˣ) (l^n))
variable (hc : ∀ m n : ℕ, ∀ h : m ≤ n,
  rootsPowerOfEq (l^n) (l^m) (l^(n-m))
    (tatePrimePowerSplit l m n h) (ζ n) = ζ m)

local notation "Yg" => geometricScheme K Ω f
local notation "p" => pullback.snd f (fieldSpecMap K Ω)

/-- The real integral root coefficient pullback is exactly the ordinary
adic coefficient pullback with the integral cyclotomic factor. -/
theorem integralGeometricTate_galois (σ : Ω ≃ₐ[K] Ω) :
    let e := integralGeometricTateIso p l ζ hζ hc
    let g := geometricAutomorphism K Ω f σ
    let c := (geometricCyclotomicCharacter K Ω l σ).val
    e.hom ≫ integralTateToPush g l =
      coefficientScalar ℤ_[l] Yg c ≫ coefficientToPush ℤ_[l] g ≫ (pushImage g).map e.hom := by
  dsimp only
  let e := integralGeometricTateIso p l ζ hζ hc
  let g := geometricAutomorphism K Ω f σ
  let c := (geometricCyclotomicCharacter K Ω l σ).val
  change e.hom ≫ integralTateToPush g l =
    coefficientScalar ℤ_[l] Yg c ≫ coefficientToPush ℤ_[l] g ≫ (pushImage g).map e.hom
  let _ : PreservesLimitsOfSize.{0,0} (pushImage g) := (invAdj g).rightAdjoint_preservesLimits
  apply (isLimitOfPreserves (pushImage g) (limit.isLimit (finiteMuDiagram Yg l))).hom_ext
  intro n
  change (e.hom ≫ integralTateToPush g l) ≫ (pushImage g).map (limit.π (finiteMuDiagram Yg l) n) =
    (coefficientScalar ℤ_[l] Yg c ≫ coefficientToPush ℤ_[l] g ≫ (pushImage g).map e.hom) ≫
      (pushImage g).map (limit.π (finiteMuDiagram Yg l) n)
  let z := (finiteTateBasisIso p (l^n.unop)
          (by exact_mod_cast pow_ne_zero n.unop (NeZero.ne (l : Ω))) (ζ n.unop) (hζ n.unop)).hom
  have hπ : e.hom ≫ limit.π (finiteMuDiagram Yg l) n = (integralAdicCone l Yg).π.app n ≫ z :=
    integralGeometricTateIso_π p l ζ hζ hc n
  rw [Category.assoc, integralTateToPush_π, ← Category.assoc, hπ, Category.assoc]
  simp only [Category.assoc, ← (pushImage g).map_comp e.hom, hπ, (pushImage g).map_comp]
  have hfin := finiteTateBasis_galois K Ω f l σ n.unop (ζ n.unop) (hζ n.unop)
  change z ≫ muProEtaleToPush g (l^n.unop) =
    coefficientScalar (ZMod (l^n.unop)) Yg (c.toZModPow n.unop) ≫
      coefficientToPush (ZMod (l^n.unop)) g ≫ (pushImage g).map z at hfin
  rw [hfin]
  change coefficientChange (PadicInt.toZModPow n.unop) (integralReductionContinuous l n.unop) Yg ≫
      coefficientScalar (ZMod (l^n.unop)) Yg (c.toZModPow n.unop) ≫
        coefficientToPush (ZMod (l^n.unop)) g ≫ (pushImage g).map z = _
  rw [← Category.assoc, ← coefficientChange_scalar, Category.assoc, ← Category.assoc
    (coefficientChange (PadicInt.toZModPow n.unop) (integralReductionContinuous l n.unop) Yg),
    coefficientToPush_change, Category.assoc]
  rfl

omit [IsSepClosure K Ω] [IsSepClosed Ω] [NeZero (l : Ω)] in
private lemma localizationStage_scalar (j : ℕ) (c : ℤ_[l]) :
    (rationalLocalizationCocone l Yg).ι.app j ≫
      coefficientScalar ℚ_[l] Yg (algebraMap ℤ_[l] ℚ_[l] c) =
    coefficientScalar ℤ_[l] Yg c ≫ (rationalLocalizationCocone l Yg).ι.app j := by
  rw [rationalLocalizationCocone_ι, Category.assoc, ← coefficientScalar_mul, mul_comm,
    coefficientScalar_mul, ←Category.assoc, ← coefficientChange_scalar, Category.assoc]

omit [IsSepClosure K Ω] [IsSepClosed Ω] [NeZero (l : Ω)] in
private lemma localizationStage_toPush (g : Yg ⟶ Yg) (j : ℕ) :
    (rationalLocalizationCocone l Yg).ι.app j ≫ coefficientToPush ℚ_[l] g =
      coefficientToPush ℤ_[l] g ≫ (pushImage g).map ((rationalLocalizationCocone l Yg).ι.app j) := by
  rw [rationalLocalizationCocone_ι, Category.assoc, coefficientToPush_scalar,
    ← Category.assoc, coefficientToPush_change, Category.assoc, (pushImage g).map_comp]

/-- The true rational Tate coefficient pullback agrees with the
cyclotomic twist of the ordinary rational coefficient pullback. -/
theorem rationalGeometricTate_galois (σ : Ω ≃ₐ[K] Ω) :
    let e := rationalGeometricTateIso p l ζ hζ hc
    let g := geometricAutomorphism K Ω f σ
    let c := (rationalCyclotomicCharacter K Ω l σ).val
    e.hom ≫ rationalTateToPush g l =
      coefficientScalar ℚ_[l] Yg c ≫ coefficientToPush ℚ_[l] g ≫ (pushImage g).map e.hom := by
  dsimp only
  let e := rationalGeometricTateIso p l ζ hζ hc
  let eI := integralGeometricTateIso p l ζ hζ hc
  let g := geometricAutomorphism K Ω f σ
  let c := (geometricCyclotomicCharacter K Ω l σ).val
  change e.hom ≫ rationalTateToPush g l =
    coefficientScalar ℚ_[l] Yg (algebraMap ℤ_[l] ℚ_[l] c) ≫ coefficientToPush ℚ_[l] g ≫
      (pushImage g).map e.hom
  apply (rationalLocalizationIsColimit l Yg).hom_ext
  intro j
  have hι : (rationalLocalizationCocone l Yg).ι.app j ≫ e.hom =
      eI.hom ≫ colimit.ι (sheafPrimeLocalization Yg l (integralTateSheaf Yg l)) j :=
    rationalGeometricTateIso_ι p l ζ hζ hc j
  rw [← Category.assoc, hι, Category.assoc, rationalTateToPush_ι, ← Category.assoc,
    integralGeometricTate_galois K Ω f l ζ hζ hc σ]
  simp only [Category.assoc]
  rw [← Category.assoc ((rationalLocalizationCocone l Yg).ι.app j),
    localizationStage_scalar, Category.assoc, ← Category.assoc
      ((rationalLocalizationCocone l Yg).ι.app j), localizationStage_toPush,
    Category.assoc]
  change coefficientScalar ℤ_[l] Yg c ≫ coefficientToPush ℤ_[l] g ≫
      (pushImage g).map (eI.hom ≫ colimit.ι (sheafPrimeLocalization Yg l (integralTateSheaf Yg l)) j) =
    coefficientScalar ℤ_[l] Yg c ≫ coefficientToPush ℤ_[l] g ≫
      (pushImage g).map ((rationalLocalizationCocone l Yg).ι.app j) ≫ (pushImage g).map e.hom
  rw [← (pushImage g).map_comp ((rationalLocalizationCocone l Yg).ι.app j) e.hom, hι]

/-- The actual integral Tate cohomology action in every degree. -/
theorem integralGeometricTateCohomology_galois (σ : Ω ≃ₐ[K] Ω) (n : ℕ)
    (x : (Yg).EllAdicCohomology l n) :
    let e := integralGeometricTateIso p l ζ hζ hc
    integralTateCohomPullback (geometricAutomorphism K Ω f σ) l n
        (Sheaf.H.map e.hom n x) =
      Sheaf.H.map e.hom n ((geometricCyclotomicCharacter K Ω l σ).val •
        geometricCohomologyRepresentation K Ω f ℤ_[l] n σ x) :=
  cohomologyOfScalarComparison (geometricAutomorphism K Ω f σ) ℤ_[l]
    (integralGeometricTateIso p l ζ hζ hc)
    (integralTateToPush (geometricAutomorphism K Ω f σ) l)
    (geometricCyclotomicCharacter K Ω l σ).val
    (integralGeometricTate_galois K Ω f l ζ hζ hc σ) n x

/-- The rational geometric Tate cohomology comparison in every degree. -/
theorem rationalGeometricTateCohomology_galois (σ : Ω ≃ₐ[K] Ω) (n : ℕ)
    (x : RationalEllAdicCohomology Yg l n) :
    let e := rationalGeometricTateIso p l ζ hζ hc
    rationalTateCohomPullback (geometricAutomorphism K Ω f σ) l n
        (Sheaf.H.map e.hom n x) =
      Sheaf.H.map e.hom n (twistedGeometricCohomology K Ω f l n 1 σ x) := by
  let g := geometricAutomorphism K Ω f σ
  let c := (rationalCyclotomicCharacter K Ω l σ).val
  have htw : twistedGeometricCohomology K Ω f l n 1 σ x =
      c • cohomPullback ℚ_[l] g n x := by
    change (((rationalCyclotomicCharacter K Ω l σ)^ (1 : ℤ) : ℚ_[l]ˣ) : ℚ_[l]) •
      cohomPullback ℚ_[l] g n x = _
    rw [zpow_one]
  dsimp only
  rw [htw]
  exact cohomologyOfScalarComparison g ℚ_[l] (rationalGeometricTateIso p l ζ hζ hc)
    (rationalTateToPush g l) c (rationalGeometricTate_galois K Ω f l ζ hζ hc σ) n x

/-- Class invariance in the existing scalar model is precisely invariance
under the action on genuine rational Tate cohomology. -/
theorem geometricTateInvariant_iff (n : ℕ) (x : RationalEllAdicCohomology Yg l n) :
    x ∈ geometricTateInvariants K Ω f l n 1 ↔
      ∀ σ : Ω ≃ₐ[K] Ω,
        rationalTateCohomPullback (geometricAutomorphism K Ω f σ) l n
            (Sheaf.H.map (rationalGeometricTateIso p l ζ hζ hc).hom n x) =
          Sheaf.H.map (rationalGeometricTateIso p l ζ hζ hc).hom n x := by
  rw [Representation.mem_invariants]
  let e := rationalGeometricTateIso p l ζ hζ hc
  constructor
  · intro h σ
    rw [rationalGeometricTateCohomology_galois K Ω f l ζ hζ hc σ n x, h σ]
  · intro h σ
    have hh := h σ
    rw [rationalGeometricTateCohomology_galois K Ω f l ζ hζ hc σ n x] at hh
    change Sheaf.H.map e.hom n (twistedGeometricCohomology K Ω f l n 1 σ x) =
      Sheaf.H.map e.hom n x at hh
    have hh' := congrArg (Sheaf.H.map e.inv n) hh
    simpa only [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply] using hh'


end Galois

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
