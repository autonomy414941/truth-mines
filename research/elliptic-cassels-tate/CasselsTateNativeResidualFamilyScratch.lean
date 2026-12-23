import CasselsTateScalarChoiceInvarianceScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateNativeResidualFamilyScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction Filter
open CasselsWeierstrassCompletionTwistScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsCompletionScalarInflationScratch CasselsActualCompletionLineClassScratch
open CasselsGeometricLocalResidualScratch CasselsGeometricLineFiniteSupportBaseScratch
open CasselsTateScalarChoiceInvarianceScratch CasselsGlobalBrauerReciprocityScratch
open CasselsRelativeBrauerSemilinearScratch CasselsTwistedLineCochainScratch
open CasselsDirectPadicBrauerLocalizationScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsArchBrauerCanonicalEvaluationScratch
open CasselsRationalCircleTorsionScratch
open scoped BigOperators

attribute [local instance] completionAlg

private theorem existsUnique_pi {I : Type} {A : I → Type} {p : ∀ i, A i → Prop}
    (h : ∀ i, ∃! x, p i x) : ∃! x : ∀ i, A i, ∀ i, p i (x i) := by
  let r (i : I) := (ExistsUnique.exists (h i)).choose
  have hr (i : I) : p i (r i) := (ExistsUnique.exists (h i)).choose_spec
  exact ⟨r,hr,fun s hs => funext (fun i => (h i).unique (hs i) (hr i))⟩

private theorem support_finite_of_finPart {K X : Type} [Field K] [NumberField K] [Zero X]
    (j : Place K → X) (hf : ∀ᶠ v : FinPlace K in cofinite, j (.fin v) = 0) :
    (Function.support j).Finite := by
  have h : (Function.support (fun v : FinPlace K => j (.fin v))).Finite := eventually_cofinite.mp hf
  refine ((h.image Place.fin).union (Set.finite_range Place.inf)).subset ?_
  intro v hv
  cases v with
  | fin v => exact Or.inl (Set.mem_image_of_mem Place.fin hv)
  | inf v => exact Or.inr ⟨v,rfl⟩

section Native

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "G" => Gal(L/K)

def IsResidualAt (a : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a))
    (w : Place L) (r : placeScalarSource (K := K) (w := w)) : Prop :=
  let σ := completionAutHom (K := K) w
  let A := localCocycle W a w
  let B := twistUnitRep W σ A
  let F : cocycles₂ B := completionLineCocycle W w a f
  ((groupCohomology.functor ℤ (stabilizer G w) 2).map (scalarCoefficient W σ A)) r =
    H2π B F

theorem exists_unique_residual_at
    (a b : PointCocycle W (MonoidHom.id G)) (w : Place L)
    (ha : hasLocalTwistedPoint W a w) (hb : hasLocalTwistedPoint W b w)
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t : G → G → Lˣ)
    (hf : ∀ g h, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a b g h /
      Units.map (algebraMap L (W.baseChange L).FunctionField).toMonoidHom (t g h))) :
    ∃! z : placeScalarSource (K := K) (w := w), IsResidualAt W a f w z :=
  exists_unique_completion_line_class W w (v := w.comap (algebraMap K L)) rfl a b ha hb f t hf

theorem exists_unique_residual_family (a b : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a))
    (ha : ∀ w : Place L, hasLocalTwistedPoint W a w)
    (hb : ∀ w : Place L, hasLocalTwistedPoint W b w)
    (t : G → G → Lˣ)
    (hf : ∀ g h, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a b g h /
      Units.map (algebraMap L (W.baseChange L).FunctionField).toMonoidHom (t g h)))
    (w : Place K → Place L) :
    let T (v : Place K) := placeScalarSource (K := K) (w := w v)
    let P (v : Place K) : T v → Prop := IsResidualAt W a f (w v)
    ∃! r : ∀ v, T v, ∀ v, P v (r v) := by
  exact existsUnique_pi (fun v => exists_unique_residual_at W a b (w v)
    (ha (w v)) (hb (w v)) f t hf)

end Native

private def pullNormalizer {A B : ModuleCat ℤ} (u : A ⟶ B)
    (j : B →+ rationalModIntegers) : A →+ rationalModIntegers :=
  j.comp u.hom.toAddMonoidHom

section Actual

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (hKL : K ≤ L) [(GKrel K L).Normal] (lift : ArchLift hKL)

private structure NativePlaceKit (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [IsGalois K L] where
  w : Place L
  N : placeScalarSource (K := K) (w := w) →+ rationalModIntegers

private def pointedNormalizer {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    letI := incAlg hKL
    letI := galoisRel hKL
    placeScalarSource (K := K) (w := Place.fin (finPlace L ι)) →+ rationalModIntegers := by
  letI := incAlg hKL
  letI := galoisRel hKL
  let w := (Place.fin (finPlace L ι))
  let v := (Place.fin (finPlace K ι))
  let h : w.comap (algebraMap K L) = v := completionsOver ι hKL
  let A := placeScalarSource (K := K) (w := w)
  let C := completionRelativeSource ι hKL
  have E : A ≅ C := completionScalarTransport h
  exact pullNormalizer E.hom (pointedCompletionInvariant ι hKL)

private def infiniteNormalizer (v : NumberField.InfinitePlace K) :
    letI := incAlg hKL
    letI := galoisRel hKL
    placeScalarSource (K := K) (w := Place.inf (lift v).val) →+ rationalModIntegers := by
  letI := incAlg hKL
  letI := galoisRel hKL
  let h := (lift v).prop
  letI := Place.mapAlgebra (inc hKL) h
  exact pullNormalizer (completionScalarTransport h).hom (archRelativeInvariant h).toAdditive

private def nativePlaceKit :
    letI := incAlg hKL
    letI := galoisRel hKL
    Place K → NativePlaceKit K L :=
  letI := incAlg hKL
  letI := galoisRel hKL
  fun v => match v with
  | .fin v => ⟨Place.fin (finPlace L (pointAt v)),pointedNormalizer hKL (pointAt v)⟩
  | .inf v => ⟨Place.inf (lift v).val,infiniteNormalizer hKL lift v⟩

def nativeUpperPlace (v : Place K) : Place L :=
  letI := incAlg hKL
  letI := galoisRel hKL
  (nativePlaceKit hKL lift v).w

theorem nativeUpperPlace_eq (v : Place K) :
    nativeUpperPlace hKL lift v = upperPlace hKL lift v := by cases v <;> rfl

abbrev NativeScalarAt (v : Place K) :=
  letI := incAlg hKL
  letI := galoisRel hKL
  placeScalarSource (K := K) (w := nativeUpperPlace hKL lift v)

abbrev NativeScalarFamily := ∀ v : Place K, NativeScalarAt hKL lift v

/-- Normalize the actual decomposition-group class at its completion. -/
def normalizeNative (v : Place K) : NativeScalarAt hKL lift v →+ rationalModIntegers :=
  letI := incAlg hKL
  letI := galoisRel hKL
  (nativePlaceKit hKL lift v).N

abbrev nativeValues (r : NativeScalarFamily hKL lift) : Place K → rationalModIntegers :=
  fun v => normalizeNative hKL lift v (r v)

def IsResidualFamily (W : WeierstrassCurve.Affine K) [W.IsElliptic] :
    letI := incAlg hKL
    letI := galoisRel hKL
    (a : PointCocycle W (MonoidHom.id Gal(L/K))) →
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(L/K)) a)) →
    NativeScalarFamily hKL lift → Prop :=
  letI := incAlg hKL
  letI := galoisRel hKL
  fun a f r => ∀ v, IsResidualAt W a f (nativeUpperPlace hKL lift v) (r v)

def GoodAtFin (v : FinPlace K) (r : NativeScalarFamily hKL lift) : Prop :=
  r (Place.fin v) = 0

theorem finite_support_of_goodAtFin (r : NativeScalarFamily hKL lift)
    (h : ∀ᶠ v : FinPlace K in cofinite, GoodAtFin hKL lift v r) :
    (Function.support (nativeValues hKL lift r)).Finite :=
  support_finite_of_finPart _ (h.mono (fun v hv => by
    let N := normalizeNative hKL lift (Place.fin v)
    exact (congrArg N hv).trans (map_zero N)))

theorem actual_residual_goodAtFin
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r : NativeScalarFamily hKL lift) :
    letI := incAlg hKL
    letI := galoisRel hKL
    ∀ (a : PointCocycle W (MonoidHom.id Gal(L/K)))
      (f : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(L/K)) a)),
      IsResidualFamily hKL lift W a f r →
      ∀ᶠ v : FinPlace K in cofinite, GoodAtFin hKL lift v r := by
  letI := incAlg hKL
  letI := galoisRel hKL
  intro a f hr
  refine (geometric_line_eventually_base_relative_zero W a f).mono ?_
  intro v hv
  let w := finPlace L (pointAt v)
  have hw : w.comap (algebraMap K L) = v :=
    (comap_finPlace (pointAt v) hKL).trans (finPlace_pointAt v)
  have hV : LocalLineRelativeVanishes W w a f := hv ⟨w,hw⟩
  have hV' (u : Place L) (hu : u = Place.fin w)
      (z : placeScalarSource (K := K) (w := u)) (hz : IsResidualAt W a f u z) : z = 0 := by
    subst u
    exact hV z hz
  have heq : nativeUpperPlace hKL lift (Place.fin v) = Place.fin w :=
    nativeUpperPlace_eq hKL lift (Place.fin v)
  exact hV' _ heq (r (Place.fin v)) (hr (Place.fin v))

theorem actual_residual_normalization_finite_support
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r : NativeScalarFamily hKL lift) :
    letI := incAlg hKL
    letI := galoisRel hKL
    ∀ (a : PointCocycle W (MonoidHom.id Gal(L/K)))
      (f : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(L/K)) a)),
      IsResidualFamily hKL lift W a f r →
      (Function.support (nativeValues hKL lift r)).Finite :=
  fun a f hr => finite_support_of_goodAtFin hKL lift r
    (actual_residual_goodAtFin hKL lift W r a f hr)

#print axioms exists_unique_residual_family
#print axioms actual_residual_normalization_finite_support

end Actual

end CasselsTateNativeResidualFamilyScratch
