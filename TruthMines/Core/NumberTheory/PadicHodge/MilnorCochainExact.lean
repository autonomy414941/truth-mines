module

public import TruthMines.Core.NumberTheory.PadicHodge.SequentialCochainComplex

/-!
# The Milnor short exact sequence in every degree

For a countable tower of actual cochain complexes with degreewise
surjective transitions, the compatible-sequence complex has the
Milnor exact sequence in positive degrees, and the degree-zero
comparison is an isomorphism. The connecting map is the native
long exact homology connecting homomorphism, factored through the
usual model of the first derived inverse limit.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory Limits HomologicalComplex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k]
variable (C : ℕ → CochainComplex (ModuleCat k) ℕ)
variable (t : ∀ m, C (m+1) ⟶ C m)

abbrev homologyStageModules (n m : ℕ) : Type := ((C m).homology n : Type)

abbrev homologyStageTransition (n m : ℕ) :
    homologyStageModules C n (m+1) →ₗ[k] homologyStageModules C n m :=
  (homologyMap (t m) n).hom

abbrev compatibleHomologyTerms (n : ℕ) :=
  compatibleSequences (homologyStageModules C n) (homologyStageTransition C t n)

theorem productCochainHomologyDifference (n : ℕ)
    (x : (productCochainComplex C).homology n) :
    productCochainHomologyEquiv C n (homologyMap (productCochainDifference C t) n x) =
      sequenceDifference _ (homologyStageTransition C t n) (productCochainHomologyEquiv C n x) :=
  funext fun m => productCochainHomologyDifference_coordinate C t n m x

/-- The natural map from homology of the compatible complex to
compatible stage homology classes. -/
def milnorProjection (n : ℕ) :
    ((compatibleCochainComplex C t).homology n : Type) →ₗ[k] compatibleHomologyTerms C t n :=
  ((productCochainHomologyEquiv C n).toLinearMap.comp
    (homologyMap (compatibleCochainInclusion C t) n).hom).codRestrict
      (compatibleHomologyTerms C t n) (fun x => by
        have hzero : homologyMap (productCochainDifference C t) n
            (homologyMap (compatibleCochainInclusion C t) n x) = 0 := by
          have h : compatibleCochainInclusion C t ≫ productCochainDifference C t = 0 :=
            (sequentialCochainShortComplex C t).zero
          have hz := congrArg (fun f : compatibleCochainComplex C t ⟶ productCochainComplex C =>
            homologyMap f n) h
          rw [homologyMap_comp, homologyMap_zero] at hz
          exact congr($hz x)
        have hz := productCochainHomologyDifference C t n
          (homologyMap (compatibleCochainInclusion C t) n x)
        rw [hzero, map_zero] at hz
        change productCochainHomologyEquiv C n
          (homologyMap (compatibleCochainInclusion C t) n x) ∈
          compatibleSequences _ (homologyStageTransition C t n)
        rw [← sequenceDifference_ker]
        exact hz.symm)

@[simp] theorem milnorProjection_coordinate (n m : ℕ)
    (x : (compatibleCochainComplex C t).homology n) :
    (milnorProjection C t n x).val m = homologyMap (compatibleCochainProjection C t m) n x := by
  change productCochainHomologyEquiv C n
    (homologyMap (compatibleCochainInclusion C t) n x) m = _
  rw [productCochainHomologyEquiv_apply]
  have h := congrArg (fun f : compatibleCochainComplex C t ⟶ C m => homologyMap f n)
    (compatibleCochainInclusion_projection C t m)
  rw [homologyMap_comp] at h
  exact congr($h x)

variable (ht : ∀ m n, Function.Surjective ((t m).f n))

include ht in
/-- Surjectivity follows from exactness at the product homology
in the native long exact sequence. -/
theorem milnorProjection_surjective (n : ℕ) :
    Function.Surjective (milnorProjection C t n) := by
  intro y
  let e := productCochainHomologyEquiv C n
  let x := e.symm y.val
  have hx : homologyMap (productCochainDifference C t) n x = 0 := by
    apply e.injective
    rw [map_zero]
    change productCochainHomologyEquiv C n (homologyMap (productCochainDifference C t) n x) = 0
    rw [productCochainHomologyDifference]
    change sequenceDifference _ (homologyStageTransition C t n) (e (e.symm y.val)) = 0
    rw [LinearEquiv.apply_symm_apply, ← LinearMap.mem_ker, sequenceDifference_ker]
    exact y.prop
  obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((sequentialCochainShortExact C t ht).homology_exact₂ n) x hx
  refine ⟨z,Subtype.ext ?_⟩
  change e (homologyMap (compatibleCochainInclusion C t) n z) = y.val
  change homologyMap (compatibleCochainInclusion C t) n z = x at hz
  rw [hz]
  exact e.apply_symm_apply y.val

/-- The connecting homomorphism before quotienting by the image of
the difference map. -/
def milnorConnectingRaw (n : ℕ) :
    (∀ m, homologyStageModules C n m) →ₗ[k]
      ((compatibleCochainComplex C t).homology (n+1) : Type) :=
  ((sequentialCochainShortExact C t ht).δ n (n+1) rfl).hom.comp
    (productCochainHomologyEquiv C n).symm.toLinearMap

theorem milnorConnectingRaw_difference (n : ℕ) (a : ∀ m, homologyStageModules C n m) :
    milnorConnectingRaw C t ht n (sequenceDifference _ (homologyStageTransition C t n) a) = 0 := by
  let e := productCochainHomologyEquiv C n
  have h : e.symm (sequenceDifference _ (homologyStageTransition C t n) a) =
      homologyMap (productCochainDifference C t) n (e.symm a) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = productCochainHomologyEquiv C n
      (homologyMap (productCochainDifference C t) n (e.symm a))
    rw [productCochainHomologyDifference]
    change _ = sequenceDifference _ (homologyStageTransition C t n) (e (e.symm a))
    rw [LinearEquiv.apply_symm_apply]
  change (sequentialCochainShortExact C t ht).δ n (n+1) rfl
    (e.symm (sequenceDifference _ (homologyStageTransition C t n) a)) = 0
  rw [h]
  exact congr($((sequentialCochainShortExact C t ht).comp_δ n (n+1) rfl) (e.symm a))

/-- The Milnor injection from the standard countable first derived
inverse limit of the preceding stage homology. -/
def milnorInclusion (n : ℕ) :
    sequenceLimOne _ (homologyStageTransition C t n) →ₗ[k]
      ((compatibleCochainComplex C t).homology (n+1) : Type) :=
  (sequenceDifference _ (homologyStageTransition C t n)).range.liftQ
    (milnorConnectingRaw C t ht n) (by
      rintro _ ⟨a,rfl⟩
      exact milnorConnectingRaw_difference C t ht n a)

@[simp] theorem milnorInclusion_mk (n : ℕ) (a : ∀ m, homologyStageModules C n m) :
    milnorInclusion C t ht n ((sequenceDifference _ (homologyStageTransition C t n)).range.mkQ a) =
      milnorConnectingRaw C t ht n a := rfl

theorem milnorInclusion_injective (n : ℕ) :
    Function.Injective (milnorInclusion C t ht n) := by
  intro a b hab
  obtain ⟨u,rfl⟩ := (sequenceDifference _ (homologyStageTransition C t n)).range.mkQ_surjective a
  obtain ⟨v,rfl⟩ := (sequenceDifference _ (homologyStageTransition C t n)).range.mkQ_surjective b
  have hzero : milnorConnectingRaw C t ht n (u-v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hab
  let e := productCochainHomologyEquiv C n
  change (sequentialCochainShortExact C t ht).δ n (n+1) rfl (e.symm (u-v)) = 0 at hzero
  obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((sequentialCochainShortExact C t ht).homology_exact₃ n (n+1) rfl) (e.symm (u-v)) hzero
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨e z,?_⟩
  change homologyMap (productCochainDifference C t) n z = e.symm (u-v) at hz
  rw [← productCochainHomologyDifference, hz]
  exact e.apply_symm_apply (u-v)

theorem milnorProjection_inclusion (n : ℕ) (x : sequenceLimOne _ (homologyStageTransition C t n)) :
    milnorProjection C t (n+1) (milnorInclusion C t ht n x) = 0 := by
  obtain ⟨a,rfl⟩ := (sequenceDifference _ (homologyStageTransition C t n)).range.mkQ_surjective x
  apply Subtype.ext
  change productCochainHomologyEquiv C (n+1)
    (homologyMap (compatibleCochainInclusion C t) (n+1)
      ((sequentialCochainShortExact C t ht).δ n (n+1) rfl
        ((productCochainHomologyEquiv C n).symm a))) = 0
  have h := congr($((sequentialCochainShortExact C t ht).δ_comp n (n+1) rfl)
    ((productCochainHomologyEquiv C n).symm a))
  change homologyMap (compatibleCochainInclusion C t) (n+1)
      ((sequentialCochainShortExact C t ht).δ n (n+1) rfl
        ((productCochainHomologyEquiv C n).symm a)) = 0 at h
  rw [h,map_zero]

/-- The standard Milnor sequence in degree n+1, using the actual
homology modules and actual compatible stage classes. -/
def milnorShortComplex (n : ℕ) : ShortComplex (ModuleCat k) :=
  ShortComplex.moduleCatMk (milnorInclusion C t ht n) (milnorProjection C t (n+1)) (by
    apply LinearMap.ext
    intro x
    exact milnorProjection_inclusion C t ht n x)

/-- The native Milnor short sequence is exact in every positive degree. -/
theorem milnorShortExact (n : ℕ) : (milnorShortComplex C t ht n).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).2 (milnorInclusion_injective C t ht n)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (milnorProjection_surjective C t ht (n+1))
  exact := (ShortComplex.moduleCat_exact_iff _).2 (by
    intro x hx
    change milnorProjection C t (n+1) x = 0 at hx
    have hz : homologyMap (compatibleCochainInclusion C t) (n+1) x = 0 := by
      apply (productCochainHomologyEquiv C (n+1)).injective
      rw [map_zero]
      exact congrArg Subtype.val hx
    obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      ((sequentialCochainShortExact C t ht).homology_exact₁ n (n+1) rfl) x hz
    refine ⟨(sequenceDifference _ (homologyStageTransition C t n)).range.mkQ
      (productCochainHomologyEquiv C n y),?_⟩
    change milnorInclusion C t ht n ((sequenceDifference _ (homologyStageTransition C t n)).range.mkQ
      (productCochainHomologyEquiv C n y)) = x
    rw [milnorInclusion_mk]
    change (sequentialCochainShortExact C t ht).δ n (n+1) rfl
      ((productCochainHomologyEquiv C n).symm (productCochainHomologyEquiv C n y)) = x
    rw [LinearEquiv.symm_apply_apply]
    exact hy)

/-- Degree zero has no preceding obstruction. -/
def milnorZeroEquiv :
    ((compatibleCochainComplex C t).homology 0 : Type) ≃ₗ[k] compatibleHomologyTerms C t 0 :=
  LinearEquiv.ofBijective (milnorProjection C t 0) ⟨by
    have : Mono (compatibleCochainInclusion C t) :=
      (sequentialCochainShortExact C t ht).mono_f
    have hm := HomologicalComplex.mono_homologyMap_of_mono_of_not_rel
      (compatibleCochainInclusion C t) 0 (by intro i h; change i + 1 = 0 at h; omega)
    intro x y hxy
    apply (ModuleCat.mono_iff_injective _).1 hm
    apply (productCochainHomologyEquiv C 0).injective
    exact congrArg Subtype.val hxy,
    milnorProjection_surjective C t ht 0⟩

/-- When the preceding homology tower is Mittag-Leffler, its
first derived inverse limit vanishes and the canonical map is
an isomorphism. -/
def milnorMittagLefflerEquiv (n : ℕ)
    (hML : (sequenceTypeFunctor _ (homologyStageTransition C t n)).IsMittagLeffler) :
    ((compatibleCochainComplex C t).homology (n+1) : Type) ≃ₗ[k]
      compatibleHomologyTerms C t (n+1) :=
  LinearEquiv.ofBijective (milnorProjection C t (n+1)) ⟨by
    intro x y hxy
    have hzero : milnorProjection C t (n+1) (x-y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hxy
    obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (milnorShortExact C t ht n).exact (x-y) hzero
    let : Subsingleton (sequenceLimOne _ (homologyStageTransition C t n)) :=
      sequenceLimOne_subsingleton_of_mittagLeffler _ _ hML
    let z' : sequenceLimOne _ (homologyStageTransition C t n) := z
    have hz0 : z' = 0 := Subsingleton.elim _ _
    change milnorInclusion C t ht n z' = x-y at hz
    rw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm,
    milnorProjection_surjective C t ht (n+1)⟩

end TruthMines.Core.NumberTheory.PadicHodge
