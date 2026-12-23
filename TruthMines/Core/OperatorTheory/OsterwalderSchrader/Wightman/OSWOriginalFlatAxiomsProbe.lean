import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWOriginalFlatInputExtensionProbe

noncomputable section
open Filter Module
open scoped Topology ContDiff SchwartzMap NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWOriginalFlatInput

private abbrev Slots (n : ℕ) := Fin n → Euclidean4

private theorem collisionFlat_linear_pull {n : ℕ} {f g : Test n}
    (hf : CollisionFlat f) (L : Slots n →L[ℝ] Slots n)
    (hL : ∀ x, (∃ i j : Fin n, i ≠ j ∧ x i = x j) →
      ∃ i j : Fin n, i ≠ j ∧ L x i = L x j)
    (he : (g : Slots n → ℂ) = (f : Slots n → ℂ) ∘ L) :
    CollisionFlat g := by
  intro x hx
  obtain ⟨h₀,hD⟩ := hf (L x) (hL x hx)
  refine ⟨(congrFun he x).trans h₀,fun j => ?_⟩
  rw [he,L.iteratedFDeriv_comp_right (f := (f : Slots n → ℂ)) f.smooth' x (i := j) (by simp),hD]
  ext v
  simp

theorem collisionFlat_rotation {n : ℕ} {f : Test n} (hf : CollisionFlat f)
    (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) :
    CollisionFlat (rotateTest n R f) := by
  let L := ContinuousLinearMap.pi fun i : Fin n =>
    R.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
  apply collisionFlat_linear_pull hf L
  · rintro x ⟨i,j,hij,hx⟩
    exact ⟨i,j,hij,congrArg R hx⟩
  · funext x
    exact rotateTest_apply n R f x

theorem collisionFlat_permutation {n : ℕ} {f : Test n} (hf : CollisionFlat f)
    (p : Equiv.Perm (Fin n)) :
    CollisionFlat (permutationTest n p f) := by
  let L : Slots n →L[ℝ] Slots n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (p.symm i)
  apply collisionFlat_linear_pull hf L
  · rintro x ⟨i,j,hij,hx⟩
    refine ⟨p i,p j, p.injective.ne hij,?_⟩
    change x (p.symm (p i)) = x (p.symm (p j))
    simpa using hx
  · funext x
    exact permutationTest_apply n p f x

private theorem translationTest_as_sub {n : ℕ} (a : Euclidean4) (f : Test n) :
    (translationTest n a f : Slots n → ℂ) = fun x => f (x - fun _ => -a) := by
  funext x
  rw [translationTest_apply]
  apply congrArg f
  funext i
  change x i + a = x i - -a
  rw [sub_neg_eq_add]

theorem collisionFlat_translation {n : ℕ} {f : Test n} (hf : CollisionFlat f) (a : Euclidean4) :
    CollisionFlat (translationTest n a f) := by
  intro x hx
  let z : Slots n := x - fun _ => -a
  have hz : ∃ i j : Fin n, i ≠ j ∧ z i = z j := by
    obtain ⟨i,j,hij,hx⟩ := hx
    exact ⟨i,j,hij,congrArg (fun u : Euclidean4 => u - -a) hx⟩
  obtain ⟨h₀,hD⟩ := hf z hz
  refine ⟨(congrFun (translationTest_as_sub a f) x).trans h₀,fun j => ?_⟩
  rw [translationTest_as_sub,iteratedFDeriv_comp_sub]
  exact hD j

theorem spatial_translationTest_positiveOrdered {n : ℕ} {f : Test n}
    (hf : PositiveOrdered f) (a : Euclidean4) (ha : a 0 = 0) :
    PositiveOrdered (translationTest n a f) := by
  intro x hx
  let z : Slots n := x - fun _ => -a
  have hz (j : Fin n) : z j 0 = x j 0 := by
    change (x j - -a) 0 = x j 0
    rw [sub_neg_eq_add]
    simp [PiLp.add_apply,ha]
  have hno : ¬ PositiveTimeChamber z := by
    intro hZ
    apply hx
    unfold PositiveTimeChamber at hZ ⊢
    simpa only [hz] using hZ
  obtain ⟨h₀,hD⟩ := hf z hno
  refine ⟨(congrFun (translationTest_as_sub a f) x).trans h₀,fun j => ?_⟩
  rw [translationTest_as_sub,iteratedFDeriv_comp_sub]
  exact hD j

private theorem positiveOrdered_collisionFlat {n : ℕ} {f : Test n} (hf : PositiveOrdered f) :
    CollisionFlat f := by
  rintro x ⟨i,j,hij,hx⟩
  apply hf x
  intro h
  exact hij (h.2.injective (congrArg (fun y : Euclidean4 => y 0) hx))

private theorem collisionFlat_reflectedAdjoint {n : ℕ} {f : Test n}
    (hf : CollisionFlat f) (θ : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) :
    CollisionFlat (reflectedAdjoint θ f) := by
  intro x hx
  let g := rotateTest n θ (permutationTest n Fin.revPerm f)
  obtain ⟨h₀,hD⟩ := collisionFlat_rotation (collisionFlat_permutation hf Fin.revPerm) θ x hx
  have he : (reflectedAdjoint θ f : Slots n → ℂ) =
      Complex.conjCLE.toContinuousLinearMap ∘ (g : Slots n → ℂ) := by
    funext x
    rfl
  refine ⟨(congrFun he x).trans ?_,fun j => ?_⟩
  · change Complex.conjCLE.toContinuousLinearMap (g x) = 0
    rw [show g x = 0 from h₀,map_zero]
  · rw [he,Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
      (f := (g : Slots n → ℂ)) g.smooth'.contDiffAt (by simp),show iteratedFDeriv ℝ j (g : Slots n → ℂ) x = 0 from hD j]
    ext v
    simp

/-- Agreement is required only on the original zero-diagonal tests, not
on ambient representatives of contact terms. -/
def SameOnFlat (F G : ScalarFamily) : Prop :=
  ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f → F n w f = G n w f

private theorem pair_eq_of_sameOnFlat {F G : ScalarFamily} (e : SameOnFlat F G)
    (p q : TestPolynomial PUnit) : schwingerPair F p q = schwingerPair G p q := by
  rw [schwingerPair_eq_sum,schwingerPair_eq_sum]
  simp only [Finsupp.sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  unfold schwingerKernel
  rw [e _ _ _ (reflectedTestPair_collisionFlat x.future y.future)]

/-- Every component of the original real analytic E0-prime/E1/E2
input is invariant under the choice of ambient Schwartz representative. -/
theorem ScalarOSAnalyticInput_congr {F G : ScalarFamily} (e : SameOnFlat F G)
    (h : ScalarOSAnalyticInput F) : ScalarOSAnalyticInput G := by
  refine ⟨?_,?_,?_,?_,⟨?_,?_⟩⟩
  · intro w f
    have hf : CollisionFlat f := by rintro x ⟨i,_,_,_⟩; exact Fin.elim0 i
    rw [← e 0 w f hf]
    exact h.normalized w f
  · obtain ⟨s,A,b,hs,hA,hb,hB⟩ := h.linear_growth
    refine ⟨s,A,b,hs,hA,hb,fun n w f hf => ?_⟩
    rw [←e n w f hf]
    exact hB n w f hf
  · intro n w f hf a
    rw [← e n w f hf, ←e n w (translationTest n a f) (collisionFlat_translation hf a)]
    exact h.translations n w f hf a
  · intro n w f hf R hR
    rw [← e n w f hf, ←e n w (rotateTest n R f) (collisionFlat_rotation hf R)]
    exact h.rotations n w f hf R hR
  · intro p q
    rw [← pair_eq_of_sameOnFlat e q p,← pair_eq_of_sameOnFlat e p q]
    exact h.reflected.hermitian p q
  · intro p
    rw [← pair_eq_of_sameOnFlat e p p]
    exact h.reflected.nonnegative p

private theorem clusterMoment_eq_of_sameOnFlat {F G : ScalarFamily} (e : SameOnFlat F G)
    (x y : PositiveWord PUnit) (a : Euclidean4) (ha : a 0 = 0) :
    reflectedSpatialClusterMoment F x y a = reflectedSpatialClusterMoment G x y a := by
  unfold reflectedSpatialClusterMoment
  rw [e _ _ _ (reflectedTestPair_collisionFlat x.future (spatial_translationTest_positiveOrdered y.future a ha)),
      e _ _ _ (collisionFlat_reflectedAdjoint (positiveOrdered_collisionFlat x.future) timeFlip),
      e _ _ _ (positiveOrdered_collisionFlat y.future)]

abbrev Realization {F : ScalarFamily} (h : ReflectedOSTimeData F) :=
  FormDomain.PhysicalHilbert (schwingerForm F h.reflected)

abbrev quant {F : ScalarFamily} (h : ReflectedOSTimeData F) :
    TestPolynomial PUnit →ₗ[ℂ] Realization h :=
  FormDomain.quantize (schwingerForm F h.reflected)

/-- Identical original tests give precisely unitarily equivalent OS
quotients and the same time operators and distinguished vacuum.
Contact terms are invisible before taking a Wightman boundary. -/
theorem intrinsic_equiv_of_sameOnFlat {F G : ScalarFamily} (e : SameOnFlat F G)
    (dF : ReflectedOSTimeData F) (dG : ReflectedOSTimeData G) :
    ∃ U : Realization dF ≃ₗᵢ[ℂ] Realization dG,
      (∀ p : TestPolynomial PUnit, U (quant dF p) = quant dG p) ∧
      U (intrinsicVacuum dF) = intrinsicVacuum dG ∧
      ∀ (t : ℝ≥0) (x : Realization dF), U (intrinsicT dF t x) = intrinsicT dG t (U x) := by
  let qF := quant dF
  let qG := quant dG
  have hdF : DenseRange qF := FormDomain.denseRange_quantize _
  have hdG : DenseRange qG := FormDomain.denseRange_quantize _
  have hN (p : TestPolynomial PUnit) : ‖qG p‖ = ‖qF p‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (qG p),norm_eq_sqrt_re_inner (𝕜 := ℂ) (qF p)]
    change √(inner ℂ (FormDomain.quantize (schwingerForm G dG.reflected) p)
      (FormDomain.quantize (schwingerForm G dG.reflected) p)).re =
      √(inner ℂ (FormDomain.quantize (schwingerForm F dF.reflected) p)
      (FormDomain.quantize (schwingerForm F dF.reflected) p)).re
    rw [FormDomain.inner_quantize, FormDomain.inner_quantize]
    exact congrArg (fun z : ℂ => Real.sqrt z.re) (pair_eq_of_sameOnFlat e p p).symm
  let U := (LinearEquiv.refl ℂ (TestPolynomial PUnit)).extendOfIsometry qF qG hdF hdG hN
  have hU (p : TestPolynomial PUnit) : U (qF p) = qG p :=
    (LinearEquiv.refl ℂ (TestPolynomial PUnit)).extendOfIsometry_eq qF qG hdF hdG hN p
  refine ⟨U,hU,hU (Finsupp.single (vacuumWord PUnit) 1),fun t x => ?_⟩
  have hEq : (fun y => U (intrinsicT dF t y)) = fun y => intrinsicT dG t (U y) := by
    apply hdF.equalizer (U.continuous.comp (intrinsicT dF t).continuous)
      ((intrinsicT dG t).continuous.comp U.continuous)
    funext p
    change U (intrinsicT dF t (qF p)) = intrinsicT dG t (U (qF p))
    rw [show intrinsicT dF t (qF p) = qF (advancePolynomial t p) from intrinsicT_q dF t p,
      hU, hU]
    exact (intrinsicT_q dG t p).symm
  exact congrFun hEq x

/-- The full original corrected OS input and its genuine cluster
moment are insensitive to coincident-contact distributions. -/
theorem CorrectedScalarOSAxioms_congr {F G : ScalarFamily} (e : SameOnFlat F G)
    (h : CorrectedScalarOSAxioms F) : CorrectedScalarOSAxioms G := by
  have hA := ScalarOSAnalyticInput_congr e h.analyticInput
  refine ⟨hA.normalized,hA.linear_growth,hA.translations,hA.rotations,hA.reflected,?_,?_⟩
  · intro n w f hf p
    rw [←e n w f hf, ←e n (w ∘ p) (permutationTest n p f) (collisionFlat_permutation hf p)]
    exact h.permutations n w f hf p
  · intro x y a ha hne
    have he : (fun r : ℝ => reflectedSpatialClusterMoment F x y (r • a)) =
        (fun r : ℝ => reflectedSpatialClusterMoment G x y (r • a)) := by
      funext r
      apply clusterMoment_eq_of_sameOnFlat e
      simp [ha]
    rw [← he]
    exact h.clustering x y a ha hne

abbrev OriginalScalarFamily := ∀ n, StrongDual ℂ (collisionFlatSubmodule n)

/-- Hahn--Banach, rather than any cutoff moment on coincident tests,
supplies one auxiliary representative. The original family is primitive. -/
def ambientFamily (S : OriginalScalarFamily) : ScalarFamily :=
  Classical.choose (exists_ambient_scalarFamily S)

theorem ambientFamily_restrict (S : OriginalScalarFamily) (n : ℕ)
    (w : Fin n → PUnit) (f : collisionFlatSubmodule n) :
    ambientFamily S n w f = S n f := Classical.choose_spec (exists_ambient_scalarFamily S) n w f

def OriginalScalarOSAnalytic (S : OriginalScalarFamily) : Prop :=
  ScalarOSAnalyticInput (ambientFamily S)

def OriginalScalarOSAxioms (S : OriginalScalarFamily) : Prop :=
  CorrectedScalarOSAxioms (ambientFamily S)

theorem originalScalarOSAxioms_iff_of_ambient (S : OriginalScalarFamily) (F : ScalarFamily)
    (hF : ∀ n (w : Fin n → PUnit) (f : collisionFlatSubmodule n), F n w f = S n f) :
    OriginalScalarOSAxioms S ↔ CorrectedScalarOSAxioms F := by
  have he : SameOnFlat (ambientFamily S) F := fun n w f hf =>
    (ambientFamily_restrict S n w ⟨f,hf⟩).trans (hF n w ⟨f,hf⟩).symm
  exact ⟨CorrectedScalarOSAxioms_congr he,
    CorrectedScalarOSAxioms_congr (fun n w f hf => (he n w f hf).symm)⟩

#print axioms intrinsic_equiv_of_sameOnFlat
#print axioms originalScalarOSAxioms_iff_of_ambient
end OSWOriginalFlatInput
