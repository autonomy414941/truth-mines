module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerIntrinsicWick
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicGram
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutCauchy

/-! Spatial translation of actual reflection-positive Schwinger
polynomials and its unitary extension. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators ContDiff SchwartzMap NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- The actual physical translation along a zero-time four-vector
preserves the chamber and all flatness conditions. -/
theorem translationTest_spatial_future {n : ℕ} (a : Euclidean4) (ha : a 0=0)
    {f : Test n} (hf : PositiveOrdered f) : PositiveOrdered (translationTest n (-a) f) := by
  intro x hx
  let c : Fin n→Euclidean4 := fun _=>-a
  have hBad : ¬ PositiveTimeChamber (x+c) := by
    intro h
    apply hx
    constructor
    · intro i
      simpa [c,ha] using h.1 i
    · intro i j hij
      simpa [c,ha] using h.2 hij
  have hEq : (translationTest n (-a) f : (Fin n→Euclidean4)→ℂ)=fun y=>f (y+c) := by
    funext y
    rw [translationTest_apply]
    rfl
  rw [hEq]
  exact ⟨(hf (x+c) hBad).1,fun r=>
    (iteratedFDeriv_comp_add_right r c x).trans ((hf (x+c) hBad).2 r)⟩

def spatialWord {L : Type*} (a : Euclidean4) (ha : a 0=0) (w : PositiveWord L) : PositiveWord L where
  degree := w.degree
  labels := w.labels
  test := translationTest w.degree (-a) w.test
  future := translationTest_spatial_future a ha w.future

private theorem timeFlip_spatial (a : Euclidean4) (ha : a 0=0) :
    timeFlip a=a := by
  ext j
  by_cases h : j=0
  · subst j
    simp [ha]
  · simp [h]

private theorem positiveWord_mk_eq {L : Type*} {n : ℕ} (w : Fin n→L)
    {f g : Test n} {hf : PositiveOrdered f} {hg : PositiveOrdered g} (e : f=g) :
    PositiveWord.mk n w f hf=PositiveWord.mk n w g hg := by subst g; rfl

theorem spatialWord_add {L : Type*} (a b : Euclidean4) (ha : a 0=0) (hb : b 0=0)
    (w : PositiveWord L) :
    spatialWord a ha (spatialWord b hb w)=spatialWord (a+b) (by simp [ha,hb]) w := by
  rcases w with ⟨n,w,f,hf⟩
  apply positiveWord_mk_eq w
  change translationTest n (-a) (translationTest n (-b) f) =
    translationTest n (-(a+b)) f
  rw [translationTest_add,neg_add]

theorem spatialWord_zero {L : Type*} (w : PositiveWord L) :
    spatialWord 0 (by simp) w=w := by
  rcases w with ⟨n,w,f,hf⟩
  apply positiveWord_mk_eq w
  ext x
  simp [translationTest_apply]

theorem spatialWord_advance {L : Type*} (a : Euclidean4) (ha : a 0=0) (t : ℝ≥0)
    (w : PositiveWord L) :
    spatialWord a ha (advanceWord t w)=advanceWord t (spatialWord a ha w) := by
  rcases w with ⟨n,w,f,hf⟩
  apply positiveWord_mk_eq w
  change translationTest n (-a) (translationTest n (-timeVector t) f) =
    translationTest n (-timeVector t) (translationTest n (-a) f)
  rw [translationTest_add,translationTest_add,add_comm]

theorem spatialWord_vacuum {L : Type*} (a : Euclidean4) (ha : a 0=0) :
    spatialWord a ha (vacuumWord L)=vacuumWord L := by
  apply positiveWord_mk_eq (Fin.elim0 : Fin 0→L)
  change translationTest 0 (-a) vacuumTest=vacuumTest
  ext x
  simp

/-- Exact spatial covariance of the actual Euclidean reflected Gram.
The physical shift uses x-a in its test argument, matching Wightman
Poincare translation. -/
theorem schwingerKernel_spatial {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (p q : PositiveWord L) :
    schwingerKernel F (spatialWord a ha p) (spatialWord a ha q)=schwingerKernel F p q := by
  have hT : reflectedTestPair timeFlip
    (translationTest p.degree (-a) p.test) (translationTest q.degree (-a) q.test) =
    translationTest (p.degree+q.degree) (-a) (reflectedTestPair timeFlip p.test q.test) := by
    ext x
    simp only [reflectedTestPair_apply,translationTest_apply,map_add,map_neg,timeFlip_spatial a ha]
  change F (p.degree+q.degree) (reflectedLabels p q)
    (reflectedTestPair timeFlip (translationTest p.degree (-a) p.test)
      (translationTest q.degree (-a) q.test))=_
  rw [hT]
  exact (h.translations p q (-a)).symm

def spatialPolynomial {L : Type*} (a : Euclidean4) (ha : a 0=0) :
    TestPolynomial L→ₗ[ℂ] TestPolynomial L :=
  realizePolynomial (fun w=>Finsupp.single (spatialWord a ha w) 1)

theorem spatialPolynomial_add {L : Type*} (a b : Euclidean4) (ha : a 0=0) (hb : b 0=0)
    (p : TestPolynomial L) :
    spatialPolynomial a ha (spatialPolynomial b hb p)=
      spatialPolynomial (a+b) (by simp [ha,hb]) p := by
  change realizePolynomial _ (realizePolynomial _ _) = _
  rw [realizePolynomial_map]
  simp [spatialPolynomial,realizePolynomial_single,spatialWord_add]

theorem spatialPolynomial_zero {L : Type*} (p : TestPolynomial L) :
    spatialPolynomial 0 (by simp) p=p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add,hp,hq]
  | single x a => simp [spatialPolynomial,realizePolynomial_single,spatialWord_zero]

theorem spatialPolynomial_advance {L : Type*} (a : Euclidean4) (ha : a 0=0)
    (t : ℝ≥0) (p : TestPolynomial L) :
    spatialPolynomial a ha (advancePolynomial t p)=advancePolynomial t (spatialPolynomial a ha p) := by
  change realizePolynomial _ (realizePolynomial _ _) = realizePolynomial _ (realizePolynomial _ _)
  rw [realizePolynomial_map,realizePolynomial_map]
  simp [realizePolynomial_single,spatialWord_advance]

theorem realizePolynomial_spatial {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L→V) (a : Euclidean4) (ha : a 0=0) (p : TestPolynomial L) :
    realizePolynomial v (spatialPolynomial a ha p)=
      realizePolynomial (fun w=>v (spatialWord a ha w)) p := by
  rw [spatialPolynomial,realizePolynomial_map]
  simp_rw [realizePolynomial_single,one_smul]

theorem schwingerPair_spatial {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (p q : TestPolynomial L) :
    schwingerPair F (spatialPolynomial a ha p) (spatialPolynomial a ha q)=schwingerPair F p q := by
  unfold schwingerPair
  rw [realizePolynomial_spatial]
  simp_rw [realizePolynomial_spatial,schwingerKernel_spatial h a ha]

theorem exists_spatial_unitary {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) :
    ∃ U : Hilb h≃ₗᵢ[ℂ]Hilb h, ∀ p : TestPolynomial L,
      U (FormDomain.quantize (schwingerForm F h.reflected) p)=
        FormDomain.quantize (schwingerForm F h.reflected) (spatialPolynomial a ha p) := by
  let Q := FormDomain.quantize (schwingerForm F h.reflected)
  let u (p : TestPolynomial L) := Q p
  let v (p : TestPolynomial L) := Q (spatialPolynomial a ha p)
  have hDense : DenseRange Q := FormDomain.denseRange_quantize (schwingerForm F h.reflected)
  have hu : DenseRange (Finsupp.linearCombination ℂ u) := by
    intro x
    exact closure_mono (show range Q ⊆ range (Finsupp.linearCombination ℂ u) from by
      rintro _ ⟨p,rfl⟩
      exact ⟨Finsupp.single p 1,by simp [u]⟩) (hDense x)
  have hg (p q : TestPolynomial L) : inner ℂ (v p) (v q)=inner ℂ (u p) (u q) := by
    rw [show inner ℂ (v p) (v q)=schwingerPair F (spatialPolynomial a ha p) (spatialPolynomial a ha q)
      from FormDomain.inner_quantize _ _ _,schwingerPair_spatial h a ha]
    exact (FormDomain.inner_quantize (schwingerForm F h.reflected) p q).symm
  obtain ⟨E,hE⟩ := CyclicSpectrum.exists_gram_equivalence u v hu hg
  let S := (Submodule.span ℂ (range v)).topologicalClosure
  let A : Hilb h→ₗᵢ[ℂ]Hilb h := S.subtypeₗᵢ.comp E.toLinearIsometry
  have hA (p : TestPolynomial L) : A (Q p)=v p := hE p
  have hr : range v=range Q := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p,rfl⟩
      exact ⟨spatialPolynomial a ha p,rfl⟩
    · rintro _ ⟨p,rfl⟩
      refine ⟨spatialPolynomial (-a) (by simp [ha]) p,?_⟩
      dsimp [v]
      rw [spatialPolynomial_add]
      simpa using congrArg Q (spatialPolynomial_zero p)
  have hInc : range v⊆range A := by
    rintro _ ⟨p,rfl⟩
    exact ⟨Q p,hA p⟩
  have hSur : Function.Surjective A := by
    intro x
    have hc : x∈closure (range v) := by rw [hr]; exact hDense x
    exact closure_minimal hInc A.isometry.isClosedEmbedding.isClosed_range hc
  exact ⟨LinearIsometryEquiv.ofSurjective A hSur,hA⟩

def intrinsicSpatialUnitary {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) : Hilb h≃ₗᵢ[ℂ]Hilb h :=
  Classical.choose (exists_spatial_unitary h a ha)

theorem intrinsicSpatialUnitary_q {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (p : TestPolynomial L) :
    intrinsicSpatialUnitary h a ha (FormDomain.quantize (schwingerForm F h.reflected) p)=
      FormDomain.quantize (schwingerForm F h.reflected) (spatialPolynomial a ha p) :=
  Classical.choose_spec (exists_spatial_unitary h a ha) p

theorem intrinsicSpatialUnitary_vacuum {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) :
    intrinsicSpatialUnitary h a ha (intrinsicVacuum_reflected h)=intrinsicVacuum_reflected h := by
  simp [intrinsicVacuum_reflected,intrinsicSpatialUnitary_q,spatialPolynomial,
    realizePolynomial_single,spatialWord_vacuum]

theorem intrinsicSpatialUnitary_time {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (t : ℝ≥0) (v : Hilb h) :
    intrinsicSpatialUnitary h a ha (intrinsicT_reflected h t v)=
      intrinsicT_reflected h t (intrinsicSpatialUnitary h a ha v) := by
  refine (FormDomain.denseRange_quantize (schwingerForm F h.reflected)).induction_on
    (p:=fun v=>intrinsicSpatialUnitary h a ha (intrinsicT_reflected h t v)=
        intrinsicT_reflected h t (intrinsicSpatialUnitary h a ha v)) v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro p
    rw [intrinsicT_q_reflected,intrinsicSpatialUnitary_q,intrinsicSpatialUnitary_q,
      intrinsicT_q_reflected,spatialPolynomial_advance]

/-- Spatial translation commutes with the genuine holomorphic
Schwinger evolution, including its imaginary-time boundary. -/
theorem intrinsicSpatialUnitary_hol {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (v : Hilb h) {z : ℂ} (hz : z∈closedHalf) :
    intrinsicSpatialUnitary h a ha (intrinsicHol h z v)=
      intrinsicHol h z (intrinsicSpatialUnitary h a ha v) := by
  let U := intrinsicSpatialUnitary h a ha
  let B := intrinsicHol h
  have hB := intrinsicHol_semigroup h
  have hF : DifferentiableOn ℂ (fun z=>B z v) openHalf :=
    (ContinuousLinearMap.apply ℂ (Hilb h) v).differentiable.comp_differentiableOn hB.2.2.2.1
  have hG : DifferentiableOn ℂ (fun z=>B z (U v)) openHalf :=
    (ContinuousLinearMap.apply ℂ (Hilb h) (U v)).differentiable.comp_differentiableOn hB.2.2.2.1
  apply Schwinger.Cut.eqOn_closedHalf_of_eq_positive
    (F:=fun z=>U (B z v)) (G:=fun z=>B z (U v)) _ hG _ (hB.2.2.2.2.1 _) _ hz
  · exact U.toContinuousLinearEquiv.differentiable.comp_differentiableOn hF
  · exact U.continuous.comp_continuousOn (hB.2.2.2.2.1 _)
  · intro t ht
    let s : ℝ≥0 := ⟨t,ht.le⟩
    change U (B (realComplex s) v)=B (realComplex s) (U v)
    dsimp [B,U]
    rw [intrinsicHol_real]
    exact intrinsicSpatialUnitary_time h a ha s v
end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
