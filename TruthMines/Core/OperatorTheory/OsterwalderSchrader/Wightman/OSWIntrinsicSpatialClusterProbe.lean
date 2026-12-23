
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerIntrinsicWick
import Mathlib.Tactic

noncomputable section
open Set Filter UniformSpace
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace OSWIntrinsicSpatial
set_option maxHeartbeats 425000

/-- Whole-block translations that leave the Euclidean time coordinate fixed. -/
def spatialWord {L : Type*} (a : Euclidean4) (ha : a 0=0) (p : PositiveWord L) : PositiveWord L where
  degree := p.degree
  labels := p.labels
  test := translationTest p.degree a p.test
  future := by
    intro X hX
    let A : Fin p.degree → Euclidean4 := fun _=>a
    have e (j : Fin p.degree) : (X+A) j 0 = X j 0 := by
      simp [A,PiLp.add_apply,ha]
    have hA : ¬PositiveTimeChamber (X+A) := by
      intro h
      apply hX
      refine ⟨fun j=>?_,fun j k hjk=>?_⟩
      · simpa only [e] using h.1 j
      · simpa only [e] using h.2 hjk
    have he : (translationTest p.degree a p.test : (Fin p.degree → Euclidean4)→ℂ) =
        fun Y=>p.test (Y+A) := by
      funext Y
      rw [translationTest_apply]
      rfl
    exact ⟨(congrFun he X).trans (p.future (X+A) hA).1, fun k=>by
      rw [he,iteratedFDeriv_comp_add_right]
      exact (p.future (X+A) hA).2 k⟩

private theorem timeFlip_spatial (a : Euclidean4) (ha : a 0=0) : timeFlip a=a := by
  ext j
  by_cases hj : j=0
  · subst j
    simp [timeFlip_apply,ha]
  · simp [timeFlip_apply,hj]

private theorem spatial_pair_test {m n : ℕ} (a : Euclidean4) (ha : a 0=0)
    (p : Test m) (q : Test n) :
    reflectedTestPair timeFlip (translationTest m a p) (translationTest n a q) =
      translationTest (m+n) a (reflectedTestPair timeFlip p q) := by
  ext X
  simp only [reflectedTestPair_apply,translationTest_apply,map_add,timeFlip_spatial a ha]

private theorem spatial_kernel_gram {L : Type*} {F : Family L}
    (h : ReflectedOSTimeData F) (a : Euclidean4) (ha : a 0=0) (p q : PositiveWord L) :
    schwingerKernel F (spatialWord a ha p) (spatialWord a ha q)=schwingerKernel F p q := by
  change F (p.degree+q.degree) (reflectedLabels p q)
    (reflectedTestPair timeFlip (translationTest p.degree a p.test) (translationTest q.degree a q.test)) =
      F (p.degree+q.degree) (reflectedLabels p q) (reflectedTestPair timeFlip p.test q.test)
  rw [spatial_pair_test a ha]
  exact (h.translations p q a).symm

def spatialPolynomial {L : Type*} (a : Euclidean4) (ha : a 0=0) :
    TestPolynomial L→ₗ[ℂ]TestPolynomial L :=
  realizePolynomial (fun p => Finsupp.single (spatialWord a ha p) 1)

private theorem realize_spatialPolynomial {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L→V) (a : Euclidean4) (ha : a 0=0) (p : TestPolynomial L) :
    realizePolynomial v (spatialPolynomial a ha p) = realizePolynomial (fun x=>v (spatialWord a ha x)) p := by
  rw [spatialPolynomial,realizePolynomial_map]
  simp only [realizePolynomial_single,one_smul]

theorem spatialPolynomial_gram {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (p q : TestPolynomial L) :
    schwingerPair F (spatialPolynomial a ha p) (spatialPolynomial a ha q)=schwingerPair F p q := by
  unfold schwingerPair
  rw [realize_spatialPolynomial]
  congr 1
  apply congrArg (fun v=>realizePolynomial v p)
  funext x
  rw [realize_spatialPolynomial]
  congr 1
  apply congrArg (fun v=>realizePolynomial v q)
  funext y
  exact spatial_kernel_gram h a ha x y

private def spatialOnForm {L : Type*} {F : Family L}
    (h : ReflectedOSTimeData F) (a : Euclidean4) (ha : a 0=0) :
    FormDomain (schwingerForm F h.reflected)→ₗ[ℂ]FormDomain (schwingerForm F h.reflected) :=
  spatialPolynomial a ha

private theorem spatialOnForm_norm {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (p : FormDomain (schwingerForm F h.reflected)) :
    ‖spatialOnForm h a ha p‖=‖p‖ := by
  have e : inner ℂ (spatialOnForm h a ha p) (spatialOnForm h a ha p)=inner ℂ p p := by
    exact spatialPolynomial_gram h a ha p p
  have er := congrArg Complex.re e
  change RCLike.re (⟪spatialOnForm h a ha p,spatialOnForm h a ha p⟫_ℂ) = RCLike.re (⟪p,p⟫_ℂ) at er
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at er
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 er

private def spatialRestriction {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) :
    FormDomain (schwingerForm F h.reflected)→L[ℂ]FormDomain (schwingerForm F h.reflected) :=
  (spatialOnForm h a ha).mkContinuous 1 (fun p=>by simp [spatialOnForm_norm h a ha p])

/-- The canonical Euclidean spatial translations on the actual OS
completion, with the same radical quotient and vacuum as the time
semigroup. Here the sign is that of the original Schwartz pullback. -/
def intrinsicSpatial {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) : Hilb h→L[ℂ]Hilb h :=
  (spatialRestriction h a ha).completion

theorem intrinsicSpatial_q {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (p : TestPolynomial L) :
    intrinsicSpatial h a ha (FormDomain.quantize (schwingerForm F h.reflected) p) =
      FormDomain.quantize (schwingerForm F h.reflected) (spatialPolynomial a ha p) :=
  ContinuousLinearMap.completion_apply_coe (spatialRestriction h a ha)
    (show FormDomain (schwingerForm F h.reflected) from p)

theorem intrinsicSpatial_norm {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (v : Hilb h) :
    ‖intrinsicSpatial h a ha v‖=‖v‖ := by
  induction v using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (intrinsicSpatial h a ha).continuous) continuous_norm
  | ih p =>
    let q : TestPolynomial L := p
    change ‖intrinsicSpatial h a ha (FormDomain.quantize (schwingerForm F h.reflected) q)‖=
      ‖FormDomain.quantize (schwingerForm F h.reflected) q‖
    rw [intrinsicSpatial_q]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      rw [←inner_self_eq_norm_sq (𝕜:=ℂ),←inner_self_eq_norm_sq (𝕜:=ℂ),
        FormDomain.inner_quantize,FormDomain.inner_quantize]
      exact congrArg RCLike.re (spatialPolynomial_gram h a ha q q))

private theorem spatialWord_commutes_advance {L : Type*} (a : Euclidean4) (ha : a 0=0)
    (s : ℝ≥0) (p : PositiveWord L) :
    spatialWord a ha (advanceWord s p)=advanceWord s (spatialWord a ha p) := by
  have h {f g : Test p.degree} {hf : PositiveOrdered f} {hg : PositiveOrdered g} (he : f=g) :
      PositiveWord.mk p.degree p.labels f hf=PositiveWord.mk p.degree p.labels g hg := by subst g; rfl
  apply h
  change translationTest p.degree a (translationTest p.degree (-timeVector s) p.test)=
    translationTest p.degree (-timeVector s) (translationTest p.degree a p.test)
  rw [translationTest_add,translationTest_add,add_comm]

theorem intrinsicSpatial_commutes_time {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (s : ℝ≥0) :
    (intrinsicSpatial h a ha).comp (intrinsicT h s) = (intrinsicT h s).comp (intrinsicSpatial h a ha) := by
  ext v
  induction v using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((intrinsicSpatial h a ha).comp (intrinsicT h s)).continuous
      ((intrinsicT h s).comp (intrinsicSpatial h a ha)).continuous
  | ih p =>
    let q : TestPolynomial L := p
    change intrinsicSpatial h a ha (intrinsicT h s (FormDomain.quantize (schwingerForm F h.reflected) q))=
      intrinsicT h s (intrinsicSpatial h a ha (FormDomain.quantize (schwingerForm F h.reflected) q))
    simp only [intrinsicSpatial_q,intrinsicT_q]
    apply congrArg (FormDomain.quantize (schwingerForm F h.reflected))
    have e (r : TestPolynomial L) :
        spatialPolynomial a ha (advancePolynomial s r)=advancePolynomial s (spatialPolynomial a ha r) := by
      induction r using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add,hx,hy]
      | single x b =>
        simp only [spatialPolynomial,advancePolynomial,realizePolynomial_single,map_smul,one_smul,
          spatialWord_commutes_advance a ha s]
    exact e q

#print axioms intrinsicSpatial_norm
#print axioms intrinsicSpatial_commutes_time



private theorem scalar_reindex {m n : ℕ} (F : ScalarFamily) (e : m=n)
    (f : Test n) (g : Test m) (h : ∀ X,g X=f (fun i=>X (Fin.cast e.symm i))) :
    F m (fun _=>PUnit.unit) g=F n (fun _=>PUnit.unit) f := by
  subst n
  congr 1
  ext X
  simpa only [Fin.cast_eq_self] using h X

private theorem vacuumKernel_right_scalar {F : ScalarFamily} (p : PositiveWord PUnit) :
    schwingerKernel F (vacuumWord PUnit) p=F p.degree p.labels p.test := by
  have e : p.labels=(fun _=>PUnit.unit) := funext fun _=>Subsingleton.elim _ _
  rw [e]
  have eh : reflectedLabels (vacuumWord PUnit) p=(fun _=>PUnit.unit) :=
    funext fun _=>Subsingleton.elim _ _
  unfold schwingerKernel
  rw [eh]
  apply scalar_reindex F (Nat.zero_add p.degree)
  intro X
  change reflectedTestPair timeFlip vacuumTest p.test X=_
  rw [reflectedTestPair_apply,vacuumTest_apply,star_one,one_mul]
  congr 1
  funext i
  congr 1
  apply Fin.ext
  simp

private theorem vacuumKernel_left_scalar {F : ScalarFamily} (p : PositiveWord PUnit) :
    schwingerKernel F p (vacuumWord PUnit)=
      F p.degree (p.labels ∘ Fin.revPerm) (reflectedAdjoint timeFlip p.test) := by
  have e : (p.labels ∘ Fin.revPerm)=(fun _=>PUnit.unit) := funext fun _=>Subsingleton.elim _ _
  rw [e]
  have eh : reflectedLabels p (vacuumWord PUnit)=(fun _=>PUnit.unit) :=
    funext fun _=>Subsingleton.elim _ _
  unfold schwingerKernel
  rw [eh]
  apply scalar_reindex F (Nat.add_zero p.degree)
  intro X
  change reflectedTestPair timeFlip p.test vacuumTest X=_
  rw [reflectedTestPair_apply,vacuumTest_apply,mul_one,reflectedAdjoint_apply]
  congr 2

private theorem schwingerPair_wordPolynomials {L : Type*} (F : Family L) (p q : PositiveWord L) :
    schwingerPair F (wordPolynomial p) (wordPolynomial q)=schwingerKernel F p q := by
  unfold schwingerPair wordPolynomial
  simp only [realizePolynomial_single,one_smul,star_star]

private theorem intrinsicSpatial_word_q {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (p : PositiveWord L) :
    intrinsicSpatial h a ha (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial p)) =
      FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (spatialWord a ha p)) := by
  rw [intrinsicSpatial_q]
  congr 1
  simp only [spatialPolynomial,wordPolynomial,realizePolynomial_single,one_smul]

private def spatialRay (a : Euclidean4) (ha : a 0=0) (r : ℝ) :
    {b : Euclidean4 // b 0=0} :=
  ⟨r • a,by simp [PiLp.smul_apply,ha]⟩

private theorem word_spatial_cluster {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (a : Euclidean4) (ha : a 0=0) (hne : a≠0) (p q : PositiveWord PUnit) :
    let d := h.reflectedTimeData
    let Q := FormDomain.quantize (schwingerForm F d.reflected)
    let Ω := intrinsicVacuum d
    let R (r : ℝ) := spatialRay a ha r
    Tendsto (fun r => inner ℂ (Q (wordPolynomial p))
      (intrinsicSpatial d (R r).1 (R r).2 (Q (wordPolynomial q)))) atTop
      (𝓝 (inner ℂ (Q (wordPolynomial p)) Ω * inner ℂ Ω (Q (wordPolynomial q)))) := by
  let d := h.reflectedTimeData
  let Q := FormDomain.quantize (schwingerForm F d.reflected)
  let Ω := intrinsicVacuum d
  let R (r : ℝ) := spatialRay a ha r
  change Tendsto (fun r => inner ℂ (Q (wordPolynomial p))
    (intrinsicSpatial d (R r).1 (R r).2 (Q (wordPolynomial q)))) atTop
    (𝓝 (inner ℂ (Q (wordPolynomial p)) Ω * inner ℂ Ω (Q (wordPolynomial q))))
  have hV : Ω = Q (wordPolynomial (vacuumWord PUnit)) := rfl
  have hMat (x y : PositiveWord PUnit) :
      inner ℂ (Q (wordPolynomial x)) (Q (wordPolynomial y)) = schwingerKernel F x y :=
    (FormDomain.inner_quantize _ _ _).trans (schwingerPair_wordPolynomials F x y)
  have hShift (r : ℝ) : intrinsicSpatial d (R r).1 (R r).2 (Q (wordPolynomial q)) =
      Q (wordPolynomial (spatialWord (R r).1 (R r).2 q)) :=
    intrinsicSpatial_word_q d (R r).1 (R r).2 q
  simp only [hShift,hV,hMat]
  have ht := h.clustering p q a ha hne
  let c := F p.degree (p.labels ∘ Fin.revPerm) (reflectedAdjoint timeFlip p.test)*F q.degree q.labels q.test
  have hc : Tendsto (fun _ : ℝ=>c) atTop (𝓝 c) := tendsto_const_nhds
  have e (r : ℝ) : reflectedSpatialClusterMoment F p q (r • a)+c =
      schwingerKernel F p (spatialWord (spatialRay a ha r).1 (spatialRay a ha r).2 q) := by
    unfold reflectedSpatialClusterMoment c schwingerKernel
    change _ - _ + _ =
      F (p.degree+q.degree) (reflectedLabels p q)
        (reflectedTestPair timeFlip p.test (translationTest q.degree (r • a) q.test))
    abel
  have hh := (ht.add hc).congr' (Eventually.of_forall e)
  change Tendsto _ _ (𝓝 (0+c)) at hh
  rw [zero_add] at hh
  rw [vacuumKernel_left_scalar,vacuumKernel_right_scalar]
  exact hh

private theorem polynomial_spatial_cluster {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (a : Euclidean4) (ha : a 0=0) (hne : a≠0) (p q : TestPolynomial PUnit) :
    let d := h.reflectedTimeData
    let Q := FormDomain.quantize (schwingerForm F d.reflected)
    let Ω := intrinsicVacuum d
    let R (r : ℝ) := spatialRay a ha r
    Tendsto (fun r => inner ℂ (Q p) (intrinsicSpatial d (R r).1 (R r).2 (Q q))) atTop
      (𝓝 (inner ℂ (Q p) Ω * inner ℂ Ω (Q q))) := by
  dsimp only
  let d := h.reflectedTimeData
  let Q := FormDomain.quantize (schwingerForm F d.reflected)
  let Ω := intrinsicVacuum d
  let R (r : ℝ) := spatialRay a ha r
  let S (r : ℝ) := intrinsicSpatial d (R r).1 (R r).2
  let P (x y : TestPolynomial PUnit) := Tendsto (fun r => inner ℂ (Q x) (S r (Q y))) atTop
    (𝓝 (inner ℂ (Q x) Ω * inner ℂ Ω (Q y)))
  change P p q
  have hOne (x : PositiveWord PUnit) (c : ℂ) :
      Finsupp.single x c=c • wordPolynomial x := by simp [wordPolynomial,Finsupp.smul_single]
  have hL (x y : TestPolynomial PUnit) (c : ℂ) (hh : P x y) : P (c • x) y := by
    dsimp [P] at hh ⊢
    simpa only [map_smul,inner_smul_left,smul_eq_mul,mul_assoc] using
      (tendsto_const_nhds (x:=(starRingEnd ℂ) c)).mul hh
  have hR (x y : TestPolynomial PUnit) (c : ℂ) (hh : P x y) : P x (c • y) := by
    dsimp [P] at hh ⊢
    simpa only [map_smul,inner_smul_right,smul_eq_mul,mul_left_comm] using (tendsto_const_nhds (x:=c)).mul hh
  have hh (x y : PositiveWord PUnit) (c e : ℂ) : P (Finsupp.single x c) (Finsupp.single y e) := by
    rw [hOne,hOne]
    exact hL _ _ _ (hR _ _ _ (word_spatial_cluster h a ha hne x y))
  have hRight (x : PositiveWord PUnit) (c : ℂ) (y : TestPolynomial PUnit) : P (Finsupp.single x c) y := by
    induction y using Finsupp.induction_linear with
    | zero => simp [P]
    | add y₁ y₂ hy₁ hy₂ =>
      simpa only [P,map_add,inner_add_right,mul_add] using hy₁.add hy₂
    | single y e => exact hh x y c e
  induction p using Finsupp.induction_linear with
  | zero => simp [P]
  | add x₁ x₂ hx₁ hx₂ =>
    simpa only [P,map_add,inner_add_left,add_mul] using hx₁.add hx₂
  | single x c => exact hRight x c q

private theorem matrix_difference_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H→L[ℂ]H) (hT : ∀ x,‖T x‖≤‖x‖) (x x' y y' : H) :
    ‖inner ℂ x (T y)-inner ℂ x' (T y')‖ ≤ ‖x-x'‖*‖y‖ + ‖x'‖*‖y-y'‖ := by
  have e : inner ℂ x (T y)-inner ℂ x' (T y') =
      inner ℂ (x-x') (T y) + inner ℂ x' (T (y-y')) := by
    simp only [inner_sub_left, map_sub, inner_sub_right]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _)))

/-- E4 gives the genuine weak vacuum limit on the same intrinsic OS
Hilbert space, on all states and the entire spatial ray. -/
theorem intrinsicSpatial_E4_weak {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (a : Euclidean4) (ha : a 0=0) (hne : a≠0)
    (x y : Hilb h.reflectedTimeData) :
    let d := h.reflectedTimeData
    let Ω := intrinsicVacuum d
    let R (r : ℝ) := spatialRay a ha r
    Tendsto (fun r => inner ℂ x (intrinsicSpatial d (R r).1 (R r).2 y)) atTop
      (𝓝 (inner ℂ x Ω * inner ℂ Ω y)) := by
  let d := h.reflectedTimeData
  let Ω := intrinsicVacuum d
  let Q := FormDomain.quantize (schwingerForm F d.reflected)
  let R (r : ℝ) := spatialRay a ha r
  let S (r : ℝ) := intrinsicSpatial d (R r).1 (R r).2
  let T : Hilb d→L[ℂ]Hilb d := (innerSL ℂ Ω).smulRight Ω
  have hT (z : Hilb d) : ‖T z‖≤‖z‖ := by
    change ‖inner ℂ Ω z • Ω‖≤‖z‖
    rw [norm_smul,intrinsicVacuum_norm,mul_one]
    simpa [Ω,intrinsicVacuum_norm] using (norm_inner_le_norm Ω z)
  have hTinner (u v : Hilb d) : inner ℂ u (T v)=inner ℂ u Ω*inner ℂ Ω v := by
    change inner ℂ u (inner ℂ Ω v • Ω)=_
    rw [inner_smul_right,mul_comm]
  have hS (r : ℝ) (z : Hilb d) : ‖S r z‖≤‖z‖ :=
    (intrinsicSpatial_norm d (R r).1 (R r).2 z).le
  change Tendsto (fun r=>inner ℂ x (S r y)) atTop (𝓝 (inner ℂ x Ω * inner ℂ Ω y))
  rw [←hTinner]
  apply Metric.tendsto_nhds.2
  intro ε hε
  let C := ‖x‖+‖y‖+1
  have hC : 0<C := by dsimp [C]; positivity
  let δ := min 1 (ε/(6*C))
  have hδ : 0<δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hD := FormDomain.denseRange_quantize (schwingerForm F d.reflected)
  obtain ⟨p,hp⟩ := hD.exists_dist_lt x hδ
  obtain ⟨q,hq⟩ := hD.exists_dist_lt y hδ
  have hp' : ‖x-Q p‖<δ := by simpa only [dist_eq_norm] using hp
  have hq' : ‖y-Q q‖<δ := by simpa only [dist_eq_norm] using hq
  have hpN : ‖Q p‖≤‖x‖+1 := by
    have he : Q p=x-(x-Q p) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl ‖x‖) (hp'.le.trans (min_le_left _ _)))
  have hδC : δ*C ≤ ε/6 := by
    calc
      δ*C ≤ (ε/(6*C))*C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ = ε/6 := by field_simp [hC.ne'] <;> ring
  have hb (U : Hilb d→L[ℂ]Hilb d) (hU : ∀ z,‖U z‖≤‖z‖) :
      ‖inner ℂ x (U y)-inner ℂ (Q p) (U (Q q))‖≤ε/6 := by
    calc
      _ ≤ ‖x-Q p‖*‖y‖+‖Q p‖*‖y-Q q‖ := matrix_difference_bound U hU _ _ _ _
      _ ≤ δ*‖y‖+(‖x‖+1)*δ := add_le_add
        (mul_le_mul_of_nonneg_right hp'.le (norm_nonneg _))
        (mul_le_mul hpN hq'.le (norm_nonneg _) (by positivity))
      _ = δ*C := by dsimp [C]; ring
      _ ≤ ε/6 := hδC
  have hh := polynomial_spatial_cluster h a ha hne p q
  have hh' : Tendsto (fun r=>inner ℂ (Q p) (S r (Q q))) atTop (𝓝 (inner ℂ (Q p) (T (Q q)))) := by
    rw [hTinner]
    exact hh
  filter_upwards [(Metric.tendsto_nhds.1 hh') (ε/3) (by positivity)] with r hr
  rw [dist_eq_norm] at hr ⊢
  have e : inner ℂ x (S r y)-inner ℂ x (T y) =
      (inner ℂ x (S r y)-inner ℂ (Q p) (S r (Q q))) +
        (inner ℂ (Q p) (S r (Q q))-inner ℂ (Q p) (T (Q q))) -
        (inner ℂ x (T y)-inner ℂ (Q p) (T (Q q))) := by abel
  rw [e]
  let A : ℂ := inner ℂ x (S r y)-inner ℂ (Q p) (S r (Q q))
  let B : ℂ := inner ℂ (Q p) (S r (Q q))-inner ℂ (Q p) (T (Q q))
  let C' : ℂ := inner ℂ x (T y)-inner ℂ (Q p) (T (Q q))
  change ‖A+B-C'‖<ε
  calc
    _ ≤ ‖A+B‖+‖C'‖ := norm_sub_le _ _
    _ ≤ ‖A‖+‖B‖+‖C'‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by
      have hA : ‖A‖≤ε/6 := hb (S r) (hS r)
      have hB : ‖B‖<ε/3 := hr
      have hC' : ‖C'‖≤ε/6 := hb T hT
      linarith

#print axioms intrinsicSpatial_E4_weak

end OSWIntrinsicSpatial
