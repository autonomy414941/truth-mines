module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NativeRelativeGram
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealTrace

/-! Strongly continuous real Hilbert packets with the actual one-sided vacuum and crossed cut kernels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology SchwartzMap BigOperators ContDiff NNReal ENNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman (spacetimePoint)

abbrev PacketSpace (m : ℕ) := SpatialGap×(Fin m→SpatialGap)

def realSharpPacket {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (V : PointWord→FormDomain.PhysicalHilbert (schwingerForm F h.reflected))
    {m : ℕ} (a : ℝ≥0) (p : PacketSpace m) (t : Fin m→ℝ) :
    FormDomain.PhysicalHilbert (schwingerForm F h.reflected) := by
  classical
  exact if ha : 0<a then
    if ht : ∀ i,0<t i then V (positiveRelativePointWord a p.1 t p.2 ha ht) else 0 else 0

/-- Joint strong continuity of the actual sharp real packets in the
strictly positive anchor time, all successive positive time gaps, and all
spatial anchor and gap coordinates. -/
theorem realSharpPacket_joint_continuous {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (V : PointWord→FormDomain.PhysicalHilbert (schwingerForm F h.reflected)) {m : ℕ}
    (hGram : ∀ (a b : ℝ≥0) (p q : PacketSpace m) (t u : Fin m→ℝ),
      0<a → 0<b → (∀ j,0<t j) → (∀ j,0<u j) →
      inner ℂ (realSharpPacket h V a p t) (realSharpPacket h V b q u) =
        actualRealSchwinger h (Fin.append (fun i : Fin m => t i.rev) (Fin.cons ((a:ℝ)+b) u))
          (Fin.append (fun i : Fin m => -p.2 i.rev) (Fin.cons (q.1-p.1) q.2))) :
    ContinuousOn (fun w : ℝ≥0×PacketSpace m×(Fin m→ℝ) => realSharpPacket h V w.1 w.2.1 w.2.2)
      (Ioi (0:ℝ≥0) ×ˢ ((univ : Set (PacketSpace m)) ×ˢ positiveRealCutoffs m)) := by
  let P := ℝ≥0 × PacketSpace m × (Fin m→ℝ)
  let S : Set P := Ioi (0:ℝ≥0) ×ˢ (univ ×ˢ positiveRealCutoffs m)
  let I (w : P×P) : (Fin (m+(m+1))→ℝ)×(Fin (m+(m+1))→SpatialGap) :=
    (Fin.append (fun i : Fin m => w.1.2.2 i.rev) (Fin.cons ((w.1.1:ℝ)+w.2.1) w.2.2.2),
      Fin.append (fun i : Fin m => -w.1.2.1.2 i.rev)
        (Fin.cons (w.2.2.1.1-w.1.2.1.1) w.2.2.1.2))
  have hIc : Continuous I := by
    dsimp only [I,P]
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left]
        fun_prop
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.append_right,Fin.cons_zero]
          fun_prop
        · simp only [Fin.append_right,Fin.cons_succ]
          fun_prop
    · apply continuous_pi
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left]
        fun_prop
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.append_right,Fin.cons_zero]
          fun_prop
        · simp only [Fin.append_right,Fin.cons_succ]
          fun_prop
  have hIm : MapsTo I (S×ˢ S) (positiveRealCutoffs (m+(m+1)) ×ˢ univ) := by
    intro u hu
    refine ⟨?_,mem_univ _⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [I,Fin.append_left] using hu.1.2.2 j.rev
    · refine Fin.cases ?_ (fun l => ?_) j
      · simpa only [I,Fin.append_right,Fin.cons_zero] using
          add_pos (show 0<(u.1.1:ℝ) from hu.1.1) (show 0<(u.2.1:ℝ) from hu.2.1)
      · simpa only [I,Fin.append_right,Fin.cons_succ] using hu.2.2.2 l
  let K (w : P×P) := actualRealSchwinger h (I w).1 (I w).2
  have hK : ContinuousOn K (S×ˢ S) :=
    (actualRealSchwinger_analytic h _).continuousOn.comp hIc.continuousOn hIm
  exact BoundaryGram.continuousOn_of_mixed_gram
    (fun w : P => realSharpPacket h V w.1 w.2.1 w.2.2) K hK
    (fun p q hp hq => hGram p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2 hp.1 hq.1 hp.2.2 hq.2.2)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

private theorem scalarFamily_reindex {m n : ℕ} (F : ScalarFamily) (e : m=n)
    (f : Test n) (g : Test m)
    (h : ∀ x,g x=f (fun i => x (Fin.cast e.symm i))) :
    F m (fun _ => PUnit.unit) g=F n (fun _ => PUnit.unit) f := by
  subst n
  congr 1
  ext x
  simpa only [Fin.cast_eq_self] using h x

theorem intrinsicVacuum_maskVector {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {n : ℕ} {x : Tuples n} (A : PointMasks x) (j : ℕ) :
    inner ℂ (intrinsicVacuum_reflected h) (maskVector h A j)=F n (fun _ => PUnit.unit) (A.test j) := by
  let v := Schwinger.vacuumWord PUnit
  have hV : PositiveOrdered (Schwinger.vacuumTest : Test 0) := v.future
  have hv : makeWord Schwinger.vacuumTest hV=v := by
    simp only [makeWord,v,Schwinger.vacuumWord]
  have e := quantize_word_pair h vacuumTest (A.test j) hV (A.forward j)
  change inner ℂ (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord Schwinger.vacuumTest hV)))
    (maskVector h A j)=_ at e
  rw [hv] at e
  refine e.trans ?_
  apply scalarFamily_reindex F (Nat.zero_add n)
  intro y
  rw [reflectedTestPair_apply,Schwinger.vacuumTest_apply,star_one,one_mul]
  congr 1
  funext i
  congr 1
  apply Fin.ext
  simp


/-- The reverse vacuum coefficient of an actual positive test mask
is its genuine reflected-adjoint Schwinger evaluation. -/
theorem maskVector_intrinsicVacuum {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {n : ℕ} {x : Tuples n} (A : PointMasks x) (j : ℕ) :
    inner ℂ (maskVector h A j) (intrinsicVacuum_reflected h)=
      F n (fun _ => PUnit.unit) (reflectedAdjoint timeFlip (A.test j)) := by
  let v := Schwinger.vacuumWord PUnit
  have hV : PositiveOrdered (Schwinger.vacuumTest : Test 0) := v.future
  have hv : makeWord Schwinger.vacuumTest hV=v := by
    simp only [makeWord,v,Schwinger.vacuumWord]
  have e := quantize_word_pair h (A.test j) vacuumTest (A.forward j) hV
  change inner ℂ (maskVector h A j)
    (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord Schwinger.vacuumTest hV)))=_ at e
  rw [hv] at e
  refine e.trans ?_
  apply scalarFamily_reindex F (Nat.add_zero n)
  intro y
  rw [reflectedTestPair_apply,Schwinger.vacuumTest_apply,mul_one,reflectedAdjoint_apply]
  congr 2

private theorem one_mask_tendsto {d : ℕ} (x : Eucl d) (g : Eucl d→ℂ) (hg : Continuous g)
    (a : ℕ→𝓢(Eucl d,ℂ)) (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ j,tsupport (a j : Eucl d→ℂ)⊆Metric.closedBall x (r j))
    (hreal : ∀ j y, a j y=(((a j y).re:ℝ):ℂ))
    (hpos : ∀ j y,0≤(a j y).re) (hMass : ∀ j,∫ y,(a j y).re=1) :
    Tendsto (fun j => ∫ y,g y*a j y) atTop (𝓝 (g x)) := by
  let u (j : ℕ) (y : Eucl d) := (a j y).re
  have hc (j : ℕ) : Continuous (u j) := Complex.continuous_re.comp (a j).continuous
  have hS (j : ℕ) : HasCompactSupport (u j) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall x (r j)).of_isClosed_subset (isClosed_tsupport _) (hs j))
    intro y hy
    apply subset_tsupport
    intro h0
    apply hy
    simp [u,h0]
  have hI (j : ℕ) : Integrable (u j) := (hc j).integrable_of_hasCompactSupport (hS j)
  have hlim := shrinking_kernel_evaluation u g hg hI hpos hMass
    (fun ε hε => by
      filter_upwards [hr.eventually (gt_mem_nhds hε)] with j hj
      intro y hy
      apply Metric.closedBall_subset_ball hj
      apply hs j
      apply subset_tsupport
      intro h0
      exact hy (by simp [u,h0]))
  refine hlim.congr (fun j => integral_congr_ae (Eventually.of_forall (fun y => ?_)))
  change u j y • g y = g y*a j y
  rw [hreal j y, Complex.real_smul]
  exact mul_comm _ _

set_option backward.isDefEq.respectTransparency false in
private theorem actual_mask_vacuum_tendsto {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (w : PointWord) (A : PointMasks w.config) :
    Tendsto (fun j => inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (maskVector h.reflectedTimeData A j))
      atTop (𝓝 (actualRealSchwinger h (relativeTimes w.config) (spaceGaps w.config))) := by
  let n := w.1+1
  let x := canonicalAbsoluteCoords n w.config
  let E : Flat n ≃ₗᵢ[ℝ] Eucl (n*4) := cutCoordIsometry n
  let a (j : ℕ) := affinePull (canonicalAbsoluteCoords n).symm 0 (A.test j)
  have ha (j : ℕ) (y : Eucl (n*4)) : a j y=A.test j ((flat n).symm (E.symm y)) := by
    change affinePull (canonicalAbsoluteCoords n).symm 0 (A.test j) y=_
    rw [affinePull_apply,add_zero]
    rfl
  have hS (j : ℕ) : tsupport (a j : Eucl (n*4)→ℂ)⊆Metric.closedBall x (A.radius j) := by
    change tsupport (affinePull (canonicalAbsoluteCoords n).symm 0 (A.test j) : Eucl (n*4)→ℂ)⊆_
    rw [affinePull_tsupport]
    intro y hy
    have hs' : tsupport (fun z : Flat n => A.test j ((flat n).symm z))=
        (flat n).symm ⁻¹' tsupport (A.test j : Tuples n→ℂ) := by
      have e : (affinePull (flat n).symm (0:Tuples n) (A.test j) : Flat n→ℂ) =
          (fun z : Flat n => A.test j ((flat n).symm z)) := by
        funext z
        rw [affinePull_apply,add_zero]
      rw [←e,affinePull_tsupport]
      simp only [add_zero]
      rfl
    have hy' : E.symm y∈tsupport (fun z : Flat n => A.test j ((flat n).symm z)) := by
      rw [hs']
      have e : (canonicalAbsoluteCoords n).symm y=(flat n).symm (E.symm y) := rfl
      simpa only [mem_preimage,add_zero,e] using hy
    have hB := A.support j hy'
    rw [Metric.mem_closedBall] at hB ⊢
    change dist y (E (flat n w.config))≤_
    rw [← E.symm.isometry.dist_eq,LinearIsometryEquiv.symm_apply_apply]
    exact hB
  have hReal (j : ℕ) (y : Eucl (n*4)) : a j y=(((a j y).re:ℝ):ℂ) := by
    rw [ha]
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using A.real j (E.symm y)
  have hPos (j : ℕ) (y : Eucl (n*4)) : 0≤(a j y).re := by rw [ha]; exact A.pos j (E.symm y)
  have hMass (j : ℕ) : (∫ y,(a j y).re)=1 := by
    calc
      (∫ y,(a j y).re) = ∫ y,(A.test j ((flat n).symm (E.symm y))).re :=
        integral_congr_ae (Eventually.of_forall fun y => congrArg Complex.re (ha j y))
      _ = ∫ z : Flat n,(A.test j ((flat n).symm z)).re :=
        E.symm.measurePreserving.integral_comp E.symm.toHomeomorph.measurableEmbedding
          (fun z : Flat n => (A.test j ((flat n).symm z)).re)
      _ = 1 := A.mass j
  have hx : strictChronological ((canonicalAbsoluteCoords n).symm x) := by
    unfold x
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact w.2.property.2
  obtain ⟨U,g,hU,hxU,hg,_,hr⟩ :=
    canonical_OS_analytic_germ h (Nat.succ_pos w.1) x hx
  have he : g x=actualRealSchwinger h (relativeTimes w.config) (spaceGaps w.config) := by
    rw [←physicalDensity_eq_real_schwinger h w.config]
    have hEq := canonicalRealDensity_eq_local h hU hg.continuousOn hr
    exact (hEq ⟨hx,hxU⟩).symm
  have hlim := one_mask_tendsto x g hg a A.radius A.radiusTendsto hS hReal hPos hMass
  rw [he] at hlim
  apply hlim.congr'
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.1 hU x hxU
  filter_upwards [A.radiusTendsto.eventually (gt_mem_nhds hδ)] with j hj
  have hAU : tsupport (a j : Eucl (n*4)→ℂ)⊆U :=
    (hS j).trans ((Metric.closedBall_subset_ball hj).trans hδU)
  rw [←hr _ hAU,intrinsicVacuum_maskVector]
  change F n (fun _ => PUnit.unit) (affinePull (canonicalAbsoluteCoords n) 0 (a j)) =
    F n (fun _ => PUnit.unit) (A.test j)
  apply congrArg (fun f : Test n => F n (fun _ => PUnit.unit) f)
  ext y
  rw [affinePull_apply,add_zero,ha]
  change A.test j ((flat n).symm (E.symm (E (flat n y))))=A.test j y
  rw [LinearIsometryEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]


/-- The same native point vector has the genuine one-sided vacuum
matrix coefficient, including single-field insertions. -/
theorem actual_pointState_vacuum {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (V : PointWord→Hilb h.reflectedTimeData)
    (hMask : ∀ w (B : PointMasks w.config),Tendsto (maskVector h.reflectedTimeData B) atTop (𝓝 (V w)))
    (w : PointWord) :
    inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (V w) =
      actualRealSchwinger h (relativeTimes w.config) (spaceGaps w.config) :=
  tendsto_nhds_unique (tendsto_const_nhds.inner (hMask w (PointMasks.const w.config w.2.property)))
    (actual_mask_vacuum_tendsto h w (PointMasks.const w.config w.2.property))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

/-- The full native real packet interface: all compact regulators
converge in the original OS Hilbert space, with actual mixed/vacuum
coefficients, positive semigroup advance and joint strong continuity. -/
structure NativeRealPacketsData {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (V : PointWord → Hilb h.reflectedTimeData) : Prop where
  mask : ∀ w (A : PointMasks w.config),
    Tendsto (maskVector h.reflectedTimeData A) atTop (𝓝 (V w))
  vacuum : ∀ w, inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (V w) =
    actualRealSchwinger h (relativeTimes w.config) (spaceGaps w.config)
  advance : ∀ {m : ℕ} (a s : ℝ≥0) (p : PacketSpace m) (t : Fin m→ℝ),
    0<a → (∀ i,0<t i) →
      realSharpPacket h V (a+s) p t =
        intrinsicT_reflected h.reflectedTimeData s (realSharpPacket h V a p t)
  gram : ∀ {m n : ℕ} (a b : ℝ≥0) (p : PacketSpace m) (q : PacketSpace n)
      (t : Fin m→ℝ) (u : Fin n→ℝ),
      0<a → 0<b → (∀ i,0<t i) → (∀ i,0<u i) →
      inner ℂ (realSharpPacket h V a p t) (realSharpPacket h V b q u) =
        actualRealSchwinger h (Fin.append (fun i : Fin m => t i.rev) (Fin.cons ((a:ℝ)+b) u))
          (Fin.append (fun i : Fin m => -p.2 i.rev) (Fin.cons (q.1-p.1) q.2))
  joint_cont : ∀ (m : ℕ),
    ContinuousOn (fun w : ℝ≥0×PacketSpace m×(Fin m→ℝ) => realSharpPacket h V w.1 w.2.1 w.2.2)
      (Ioi (0:ℝ≥0) ×ˢ ((univ : Set (PacketSpace m)) ×ˢ positiveRealCutoffs m))

/-- Construct the actual OS P0 real packet data without a further point-state hypothesis. -/
theorem corrected_OS_native_real_packets {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ V : PointWord → Hilb h.reflectedTimeData, NativeRealPacketsData h V := by
  obtain ⟨V,hMask,hAdvance,hGram⟩ := corrected_OS_native_advance_and_relative_gram h
  have hg {m n : ℕ} (a b : ℝ≥0) (p : PacketSpace m) (q : PacketSpace n)
      (t : Fin m→ℝ) (u : Fin n→ℝ) (ha : 0<a) (hb : 0<b)
      (ht : ∀ i,0<t i) (hu : ∀ i,0<u i) :
      inner ℂ (realSharpPacket h V a p t) (realSharpPacket h V b q u) =
        actualRealSchwinger h (Fin.append (fun i : Fin m => t i.rev) (Fin.cons ((a:ℝ)+b) u))
          (Fin.append (fun i : Fin m => -p.2 i.rev) (Fin.cons (q.1-p.1) q.2)) := by
    simpa only [realSharpPacket,dite_eq_left ha,dite_eq_left hb,dite_eq_left ht,dite_eq_left hu] using
      hGram (a:ℝ) (b:ℝ) p.1 q.1 t p.2 u q.2 ha hb ht hu
  refine ⟨V,⟨hMask,actual_pointState_vacuum h V hMask,?_,hg,?_⟩⟩
  · intro m a s p t ha ht
    have hs : 0<a+s := lt_of_lt_of_le ha (self_le_add_right _ _)
    simpa only [realSharpPacket,dite_eq_left ha,dite_eq_left hs,dite_eq_left ht] using
      hAdvance a s p.1 t p.2 ha ht
  · intro m
    exact realSharpPacket_joint_continuous h V (fun a b p q t u ha hb ht hu => hg a b p q t u ha hb ht hu)

/-- The entire real base stage from a single primitive family: one
ambient extension, one canonical analytic real trace, and the actual
native real packets of that same trace. -/
theorem primitive_OS_native_real_stage {S : FlatScalarFamily} (hS : FlatScalarOSAnalyticInput S) :
    ∃ (F : ScalarFamily) (h : ScalarOSAnalyticInput F) (V : PointWord → Hilb h.reflectedTimeData),
      PrimitiveOSRealSliceData S h ∧ NativeRealPacketsData h V := by
  obtain ⟨F,h,hTrace⟩ := primitive_OS_real_slice hS
  obtain ⟨V,hV⟩ := corrected_OS_native_real_packets h
  exact ⟨F,h,V,hTrace,hV⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
