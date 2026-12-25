module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.FullTube

/-! The original physical Hilbert packets on the entire joint time
tube. The actual scalar density determines all their cut and vacuum
coefficients, with no stage restriction on the complex internal gaps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

private def fullAngleBase (m : ℕ) : Set (Fin m→ℝ) :=
  {x | ∀ i,|x i|<Real.pi/2}

private theorem full_angle_props (m : ℕ) : AngleProps (fullAngleBase m) := by
  refine ⟨?_,?_,?_,?_,fun _ hx=>hx⟩
  · rw [show fullAngleBase m=⋂ i : Fin m,{x : Fin m→ℝ | |x i|<Real.pi/2} by ext x; simp [fullAngleBase]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const
  · intro x hx y hy a b ha hb hab i
    exact abs_lt.mpr ((convex_Ioo (-(Real.pi/2)) (Real.pi/2)) (abs_lt.mp (hx i))
      (abs_lt.mp (hy i)) ha hb hab)
  · intro x hx y hy i
    exact (hy i).trans_lt (hx i)
  · intro i
    change |(0:ℝ)|<Real.pi/2
    simp [Real.pi_pos]

private theorem full_argument_domain (m : ℕ) :
    rightArgumentDomain (fullAngleBase m)=positiveProductTube m := by
  ext z
  exact ⟨fun h=>h.1,fun h=>⟨h,fun i=>Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (h i))⟩⟩

private theorem full_state_base (m : ℕ) :
    stateBase fullAngleBase m=fullAngleBase m := by
  ext z
  constructor
  · intro hz i
    change ∀ j,|(doubleAngleCLM m z) j|<Real.pi/2 at hz
    rw [doubleAngleCLM_apply] at hz
    simpa only [Fin.append_right,Fin.cons_succ] using hz (Fin.natAdd m i.succ)
  · intro hz
    change ∀ j,|(doubleAngleCLM m z) j|<Real.pi/2
    rw [doubleAngleCLM_apply]
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left,abs_neg] using hz i.rev
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [Real.pi_pos]
      · simpa only [Fin.append_right,Fin.cons_succ] using hz i

private theorem full_state_domain (m : ℕ) :
    rightArgumentDomain (stateBase fullAngleBase m)=positiveProductTube m := by
  rw [full_state_base,full_argument_domain]

/-- Actual full native complex packets, with the original half-plane
Hilbert semigroup and all positive anchor/cutoff times. -/
structure FullNativePacketsData {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (T : TimeTubeFamily)
    (W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData) : Prop where
  joint : ∀ m,ContinuousOn (fun x : ℝ≥0×PacketSpace m×(Fin m→ℂ) =>
    W m x.1 x.2.1 x.2.2) (Ioi (0:ℝ≥0)×ˢ(univ×ˢpositiveProductTube m))
  gram : ∀ m (a : ℝ≥0) p z,0<a → z∈positiveProductTube m →
    inner ℂ (W m a p z) (W m a p z) =
      T.eval (m+(m+1)) (independentCutTime z ((2*(a:ℝ):ℝ):ℂ) z)
        (independentCutSpace p.2 0 p.2)
  advance : ∀ m (a s : ℝ≥0) p z,0<a → z∈positiveProductTube m →
    W m (a+s) p z=intrinsicT_reflected h.reflectedTimeData s (W m a p z)
  cut : ∀ m n (p : PacketSpace m) (q : PacketSpace n) (l : Fin m→ℂ) (r : Fin n→ℂ) c,
    l∈positiveProductTube m → r∈positiveProductTube n → 0<c.re →
    fullGap h.reflectedTimeData (fun a=>W m a p l) (fun a=>W n a q r) c=
      T.eval (m+(n+1)) (independentCutTime l c r) (independentCutSpace p.2 (q.1-p.1) q.2)
  vacuum : ∀ m (a : ℝ≥0) p z,0<a → z∈positiveProductTube m →
    inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (W m a p z)=T.eval m z p.2

/-- From the actual full scalar time tube construct the actual native
Hilbert vectors with all positive internal real parts. The real
trace is the original density, and identifies both the true cut
coefficient and the one-sided vacuum coefficient. -/
theorem full_native_packets_with_real_trace {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    (T : TimeTubeFamily)
    (hTa : ∀ k x,AnalyticOnNhd ℂ (fun z=>T.eval k z x) (positiveProductTube k))
    (hTr : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x) :
    ∃ W,FullNativePacketsData h T W ∧
      (∀ m a,0<a → ∀ p,DifferentiableOn ℂ (W m a p) (positiveProductTube m)) ∧
      (∀ m a p t,0<a → (∀ i,0<t i) →
        W m a p (realVectorCutoff t)=realSharpPacket h V a p t) := by
  let J (k : ℕ) (x : Fin k→SpatialGap) (z : Fin k→ℂ) := T.eval k z x
  have hJa (k : ℕ) (_ : 0<k) (x : Fin k→SpatialGap) :
      AnalyticOnNhd ℂ (J k x) (rightArgumentDomain (fullAngleBase k)) := by
    rw [full_argument_domain]; exact hTa k x
  have hJc (k : ℕ) (_ : 0<k) : ContinuousOn
      (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => J k w.1 w.2)
      (univ×ˢrightArgumentDomain (fullAngleBase k)) := by
    rw [full_argument_domain]
    exact (T.joint_cont k).comp continuous_swap.continuousOn (fun w hw=>⟨hw.2,hw.1⟩)
  obtain ⟨W,hW⟩ := native_stage_from_trace h hV full_angle_props hJa hJc (fun k _=>hTr k)
  refine ⟨W,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro m
    rw [←full_state_domain]
    exact hW.joint m
  · intro m a p z ha hz
    exact hW.gram m a p z ha (full_state_domain m ▸ hz)
  · intro m a s p z ha hz
    exact hW.advance m a s p z ha (full_state_domain m ▸ hz)
  · intro m n p q l r c hl hr hc
    have hl' : l∈rightArgumentDomain (stateBase fullAngleBase m) := full_state_domain m ▸ hl
    have hr' : r∈rightArgumentDomain (stateBase fullAngleBase n) := full_state_domain n ▸ hr
    let U (a : ℝ≥0) := W m a p l
    let R (a : ℝ≥0) := W n a q r
    let x := independentCutSpace p.2 (q.1-p.1) q.2
    let f (z : Fin 1→ℂ) := fullGap h.reflectedTimeData U R (z 0)
    let g (z : Fin 1→ℂ) := T.eval (m+(n+1)) (independentCutTime l (z 0) r) x
    have hU (a b : ℝ≥0) (ha : 0<a) : U (a+b)=intrinsicT_reflected h.reflectedTimeData b (U a) :=
      hW.advance m a b p l ha hl'
    have hR (a b : ℝ≥0) (ha : 0<a) : R (a+b)=intrinsicT_reflected h.reflectedTimeData b (R a) :=
      hW.advance n a b q r ha hr'
    have hF : DifferentiableOn ℂ f (positiveProductTube 1) :=
      (fullGap_holomorphic h.reflectedTimeData U R hU hR).comp (differentiableOn_apply (𝕜:=ℂ) (0:Fin 1) _)
        (fun z hz=>hz 0)
    have hMap (z : Fin 1→ℂ) : DifferentiableAt ℂ (fun z : Fin 1→ℂ => independentCutTime l (z 0) r) z := by
      apply differentiableAt_pi.mpr
      intro i
      refine Fin.addCases (fun i=>?_) (fun i=>?_) i
      · simp only [independentCutTime,Fin.append_left]; exact differentiableAt_const _
      · refine Fin.cases ?_ (fun i=>?_) i
        · simp only [independentCutTime,Fin.append_right,Fin.cons_zero]; exact differentiableAt_apply (𝕜:=ℂ) (0:Fin 1) z
        · simp only [independentCutTime,Fin.append_right,Fin.cons_succ]; exact differentiableAt_const _
    have hG : DifferentiableOn ℂ g (positiveProductTube 1) :=
      (T.time_hol _ x).comp (fun z _=> (hMap z).differentiableWithinAt)
        (fun z hz=>independentCutPositive hl (hz 0) hr)
    have hReal (t : Fin 1→ℝ) (ht : realVectorCutoff t∈positiveProductTube 1) :
        f (realVectorCutoff t)=g (realVectorCutoff t) := by
      let a : ℝ≥0 := ⟨t 0/2,by have hh : 0<t 0 := ht 0; positivity⟩
      have ha : 0<a := by exact div_pos (show 0<t 0 from ht 0) (by norm_num)
      have haE : 2*(a:ℝ)=t 0 := by change 2*(t 0/2)=_; ring
      have hCut : independentCutTime l (((a:ℝ)+(a:ℝ):ℝ):ℂ) r∈rightArgumentDomain (fullAngleBase (m+(n+1))) := by
        rw [full_argument_domain]
        exact independentCutPositive hl (by simpa only [Complex.ofReal_re] using (add_pos ha ha : 0<(a:ℝ)+(a:ℝ))) hr
      have hMix := hW.mixed m n a a p q l r ha ha hl' hr' hCut
      rw [←two_mul,haE] at hMix
      change fullGap h.reflectedTimeData U R (t 0:ℂ)=T.eval _ (independentCutTime l (t 0:ℂ) r) x
      rw [←haE,fullGap_real_exact _ _ _ hU hR ha,haE]
      exact hMix
    have hD : IsOpen (positiveProductTube 1) := by rw [←full_argument_domain]; exact rightArgumentDomain_open (full_angle_props _).open'
    have hEq := eq_of_real_along_physical_vertical hD hF hG hReal (z:=fun _=>c)
      (fun t ht => by
        rw [←full_argument_domain]
        apply rightArgumentDomain_vertical (fun _ hx _ hy=>(full_angle_props 1).solid hx hy) _ ht
        rw [full_argument_domain]; exact fun _=>hc)
    exact hEq
  · intro m a p z ha hz
    have hWa := hW.holomorphic m a ha p
    rw [full_state_base] at hWa
    exact native_vacuum_on_actual_domain h hV (full_angle_props m).open'
      (fun _ hx _ hy=>(full_angle_props m).solid hx hy) (J m)
      (fun x=>by rw [full_argument_domain]; exact T.time_hol m x) (hTr m)
      ha p hWa (fun t ht=>hW.real m a p t ha ht) (full_argument_domain m ▸ hz)

  · intro m a ha p
    rw [←full_state_domain]
    exact hW.holomorphic m a ha p
  · exact hW.real

/-- The existing scalar-tube interface is the projection of the same
actual complex-packet construction with its native real trace. -/
theorem full_native_packets_from_time_tube {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    (T : TimeTubeFamily)
    (hTa : ∀ k x,AnalyticOnNhd ℂ (fun z=>T.eval k z x) (positiveProductTube k))
    (hTr : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x) :
    ∃ W,FullNativePacketsData h T W := by
  obtain ⟨W,hW,_,_⟩ := full_native_packets_with_real_trace h hV T hTa hTr
  exact ⟨W,hW⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
