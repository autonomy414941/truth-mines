module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.WickLine
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

/-!
# Analytic continuation of the Euclidean Ward identity

The real affine chart converts the Euclidean rotation generator into
the actual kinetic Ward polynomial in the complex dilation parameter.
At the Minkowski value it is the genuine boost generator, up to a
fixed Schwartz derivative multiplied by the cutoff. Joint tempered
boundary convergence removes that term.
-/

public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap InnerProductSpace ContDiff

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

local notation "S3" => EuclideanSpace ℝ (Fin 3)

private theorem chart_support_image (n : ℕ) (d r : ℝ) (hr : r≠0) (f : Test n) :
    tsupport (wickChartTest n d r hr f:AbsoluteTuple n→ℂ)=
    wickChart n d r hr '' tsupport (f:AbsoluteTuple n→ℂ) := by
  rw [wickChartTest_support]
  ext x
  constructor
  · intro hx
    exact ⟨(wickChart n d r hr).symm x,hx,(wickChart n d r hr).apply_symm_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    change (wickChart n d r hr).symm (wickChart n d r hr y)∈tsupport (f:AbsoluteTuple n→ℂ)
    rwa [Homeomorph.symm_apply_apply]

theorem chronological_injective {k : ℕ} {x : AbsoluteTuple (k+1)}
    (h : timeGaps x∈positiveProductTube k) : Function.Injective x := by
  have hm : StrictMono (fun i : Fin (k+1)=>x i 0) :=
    Fin.strictMono_iff_lt_succ.2 fun i=>sub_pos.mp (h i)
  intro i j hij
  exact hm.injective (congrArg (fun y : Euclidean4=>y 0) hij)

private def timeTest {n : ℕ} (u : S3) (f : Test n) : Test n :=
  linearFieldTest (slotLinear n (timeFromSpace u)) f
private def spaceTest {n : ℕ} (u : S3) (f : Test n) : Test n :=
  linearFieldTest (slotLinear n (spaceFromTime u)) f
private def offsetTest {n : ℕ} (u : S3) (f : Test n) : Test n :=
  LineDeriv.lineDerivOpCLM ℂ (Test n) (wardOffset n u) f

private theorem offset_support {n : ℕ} (u : S3) (f : Test n) :
    tsupport (offsetTest u f:AbsoluteTuple n→ℂ)⊆tsupport (f:AbsoluteTuple n→ℂ) := by
  rw [offsetTest,LineDeriv.lineDerivOpCLM_apply]
  exact SchwartzMap.tsupport_lineDerivOp_subset _ _

private theorem inherit_compact {n : ℕ} {f g : Test n}
    (hf : IsCompact (tsupport (f:AbsoluteTuple n→ℂ)))
    (h : tsupport (g:AbsoluteTuple n→ℂ)⊆tsupport (f:AbsoluteTuple n→ℂ)) :
    IsCompact (tsupport (g:AbsoluteTuple n→ℂ)) :=
  hf.of_isClosed_subset (isClosed_tsupport _) h

theorem chartTest_compact (n : ℕ) (d r : ℝ) (hr : r≠0) (f : Test n)
    (hf : IsCompact (tsupport (f:AbsoluteTuple n→ℂ))) :
    IsCompact (tsupport (wickChartTest n d r hr f:AbsoluteTuple n→ℂ)) := by
  rw [chart_support_image]
  exact hf.image (wickChart n d r hr).continuous

theorem chartTest_chronological (k : ℕ) (d M r : ℝ) (hd : 0<d) (hM : 0<M) (hr : r≠0)
    (hrs : (r:ℂ)∈wickStrip d M) (f : Test (k+1))
    (hG : ∀ x∈tsupport (f:AbsoluteTuple (k+1)→ℂ), ∀ i, |(timeGaps x i).re|≤M) :
    ∀ y∈tsupport (wickChartTest (k+1) d r hr f:AbsoluteTuple (k+1)→ℂ),
      timeGaps y∈positiveProductTube k := by
  intro y hy
  rw [chart_support_image] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  have ht : timeGaps (wickChart (k+1) d r hr x)=wickTimes d (r:ℂ) x :=
    funext fun i=>wickChart_timeGaps k d r hr x i
  rw [ht]
  exact wickTimes_mem hd hM hrs (hG x hx)

private theorem real_wick_ward {F : TimeTubeFamily} {S : Family PUnit} (h : EuclideanTrace F S)
    (k : ℕ) (u : S3) (hu : inner ℝ u u=1) (d M r : ℝ) (hd : 0<d) (hM : 0<M) (hr : r≠0)
    (hrs : (r:ℂ)∈wickStrip d M)
    (f : Test (k+1)) (hf : IsCompact (tsupport (f:AbsoluteTuple (k+1)→ℂ)))
    (hG : ∀ x∈tsupport (f:AbsoluteTuple (k+1)→ℂ), ∀ i, |(timeGaps x i).re|≤M) :
    wickPair F k d r (timeTest u f)-(r:ℂ)^2*wickPair F k d r (spaceTest u f)-
      ((r:ℂ)*(d:ℂ))*wickPair F k d r (offsetTest u f)=0 := by
  let g := wickChartTest (k+1) d r hr f
  let J := slotLinear (k+1) (rotationGenerator u)
  let jg := linearFieldTest J g
  have hg : IsCompact (tsupport (g:AbsoluteTuple (k+1)→ℂ)) :=
    chartTest_compact _ _ _ _ _ hf
  have hchron : ∀ y∈tsupport (g:AbsoluteTuple (k+1)→ℂ), timeGaps y∈positiveProductTube k :=
    chartTest_chronological k d M r hd hM hr hrs f hG
  have hZ := euclidean_ward h (k+1) u hu g hg (fun y hy=>chronological_injective (hchron y hy))
  have hc : IsCompact (tsupport (jg:AbsoluteTuple (k+1)→ℂ)) :=
    inherit_compact hg (linearFieldTest_support J g)
  have hjg : (∫ y,F.eval k (timeGaps y) (spaceGaps y)*jg y)=0 := by
    rw [←h.chronological k jg hc (fun y hy=>hchron y (linearFieldTest_support J g hy))]
    exact hZ
  have hc0 := wickChart_integral_zero (k+1) d r hr _ hjg
  let P (x : AbsoluteTuple (k+1)) := F.eval k (wickTimes d (r:ℂ) x) (spaceGaps x)
  have hc1 : (∫ x,P x*jg (wickChart (k+1) d r hr x))=0 := by
    convert hc0 using 1
    apply integral_congr_ae
    filter_upwards with x
    rw [show timeGaps (wickChart (k+1) d r hr x)=wickTimes d (r:ℂ) x from
      funext fun i=>wickChart_timeGaps k d r hr x i,wickChart_spaceGaps]
  have ht : tsupport (timeTest u f:AbsoluteTuple (k+1)→ℂ)⊆tsupport (f:AbsoluteTuple (k+1)→ℂ) :=
    linearFieldTest_support _ _
  have hs : tsupport (spaceTest u f:AbsoluteTuple (k+1)→ℂ)⊆tsupport (f:AbsoluteTuple (k+1)→ℂ) :=
    linearFieldTest_support _ _
  have ho := offset_support u f
  have hT : Integrable (fun x=>P x*timeTest u f x) :=
    wickPair_integrable F k d M hd hM _ (inherit_compact hf ht) (fun x hx=>hG x (ht hx)) r hrs
  have hS : Integrable (fun x=>P x*spaceTest u f x) :=
    wickPair_integrable F k d M hd hM _ (inherit_compact hf hs) (fun x hx=>hG x (hs hx)) r hrs
  have hO : Integrable (fun x=>P x*offsetTest u f x) :=
    wickPair_integrable F k d M hd hM _ (inherit_compact hf ho) (fun x hx=>hG x (ho hx)) r hrs
  calc
    _ = ∫ x,P x*timeTest u f x-(r:ℂ)^2*(P x*spaceTest u f x)-
        ((r:ℂ)*(d:ℂ))*(P x*offsetTest u f x) := by
      have hI := integral_sub (hT.sub (hS.const_mul ((r:ℂ)^2))) (hO.const_mul ((r:ℂ)*(d:ℂ)))
      simp only [Pi.sub_apply] at hI
      rw [integral_sub hT (hS.const_mul _),integral_const_mul,integral_const_mul] at hI
      simpa only [Pi.sub_apply,wickPair,P] using hI.symm
    _ = ∫ x,((-r:ℝ):ℂ)*(P x*jg (wickChart (k+1) d r hr x)) := by
      apply integral_congr_ae
      filter_upwards with x
      have hK := wickChart_kinetic (k+1) u d r hr f x
      change (-r:ℝ)•jg (wickChart (k+1) d r hr x)=
        timeTest u f x-r^2•spaceTest u f x-(r*d)•offsetTest u f x at hK
      simp only [Complex.real_smul,ofReal_neg,ofReal_pow,ofReal_mul] at hK
      simp only [ofReal_neg]
      linear_combination -P x*hK
    _ = 0 := by rw [integral_const_mul,hc1,mul_zero]

theorem wickPair_minusI (F : TimeTubeFamily) (k : ℕ) (d : ℝ) (f : Test (k+1)) :
    wickPair F k d (-I) f=absolutePair F k (fun _=>d) f := by
  unfold wickPair absolutePair
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  funext i
  simp [wickTimes,sub_eq_add_neg]

private theorem boundary_absolute_add {F : TimeTubeFamily} {W : DistributionFamily}
    (h : FourierLaplaceBoundary F W) (k : ℕ) (s : Fin k→ℝ) (hs : s∈positiveRealCutoffs k)
    (f g : Test (k+1)) :
    absolutePair F k s (f+g)=absolutePair F k s f+absolutePair F k s g := by
  unfold absolutePair
  simp only [add_apply,mul_add]
  exact integral_add (h.cutoff_integrable k s hs f) (h.cutoff_integrable k s hs g)

/-- The actual Wick rotation gives the boost Ward identity at positive
real cutoff, with a term linear in that cutoff. -/
private theorem boost_ward_at_cutoff {F : TimeTubeFamily} {S : Family PUnit} {W : DistributionFamily}
    (h : EuclideanTrace F S) (hW : FourierLaplaceBoundary F W)
    (k : ℕ) (u : S3) (hu : inner ℝ u u=1) (d : ℝ) (hd : 0<d)
    (f : Test (k+1)) (hf : IsCompact (tsupport (f:AbsoluteTuple (k+1)→ℂ))) :
    absolutePair F k (fun _=>d) (linearFieldTest (slotLinear (k+1) (boostGenerator u)) f)+
      (I*(d:ℂ))*absolutePair F k (fun _=>d) (offsetTest u f)=0 := by
  obtain ⟨M,hM,hG⟩ := compact_gap_bound hf
  have ht : tsupport (timeTest u f:AbsoluteTuple (k+1)→ℂ)⊆tsupport (f:AbsoluteTuple (k+1)→ℂ) :=
    linearFieldTest_support _ _
  have hs : tsupport (spaceTest u f:AbsoluteTuple (k+1)→ℂ)⊆tsupport (f:AbsoluteTuple (k+1)→ℂ) :=
    linearFieldTest_support _ _
  have ho := offset_support u f
  have hT := wickPair_hol F k d M hd hM _ (inherit_compact hf ht) (fun x hx=>hG x (ht hx))
  have hS := wickPair_hol F k d M hd hM _ (inherit_compact hf hs) (fun x hx=>hG x (hs hx))
  have hO := wickPair_hol F k d M hd hM _ (inherit_compact hf ho) (fun x hx=>hG x (ho hx))
  let G (z : ℂ) := wickPair F k d z (timeTest u f)-z^2*wickPair F k d z (spaceTest u f)-
    (z*(d:ℂ))*wickPair F k d z (offsetTest u f)
  have hHol : DifferentiableOn ℂ G (wickStrip d M) :=
    (hT.sub ((differentiableOn_id.pow 2).mul hS)).sub ((differentiableOn_id.mul_const _).mul hO)
  have h0 := wickLine_identity hd hM hHol (fun r hr hs=>real_wick_ward h k u hu d M r hd hM hr hs f hf hG)
  dsimp only [G] at h0
  simp only [wickPair_minusI,neg_sq,I_sq,sub_neg_eq_add,neg_mul] at h0
  change absolutePair F k (fun _=>d) (linearFieldTest (slotLinear (k+1)
      (spaceFromTime u+timeFromSpace u)) f)+_=0
  rw [slotLinear_add,linearFieldTest_add,boundary_absolute_add hW k _ (fun _=>hd)]
  change absolutePair F k (fun _=>d) (spaceTest u f)+absolutePair F k (fun _=>d) (timeTest u f)+_=0
  linear_combination h0

theorem cutoff_const_tendsto (k : ℕ) :
    Tendsto (fun t : ℝ=>fun _ : Fin k=>t) (𝓝[>] (0:ℝ))
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) := by
  simpa using positive_ray_tendsto (fun _ : Fin k=>(1:ℝ)) (fun _=>zero_lt_one)

/-- No formal differentiation of the distributional boundary is used:
the fixed derivative error goes to zero in the genuine joint limit. -/
theorem boost_ward_compact {F : TimeTubeFamily} {S : Family PUnit} {W : DistributionFamily}
    (h : EuclideanTrace F S) (hW : FourierLaplaceBoundary F W)
    (k : ℕ) (u : S3) (hu : inner ℝ u u=1) (f : Test (k+1))
    (hf : IsCompact (tsupport (f:AbsoluteTuple (k+1)→ℂ))) :
    W (k+1) (linearFieldTest (slotLinear (k+1) (boostGenerator u)) f)=0 := by
  let A := linearFieldTest (slotLinear (k+1) (boostGenerator u)) f
  let B := offsetTest u f
  have hA := (hW.cutoff_limit k A).comp (cutoff_const_tendsto k)
  have hB := (hW.cutoff_limit k B).comp (cutoff_const_tendsto k)
  have hD : Tendsto (fun d : ℝ=>(I*(d:ℂ))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun d : ℝ=>I*(d:ℂ)) := continuous_const.mul Complex.continuous_ofReal
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht := hA.add (hD.mul hB)
  simp only [zero_mul,add_zero] at ht
  have hz : ∀ᶠ d : ℝ in 𝓝[>] 0, absolutePair F k (fun _=>d) A+
      (I*(d:ℂ))*absolutePair F k (fun _=>d) B=0 := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact boost_ward_at_cutoff h hW k u hu d hd f hf
  exact tendsto_nhds_unique ht ((tendsto_const_nhds (x:=(0:ℂ))).congr' (hz.mono fun _ h=>h.symm))

/-- Compact support suffices to check the vanishing of any continuous
functional on the full Schwartz space. -/
theorem continuous_zero_of_compact (n : ℕ) (T : Test n→ℂ) (hT : Continuous T)
    (hcompact : ∀ f : Test n, IsCompact (tsupport (f:AbsoluteTuple n→ℂ)) → T f=0)
    (f : Test n) : T f=0 := by
  exact continuous_zero_on_of_compact T hT univ (fun g hg _=>hcompact g hg) f (subset_univ _)

/-- Extend the Ward equation from compact tests to every genuine
Schwartz test by strong Schwartz cutoff convergence. -/
theorem boost_ward {F : TimeTubeFamily} {S : Family PUnit} {W : DistributionFamily}
    (h : EuclideanTrace F S) (hW : FourierLaplaceBoundary F W)
    (k : ℕ) (u : S3) (hu : inner ℝ u u=1) (f : Test (k+1)) :
    W (k+1) (linearFieldTest (slotLinear (k+1) (boostGenerator u)) f)=0 :=
  continuous_zero_of_compact (k+1) _
    ((W (k+1)).continuous.comp (linearFieldTest (slotLinear (k+1) (boostGenerator u))).continuous)
    (boost_ward_compact h hW k u hu) f

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
