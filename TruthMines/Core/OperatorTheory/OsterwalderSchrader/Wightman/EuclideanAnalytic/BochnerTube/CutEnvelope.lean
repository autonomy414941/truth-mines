module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.AngularEnvelope
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.AngularStages

/-! The actual bounded common envelope of open physical reflected cut charts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

private def angularChartTube {d : ℕ} (A : Set (RealLog d)) : Set (ComplexLog d) :=
  logIm ⁻¹' A

private theorem angularChartTube_open {d : ℕ} {A : Set (RealLog d)} (hA : IsOpen A) :
    IsOpen (angularChartTube A) := hA.preimage logIm_continuous

private theorem angularChartTube_eq_logTube {d : ℕ} {A : Set (RealLog d)}
    (hA : IsOpen A) (hC : Convex ℝ A) :
    angularChartTube A = logTube A := by
  have h : interior (convexHull ℝ A)=A := by rw [hC.convexHull_eq,hA.interior_eq]
  ext z
  change logIm z∈A ↔ logIm z∈interior (convexHull ℝ A)
  rw [h]

private def joinLog {d : ℕ} (x y : RealLog d) : ComplexLog d :=
  ofRealLog x + I • ofRealLog y

@[simp] private theorem joinLog_im {d : ℕ} (x y : RealLog d) :
    logIm (joinLog x y) = y := by
  ext i
  simp [logIm,joinLog,ofRealLog,Complex.mul_im]

@[simp] private theorem joinLog_zero {d : ℕ} (x : RealLog d) : joinLog x 0 = ofRealLog x := by
  ext i
  simp [joinLog,ofRealLog]

private theorem joinLog_continuous_in_real {d : ℕ} (y : RealLog d) :
    Continuous (fun x => joinLog x y) := by
  have h : Continuous (ofRealLog (d := d)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp <|
      continuous_pi fun i => Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)
  exact h.add continuous_const

private theorem joinLog_on_line {d : ℕ} (x w : RealLog d) (z : ℂ) :
    joinLog (x+z.re • w) (z.im • w) = ofRealLog x+z • ofRealLog w := by
  ext i
  simp [joinLog,ofRealLog]
  calc
    _ = (x i:ℂ)+((z.re:ℂ)+(z.im:ℂ)*I)*(w i:ℂ) := by ring
    _ = _ := by rw [Complex.re_add_im]

/-- One log-angle envelope of the genuine reflected cut charts. All
cut charts are joined by the real OS germ they already share. A common
pointwise normalized bound, and continuity in the spatial parameters,
survive extension to the full open convex hull. No envelope, gluing
identity, or uniform bound on the filled hull is assumed. -/
private theorem actual_log_cut_envelope {d : ℕ} {J P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] (j₀ : J)
    (A : J → Set (RealLog d)) (hA : ∀ j, IsOpen (A j)) (hCv : ∀ j, Convex ℝ (A j))
    (h₀ : ∀ j, (0:RealLog d) ∈ A j)
    (G : J → P → ComplexLog d → ℂ) (g : P → RealLog d → ℂ)
    (hG : ∀ j p, DifferentiableOn ℂ (G j p) (angularChartTube (A j)))
    (hCont : ∀ j, ContinuousOn (fun w : P×ComplexLog d => G j w.1 w.2)
      ((univ : Set P) ×ˢ angularChartTube (A j)))
    (hReal : ∀ j p x, G j p (ofRealLog x) = g p x)
    {M R : ℝ} (hM : 0≤M) (hR : 0≤R)
    (hBound : ∀ j p z, z∈angularChartTube (A j) → ‖G j p z‖≤M)
    (hRad : ∀ j v, v∈A j → ‖v‖≤R) :
    ∃ W : P → ComplexLog d → ℂ,
      (∀ p, AnalyticOnNhd ℂ (W p) (logTube (⋃ j, A j))) ∧
      ContinuousOn (fun w : P×ComplexLog d => W w.1 w.2) ((univ : Set P) ×ˢ logTube (⋃ j, A j)) ∧
      (∀ p z, z∈logTube (⋃ j, A j) → ‖W p z‖≤M) ∧
      (∀ p x, W p (ofRealLog x)=g p x) := by
  classical
  let B := ⋃ j, A j
  have hSub (j : J) : A j⊆interior (convexHull ℝ B) := by
    calc
      A j = interior (A j) := (hA j).interior_eq.symm
      _ ⊆ _ := interior_mono ((Set.subset_iUnion A j).trans (subset_convexHull ℝ B))
  have hOrigin := hSub j₀ (h₀ j₀)
  have hOverlap (i j : J) (p : P) :
      EqOn (G i p) (G j p) (angularChartTube (A i)∩angularChartTube (A j)) := by
    have ht : angularChartTube (A i)∩angularChartTube (A j) = logTube (A i∩A j) :=
      angularChartTube_eq_logTube ((hA i).inter (hA j)) ((hCv i).inter (hCv j))
    have hzero : (0:RealLog d)∈interior (convexHull ℝ (A i∩A j)) := by
      rw [((hCv i).inter (hCv j)).convexHull_eq,((hA i).inter (hA j)).interior_eq]
      exact ⟨h₀ i,h₀ j⟩
    rw [ht]
    apply logTube_eqOn_of_real _ hzero
    · rw [←ht]
      exact (hG i p).mono inter_subset_left
    · rw [←ht]
      exact (hG j p).mono inter_subset_right
    · intro x
      rw [hReal i p x,hReal j p x]
  let H (p : P) (z : ComplexLog d) :=
    if h : ∃ j, z∈angularChartTube (A j) then G h.choose p z else 0
  have hH (j : J) (p : P) : EqOn (H p) (G j p) (angularChartTube (A j)) := by
    intro z hz
    let q : ∃ i, z∈angularChartTube (A i) := ⟨j,hz⟩
    simp only [H,dite_eq_left q]
    exact hOverlap q.choose j p ⟨q.choose_spec,hz⟩
  have hRay : rayHull B⊆B := by
    intro y hy
    rcases hy with rfl|⟨v,hv,t,ht,rfl⟩
    · exact mem_iUnion.mpr ⟨j₀,h₀ j₀⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hv
      have hc := hCv j (h₀ j) hj (show 0≤1-t by linarith [ht.2]) ht.1 (by ring : (1-t)+t=1)
      exact mem_iUnion.mpr ⟨j,by simpa only [smul_zero,zero_add] using hc⟩
  let F (p : P) (x y : RealLog d) := H p (joinLog x y)
  have hFR (p : P) (x : RealLog d) : F p x 0 = g p x := by
    change H p (joinLog x 0) = g p x
    rw [joinLog_zero]
    have ha : ofRealLog x∈angularChartTube (A j₀) := by
      change logIm (ofRealLog x)∈A j₀
      rw [←joinLog_zero x,joinLog_im]
      exact h₀ j₀
    exact (hH j₀ p ha).trans (hReal j₀ p x)
  have hCR (p : P) (y : RealLog d) (hy : y∈rayHull B) : Continuous (fun x => F p x y) := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hRay hy)
    have hM' (x : RealLog d) : joinLog x y∈angularChartTube (A j) := by
      change logIm (joinLog x y)∈A j
      rwa [joinLog_im]
    have hF : (fun x => F p x y) = fun x => G j p (joinLog x y) := funext fun x => hH j p (hM' x)
    rw [hF]
    have h := (hG j p).continuousOn.comp (joinLog_continuous_in_real y).continuousOn
      (fun x (_ : x∈univ) => hM' x)
    exact continuousOn_univ.mp h
  have hNorm (p : P) (y : RealLog d) (hy : y∈rayHull B) (x : RealLog d) : ‖F p x y‖≤M := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hRay hy)
    have hz : joinLog x y∈angularChartTube (A j) := by
      change logIm (joinLog x y)∈A j
      rwa [joinLog_im]
    change ‖H p (joinLog x y)‖≤M
    rw [hH j p hz]
    exact hBound j p _ hz
  have hLine (p : P) (v : RealLog d) (hv : v∈B) (hv₀ : 0<‖v‖) (x : RealLog d) :
      DifferentiableOn ℂ (fun z : ℂ => F p (x+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
        {z | z.im∈Icc (0:ℝ) ‖v‖} := by
    let e := ‖v‖⁻¹ • v
    let T : ℂ →L[ℂ] ComplexLog d := (ContinuousLinearMap.id ℂ ℂ).smulRight (ofRealLog e)
    let r := fun z : ℂ => ofRealLog x+T z
    have hr : ∀ z, AnalyticAt ℂ r z := fun z => analyticAt_const.add (T.analyticAt z)
    have hEq : (fun z : ℂ => F p (x+z.re • e) (z.im • e)) = H p ∘ r := by
      funext z
      rw [show F p (x+z.re • e) (z.im • e) = H p (joinLog (x+z.re • e) (z.im • e)) by rfl,joinLog_on_line]
      rfl
    change DifferentiableOn ℂ (fun z : ℂ => F p (x+z.re • e) (z.im • e)) _
    rw [hEq]
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    have hMap : MapsTo r {z : ℂ | z.im∈Icc (0:ℝ) ‖v‖} (angularChartTube (A j)) := by
      intro z hz
      have ht : z.im/‖v‖∈Icc (0:ℝ) 1 :=
        ⟨div_nonneg hz.1 hv₀.le,(div_le_one₀ hv₀).2 hz.2⟩
      have hc := hCv j (h₀ j) hj (sub_nonneg.mpr ht.2) ht.1
        (by ring : (1-z.im/‖v‖)+z.im/‖v‖=1)
      change logIm (ofRealLog x+z • ofRealLog e) ∈ A j
      rw [←joinLog_on_line,joinLog_im]
      simpa only [e,smul_zero,zero_add,div_eq_mul_inv,mul_smul] using hc
    exact ((hG j p).comp (fun z _ => (hr z).differentiableAt.differentiableWithinAt) hMap).congr
      (fun z hz => hH j p (hMap hz))
  have hPar (p : P) (x : RealLog d) : ContinuousAt (fun p => F p x 0) p := by
    have hp : (p,ofRealLog x) ∈ (univ : Set P) ×ˢ angularChartTube (A j₀) := by
      refine ⟨mem_univ _,?_⟩
      change logIm (ofRealLog x) ∈ A j₀
      rw [←joinLog_zero x,joinLog_im]
      exact h₀ j₀
    have ho : IsOpen ((univ : Set P) ×ˢ angularChartTube (A j₀)) :=
      isOpen_univ.prod (angularChartTube_open (hA j₀))
    have ha := (hCont j₀ _ hp).continuousAt (ho.mem_nhds hp)
    have he : (fun p => F p x 0) = fun p => G j₀ p (ofRealLog x) :=
      funext fun p => (hFR p x).trans (hReal j₀ p x).symm
    rw [he]
    change ContinuousAt ((fun w : P×ComplexLog d => G j₀ w.1 w.2) ∘ fun q : P => (q,ofRealLog x)) p
    have hb : ContinuousAt (fun q : P => (q,ofRealLog x)) p :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ha.comp_of_eq (f := fun q : P => (q,ofRealLog x)) (x := p) hb rfl
  obtain ⟨hA',hE,hN,hC⟩ := actual_parametric_bounded_log_extension B hOrigin F hM hR
    (fun v hv => by obtain ⟨j,hj⟩ := mem_iUnion.mp hv; exact hRad j v hj) hCR hNorm hLine hPar
  exact ⟨actualParametricLogLift F,hA',hC,hN,fun p x => (hE p x).trans (hFR p x)⟩


private theorem physicalExp_analytic_everywhere {d : ℕ} (w : ComplexLog d) :
    AnalyticAt ℂ physicalExp w := by
  apply AnalyticAt.pi
  intro i
  exact analyticAt_cexp.comp ((PiLp.proj 2 (fun _ : Fin d => ℂ) i : ComplexLog d →L[ℂ] ℂ).analyticAt w)

/-- Re-norm the genuine physical angle coordinates in the Euclidean log space
without changing either their convex hull or the cut domains. -/
theorem actual_physical_open_cut_envelope {d : ℕ} {J P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] (j₀ : J)
    (A : J→Set (Fin d→ℝ)) (hA : ∀ j,IsOpen (A j)) (hCv : ∀ j,Convex ℝ (A j))
    (h₀ : ∀ j,(0:Fin d→ℝ)∈A j)
    (hAng : ∀ j y,y∈A j → ∀ i,|y i|<Real.pi/2)
    (F : J→P→(Fin d→ℂ)→ℂ) (g : P→RealLog d→ℂ)
    (hF : ∀ j p,DifferentiableOn ℂ (F j p) (rightArgumentDomain (A j)))
    (hC : ∀ j,ContinuousOn (fun w : P×(Fin d→ℂ) => F j w.1 w.2)
      ((univ : Set P)×ˢ rightArgumentDomain (A j)))
    (hReal : ∀ j p x,F j p (fun i => ((Real.exp (x i):ℝ):ℂ))=g p x)
    {M : ℝ} (hM : 0≤M)
    (hBd : ∀ j p z,z∈rightArgumentDomain (A j)→‖F j p z‖≤M) :
    let C := convexHull ℝ (⋃ j,A j)
    ∃ G : P→(Fin d→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (G p) (rightArgumentDomain C)) ∧
      ContinuousOn (fun w : P×(Fin d→ℂ) => G w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain C) ∧
      (∀ p x,G p (fun i => ((Real.exp (x i):ℝ):ℂ))=g p x) ∧
      ∀ p z,z∈rightArgumentDomain C → ‖G p z‖≤M := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  let B (j : J) := L '' A j
  have hBo (j : J) : IsOpen (B j) := L.toHomeomorph.isOpenMap _ (hA j)
  have hBv (j : J) : Convex ℝ (B j) := (hCv j).linear_image L.toLinearEquiv.toLinearMap
  have hB₀ (j : J) : (0:RealLog d)∈B j := ⟨0,h₀ j,map_zero L⟩
  have hRaw (j : J) {w : ComplexLog d} (hw : w∈angularChartTube (B j)) :
      (fun i => (w i).im)∈A j := by
    change L (fun i => (w i).im)∈L '' A j at hw
    obtain ⟨x,hx,he⟩ := hw
    exact L.injective he ▸ hx
  have hMap (j : J) : MapsTo physicalExp (angularChartTube (B j)) (rightArgumentDomain (A j)) := by
    intro w hw
    have hθ (i : Fin d) : |(w i).im|<Real.pi/2 := hAng j _ (hRaw j hw) i
    refine ⟨?_,?_⟩
    · intro i
      change 0 < (Complex.exp (w i)).re
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hθ i)))
    · have hEq : (fun i => (physicalExp w i).arg) = fun i => (w i).im := by
        funext i
        change (Complex.exp (w i)).arg=(w i).im
        rw [←Complex.log_im,Complex.log_exp] <;> nlinarith [(abs_lt.mp (hθ i)).1,(abs_lt.mp (hθ i)).2,Real.pi_pos]
      rw [hEq]
      exact hRaw j hw
  let U (j : J) (p : P) (w : ComplexLog d) := F j p (physicalExp w)
  have hD (j : J) (p : P) : DifferentiableOn ℂ (U j p) (angularChartTube (B j)) :=
    (hF j p).comp (fun w _ => (physicalExp_analytic_everywhere w).differentiableAt.differentiableWithinAt) (hMap j)
  have hU (j : J) : ContinuousOn (fun w : P×ComplexLog d => U j w.1 w.2)
      ((univ : Set P) ×ˢ angularChartTube (B j)) := by
    let Z (w : P×ComplexLog d) := (w.1,physicalExp w.2)
    have hZ : Continuous Z := continuous_fst.prodMk
      ((continuous_iff_continuousAt.mpr fun w => (physicalExp_analytic_everywhere w).continuousAt).comp continuous_snd)
    exact (hC j).comp hZ.continuousOn (fun w hw => ⟨mem_univ _,hMap j hw.2⟩)
  let R : ℝ := Real.sqrt ((d:ℝ)*(Real.pi/2)^2)
  have hRad (j : J) (v : RealLog d) (hv : v∈B j) : ‖v‖≤R := by
    obtain ⟨x,hx,rfl⟩ := hv
    have hV (i : Fin d) : |(L x) i|≤Real.pi/2 := (hAng j x hx i).le
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [show R^2=(d:ℝ)*(Real.pi/2)^2 by dsimp [R]; exact Real.sq_sqrt (by positivity),
      PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _ : Fin d,(Real.pi/2)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hV i) _
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨H,hHA,hHJ,hHB,hTr⟩ := actual_log_cut_envelope j₀ B hBo hBv hB₀ U g hD hU
    (fun j p x => (congrArg (F j p) (physicalExp_real_at x)).trans (hReal j p x))
    hM (Real.sqrt_nonneg _) (fun j p w hw => hBd j p _ (hMap j hw)) hRad
  obtain ⟨ha,hj,he,hb⟩ := physical_time_envelope_transport (⋃ j,B j) H hHA hHJ g hTr hHB
  have hUnion : (⋃ j,B j)=L '' (⋃ j,A j) := by simp [B,Set.image_iUnion]
  have hChart : rightGapChart (⋃ j,B j) = rightArgumentDomain (convexHull ℝ (⋃ j,A j)) := by
    ext z
    have hLog : logIm (physicalLog z)=L (fun i => (z i).arg) := by
      ext i
      exact Complex.log_im _
    change (z∈positiveProductTube d ∧ logIm (physicalLog z) ∈ interior (convexHull ℝ (⋃ j,B j))) ↔
      z∈positiveProductTube d ∧ (fun i => (z i).arg)∈convexHull ℝ (⋃ j,A j)
    have hImage : L '' (convexHull ℝ (⋃ j,A j)) =
        convexHull ℝ (L '' (⋃ j,A j)) := L.toLinearEquiv.toLinearMap.image_convexHull _
    rw [((isOpen_iUnion hBo).convexHull).interior_eq,hUnion,←hImage,hLog]
    constructor
    · rintro ⟨hp,x,hx,he⟩
      exact ⟨hp,L.injective he ▸ hx⟩
    · exact fun ⟨hp,hx⟩ => ⟨hp,_,hx,rfl⟩
  rw [hChart] at ha hj hb
  exact ⟨fun p z => H p (physicalLog z),ha,hj,he,hb⟩


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
