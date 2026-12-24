module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.ConvexExtension
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Regulator

/-! Exact degenerate and overlapping physical logarithmic angular envelopes for the OS II continuation. -/

@[expose] public section
set_option autoImplicit false

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube (positiveProductTube)

noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

/-- Use the true coordinate principal logarithm of right-half-plane
physical gaps, with the common Euclidean log-space norm. -/
def physicalLog {d : ℕ} (z : Fin d → ℂ) : ComplexLog d :=
  WithLp.toLp 2 (fun i => Complex.log (z i))

def physicalExp {d : ℕ} (w : ComplexLog d) : Fin d → ℂ :=
  fun i => Complex.exp (w i)

def rightGapChart {d : ℕ} (B : Set (RealLog d)) : Set (Fin d → ℂ) :=
  {z | z∈positiveProductTube d ∧ physicalLog z ∈ logTube B}

private theorem physicalLog_analytic {d : ℕ} {z : Fin d → ℂ}
    (hz : ∀ i, 0 < (z i).re) : AnalyticAt ℂ physicalLog z := by
  let J := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap
  have hcoord (i : Fin d) : AnalyticAt ℂ (fun w : Fin d → ℂ => Complex.log (w i)) z := by
    have hs : z i ∈ Complex.slitPlane := Or.inl (hz i)
    let Q : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hlog : AnalyticAt ℂ Complex.log (Q z) := analyticAt_clog (show Q z ∈ Complex.slitPlane from hs)
    change AnalyticAt ℂ (Complex.log ∘ Q) z
    exact hlog.comp (Q.analyticAt z)
  have h : AnalyticAt ℂ (fun w : Fin d → ℂ => fun i => Complex.log (w i)) z := AnalyticAt.pi hcoord
  exact (J.analyticAt _).comp h

private theorem physicalExp_log {d : ℕ} {z : Fin d → ℂ}
    (hz : ∀ i, 0 < (z i).re) : physicalExp (physicalLog z) = z := by
  funext i
  change Complex.exp (Complex.log (z i)) = z i
  apply Complex.exp_log
  intro hn
  have h := hz i
  rw [hn,Complex.zero_re] at h
  exact (lt_irrefl _ h)

private theorem physical_log_realExp {d : ℕ} (x : RealLog d) :
    physicalLog (physicalExp (ofRealLog x)) = ofRealLog x := by
  ext i
  change Complex.log (Complex.exp ((x i:ℝ):ℂ)) = ((x i:ℝ):ℂ)
  exact Complex.log_exp (by simpa only [Complex.ofReal_im,neg_lt_zero] using Real.pi_pos)
    (by simpa only [Complex.ofReal_im] using Real.pi_pos.le)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
noncomputable section
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
open Set Filter Complex
open scoped Topology

def axisLogSupport {d : ℕ} (i : Fin d) (y : RealLog d) : Prop :=
  ∀ j : Fin d, j≠i → y j=0

def openAxisLogSeed (θ : ℝ) (d : ℕ) : Set (RealLog d) :=
  {y | ∃ i,axisLogSupport i y ∧ |y i|<θ}

private theorem openAxisLog_contraction {θ : ℝ} {d : ℕ} {y : RealLog d}
    (hy : y∈openAxisLogSeed θ d) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    t • y∈openAxisLogSeed θ d := by
  obtain ⟨i,hi,hiy⟩ := hy
  refine ⟨i,fun j hj => ?_,?_⟩
  · change t*y j=0
    rw [hi j hj,mul_zero]
  · change |t*y i|<θ
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hiy

private theorem openAxisLog_rayHull {θ : ℝ} (hθ : 0<θ) {d : ℕ} (hd : 0<d) :
    rayHull (openAxisLogSeed θ d)=openAxisLogSeed θ d := by
  apply Set.Subset.antisymm
  · intro y hy
    rcases hy with rfl|⟨v,hv,t,ht,rfl⟩
    · exact ⟨⟨0,hd⟩,fun _ _ => rfl,by simpa using hθ⟩
    · exact openAxisLog_contraction hv ht
  · intro y hy
    right
    exact ⟨y,hy,1,⟨zero_le_one,le_rfl⟩,(one_smul ℝ y).symm⟩

private theorem axis_indices_eq_of_nonzero {d : ℕ} {i j : Fin d} {y : RealLog d}
    (hy : y≠0) (hi : axisLogSupport i y) (hj : axisLogSupport j y) : i=j := by
  by_contra hn
  apply hy
  ext k
  by_cases e : k=i
  · subst k
    exact hj i hn
  · exact hi k e

private noncomputable def actualAxisLogSeed {d : ℕ} {P : Type*} (θ : ℝ)
    (A : Fin d→P→RealLog d→ℂ→ℂ) (g : P→RealLog d→ℂ)
    (p : P) (x y : RealLog d) : ℂ := by
  classical
  exact if h : y∈openAxisLogSeed θ d
    then A h.choose p x ((x h.choose:ℂ)+(y h.choose:ℂ)*I) else g p x

private theorem actualAxisLogSeed_eq_on_axis {d : ℕ} {P : Type*} {θ : ℝ}
    {A : Fin d→P→RealLog d→ℂ→ℂ} {g : P→RealLog d→ℂ}
    (hReal : ∀ i p x, A i p x (x i:ℂ)=g p x)
    {i : Fin d} {y : RealLog d} (hi : axisLogSupport i y) (hy : |y i|<θ) (p : P) (x : RealLog d) :
    actualAxisLogSeed θ A g p x y = A i p x ((x i:ℂ)+(y i:ℂ)*I) := by
  classical
  have hY : y∈openAxisLogSeed θ d := ⟨i,hi,hy⟩
  simp only [actualAxisLogSeed,dif_pos hY]
  by_cases h0 : y=0
  · subst y
    simpa only [PiLp.zero_apply,ofReal_zero,zero_mul,add_zero,hReal]
  · rw [axis_indices_eq_of_nonzero h0 hY.choose_spec.1 hi]

/-- The first all-angle stage does not require pretending that the
real-only stage has open diagonal charts. The single-center
holomorphic coefficients on each log axis, with a common real
seed, force the bounded holomorphic function on the open convex hull.
The spatial parameters are kept in the same joint function. -/
private theorem first_center_from_seed {d : ℕ} (hd : 0<d) {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    {θ : ℝ} (hθ : 0<θ)
    (hO : (0:RealLog d)∈interior (convexHull ℝ (openAxisLogSeed θ d)))
    (A : Fin d→P→RealLog d→ℂ→ℂ) (g : P→RealLog d→ℂ)
    (hReal : ∀ i p x, A i p x (x i:ℂ)=g p x)
    (hIgnore : ∀ i p x y z, (∀ j : Fin d,j≠i → x j=y j) → A i p x z=A i p y z)
    (hG : ∀ i p x,DifferentiableOn ℂ (A i p x) {z | |z.im|<θ})
    (hC : ∀ (i : Fin d) (p : P) (s : ℝ), |s|<θ →
      Continuous (fun x : RealLog d => A i p x ((x i:ℂ)+(s:ℂ)*I)))
    (hParam : ∀ x : RealLog d, Continuous (fun p => g p x))
    {M R : ℝ} (hM : 0≤M) (hR : 0≤R)
    (hRad : ∀ y∈openAxisLogSeed θ d, ‖y‖≤R)
    (hB : ∀ i p x z, |z.im|<θ → ‖A i p x z‖≤M) :
    ∃ F : P→ComplexLog d→ℂ,
      (∀ p,AnalyticOnNhd ℂ (F p) (logTube (openAxisLogSeed θ d))) ∧
      (∀ p x,F p (ofRealLog x)=g p x) ∧
      (∀ p z,z∈logTube (openAxisLogSeed θ d) → ‖F p z‖≤M) ∧
      ContinuousOn (fun w : P×ComplexLog d => F w.1 w.2)
        ((univ : Set P) ×ˢ logTube (openAxisLogSeed θ d)) := by
  let S := openAxisLogSeed θ d
  let F := actualAxisLogSeed θ A g
  have hEq {i : Fin d} {y : RealLog d} (hi : axisLogSupport i y) (hy : |y i|<θ)
      (p : P) (x : RealLog d) : F p x y=A i p x ((x i:ℂ)+(y i:ℂ)*I) :=
    actualAxisLogSeed_eq_on_axis hReal hi hy p x
  have hF0 (p : P) (x : RealLog d) : F p x 0=g p x := by
    let i : Fin d := ⟨0,hd⟩
    rw [hEq (i:=i) (fun _ _ => rfl) (by simpa using hθ)]
    simpa only [PiLp.zero_apply,ofReal_zero,zero_mul,add_zero] using hReal i p x
  have hRay : rayHull S = S := openAxisLog_rayHull hθ hd
  have hSCont (p : P) (y : RealLog d) (hy : y∈rayHull S) : Continuous (fun x => F p x y) := by
    rw [hRay] at hy
    obtain ⟨i,hi,hy⟩ := hy
    simpa only [hEq hi hy] using hC i p (y i) hy
  have hSn (p : P) (y : RealLog d) (hy : y∈rayHull S) (x : RealLog d) : ‖F p x y‖≤M := by
    rw [hRay] at hy
    obtain ⟨i,hi,hy⟩ := hy
    rw [hEq hi hy]
    apply hB
    simpa [Complex.mul_im] using hy
  have hAn (p : P) (v : RealLog d) (hv : v∈S) (hv₀ : 0<‖v‖) (x : RealLog d) :
      DifferentiableOn ℂ (fun z : ℂ => F p (x+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
        {z | z.im ∈ Icc (0:ℝ) ‖v‖} := by
    obtain ⟨i,hi,hvθ⟩ := hv
    let e : RealLog d := ‖v‖⁻¹ • v
    let T (z : ℂ) := (x i:ℂ)+z*(e i:ℂ)
    have hT : Differentiable ℂ T := by
      unfold T
      fun_prop
    have hMaps : MapsTo T {z : ℂ | z.im∈Icc (0:ℝ) ‖v‖} {z : ℂ | |z.im|<θ} := by
      intro z hz
      let s : ℝ := z.im/‖v‖
      have hs : s∈Icc (0:ℝ) 1 := ⟨div_nonneg hz.1 hv₀.le,(div_le_one₀ hv₀).mpr hz.2⟩
      have h' : |s*v i|<θ := by
        rw [abs_mul,abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt hvθ
      change |(T z).im|<θ
      have hI : (T z).im=s*v i := by
        change (((x i:ℝ):ℂ)+z*((‖v‖⁻¹*v i:ℝ):ℂ)).im = (z.im/‖v‖)*v i
        simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,Complex.ofReal_re,
          mul_zero,div_eq_mul_inv,mul_assoc]
      rwa [hI]
    apply ((hG i p x).comp hT.differentiableOn hMaps).congr
    intro z hz
    have h1 : axisLogSupport i (z.im • e) := by
      intro j hj
      change z.im*(‖v‖⁻¹*v j)=0
      rw [hi j hj,mul_zero,mul_zero]
    have h2 : |(z.im • e) i|<θ := by
      have h := hMaps hz
      change |(T z).im|<θ at h
      simpa [T,Complex.mul_im] using h
    change F p (x+z.re • e) (z.im • e) = A i p x (T z)
    rw [hEq h1 h2,hIgnore i p (x+z.re • e) x _ (fun j hj => by
      change x j+z.re*(‖v‖⁻¹*v j)=x j
      rw [hi j hj,mul_zero,mul_zero,add_zero])]
    congr 1
    apply Complex.ext
    · simp [T,Complex.mul_re]
    · simp [T,Complex.mul_im]
  have hPC (p : P) (x : RealLog d) : ContinuousAt (fun q => F q x 0) p := by
    simpa only [hF0] using (hParam x).continuousAt
  obtain ⟨hG',hTrace,hNorm,hJoint⟩ := actual_parametric_bounded_log_extension S hO F hM hR hRad hSCont hSn hAn hPC
  exact ⟨actualParametricLogLift F,hG',fun p x => (hTrace p x).trans (hF0 p x),hNorm,hJoint⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
private theorem openAxisLog_bound {d : ℕ} {θ : ℝ} {y : RealLog d}
    (hy : y∈openAxisLogSeed θ d) : ‖y‖ ≤ θ := by
  obtain ⟨i,hi,ht⟩ := hy
  have he : y=PiLp.single 2 i (y i) := by
    ext j
    by_cases h : j=i
    · subst j
      rw [PiLp.single_eq_same]
    · rw [PiLp.single_eq_of_ne 2 h,hi j h]
  rw [he,PiLp.norm_single,Real.norm_eq_abs]
  exact ht.le

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
open Set Filter Complex
open scoped Topology

private theorem physicalLog_exp_in_angle_strip {d : ℕ} {w : ComplexLog d}
    (h : ∀ i,|(w i).im|<Real.pi/2) : physicalLog (physicalExp w)=w := by
  ext i
  change Complex.log (Complex.exp (w i))=w i
  have e := abs_lt.mp (h i)
  exact Complex.log_exp (by linarith [e.1,Real.pi_pos]) (by linarith [e.2,Real.pi_pos])

private theorem physicalExp_real_at {d : ℕ} (w : RealLog d) :
    physicalExp (ofRealLog w) = fun i => ((Real.exp (w i):ℝ):ℂ) := by
  funext i
  exact (Complex.ofReal_exp (w i)).symm

/-- Transport the bounded canonical logarithmic lift back to the
actual physical time variables, preserving its spatial joint
continuity as well as the original real trace. -/
theorem physical_time_envelope_transport {d : ℕ} {P : Type*} [TopologicalSpace P]
    (B : Set (RealLog d)) (G : P→ComplexLog d→ℂ)
    (hA : ∀ p, AnalyticOnNhd ℂ (G p) (logTube B))
    (hJ : ContinuousOn (fun w : P×ComplexLog d => G w.1 w.2) ((univ : Set P)×ˢ logTube B))
    (g : P→RealLog d→ℂ) (hE : ∀ p x, G p (ofRealLog x)=g p x)
    {M : ℝ} (hB : ∀ p z,z∈logTube B → ‖G p z‖≤M) :
    let H := fun p z => G p (physicalLog z)
    (∀ p, AnalyticOnNhd ℂ (H p) (rightGapChart B)) ∧
    ContinuousOn (fun w : P×(Fin d→ℂ) => H w.1 w.2) ((univ : Set P)×ˢ rightGapChart B) ∧
    (∀ p x, H p (fun i => ((Real.exp (x i):ℝ):ℂ))=g p x) ∧
    ∀ p z,z∈rightGapChart B → ‖H p z‖≤M := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p z hz
    exact (hA p _ hz.2).comp (physicalLog_analytic hz.1)
  · let L : P×(Fin d→ℂ)→P×ComplexLog d := fun w => (w.1,physicalLog w.2)
    have hC : ContinuousOn L ((univ : Set P) ×ˢ rightGapChart B) := by
      intro w hw
      exact continuous_fst.continuousAt.continuousWithinAt.prodMk
        ((physicalLog_analytic hw.2.1).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
    exact hJ.comp hC (fun w hw => ⟨mem_univ _,hw.2.2⟩)
  · intro p x
    rw [←physicalExp_real_at]
    change G p (physicalLog (physicalExp (ofRealLog x)))=g p x
    rw [physical_log_realExp,hE]
  · intro p z hz
    exact hB p _ hz.2

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
open Set Filter Complex
open scoped Topology BigOperators

/-- The convex hull of the strict coordinate-axis strips is exactly the
open ℓ¹ angular diamond, with no missing boundary or unattainable points. -/
theorem openAxisLog_hull_exact {d : ℕ} (hd : 0<d) {θ : ℝ} (hθ : 0<θ) :
    convexHull ℝ (openAxisLogSeed θ d) = {y | ∑ i, |y i| < θ} ∧
      IsOpen ({y : RealLog d | ∑ i, |y i|<θ}) := by
  let T : Set (RealLog d) := {y | ∑ i, |y i|<θ}
  let L : RealLog d ≃L[ℝ] PiLp 1 (fun _ : Fin d => ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).trans
      (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d => ℝ)).symm
  have hnorm (y : RealLog d) : ‖L y‖ = ∑ i, |y i| := by
    rw [PiLp.norm_eq_of_L1]
    rfl
  have he : T=L ⁻¹' Metric.ball 0 θ := by
    ext y
    simp only [T,mem_setOf_eq,mem_preimage,Metric.mem_ball,dist_zero_right,hnorm]
  have hCv : Convex ℝ T := by
    rw [he]
    exact (convex_ball (0:PiLp 1 (fun _ : Fin d => ℝ)) θ).linear_preimage L.toLinearEquiv.toLinearMap
  have hT : IsOpen T := by rw [he]; exact Metric.isOpen_ball.preimage L.continuous
  have hS : openAxisLogSeed θ d⊆T := by
    intro x hx
    obtain ⟨i,hi,ht⟩ := hx
    change ∑ j, |x j|<θ
    rw [Finset.sum_eq_single i]
    · exact ht
    · intro j _ hj
      rw [hi j hj,abs_zero]
    · simp
  refine ⟨Set.Subset.antisymm (convexHull_min hS hCv) ?_,hT⟩
  intro x hx
  have hx' : ∑ i, |x i|<θ := hx
  have hd' : (0:ℝ)<(d:ℝ) := by exact_mod_cast hd
  let ε := (θ-∑ i, |x i|)/(d:ℝ)
  have hε : 0<ε := div_pos (sub_pos.mpr hx') hd'
  let w (i : Fin d) := (|x i|+ε)/θ
  have hw (i : Fin d) : 0<w i := div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) hε) hθ
  have hsum : ∑ i, w i=1 := by
    simp only [w,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [ε]
    field_simp
    <;> ring
  let z (i : Fin d) : RealLog d := PiLp.single 2 i (x i/w i)
  have hz (i : Fin d) : z i∈openAxisLogSeed θ d := by
    refine ⟨i,fun j hj => PiLp.single_eq_of_ne 2 hj _,?_⟩
    dsimp only [z]
    rw [PiLp.single_eq_same,abs_div,abs_of_pos (hw i)]
    apply (div_lt_iff₀ (hw i)).2
    have h : θ*w i=|x i|+ε := by dsimp only [w]; field_simp
    rw [h]
    linarith
  have h := (convex_convexHull ℝ (openAxisLogSeed θ d)).sum_mem
    (t:=Finset.univ) (w:=w) (z:=z) (fun i _ => (hw i).le) hsum
    (fun i _ => subset_convexHull ℝ _ (hz i))
  have hEq : (∑ i : Fin d, w i • z i)=x := by
    ext j
    let P : RealLog d →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin d => ℝ) j
    change P (∑ i : Fin d, w i • z i)=P x
    rw [map_sum,Finset.sum_eq_single j]
    · rw [map_smul]
      change w j*(z j j)=x j
      rw [show z j j=x j/w j from PiLp.single_eq_same 2 _ _,mul_div_cancel₀ _ (hw j).ne']
    · intro i _ hi
      rw [map_smul]
      change w i*(z i j)=0
      rw [show z i j=0 from PiLp.single_eq_of_ne 2 (Ne.symm hi) _,mul_zero]
    · simp
  rwa [hEq] at h

theorem rightGapChart_axis_exact {d : ℕ} (hd : 0<d) {θ : ℝ} (hθ : 0<θ) :
    rightGapChart (openAxisLogSeed θ d) =
      {z | z∈positiveProductTube d ∧ ∑ i, |(z i).arg|<θ} := by
  obtain ⟨h,hOpen⟩ := openAxisLog_hull_exact hd hθ
  ext z
  change (z∈positiveProductTube d ∧ logIm (physicalLog z)∈interior (convexHull ℝ (openAxisLogSeed θ d))) ↔ _
  rw [h,hOpen.interior_eq]
  simp only [mem_setOf_eq,logIm,physicalLog,PiLp.toLp_apply,Complex.log_im]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
open Set Filter Complex
open scoped Topology BigOperators

/-- The affine complex line in which exactly one physical log gap varies. -/
def axisComplexPoint {d : ℕ} (i : Fin d) (x : RealLog d) (z : ℂ) : ComplexLog d :=
  ofRealLog x+(z-(x i:ℂ)) • ofRealLog (PiLp.single 2 i 1)

private theorem axisComplexPoint_at {d : ℕ} (i : Fin d) (x : RealLog d) (z : ℂ) :
    axisComplexPoint i x z i=z := by
  simp [axisComplexPoint,ofRealLog]

private theorem axisComplexPoint_else {d : ℕ} {i j : Fin d} (hj : j≠i)
    (x : RealLog d) (z : ℂ) : axisComplexPoint i x z j=(x j:ℂ) := by
  simp [axisComplexPoint,ofRealLog,hj]

/-- For all positive arities, the degenerate coordinate-strip theorem
includes agreement with each original one-variable analytic continuation
on its whole strip, not merely a common real trace. -/
theorem actual_first_center_envelope_exact {d : ℕ} (hd : 0<d) {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    {θ : ℝ} (hθ : 0<θ)
    (A : Fin d→P→RealLog d→ℂ→ℂ) (g : P→RealLog d→ℂ)
    (hReal : ∀ i p x, A i p x (x i:ℂ)=g p x)
    (hIgnore : ∀ i p x y z,(∀ j : Fin d,j≠i → x j=y j) → A i p x z=A i p y z)
    (hG : ∀ i p x,DifferentiableOn ℂ (A i p x) {z | |z.im|<θ})
    (hC : ∀ (i : Fin d) (p : P) (s : ℝ), |s|<θ →
      Continuous (fun x : RealLog d => A i p x ((x i:ℂ)+(s:ℂ)*I)))
    (hParam : ∀ x : RealLog d, Continuous (fun p => g p x))
    {M : ℝ} (hM : 0≤M)
    (hB : ∀ i p x z, |z.im|<θ → ‖A i p x z‖≤M) :
    ∃ F : P→ComplexLog d→ℂ,
      (∀ p,AnalyticOnNhd ℂ (F p) (logTube (openAxisLogSeed θ d))) ∧
      (∀ p x,F p (ofRealLog x)=g p x) ∧
      (∀ p z,z∈logTube (openAxisLogSeed θ d) → ‖F p z‖≤M) ∧
      ContinuousOn (fun w : P×ComplexLog d => F w.1 w.2)
        ((univ : Set P) ×ˢ logTube (openAxisLogSeed θ d)) ∧
      ∀ p i x z, |z.im|<θ → F p (axisComplexPoint i x z)=A i p x z := by
  have hO : (0:RealLog d)∈interior (convexHull ℝ (openAxisLogSeed θ d)) := by
    obtain ⟨h,hOpen⟩ := openAxisLog_hull_exact hd hθ
    rw [h,hOpen.interior_eq]
    simpa using hθ
  obtain ⟨F,hA,hE,hN,hJ⟩ := first_center_from_seed hd hθ
    hO A g hReal hIgnore hG hC hParam hM hθ.le
    (fun y hy => openAxisLog_bound hy) hB
  refine ⟨F,hA,hE,hN,hJ,?_⟩
  intro p i x z hz
  let D : Set ℂ := {z | |z.im|<θ}
  have hD : IsOpen D := isOpen_lt Complex.continuous_im.abs continuous_const
  have hCv : Convex ℝ D := by
    have he : D = Complex.imCLM ⁻¹' Ioo (-θ) θ := by
      ext w
      change |w.im|<θ ↔ -θ<w.im ∧ w.im<θ
      exact abs_lt
    rw [he]
    exact (convex_Ioo (𝕜:=ℝ) (-θ) θ).linear_preimage Complex.imCLM.toLinearMap
  have h0 : (0:ℂ)∈D := by simpa only [D,mem_setOf_eq,Complex.zero_im,abs_zero] using hθ
  have hP : Differentiable ℂ (axisComplexPoint i x) := by
    unfold axisComplexPoint
    fun_prop
  have hMaps : MapsTo (axisComplexPoint i x) D (logTube (openAxisLogSeed θ d)) := by
    intro w hw
    obtain ⟨h,hOpen⟩ := openAxisLog_hull_exact hd hθ
    change logIm (axisComplexPoint i x w)∈interior (convexHull ℝ (openAxisLogSeed θ d))
    rw [h,hOpen.interior_eq]
    change ∑ j, |(axisComplexPoint i x w j).im|<θ
    rw [Finset.sum_eq_single i]
    · rw [axisComplexPoint_at]
      exact hw
    · intro j _ hj
      rw [axisComplexPoint_else hj,Complex.ofReal_im,abs_zero]
    · simp
  have hL : DifferentiableOn ℂ (F p ∘ axisComplexPoint i x) D :=
    (hA p).differentiableOn.comp hP.differentiableOn hMaps
  have hR : DifferentiableOn ℂ (A i p x) D := hG i p x
  have hRealEq (r : ℝ) : (F p ∘ axisComplexPoint i x) (r:ℂ)=A i p x (r:ℂ) := by
    let y : RealLog d := WithLp.toLp 2 (Function.update (fun j => x j) i r)
    have he : axisComplexPoint i x r=ofRealLog y := by
      ext j
      by_cases hj : j=i
      · subst j
        rw [axisComplexPoint_at]
        simp [ofRealLog,y]
      · rw [axisComplexPoint_else hj]
        simp [ofRealLog,y,Function.update_of_ne hj]
    have hxy : ∀ j : Fin d,j≠i → x j=y j := by
      intro j hj
      simp [y,Function.update_of_ne hj]
    have hy : y i=r := by simp [y]
    change F p (axisComplexPoint i x r)=A i p x r
    rw [he,hE,hIgnore i p x y r hxy,←hy,hReal]
  let q (n : ℕ) : ℂ := ((1/((n:ℝ)+1):ℝ):ℂ)
  have hq : Tendsto q atTop (𝓝 0) := by
    have hh := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
    simpa only [q,Function.comp_def,Complex.ofReal_zero] using hh
  have hCl : (0:ℂ)∈closure ({w | (F p ∘ axisComplexPoint i x) w=A i p x w} \ {0}) := by
    apply mem_closure_of_tendsto hq
    filter_upwards [] with n
    exact ⟨hRealEq _,by
      have hn : (0:ℝ)<1/((n:ℝ)+1) := by positivity
      simpa only [q,mem_singleton_iff,Complex.ofReal_eq_zero] using hn.ne'⟩
  exact (hL.analyticOnNhd hD).eqOn_of_preconnected_of_mem_closure
    (hR.analyticOnNhd hD) hCv.isPreconnected h0 hCl hz

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
open Set Filter Complex
open scoped Topology BigOperators

/-- The actual first physical angular envelope, including the full
open ℓ¹ angle bound, preservation of the real trace, the exact original
bound and all source-axis coefficients. -/
theorem actual_first_physical_center_envelope {d : ℕ} (hd : 0<d) {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] {θ : ℝ} (hθ : 0<θ)
    (hθmax : θ≤Real.pi/2)
    (A : Fin d→P→RealLog d→ℂ→ℂ) (g : P→RealLog d→ℂ)
    (hReal : ∀ i p x, A i p x (x i:ℂ)=g p x)
    (hIgnore : ∀ i p x y z,(∀ j : Fin d,j≠i → x j=y j) → A i p x z=A i p y z)
    (hG : ∀ i p x,DifferentiableOn ℂ (A i p x) {z | |z.im|<θ})
    (hC : ∀ (i : Fin d) (p : P) (s : ℝ), |s|<θ →
      Continuous (fun x : RealLog d => A i p x ((x i:ℂ)+(s:ℂ)*I)))
    (hParam : ∀ x : RealLog d, Continuous (fun p => g p x))
    {M : ℝ} (hM : 0≤M)
    (hB : ∀ i p x z, |z.im|<θ → ‖A i p x z‖≤M) :
    let U : Set (Fin d→ℂ) := {z | z∈positiveProductTube d ∧ ∑ i, |(z i).arg|<θ}
    ∃ W : P→(Fin d→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (W p) U) ∧
      ContinuousOn (fun a : P×(Fin d→ℂ) => W a.1 a.2) ((univ : Set P) ×ˢ U) ∧
      (∀ p x,W p (fun i => ((Real.exp (x i):ℝ):ℂ))=g p x) ∧
      (∀ p z,z∈U → ‖W p z‖≤M) ∧
      ∀ p i x z,|z.im|<θ → W p (physicalExp (axisComplexPoint i x z))=A i p x z := by
  obtain ⟨F,hA,hE,hN,hJ,hAxis⟩ :=
    actual_first_center_envelope_exact hd hθ A g hReal hIgnore hG hC hParam hM hB
  obtain ⟨hA',hJ',hE',hN'⟩ :=
    physical_time_envelope_transport (openAxisLogSeed θ d) F hA hJ g hE hN
  rw [rightGapChart_axis_exact hd hθ] at hA' hJ' hN'
  refine ⟨fun p z => F p (physicalLog z),hA',hJ',hE',hN',?_⟩
  intro p i x z hz
  have hS (j : Fin d) : |(axisComplexPoint i x z j).im|<Real.pi/2 := by
    by_cases hj : j=i
    · subst j
      rw [axisComplexPoint_at]
      exact hz.trans_le hθmax
    · rw [axisComplexPoint_else hj,Complex.ofReal_im,abs_zero]
      positivity
  change F p (physicalLog (physicalExp (axisComplexPoint i x z)))=A i p x z
  rw [physicalLog_exp_in_angle_strip hS,hAxis p i x z hz]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
