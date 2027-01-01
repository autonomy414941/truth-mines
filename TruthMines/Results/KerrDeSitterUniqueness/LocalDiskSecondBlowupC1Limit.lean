/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupBounds
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonWeakLimit
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Tactic

/-! # Common C¹ subsequence and convergence of the true nonlinear sources

The existing bounded Poisson theorem is used twice, on the second
normalized sequence. Uniform C¹ convergence on compact disks passes
all continuous finite-jet expressions and the disappearing drift/force
to their actual limiting values. No second derivatives of the limit
are assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Laplacian ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem BoundedPoissonInputs.subseq {q : ℕ→Plane→ℝ} (hq : BoundedPoissonInputs q)
    {ψ : ℕ→ℕ} (hψ : StrictMono ψ) : BoundedPoissonInputs (fun n=>q (ψ n)) := by
  intro R hR
  obtain ⟨M,N,hM,hN,h⟩ := hq R hR
  exact ⟨M,N,hM,hN,hψ.tendsto_atTop.eventually h⟩

structure SecondHalfPlaneC1Limit {M : ℝ} (A : NormalizedHalfPlaneSequence M) where
  index : ℕ→ℕ
  strict : StrictMono index
  P : Plane→ℝ
  Y : Plane→ℝ
  p_smooth : ContDiff ℝ 1 P
  Y_smooth : ContDiff ℝ 1 Y
  p_values : ∀ R:ℝ,0<R→TendstoUniformlyOn (fun n=>A.p (index n)) P atTop (closedBall 0 R)
  Y_values : ∀ R:ℝ,0<R→TendstoUniformlyOn (fun n=>A.Y (index n)) Y atTop (closedBall 0 R)
  p_deriv : ∀ R:ℝ,0<R→TendstoUniformlyOn (fun n=>fderiv ℝ (A.p (index n))) (fderiv ℝ P) atTop (closedBall 0 R)
  Y_deriv : ∀ R:ℝ,0<R→TendstoUniformlyOn (fun n=>fderiv ℝ (A.Y (index n))) (fderiv ℝ Y) atTop (closedBall 0 R)

/-- The two actual components have a single common C¹ subsequence. -/
theorem exists_secondHalfPlaneC1Limit {M : ℝ} (A : NormalizedHalfPlaneSequence M) :
    Nonempty (SecondHalfPlaneC1Limit A) := by
  obtain ⟨f,hf,P,hP,hPL⟩ := exists_global_bounded_poisson_C1_limit A.p A.poissonInputs.1
  obtain ⟨g,hg,Y,hY,hYL⟩ := exists_global_bounded_poisson_C1_limit
    (fun n=>A.Y (f n)) (A.poissonInputs.2.subseq hf)
  let ψ := f∘g
  have hψ : StrictMono ψ := hf.comp hg
  have hrange : ∀ᶠ n in atTop,ψ n∈range f := Eventually.of_forall (fun n=>⟨g n,rfl⟩)
  refine ⟨⟨ψ,hψ,P,Y,hP,hY,?_,fun R hR=>(hYL R hR).1,?_,fun R hR=>(hYL R hR).2⟩⟩
  · intro R hR
    exact harmonic_diagonal_uniform A.p hf hψ hrange (hPL R hR).1
  · intro R hR
    exact harmonic_diagonal_uniform (fun n=>fderiv ℝ (A.p n)) hf hψ hrange (hPL R hR).2

namespace SecondHalfPlaneC1Limit

theorem p_holder {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A)
    (R : ℝ) (hR : 0<R) :
    ∃ C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ L.P) (closedBall 0 R) := by
  obtain ⟨B,N,hB,hN,h⟩ := (A.poissonInputs.1.subseq L.strict) R hR
  exact bounded_poisson_C1_limit_holder hR hB hN 0 _ _ h (L.p_deriv R hR)

theorem Y_holder {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A)
    (R : ℝ) (hR : 0<R) :
    ∃ C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ L.Y) (closedBall 0 R) := by
  obtain ⟨B,N,hB,hN,h⟩ := (A.poissonInputs.2.subseq L.strict) R hR
  exact bounded_poisson_C1_limit_holder hR hB hN 0 _ _ h (L.Y_deriv R hR)

theorem drift_limit {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A)
    (R : ℝ) (hR : 0<R) (i : Fin 2) :
    TendstoUniformlyOn (fun n z=>A.d (L.index n) z i) (fun _=>0) atTop (closedBall 0 R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [L.strict.tendsto_atTop.eventually (A.coefficients_vanish R (ε/2) hR (by positivity))]
    with n hn z hz
  have h := (hn z hz).1 i
  rw [Real.dist_eq,zero_sub,abs_neg]
  linarith

theorem force_limit {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A)
    (R : ℝ) (hR : 0<R) :
    TendstoUniformlyOn (fun n=>A.V (L.index n)) (fun _=>0) atTop (closedBall 0 R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [L.strict.tendsto_atTop.eventually (A.coefficients_vanish R (ε/2) hR (by positivity))]
    with n hn z hz
  have h := (hn z hz).2
  rw [Real.dist_eq,zero_sub,abs_neg]
  linarith

end SecondHalfPlaneC1Limit

/-- A continuous function of actual uniformly convergent finite-dimensional
jets converges uniformly on compact disks. The compact neighbourhood of
the limiting range is used, so multiplication and exponential need not
be globally uniformly continuous. -/
private theorem compact_uniform_comp {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {K : Set Plane} (hK : IsCompact K) {F : ℕ→Plane→E} {f : Plane→E}
    (hf : ContinuousOn f K) (h : TendstoUniformlyOn F f atTop K)
    {g : E→ℝ} (hg : Continuous g) :
    TendstoUniformlyOn (fun n x=>g (F n x)) (fun x=>g (f x)) atTop K := by
  obtain ⟨R,hR⟩ := (hK.image_of_continuousOn hf).isBounded.subset_closedBall (0:E)
  let B := closedBall (0:E) (R+1)
  have hlim (x : Plane) (hx : x∈K) : f x∈closedBall (0:E) R := hR ⟨x,hx,rfl⟩
  have hfB : ∀x∈K,f x∈B := fun x hx=>closedBall_subset_closedBall (by linarith) (hlim x hx)
  have hFB : ∀ᶠ n in atTop,∀x∈K,F n x∈B := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 (by norm_num)] with n hn x hx
    have hd := hn x hx
    have hh := mem_closedBall.mp (hlim x hx)
    have htri := dist_triangle (F n x) (f x) 0
    rw [dist_comm] at hd
    exact mem_closedBall.mpr (by linarith)
  have hgB : UniformContinuousOn g B :=
    (isCompact_closedBall (0:E) (R+1)).uniformContinuousOn_of_continuous hg.continuousOn
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hFB hfB hgB h

abbrev HalfPlaneJet :=
  ℝ × (Plane→L[ℝ]ℝ) × (Plane→L[ℝ]ℝ) × ℝ × ℝ × ℝ

def halfPlaneJetAt (p Y : Plane→ℝ) (d : Plane→Fin 2→ℝ) (V : Plane→ℝ) (z : Plane) : HalfPlaneJet :=
  (p z,fderiv ℝ p z,fderiv ℝ Y z,d z 0,d z 1,V z)

def jetPGrad (J : HalfPlaneJet) (i : Fin 2) : ℝ := J.2.1 (stdBasis i)

def jetYGrad (J : HalfPlaneJet) (i : Fin 2) : ℝ := J.2.2.1 (stdBasis i)

def jetTwist (J : HalfPlaneJet) (i : Fin 2) : ℝ :=
  (1/2)*Real.exp (-2*J.1)*jetYGrad J i

def jetHalfPlaneEnergy (J : HalfPlaneJet) : ℝ :=
  ∑ i : Fin 2,((jetPGrad J i)^2+(jetTwist J i)^2)

def jetHalfPlanePSource (J : HalfPlaneJet) : ℝ :=
  -(J.2.2.2.1*jetPGrad J 0+J.2.2.2.2.1*jetPGrad J 1)-
    2*((jetTwist J 0)^2+(jetTwist J 1)^2)-J.2.2.2.2.2

def jetHalfPlaneYSource (J : HalfPlaneJet) : ℝ :=
  -(J.2.2.2.1*jetYGrad J 0+J.2.2.2.2.1*jetYGrad J 1)+
    4*(jetPGrad J 0*jetYGrad J 0+jetPGrad J 1*jetYGrad J 1)

theorem jetHalfPlaneEnergy_eq (p Y : Plane→ℝ) (d : Plane→Fin 2→ℝ) (V : Plane→ℝ) (z : Plane) :
    jetHalfPlaneEnergy (halfPlaneJetAt p Y d V z)=hyperbolicEnergy p Y z := by
  simp only [jetHalfPlaneEnergy,hyperbolicEnergy,gradSq,Fin.sum_univ_two]
  unfold jetPGrad jetTwist jetYGrad halfPlaneJetAt hyperbolicZ partialDeriv
  dsimp only
  ring

theorem jetHalfPlanePSource_eq (p Y : Plane→ℝ) (d : Plane→Fin 2→ℝ) (V : Plane→ℝ) (z : Plane) :
    jetHalfPlanePSource (halfPlaneJetAt p Y d V z)=halfPlanePSource p Y d V z := by
  simp only [jetHalfPlanePSource,halfPlanePSource,halfPlaneDriftDot,Fin.sum_univ_two]
  rfl

theorem jetHalfPlaneYSource_eq (p Y : Plane→ℝ) (d : Plane→Fin 2→ℝ) (V : Plane→ℝ) (z : Plane) :
    jetHalfPlaneYSource (halfPlaneJetAt p Y d V z)=halfPlaneYSource p Y d z := by
  simp only [jetHalfPlaneYSource,halfPlaneYSource,halfPlaneDriftDot,physicalGradientDot,Fin.sum_univ_two]
  rfl

private theorem jetPGrad_continuous (i : Fin 2) : Continuous (fun J : HalfPlaneJet=>jetPGrad J i) :=
  (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.comp (continuous_snd.fst)

private theorem jetYGrad_continuous (i : Fin 2) : Continuous (fun J : HalfPlaneJet=>jetYGrad J i) :=
  (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.comp (continuous_snd.snd.fst)

private theorem jetTwist_continuous (i : Fin 2) : Continuous (fun J : HalfPlaneJet=>jetTwist J i) :=
  (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
    (jetYGrad_continuous i)

theorem jetHalfPlaneEnergy_continuous : Continuous jetHalfPlaneEnergy := by
  unfold jetHalfPlaneEnergy
  simp only [Fin.sum_univ_two]
  exact (((jetPGrad_continuous 0).pow 2).add ((jetTwist_continuous 0).pow 2)).add
    (((jetPGrad_continuous 1).pow 2).add ((jetTwist_continuous 1).pow 2))

theorem jetHalfPlanePSource_continuous : Continuous jetHalfPlanePSource := by
  unfold jetHalfPlanePSource
  exact (((continuous_snd.snd.snd.fst.mul (jetPGrad_continuous 0)).add
      (continuous_snd.snd.snd.snd.fst.mul (jetPGrad_continuous 1))).neg.sub
      (continuous_const.mul (((jetTwist_continuous 0).pow 2).add ((jetTwist_continuous 1).pow 2)))).sub
    continuous_snd.snd.snd.snd.snd

theorem jetHalfPlaneYSource_continuous : Continuous jetHalfPlaneYSource := by
  unfold jetHalfPlaneYSource
  exact ((continuous_snd.snd.snd.fst.mul (jetYGrad_continuous 0)).add
      (continuous_snd.snd.snd.snd.fst.mul (jetYGrad_continuous 1))).neg.add
    (continuous_const.mul (((jetPGrad_continuous 0).mul (jetYGrad_continuous 0)).add
      ((jetPGrad_continuous 1).mul (jetYGrad_continuous 1))))

namespace SecondHalfPlaneC1Limit

theorem limit_jet_continuous {M : ℝ} {A : NormalizedHalfPlaneSequence M}
    (L : SecondHalfPlaneC1Limit A) :
    Continuous (halfPlaneJetAt L.P L.Y (fun _ _=>0) (fun _=>0)) := by
  unfold halfPlaneJetAt
  have hp := (L.p_smooth.fderiv_right (m:=0) (by simp)).continuous
  have hY := (L.Y_smooth.fderiv_right (m:=0) (by simp)).continuous
  exact L.p_smooth.continuous.prodMk (hp.prodMk (hY.prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_const))))

private theorem uniform_pair {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {K : Set Plane} {f : Plane→E} {g : Plane→F} {p : ℕ→Plane→E} {q : ℕ→Plane→F}
    (hp : TendstoUniformlyOn p f atTop K) (hq : TendstoUniformlyOn q g atTop K) :
    TendstoUniformlyOn (fun n z=>(p n z,q n z)) (fun z=>(f z,g z)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp ε hε,
    Metric.tendstoUniformlyOn_iff.mp hq ε hε] with n hn hm z hz
  rw [Prod.dist_eq]
  exact max_lt (hn z hz) (hm z hz)

theorem jet_limit {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A)
    (R : ℝ) (hR : 0<R) :
    TendstoUniformlyOn (fun n=>halfPlaneJetAt (A.p (L.index n)) (A.Y (L.index n))
      (A.d (L.index n)) (A.V (L.index n))) (halfPlaneJetAt L.P L.Y (fun _ _=>0) (fun _=>0))
      atTop (closedBall 0 R) :=
  uniform_pair (L.p_values R hR) (uniform_pair (L.p_deriv R hR) (uniform_pair (L.Y_deriv R hR)
    (uniform_pair (L.drift_limit R hR 0) (uniform_pair (L.drift_limit R hR 1) (L.force_limit R hR)))))

private theorem uniform_jet_expression {M : ℝ} {A : NormalizedHalfPlaneSequence M}
    (L : SecondHalfPlaneC1Limit A) (R : ℝ) (hR : 0<R) (g : HalfPlaneJet→ℝ) (hg : Continuous g) :
    TendstoUniformlyOn (fun n z=>g (halfPlaneJetAt (A.p (L.index n)) (A.Y (L.index n))
      (A.d (L.index n)) (A.V (L.index n)) z)) (fun z=>g (halfPlaneJetAt L.P L.Y (fun _ _=>0) (fun _=>0) z))
      atTop (closedBall 0 R) := by
  let : FiniteDimensional ℝ (Plane→L[ℝ]ℝ) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace (Plane→L[ℝ]ℝ) := FiniteDimensional.proper_real _
  exact compact_uniform_comp (isCompact_closedBall _ _) L.limit_jet_continuous.continuousOn
    (L.jet_limit R hR) hg

theorem energy_limit {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A)
    (R : ℝ) (hR : 0<R) :
    TendstoUniformlyOn (fun n=>hyperbolicEnergy (A.p (L.index n)) (A.Y (L.index n)))
      (hyperbolicEnergy L.P L.Y) atTop (closedBall 0 R) := by
  have h := L.uniform_jet_expression R hR jetHalfPlaneEnergy jetHalfPlaneEnergy_continuous
  simpa only [jetHalfPlaneEnergy_eq] using h

theorem p_source_limit {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A)
    (R : ℝ) (hR : 0<R) :
    TendstoUniformlyOn (fun n=>Δ (A.p (L.index n)))
      (fun z=> -2*(∑ i : Fin 2,(hyperbolicZ L.P L.Y i z)^2)) atTop (closedBall 0 R) := by
  have h := L.uniform_jet_expression R hR jetHalfPlanePSource jetHalfPlanePSource_continuous
  simp only [jetHalfPlanePSource_eq,halfPlanePSource,halfPlaneDriftDot,zero_mul,Finset.sum_const_zero,
    neg_zero,zero_sub,sub_zero] at h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [L.strict.tendsto_atTop.eventually (A.equations R hR),Metric.tendstoUniformlyOn_iff.mp h ε hε]
    with n hn hclose z hz
  have hz' := closedBall_subset_ball (by linarith : R<4*R) hz
  rw [(hn z hz').1]
  simpa only [halfPlanePSource,halfPlaneDriftDot,neg_mul] using hclose z hz

theorem Y_source_limit {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A)
    (R : ℝ) (hR : 0<R) :
    TendstoUniformlyOn (fun n=>Δ (A.Y (L.index n)))
      (fun z=>4*physicalGradientDot L.P L.Y z) atTop (closedBall 0 R) := by
  have h := L.uniform_jet_expression R hR jetHalfPlaneYSource jetHalfPlaneYSource_continuous
  simp only [jetHalfPlaneYSource_eq,halfPlaneYSource,halfPlaneDriftDot,zero_mul,Finset.sum_const_zero,
    neg_zero,zero_add] at h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [L.strict.tendsto_atTop.eventually (A.equations R hR),Metric.tendstoUniformlyOn_iff.mp h ε hε]
    with n hn hclose z hz
  have hz' := closedBall_subset_ball (by linarith : R<4*R) hz
  rw [(hn z hz').2]
  exact hclose z hz

/-- Actual limiting compact-test equations, with no C² assumption. -/
theorem weak_equations {M : ℝ} {A : NormalizedHalfPlaneSequence M} (L : SecondHalfPlaneC1Limit A) :
    (∀ φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ z,L.P z*Δ φ z)=∫ z,(-2*(∑ i : Fin 2,(hyperbolicZ L.P L.Y i z)^2))*φ z) ∧
    (∀ φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ z,L.Y z*Δ φ z)=∫ z,(4*physicalGradientDot L.P L.Y z)*φ z) := by
  refine ⟨global_weak_poisson_of_uniform_source_limit _ _ _ ?_ L.p_values L.p_source_limit,
    global_weak_poisson_of_uniform_source_limit _ _ _ ?_ L.Y_values L.Y_source_limit⟩
  · intro R hR
    filter_upwards [L.strict.tendsto_atTop.eventually (A.smooth R hR)] with n hn
    exact hn.1.mono (ball_subset_ball (by linarith))
  · intro R hR
    filter_upwards [L.strict.tendsto_atTop.eventually (A.smooth R hR)] with n hn
    exact hn.2.mono (ball_subset_ball (by linarith))

end SecondHalfPlaneC1Limit
end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
