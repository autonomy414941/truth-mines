module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.CutoffIndependence
public import Mathlib.Algebra.Order.Field.Pi

/-! The absolute total momentum constraint and every genuine internal
forward momentum cone admit simultaneous local exponential damping
cutoffs on the full relativistic tube. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

/-- Each factor is associated to exactly one *actual* support
constraint in absolute Fourier variables. -/
def momentumConstraint (k : ℕ) : Option (Fin k)→Set (Flat (k+1))
  | none => totalMomentum (k+1) ⁻¹' ({0}:Set Euclidean4)
  | some i => suffixMomentumAfter (k+1) (i.val+1) ⁻¹' forwardCone

/-- Local damping charts with cutoffs individually equal to one near
the physical constraints. Existence on the entire forward tube is
proved below using the Lorentz cone and the exact telescoping sum. -/
structure ForwardConeChart (k : ℕ) where
  O : Set (ComplexGaps k)
  isOpen_O : IsOpen O
  factor : Option (Fin k)→Flat (k+1)→ℂ
  growth : ∀ i,HasTemperateGrowth (factor i)
  one_near : ∀ i,∀ p∈momentumConstraint k i,factor i=ᶠ[𝓝 p] fun _=>1
  A : ℝ
  a : ℝ
  a_pos : 0<a
  margin : ∀ w∈O,∀ p∈tsupport (fun p=>∏ i,factor i p),
    (complexPhase k w p).re≤A-a*‖p‖

def ForwardConeChart.cutoff {k : ℕ} (C : ForwardConeChart k) (p : Flat (k+1)) : ℂ :=
  ∏ i,C.factor i p

theorem ForwardConeChart.cutoff_growth {k : ℕ} (C : ForwardConeChart k) :
    HasTemperateGrowth C.cutoff :=
  product_temperate Finset.univ C.factor (fun i _=>C.growth i)

private theorem coneCutoff_eventually_one {q : Euclidean4} {c : ℝ} {p : Euclidean4}
    (h₁ : -1< inner ℝ q p) (h₂ : -1<(inner ℝ q p)^2-c^2*‖p‖^2) :
    (fun v : Euclidean4=>(coneCutoff q c v:ℂ))=ᶠ[𝓝 p] fun _=>1 := by
  have hc₁ : Continuous (fun v : Euclidean4=>inner ℝ q v) := by fun_prop
  have hc₂ : Continuous (fun v : Euclidean4=>(inner ℝ q v)^2-c^2*‖v‖^2) := by fun_prop
  filter_upwards [hc₁.continuousAt.tendsto (Ioi_mem_nhds h₁),
    hc₂.continuousAt.tendsto (Ioi_mem_nhds h₂)] with v hv₁ hv₂
  change -1< inner ℝ q v at hv₁
  change -1<(inner ℝ q v)^2-c^2*‖v‖^2 at hv₂
  rw [coneCutoff_eq_one q c v hv₁.le hv₂.le,Complex.ofReal_one]

private def angularFactor (k : ℕ) (q : Fin k→Euclidean4) (c : Fin k→ℝ) :
    Option (Fin k)→Flat (k+1)→ℂ
  | none => fun p=>(coneCutoff 0 1 (totalMomentum (k+1) p):ℂ)
  | some i => fun p=>(coneCutoff (q i) (c i) (suffixMomentumAfter (k+1) (i.val+1) p):ℂ)

private theorem angularFactor_growth (k : ℕ) (q : Fin k→Euclidean4) (c : Fin k→ℝ)
    (i : Option (Fin k)) : HasTemperateGrowth (angularFactor k q c i) := by
  cases i with
  | none =>
    exact Complex.ofRealCLM.hasTemperateGrowth.comp
      ((coneCutoff_temperate 0 1).comp (totalMomentum (k+1)).hasTemperateGrowth)
  | some j =>
    exact Complex.ofRealCLM.hasTemperateGrowth.comp
      ((coneCutoff_temperate (q j) (c j)).comp
        (suffixMomentumAfterCLM (k+1) (j.val+1)).hasTemperateGrowth)

private theorem angularFactor_one (k : ℕ) (q : Fin k→Euclidean4) (c : Fin k→ℝ)
    (hc : ∀ i,0<c i) (hq : ∀ i,∀ p∈forwardCone,c i*‖p‖≤ inner ℝ (q i) p)
    (i : Option (Fin k)) (p : Flat (k+1)) (hp : p∈momentumConstraint k i) :
    angularFactor k q c i=ᶠ[𝓝 p] fun _=>1 := by
  cases i with
  | none =>
    have hp' : totalMomentum (k+1) p=0 := hp
    have h := coneCutoff_eventually_one (q:=0) (c:=1) (p:=totalMomentum (k+1) p)
      (by simp [hp']) (by simp [hp'])
    exact h.comp_tendsto (totalMomentum (k+1)).continuous.continuousAt.tendsto
  | some j =>
    let P := suffixMomentumAfterCLM (k+1) (j.val+1)
    have hp' : P p∈forwardCone := hp
    have h := hq j (P p) hp'
    have h₀ : 0≤c j*‖P p‖ := by positivity [hc j]
    have h₁ : -1< inner ℝ (q j) (P p) := by linarith
    have h₂ : -1<(inner ℝ (q j) (P p))^2-(c j)^2*‖P p‖^2 := by
      have hs := mul_le_mul h h h₀ (by linarith)
      nlinarith
    exact (coneCutoff_eventually_one h₁ h₂).comp_tendsto P.continuous.continuousAt.tendsto

private theorem angularProduct_support (k : ℕ) (q : Fin k→Euclidean4) (c : Fin k→ℝ)
    (i : Option (Fin k)) {p : Flat (k+1)}
    (hp : p∈tsupport (fun p=>∏ j,angularFactor k q c j p)) :
    p∈tsupport (angularFactor k q c i) := by
  apply closure_minimal ?_ (isClosed_tsupport _ ) hp
  intro x hx
  apply subset_closure
  change angularFactor k q c i x≠0
  intro hz
  apply hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) hz


private theorem angular_total_bound (k : ℕ) (q : Fin k→Euclidean4) (c : Fin k→ℝ)
    {p : Flat (k+1)} (hp : p∈tsupport (fun p=>∏ j,angularFactor k q c j p)) :
    ‖totalMomentum (k+1) p‖≤5 := by
  have ha := angularProduct_support k q c none hp
  have hs : totalMomentum (k+1) p∈tsupport (coneCutoff (0:Euclidean4) 1) := by
    apply closure_minimal ?_ ((isClosed_tsupport _).preimage (totalMomentum (k+1)).continuous) ha
    intro x hx
    apply subset_closure
    intro hz
    apply hx
    simp [angularFactor,hz]
  have hm := coneCutoff_support_margin (q:=(0:Euclidean4)) (c:=1) one_pos hs
  simpa using hm

private theorem angular_suffix_margin (k : ℕ) (q : Fin k→Euclidean4) (c : Fin k→ℝ)
    (hc : ∀ i,0<c i) {p : Flat (k+1)} (hp : p∈tsupport (fun p=>∏ j,angularFactor k q c j p))
    (i : Fin k) :
    c i*‖suffixMomentumAfter (k+1) (i.val+1) p‖-5≤
      inner ℝ (q i) (suffixMomentumAfter (k+1) (i.val+1) p) := by
  let P := suffixMomentumAfterCLM (k+1) (i.val+1)
  have ha := angularProduct_support k q c (some i) hp
  have hs : P p∈tsupport (coneCutoff (q i) (c i)) := by
    apply closure_minimal ?_ ((isClosed_tsupport _).preimage P.continuous) ha
    intro x hx
    apply subset_closure
    intro hz
    apply hx
    change (coneCutoff (q i) (c i) (P x):ℂ)=0
    simp [hz]
  exact coneCutoff_support_margin (q i) (hc i) hs

/-- Every point of the genuine forward tube lies in an open damping
chart. This uses all physical suffixes simultaneously, including the
zero-total-momentum direction; the zero-gap case is automatic. -/
theorem exists_forwardConeChart {k : ℕ} {w₀ : ComplexGaps k} (hw₀ : w₀∈forwardTube k) :
    ∃ C : ForwardConeChart k,w₀∈C.O := by
  classical
  let q := fun i : Fin k=>gapIm w₀ i
  choose c hc hq using fun i : Fin k=>forwardCone_inner_margin (hw₀ i)
  obtain ⟨δ,hδ,hδc⟩ := Pi.exists_forall_pos_add_lt (x:=fun _ : Fin k=>(0:ℝ))
    (y:=fun i=>c i/2) (fun i=>by positivity [hc i])
  have hδc' (i : Fin k) : δ<c i/2 := by simpa using hδc i
  let O := ⋂ i : Fin k, (gapImCLM k i) ⁻¹' Metric.ball (q i) (c i/2)
  have hO : IsOpen O := isOpen_iInter_of_finite fun i=>Metric.isOpen_ball.preimage (gapImCLM k i).continuous
  have hw : w₀∈O := by
    apply mem_iInter.mpr
    intro i
    simp [q,Metric.mem_ball,hc i]
  let N := 1+2*‖(flat (k+1)).toContinuousLinearMap‖
  have hN : 0<N := by dsimp [N]; positivity
  let A := 2*Real.pi*(5*δ+5*k)
  let a := 2*Real.pi*δ/N
  have ha : 0<a := by dsimp [a]; positivity [Real.pi_pos]
  refine ⟨⟨O,hO,angularFactor k q c,angularFactor_growth k q c,
    angularFactor_one k q c hc hq,A,a,ha,?_⟩,hw⟩
  intro w hw p hp
  have hL (i : Fin k) : δ*‖suffixMomentumAfter (k+1) (i.val+1) p‖-5 ≤
      inner ℝ (gapIm w i) (suffixMomentumAfter (k+1) (i.val+1) p) := by
    let P := suffixMomentumAfter (k+1) (i.val+1) p
    have hM := angular_suffix_margin k q c hc hp i
    have hi : ‖gapIm w i-q i‖<c i/2 := by
      have h := mem_iInter.mp hw i
      simpa [Metric.mem_ball,dist_eq_norm] using h
    have hh : -‖gapIm w i-q i‖*‖P‖≤ inner ℝ (gapIm w i-q i) P :=
      by simpa only [neg_mul] using neg_le_of_abs_le (abs_real_inner_le_norm (gapIm w i-q i) P)
    rw [inner_sub_left] at hh
    have h₁ := mul_le_mul_of_nonneg_right hi.le (norm_nonneg P)
    have h₂ := mul_le_mul_of_nonneg_right (hδc' i).le (norm_nonneg P)
    change c i*‖P‖-5≤ inner ℝ (q i) P at hM
    change δ*‖P‖-5≤ inner ℝ (gapIm w i) P
    linarith
  have hS := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hL i)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hS
  have hT := angular_total_bound k q c hp
  have hNorm := absolute_momentum_norm_bound k p
  change ‖p‖≤N*momentumSize k p at hNorm
  have hd : ‖p‖/N≤momentumSize k p := (div_le_iff₀ hN).2 (by linarith [hNorm])
  unfold momentumSize at hd
  have hM := mul_le_mul_of_nonneg_left (show ‖p‖/N-5≤
    ∑ i : Fin k,‖suffixMomentumAfter (k+1) (i.val+1) p‖ by linarith) hδ.le
  rw [complexPhase_real]
  have hP := mul_le_mul_of_nonneg_left (show δ*(‖p‖/N-5)-5*k≤
    ∑ i : Fin k,inner ℝ (gapIm w i) (suffixMomentumAfter (k+1) (i.val+1) p) by linarith)
    (show 0≤2*Real.pi by positivity)
  calc
    _ ≤ -(2*Real.pi)*(δ*(‖p‖/N-5)-5*k) := by nlinarith only [hP]
    _ = _ := by dsimp [A,a]; ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
