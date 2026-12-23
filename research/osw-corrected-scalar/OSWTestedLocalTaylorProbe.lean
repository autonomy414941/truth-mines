
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

noncomputable section
open Set Filter Complex
open scoped Topology BigOperators NNReal ENNReal

namespace OSWTestedLocalTaylor
set_option maxHeartbeats 520000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polarized real Taylor coefficient along one complex time line:
only the direction of the moving time coordinates is complex. -/
def lineCoeff (p : FormalMultilinearSeries ℝ E ℂ) (j : ℕ) (a b : E) (z : ℂ) : ℂ :=
  ∑ s : Finset (Fin j), z^s.card * p j (s.piecewise (fun _=>b) (fun _=>a))

private theorem lineCoeff_real (p : FormalMultilinearSeries ℝ E ℂ) (j : ℕ) (a b : E) (t : ℝ) :
    lineCoeff p j a b t = p j (fun _=>a+t • b) := by
  classical
  have H := (p j).toMultilinearMap.map_add_univ (fun _=>t • b) (fun _=>a)
  change p j ((fun _=>t • b)+(fun _=>a))=∑ s : Finset (Fin j),
    p j (s.piecewise (fun _=>t • b) (fun _=>a)) at H
  rw [show ((fun _ : Fin j=>t • b)+(fun _=>a))=(fun _=>a+t • b) by funext i; simp [add_comm]] at H
  rw [H,lineCoeff]
  apply Finset.sum_congr rfl
  intro s _
  have hh := (p j).toMultilinearMap.map_piecewise_smul (fun _=>t)
    (s.piecewise (fun _=>b) (fun _=>a)) s
  have e : s.piecewise ((fun i=>t • (s.piecewise (fun _=>b) (fun _=>a)) i)) (s.piecewise (fun _=>b) (fun _=>a)) =
      s.piecewise (fun _=>t • b) (fun _=>a) := by
    funext i
    by_cases hi : i∈s <;> simp [hi]
  rw [e] at hh
  change p j (s.piecewise (fun _=>t • b) (fun _=>a))=
    (∏ _i∈s,t) • p j (s.piecewise (fun _=>b) (fun _=>a)) at hh
  rw [hh]
  simp [Complex.real_smul]

private theorem lineCoeff_norm (p : FormalMultilinearSeries ℝ E ℂ) (j : ℕ) (a b : E) (z : ℂ)
    (d : ℝ) (hd : 0≤d) (ha : ‖a‖≤d) (hb : ‖b‖≤d) (hz : ‖z‖≤2) :
    ‖lineCoeff p j a b z‖ ≤ ‖p j‖*(4*d)^j := by
  classical
  have hF (s : Finset (Fin j)) : ‖p j (s.piecewise (fun _=>b) (fun _=>a))‖ ≤ ‖p j‖*d^j := by
    refine ((p j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc
      _ ≤ ∏ _i : Fin j,d := Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>by
        by_cases h : i∈s <;> simp [h,ha,hb])
      _ = _ := by simp
  calc
    ‖lineCoeff p j a b z‖ ≤ ∑ s : Finset (Fin j),
        (‖z‖^s.card)*‖p j (s.piecewise (fun _=>b) (fun _=>a))‖ := by
      simpa only [lineCoeff,norm_mul,norm_pow] using (norm_sum_le Finset.univ
        (fun s : Finset (Fin j)=>z^s.card * p j (s.piecewise (fun _=>b) (fun _=>a))))
    _ ≤ ∑ _s : Finset (Fin j), (2:ℝ)^j*(‖p j‖*d^j) := by
      apply Finset.sum_le_sum
      intro s _
      have hZ : ‖z‖^s.card≤(2:ℝ)^j :=
        (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ (by norm_num)
          (by simpa using (Finset.card_le_univ s)))
      exact mul_le_mul hZ (hF s) (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
        Nat.cast_ofNat,mul_pow]
      calc
        _ = ‖p j‖*((2:ℝ)^j*(2:ℝ)^j)*d^j := by ring
        _ = _ := by rw [←mul_pow]; norm_num; ring

private theorem lineCoeff_joint_cont (p : FormalMultilinearSeries ℝ E ℂ) (j : ℕ) :
    Continuous (fun w : (E × E) × ℂ => lineCoeff p j w.1.1 w.1.2 w.2) := by
  unfold lineCoeff
  apply continuous_finset_sum
  intro s _
  apply (continuous_snd.pow _).mul
  apply (p j).cont.comp
  apply continuous_pi
  intro i
  by_cases h : i∈s
  · simpa [h,Function.comp_def] using (continuous_snd.comp continuous_fst : Continuous (fun w : (E × E) × ℂ=>w.1.2))
  · simpa [h,Function.comp_def] using (continuous_fst.comp continuous_fst : Continuous (fun w : (E × E) × ℂ=>w.1.1))

private theorem lineCoeff_complex_hol (p : FormalMultilinearSeries ℝ E ℂ) (j : ℕ) (a b : E) :
    Differentiable ℂ (fun z => lineCoeff p j a b z) := by
  unfold lineCoeff
  have he (s : Finset (Fin j)) : Differentiable ℂ (fun z : ℂ=>z^s.card *
      p j (s.piecewise (fun _=>b) (fun _=>a))) := by fun_prop
  let F (s : Finset (Fin j)) (z : ℂ) := z^s.card * p j (s.piecewise (fun _=>b) (fun _=>a))
  have hSum : Differentiable ℂ (∑ s,F s) := Differentiable.sum (fun s _=>he s)
  have ee : (∑ s,F s) = fun z=>∑ s,F s z := by funext z; exact Finset.sum_apply _ _ _
  rw [ee] at hSum
  exact hSum

def lineExtension (p : FormalMultilinearSeries ℝ E ℂ) (a b : E) (z : ℂ) : ℂ :=
  ∑' j,lineCoeff p j a b z

theorem lineExtension_cont_hol (p : FormalMultilinearSeries ℝ E ℂ)
    (d : ℝ≥0) (hd : (↑(4*d):ℝ≥0∞)<p.radius) :
    ContinuousOn (fun w : (E × E) × ℂ => lineExtension p w.1.1 w.1.2 w.2)
      ((Metric.closedBall 0 (d:ℝ) ×ˢ Metric.closedBall 0 (d:ℝ)) ×ˢ Metric.closedBall 0 2) ∧
    ∀ a b : E, ‖a‖≤d → ‖b‖≤d → DifferentiableOn ℂ (lineExtension p a b) (Metric.ball 0 2) := by
  have hSum := p.summable_norm_mul_pow hd
  constructor
  · apply continuousOn_tsum (u:=fun j=>‖p j‖*((4:ℝ)*(d:ℝ))^j)
      (fun j=>(lineCoeff_joint_cont p j).continuousOn)
    · simpa using hSum
    · intro j w hw
      exact lineCoeff_norm p j w.1.1 w.1.2 w.2 d d.property
        (by simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1.1)
        (by simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1.2)
        (by simpa only [Metric.mem_closedBall,dist_zero_right] using hw.2)
  · intro a b ha hb
    apply Complex.differentiableOn_tsum_of_summable_norm (u:=fun j=>‖p j‖*((4:ℝ)*(d:ℝ))^j)
    · simpa using hSum
    · exact fun j=>(lineCoeff_complex_hol p j a b).differentiableOn
    · exact Metric.isOpen_ball
    · intro j z hz
      exact lineCoeff_norm p j a b z d d.property ha hb (by
        have e : ‖z‖<2 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
        exact e.le)

theorem lineExtension_eq_real_of_powerSeries {f : E→ℂ} {p : FormalMultilinearSeries ℝ E ℂ}
    {x : E} {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall f p x r) (a b : E) (t : ℝ)
    (hy : a+t • b∈Metric.eball 0 r) :
    lineExtension p a b t=f (x+a+t • b) := by
  have hh := h.hasSum hy
  have he : x+(a+t • b)=x+a+t • b := (add_assoc _ _ _).symm
  rw [he] at hh
  unfold lineExtension
  simp_rw [lineCoeff_real]
  exact hh.tsum_eq

#print axioms lineExtension_cont_hol
#print axioms lineExtension_eq_real_of_powerSeries


theorem lineExtension_norm_le (p : FormalMultilinearSeries ℝ E ℂ) (d : ℝ≥0)
    (hd : (↑(4*d):ℝ≥0∞)<p.radius) (a b : E) (z : ℂ) (ha : ‖a‖≤d) (hb : ‖b‖≤d) (hz : ‖z‖≤2) :
    ‖lineExtension p a b z‖≤∑' j, ‖p j‖*((4:ℝ)*(d:ℝ))^j := by
  have hB (j : ℕ) := lineCoeff_norm p j a b z d d.property ha hb hz
  have hSum : Summable (fun j=>‖p j‖*((4:ℝ)*(d:ℝ))^j) := by
    simpa using p.summable_norm_mul_pow hd
  have hN : Summable (fun j=>‖lineCoeff p j a b z‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hB hSum
  exact (norm_tsum_le_tsum_norm hN).trans (hN.tsum_le_tsum hB hSum)

end OSWTestedLocalTaylor
