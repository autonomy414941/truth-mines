/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.FejerProbability
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.AffineAverage

/-! # Fejér averaging of the actual Hölder jet spaces

Convergence is uniform for each derivative jet and not asserted in
the top-order big-Hölder norm.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Set Filter MeasureTheory
open scoped ContDiff NNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} {α : ℝ≥0}

/-- Actual averaging of translations in the fixed direction v. -/
@[no_expose] def axisFejer (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (v : E)
    (u : BoundedHolder E F m α) : BoundedHolder E F m α :=
  affineAverageHolder (A:=fun _ : ℝ=>ContinuousLinearMap.id ℝ E) (b:=fun t=> -t • v)
    (fejerProbability N) continuous_const (continuous_id.neg.smul continuous_const)
    (fun _=>ContinuousLinearMap.norm_id_le) hα hα₁ u

@[simp] theorem axisFejer_apply (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (v : E)
    (u : BoundedHolder E F m α) (x : E) :
    axisFejer hα hα₁ N v u x=∫ t,u (x-t • v) ∂fejerProbability N := by
  unfold axisFejer
  rw [affineAverageHolder_apply]
  exact integral_congr_ae (Eventually.of_forall fun t=>by simp [sub_eq_add_neg])

theorem norm_axisFejer_le (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (v : E)
    (u : BoundedHolder E F m α) : ‖axisFejer hα hα₁ N v u‖≤2*‖u‖ :=
  norm_affineAverageHolder_le (A:=fun _ : ℝ=>ContinuousLinearMap.id ℝ E) (b:=fun t=> -t • v)
    _ _ _ _ _ _ _

theorem axisFejer_jet (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (v : E)
    (u : BoundedHolder E F m α) {n : ℕ} (hn : n≤m) (x : E) :
    iteratedFDeriv ℝ n (axisFejer hα hα₁ N v u : E→F) x =
      ∫ t,iteratedFDeriv ℝ n (u : E→F) (x-t • v) ∂fejerProbability N := by
  let f : ℝ→E→F := fun t x=>u (x-t • v)
  have hf (t : ℝ) : HolderJetBoundsOn m α (2*‖u‖) (f t) univ := by
    have h := (HolderJetBoundsOn.ofBoundedHolder u hα₁).affine (by positivity)
      (ContinuousLinearMap.id ℝ E) (-t • v) ContinuousLinearMap.norm_id_le
    change HolderJetBoundsOn m α (2*‖u‖) (fun x=>u (x-t • v)) univ
    simpa only [ContinuousLinearMap.id_apply,neg_smul,sub_eq_add_neg] using h
  have hder (j : ℕ) (t : ℝ) (x : E) : iteratedFDeriv ℝ j (f t) x =
    iteratedFDeriv ℝ j (u : E→F) (x-t • v) := iteratedFDeriv_comp_sub j (t • v) x
  have hmeas : ∀ j≤m, ∀ x : E,
      AEStronglyMeasurable (fun t=>iteratedFDeriv ℝ j (f t) x) (fejerProbability N) := by
    intro j hj x
    simp_rw [hder]
    exact ((u.contDiff.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).aestronglyMeasurable
  rw [show (axisFejer hα hα₁ N v u : E→F)=averageFunction (fejerProbability N) f from
      funext (axisFejer_apply hα hα₁ N v u),iteratedFDeriv_averageFunction _ hf hmeas hn,averageJet]
  simp only [hder]

private theorem exists_delta_small {α : ℝ≥0} (hα : 0<α) {M ε : ℝ} (_hM : 0≤M) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ δ<Real.pi ∧ 2*M*δ^(α:ℝ)≤ε/2 := by
  have hcont : ContinuousAt (fun t : ℝ=>2*M*t^(α:ℝ)) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr α.coe_nonneg))
  have hx : (2*M)*(0:ℝ)^(α:ℝ)=0 := by
    rw [Real.zero_rpow (by exact_mod_cast hα.ne'),mul_zero]
  have ht := hcont.tendsto
  change Tendsto (fun t : ℝ=>2*M*t^(α:ℝ)) (𝓝 0) (𝓝 (2*M*(0:ℝ)^(α:ℝ))) at ht
  rw [hx] at ht
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.1
    (ht.eventually (gt_mem_nhds (half_pos hε)))
  let δ := min (r/2) (Real.pi/2)
  have hδ : 0<δ := lt_min (half_pos hr) (half_pos Real.pi_pos)
  refine ⟨δ,hδ,(min_le_right _ _).trans_lt (half_lt_self Real.pi_pos),?_⟩
  exact (hh δ (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ]; exact
    (min_le_left _ _).trans_lt (half_lt_self hr))).le

/-- Uniform approximation of every actual derivative jet on any
bounded subset of the true Hölder space. -/
theorem axisFejer_uniform_jets (hα : 0<α) (hα₁ : α≤1) (v : E) (hv : ‖v‖≤1)
    (M : ℝ) (hM : 0≤M) {ε : ℝ} (hε : 0<ε) :
    ∃ N₀ : ℕ,∀ N≥N₀,∀ u : BoundedHolder E F m α, ‖u‖≤M→∀ n≤m,∀ x,
      ‖iteratedFDeriv ℝ n (axisFejer hα hα₁ N v u : E→F) x-
        iteratedFDeriv ℝ n (u : E→F) x‖≤ε := by
  obtain ⟨δ,hδ,hδπ,hsmall⟩ := exists_delta_small hα hM hε
  let C := (2/Real.sin (δ/2))^2
  have ht : Tendsto (fun N:ℕ=>2*M*((N+1:ℝ)⁻¹*C)) atTop (𝓝 0) := by
    have hN : Tendsto (fun N:ℕ=>(N+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hh := tendsto_inv_atTop_zero.comp hN
    simpa only [Function.comp_apply,zero_mul,mul_zero] using (hh.mul_const C).const_mul (2*M)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N₀,?_⟩
  intro N hN u hu n hn x
  let G := fun t : ℝ=>iteratedFDeriv ℝ n (u : E→F) (x-t • v)-iteratedFDeriv ℝ n (u : E→F) x
  have hg : Continuous G :=
    ((u.contDiff.continuous_iteratedFDeriv (by exact_mod_cast hn)).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).sub continuous_const
  have hB (y : E) : ‖iteratedFDeriv ℝ n (u : E→F) y‖≤M :=
    (((u.norm_le_iff ‖u‖₊).1 le_rfl).1 n hn y).trans hu
  have hbound (t : ℝ) : ‖G t‖≤2*M :=
    (_root_.norm_sub_le _ _).trans (by linarith [hB (x-t • v),hB x])
  have hnear (t : ℝ) (ht : |t|≤δ) : ‖G t‖≤ε/2 := by
    have hh := (BoundedHolder.iteratedFDeriv_holderWith_lower u hn hα₁).dist_le (x-t • v) x
    rw [dist_eq_norm] at hh
    have he : dist (x-t • v) x=|t| * ‖v‖ := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs]
    have hdist : dist (x-t • v) x≤δ := by
      rw [he]
      exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans (by simpa using ht)
    dsimp [G]
    refine hh.trans ?_
    simp only [NNReal.coe_mul,NNReal.coe_ofNat,coe_nnnorm]
    exact (mul_le_mul (by linarith) (Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg)
      (Real.rpow_nonneg dist_nonneg _) (by positivity : 0≤2*M)).trans hsmall
  have hi : Integrable (fun t=>iteratedFDeriv ℝ n (u : E→F) (x-t • v)) (fejerProbability N) :=
    (integrable_const (μ:=fejerProbability N) M).mono'
      ((u.contDiff.continuous_iteratedFDeriv (by exact_mod_cast hn)).comp
        (continuous_const.sub (continuous_id.smul continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun t=>hB (x-t • v))
  rw [axisFejer_jet hα hα₁ N v u hn,← show (∫ t,G t ∂fejerProbability N)=
    (∫ t,iteratedFDeriv ℝ n (u : E→F) (x-t • v) ∂fejerProbability N)-
      iteratedFDeriv ℝ n (u : E→F) x from by
        dsimp [G]; rw [integral_sub hi (integrable_const _),integral_const]; simp]
  exact (norm_fejerProbability_integral_le N hg hδ hδπ (by positivity) (by positivity) hnear hbound).trans
    (by change ε/2+2*M*((N+1:ℝ)⁻¹*C)≤ε; linarith [hN₀ N hN])

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
