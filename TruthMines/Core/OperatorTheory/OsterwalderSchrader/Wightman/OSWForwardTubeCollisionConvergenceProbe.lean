module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCollisionSupportProbe

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWForwardTubeCollisionTaylor OSWForwardTubeCollisionSupport

namespace OSWForwardTubeCollisionConvergence

/-- Removing a shrinking neighborhood of a single collision
diagonal converges in every Schwartz seminorm, on the full
collision-flat test space. -/
theorem maskedPart_tendsto {n : ℕ} (a : 𝓢(Euclidean4,ℂ))
    (ha : tsupport (a:Euclidean4→ℂ)⊆Metric.closedBall 0 2)
    {i j : Fin n} (hij : i≠j) (f : Test n) (hf : CollisionFlat f) :
    Tendsto (fun s : ℝ=>maskedPart a i j s f) atTop (𝓝 0) := by
  apply ((schwartz_withSeminorms ℂ (Tuples n) ℂ).tendsto_nhds _ 0).2
  rintro ⟨p,m⟩ ε hε
  simp only [sub_zero]
  choose C hC HC using fun l : ℕ=>weighted_flat_Taylor_jet l f p m
  let A l := SchwartzMap.seminorm ℂ 0 l a
  let D (l : ℕ) := (m.choose l:ℝ)*A l*2^l*C (m-l)*2^(m+1)
  let B := ∑ l ∈ Finset.range (m+1),D l
  have hB : 0≤B := Finset.sum_nonneg fun l _=>by dsimp [D,A]; positivity [hC (m-l),apply_nonneg (SchwartzMap.seminorm ℂ 0 l) a]
  have hSem (s : ℝ) (hs : 2≤s) :
      SchwartzMap.seminorm ℂ p m (maskedPart a i j s f)≤B*s⁻¹ := by
    apply SchwartzMap.seminorm_le_bound ℂ p m _ (mul_nonneg hB (inv_nonneg.mpr (by positivity)))
    intro X
    let g (X : Tuples n) := a ((s • pairGap i j) X)
    have e : ((maskedPart a i j s f : Test n):Tuples n→ℂ)=(fun X=>g X*f X) := by
      funext X
      simpa only [g,ContinuousLinearMap.smul_apply,pairGap_apply] using maskedPart_apply a i j s f X
    rw [e]
    by_cases hX : X∈tsupport g
    · have hNear := gapMask_support a ha i j s hX
      have hs' : 0<s := by linarith
      have hd : ‖X j-X i‖≤2/s := by
        change (s • pairGap i j) X∈Metric.closedBall 0 2 at hNear
        rw [Metric.mem_closedBall,dist_zero_right,ContinuousLinearMap.smul_apply,pairGap_apply,
          norm_smul,Real.norm_eq_abs,abs_of_pos hs'] at hNear
        exact (le_div_iff₀ hs').mpr (by linarith)
      let Y := collapseSlot X i j
      have hY : ‖X-Y‖≤2/s := (norm_sub_collapse_le X i j).trans hd
      have hE : 2/s≤1 := (div_le_iff₀ hs').mpr (by simpa using hs)
      have hl (l : ℕ) : ‖X‖^p*‖iteratedFDeriv ℝ l (f:Tuples n→ℂ) X‖≤C l*(2/s)^(m+1) := by
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg X) (by linarith) p) (norm_nonneg _)).trans
          ((HC l X Y (hY.trans hE) (hf Y (collapseSlot_collides X hij)).2).trans ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY _) (hC l)
      have hsmooth : ContDiff ℝ ∞ g := a.smooth'.comp (s • pairGap i j).contDiff
      have hDer := norm_iteratedFDeriv_mul_le (f:=g) (g:=(f:Tuples n→ℂ)) hsmooth f.smooth' X (n:=m)
        (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
      refine (mul_le_mul_of_nonneg_left hDer (by positivity)).trans ?_
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro l hL
      have hle : l≤m := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hL
      have hm : s^l≤s^m := pow_le_pow_right₀ (by linarith) hle
      have hA : 0≤A l := apply_nonneg _ _
      have hG : ‖iteratedFDeriv ℝ l g X‖≤A l*2^l*s^m := by
        refine (gapMask_iterated_bound a i j s hs'.le l X).trans ?_
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) hA
      calc
        _ = (m.choose l:ℝ)*‖iteratedFDeriv ℝ l g X‖*
          (‖X‖^p*‖iteratedFDeriv ℝ (m-l) (f:Tuples n→ℂ) X‖) := by ring
        _ ≤ (m.choose l:ℝ)*(A l*2^l*s^m)*(C (m-l)*(2/s)^(m+1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG (by positivity)) (hl _) (by positivity)
            (by positivity)
        _ = D l*s⁻¹ := by
          dsimp [D]
          rw [div_pow,pow_succ s]
          field_simp [hs'.ne']
    · have hMul : tsupport (fun X=>g X*f X)⊆tsupport g := by
        apply closure_mono
        intro Z hZ
        exact left_ne_zero_of_mul hZ
      have hz : iteratedFDeriv ℝ m (fun X=>g X*f X) X=0 :=
        image_eq_zero_of_notMem_tsupport (fun h=>hX (hMul (tsupport_iteratedFDeriv_subset m h)))
      rw [hz,norm_zero,mul_zero]
      exact mul_nonneg hB (inv_nonneg.mpr (by linarith))
  have hZ : Tendsto (fun s : ℝ=>B*s⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul B
  filter_upwards [eventually_ge_atTop (2:ℝ),hZ.eventually (Iio_mem_nhds hε)] with s hs hS
  exact (hSem s hs).trans_lt hS

theorem removePair_tendsto {n : ℕ} (a : 𝓢(Euclidean4,ℂ))
    (ha : tsupport (a:Euclidean4→ℂ)⊆Metric.closedBall 0 2)
    {i j : Fin n} (hij : i≠j) (f : Test n) (hf : CollisionFlat f) :
    Tendsto (fun s : ℝ=>removePair a i j s f) atTop (𝓝 f) := by
  simpa only [removePair,sub_zero] using tendsto_const_nhds.sub (maskedPart_tendsto a ha hij f hf)

end OSWForwardTubeCollisionConvergence
