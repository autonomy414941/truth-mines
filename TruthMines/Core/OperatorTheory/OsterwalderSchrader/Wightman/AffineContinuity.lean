module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Minkowski

/-!
# Continuity of the actual affine pullbacks in Schwartz topology

The linear part need not preserve the Euclidean norm. The weighted mean
value estimate and continuous multilinear composition give control near
the identity in the full topology, which will be used for strongly
continuous Poincare transformations of the reconstructed fields.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped SchwartzMap Topology ContDiff

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weighted_linear_displacement (f : 𝓢(E,ℂ)) (k j : ℕ)
    (A : E →L[ℝ] E) (x : E) (hA : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 1/2) :
    ‖x‖^k * ‖iteratedFDeriv ℝ j (f:E→ℂ) (A x) -
      iteratedFDeriv ℝ j (f:E→ℂ) x‖ ≤
      2^(k+1) * SchwartzMap.seminorm ℂ (k+1) (j+1) f *
        ‖A - ContinuousLinearMap.id ℝ E‖ := by
  by_cases h0 : x = 0
  · subst x
    simp
    positivity
  let D := iteratedFDeriv ℝ j (f:E→ℂ)
  let B : ℝ := 2^(k+1) * SchwartzMap.seminorm ℂ (k+1) (j+1) f
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr h0
  have hp : 0 < ‖x‖^(k+1) := pow_pos hxp _
  have hdiff : Differentiable ℝ D :=
    (f.smooth'.of_le (show (↑(j+1):ℕ∞ω) ≤ ∞ by simp)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
  have hnorm (y : E) (hy : y ∈ Metric.closedBall x (‖x‖/2)) :
      ‖fderiv ℝ D y‖ ≤ B / ‖x‖^(k+1) := by
    apply (le_div_iff₀ hp).2
    have hx : ‖x‖ ≤ 2 * ‖y‖ := by
      have hy' : ‖x-y‖ ≤ ‖x‖/2 := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hy
      have h := norm_add_le (x-y) y
      rw [sub_add_cancel] at h
      linarith
    rw [show ‖fderiv ℝ D y‖ = ‖iteratedFDeriv ℝ (j+1) (f:E→ℂ) y‖ from
      norm_fderiv_iteratedFDeriv]
    calc
      _ ≤ ‖iteratedFDeriv ℝ (j+1) (f:E→ℂ) y‖ * (2 * ‖y‖)^(k+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)
      _ = 2^(k+1) * (‖y‖^(k+1) * ‖iteratedFDeriv ℝ (j+1) (f:E→ℂ) y‖) := by
        rw [mul_pow]; ring
      _ ≤ B := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ _ _ f y) (by positivity)
  have hdist : ‖A x - x‖ ≤ ‖A-ContinuousLinearMap.id ℝ E‖ * ‖x‖ := by
    exact (A - ContinuousLinearMap.id ℝ E).le_opNorm x
  have hx₁ : x ∈ Metric.closedBall x (‖x‖/2) :=
    Metric.mem_closedBall_self (by positivity)
  have hx₂ : A x ∈ Metric.closedBall x (‖x‖/2) := by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    exact hdist.trans (by nlinarith [norm_nonneg x])
  have hm := (convex_closedBall x (‖x‖/2)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := D) (fun y _ => hdiff y) hnorm hx₁ hx₂
  calc
    _ ≤ ‖x‖^k * (B / ‖x‖^(k+1) * ‖A x-x‖) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ ‖x‖^k * (B / ‖x‖^(k+1) * (‖A-ContinuousLinearMap.id ℝ E‖ * ‖x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist (by positivity)) (by positivity)
    _ = B * ‖A-ContinuousLinearMap.id ℝ E‖ := by
      rw [pow_succ]
      field_simp [ne_of_gt hxp]

private abbrev Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℂ

private noncomputable def composeJets (j : ℕ) (A : E →L[ℝ] E) : Jet E j →L[ℝ] Jet E j :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => A)

private theorem composeJets_continuous (j : ℕ) :
    Continuous (composeJets (E := E) j) :=
  (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin j => E) (fun _ : Fin j => E) ℂ).cont.comp
      (continuous_pi fun _ => continuous_id)

private theorem composeJets_id (j : ℕ) :
    composeJets (E := E) j (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ (Jet E j) := by
  ext x a
  rfl

private theorem composeJets_norm_le (j : ℕ) (A : E →L[ℝ] E) :
    ‖composeJets j A‖ ≤ ‖A‖^j := by
  simpa [composeJets] using
    (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℂ
      (fun _ : Fin j => A))

/-- Pullback by linear equivalences tending to the identity converges on
every full Schwartz test, in all Schwartz seminorms. -/
theorem linear_pullback_tendsto {ι : Type*} {l : Filter ι}
    (A : ι → E ≃L[ℝ] E) (hA : Tendsto (fun i => (A i).toContinuousLinearMap)
      l (𝓝 (ContinuousLinearMap.id ℝ E))) (f : 𝓢(E,ℂ)) :
    Tendsto (fun i => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A i) f)
      l (𝓝 f) := by
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ f).2
  rintro ⟨k,j⟩ ε hε
  let δ := fun i => ‖(A i).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  let C := fun i => ‖composeJets j (A i).toContinuousLinearMap - composeJets j (ContinuousLinearMap.id ℝ E)‖
  let B := 2^(j+k+1) * SchwartzMap.seminorm ℂ (k+1) (j+1) f
  have hδ : Tendsto δ l (𝓝 0) := by
    simpa [δ] using (hA.sub (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E))).norm
  have hc := (composeJets_continuous (E:=E) j).tendsto (ContinuousLinearMap.id ℝ E) |>.comp hA
  have hC : Tendsto C l (𝓝 0) := by
    have hd := (continuous_id.dist (continuous_const
      (y := composeJets j (ContinuousLinearMap.id ℝ E)))).tendsto
        (composeJets j (ContinuousLinearMap.id ℝ E))
    have he := hd.comp hc
    change Tendsto (fun i => dist (composeJets j (A i).toContinuousLinearMap)
      (composeJets j (ContinuousLinearMap.id ℝ E))) l (𝓝 (dist _ _)) at he
    simp only [id_eq, dist_self] at he
    apply he.congr'
    filter_upwards [] with i
    exact dist_eq_norm (composeJets j (A i).toContinuousLinearMap) (composeJets j (ContinuousLinearMap.id ℝ E))
  have hlim : Tendsto (fun i => B * δ i + C i * SchwartzMap.seminorm ℂ k j f) l (𝓝 0) := by
    simpa using (hδ.const_mul B).add (hC.mul_const (SchwartzMap.seminorm ℂ k j f))
  filter_upwards [hδ.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hlim.eventually (Iio_mem_nhds hε)] with i hi he
  change SchwartzMap.seminorm ℂ k j (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A i) f - f) < ε
  apply lt_of_le_of_lt _ he
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by unfold B δ C; positivity)
  intro x
  let L := (A i).toContinuousLinearMap
  let J := iteratedFDeriv ℝ j (f:E→ℂ)
  have hLn : ‖L‖ ≤ 2 := by
    have e : L = L-ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E := by abel
    calc
      ‖L‖ = ‖L-ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E‖ := congrArg norm e
      _ ≤ ‖L-ContinuousLinearMap.id ℝ E‖ + ‖ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
      _ ≤ _ := by have h := ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=E); dsimp [δ] at hi; dsimp [L]; linarith
  have hf : ContDiff ℝ j (f:E→ℂ) := f.smooth'.of_le (by simp)
  change ‖x‖^k * ‖iteratedFDeriv ℝ j ((f:E→ℂ) ∘ L - (f:E→ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub (hf.comp L.contDiff) hf, Pi.sub_apply,
    L.iteratedFDeriv_comp_right (f := (f:E→ℂ)) f.smooth' x (i := j) (by simp)]
  change ‖x‖^k * ‖composeJets j L (J (L x)) - J x‖ ≤ _
  have e : composeJets j L (J (L x)) - J x =
      composeJets j L (J (L x) - J x) +
        (composeJets j L - composeJets j (ContinuousLinearMap.id ℝ E)) (J x) := by
    rw [composeJets_id, map_sub, sub_apply, ContinuousLinearMap.id_apply]
    abel
  rw [e]
  calc
    _ ≤ ‖x‖^k * (‖composeJets j L‖ * ‖J (L x)-J x‖ +
        ‖composeJets j L-composeJets j (ContinuousLinearMap.id ℝ E)‖ * ‖J x‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add ((composeJets j L).le_opNorm _) ((composeJets j L-composeJets j
          (ContinuousLinearMap.id ℝ E)).le_opNorm _))) (by positivity)
    _ = ‖composeJets j L‖ * (‖x‖^k * ‖J (L x)-J x‖) +
        C i * (‖x‖^k * ‖J x‖) := by
      change _ = ‖composeJets j L‖ * _ + ‖composeJets j L-composeJets j (ContinuousLinearMap.id ℝ E)‖ * _
      ring
    _ ≤ 2^j * (2^(k+1) * SchwartzMap.seminorm ℂ (k+1) (j+1) f * δ i) +
        C i * SchwartzMap.seminorm ℂ k j f := by
      apply add_le_add
      · apply mul_le_mul
        · exact (composeJets_norm_le j L).trans (pow_le_pow_left₀ (norm_nonneg _) hLn _)
        · exact weighted_linear_displacement f k j L x (le_of_lt hi)
        · positivity
        · positivity
      · exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k j f x) (by positivity)
    _ = _ := by dsimp [B]; rw [pow_add, pow_succ, pow_succ]; ring

/-- Joint continuity at zero translations, allowing the test itself to
vary in the Schwartz topology. -/
theorem translate_tendsto {ι : Type*} {l : Filter ι} {f : 𝓢(E,ℂ)}
    {u : ι → 𝓢(E,ℂ)} {a : ι → E} (hu : Tendsto u l (𝓝 f))
    (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => (u i).compSubConstCLM ℂ (a i)) l (𝓝 f) := by
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ f).2
  rintro ⟨k,j⟩ ε hε
  let p (a b : ℕ) (g : 𝓢(E,ℂ)) := SchwartzMap.seminorm ℂ a b g
  have hc (a b : ℕ) := (schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (a,b)
  have h₁ : Tendsto (fun i => p k j (u i-f)) l (𝓝 0) := by
    change Tendsto ((SchwartzMap.seminorm ℂ k j) ∘ fun i => u i-f) l (𝓝 0)
    simpa [schwartzSeminormFamily] using ((hc k j).tendsto _).comp
      (show Tendsto (fun i => u i-f) l (𝓝 0) by simpa using hu.sub (tendsto_const_nhds (x:=f)))
  have h₂ : Tendsto (fun i => 2^k*(p 0 (j+1) (u i)+p k (j+1) (u i))*‖a i‖) l (𝓝 0) := by
    have h := ((((hc 0 (j+1)).tendsto _).comp hu).add
      (((hc k (j+1)).tendsto _).comp hu)).const_mul (2^k:ℝ)
    simpa [p, schwartzSeminormFamily] using h.mul ha.norm
  have ht : Tendsto (fun i => 2^k*(p 0 (j+1) (u i)+p k (j+1) (u i))*‖a i‖ + p k j (u i-f)) l
      (𝓝 0) := by simpa using h₂.add h₁
  have han : Tendsto (fun i => ‖a i‖) l (𝓝 0) := by simpa using ha.norm
  filter_upwards [han.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),
    ht.eventually (Iio_mem_nhds hε)] with i hi he
  change p k j ((u i).compSubConstCLM ℂ (a i)-f)<ε
  have e : (u i).compSubConstCLM ℂ (a i)-f =
      ((u i).compSubConstCLM ℂ (a i)-u i)+(u i-f) := by abel
  rw [e]
  exact ((map_add_le_add _ _ _).trans
    (add_le_add (translation_seminorm_at_zero (u i) k j (a i) (le_of_lt (by simpa using hi))) le_rfl)).trans_lt he

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
