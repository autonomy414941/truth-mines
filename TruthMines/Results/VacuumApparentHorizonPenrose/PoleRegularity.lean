module
public import TruthMines.Results.VacuumApparentHorizonPenrose.PoleAverage

/-!
# Recovering slope regularity at both zeros of the weight

At either pole c, a solution (weight · v)' = g satisfies
  (x+c) v(x) = - ∫₀¹ g(c+(x-c)t) dt.
A second product identity gives a derivative of every weighted power without
assuming a derivative of v. Together they avoid division by a vanishing weight.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

namespace Pole

private lemma pole_value {v g : ℝ → ℝ} {c : ℝ} (hc : c ^ 2 = 1)
    (hv : ContinuousAt v c) (hd : HasDerivAt (flux v) (g c) c) :
    g c = -2 * c * v c := by
  apply hd.unique
  rw [hasDerivAt_iff_tendsto_slope]
  apply ((hasDerivAt_iff_tendsto_slope.mp (weight_deriv c)).mul
    (hv.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  apply Eventually.of_forall
  intro t
  simp only [slope_def_field,flux,weight,hc]
  ring

private lemma pole_avg_eq {v g : ℝ → ℝ} {c x : ℝ} (hc : c ∈ window) (hp : c ^ 2 = 1)
    (hv : ContinuousOn v window) (hg : ContinuousOn g window)
    (hd : ∀ u ∈ window, HasDerivAt (flux v) (g u) u) (hx : x ∈ window) :
    radialAvg g c 0 x = -(x + c) * v x := by
  unfold radialAvg
  simp only [pow_zero,one_mul]
  by_cases he : x = c
  · subst x
    simp only [sub_self,zero_mul,add_zero,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,one_mul]
    rw [pole_value hp (hv.continuousAt (window_open.mem_nhds hc)) (hd c hc)]
    ring
  have hs : uIcc c x ⊆ window := ordConnected_Ioo.uIcc_subset hc hx
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hd u (hs hu)) ((hg.mono hs).intervalIntegrable)
  rw [intervalIntegral.integral_comp_add_mul g (sub_ne_zero.mpr he) c,
    mul_zero,add_zero,mul_one,show c + (x - c) = x by ring,smul_eq_mul,hft]
  simp only [flux,weight,hp,sub_self,zero_mul,sub_zero]
  rw [← div_eq_inv_mul, div_eq_iff (sub_ne_zero.mpr he)]
  linear_combination v x * hp.symm

lemma recover_slope {v g : ℝ → ℝ} {n : ℕ} (hv : ContinuousOn v window)
    (hg : ContDiffOn ℝ n g window) (hd : ∀ u ∈ window, HasDerivAt (flux v) (g u) u) :
    ContDiffOn ℝ n v window := by
  apply window_open.contDiffOn_iff.mpr
  intro x hx
  obtain ⟨c,hc,hp,hn⟩ : ∃ c ∈ window, c ^ 2 = 1 ∧ x ≠ -c := by
    rcases le_total 0 x with h|h
    · exact ⟨1,by norm_num [window],by norm_num,by linarith⟩
    · exact ⟨-1,by norm_num [window],by norm_num,by linarith⟩
  have hdv : ContDiffAt ℝ n (fun t => -radialAvg g c 0 t / (t + c)) x :=
    ((avg_smooth hc hg 0).contDiffAt (window_open.mem_nhds hx)).neg.div
      (contDiffAt_id.add contDiffAt_const) (by change x + c ≠ 0; exact fun h => hn (eq_neg_of_add_eq_zero_left h))
  apply hdv.congr_of_eventuallyEq
  filter_upwards [window_open.mem_nhds hx,eventually_ne_nhds hn] with t ht ht'
  have hn' : t + c ≠ 0 := fun h => ht' (eq_neg_of_add_eq_zero_left h)
  rw [pole_avg_eq hc hp hv hg.continuousOn hd ht,eq_div_iff hn']
  ring

lemma weighted_succ_deriv {v : ℝ → ℝ} {x g d : ℝ} {k : ℕ}
    (hv : ContinuousAt v x) (hd : HasDerivAt (flux v) g x)
    (hk : HasDerivAt (weighted v k) d x) :
    HasDerivAt (weighted v (k + 1)) (d * v x + v x ^ k * (g - -2 * x * v x)) x := by
  rw [hasDerivAt_iff_tendsto_slope] at hd hk ⊢
  have h1 := hasDerivAt_iff_tendsto_slope.mp (weight_deriv x)
  have h2 := (hv.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))).pow k
  have h3 : Tendsto (fun _ : ℝ => v x) (𝓝[≠] x) (𝓝 (v x)) := tendsto_const_nhds
  apply ((hk.mul h3).add (h2.mul (hd.sub (h1.mul h3)))).congr'
  apply Eventually.of_forall
  intro t
  simp only [slope_def_field,weighted,flux,pow_succ]
  ring

lemma smooth_succ {v g : ℝ → ℝ} {n : ℕ} (hg : ContDiffOn ℝ n g window)
    (hd : ∀ x ∈ window, HasDerivAt v (g x) x) :
    ContDiffOn ℝ (↑(n+1 : ℕ)) v window := by
  rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen window_open]
  exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
    by simp, hg.congr (fun x hx => (hd x hx).deriv)⟩

theorem weighted_smooth_succ {v g : ℝ → ℝ} {n : ℕ}
    (hv : ContDiffOn ℝ n v window) (hg : ContDiffOn ℝ n g window)
    (hd : ∀ x ∈ window, HasDerivAt (flux v) (g x) x) (k : ℕ) :
    ContDiffOn ℝ (↑(n+1 : ℕ)) (weighted v k) window := by
  have hs : ∃ d : ℝ → ℝ, ContDiffOn ℝ n d window ∧
      ∀ x ∈ window, HasDerivAt (weighted v k) (d x) x := by
    induction k with
    | zero =>
      refine ⟨fun x => -2 * x, by fun_prop, fun x _ => ?_⟩
      rw [show weighted v 0 = weight by funext u; simp [weighted]]
      exact weight_deriv x
    | succ k ih =>
      obtain ⟨d,hc,hk⟩ := ih
      refine ⟨fun x => d x * v x + v x ^ k * (g x - -2 * x * v x), by fun_prop, ?_⟩
      intro x hx
      exact weighted_succ_deriv (hv.continuousOn.continuousAt (window_open.mem_nhds hx))
        (hd x hx) (hk x hx)
  obtain ⟨d,hc,hk⟩ := hs
  exact smooth_succ hc hk

end Pole

end TruthMines.VacuumApparentHorizonPenrose
