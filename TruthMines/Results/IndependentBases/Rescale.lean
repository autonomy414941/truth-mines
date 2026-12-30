module

public import TruthMines.Results.IndependentBases.Repeated

/-!
# Sampling at the logarithmic denominator

At the original sampling scales the logarithmic denominators could
be sublinear. Resampling gives a positive rate for them, at the cost
of using the word bounds at all lengths.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.Combinatorics.Words

variable {a b K L : ℕ} {x W : ℝ} {y : ℕ → ℚ}

theorem word_bound [Sampling] (h : LinearBound a x K) :
    ∀ᶠ n in along, complexity a x (4*n) ≤ (K*4)*n := by
  filter_upwards [(eventually_gt_atTop 0).filter_mono along_le] with n hn
  rw [mul_assoc]
  exact h _ (by positivity)

private theorem good_scales [Sampling] (hx : Irrational x)
    (hu : allOrders (algebraMap ℚ ℝ) x y) (hW : 0 < W) :
    ∃ᶠ n : ℕ in atTop, ∃ z : ℚ, 0 < n ∧ n ≤ log z.den ∧ log z.den ≤ 2*n ∧
      |(z:ℝ)-x| ≤ exp (-(W*n)) := by
  obtain ⟨B,hB,h⟩ := denominator_bound hu.1
  have ht : Tendsto (fun m => log (y m).den) along atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (denominator_grows hx hu))
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨m,hm,h₁,h₂⟩ := ((ht.eventually (eventually_ge_atTop (↑(N+1):ℝ))).and
    (h.and (hu.2 (-(W*B))))).exists
  let n := ⌊log (y m).den⌋₊
  have hn : N+1 ≤ n := Nat.le_floor hm
  have hl : (n:ℝ) ≤ log (y m).den := Nat.floor_le ((Nat.cast_nonneg _).trans hm)
  refine ⟨n,by omega,y m,by omega,hl,?_,?_⟩
  · have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have : log (y m).den < n+1 := Nat.lt_floor_add_one _
    linarith
  · rw [eq_ratCast,Real.norm_eq_abs,scale,neg_mul,mul_assoc] at h₂
    exact h₂.trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hl.trans h₁) hW.le)))

private theorem sampled_cycles (ha : 1 < a) (hb : 1 < b)
    (hw : LinearBound a x K) (hw' : LinearBound b x L)
    (h : ∀ W : ℝ, 0 < W → ∃ᶠ n : ℕ in atTop, ∃ z : ℚ, 0 < n ∧ n ≤ log z.den ∧
      log z.den ≤ 2*n ∧ |(z:ℝ)-x| ≤ exp (-(W*n))) :
    ∃ _ : Sampling, ∃ z : ℕ → ℚ, ∃ i j t u,
      Moderate (den z) ∧ 1 ≤ rate realPlace (den z) ∧ Cycle a x z i t ∧ Cycle b x z j u := by
  obtain ⟨M,U,hU,h₁⟩ := return_bound ha hw
  obtain ⟨N,V,hV,h₂⟩ := return_bound hb hw'
  obtain ⟨s,hs⟩ := sampling_of_frequently (h (max U V) (lt_max_of_lt_left hU))
  obtain ⟨T,hT,h⟩ := eventually_iff_exists_mem.mp hs
  choose! z hz using h
  have he : ∀ᶠ n in along, 0 < n ∧ n ≤ log (z n).den ∧ log (z n).den ≤ 2*n ∧
      |(z n:ℝ)-x| ≤ exp (-(max U V*n)) := mem_of_superset hT hz
  have hy := den_moderate (by norm_num : (0:ℝ)<2) (he.mono fun _ hn => hn.2.2.1)
  have hc (a M : ℕ) (W : ℝ) (ha : 1 < a) (hW : W ≤ max U V)
      (hp : ∀ (n : ℕ) (y : ℚ), 0 < n → log y.den ≤ 2*n → |(y:ℝ)-x| ≤ exp (-(W*n)) →
        ∃ k t, k+t ≤ M*n ∧ Returns a x y k t) :
      ∃ i t, Cycle a x z i t := by
    have hh : ∀ n ∈ T, ∃ k t, k+t ≤ M*n ∧ Returns a x (z n) k t := fun n hn =>
      hp n _ (hz n hn).1 (hz n hn).2.2.1 ((hz n hn).2.2.2.trans
        (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg n)))))
    choose! i t hit using hh
    exact ⟨i,t,ha,⟨M,mem_of_superset hT fun n hn => (hit n hn).1⟩,
      mem_of_superset hT fun n hn => (hit n hn).2⟩
  obtain ⟨i,t,hi⟩ := hc a M U ha (le_max_left ..) h₁
  obtain ⟨j,u,hj⟩ := hc b N V hb (le_max_right ..) h₂
  refine ⟨s,z,i,j,t,u,hy,ge_of_tendsto (rate_limit _ hy) ?_,hi,hj⟩
  filter_upwards [he] with n hn
  rw [den,real_nat,le_div_iff₀ (by exact_mod_cast hn.1),one_mul]
  exact hn.2.1

theorem cycles (ha : 1 < a) (hb : 1 < b) (hi : Independent a b)
    (hw : LinearBound a x K) (hw' : LinearBound b x L) (hx : Irrational x) :
    ∃ _ : Sampling, ∃ z : ℕ → ℚ, ∃ i j t u,
      Moderate (den z) ∧ 1 ≤ rate realPlace (den z) ∧ Cycle a x z i t ∧ Cycle b x z j u := by
  let : Sampling := standardSampling
  obtain ⟨z,hz⟩ := simultaneous ha hb hi (B := max (K*4) (L*4))
    ((word_bound hw).mono fun _ hn => hn.trans (Nat.mul_le_mul_right _ (le_max_left ..)))
    ((word_bound hw').mono fun _ hn => hn.trans (Nat.mul_le_mul_right _ (le_max_right ..)))
  exact sampled_cycles ha hb hw hw' (fun _ h => good_scales hx hz h)

end TruthMines.IndependentBases
