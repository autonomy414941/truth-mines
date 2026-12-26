module

public import TruthMines.Results.WilsonSlabOverlap.Axis
public import TruthMines.Results.WilsonSlabOverlap.SlabGibbs
public import TruthMines.Results.WilsonSlabOverlap.Covariance

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem spin_local (x : Site n) (i : Fin 4) :
    DependsOn (spin x i) ↑({(x,0)} : Finset (Edge n)) := by
  intro U W h
  simp only [spin,h (x,0) (by simp)]

omit [NeZero n] in
theorem spin_osc (x : Site n) (i : Fin 4) : OscillationBound (spin x i) (fun _ => 2) := by
  intro e U t
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans ((add_le_add (spin_bdd x i _) (spin_bdd x i _)).trans (by norm_num))

theorem cov_decay {b : ℝ} (hb : 0 ≤ b) (hq : 6 * Real.tanh b < 1)
    (U : Field n) (x y : Site n) (a i j : Fin 4) :
    |slabCov b U x y i j| ≤ 4 * (6 * Real.tanh b) ^ axisDist (x a) (y a) := by
  have hc : (Fintype.card Port : ℝ) = 6 := by norm_num [Port]
  have h := IsSingleSiteGibbs.abs_covariance_le (interaction hb U) (hc ▸ hq.le)
    (slab_gibbs b U) (D:=fun e => axisDist (e.1 a) (y a)) (neighbor_dist a y)
    (continuous_spin x i) (continuous_spin y j) (spin_local x i) (spin_local y j)
    (by simp) (spin_bdd y j) (spin_osc x i)
  simp only [slab_integral, Finset.sum_singleton, hc] at h
  rw [slabCov]
  exact h.trans (by ring_nf; exact le_rfl)

theorem disorder : strongCouplingDecay := by
  intro L inst _ b hb hq x y hx hy a
  rw [overlap_hs b x y hx hy]
  let D := axisDist (x a) (y a)
  let t := (6 * Real.tanh b) ^ D
  have hi : Integrable (fun U => ∑ i, ∑ j, slabCov b U x y i j ^ 2)
      (wilsonMeasure 2 (box L) b) := compactInt (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (continuous_cov b x y i j).pow 2)
  have h (U : Field L) : ∑ i, ∑ j, slabCov b U x y i j ^ 2 ≤ 256 * t ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (4*t)^2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (cov_decay hb hq U x y a i j) 2
      _ = _ := by simp; ring
  refine (integral_mono hi (integrable_const _) h).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul, mul_comm 2, pow_mul]

end TruthMines.Results.WilsonSlabOverlap
