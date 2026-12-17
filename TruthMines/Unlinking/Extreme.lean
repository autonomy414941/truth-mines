module

public import TruthMines.Unlinking.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Independence removes the other polynomial's maximizing direction

Here the tilt argument recovers the extreme-direction reduction of
Zinger and Linnik in dimension three directly from independence. -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Unlinking


variable {f g : V → ℝ} {d e : ℕ} {u v : V}

private theorem probe_small (hf : Form f d) (hg : Form g e) (hv : Peak f d v)
    (hi : IndepFun f g μ) :
    TendstoInMeasure volume (fun n : ℕ => probe d f g v (n : ℝ)) atTop (0 : V → ℝ) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have ht := ENNReal.tendsto_ofReal
    ((tendsto_const_nhds (x := ∫ x, g x ^ 4 ∂μ)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨hint, hlt⟩ := probe_integral hf hg hv hi (R := (n : ℝ)) (by exact_mod_cast hn)
  rw [sub_zero, eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hlt)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ probe_nn)]
  exact le_of_eq (lintegral_congr fun y => Real.enorm_of_nonneg (probe_nn y))

def Ignores (g : V → ℝ) (v : V) := ∀ (t : ℝ) y, g (t • v + y) = g y

theorem extreme (hf : Form f d) (hg : Form g e) (hv : Peak f d v)
    (hi : IndepFun f g μ) : Ignores g v := by
  obtain ⟨s, hs, hs'⟩ := (probe_small hf hg hv hi).exists_seq_tendsto_ae
  have ht : Tendsto (fun n => (s n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop
  intro t
  apply congrFun
  refine Measure.eq_of_ae_eq (μ := volume) ?_ (hg.cont.comp (continuous_const.add
    continuous_id)) hg.cont
  filter_upwards [hs'] with y hy
  by_contra hn
  obtain ⟨a, ha, he⟩ := probe_large hf hg hv y t hn
  have hh := hy.eventually (gt_mem_nhds ha)
  obtain ⟨n, hl, hr⟩ := (hh.and (ht.eventually he)).exists
  exact hl.not_ge hr

theorem peak_orthogonal (hv : Peak f d v) (hd : 0 < d)
    (hu : ‖u‖ = 1) (hi : Ignores f u) : ⟪u, v⟫ = 0 := by
  have h := hv.bound ((-⟪u, v⟫) • u + v)
  rw [hi] at h
  have h1 : 1 ≤ ‖(-⟪u, v⟫) • u + v‖^d :=
    (le_mul_iff_one_le_right (abs_pos.mpr hv.nz)).mp h
  have h2 : (1 : ℝ) ≤ ‖(-⟪u, v⟫) • u + v‖ :=
    le_of_pow_le_pow_left₀ hd.ne' (norm_nonneg _) (by simpa using h1)
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h2 2
  rw [norm_add_sq_real, norm_smul, hu, hv.unit, real_inner_smul_left, mul_one,
    Real.norm_eq_abs, sq_abs] at h3
  nlinarith

end TruthMines.Unlinking
