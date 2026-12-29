module

public import TruthMines.Results.OpenErnstMap.Normal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

/-! # A single continuous disk with a winding estimate

The transverse displacement on the second disk is ε |z|^k. A quadratic
error in the displacement can contribute at the full leading order.
-/

def Growth (f : ℂ → ℂ) : Prop :=
  ∃ (m n : ℕ) (b : ℂ), 0 < n ∧ b ≠ 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),
    ‖f z - ‖z‖ ^ m • (b * z^n)‖ ≤ ‖b‖ / 2 * ‖z‖ ^ (m+n)

def SmallGraph (u : ℂ → ℝ) : Prop :=
  Continuous u ∧ u 0 = 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), ‖u z‖ ≤ ‖z‖

variable {a b : ℂ} {k : ℕ}

lemma radial_graph (hk : 0 < k) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    SmallGraph (fun z => ε * ‖z‖^k) := by
  refine ⟨by fun_prop, by simp [hk.ne'], ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  rw [Real.norm_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_left (by positivity : 0 ≤ ‖z‖^k) he').trans
  simpa using pow_le_pow_of_le_one (norm_nonneg z) hz.le (show 1 ≤ k from hk)

lemma transverse_estimate {C ε : ℝ} {z f F V : ℂ} (he : 0 < ε)
    (hc : C * ε ≤ ‖b‖ / 8)
    (hd : ‖f - F - (ε * ‖z‖^k) • V‖ ≤ C * (ε * ‖z‖^k)^2)
    (hf : ‖F‖ ≤ ε * (‖b‖ / 8) * ‖z‖^(2*k))
    (hv : ‖V - b * z^k‖ ≤ ‖b‖ / 8 * ‖z‖^k) :
    ‖f - ‖z‖^k • ((ε • b) * z^k)‖ ≤ ‖ε • b‖ / 2 * ‖z‖^(k+k) := by
  let t := ε * ‖z‖^k
  have ht : 0 ≤ t := by unfold t; positivity
  have hx : f - ‖z‖^k • ((ε • b) * z^k) =
      (f - F - t • V) + F + t • (V - b * z^k) := by
    simp only [t,Complex.real_smul,Complex.ofReal_mul]
    ring
  rw [hx,norm_smul,Real.norm_of_nonneg he.le]
  have hg : ‖t • (V - b * z^k)‖ ≤ t * (‖b‖ / 8 * ‖z‖^k) := by
    rw [norm_smul,Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hv ht
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add hd hf)) hg).trans
  have hh := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ε * (‖z‖^k)^2)
  unfold t
  rw [two_mul,pow_add]
  linarith only [hh, show 0 ≤ ε * ‖b‖ * (‖z‖ ^ k)^2 by positivity]

lemma choose_shift {C : ℝ} (hc : 0 ≤ C) (hb : b ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ C * ε ≤ ‖b‖ / 8 := by
  let ε := min 1 (‖b‖ / 8 / (C+1))
  have hp : 0 < ε := by unfold ε; positivity
  have hh := (le_div_iff₀ (by linarith : 0 < C+1)).mp
    (show ε ≤ ‖b‖ / 8 / (C+1) from min_le_right _ _)
  exact ⟨ε,hp,min_le_left _ _,by linarith⟩

lemma graph_of_alternatives {F V : Plane → ℂ} {G : ℂ → ℝ → ℂ} {C : ℝ}
    (ha : 0 < a.im) (h : EitherDisk a F V) (hC : 0 ≤ C)
    (h0 : ∀ z, G z 0 = F (inverse a z))
    (hd : ∀ u, SmallGraph u → ∀ᶠ z in 𝓝 (0:ℂ),
      ‖G z (u z) - F (inverse a z) - (u z) • V (inverse a z)‖ ≤ C * (u z)^2) :
    ∃ u, SmallGraph u ∧ Growth (fun z => G z (u z)) := by
  rcases h with ⟨n,hn,b,hb,hh⟩ | ⟨m,hm,hf,b,hb,hh⟩
  · refine ⟨fun _ => 0, ⟨continuous_const,rfl,?_⟩,0,n,b,hn,hb,?_⟩
    · exact Eventually.of_forall fun z => by simp
    filter_upwards [scaled_small hh a (show 0 < ‖b‖ / 2 by positivity)] with z hz
    simpa only [h0,zero_add,pow_zero,one_smul,right_inv ha] using hz
  obtain ⟨ε,he,he',hc⟩ := choose_shift hC hb
  have hs := radial_graph hm he he'
  have hδ : 0 < ‖b‖ / 8 := by positivity
  refine ⟨_,hs,m,m,ε • b,hm,smul_ne_zero he.ne' hb,?_⟩
  filter_upwards [hd _ hs,scaled_small hf a (mul_pos he hδ),scaled_small hh a hδ]
    with z hz hf' hv
  exact transverse_estimate he hc hz hf' (by simpa only [right_inv ha] using hv)

end TruthMines.Results.OpenErnstMap
end
