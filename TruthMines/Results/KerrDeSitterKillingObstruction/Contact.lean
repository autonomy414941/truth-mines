module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Factors
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A C² function supported from below on a set cannot be strictly
conditionally pseudoconvex along a null geodesic jet retained by the set. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

private theorem minimum_rate {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (m : IsLocalMin f 0) : 0 ≤ deriv (deriv f) 0 := by
  by_contra! ha
  have hd : DifferentiableAt ℝ (deriv f) 0 := by
    by_contra h
    exact ha.ne (deriv_zero_of_not_differentiableAt h)
  have neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv f t < 0 := by
    filter_upwards [self_mem_nhdsWithin, hd.hasDerivAt.tendsto_slope_zero_right.eventually
      (gt_mem_nhds ha)] with t ht h
    simp only [zero_add,m.deriv_eq_zero,sub_zero,smul_eq_mul] at h
    exact neg_of_mul_neg_right h (inv_nonneg.mpr (le_of_lt ht))
  obtain ⟨r,hr,ps⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp neg
  have smooth := hf.eventually (by decide)
  obtain ⟨l,u,h0,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (smooth.and (show ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t from m))
  obtain ⟨d,dp,du⟩ := exists_between (lt_min (show 0 < r from hr) h0.2)
  have int : Icc 0 d ⊆ Ioo l u :=
    fun _ h => ⟨h0.1.trans_le h.1,h.2.trans_lt (lt_min_iff.mp du).2⟩
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope f dp
    (fun _ h => (sub (int h)).1.continuousAt.continuousWithinAt)
    (fun _ h => ((sub (int (Ioo_subset_Icc_self h))).1.differentiableAt (by decide)).differentiableWithinAt)
  have a : deriv f t < 0 := ps ⟨ht.1,ht.2.trans (lt_min_iff.mp du).1⟩
  have b : f 0 ≤ f d := (sub (int (right_mem_Icc.mpr dp.le))).2
  rw [e] at a
  exact a.not_ge (div_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr dp.le))

@[simp] theorem jet_zero (b : Parameters) (p v : V) : jet b p v 0 = p := by simp [jet]

theorem jet_tendsto (b : Parameters) (p v : V) : Tendsto (jet b p v) (𝓝 0) (𝓝 p) := by
  have c : Continuous (jet b p v) := by unfold jet; fun_prop
  simpa only [jet_zero] using c.tendsto 0

theorem no_support {b : Parameters} {ω : ℝ} {C : Set V} {p v : V} (hv : v ≠ 0)
    (hn : pair (b.metric p) v v = 0) (ho : pair (b.metric p) (stationary ω) v = 0)
    (stays : ∀ᶠ t in 𝓝 0, jet b p v t ∈ C) :
    ¬HasSupport b ω C p := by
  rintro ⟨f,df,z,_,above,strict⟩
  have m : IsLocalMin (f ∘ jet b p v) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), (f ∘ jet b p v) 0 ≤ (f ∘ jet b p v) t
    filter_upwards [stays,(jet_tendsto b p v).eventually above] with t ht h
    simpa only [Function.comp_apply,jet_zero,z] using h ht
  have d : ContDiffAt ℝ 2 (f ∘ jet b p v) 0 := by
    apply ContDiffAt.comp
    · rwa [jet_zero]
    · unfold jet; fun_prop
  exact (minimum_rate d m).not_gt (strict v hv hn ho m.deriv_eq_zero)

end TruthMines.Results.KerrDeSitterKillingObstruction
