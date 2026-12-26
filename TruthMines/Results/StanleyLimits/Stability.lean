module

public import TruthMines.Results.StanleyLimits.Dilate
public import TruthMines.Results.AnalyticSpread.Perturbation
import Mathlib.Tactic.Linarith

/-!
# Left stability of the lattice family

Below any fixed positive scale, every minimal lattice point lies in
one fixed finite box. Closedness of the Newton polyhedron then gives
a common left neighborhood with no change of the lattice family.
-/

@[expose] public section

namespace TruthMines.Results.StanleyLimits

open TruthMines.Results.AnalyticSpread Filter Topology

variable {W : Type} {a r : ℝ} {G : Finset (W → ℕ)}

private theorem stable_point (ha : 0 < a) (x : W → ℕ) :
    ∀ᶠ r in 𝓝 a, x ∈ lattice G r → x ∈ lattice G a := by
  by_cases hx : x ∈ lattice G a
  · exact Eventually.of_forall fun _ _ => hx
  have hc : ContinuousAt (fun r : ℝ => r⁻¹ • point x) a := by
    have hi : ContinuousAt (fun r : ℝ => r⁻¹) a := continuousAt_id.inv₀ ha.ne'
    have hp : ContinuousAt (fun _ : ℝ => point x) a := continuousAt_const
    exact hi.smul hp
  have hn : ∀ᶠ r in 𝓝 a, r⁻¹ • point x ∈ (newton G)ᶜ :=
    hc.tendsto.eventually ((newton_closed G).isOpen_compl.eventually_mem hx)
  exact hn.mono fun _ hr h => False.elim (hr h)

variable [Fintype W]

private theorem clip_mem {x : W → ℕ} (hr : 0 < r) (hra : r ≤ a) (hx : x ∈ lattice G r)
    {B : ℕ} (hb : (cap G : ℝ) * a ≤ B) :
    (fun i => min (x i) B) ∈ lattice G r := by
  obtain ⟨u,hu,hl⟩ := hx
  refine ⟨u, hu, fun i => ?_⟩
  have h := hl i
  change u i ≤ r⁻¹ * (x i : ℝ) at h
  change u i ≤ r⁻¹ * (min (x i) B : ℕ)
  rw [inv_mul_eq_div, le_div_iff₀ hr, Nat.cast_min]
  rw [inv_mul_eq_div, le_div_iff₀ hr] at h
  exact le_min h ((mul_le_mul ((hull_box G hu).2 i) hra hr.le (Nat.cast_nonneg _)).trans hb)

theorem stable_left (G : Finset (W → ℕ)) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ ∀ r, b < r → r ≤ a → lattice G r = lattice G a := by
  obtain ⟨B,hb⟩ := exists_nat_gt ((cap G : ℝ) * a)
  have he : ∀ᶠ r in 𝓝 a, ∀ x ∈ {x : W → ℕ | ∀ i, x i ≤ B},
      x ∈ lattice G r → x ∈ lattice G a :=
    (eventually_all_finite (finite_box B)).mpr fun x _ => stable_point ha x
  obtain ⟨ε,hε,he'⟩ := Metric.eventually_nhds_iff.mp he
  let b := max (a/2) (a-ε/2)
  have hb' : 0 < b := lt_max_of_lt_left (half_pos ha)
  refine ⟨b,hb', max_lt (by linarith) (by linarith), fun r hbr hra => ?_⟩
  have hr : 0 < r := hb'.trans hbr
  have hdist : dist r a < ε := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hra)]
    have := (max_lt_iff.mp hbr).2
    linarith
  ext x
  constructor
  · intro hx
    have hv := he' hdist _ (fun i => min_le_right _ _) (clip_mem hr hra hx hb.le)
    exact lattice_up G ha _ hv _ (fun i => min_le_left _ _)
  intro hx
  exact above hx (smul_le_smul_of_nonneg_right (inv_anti₀ hr hra)
    (show 0 ≤ point x from fun i => Nat.cast_nonneg _))

end TruthMines.Results.StanleyLimits
