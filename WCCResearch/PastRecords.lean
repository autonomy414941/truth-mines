module
public import WCCResearch.ClockPacking

/-!
An upper logarithmic allowance yields a base controlled on *all* later
scales. A pointwise budget yields a uniform lower bound on the base radius
even for independently chosen time coordinates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow


/-- A single maximum of the excess gives all the comparisons from this base.
The cutoff `R` need not control increases on other intervals. -/
theorem record_before {F : ℝ → ℝ} {u₀ R η : ℝ} (hR : u₀ ≤ R)
    (hc : ContinuousOn F (Icc u₀ R))
    (ht : ∀ v ≥ R, F v - η * v ≤ F u₀ - η * u₀) :
    ∃ u ∈ Icc u₀ R, ∀ v ≥ u, F v - F u ≤ η * (v - u) := by
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hR) (hc.sub (show ContinuousOn (fun v => η * v) _ by fun_prop))
  refine ⟨u, hu, fun v hv => ?_⟩
  have h : F v - η * v ≤ F u - η * u := by
    rcases le_total v R with h | h
    · exact hm (show v ∈ Icc u₀ R from ⟨hu.1.trans hv, h⟩)
    · exact (ht v h).trans (hm (show u₀ ∈ Icc u₀ R from left_mem_Icc.mpr hR))
  linarith

/-- Logarithmic time is increasing toward the missing end.
The additive constant can be arbitrarily large. -/
theorem late_record {F : ℝ → ℝ} {ε η C u₀ : ℝ} (h : ε < η)
    (hc : ContinuousOn F (Ici u₀)) (hb : ∀ v ≥ u₀, F v ≤ C + ε * v) :
    ∃ u ≥ u₀, ∀ v ≥ u, F v - F u ≤ η * (v - u) := by
  let R := max u₀ ((C - F u₀ + η * u₀) / (η - ε))
  have hr : u₀ ≤ R := le_max_left ..
  have ht : ∀ v ≥ R, F v - η * v ≤ F u₀ - η * u₀ := by
    intro v hv
    have hk := (div_le_iff₀ (sub_pos.mpr h)).mp ((le_max_right ..).trans hv)
    linarith [hb v (hr.trans hv)]
  obtain ⟨u, hu, hu'⟩ := record_before hr (hc.mono Icc_subset_Ici_self) ht
  exact ⟨u, hu.1, hu'⟩

/-- A bounded budget on backward time intervals gives a base of size at
least `a₀ * exp (-M / η)`. There is no uniform modulus of continuity. -/
theorem finite_record {B : ℝ → ℝ} {a₀ η M : ℝ} (ha : 0 < a₀)
    (he : 0 < η) (hc : ContinuousOn B (Ioc 0 a₀))
    (hb : ∀ v ∈ Ioc 0 a₀, B a₀ - B v ≤ M) :
    ∃ a ∈ Icc (a₀ * Real.exp (-(M / η))) a₀,
      ∀ v ∈ Ioc 0 a, B a - B v ≤ η * Real.log (a / v) := by
  have hm : 0 ≤ M := by simpa using hb a₀ ⟨ha, le_rfl⟩
  let ρ := fun u => a₀ * Real.exp (-u)
  have hr : ∀ u ≥ 0, ρ u ∈ Ioc 0 a₀ := by
    intro u hu
    refine ⟨mul_pos ha (Real.exp_pos _), mul_le_of_le_one_right ha.le ?_⟩
    exact Real.exp_le_one_iff.mpr (by linarith)
  let F := fun u => B a₀ - B (ρ u)
  have hF : ContinuousOn F (Icc 0 (M / η)) :=
    continuousOn_const.sub (hc.comp (show ContinuousOn ρ _ by unfold ρ; fun_prop)
      (fun u hu => hr u hu.1))
  have hF0 : F 0 = 0 := by simp [F, ρ]
  have ht : ∀ v ≥ M / η, F v - η * v ≤ F 0 - η * 0 := by
    intro v hv
    have hv' := (div_le_iff₀ he).mp hv
    have hf : F v ≤ M := hb _ (hr v ((div_nonneg hm he.le).trans hv))
    linarith
  obtain ⟨u, hu, hh⟩ := record_before (div_nonneg hm he.le) hF ht
  have hρ : 0 < ρ u := (hr u hu.1).1
  refine ⟨ρ u, ⟨mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hu.2)) ha.le, (hr u hu.1).2⟩, ?_⟩
  intro v hv
  let w := Real.log a₀ - Real.log v
  have hlog : Real.log (ρ u) = Real.log a₀ - u := by
    rw [show ρ u = a₀ * Real.exp (-u) from rfl, Real.log_mul ha.ne'
      (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hw : u ≤ w := by
    have := Real.log_le_log hv.1 hv.2
    unfold w
    linarith
  have hrw : ρ w = v := by
    apply Real.log_injOn_pos (hr w (hu.1.trans hw)).1 hv.1
    rw [show ρ w = a₀ * Real.exp (-w) from rfl, Real.log_mul ha.ne'
      (Real.exp_pos _).ne', Real.log_exp]
    unfold w
    ring
  have h₁ := hh w hw
  unfold F at h₁
  rw [hrw] at h₁
  rw [Real.log_div hρ.ne' hv.1.ne', hlog]
  unfold w at h₁
  linarith


end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
