/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Annihilator

/-!
# Simultaneous support and translation level for local vector tests

Each compactly supported locally constant function is adapted to
a lattice and its annihilator. No uniform level across tests is needed.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Topology Filter

variable {f : V → ℂ} {b : Kˣ}

public structure Adapted (b : Kˣ) (f : V → ℂ) : Prop where
  support : ∀ x, f x ≠ 0 → x ∈ lattice b⁻¹
  invariant : ∀ x, ∀ u ∈ lattice b, f (x+u) = f x

public lemma Adapted.local_const (h : Adapted b f) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht := (continuous_id.sub (continuous_const (y := x))).tendsto x
  simp only [Pi.sub_apply,id_eq,sub_self] at ht
  filter_upwards [ht ((lattice_open b).mem_nhds (zero_mem_lattice b))] with y hy
  simpa using h.invariant x (y-x) hy

public lemma Adapted.compact (h : Adapted b f) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (lattice_compact _) (fun x => h.support x)

private lemma uniform_level (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∀ᶠ u in 𝓝 (0 : V), ∀ x, f (x+u) = f x := by
  have ho : IsOpen {p : V × V | f (p.1 + p.2) = f p.1} := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    filter_upwards [(continuous_add.tendsto p).eventually (hf.eventually_eq _),
      (continuous_fst.tendsto p).eventually (hf.eventually_eq _)] with q hq hq'
    exact hq.trans ((show f (p.1 + p.2) = f p.1 from hp).trans hq'.symm)
  have hs : tsupport f ×ˢ {(0 : V)} ⊆ {p : V × V | f (p.1 + p.2) = f p.1} := by
    rintro ⟨x,y⟩ ⟨_,rfl⟩
    simp
  obtain ⟨S,T,_,hT,hS,h₀,h⟩ := generalized_tube_lemma hc isCompact_singleton ho hs
  have he : ∀ᶠ u in 𝓝 (0 : V), ∀ x, f x ≠ 0 → f (x+u) = f x := by
    filter_upwards [hT.mem_nhds (h₀ rfl)] with u hu
    exact fun x hx => h (show (x,u) ∈ S ×ˢ T from ⟨hS (subset_closure hx),hu⟩)
  have hi := continuous_neg.tendsto (0 : V)
  rw [neg_zero] at hi
  filter_upwards [he,hi.eventually he] with u hu hn
  intro x
  by_cases h₁ : f x = 0
  · by_cases h₂ : f (x+u) = 0
    · exact h₂.trans h₁.symm
    · simpa using (hn _ h₂).symm
  · exact hu x h₁

public lemma level_of_test (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ b : Kˣ, ‖b.val‖ ≤ 1 ∧ Adapted b f := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (uniform_level hf hc)
  obtain ⟨r,hr⟩ := (show IsCompact (tsupport f) from hc).isBounded.subset_closedBall 0
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let π := uniformizer19 ground
  have hp : ‖π.val‖ < 1 := by
    change ‖(19 : K)‖ < 1
    simpa using TruthMines.Core.NumberTheory.Arith.Local.norm_p_lt_one 19 K
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).eventually
    (gt_mem_nhds (lt_min hε (inv_pos.mpr hR)))).exists
  let a := π.val ^ n
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (pow_ne_zero _ π.ne_zero)
  have hb : ‖a‖ < min ε R⁻¹ := by rw [show a = π.val ^ n from rfl,norm_pow]; exact hn

  let b := Units.mk0 a (norm_pos_iff.mp ha)
  have hb₀ : ‖b.val‖ ≤ 1 := (lt_min_iff.mp hb).2.le.trans (inv_le_one_of_one_le₀ (le_max_right _ _))
  refine ⟨b,hb₀,?_,?_⟩
  · intro x hx
    have hl : ‖x‖ < ‖b⁻¹.val‖ := by
      have hi := hr (show x ∈ tsupport f from subset_closure hx)
      rw [Metric.mem_closedBall,dist_zero_right] at hi
      rw [Units.val_inv_eq_inv_val,norm_inv]
      exact (hi.trans (le_max_left r 1)).trans_lt
        ((lt_inv_comm₀ hR ha).mpr (lt_min_iff.mp hb).2)
    simp only [Prod.norm_def,max_lt_iff] at hl
    exact mem_lattice.mpr ⟨⟨hl.1.1.le,hl.1.2.le⟩,hl.2⟩
  · intro x u hu
    have hu' := mem_lattice.mp hu
    have hn : ‖u‖ ≤ ‖b.val‖ := by
      simp only [Prod.norm_def,max_le_iff]
      exact ⟨hu'.1,hu'.2.1.le,hu'.2.2.le⟩
    exact h (show u ∈ Metric.ball (0 : V) ε from
      Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hn.trans_lt (lt_min_iff.mp hb).1)) x

end TruthMines.Results.TripleProductFiberObstruction.Chart
