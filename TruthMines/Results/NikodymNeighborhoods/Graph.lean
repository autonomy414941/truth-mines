module

public import TruthMines.Results.NikodymNeighborhoods.Basic

/-!
# A positive area family with a compact graph

Outside the full punctured union no two base points of different
heights can lie on the same chosen line. Keep this separation after
passing to a compact piece of the joint graph of points and lines.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

variable {z : Plane → ℝ} {p q : Plane}

lemma same_line (hp : p ∈ square) (hq : q ∈ square) (h : param z p = param z q)
    (hlt : p.2 < q.2) : q ∈ punctured z := by
  refine ⟨p,hp,q.2-p.2,⟨by linarith, by linarith [hp.2.1,hq.2.2]⟩,?_⟩
  apply Prod.ext
  · rw [← eval_param, h, add_sub_cancel]
    simp [param,eval]
  simp [ray]

lemma same_height (hp : p ∈ square) (hq : q ∈ square)
    (hp' : p ∉ punctured z) (hq' : q ∉ punctured z)
    (h : param z p = param z q) : p.2 = q.2 :=
  le_antisymm (le_of_not_gt fun hlt => hp' (same_line hq hp h.symm hlt))
    (le_of_not_gt fun hlt => hq' (same_line hp hq h hlt))

/-- A Borel representative, restricted to base points at which it gives
the original line and at which incidence from below is impossible. -/
lemma good_points (hz : IsNikodym z) :
    ∃ (v : Plane → ℝ) (S : Set Plane), Measurable v ∧ MeasurableSet S ∧
      (volume.restrict square) S = 1 ∧ ∀ p ∈ S, p ∈ square ∧ p ∉ punctured z ∧ z p = v p := by
  let μ : Measure Plane := volume.restrict square
  let v := hz.measurable.mk z
  let bad := punctured z ∪ {p | ¬ z p = v p}
  have hb : μ bad = 0 := by
    refine measure_union_null (measure_mono_null (subset_refl _) ?_) (ae_iff.mp
      hz.measurable.ae_eq_mk)
    exact le_antisymm ((Measure.restrict_le_self _).trans hz.null.le) bot_le
  let S := square \ toMeasurable μ bad
  refine ⟨v,S,hz.measurable.measurable_mk,
    square_compact.measurableSet.diff (measurableSet_toMeasurable _ _),?_,?_⟩
  · have hm : ∀ᵐ p ∂μ, p ∉ toMeasurable μ bad := by
      rw [ae_iff]
      simpa using (measure_toMeasurable (μ := μ) bad).trans hb
    have H : S =ᵐ[μ] univ := by
      filter_upwards [ae_restrict_mem (μ := volume) square_compact.measurableSet,hm] with p hp h
      exact propext (iff_of_true ⟨hp,h⟩ (mem_univ _))
    exact (measure_congr H).trans ((Measure.restrict_apply_univ _).trans square_volume)
  intro p hp
  have h : p ∉ bad := fun h => hp.2 (subset_toMeasurable μ bad h)
  exact ⟨hp.1,fun hn => h (Or.inl hn), by_contra fun he => h (Or.inr he)⟩

abbrev Flag := Plane × Plane

def flag (v : Plane → ℝ) (p : Plane) : Flag := (p,param v p)

lemma param_measurable (hz : Measurable z) : Measurable (param z) := by
  unfold param
  fun_prop

lemma flag_measurable (hz : Measurable z) : Measurable (flag z) :=
  measurable_id.prodMk (param_measurable hz)

theorem compact_graph (hz : IsNikodym z) :
    ∃ (v : Plane → ℝ) (K : Set Flag), Measurable v ∧ IsCompact K ∧
    0 < volume (flag v ⁻¹' K) ∧
    ∀ a ∈ K, a.1 ∈ square ∧ a.1 ∉ punctured z ∧ z a.1 = v a.1 ∧ a.2 = param z a.1 := by
  obtain ⟨v,S,hv,hS,hvol,hs⟩ := good_points hz
  let A := {a : Flag | a.1 ∈ S ∧ a.2 = param v a.1}
  have ha : MeasurableSet A := (hS.preimage measurable_fst).inter
    (measurableSet_eq_fun measurable_snd ((param_measurable hv).comp measurable_fst))
  let μ := volume.restrict square
  let ρ := μ.map (flag v)
  have hρ : ρ A = 1 := by
    unfold ρ
    rw [Measure.map_apply (flag_measurable hv) ha]
    rw [show flag v ⁻¹' A = S by ext p; simp [flag,A]]
    exact hvol
  have : IsFiniteMeasure ρ := ⟨by
    unfold ρ
    rw [Measure.map_apply (flag_measurable hv) MeasurableSet.univ, preimage_univ]
    simp [μ, square_volume]⟩
  obtain ⟨K,hKA,hK,hρK⟩ := ha.exists_lt_isCompact_of_ne_top
    (μ := ρ) (by simp [hρ]) (show 0 < ρ A by simp [hρ])
  refine ⟨v,K,hv,hK,?_,?_⟩
  · unfold ρ at hρK
    rw [Measure.map_apply (flag_measurable hv) hK.measurableSet] at hρK
    exact hρK.trans_le (Measure.restrict_le_self _)
  intro a ha'
  obtain ⟨haS,haL⟩ := hKA ha'
  obtain ⟨h1,h2,h3⟩ := hs _ haS
  exact ⟨h1,h2,h3,haL.trans (by simp [param,h3])⟩

end TruthMines.Results.NikodymNeighborhoods
