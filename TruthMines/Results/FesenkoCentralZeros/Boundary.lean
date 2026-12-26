module

public import TruthMines.Results.FesenkoCentralZeros.Moments
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Dividing the integrated boundary by the horizontal contribution
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open MeasureTheory ProbabilityTheory
open WithTop.LinearOrderedAddCommGroup

variable {A H I V : ℂ → ℂ} {l m : ℕ} {μ : Measure ℝ}

private theorem division_threshold (ha : AnalyticAt ℂ A 1)
    (hh : AnalyticAt ℂ H 1) (ho : analyticOrderAt H 1 = l) (m : ℕ) :
    ↑((m : ℤ) - l) ≤ meromorphicOrderAt (A / H) 1 ↔ ↑m ≤ analyticOrderAt A 1 := by
  rw [meromorphicOrderAt_div ha.meromorphicAt hh.meromorphicAt, ha.meromorphicOrderAt_eq,
    hh.meromorphicOrderAt_eq, ho, ENat.map_natCast]
  rcases eq_or_ne (analyticOrderAt A 1) ⊤ with h|h
  · simp [h]
  obtain ⟨n, he⟩ := ENat.ne_top_iff_exists.mp h
  rw [← he, ENat.map_natCast, ← WithTop.LinearOrderedAddCommGroup.coe_sub,
    WithTop.coe_le_coe, ENat.natCast_le_natCast]
  omega

private theorem cancel_horizontal (hh : AnalyticAt ℂ H 1) (ho : analyticOrderAt H 1 = l) :
    ∀ᶠ s in 𝓝[≠] (1 : ℂ), H s ≠ 0 := by
  refine hh.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he ↦ ?_
  exact ENat.natCast_ne_top l (ho.symm.trans (analyticOrderAt_eq_top.mpr he))

theorem vertical_threshold (hh : AnalyticAt ℂ H 1) (ho : analyticOrderAt H 1 = l)
    (hm : 0 < m) (hi : ↑m ≤ analyticOrderAt (H * V) 1) :
    ↑((m : ℤ) - l) ≤ meromorphicOrderAt V 1 := by
  have hp : (0 : ℕ∞) < ↑m := by exact_mod_cast hm
  have ha := (analyticOrderAt_ne_zero.mp (hp.trans_le hi).ne').1
  have he : (H * V / H) =ᶠ[𝓝[≠] (1 : ℂ)] V := by
    filter_upwards [cancel_horizontal hh ho] with s hs
    rw [Pi.div_apply, Pi.mul_apply, mul_div_cancel_left₀ _ hs]
  rw [← meromorphicOrderAt_congr he]
  exact (division_threshold ha hh ho m).mpr hi

private theorem tail_analytic (hv : (0 : ℝ) ∈ interior (integrableExpSet id μ)) :
    AnalyticAt ℂ (tail μ) 1 := by
  have hh : AnalyticAt ℂ (complexMGF id μ) (1-1) :=
    analyticAt_complexMGF (by simpa)
  exact hh.comp (f := fun s ↦ s-1) (analyticAt_id.sub analyticAt_const)

private theorem rank_cost [NullSingletonClass μ] {B : ℂ → ℂ}
    (hn : μ ≠ 0) (hv : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hb : AnalyticAt ℂ B 1) (h : ↑m ≤ analyticOrderAt (B - tail μ) 1)
    (k : ℕ) (hk : 2*k ≤ m+1) : (jets k B).rank = k := by
  have ht := tail_analytic hv
  have he : jets k B = jets k (tail μ) := by
    ext i j
    have hj := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hb.sub ht)).mp h
      (i.val + j.val) (by omega)
    rw [iteratedDeriv_sub hb.contDiffAt ht.contDiffAt] at hj
    exact sub_eq_zero.mp hj
  rw [he]
  exact full_moment_rank hv hn k

theorem boundary_pole [IsFiniteMeasure μ] (hn : μ ≠ 0)
    (hv : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hh : AnalyticAt ℂ H 1) (ho : analyticOrderAt H 1 = l)
    (hi : 0 < analyticOrderAt I 1) :
    AnalyticAt ℂ (I - tail μ) 1 ∧ ((I - tail μ) 1).re < 0 ∧
      meromorphicOrderAt ((I - tail μ) / H) 1 = ↑(-(l : ℤ)) := by
  have hμ : NeZero μ := ⟨hn⟩
  obtain ⟨ha, hz⟩ := analyticOrderAt_ne_zero.mp hi.ne'
  have hneg : ((I - tail μ) 1).re < 0 := by
    simp [hz, tail, complexMGF, measureReal_univ_pos]
  have hω := ha.sub (tail_analytic hv)
  have hne : (I - tail μ) 1 ≠ 0 := by
    intro he
    simp [he] at hneg
  refine ⟨hω, hneg, ?_⟩
  rw [meromorphicOrderAt_div hω.meromorphicAt hh.meromorphicAt,
    hω.meromorphicOrderAt_eq, hh.meromorphicOrderAt_eq, ho, ENat.map_natCast,
    hω.analyticOrderAt_eq_zero.mpr hne, ENat.map_zero, Nat.cast_zero,
    ← WithTop.LinearOrderedAddCommGroup.coe_sub, zero_sub]

theorem match_cost [NullSingletonClass μ] (hn : μ ≠ 0)
    (hv : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hh : AnalyticAt ℂ H 1) (ho : analyticOrderAt H 1 = l)
    (hm : 0 < m) (hi : ↑m ≤ analyticOrderAt (H * V) 1)
    {B : ℂ → ℂ} (hb : AnalyticAt ℂ B 1) :
    let ω := H * V - tail μ
    (meromorphicOrderAt V 1 ≤ meromorphicOrderAt ((ω + B) / H) 1 →
      (jets ((m+1)/2) B).rank = (m+1)/2) ∧
    (0 ≤ meromorphicOrderAt ((ω + B) / H - V) 1 →
      (jets ((l+1)/2) B).rank = (l+1)/2) := by
  have ha := (analyticOrderAt_ne_zero.mp ((show (0 : ℕ∞) < ↑m by
    exact_mod_cast hm).trans_le hi).ne').1
  have ht := tail_analytic hv
  intro ω
  constructor
  · intro h
    have hω := (ha.sub ht).add hb
    have he := (division_threshold hω hh ho _).mp ((vertical_threshold hh ho hm hi).trans h)
    have hsub := (le_min he hi).trans le_analyticOrderAt_sub
    rw [show H * V - tail μ + B - H * V = B - tail μ by abel] at hsub
    exact rank_cost hn hv hb hsub _ (by omega)
  · intro h
    have he : ((ω + B) / H - V) =ᶠ[𝓝[≠] (1 : ℂ)] ((B - tail μ) / H) := by
      filter_upwards [cancel_horizontal hh ho] with s hs
      simp only [ω, Pi.sub_apply, Pi.div_apply, Pi.add_apply, Pi.mul_apply]
      field_simp
      ring
    rw [meromorphicOrderAt_congr he] at h
    have h₀ := (division_threshold (hb.sub ht) hh ho l).mp (by simpa)
    exact rank_cost hn hv hb h₀ _ (by omega)

end TruthMines.Results.FesenkoCentralZeros
