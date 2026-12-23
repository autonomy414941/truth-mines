import TruthMines.InhomogeneousLandauCoulomb.LowerBarrier

/-!
# Positivity up to the blow-up time

`IsClassicalSolutionOn.exists_pos_lower_bound`: if the time integral of `sup a[f]` is finite up to
`T`, then `f` stays locally uniformly positive up to `T`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

lemma IsClassicalSolutionOn.mono {I J : Set ℝ} {f : ℝ → V → V → ℝ}
    (hf : IsClassicalSolutionOn J f) (h : I ⊆ J) : IsClassicalSolutionOn I f where
  nonneg t ht := hf.nonneg t (h ht)
  cont := hf.cont.mono (prod_mono h Subset.rfl)
  diff_t t ht := hf.diff_t t (interior_mono h ht)
  diff_x t ht := hf.diff_x t (interior_mono h ht)
  diff_v t ht := hf.diff_v t (interior_mono h ht)
  integrable t ht := hf.integrable t (interior_mono h ht)
  eqn t ht := hf.eqn t (interior_mono h ht)

/-- **Positivity up to the blow-up time.** Let `f` be a classical solution on `[t₀, T)`, positive at
time `t₀`. If `a[f] ≤ Λ(t)` and the primitive `L` of `Λ` increases by at most `J` on `[t₀, T)`,
then `f` is bounded below by a positive constant on bounded sets, uniformly up to time `T`. -/
theorem IsClassicalSolutionOn.exists_pos_lower_bound {f : ℝ → V → V → ℝ} {t₀ T : ℝ} (h : t₀ < T)
    (hf : IsClassicalSolutionOn (Ico t₀ T) f) (hpos : ∀ x v, 0 < f t₀ x v) {Λ L : ℝ → ℝ}
    (hL : ∀ t ∈ Ioo t₀ T, HasDerivAt L (Λ t) t) (hLc : ContinuousOn L (Ico t₀ T)) {J : ℝ}
    (hJ : ∀ t ∈ Ico t₀ T, L t - L t₀ ≤ J)
    (hΛ : ∀ t ∈ Ioo t₀ T, ∀ x v, potential (f t x) v ≤ Λ t) (X W : ℝ) :
    ∃ c > 0, ∀ t ∈ Ico t₀ T, ∀ x v, ‖x‖ ≤ X → ‖v‖ ≤ W → c ≤ f t x v := by
  have hJ0 : 0 ≤ J := by simpa using hJ t₀ ⟨le_rfl, h⟩
  have hT : 0 < T - t₀ := sub_pos.mpr h
  set R : ℝ := 4 * (|W| + J + 1) with hRdef
  have hR4 : 4 ≤ R := by have := abs_nonneg W; linarith
  have hR : 0 < R := by linarith
  set r : ℝ := 4 * |X| + 16 * R * (T - t₀) + 1 with hrdef
  have hr1 : 0 < 16 * R * (T - t₀) := by positivity
  have hr : 0 < r := by positivity
  let K : Set (V × V) := Metric.closedBall 0 r ×ˢ Metric.closedBall 0 R
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKne : K.Nonempty := ⟨(0, 0), by simp [K, hr.le, hR.le]⟩
  have hc0 : ContinuousOn (fun p : V × V => f t₀ p.1 p.2) K := by
    have : ContinuousOn (fun p : V × V => ((t₀, p.1, p.2) : ℝ × V × V)) K := by fun_prop
    exact hf.cont.comp this fun p _ => ⟨⟨le_rfl, h⟩, mem_univ _⟩
  obtain ⟨p, _, hpmin⟩ := hK.exists_isMinOn hKne hc0
  have hε := hpos p.1 p.2
  refine ⟨f t₀ p.1 p.2 / 2, by positivity, fun t ht x v hx hv => ?_⟩
  have hXr : |X| ≤ r / 4 := by linarith
  have hWR : |W| ≤ R / 4 := by linarith
  have hx4 : ‖x‖ ≤ r / 4 := hx.trans ((le_abs_self X).trans hXr)
  have hv4 : ‖v‖ ≤ R / 4 := hv.trans ((le_abs_self W).trans hWR)
  have hsub : Icc t₀ t ⊆ Ico t₀ T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hsubo : Ioc t₀ t ⊆ Ioo t₀ T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have key := hf.lower_barrier (x₀ := 0) ht.1 hsub (by rw [interior_Ico]; exact hsubo) hr hR hε
    (fun s hs => hL s (hsubo hs)) (hLc.mono hsub) (fun s hs y _ w _ => hΛ s (hsubo hs) y w)
    (fun y hy w hw => hpmin (show (y, w) ∈ K from ⟨hy, hw⟩))
    (x := x) (v := v) (by simpa using hx4.trans (by linarith))
    (by simpa using hv4.trans (by linarith))
  refine le_trans ?_ key
  have hsq : ∀ (a : V) (ρ : ℝ), 0 < ρ → ‖a‖ ≤ ρ / 4 → ‖a‖ ^ 2 / ρ ^ 2 ≤ 1 / 16 := by
    intro a ρ hρ ha
    rw [div_le_iff₀ (by positivity)]
    calc ‖a‖ ^ 2 ≤ (ρ / 4) ^ 2 := by gcongr
      _ = 1 / 16 * ρ ^ 2 := by ring
  have h1 : ‖v‖ ^ 2 / R ^ 2 ≤ 1 / 16 := hsq v R hR hv4
  have h2 : ‖x - 0‖ ^ 2 / r ^ 2 ≤ 1 / 16 := by rw [sub_zero]; exact hsq x r hr hx4
  have h3 : 2 / R ^ 2 * (L t - L t₀) ≤ 1 / 8 := by
    have h4 : J ≤ R / 4 := by have := abs_nonneg W; linarith
    calc 2 / R ^ 2 * (L t - L t₀) ≤ 2 / R ^ 2 * (R / 4) := by
          gcongr
          exact (hJ t ht).trans h4
      _ = 1 / (2 * R) := by field_simp; norm_num
      _ ≤ 1 / 8 := by gcongr; linarith
  have h5 : 2 * R / r * (t - t₀) ≤ 1 / 8 := by
    have h6 : 2 * R * (t - t₀) ≤ 2 * R * (T - t₀) := by
      have := ht.2
      gcongr
    have h7 := abs_nonneg X
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    linarith
  rw [div_eq_mul_one_div (f t₀ p.1 p.2) 2]
  gcongr
  linarith

end TruthMines.LandauCoulomb
