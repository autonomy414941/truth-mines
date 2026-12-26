module

public import TruthMines.Results.FesenkoCentralZeros.UnitOrder
public import TruthMines.Results.FesenkoCentralZeros.Rank

/-!
# A high order zero with or without the shift by one
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField Complex TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K]

private theorem horizontal_isolated (K : Type) [Field K] [NumberField K] (h : ℕ) :
    ∀ᶠ s in 𝓝[≠] (1 : ℂ), horizontal K h s ≠ 0 := by
  let Z := fun s : ℂ ↦ poleCleared K (s/2)
  have ha : Differentiable ℂ Z :=
    (pole_cleared_spec K).entire.comp (differentiable_id.div_const _)
  have hz : ∀ᶠ s in 𝓝[≠] (1 : ℂ), Z s ≠ 0 := by
    refine (ha.analyticAt 1).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro he
    have h0 : Z = 0 := AnalyticOnNhd.eq_of_eventuallyEq
      (fun x _ ↦ ha.analyticAt x) (fun _ _ ↦ analyticAt_const) he
    apply (pole_cleared_spec K).one_ne_zero
    simpa [Z] using congrFun h0 2
  have ht : Tendsto (fun s : ℂ ↦ s / 2) (𝓝[≠] 1) (𝓝 (1/2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).div_const _
  have hr := (continuous_re.tendsto _).comp ht
  have hp : ∀ᶠ s in 𝓝[≠] (1 : ℂ), 0 < (s/2).re :=
    hr.eventually (eventually_gt_nhds (by norm_num))
  have hn : ((|discr K| : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (abs_ne_zero.mpr (discr_ne_zero K))
  filter_upwards [hz, hp, ht.eventually_ne (by norm_num : (1 : ℂ)/2 ≠ 1)] with s hs hs' hs''
  have hg := Gammaℝ_ne_zero_of_re_pos hs'
  have hc : Gammaℂ (s/2) ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero hg (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl hn)) (pow_ne_zero _ hg)) (pow_ne_zero _ hc))
    (div_ne_zero hs (sub_ne_zero.mpr hs'')))

private theorem vanishing {f g : ℂ → ℂ} {n : ℕ} (hg : AnalyticAt ℂ g 1)
    (he : ∀ᶠ s in 𝓝 (1 : ℂ), f s = (s-1)^n * g s) :
    AnalyticAt ℂ f 1 ∧ ↑n ≤ analyticOrderAt f 1 := by
  have ha : AnalyticAt ℂ (fun s : ℂ ↦ (s-1)^n * g s) 1 :=
    ((analyticAt_id.sub analyticAt_const).pow n).mul hg
  have hf := ha.congr (EventuallyEq.symm he)
  exact ⟨hf, (natCast_le_analyticOrderAt hf).mpr ⟨g, hg, he⟩⟩

theorem horizontal_exact {D : ℕ} (h : ℕ) (ht : TwistFactors K D) :
    ∃ l : ℕ, 4*D*h ≤ l ∧ AnalyticAt ℂ (horizontal K h) 1 ∧
      analyticOrderAt (horizontal K h) 1 = l := by
  obtain ⟨R, ha, he⟩ := horizontal_zeros h ht
  obtain ⟨hh, hb⟩ := vanishing ha he
  have hn : analyticOrderAt (horizontal K h) 1 ≠ ⊤ := by
    intro heq
    obtain ⟨s, hne, hz⟩ := ((horizontal_isolated K h).and
      (eventually_nhdsWithin_of_eventually_nhds (analyticOrderAt_eq_top.mp heq))).exists
    exact hne hz
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp hn
  rw [← hl] at hb
  exact ⟨l, ENat.natCast_le_natCast.mp hb, hh, hl.symm⟩

private theorem clear_poles {H V G : ℂ → ℂ} {l p : ℕ} (hp : p < l)
    (hh : AnalyticAt ℂ H 1) (ho : ↑l ≤ analyticOrderAt H 1)
    (hG : AnalyticAt ℂ G 1)
    (hf : ∀ᶠ s in 𝓝 (1 : ℂ), V s = G s / (s-1)^p) :
    ↑(l-p) ≤ analyticOrderAt (H * V) 1 := by
  obtain ⟨R, hr, he⟩ := (natCast_le_analyticOrderAt hh).mp ho
  refine (vanishing (hr.mul hG) ?_).2
  filter_upwards [he, hf] with s hs hs'
  rw [Pi.mul_apply, hs, hs', smul_eq_mul, Pi.mul_apply]
  by_cases h : s = 1
  · simp [h, zero_pow (show l ≠ 0 by omega), zero_pow (show l-p ≠ 0 by omega)]
  have hb : (s-1)^p ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
  conv_lhs => rw [show l = l-p+p by omega, pow_add]
  rw [← mul_div_assoc, div_eq_iff hb]
  ring

private theorem exact_without_shift {H V G : ℂ → ℂ} {l p : ℕ}
    (hh : AnalyticAt ℂ H 1) (ho : analyticOrderAt H 1 = l)
    (hG : AnalyticAt ℂ G 1) (hn : G 1 ≠ 0)
    (hf : ∀ᶠ s in 𝓝 (1 : ℂ), V s = G s / (s-1)^p) :
    meromorphicOrderAt (H * V) 1 = ↑((l : ℤ) - p) := by
  let z := fun s : ℂ ↦ s-1
  have hz : AnalyticAt ℂ z 1 := analyticAt_id.sub analyticAt_const
  have he : (H * V) =ᶠ[𝓝[≠] (1 : ℂ)] (H * (G / z^p)) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hf] with s hs
    rw [Pi.mul_apply, Pi.mul_apply, hs]
    rfl
  rw [meromorphicOrderAt_congr he,
    meromorphicOrderAt_mul hh.meromorphicAt (hG.meromorphicAt.div (hz.pow p).meromorphicAt),
    meromorphicOrderAt_div hG.meromorphicAt (hz.pow p).meromorphicAt,
    meromorphicOrderAt_pow hz.meromorphicAt, hh.meromorphicOrderAt_eq, hG.meromorphicOrderAt_eq,
    hG.analyticOrderAt_eq_zero.mpr hn, ho, ENat.map_natCast, ENat.map_zero, Nat.cast_zero,
    show meromorphicOrderAt z 1 = 1 from meromorphicOrderAt_id_sub_const, mul_one,
    ← WithTop.coe_natCast, ← WithTop.LinearOrderedAddCommGroup.coe_sub,
    ← WithTop.coe_add, ← add_sub_assoc, add_zero]

theorem first_orders {l h m J : ℕ} {q : Fin J → ℕ} {F : ℂ → ℂ}
    {c A : ℝ} (ha : 0 < A) (hc : 0 < c) (hq : ∀ i, 1 < q i)
    (hf : AnalyticAt ℂ F 1) (hm : analyticOrderAt F 1 = m)
    (hh : AnalyticAt ℂ (horizontal K h) 1) (ho : analyticOrderAt (horizontal K h) 1 = l) :
    let p := 2*(J+m+1)
    MeromorphicAt (horizontal K h * unitCorrected K c A q F) 1 ∧
    meromorphicOrderAt (horizontal K h * unitCorrected K c A q F) 1 = ↑((l : ℤ) - p) ∧
    (p < l → ↑(l-p) ≤ analyticOrderAt (horizontal K h * unitCorrected K c A q F) 1) ∧
    (p < l + 2*NumberField.Units.rank K →
      ↑(l + 2*NumberField.Units.rank K - p) ≤
        analyticOrderAt (horizontal K h * vertical K c A q F) 1) := by
  obtain ⟨G, hg, hn, he⟩ := vertical_poles K ha hc hq hf hm
  intro p
  refine ⟨?_, exact_without_shift hh ho hg hn he, fun hp ↦ clear_poles hp hh ho.ge hg he, ?_⟩
  · have hz : AnalyticAt ℂ (fun s : ℂ ↦ s-1) 1 := analyticAt_id.sub analyticAt_const
    exact hh.meromorphicAt.mul ((hg.meromorphicAt.div (hz.pow p).meromorphicAt).congr
      ((eventually_nhdsWithin_of_eventually_nhds he).mono fun _ h ↦ h.symm))
  intro hp
  let S := fun s : ℂ ↦ meromorphicZeta (poleCleared K) (s-1)
  have e : horizontal K h * vertical K c A q F =
      (horizontal K h * S^2) * unitCorrected K c A q F := by
    ext1 s
    simp only [Pi.mul_apply, Pi.pow_apply, vertical, S]
    ring
  rw [e]
  have hs := shifted_analytic K
  refine clear_poles hp (hh.mul (hs.pow 2)) ?_ hg he
  rw [analyticOrderAt_mul hh (hs.pow 2), ho, analyticOrderAt_pow hs, two_smul, Nat.cast_add,
    two_mul, Nat.cast_add]
  exact add_le_add le_rfl (add_le_add (shifted_order K) (shifted_order K))

end TruthMines.Results.FesenkoCentralZeros
