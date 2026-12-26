module

public import TruthMines.Results.LacunarySeries.Tail
public import TruthMines.Results.LacunarySeries.Expansion

/-!
# Windows of logarithmic width

At depth `k` keep exponents whose ratio to the moving scale is between
roughly `exp (-k)` and `exp k`. Shift both boundaries off the limit set.
The windows eventually cover every positive limit and contain only
linearly many labels. Their sums complete the prefix exactly.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open Filter Real
open scoped Classical Topology

namespace Gaps

variable {E : Set ℝ} {ρ : ℝ}

theorem choose_boundary (g : Gaps E ρ) (k : ℝ) :
    ∃ x : ℝ, exp k ≤ x ∧ x ≤ ρ * exp k ∧ x ∉ E := by
  have h := lt_mul_of_one_lt_left (exp_pos k) g.gt
  by_cases hx : exp k ∈ E
  · obtain ⟨x, hl, hu⟩ := exists_between h
    exact ⟨x, hl.le, hu.le, fun he => hu.not_ge (g.step _ hx _ he hl)⟩
  · exact ⟨exp k, le_rfl, h.le, hx⟩

def boundary (g : Gaps E ρ) (k : ℝ) := (g.choose_boundary k).choose

theorem lower (g : Gaps E ρ) (k : ℝ) : exp k ≤ g.boundary k :=
  (g.choose_boundary k).choose_spec.1

theorem upper (g : Gaps E ρ) (k : ℝ) : g.boundary k ≤ ρ * exp k :=
  (g.choose_boundary k).choose_spec.2.1

theorem avoids (g : Gaps E ρ) (k : ℝ) : g.boundary k ∉ E :=
  (g.choose_boundary k).choose_spec.2.2

theorem positive (g : Gaps E ρ) (k : ℝ) : 0 < g.boundary k :=
  (exp_pos _).trans_le (g.lower _)

theorem tends_zero (g : Gaps E ρ) : Tendsto (fun k => g.boundary (-k)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => (g.positive (-k)).le) (fun k => g.upper (-k)) ?_
  simpa only [Function.comp_def, mul_zero] using
    (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ρ

theorem tends_infty (g : Gaps E ρ) : Tendsto g.boundary atTop atTop :=
  tendsto_atTop_mono g.lower tendsto_exp_atTop

theorem ordered (g : Gaps E ρ) :
    ∀ᶠ k in (atTop : Filter ℝ), g.boundary (-k) ≤ g.boundary k :=
  ((g.tends_zero.eventually_lt_const one_pos).and
    (g.tends_infty.eventually (eventually_ge_atTop 1))).mono fun _ h => h.1.le.trans h.2

def band (g : Gaps E ρ) (k : ℝ) : Finset ℝ :=
  (g.window (g.positive (-k)) (b := g.boundary k)).1.toFinset

theorem mem_band (g : Gaps E ρ) (k r : ℝ) :
    r ∈ g.band k ↔ r ∈ E ∩ Set.Icc (g.boundary (-k)) (g.boundary k) :=
  Set.Finite.mem_toFinset _

theorem covers (g : Gaps E ρ) {r : ℝ} (hr : r ∈ E) :
    ∀ᶠ k in (atTop : Filter ℝ), r ∈ g.band k := by
  filter_upwards [g.tends_zero.eventually_lt_const (g.pos r hr),
    g.tends_infty.eventually (eventually_ge_atTop r)] with k h₁ h₂
  exact (g.mem_band k r).mpr ⟨hr, h₁.le, h₂⟩

theorem card_bound (g : Gaps E ρ) :
    ∃ q, Mild q ∧ ∀ᶠ k in (atTop : Filter ℝ), (g.band k).card ≤ q k := by
  refine ⟨_, ((Mild.const (log ρ) |>.add (Mild.id.add Mild.id)).mul
    (Mild.const (log ρ)⁻¹)).add (Mild.const 1), ?_⟩
  have hρ := log_pos g.gt
  filter_upwards [g.ordered] with k hk
  have hd := (g.window (g.positive (-k)) (b := g.boundary k)).2
  rw [Set.ncard_eq_toFinset_card _ (g.window (g.positive (-k)) (b := g.boundary k)).1] at hd
  refine (Nat.cast_le.mpr hd).trans ?_
  rw [Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv]
  refine add_le_add_left ((Nat.floor_le (div_nonneg
    (sub_nonneg.mpr (log_le_log (g.positive _) hk)) hρ.le)).trans
      (div_le_div_of_nonneg_right ?_ hρ.le)) _
  have hx := log_le_log (exp_pos _) (g.lower (-k))
  have hy := log_le_log (g.positive _) (g.upper k)
  rw [log_mul (zero_lt_one.trans g.gt).ne' (exp_pos _).ne', log_exp] at hy
  rw [log_exp] at hx
  linarith

end Gaps

variable {K : Type} [Field K] {u : ℕ → ℕ} {ρ : ℝ} {s : Scale}

theorem Hadamard.complete_prefix (hu : Hadamard u ρ) (α : K) (c : ℕ → K)
    (k : ℝ) (hk : (hu.gaps s).boundary (-k) ≤ (hu.gaps s).boundary k) :
    ∀ᶠ n in s.along,
      hu.prefix α c ((hu.gaps s).boundary (-k) * s.t n) +
        ∑ r ∈ (hu.gaps s).band k, c (index u s r n) * α ^ exponent u s r n =
      hu.prefix α c ((hu.gaps s).boundary k * s.t n) := by
  let g := hu.gaps s
  filter_upwards [s.positive, hu.enumerate (g.positive (-k)) (g.avoids (-k)) (g.avoids k)
    (g.mem_band k)] with n ht hn
  let x := g.boundary (-k) * s.t n
  let y := g.boundary k * s.t n
  have hxy : hu.cut x ≤ hu.cut y := by
    refine le_of_not_gt fun h => ?_
    have he := (hu.lt_cut.mp h).trans (mul_le_mul_of_nonneg_right hk ht.le)
    exact (lt_irrefl _ (hu.lt_cut.mpr he))
  have he : Finset.Ico (hu.cut x) (hu.cut y) =
      (g.band k).image (fun r => index u s r n) := by
    ext i
    rw [Finset.mem_Ico, Finset.mem_image, ← not_lt, hu.lt_cut, hu.lt_cut, not_le]
    exact hn.2 i
  have hs := Finset.sum_range_add_sum_Ico (fun i => c i * α ^ u i) hxy
  rw [he, Finset.sum_image hn.1] at hs
  exact hs

end TruthMines.LacunarySeries
