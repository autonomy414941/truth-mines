module

public import TruthMines.LacunarySeries.Realization.Values
public import TruthMines.LacunarySeries.Realization.Gradient

/-!
# Sampling a row of the exponent table

Every input receives infinitely many digits. An ultrafilter concentrating
on one input still sees just one label at the scale of the input exponent.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods

variable {b : ℕ} {c : Finset ι → ℕ} {ν : ℕ → ι}

/-- Each input is selected arbitrarily late. -/
def Fair (ν : ℕ → ι) : Prop := ∀ i, ∃ᶠ n in atTop, ν n = i

omit [DecidableEq ι] in
theorem fair_schedule [Nonempty ι] : ∃ ν : ℕ → ι, Fair ν := by
  obtain ⟨e⟩ : Nonempty (ι × ℕ ≃ ℕ) := nonempty_equiv_of_countable
  refine ⟨fun n => (e.symm n).1,fun i => ?_⟩
  have he : Function.Injective (fun n : ℕ => e (i,n)) := fun _ _ h =>
    congrArg Prod.snd (e.injective h)
  have ht := he.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at ht
  exact ht.frequently (Eventually.of_forall fun _ => by simp).frequently

structure Sample (A : Coding b c ν) (i : ι) (s : Scale) : Prop where
  top : s.along ≤ atTop
  time : ∀ n, s.t n = (A.N n : ℝ)
  row : ∀ᶠ n in s.along, ν n = i

variable {A : Coding b c ν} {i : ι} {s : Scale}

theorem sample_exists (A : Coding b c ν) (hν : Fair ν) (i : ι) :
    ∃ s : Scale, Sample A i s := by
  let l := atTop ⊓ 𝓟 {n | ν n = i}
  have : l.NeBot := frequently_iff_neBot.mp (hν i)
  have hl := (Ultrafilter.of_le l).trans inf_le_left
  exact ⟨⟨Ultrafilter.of l,fun n => A.N n,A.hadamard_N.grows.mono_left hl⟩,
    hl,fun _ => rfl,(eventually_inf_principal.mpr
      (.of_forall fun _ h => h)).filter_mono (Ultrafilter.of_le l)⟩

namespace Sample

variable (h : Sample A i s)
include h

theorem normalized_N : Tendsto (fun n => (A.N n : ℝ) / s.t n) s.along (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [s.positive] with n hn
  rw [← h.time,div_self hn.ne']

theorem one_mem : 1 ∈ profile A.N s := ⟨zero_lt_one,id,h.normalized_N⟩

theorem index_eq {r : ℝ} (hr : r ∈ profile A.N s) :
    index A.N s r =ᶠ[s.along] id := by
  have hgap (j l : ℕ) (hjl : j < l) : (j : ℝ) * A.N j ≤ A.N l := by
    exact_mod_cast (Nat.mul_le_mul (Nat.le_add_right j 2) (A.lt j).le).trans
      ((A.gap j).trans (A.hadamard_N.strictMono.monotone hjl))
  have hk := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (A.hadamard_N.index_grows hr)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ) |>.mono_left h.top
  have hkn := hk.atTop_mul_pos hr.1 (normalized hr)
  filter_upwards [s.positive,hkn.eventually (eventually_gt_atTop 1),
    hn.eventually (eventually_gt_atTop (r+1)),
    (normalized hr).eventually_lt_const (show r < r+1 by linarith)] with n ht hk hn hr'
  rcases lt_trichotomy (index A.N s r n) n with hlt | he | hgt
  · rw [← mul_div_assoc, lt_div_iff₀ ht,one_mul,h.time] at hk
    exact (hk.not_ge (hgap _ _ hlt)).elim
  · exact he
  · have hlt := hr'.trans hn
    rw [div_lt_iff₀ ht,h.time] at hlt
    exact (hlt.not_ge (hgap _ _ hgt)).elim

theorem least : ∀ r ∈ profile A.N s, 1 ≤ r := by
  intro r hr
  refine le_of_tendsto_of_tendsto h.normalized_N (normalized hr) ?_
  filter_upwards [h.index_eq hr] with n hn
  simp [exponent,hn]

theorem slow_N : Slow s (fun n => (A.N n : ℂ)) := by
  intro a ha
  refine (slow_exponent h.one_mem _ ha).congr ?_
  filter_upwards [h.index_eq h.one_mem] with n hn
  simp [exponent,hn]

theorem slow_M : Slow s (fun n => (A.M n : ℂ)) := by
  intro a ha
  have ht := (decays_iff.mp (h.slow_N a ha)).const_mul 2
  rw [mul_zero] at ht
  refine decays_iff.mpr (squeeze_zero (fun _ => by positivity) (fun n => ?_) ht)
  rw [Complex.norm_natCast,Complex.norm_natCast,mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast A.M_le n) (Real.exp_pos _).le

theorem slow_k : Slow s (fun n => (A.k n : ℂ)) := by
  have he : (fun n => (A.k n : ℂ)) =
      (fun n => (A.M n : ℂ)) - (fun n => (A.N n : ℂ)) := by
    ext n
    simp [A.pair]
  rw [he]
  exact h.slow_M.sub h.slow_N

end Sample

end TruthMines.LacunarySeries.Realization
