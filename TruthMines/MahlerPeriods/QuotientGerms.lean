module

public import TruthMines.MahlerPeriods.TaylorOver
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Passing through a singular orbit point

Work with quotients of analytic germs on a punctured neighborhood.
The quotient may have a pole or an arbitrary assigned value at the
center. Only at the last step, where the original function is analytic,
do we recover its actual value by canceling the first nonzero Taylor
coefficient of the denominator.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Filter Topology FormalMultilinearSeries

/-- A quotient of germs over `K`, ignoring the value at the center. -/
def QuotientOver (K : Subfield ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ u v, TaylorOver K a u ∧ TaylorOver K a v ∧
    ∀ᶠ z in 𝓝[≠] a, v z ≠ 0 ∧ v z * f z = u z

variable {K : Subfield ℂ} {a : ℂ} {f g : ℂ → ℂ}

theorem TaylorOver.quotient (h : TaylorOver K a f) : QuotientOver K a f :=
  ⟨f, fun _ => 1, h, TaylorOver.const (one_mem _),
    Eventually.of_forall fun _ => ⟨one_ne_zero, one_mul _⟩⟩

namespace QuotientOver

theorem congr (h : QuotientOver K a f) (he : f =ᶠ[𝓝[≠] a] g) : QuotientOver K a g := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  refine ⟨u, v, hu, hv, ?_⟩
  filter_upwards [h, he] with z hz e using e ▸ hz

theorem add (h : QuotientOver K a f) (j : QuotientOver K a g) : QuotientOver K a (f + g) := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  obtain ⟨r, s, hr, hs, j⟩ := j
  refine ⟨u * s + v * r, v * s, (hu.mul hs).add (hv.mul hr), hv.mul hs, ?_⟩
  filter_upwards [h, j] with z hz hj
  refine ⟨mul_ne_zero hz.1 hj.1, ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, ← hz.2, ← hj.2]
  ring

theorem mul (h : QuotientOver K a f) (j : QuotientOver K a g) : QuotientOver K a (f * g) := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  obtain ⟨r, s, hr, hs, j⟩ := j
  refine ⟨u * r, v * s, hu.mul hr, hv.mul hs, ?_⟩
  filter_upwards [h, j] with z hz hj
  refine ⟨mul_ne_zero hz.1 hj.1, ?_⟩
  simp only [Pi.mul_apply, ← hz.2, ← hj.2]
  ring

theorem sum {I : Type} (s : Finset I) {u : I → ℂ → ℂ} (h : ∀ i ∈ s, QuotientOver K a (u i)) :
    QuotientOver K a (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact (TaylorOver.const (zero_mem K)).quotient
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem comp (h : QuotientOver K (g a) f) (j : TaylorOver K a g)
    (ht : Tendsto g (𝓝[≠] a) (𝓝[≠] (g a))) : QuotientOver K a (f ∘ g) := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  exact ⟨u ∘ g, v ∘ g, hu.comp j, hv.comp j, ht.eventually h⟩

private theorem nonzero_order (hf : AnalyticAt ℂ f a) (h : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0) :
    ∃ n, iteratedDeriv n f a ≠ 0 := by
  by_contra! hz
  have hp := hf.hasFPowerSeriesAt
  have he : ofScalars ℂ (fun n => iteratedDeriv n f a / n.factorial) = 0 :=
    (ofScalars_series_eq_zero ℂ).mpr (funext fun n => by simp [hz])
  rw [he] at hp
  obtain ⟨z, hn, he'⟩ := (h.and (hp.eventually_eq_zero.filter_mono nhdsWithin_le_nhds)).exists
  exact hn he'

theorem value (h : QuotientOver K a f) (hf : AnalyticAt ℂ f a) : f a ∈ K := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  have he : v * f =ᶠ[𝓝 a] u :=
    ((hv.analytic.mul hf).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hu.analytic.continuousAt).mp (h.mono fun _ hz => hz.2)
  have hn := nonzero_order hv.analytic (h.mono fun _ hz => hz.1)
  let n := Nat.find hn
  have hnv : iteratedDeriv n v a ≠ 0 := Nat.find_spec hn
  have hd := he.iteratedDeriv_eq n
  rw [iteratedDeriv_mul hv.analytic.contDiffAt hf.contDiffAt,
    Finset.sum_eq_single_of_mem n (Finset.self_mem_range_succ _)] at hd
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at hd
    rw [← mul_div_cancel_left₀ (f a) hnv, hd]
    exact K.div_mem (hu.coeff _) (hv.coeff _)
  · intro j hj hjn
    have hj' : j < n := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hjn
    have hz : iteratedDeriv j v a = 0 := not_ne_iff.mp (Nat.find_min hn hj')
    rw [hz, mul_zero, zero_mul]

end QuotientOver

end TruthMines.MahlerPeriods
