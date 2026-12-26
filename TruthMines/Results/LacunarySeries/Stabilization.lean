module

public import TruthMines.Results.LacunarySeries.Truncation

/-!
# Stabilization of the partial sums

We can follow any sufficiently late clear cut to infinity in steps
of bounded ratio through further clear cuts. Every sum along this
sequence is the same, so the first already equals the infinite sum.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {ι : Type} {s : Scale} {z : ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
  {c : ι → PeriodComplex}

variable [Fintype ι] {hu : ∀ i, Hadamard (u i) (ρ i)} {w : ℂ}

/-- For some fixed clearance, every sufficiently late cut away from
the supports gives the prescribed finite sum. -/
def Stabilizes (hu : ∀ i, Hadamard (u i) (ρ i)) (z : ℂ) (c : ι → PeriodComplex) (w : ℂ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ x in (atTop : Filter ℝ), Clear u D x → truncation hu z c x = w

theorem BalancedTerms.stabilizes {g : ι → ℕ → ℂ} (h : BalancedTerms u g)
    (hu : ∀ i, Hadamard (u i) (ρ i)) (ht : Tendsto (partialSum hu g) atTop (𝓝 w)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ x in (atTop : Filter ℝ), Clear u D x → partialSum hu g x = w := by
  obtain ⟨D,hD,hcomp⟩ := h.comparable hu
  obtain ⟨L,_,hclear⟩ := clear_cuts hu hD
  obtain ⟨T,hT⟩ := eventually_atTop.mp hclear
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop T, eventually_ge_atTop L,
    eventually_ge_atTop 1] with x hx hxT hxL hx₁ hc
  have he (n : ℕ) : ∃ y : ℝ, x + n ≤ y ∧ Clear u D y ∧
      partialSum hu g x = partialSum hu g y := by
    induction n with
    | zero => exact ⟨x,by simp,hc,rfl⟩
    | succ n ih =>
      obtain ⟨y,hy,hy',he⟩ := ih
      have hyx : x ≤ y := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
      obtain ⟨t,⟨ht,ht'⟩,htc⟩ := hT (2*y) (by linarith)
      refine ⟨t,?_,htc,he.trans (hcomp y t (hx.trans hyx) (by linarith) (by linarith) hy' htc)⟩
      rw [Nat.cast_succ]
      linarith
  choose y hy _ hy' using he
  have hlim : Tendsto y atTop atTop :=
    tendsto_atTop_mono hy (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (.of_forall hy'))
    (ht.comp hlim)

theorem Balanced.stabilizes (h : Balanced z u c) (hu : ∀ i, Hadamard (u i) (ρ i))
    (hz : ‖z‖ < 1) : Stabilizes hu z c (∑ i, gapValue z (u i) * (c i : ℂ)) :=
  BalancedTerms.stabilizes (g := fun i k => z ^ u i k * (c i : ℂ)) h hu
    (truncation_tendsto hu hz c)

theorem stabilized_mem (hu : ∀ i, Hadamard (u i) (ρ i)) {f : ℝ → ℂ}
    (h : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ x in (atTop : Filter ℝ), Clear u D x → f x = w)
    (hm : ∀ x, f x ∈ PeriodComplex) : w ∈ PeriodComplex := by
  obtain ⟨D,hD,he⟩ := h
  obtain ⟨L,_,hclear⟩ := clear_cuts hu hD
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  obtain ⟨_,ht,_,⟨hx,_⟩,hc⟩ := ((eventually_ge_atTop T).and hclear).exists
  rw [← hT _ (ht.trans hx) hc]
  exact hm _

theorem Stabilizes.mem (h : Stabilizes hu z c w) (hz : z ∈ PeriodComplex) : w ∈ PeriodComplex :=
  stabilized_mem hu h (truncation_mem hu hz c)

end TruthMines.LacunarySeries
