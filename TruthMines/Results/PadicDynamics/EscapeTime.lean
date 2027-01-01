module

public import TruthMines.Results.PadicDynamics.Lattice
public import TruthMines.Core.NumberTheory.Arith.Place.RationalReal
import TruthMines.Core.NumberTheory.Arith.AlgHeight.Int

/-!
# Beyond the last small numerator

At any scale n, begin just after the last visit to the integer interval
of radius exp(n). Every later state is large. Bounded height growth in
one step suffices to control the initial height, however far along the
itinerary this visit occurs.
-/

public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith Core.Combinatorics.Words Cobham Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
  BetaExpansions
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {r t : ℤ → ℚ} {d u : ℕ → ℤ}

private theorem escape_time (h : Function.Injective u) (R : ℝ) :
    ∃ k, (∀ i, k ≤ i → R ≤ ‖u i‖) ∧ (k = 0 ∨ ∃ j, k = j+1 ∧ ‖u j‖ < R) := by
  have hex : ∃ k, ∀ i, k ≤ i → R ≤ ‖u i‖ := by
    obtain ⟨m,hm⟩ := ((isCompact_closedBall (0 : ℤ) R).finite_of_discrete.preimage
      h.injOn).bddAbove
    refine ⟨m+1,fun i hi => ?_⟩
    by_contra! hlt
    have hl : i ≤ m := hm (by
      change u i ∈ Metric.closedBall (0 : ℤ) R
      simpa only [Metric.mem_closedBall, dist_zero_right] using hlt.le)
    omega
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  cases he : Nat.find hex with
  | zero => exact Or.inl rfl
  | succ j =>
    right
    refine ⟨j,rfl,?_⟩
    by_contra! hle
    apply Nat.find_min hex (m := j) (by omega)
    intro i hi
    rcases hi.eq_or_lt with rfl | hl
    · exact hle
    · exact Nat.find_spec hex i (by omega)

theorem Lattice.large [Sampling] (H : Lattice p r t d u) :
    ∃ τ : ℕ → ℕ, Moderate ((fun i => (u i : ℚ)) ∘ τ) ∧
      Large realPlace (fun i => (u i : ℚ)) τ := by
  choose τ hτ hprev using fun n : ℕ => escape_time H.distinct (exp n)
  refine ⟨τ,?_,fun L => ⟨1,one_pos,?_⟩⟩
  · obtain ⟨C,hC,hb⟩ := H.orbit.height_growth
    refine moderate_iff.mpr ⟨2,by norm_num,?_⟩
    filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (height (u 0 : ℚ))),
      scale_tendsto.eventually (eventually_ge_atTop C)] with n hn hn'
    rw [Function.comp_apply]
    rcases hprev n with he | ⟨j,he,hj⟩
    · rw [he]; linarith only [hn,hn',hC]
    · have hJ : height (u j : ℚ) ≤ n := by
        rw [height_intCast,log_le_iff_le_exp (by positivity)]
        exact max_le (one_le_exp_iff.mpr (Nat.cast_nonneg _)) hj.le
      rw [he]
      apply (hb j 1).trans
      rw [Nat.cast_one,mul_one]
      linarith only [hJ,hn']
  · exact .of_forall fun n i hi _ => by rw [one_mul, at_real]; exact hτ n i hi

variable {a b : ℤ → ℤ} {z : ℕ → ℚ_[p]}

/-- A nonperiodic deterministic affine itinerary in the p-adic integers
has superlinear complexity whenever its initial state is algebraic. -/
theorem AffineOrbit.complexity (H : AffineOrbit p a b d z)
    (ha : IsAlgebraic ℚ (z 0)) (hn : ¬ HasPeriodicTail d) :
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop := by
  by_cases hr : z 0 ∈ Set.range (algebraMap ℚ ℚ_[p])
  · obtain ⟨r,t,u,h⟩ := H.lattice hr hn
    exact large_complexity (w := realPlace) h.orbit (fun {_} => h.large)
  · obtain ⟨K,_,_,v,w,r,t,y,h,hw⟩ := H.conjugate ha hr
    apply large_complexity (w := w) h
    intro s
    exact ⟨id,h.moderate (L := 1) (.of_forall fun n => by simp),hw.large⟩

end TruthMines.PadicDynamics
