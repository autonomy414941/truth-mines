module

public import TruthMines.Results.ContinuedFractions.Systems

/-!
# Solving the centered tail equations

The state space need not be finite. At each step the three nonconstant
monomials are multiplied by exponentially small coefficients. A solution
of bounded size therefore acts at every precision with zero ordinary
degree cost.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.ContinuedFractions.System
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

variable [Sampling] {F : IntermediateField ℚ ℂ} {ι : Type} {x : ι → ℕ → ℚ}
    {A : System F x} {u v : ℕ → ℂ} {w W : ℝ}

structure Small (A : System F x) (u : ℕ → ℂ) : Prop where
  bound : u ∈ growth (-1)
  fits : ∀ w, A.Fits w u

theorem small (A : System F x) (h : u ∈ parameters F x) : A.Small u :=
  ⟨h.2, A.param h⟩

theorem Small.add (h : A.Small u) (g : A.Small v) : A.Small (u+v) :=
  ⟨Submodule.add_mem _ h.bound g.bound, fun w => (h.fits w).add (g.fits w)⟩

theorem Small.congr (h : A.Small u) (he : u =ᶠ[along] v) : A.Small v := by
  refine ⟨?_, fun w => (h.fits w).congr he⟩
  rw [← sub_add_cancel v u]
  exact Submodule.add_mem _ (growth_of_eventuallyEq he.symm) h.bound

theorem Fits.mono (h : A.Fits W u) (hw : w ≤ W) : A.Fits w u := by
  filter_upwards [h] with S hS
  obtain ⟨k,hk⟩ := hS
  exact ⟨k, hk.mono (Set.Subset.refl _) hw le_rfl le_rfl⟩

variable [Fintype ι]

theorem Small.times_trace (h : A.Small u) {P : TraceScale} {s : ℕ → ℕ}
    (hr : ∀ S, Reads F x (A.family S) S P) (hs : ∀ᶠ n in along, s n ≤ P.length n) :
    A.Small (u * complexify (P.entry s)) := by
  have hb := P.bounded hs
  exact ⟨by simpa only [add_zero] using growth.mul h.bound hb,
    fun w => (h.fits w).mul (reads hr hs w) hb⟩

theorem Fits.improve (h : A.Fits w u) (g : A.Small v) :
    A.Fits (w+1) (u*v) :=
  h.mul_gain (g.fits _) g.bound (by linarith)

/-- A family of bounded solutions to mutually dependent equations. -/
theorem solve {T : Type*} (y : T → ℕ → ℂ) (hb : ∀ i, y i ∈ growth 0)
    (step : ∀ i, ∃ (j : T) (a b c d : ℕ → ℂ), A.Small a ∧ A.Small b ∧ A.Small c ∧
      A.Small d ∧ y i =ᶠ[along] a + y j * b + y i * c + y i * y j * d)
    (w : ℝ) (i : T) : A.Fits w (y i) := by
  obtain ⟨k,hk⟩ := exists_nat_ge w
  suffices ∀ k : ℕ, ∀ i, A.Fits k (y i) from (this k i).mono hk
  intro k
  induction k with
  | zero =>
    intro i
    exact (A.fits_zero _).approx (by simpa using hb i)
  | succ k ih =>
    intro i
    obtain ⟨j,a,b,c,d,ha,hb',hc,hd,he⟩ := step i
    rw [Nat.cast_succ]
    exact ((((ha.fits _).add ((ih j).improve hb')).add ((ih i).improve hc)).add
      (((ih i).mul (ih j) (hb j)).improve hd)).congr he.symm

end TruthMines.ContinuedFractions.System
