module

public import TruthMines.Results.LowComplexityNumbers.TailError

/-!
# Uniform block budgets for weighted rational approximation errors

The height bound and the number of entries are fixed before the
accuracy D, the filter, the rational approximations and the weights.
The length of the suffix used to achieve a precision need not be
uniform in D.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

open Core.Combinatorics.Words
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion (uniform_prefixes)

variable {a K : ℕ} {x D C : ℝ} {T : Type} [Fintype T]

private theorem table_budget [Sampling] {z : T → ℕ → ℚ} {s d : ℕ → ℚ}
    (hC : 0 < C) (hz : ∀ j, ∀ᶠ n in along, height (z j n) ≤ C*n)
    (hs : ∀ᶠ n in along, height (s n) ≤ 2*n)
    (hd : ∀ᶠ n in along, height (d n) ≤ n) :
    Budget (fun j : Option T => d * j.elim s z)
      ((Fintype.card T + 1 : ℝ) * (C + 3)) := by
  filter_upwards [hd,hs,eventually_all.mpr hz] with n hn hs' hz'
  calc
    _ ≤ ∑ _j : Option T, (C+3)*(n:ℝ) := by
      refine Finset.sum_le_sum fun j _ => (height_mul_le _ _).trans ?_
      cases j with
      | none =>
        change height (d n) + height (s n) ≤ _
        linarith [mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) n)]
      | some j =>
        change height (d n) + height (z j n) ≤ _
        linarith [hz' j,Nat.cast_nonneg (α := ℝ) n]
    _ = _ := by simp [mul_assoc]

def Available (a : ℕ) (x : ℝ) (T : Type) [Fintype T] (H : ℝ) :=
  ∀ [Sampling] (D : ℝ), 0 < D → ∀ r d : ℕ → ℚ,
    (∀ᶠ n in along, height (r n) ≤ n ∧ height (d n) ≤ n ∧ |x - (r n:ℝ)| ≤ scale (-D) n) →
    ∃ t : T → ℕ → ℚ, Budget t H ∧ ∀ (p : ℕ) [Fact p.Prime] (R : ℝ),
      ∃ y, Printed t (primePlace p) (ray (direction p a) D) y ∧
        Small R (value d * (real x - value r) - y)

theorem tail_table (ha : 1 < a) (hw : LinearBound a x K) :
    ∃ (T : Type) (_ : Fintype T) (H : ℝ), 0 < H ∧ Available a x T H := by
  have ha' : (1:ℚ) < a := by exact_mod_cast ha
  have hh (k : ℕ) (hk : 0 < k) : (a:ℚ)⁻¹ ^ k ≠ 1 :=
    (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ ha') hk.ne').ne
  obtain ⟨A,hA,B,hB,h⟩ := uniform_prefixes (by positivity) hh
    (fun d => (d:ℚ)/a) (finite_digits ha x) (K*4)
  refine ⟨Option A,inferInstance,(Fintype.card A + 1 : ℝ) * (B + 3),by positivity,?_⟩
  intro σ D hD r d hrd
  let e (n : ℕ) := suffix a x (start a D n)
  have he (n i : ℕ) : e n i ∈ Set.range (digit a x) := Set.mem_range_self _
  obtain ⟨z,hz,_,hp⟩ := h e he ((word_bound hw).mono fun n hn =>
    (suffix_words ha x _ _).trans hn)
  let s (n : ℕ) := shadow a x (r n) (start a D n)
  have hs : ∀ᶠ n in along, height (s n) ≤ 2*n := by
    filter_upwards [hrd,scale_tendsto.eventually (eventually_ge_atTop (log 2))] with n hn hl
    exact (shadow_height ha hD hn.2.2).trans (by linarith only [hn.1,hl])
  have hd : ∀ᶠ n in along, height (d n) ≤ n := hrd.mono fun _ hn => hn.2.1
  have hm : Moderate d := moderate_iff.mpr ⟨1,one_pos,by simpa using hd⟩
  have hm' : Moderate r := moderate_iff.mpr ⟨1,one_pos,by simpa using hrd.mono fun _ hn => hn.1⟩
  have hms : Moderate s := moderate_iff.mpr ⟨2,by norm_num,hs⟩
  have hmz (j) : Moderate (z j) := moderate_iff.mpr ⟨B,hB,hz j⟩
  refine ⟨_,table_budget hB hz hs hd,?_⟩
  intro p hpr R
  obtain ⟨U,hU⟩ := bounded (value d)
  obtain ⟨L,hL⟩ := exists_nat_gt (-(R-U)/log a)
  obtain ⟨t,ht,i,hi⟩ := hp L
  obtain ⟨hmt,hwt⟩ := suffix_written (p := p) ha hmz ht
  refine ⟨_,corrected_written ha hD hm hms hmz hwt,?_⟩
  have he' := suffix_error (x := x) (L := L) (i := i) (R := R-U)
    ha hD hm' hms (fun _ => rfl) hmt
    (by linarith only [(div_lt_iff₀ (log_base ha)).mp hL])
    (hi.mono fun _ hn => ⟨hn.1,hn.2.2⟩)
  rw [← mul_sub]
  exact (hU.mul he').mono (by linarith)

end TruthMines.LowComplexityNumbers
