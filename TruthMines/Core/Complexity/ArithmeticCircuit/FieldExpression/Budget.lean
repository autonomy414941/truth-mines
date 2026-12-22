module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Decomposition
public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentTimeBudget
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Integer work and time budgets for ordered homogeneous evaluation

The value pair is needed two ticks before the four context coefficients.
One real field division is charged after the last gate, except for a sole atom.
Only the finite-processor conclusion, not a separate peak processor bound,
is being formalized.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

/-- Truncation at zero gives the published small-tree work budget. -/
def valueWork (n : ℕ) := 10*n - 19

/-- The four coefficients are computed together on the same gate array. -/
def contextWork (n : ℕ) := 10*n - 29

/-- A sole supplied atom needs no operation at all, including readout. -/
def valueTicks (n : ℕ) := if n = 1 then 0 else budget n - 2

/-- The readout fits inside the advertised total operation count. -/
theorem total_work {n : ℕ} (hn : 0 < n) : valueWork n + readoutTicks n ≤ 10*(n-1) := by
  unfold valueWork readoutTicks; split <;> omega

/-- The integer pair deadline plus the final division never exceeds the real
parallel part of Corollary 1, including powers of two and the one-atom endpoint. -/
theorem total_depth {n : ℕ} (hn : 0 < n) :
    ((valueTicks n + readoutTicks n : ℕ) : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) := by
  by_cases h1 : n = 1
  · subst n; simp [valueTicks, readoutTicks]
  have htwo : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  by_cases h3 : n ≤ 3
  · have hl : (1 : ℝ) ≤ Real.logb 2 n := by
      simpa using (Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ))
        (by norm_num : 0 < (2:ℝ)) htwo)
    have hd : valueTicks n + readoutTicks n ≤ 4 := by
      simp [valueTicks, readoutTicks, budget, h1, h3]; omega
    have hd' : ((valueTicks n + readoutTicks n : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hd
    linarith
  · have hf := Real.natLog_le_logb ((n-1)^4) 2
    have hm : Real.logb 2 ((n-1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < n-1 by omega))
        (by exact_mod_cast (Nat.sub_le n 1))
    have hlog : 1 ≤ Nat.log 2 ((n-1)^4) := by
      have hx := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_left (by omega : 3 ≤ n-1) 4)
      have hx' : Nat.log 2 (3^4) = 6 := by decide
      omega
    have hd : valueTicks n + readoutTicks n ≤ Nat.log 2 ((n-1)^4) := by
      simp only [valueTicks, readoutTicks, budget, ite_eq_right h1, ite_eq_right h3]; omega
    have hd' : ((valueTicks n + readoutTicks n : ℕ) : ℝ) ≤ (Nat.log 2 ((n-1)^4) : ℝ) := by exact_mod_cast hd
    push_cast at hf
    rw [Real.logb_pow] at hf
    norm_num at hf
    linarith

/-- Apply the previously merged processor scheduler to *this particular* shared
array and explicitly pay for the readout. No scheduling claim is assumed. -/
theorem schedule_and_readout {K V : Type*} {n m : ℕ} (d : CircuitDag K V m)
    (hn : 0 < n) (hs : m ≤ valueWork n) (level : Fin m → ℕ) (hw : d.RespectsWires level)
    (ht : ∀ i, level i < valueTicks n) (p : ℕ) (hp : 0 < p) :
    ∃ u : ℕ, Nonempty (d.ProcessorSchedule p u) ∧
      ((u + readoutTicks n : ℕ) : ℝ) ≤
        4 * Real.logb 2 (n : ℝ) + 10 * ((n-1 : ℕ) : ℝ) / (p : ℝ) := by
  obtain ⟨u, sch, hu⟩ := d.finiteProcessorSchedule level hw _ ht p hp
  refine ⟨u, sch, ?_⟩
  have hwork := total_work hn
  have hu' : u * p ≤ 10*(n-1) + valueTicks n * p :=
    hu.trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.sub_le p 1)))
  have hr : (u:ℝ) * p ≤ 10*((n-1:ℕ):ℝ) + (valueTicks n:ℝ)*p := by exact_mod_cast hu'
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hb : (u:ℝ) ≤ 10*((n-1:ℕ):ℝ)/(p:ℝ) + valueTicks n := by
    have h' := (le_div_iff₀ hp').2 hr
    simpa [add_div, hp'.ne'] using h'
  have hd := total_depth hn
  push_cast at hd ⊢
  linarith

/-- Monotonicity extends to the small parent sizes used on the field side. -/
private theorem budget_subterm {n j : ℕ} (hn : 5 ≤ n) (hj : j ≤ n) : budget j ≤ budget n := by
  by_cases h8 : 8 ≤ n
  · exact budget_le_large h8 hj
  · have h7 : n ≤ 7 := by omega
    have hj7 : j ≤ 7 := by omega
    interval_cases n <;> interval_cases j <;> first | omega | decide

private theorem budget_at_least_nine {n : ℕ} (hn : 5 ≤ n) : 9 ≤ budget n := by
  have h := budget_subterm hn hn
  have hb : budget 5 = 9 := by decide
  omega

/-- With the actual half-size cut, the two value pieces arrive six ticks
before the context deadline; the outer coefficient matrix arrives four before. -/
theorem value_reserves {n o l r : ℕ} (hn : 5 ≤ n)
    (count : n+1 = o+l+r) (smallL : l < (n+2)/2) (smallR : r < (n+2)/2)
    (reaches : (n+2)/2 ≤ l+r) :
    valueTicks l + 6 ≤ budget n ∧ valueTicks r + 6 ≤ budget n ∧
    budget o + 4 ≤ budget n := by
  have bl := budget_half_reserve (j := l) hn (by omega)
  have br := budget_half_reserve (j := r) hn (by omega)
  have bo := budget_half_reserve (j := o) hn (by omega)
  have bn := budget_at_least_nine hn
  refine ⟨?_, ?_, bo⟩ <;> unfold valueTicks <;> split <;> omega

/-- Both contexts finish with four ticks to spare; the unmarked sibling can be
larger but its value pair still arrives with two ticks to spare. -/
theorem context_reserves {n o i j : ℕ} (hn : 5 ≤ n) (ho : 1 ≤ o) (hi : 1 ≤ i)
    (count : n+1 = o+i+j) (smallI : i < (n+2)/2) (reaches : (n+2)/2 ≤ i+j) :
    budget o + 4 ≤ budget n ∧ budget i + 4 ≤ budget n ∧ valueTicks j + 2 ≤ budget n := by
  have bo := budget_half_reserve (j := o) hn (by omega)
  have bi := budget_half_reserve (j := i) hn (by omega)
  have bs := budget_subterm (j := j) hn (by omega)
  have bn := budget_at_least_nine hn
  refine ⟨bo, bi, ?_⟩
  unfold valueTicks; split <;> omega

/-- Charged upper bound for the four entries after inspecting only the sizes of
the outer and inner contexts. The identity/identity case has no slack at all. -/
def joiningWork (o i : ℕ) : ℕ :=
  if o = 1 ∧ i = 1 then 0 else if o = 1 ∨ i = 1 then 8
  else if o = 2 ∨ i = 2 then 12 else 28

/-- All real gate budgets close after the ordinary cut. -/
theorem value_work_split {n o l r : ℕ} (hn : 5 ≤ n) (ho : 1 ≤ o) (hl : 1 ≤ l)
    (hr : 1 ≤ r) (count : n+1 = o+l+r) :
    valueWork l + valueWork r + contextWork o + 10 ≤ valueWork n := by
  unfold valueWork contextWork; omega

/-- The context work inequality includes all (unbounded-size) sibling choices,
provided the actual elementary/identity gate savings are delivered. -/
theorem context_work_split {n o i j : ℕ} (hn : 5 ≤ n) (ho : 1 ≤ o) (hi : 1 ≤ i)
    (hj : 1 ≤ j) (count : n+1 = o+i+j) :
    contextWork o + contextWork i + valueWork j + joiningWork o i ≤ contextWork n := by
  unfold valueWork contextWork joiningWork; split_ifs <;> omega

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
