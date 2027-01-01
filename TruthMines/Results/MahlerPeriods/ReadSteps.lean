module

public import TruthMines.Results.MahlerPeriods.DigitCoordinates

/-!
# Reading arbitrarily many steps from a single table

Both the infinite word and the initial position can vary along the
filter. At each step, the ultrafilter fixes the three indices from
the finite tables. The positions themselves are free to vary.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.MahlerPeriods.Digits
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along along_le)

open Filter

variable {F : IntermediateField ℚ ℂ}

variable [Sampling] {b K : ℕ} {y : ℕ → ℝ} {start : ℕ → ℕ}
    {z : Channels b K → ℕ → ℚ} {P : ℕ → ℕ → Prop}

private theorem next_step (hb : 1 < b)
    (h : ∀ᶠ n in along, Steps b n K (y n) (fun c => z c n) (P n))
    (i : ℕ → ℕ) (hi : ∀ᶠ n in along, P n (i n)) :
    ∃ (v : ℕ → ℕ) (u : ℕ → ℂ), u ∈ level F z 1 * shifts F {⟨b, hb⟩} ∧
      ∀ᶠ n in along, i n + n ≤ v n ∧ P n (v n) ∧
        (rest b (y n) (i n) : ℂ) = u n + rest b (y n) (v n) := by
  have he := (h.and hi).mono fun n hn => hn.1 (i n) hn.2
  obtain ⟨c, hc⟩ := Ultrafilter.eventually_exists_iff.mp he
  obtain ⟨e, he⟩ := Ultrafilter.eventually_exists_iff.mp hc
  obtain ⟨g, hg⟩ := Ultrafilter.eventually_exists_iff.mp he
  obtain ⟨s, hs, hs'⟩ := eventually_iff_exists_mem.mp hg
  choose! v a r hv hp hr using hs'
  let L := level F z 1 * shifts F {⟨b, hb⟩}
  refine ⟨v, _, L.add_mem (L.sub_mem (L.add_mem (shifted_coord hb z a c)
    (shifted_coord hb z a e)) (shifted_coord hb z r e)) (shifted_coord hb z v g), ?_⟩
  filter_upwards [hs] with n hn
  refine ⟨hv n hn, hp n hn, ?_⟩
  rw [hr n hn]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_ratCast, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, place, complexify_apply, mul_add]

private theorem read_steps (hb : 1 < b)
    (h : ∀ᶠ n in along, Steps b n K (y n) (fun c => z c n) (P n))
    (hstart : ∀ᶠ n in along, P n (start n)) (J : ℕ) :
    ∃ (i : ℕ → ℕ) (u : ℕ → ℂ), u ∈ level F z 1 * shifts F {⟨b, hb⟩} ∧
      ∀ᶠ n in along, J * n ≤ i n ∧ P n (i n) ∧
        (rest b (y n) (start n) : ℂ) = u n + rest b (y n) (i n) := by
  induction J with
  | zero =>
    exact ⟨start, 0, Submodule.zero_mem _, hstart.mono fun n hn => by simp [hn]⟩
  | succ J ih =>
    obtain ⟨i, u, hu, hi⟩ := ih
    obtain ⟨v, w, hw, hv⟩ := next_step (F := F) hb h i (hi.mono fun _ hn => hn.2.1)
    refine ⟨v, u + w, Submodule.add_mem _ hu hw, ?_⟩
    filter_upwards [hi, hv] with n hn hn'
    rw [Nat.succ_mul, hn.2.2, hn'.2.2, Pi.add_apply, add_assoc]
    exact ⟨le_trans (Nat.add_le_add_right hn.1 _) hn'.1, hn'.2.1, rfl⟩

/-- All precisions for the unread part, using the same fixed number
of coordinates. Complexity is only required at one length per word. -/
theorem read_tail (F : IntermediateField ℚ ℂ) (hb : 1 < b) (h : ∀ᶠ n in along, complexity b (y n) (4 * n) ≤ K * n)
    (start : ℕ → ℕ) :
    ∃ z : Channels b K → ℕ → ℚ, (∀ c, LinearHeight (z c)) ∧ ∀ w : ℝ,
      ∃ u ∈ level F z 1 * shifts F {⟨b, hb⟩}, (fun n => (rest b (y n) (start n) : ℂ)) - u ∈
        growth (-w) := by
  have h₀ (n : ℕ) : ∃ (z : Channels b K → ℚ) (P : ℕ → Prop),
      (∀ c, Sized b ((K + 1) * n) (z c)) ∧
      (0 < n ∧ complexity b (y n) (4 * n) ≤ K * n → P (start n) ∧ Steps b n K (y n) z P) := by
    by_cases hn : 0 < n ∧ complexity b (y n) (4 * n) ≤ K * n
    · obtain ⟨z, P, hz, hp⟩ := compress hb hn.1 hn.2 (start n)
      exact ⟨z, P, hz, fun _ => hp⟩
    · exact ⟨fun _ => 0, fun _ => False, fun _ => Sized.zero hb _, fun h' => (hn h').elim⟩
  choose z P hz hs using h₀
  let x (c : Channels b K) (n : ℕ) := z n c
  have he := (((eventually_gt_atTop 0).filter_mono along_le).and h).mono hs
  refine ⟨x, fun c => controlled_of_sized hb (fun n => hz n c), fun w => ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt w
  obtain ⟨i, u, hu, hi⟩ := read_steps (F := F) (z := x) hb (he.mono fun _ hn => hn.2)
    (he.mono fun _ hn => hn.1) (2 * J)
  refine ⟨u, hu, mem_growth ?_⟩
  filter_upwards [hi] with n hn
  rw [Pi.sub_apply, hn.2.2, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
  exact (rest_bound _ _ _).trans (place_small hb hJ.le hn.1)

end TruthMines.MahlerPeriods.Digits
