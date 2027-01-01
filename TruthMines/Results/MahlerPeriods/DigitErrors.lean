module

public import TruthMines.Results.MahlerPeriods.DigitCoordinates
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Changing a bounded number of digits at arbitrary places

A fixed number of changes fits in the space of shifts. For each
precision the bound can be different. The locations can vary freely
with the sampling index.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

open Filter Finset Core.NumberTheory.Transcendence

variable {F : IntermediateField ℚ ℂ}

variable {b n m : ℕ}

def errors (b : ℕ) (x y : ℝ) (n m : ℕ) : Finset ℕ :=
  (Ico n m).filter fun i => digit b x i ≠ digit b y i

/-- Number of discrepancies in the first N digits after the radix point. -/
def hamming (b : ℕ) (x y : ℝ) (N : ℕ) : ℕ := #(errors b x y 0 N)

theorem hamming_mono (b : ℕ) (x y : ℝ) : Monotone (hamming b x y) :=
  fun _ _ h => card_le_card (filter_subset_filter _ (Ico_subset_Ico_right h))

theorem hamming_add (b : ℕ) (x y : ℝ) (h : n ≤ m) :
    hamming b x y n + #(errors b x y n m) = hamming b x y m := by
  have hd := Ico_disjoint_Ico_consecutive 0 n m
  unfold hamming errors
  rw [← card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
    ← filter_union, Ico_union_Ico_eq_Ico (Nat.zero_le _) h]

theorem rest_change (hb : 1 < b) (x y : ℝ) (h : n ≤ m) :
    (rest b x n - rest b y n : ℝ) -
        ∑ i ∈ errors b x y n m, ((digit b x i - digit b y i : ℤ) : ℝ) * (b : ℝ)⁻¹ ^ (i + 1) =
      rest b x m - rest b y m := by
  let f (i : ℕ) := rest b y i - rest b x i
  have he (i : ℕ) : ((digit b x i - digit b y i : ℤ) : ℝ) * (b : ℝ)⁻¹ ^ (i + 1) =
      f (i + 1) - f i := by
    unfold f digit
    rw [Int.cast_sub, rest_split hb x i 1, rest_split hb y i 1]
    ring
  unfold errors
  rw [sum_filter_of_ne (by intro i _ ht h'; simp [h'] at ht)]
  simp_rw [he]
  rw [sum_Ico_sub f h]
  unfold f
  ring

variable [Sampling]

private theorem bounded_changes (hb : 1 < b) (c : ℕ → ℕ → ℤ)
    (hc : ∀ n i, c n i ∈ Set.Icc (-(b : ℤ)) b) (s : ℕ → Finset ℕ)
    (D : ℕ) (hs : ∀ᶠ n in along, #(s n) ≤ D) :
    ∃ u ∈ shifts F {⟨b, hb⟩}, ∀ᶠ n in along,
      u n = ∑ i ∈ s n, (c n i : ℂ) * (b : ℂ)⁻¹ ^ (i + 1) := by
  induction D generalizing s with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    filter_upwards [hs] with n hn
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)]
  | succ D ih =>
    by_cases h : ∀ᶠ n in along, s n = ∅
    · exact ⟨0, Submodule.zero_mem _, h.mono fun n hn => by simp [hn]⟩
    have hne := Ultrafilter.eventually_not.mpr h
    obtain ⟨E, hE, hE'⟩ := eventually_iff_exists_mem.mp (hne.mono fun _ hn => nonempty_iff_ne_empty.mpr hn)
    unfold Finset.Nonempty at hE'
    choose! r hr using hE'
    have hsmall : ∀ᶠ n in along, #((s n).erase (r n)) ≤ D := by
      filter_upwards [hE, hs] with n hn hn'
      rw [card_erase_of_mem (hr n hn)]
      omega
    obtain ⟨u, hu, he⟩ := ih _ hsmall
    have hv : ∃ a ∈ Set.Icc (-(b : ℤ)) b, ∀ᶠ n in along, c n (r n) = a := by
      apply (Ultrafilter.eventually_exists_mem_iff (Set.finite_Icc _ _)).mp
      exact Eventually.of_forall fun n => ⟨_, hc n (r n), rfl⟩
    obtain ⟨a, -, ha⟩ := hv
    let V := shifts F {⟨b, hb⟩}
    refine ⟨_, V.add_mem hu (V.smul_mem (a : F) (place_mem hb (fun n => r n + 1))), ?_⟩
    filter_upwards [hE, he, ha] with n hn he' ha'
    rw [← sum_erase_add _ _ (hr n hn), Pi.add_apply, he', ha', Pi.smul_apply,
      Algebra.smul_def, map_intCast]
    rfl

theorem error_shifts (F : IntermediateField ℚ ℂ) (hb : 1 < b) (x : ℝ) (y : ℕ → ℝ) (M : ℕ → ℕ)
    {D : ℕ} (h : ∀ᶠ n in along, #(errors b x (y n) n (M n)) ≤ D) :
    ∃ u ∈ shifts F {⟨b, hb⟩}, ∀ᶠ n in along, n ≤ M n →
      ((rest b x n - rest b (y n) n : ℝ) : ℂ) - u n =
        ((rest b x (M n) - rest b (y n) (M n) : ℝ) : ℂ) := by
  let c (n i : ℕ) := digit b x i - digit b (y n) i
  have hc (n i : ℕ) : c n i ∈ Set.Icc (-(b : ℤ)) b := by
    have := digit_bounds hb x i
    have := digit_bounds hb (y n) i
    rw [Set.mem_Icc]
    unfold c
    omega
  obtain ⟨u, hu, he⟩ := bounded_changes (F := F) hb c hc _ D h
  refine ⟨u, hu, ?_⟩
  filter_upwards [he] with n hn hnm
  rw [hn, ← rest_change hb x (y n) hnm]
  simp only [c, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]

end TruthMines.MahlerPeriods.Digits
