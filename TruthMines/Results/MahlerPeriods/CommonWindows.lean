module

public import TruthMines.Results.MahlerPeriods.DyadicWindows
public import TruthMines.Results.MahlerPeriods.BlockLoss
public import TruthMines.Results.MahlerPeriods.ErrorApproximation

/-!
# Simultaneous approximation after logarithmically many changes

For a finite family take the sum of all discrepancy counts before
choosing the dyadic window. One sampling filter then works for all
members, even in unrelated bases.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along along_le sampling_of_frequently)

open Core.NumberTheory.Transcendence Filter Finset

variable {ι : Type} [Fintype ι] {b K : ι → ℕ} {x : ι → ℝ} {R : ℕ}

private theorem common_windows
    (h : ∃ᶠ N in atTop, ∃ y : ι → ℝ, (∀ i, LinearBound (b i) (y i) (K i)) ∧
      ((∑ i, hamming (b i) (x i) (y i) N : ℕ) : ℝ) ≤ R * Real.log N) :
    ∃ᶠ n in atTop, ∃ y : ι → ℝ, (∀ i, LinearBound (b i) (y i) (K i)) ∧
      ∀ j : ℕ, 2 ^ j ≤ n → ∀ i, #(errors (b i) (x i) (y i) n (2 ^ j * n)) ≤ (R + 1) * 8 * j := by
  refine frequently_atTop.mpr fun A => ?_
  obtain ⟨N, hN, y, hy, he⟩ := frequently_atTop.mp h (2 ^ (4 * (A + 1)))
  let G (t : ℕ) := ∑ i, hamming (b i) (x i) (y i) t
  have hg : Monotone G := fun _ _ ht => sum_le_sum fun i _ => hamming_mono _ _ _ ht
  obtain ⟨n, hn, hw⟩ := dyadic_window G hg he hN
  refine ⟨n, hn, y, hy, fun j hj i => ?_⟩
  let d (k : ι) := #(errors (b k) (x k) (y k) n (2 ^ j * n))
  have hs : G n + ∑ k, d k = G (2 ^ j * n) := by
    unfold G d
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => hamming_add _ _ _ (Nat.le_mul_of_pos_left _ (by positivity))
  exact (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (Nat.le_of_add_le_add_left (hs.le.trans (hw j hj)))

/-- A common sequence of prefix lengths with logarithmically many
errors gives simultaneous representations over any coefficient field. An irrational entry in
such a family cannot itself be a period. -/
theorem simultaneous_over (F : IntermediateField ℚ ℂ) (hb : ∀ i, 1 < b i)
    (h : ∃ᶠ N in atTop, ∃ y : ι → ℝ, (∀ i, LinearBound (b i) (y i) (K i)) ∧
      ((∑ i, hamming (b i) (x i) (y i) N : ℕ) : ℝ) ≤ R * Real.log N) :
    ∃ _ : Sampling, ∀ i, Representable (x i : ℂ) F ∧
      (Irrational (x i) → (x i : ℂ) ∉ Curves.periodField) := by
  obtain ⟨s, hs⟩ := sampling_of_frequently (common_windows h)
  obtain ⟨E, hE, hE'⟩ := eventually_iff_exists_mem.mp hs
  choose! y hy he using hE'
  refine ⟨s, fun i => ?_⟩
  have hc : ∀ᶠ n in along, LinearBound (b i) (y n i) (K i) := by
    filter_upwards [hE] with n hn
    exact hy n hn i
  have hw (j : ℕ) : ∀ᶠ n in along,
      #(errors (b i) (x i) (y n i) n (2 ^ j * n)) ≤ (R + 1) * 8 * j := by
    filter_upwards [hE, (eventually_ge_atTop (2 ^ j)).filter_mono along_le] with n hn hn'
    exact he n hn j hn' i
  constructor
  · apply represent_with_errors F (y := fun n => y n i) (K := K i * 4) (hb i) _
      (fun j => ⟨_, hw j⟩)
    filter_upwards [hc, (eventually_gt_atTop 0).filter_mono along_le] with n hn hn'
    rw [mul_assoc]
    exact hn _ (by omega)
  · intro hx hp
    obtain ⟨j, hj⟩ := period_errors (hb i) hx hp (K i) ((R + 1) * 8)
    obtain ⟨n, hn, hn', hn''⟩ := ((hj.filter_mono along_le).and (hc.and (hw j))).exists
    exact (hn _ hn').not_ge hn''

theorem simultaneous (hb : ∀ i, 1 < b i)
    (h : ∃ᶠ N in atTop, ∃ y : ι → ℝ, (∀ i, LinearBound (b i) (y i) (K i)) ∧
      ((∑ i, hamming (b i) (x i) (y i) N : ℕ) : ℝ) ≤ R * Real.log N) :
    ∃ _ : Sampling, ∀ i, (x i : ℂ) ∈ approximationField ∧
      (Irrational (x i) → (x i : ℂ) ∉ Curves.periodField) := by
  obtain ⟨s, hs⟩ := simultaneous_over qbar hb h
  exact ⟨s, fun i => ⟨(hs i).1.mem, (hs i).2⟩⟩

/-- Uniform in the comparison word. A fresh competitor can be chosen
at every prefix length. -/
theorem hamming_growth_of (F : IntermediateField ℚ ℂ) {b : ℕ} {x : ℝ} (hb : 1 < b) (hx : Irrational x)
    (ha : ∀ [Sampling], Representable (x : ℂ) F → (x : ℂ) ∈ qbar)
    (K : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, LinearBound b y K →
      C * Real.log N < (hamming b x y N : ℝ) := by
  obtain ⟨R, hR⟩ := exists_nat_gt C
  by_contra ht
  have hh : ∃ᶠ N in atTop, ∃ y : Unit → ℝ, (∀ i, LinearBound b (y i) K) ∧
      ((∑ i, hamming b x (y i) N : ℕ) : ℝ) ≤ R * Real.log N := by
    apply ((not_eventually.mp ht).and_eventually (eventually_ge_atTop 1)).mono
    intro N hN
    obtain ⟨he, hN⟩ := hN
    push Not at he
    obtain ⟨y, hy, he⟩ := he
    refine ⟨fun _ => y, fun _ => hy, ?_⟩
    simpa using he.trans (mul_le_mul_of_nonneg_right hR.le
      (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)))
  obtain ⟨s, hs⟩ := simultaneous_over F (K := fun _ => K) (x := fun _ => x)
    (b := fun _ => b) (fun _ => hb) hh
  have hm := ha (hs ()).1
  exact (hs ()).2 hx (Curves.periodField.algebraMap_mem (⟨_, hm⟩ : qbar))

theorem hamming_growth {b : ℕ} {x : ℝ} (hb : 1 < b) (hx : Irrational x)
    (ha : IsAlgebraic Curves.periodField (x : ℂ)) (K : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, LinearBound b y K →
      C * Real.log N < (hamming b x y N : ℝ) := by
  exact hamming_growth_of qbar hb hx (fun h => algebraic_of_mem h.mem ha) K C

end TruthMines.MahlerPeriods.Digits
