module

public import TruthMines.Core.NumberTheory.ABC.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.FieldTheory.Separable

/-!
# Repeated-factor excess, `p`-series moments, and weighted power-divisor counts

Shared elementary moment and divisor-excess definitions for univariate integer polynomials,
consumed by `PolynomialPowerFree`, `SquarefreeBoxes`, `UniformSquarefree`, `IntegralTwists`, and
`RationalTwists`:

* **Repeated prime-factor excess**: `excess y = y / radical y`, multiplicative divisibility
  `excess_dvd`, `power_dvd_excess` (`m ^ (l + 1) ∣ y → m ^ l ∣ excess y`), and `marked_le`.
* **Rank-ordered `p`-series moments**: `series p = ∑' j : ℕ, (j : ℝ) ^ (-p)`, `moment_of_distribution`
  turning a weak tail bound `#t * Y ≤ K` into `∑ i ∈ s, w i ^ p ≤ K ^ p * series p` for `1 < p`,
  and `power_sum` bounding `∑ m ∈ s, (m : ℝ) ^ l` over `(l + 1)`-th power divisors of `y ≠ 0`.
* **Polynomial evaluation and weighted power-divisor counts**: `value F n = (F.eval (n : ℤ)).natAbs`,
  rational separability `Simple F`, root-count bound `count_roots`, excess weight `weight F n`,
  weak first-moment predicate `LargeValues F ε`, power-divisor indicator counts `hit` and `actual`,
  and `weighted_of_tails` (deriving `Weighted F ε` for `ε > 0` from `∀ δ > 0, LargeValues F δ`).
-/

@[expose] public noncomputable section

open Filter Polynomial Real Finset UniqueFactorizationMonoid

namespace TruthMines.Core.NumberTheory.PowerFree

def excess (y : ℕ) : ℕ := y / radical y

lemma radical_excess (y : ℕ) : radical y * excess y = y :=
  Nat.mul_div_cancel' radical_dvd_self

lemma excess_pos {y : ℕ} (hy : y ≠ 0) : 0 < excess y :=
  Nat.pos_of_ne_zero (right_ne_zero_of_mul (by rwa [radical_excess] : radical y * excess y ≠ 0))

lemma excess_dvd {x y : ℕ} (h : x ∣ y) : excess x ∣ excess y := by
  obtain ⟨z,rfl⟩ := h
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.radical_pos (x * z))
  rw [radical_excess]
  calc
    _ ∣ radical x * radical z * excess x := mul_dvd_mul_right radical_mul_dvd _
    _ = x * radical z := by rw [mul_right_comm, radical_excess]
    _ ∣ x * z := mul_dvd_mul_left _ radical_dvd_self

lemma power_dvd_excess {m l y : ℕ} (h : m ^ (l+1) ∣ y) : m ^ l ∣ excess y := by
  apply dvd_trans _ (excess_dvd h)
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.radical_pos (m ^ (l+1)))
  rw [radical_excess, radical_pow _ (Nat.succ_ne_zero _), pow_succ']
  exact mul_dvd_mul_right radical_dvd_self _

lemma marked_le {x y : ℕ} (h : x ∣ y) (hy : y ≠ 0) :
    radical y * excess x ≤ y := by
  calc
    _ ≤ radical y * excess y := Nat.mul_le_mul_left _
      (Nat.le_of_dvd (excess_pos hy) (excess_dvd h))
    _ = _ := radical_excess _

private lemma ordered {α : Type*} (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    {p K : ℝ} (hp : 1 < p) (hk : 0 ≤ K) (s : Finset α)
    (h : ∀ t ⊆ s, ∀ Y : ℝ, 0 < Y → (∀ i ∈ t, Y ≤ w i) → (#t : ℝ) * Y ≤ K) :
    ∑ i ∈ s, (w i)^p ≤ ∑ j ∈ range #s, (K / ((j+1 : ℕ) : ℝ))^p := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image w h0
    have hc := card_pos.mpr h0
    have hn : #(s.erase i) + 1 = #s := by rw [card_erase_of_mem hi]; omega
    have hu : w i ≤ K / (#s : ℝ) := by
      rcases (hw i).eq_or_lt with he | he
      · rw [← he]; positivity
      rw [le_div_iff₀ (Nat.cast_pos.mpr hc), mul_comm]
      exact h s Subset.rfl _ he hmin
    have ht := ih (s.erase i) (erase_ssubset hi) (fun _ ht => h _ (ht.trans (erase_subset ..)))
    rw [← sum_erase_add _ _ hi, ← hn, sum_range_succ, hn]
    exact add_le_add ht (rpow_le_rpow (hw i) hu (by linarith))

def series (p : ℝ) := ∑' j : ℕ, (j : ℝ)^(-p)

lemma series_pos {p : ℝ} (hp : 1 < p) : 0 < series p :=
  (summable_nat_rpow.mpr (show -p < -1 by linarith)).tsum_pos
    (fun j => by positivity) 1 (by simp)

theorem moment_of_distribution {α : Type*} (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    {p K : ℝ} (hp : 1 < p) (hk : 0 ≤ K) (s : Finset α)
    (h : ∀ t ⊆ s, ∀ Y : ℝ, 0 < Y → (∀ i ∈ t, Y ≤ w i) → (#t : ℝ) * Y ≤ K) :
    ∑ i ∈ s, w i ^ p ≤ K ^ p * series p := by
  refine (ordered w hw hp hk s h).trans ?_
  have hsum : Summable (fun j : ℕ => (j : ℝ)^(-p)) := summable_nat_rpow.mpr (by linarith)
  calc
    _ = K ^ p * ∑ j ∈ (range #s).image Nat.succ, (j : ℝ)^(-p) := by
      rw [sum_image Nat.succ_injective.injOn, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [div_rpow hk (Nat.cast_nonneg _), rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun i _ => by positivity))
      (by positivity)

/-- Each quotient of the excess by m^l occurs at most once. -/
theorem power_sum {p : ℝ} (hp : 1 < p) {l y : ℕ} (hl : 0 < l) (hy : y ≠ 0)
    (s : Finset ℕ) (h : ∀ m ∈ s, m ^ (l+1) ∣ y) :
    ∑ m ∈ s, (m : ℝ)^l ≤ (excess y : ℝ)^p * series p := by
  let q (m : ℕ) := excess y / m^l
  have he (m : ℕ) (hm : m ∈ s) : q m * m^l = excess y :=
    Nat.div_mul_cancel (power_dvd_excess (h m hm))
  have hn := excess_pos hy
  have hq (m : ℕ) (hm : m ∈ s) : 0 < q m ∧ 0 < m^l :=
    by
      have hpos : 0 < q m * m^l := by rw [he m hm]; exact hn
      exact ⟨Nat.pos_of_mul_pos_right hpos, Nat.pos_of_mul_pos_left hpos⟩
  have hi : Set.InjOn q ↑s := by
    intro i hi j hj hij
    apply Nat.pow_left_injective hl.ne'
    apply Nat.eq_of_mul_eq_mul_left (hq i hi).1
    rw [he i hi, hij, he j hj]
  have hsum : Summable (fun j : ℕ => (j : ℝ)^(-p)) := summable_nat_rpow.mpr (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum (s.image q) (fun i _ => by positivity))
    (show 0 ≤ (excess y : ℝ)^p by positivity))
  rw [sum_image hi, mul_sum]
  apply sum_le_sum
  intro m hm
  have hm1 : 1 ≤ (m : ℝ)^l := by exact_mod_cast (hq m hm).2
  have hq1 : 0 < (q m : ℝ) := Nat.cast_pos.mpr (hq m hm).1
  apply (self_le_rpow_of_one_le hm1 hp.le).trans
  rw [rpow_neg hq1.le, ← div_eq_mul_inv, ← div_rpow (by positivity) hq1.le]
  have hh : (excess y : ℝ) / q m = (m : ℝ)^l := by
    rw [div_eq_iff hq1.ne', mul_comm]
    exact_mod_cast (he m hm).symm
  rw [hh]

/-- Rational separability lets F have arbitrary nonzero content. -/
def Simple (F : ℤ[X]) : Prop := (F.map (algebraMap ℤ ℚ)).Separable

lemma Simple.ne_zero {F : ℤ[X]} (hF : Simple F) : F ≠ 0 := by
  intro he
  exact Polynomial.Separable.ne_zero hF (by rw [he, Polynomial.map_zero])

def value (F : ℤ[X]) (n : ℕ) : ℕ := (F.eval (n : ℤ)).natAbs

theorem count_roots {F : ℤ[X]} (hF : F ≠ 0) (s : Finset ℕ)
    (h : ∀ i ∈ s, F.eval (i : ℤ) = 0) : #s ≤ F.natDegree := by
  classical
  calc
    _ ≤ #F.roots.toFinset := by
      apply card_le_card_of_injOn (fun i : ℕ => (i : ℤ))
      · intro i hi
        exact Multiset.mem_toFinset.mpr ((mem_roots hF).mpr (h i hi))
      · exact fun _ _ _ _ h => Int.ofNat_inj.mp h
    _ ≤ _ := F.roots.toFinset_card_le.trans F.card_roots'

def weight (F : ℤ[X]) (n : ℕ) : ℝ := excess (value F n)

lemma weight_nonneg (F : ℤ[X]) (n : ℕ) : 0 ≤ weight F n := by unfold weight; positivity

/-- A weak first moment uniform over all positive real thresholds. -/
def LargeValues (F : ℤ[X]) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (Y : ℝ), 0 < Y →
    ∀ s ⊆ range N, (∀ n ∈ s, Y ≤ weight F n) →
      (#s : ℝ) * Y ≤ C * (N : ℝ) ^ (1 + ε)

def hit (F : ℤ[X]) (k m n : ℕ) : ℝ :=
  if value F n ≠ 0 ∧ m^k ∣ value F n then 1 else 0

def actual (F : ℤ[X]) (k N m : ℕ) : ℝ := ∑ n ∈ range N, hit F k m n

lemma hit_nonneg (F : ℤ[X]) (k m n : ℕ) : 0 ≤ hit F k m n := by
  unfold hit; split <;> norm_num

lemma actual_nonneg (F : ℤ[X]) (k N m : ℕ) : 0 ≤ actual F k N m :=
  sum_nonneg (fun _ _ => hit_nonneg ..)

private lemma weighted_at {p : ℝ} (hp : 1 < p) {l : ℕ} (hl : 0 < l)
    (F : ℤ[X]) (n : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, (m : ℝ)^l * hit F (l+1) m n ≤ (weight F n)^p * series p := by
  by_cases hn : value F n = 0
  · have hs := series_pos hp
    simp only [hit, hn, ne_eq, not_true_eq_false,
      false_and, ite_false, mul_zero, sum_const_zero]
    exact mul_nonneg (rpow_nonneg (weight_nonneg F n) _) hs.le
  simp only [hit, hn, ne_eq, not_false_eq_true, true_and, mul_ite, mul_one, mul_zero, ← sum_filter]
  exact power_sum hp hl hn _ (fun m hm => (mem_filter.mp hm).2)

def Weighted (F : ℤ[X]) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N l : ℕ), 1 ≤ N → 1 ≤ l → ∀ s : Finset ℕ,
    ∑ m ∈ s, (m : ℝ)^l * actual F (l+1) N m ≤ C * (N : ℝ) ^ (1+ε)

theorem weighted_of_tails {F : ℤ[X]} (hu : ∀ δ : ℝ, 0 < δ → LargeValues F δ)
    {ε : ℝ} (he : 0 < ε) : Weighted F ε := by
  let δ := ε/2
  let p := (1+ε)/(1+δ)
  have hd : 0 < δ := by unfold δ; linarith
  have hp : 1 < p := (one_lt_div (by positivity : 0 < 1+δ)).mpr (by unfold δ; linarith)
  have hs := series_pos hp
  obtain ⟨C,hC,h⟩ := hu δ hd
  refine ⟨C^p * series p * series p, by positivity, ?_⟩
  intro N l hN hl s
  have hin : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm := moment_of_distribution (weight F) (weight_nonneg F) hp
    (by positivity : 0 ≤ C * (N : ℝ)^(1+δ)) (range N)
    (fun t ht Y hY hy => h N hN Y hY t ht hy)
  simp only [actual, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ n ∈ range N, weight F n ^ p * series p :=
      sum_le_sum (fun n _ => weighted_at hp hl F n s)
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hs.le
    _ = _ := by
      rw [mul_rpow hC.le (by positivity), ← rpow_mul hin.le,
        show (1+δ)*p = 1+ε from mul_div_cancel₀ _ (by positivity : (1:ℝ)+δ ≠ 0)]
      ring

end TruthMines.Core.NumberTheory.PowerFree
