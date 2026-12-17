module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subword complexity, radix digit blocks, and automatic sequences

Reusable combinatorics on infinite words `ℕ → α` and `ℕ → ℤ`, radix-`b` fractional digit
expansions, free ultrafilter scale sampling, dyadic window selection, and finite `q`-kernel
automatic sequences:

* **Free ultrafilter scale sampling**: `Sampling`, `standardSampling`, `along`, `along_le`, and
  `sampling_of_frequently`, concentrating a free ultrafilter on any cofinal set of scales.
* **Subword blocks and branching factor complexity**: length-`t` subwords `block`, finiteness
  `finite_blocks`, factor complexity `words`, branching factors `branches`, the step inequality
  `words d m + (branches d m).ncard ≤ words d (m + 1)` (`count_branches`), monotonicity
  `words_mono`, and low-branching scale selection `few_branches`.
* **Repetition spreading and sublinear-ratio scale extraction**: `spread`,
  `complexity_of_first_repetition`, `few_at_multiples` (at arbitrary positive period `c`),
  `few_at_multiples_of_four`, and `few_blocks_of_not_growth`.
* **Radix-`b` expansions and finite prefix padding**: `pref`, `tail`, `code`, `digit`, `digitFin`,
  `complexity`, `LinearBound`, `PrefixBound`, `PrefixBound.padded`, and `PrefixBound.extend`.
* **Monotone dyadic window selection**: `dyadic_window`, finding a dyadic scale with linearly
  bounded forward increments from a `R log N` horizon bound.
* **Automatic sequences via the `q`-kernel**: `kernel`, `IsAutomatic`,
  `IsAutomatic.finite_range`, `IsAutomatic.words_le`, and `IsAutomatic.linearBound`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Combinatorics.Words

open Filter
open scoped Filter

/-! ### Free ultrafilter scale sampling -/

/-- A free ultrafilter on `ℕ`, used to sample asymptotic scales simultaneously. -/
class Sampling where
  filter : Ultrafilter ℕ
  free : filter.toFilter ≤ atTop

abbrev standardSampling : Sampling := ⟨hyperfilter ℕ, Nat.hyperfilter_le_atTop⟩

abbrev along [Sampling] : Filter ℕ := Sampling.filter.toFilter

theorem along_le [Sampling] : along ≤ atTop := Sampling.free

theorem sampling_of_frequently {p : ℕ → Prop} (hp : ∃ᶠ n in atTop, p n) :
    ∃ _ : Sampling, ∀ᶠ n in along, p n := by
  let f := (atTop : Filter ℕ) ⊓ 𝓟 {n | p n}
  have hf : f.NeBot := frequently_iff_neBot.mp hp
  refine ⟨⟨Ultrafilter.of f, (Ultrafilter.of_le f).trans inf_le_left⟩, ?_⟩
  exact ((Ultrafilter.of_le f).trans inf_le_right) (mem_principal_self _)

/-! ### Subword blocks and branching factor complexity -/

/-- The length-`t` factor of `d` starting at index `i`. -/
def block {α : Type} (d : ℕ → α) (t i : ℕ) : Fin t → α := fun r => d (i + r.val)

section FactorComplexity

open Set

variable {n m : ℕ} {d : ℕ → ℤ}

theorem finite_blocks (hd : (range d).Finite) (m : ℕ) :
    (range (block d m)).Finite := by
  apply (Set.Finite.pi' (fun _ : Fin m => hd)).subset
  rintro _ ⟨i, rfl⟩ j
  exact ⟨i + j.val, rfl⟩

/-- Subword (factor) complexity: number of distinct length-`m` factors occurring in `d`. -/
def words (d : ℕ → ℤ) (m : ℕ) : ℕ := (range (block d m)).ncard

theorem block_mono {i j : ℕ} (h : block d n i = block d n j) (hm : m ≤ n) :
    block d m i = block d m j :=
  funext fun r => congrFun h ⟨r.val, r.isLt.trans_le hm⟩

theorem block_succ {i j : ℕ} (h : block d (m + 1) i = block d (m + 1) j) :
    block d m (i + 1) = block d m (j + 1) := by
  funext r
  have hh := congrFun h r.succ
  simpa only [block, Fin.val_succ, Nat.add_assoc, add_comm 1] using hh

theorem append_digit {i j : ℕ} (h : block d m i = block d m j)
    (he : d (i + m) = d (j + m)) : block d (m + 1) i = block d (m + 1) j := by
  funext r
  by_cases hr : r.val = m
  · simpa only [block, hr] using he
  · exact congrFun h ⟨r.val, by omega⟩

theorem block_shift {i j s t : ℕ} (h : block d m i = block d m j) (hl : s + t ≤ m) :
    block d t (i + s) = block d t (j + s) := by
  funext k
  simpa only [block, add_assoc] using congrFun h ⟨s + k.val, by omega⟩

/-- Factors of length `m` having at least two distinct right extensions in `d`. -/
def branches (d : ℕ → ℤ) (m : ℕ) : Set (Fin m → ℤ) :=
  {u | ∃ i j, block d m i = u ∧ block d m j = u ∧
    block d m (i + 1) ≠ block d m (j + 1)}

theorem branches_subset : branches d m ⊆ range (block d m) := by
  rintro _ ⟨i, _, rfl, _⟩
  exact mem_range_self i

theorem count_branches (hd : (range d).Finite) (m : ℕ) :
    words d m + (branches d m).ncard ≤ words d (m + 1) := by
  classical
  let U := range (block d m)
  let V := branches d m
  let W := range (block d (m + 1))
  have : Finite U := (finite_blocks hd m).to_subtype
  have : Finite V := ((finite_blocks hd m).subset branches_subset).to_subtype
  have : Finite W := (finite_blocks hd (m + 1)).to_subtype
  choose i hi using (fun u : U => u.property)
  let e (v : V) : U := ⟨v.val, branches_subset v.property⟩
  have hh (v : V) : ∃ j, block d m j = v.val ∧
      block d m (j + 1) ≠ block d m (i (e v) + 1) := by
    obtain ⟨a, b, ha, hb, h⟩ := v.property
    by_cases h' : block d m (a + 1) = block d m (i (e v) + 1)
    · exact ⟨b, hb, fun h'' => h (h'.trans h''.symm)⟩
    exact ⟨a, ha, h'⟩
  choose j hj hj' using hh
  let g : U ⊕ V → W := Sum.elim (fun u => ⟨_, mem_range_self (i u)⟩)
    (fun v => ⟨_, mem_range_self (j v)⟩)
  have he (u : U) (v : V) (h : g (.inl u) = g (.inr v)) : False := by
    have h' : block d (m + 1) (i u) = block d (m + 1) (j v) := congrArg Subtype.val h
    have hu : u = e v := Subtype.ext ((hi u).symm.trans
      ((block_mono h' (Nat.le_succ m)).trans (hj v)))
    exact hj' v (by rw [← hu]; exact (block_succ h').symm)
  have hg : Function.Injective g := by
    rintro (u | v) (u' | v') h
    · have h' : block d (m + 1) (i u) = block d (m + 1) (i u') := congrArg Subtype.val h
      exact congrArg Sum.inl (Subtype.ext ((hi u).symm.trans
        ((block_mono h' (Nat.le_succ m)).trans (hi u'))))
    · exact (he u v' h).elim
    · exact (he u' v h.symm).elim
    · have h' : block d (m + 1) (j v) = block d (m + 1) (j v') := congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext ((hj v).symm.trans
        ((block_mono h' (Nat.le_succ m)).trans (hj v'))))
  have h := Nat.card_le_card_of_injective g hg
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  exact h

theorem words_mono (hd : (range d).Finite) : Monotone (words d) :=
  monotone_nat_of_le_succ fun m =>
    (Nat.le_add_right _ _).trans (count_branches hd m)

theorem few_branches (hd : (range d).Finite) {K : ℕ} (hn : 0 < n)
    (h : words d (4 * n) ≤ K * n) :
    ∃ m, 2 * n ≤ m ∧ m ≤ 4 * n ∧ words d m ≤ K * n ∧ (branches d m).ncard ≤ K := by
  by_contra! h'
  have he (k : ℕ) (hk : k ≤ n) : (K + 1) * k ≤ words d (2 * n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hm : 2 * n + k ≤ 4 * n := by omega
      have hh := h' _ (Nat.le_add_right (2 * n) k) hm ((words_mono hd hm).trans h)
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (Nat.add_le_add (ih (by omega)) hh).trans (count_branches hd _)
  have hk := (he n le_rfl).trans ((words_mono hd (by omega : 2 * n + n ≤ 4 * n)).trans h)
  rw [Nat.succ_mul] at hk
  omega

end FactorComplexity

/-! ### Repetition spreading and linear-complexity growth criteria -/

theorem spread {α : Type} {d : ℕ → α} {t i j n : ℕ} (h : block d t i = block d t j)
    (hij : i < j) (ht : 2 * n ≤ t) :
    ∃ k : ℕ, i + n ≤ k ∧ k ≤ j + n ∧ block d n i = block d n k := by
  let a := j - i
  have ha : i + a = j := by unfold a; omega
  have hp : 0 < a := by omega
  have he (m : ℕ) (hm : m * a ≤ n) : block d n i = block d n (j + m * a) := by
    induction m with
    | zero =>
      simp only [zero_mul, add_zero]
      exact funext fun r => congrFun h ⟨r.val, by omega⟩
    | succ m ih =>
      rw [Nat.succ_mul] at hm ⊢
      rw [ih (by omega)]
      funext r
      have hh := congrFun h ⟨m * a + a + r.val, by omega⟩
      change d (i + (m * a + a + r.val)) = d (j + (m * a + a + r.val)) at hh
      unfold block
      convert hh using 2 <;> omega
  have h₁ := Nat.div_mul_le_self n a
  have h₂ := Nat.lt_div_mul_add (a := n) hp
  exact ⟨_, by show i + n ≤ j + n / a * a; omega, by omega, he _ h₁⟩

theorem complexity_of_first_repetition {d : ℕ → ℤ} (hd : (Set.range d).Finite)
    (hr : ∀ C : ℕ, ∀ᶠ n in atTop, ∀ i j : ℕ, i < j → j ≤ C * n →
      block d n i ≠ block d n j) :
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  obtain ⟨C, hC⟩ := exists_nat_gt r
  filter_upwards [hr C, eventually_gt_atTop 0] with n hn hn'
  let f (i : Fin (C * n + 1)) := block d n i.val
  have hi : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i.val j.val with h' | h' | h'
    · exact (hn _ _ h' (by omega) h).elim
    · exact Fin.ext h'
    · exact (hn _ _ h' (by omega) h.symm).elim
  have hf := finite_blocks hd n
  have hle : (Set.range f).ncard ≤ words d n := by
    apply Set.ncard_le_ncard _ hf
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  rw [Set.ncard_range_of_injective hi, Nat.card_fin] at hle
  apply hC.le.trans
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (show C * n ≤ words d n by omega)

/-- If a monotone counting function `f` fails to satisfy `f(n)/n → ∞`, then for every positive
step `c` there is a constant `K` with `f(c * n) ≤ K * n` infinitely often. -/
theorem few_at_multiples {c : ℕ} (hc : 0 < c) {f : ℕ → ℕ} (hf : Monotone f)
    (h : ¬ Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop atTop) :
    ∃ K : ℕ, ∃ᶠ n in atTop, f (c * n) ≤ K * n := by
  rw [tendsto_atTop, not_forall] at h
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := exists_nat_gt C
  refine ⟨D * (2 * c), frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨n, hn, hh⟩ := frequently_atTop.mp (not_eventually.mp hC) (c * (N + 1))
  have hn' : 0 < n := (Nat.mul_pos hc (Nat.succ_pos N)).trans_le hn
  have he : (f n : ℝ) < D * (n : ℝ) :=
    (div_lt_iff₀ (by positivity)).mp ((lt_of_not_ge hh).trans hD)
  have he' : f n ≤ D * n := by exact_mod_cast he.le
  have hge : N + 1 ≤ n / c := (Nat.le_div_iff_mul_le hc).mpr (by rwa [mul_comm])
  refine ⟨n / c, (Nat.le_succ N).trans hge, ?_⟩
  have h1 : 1 ≤ n / c := (Nat.succ_le_succ (Nat.zero_le N)).trans hge
  have hmod := Nat.lt_div_mul_add (a := n) hc
  have h2 : n ≤ 2 * c * (n / c) := by
    calc
      n ≤ n / c * c + c := hmod.le
      _ = c * (n / c) + c * 1 := by ring
      _ ≤ c * (n / c) + c * (n / c) := Nat.add_le_add_left (Nat.mul_le_mul_left c h1) _
      _ = 2 * c * (n / c) := by ring
  rw [mul_assoc]
  exact (hf (Nat.mul_div_le n c)).trans (he'.trans (Nat.mul_le_mul_left D h2))

theorem few_at_multiples_of_four {f : ℕ → ℕ} (hf : Monotone f)
    (h : ¬ Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop atTop) :
    ∃ K : ℕ, ∃ᶠ n in atTop, f (4 * n) ≤ K * n :=
  few_at_multiples (by decide) hf h

theorem few_blocks_of_not_growth {d : ℕ → ℤ} (hd : (Set.range d).Finite)
    (h : ¬ Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop) :
    ∃ K : ℕ, ∃ᶠ n in atTop, words d (4 * n) ≤ K * n :=
  few_at_multiples_of_four (fun _ _ hle => words_mono hd hle) h

/-! ### Radix-`b` fractional digit blocks -/

def pref (b : ℕ) (x : ℝ) (i : ℕ) : ℤ := ⌊(b : ℝ) ^ i * x⌋

def tail (b : ℕ) (x : ℝ) (i : ℕ) : ℝ := Int.fract ((b : ℝ) ^ i * x)

def code (b : ℕ) (x : ℝ) (t i : ℕ) : ℤ :=
  pref b x (i + t) - (b : ℤ) ^ t * pref b x i

/-- The base-`b` digits after the radix point, numbered from `0`, for any real number `x`. -/
def digit (b : ℕ) (x : ℝ) (i : ℕ) : ℤ := code b x 1 i

section RadixDigits

variable {b n i j : ℕ} {x : ℝ}

theorem tail_bounds (b : ℕ) (x : ℝ) (i : ℕ) : 0 ≤ tail b x i ∧ tail b x i < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem tail_eq (b : ℕ) (x : ℝ) (i : ℕ) :
    tail b x i = (b : ℝ) ^ i * x - (pref b x i : ℝ) := rfl

theorem code_eq (b : ℕ) (x : ℝ) (t i : ℕ) :
    (code b x t i : ℝ) = (b : ℝ) ^ t * tail b x i - tail b x (i + t) := by
  rw [code, tail_eq, tail_eq, pow_add]
  push_cast
  ring

theorem code_bounds (hb : 1 < b) (x : ℝ) (t i : ℕ) :
    0 ≤ code b x t i ∧ code b x t i < (b : ℤ) ^ t := by
  have hp : 0 < (b : ℝ) ^ t := by positivity
  obtain ⟨h, h'⟩ := tail_bounds b x i
  obtain ⟨_, k'⟩ := tail_bounds b x (i + t)
  have hlo : (-1 : ℤ) < code b x t i := by
    suffices (-1 : ℝ) < (code b x t i : ℝ) by exact_mod_cast this
    rw [code_eq]
    linarith [mul_nonneg hp.le h]
  refine ⟨by omega, ?_⟩
  suffices (code b x t i : ℝ) < (b : ℝ) ^ t by exact_mod_cast this
  rw [code_eq]
  linarith [mul_lt_mul_of_pos_left h' hp]

theorem code_of_block (h : block (digit b x) n i = block (digit b x) n j) :
    code b x n i = code b x n j := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h₀ : block (digit b x) n i = block (digit b x) n j :=
      funext fun r => congrFun h r.castSucc
    have h₁ : digit b x (i + n) = digit b x (j + n) := congrFun h (Fin.last n)
    have he (k : ℕ) : code b x (n + 1) k = b * code b x n k + digit b x (k + n) := by
      simp only [digit, code, ← Nat.add_assoc, pow_succ]
      ring
    rw [he, he, ih h₀, h₁]

theorem tail_close (hb : 1 < b) (h : block (digit b x) n i = block (digit b x) n j) :
    |tail b x j - tail b x i| ≤ ((b : ℝ) ^ n)⁻¹ := by
  have he := congrArg (Int.cast : ℤ → ℝ) (code_of_block h)
  rw [code_eq, code_eq] at he
  have h₁ := tail_bounds b x (i + n)
  have h₂ := tail_bounds b x (j + n)
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm,
    ← abs_of_pos (show 0 < (b : ℝ) ^ n by positivity), ← abs_mul, abs_le]
  constructor <;> linarith

theorem code_add (b : ℕ) (x : ℝ) (i s t : ℕ) :
    code b x (s + t) i = (b : ℤ) ^ t * code b x s i + code b x t (i + s) := by
  simp only [code, add_assoc, pow_add]
  ring

theorem digit_bounds (hb : 1 < b) (x : ℝ) (i : ℕ) :
    0 ≤ digit b x i ∧ digit b x i < (b : ℤ) := by
  simpa only [digit, pow_one] using code_bounds hb x 1 i

def digitFin (hb : 1 < b) (x : ℝ) (i : ℕ) : Fin b :=
  ⟨(digit b x i).toNat, by have := digit_bounds hb x i; omega⟩

theorem digitFin_eq (hb : 1 < b) (x : ℝ) (i : ℕ) :
    ((digitFin hb x i).val : ℤ) = digit b x i := Int.toNat_of_nonneg (digit_bounds hb x i).1

theorem finite_digits (hb : 1 < b) (x : ℝ) : (Set.range (digit b x)).Finite := by
  apply (Set.finite_Ico (0 : ℤ) b).subset
  rintro _ ⟨i, rfl⟩
  simpa only [digit, Set.mem_Ico, pow_one] using code_bounds hb x 1 i

/-- Subword complexity of the base-`b` fractional expansion of `x`. -/
def complexity (b : ℕ) (x : ℝ) (n : ℕ) : ℕ := words (digit b x) n

theorem few_words_of_not_growth (hb : 1 < b)
    (h : ¬ Tendsto (fun n : ℕ => (complexity b x n : ℝ) / n) atTop atTop) :
    ∃ K : ℕ, ∃ᶠ n in atTop, complexity b x (4 * n) ≤ K * n :=
  few_blocks_of_not_growth (finite_digits hb x) h

/-- Uniform linear factor complexity `complexity b x n ≤ K * n` in base `b`. -/
def LinearBound (b : ℕ) (x : ℝ) (K : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → complexity b x n ≤ K * n

end RadixDigits

/-! ### Finite comparison words and dyadic error windows -/

section PrefixAndDyadic

open Finset

variable {b K N J A R : ℕ} {d : ℕ → ℤ}

/-- Linear factor complexity tested only within the length-`N` prefix of `d`. -/
def PrefixBound (d : ℕ → ℤ) (N K : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → #((range (N + 1 - n)).image (block d n)) ≤ K * n

private theorem prepend (hb : 1 < b) (e : ℤ) (he : 0 ≤ e ∧ e < (b : ℤ))
    (y : ℝ) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∃ z ∈ Set.Ico (0 : ℝ) 1, digit b z 0 = e ∧ ∀ i, digit b z (i + 1) = digit b y i := by
  let z := ((e : ℝ) + y) / b
  have hp : (0 : ℝ) < b := by positivity
  have hz : z ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg (by exact_mod_cast he.1) hy.1) hp.le,
      (div_lt_iff₀ hp).mpr ?_⟩
    rw [one_mul]
    exact (add_lt_add_right hy.2 _).trans_le (by exact_mod_cast he.2)
  have heq (i : ℕ) : pref b z (i + 1) = (b : ℤ) ^ i * e + pref b y i := by
    have hh : (b : ℝ) ^ (i + 1) * z = (((b : ℤ) ^ i * e : ℤ) : ℝ) + (b : ℝ) ^ i * y := by
      unfold z
      push_cast
      rw [pow_succ]
      field_simp
    rw [pref, hh, Int.floor_intCast_add]
    rfl
  refine ⟨z, hz, ?_, fun i => ?_⟩
  · rw [digit, code, heq 0]
    simp [pref, Int.floor_eq_zero_iff.mpr hz, Int.floor_eq_zero_iff.mpr hy]
  · rw [digit, code, heq, heq, digit, code, pow_succ]
    ring

private theorem terminating (hb : 1 < b) (hd : ∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) :
    ∃ y ∈ Set.Ico (0 : ℝ) 1, ∀ i, digit b y i = if i < N then d i else 0 := by
  induction N generalizing d with
  | zero => exact ⟨0, ⟨le_rfl, zero_lt_one⟩, fun i => by simp [digit, code, pref]⟩
  | succ N ih =>
    obtain ⟨y, hy, he⟩ := ih (d := fun i => d (i + 1)) (fun i hi => hd _ (by omega))
    obtain ⟨z, hz, hz₀, hz'⟩ := prepend hb (d 0) (hd _ (by omega)) y hy
    refine ⟨z, hz, ?_⟩
    rintro (_ | i)
    · simpa only [Nat.zero_lt_succ, ite_true] using hz₀
    · simp only [hz', he, Nat.succ_lt_succ_iff]

/-- Padding a length-`N` word by a constant letter adds at most `n` length-`n` factors. -/
theorem PrefixBound.padded (h : PrefixBound d N K) {e : ℕ → ℤ} {a : ℤ}
    (he : ∀ i, e i = if i < N then d i else a) :
    ∀ n : ℕ, 0 < n → words e n ≤ (K + 1) * n := by
  intro n hn
  let A := (range (N + 1 - n)).image (block d n)
  let B := (Ico (N + 1 - n) (N + 1)).image (block e n)
  have hs : Set.range (block e n) ⊆ ((A ∪ B : Finset _) : Set _) := by
    rintro _ ⟨i, rfl⟩
    apply mem_union.mpr
    by_cases hi : i + n ≤ N
    · left
      refine mem_image.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
      funext r
      exact ((he _).trans (ite_eq_left (show i + r.val < N by omega))).symm
    · right
      refine mem_image.mpr ⟨min i N, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      by_cases hi' : i ≤ N
      · rw [min_eq_left hi']
      funext r
      unfold block
      rw [he, he, ite_eq_right (by omega), ite_eq_right (by omega)]
  apply (Set.ncard_le_ncard hs (finite_toSet _)).trans
  rw [Set.ncard_coe_finset, add_mul, one_mul]
  have hB : #B ≤ n := card_image_le.trans (by rw [Nat.card_Ico]; omega)
  exact (card_union_le A B).trans (Nat.add_le_add (h n hn) hB)

theorem PrefixBound.extend (h : PrefixBound d N K) (hb : 1 < b)
    (hd : ∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) :
    ∃ y : ℝ, LinearBound b y (K + 1) ∧ ∀ i < N, digit b y i = d i := by
  obtain ⟨y, -, he⟩ := terminating hb hd
  refine ⟨y, ?_, fun i hi => by rw [he, ite_eq_left hi]⟩
  exact h.padded he

private theorem choose_window (G : ℕ → ℕ) (hg : Monotone G)
    (hJ : 4 * (A + 1) ≤ J) (hG : G (2 ^ J) ≤ R * (J + 1)) :
    ∃ t : ℕ, A ≤ t ∧ ∀ j ≤ t, G (2 ^ (t + j)) ≤ G (2 ^ t) + (R + 1) * 8 * j := by
  let L := (R + 1) * 8
  let F (t : ℕ) : ℤ := G (2 ^ t) - (L : ℤ) * t
  obtain ⟨t, ht, hm⟩ := exists_max_image (Icc A J) F ⟨A, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨hat, htj⟩ := mem_Icc.mp ht
  have cmp (i : ℕ) (hi : A ≤ i) (hi' : i ≤ J) :
      G (2 ^ i) + L * t ≤ G (2 ^ t) + L * i := by
    have hh := hm i (mem_Icc.mpr ⟨hi, hi'⟩)
    unfold F at hh
    have hh' : (G (2 ^ i) : ℤ) + (L : ℤ) * t ≤ (G (2 ^ t) : ℤ) + (L : ℤ) * i := by omega
    exact_mod_cast hh'
  have hh : (R + 1) * (8 * t) ≤ (R + 1) * (J + 1 + 8 * A) := by
    rw [← mul_assoc, mul_add, ← mul_assoc]
    exact (Nat.le_add_left _ _).trans ((cmp A le_rfl (by omega)).trans
      (Nat.add_le_add_right ((hg (Nat.pow_le_pow_right (by decide) htj)).trans
        (hG.trans (Nat.mul_le_mul_right _ (Nat.le_succ R)))) _))
  have ht' := Nat.le_of_mul_le_mul_left hh (Nat.succ_pos R)
  refine ⟨t, hat, fun j hj => ?_⟩
  have hc := cmp (t + j) (by omega) (by omega)
  rw [mul_add] at hc
  change G (2 ^ (t + j)) ≤ G (2 ^ t) + L * j
  omega

private theorem log_bound (hN : 0 < N) : Real.log N ≤ (Nat.log 2 N : ℝ) + 1 := by
  have ht : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hh := Real.log_le_log (by positivity) ht
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity)
    ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)))

/-- From a logarithmic horizon bound `G N ≤ R log N` on a monotone cost `G`, extract a dyadic
scale `n ≥ A` with linearly bounded increments `G (2^j * n) ≤ G n + 8 (R + 1) j`
for all `2^j ≤ n`. -/
theorem dyadic_window (G : ℕ → ℕ) (hg : Monotone G)
    (h : (G N : ℝ) ≤ (R : ℝ) * Real.log N) (hN : 2 ^ (4 * (A + 1)) ≤ N) :
    ∃ n : ℕ, A ≤ n ∧ ∀ j : ℕ, 2 ^ j ≤ n →
      G (2 ^ j * n) ≤ G n + (R + 1) * 8 * j := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h₀ : G N ≤ R * (Nat.log 2 N + 1) := by
    have hh := h.trans (mul_le_mul_of_nonneg_left (log_bound hn) (Nat.cast_nonneg _))
    exact_mod_cast hh
  obtain ⟨t, ht, he⟩ := choose_window G hg (Nat.le_log_of_pow_le (by decide : 1 < 2) hN)
    ((hg (Nat.pow_log_le_self _ hn.ne')).trans h₀)
  refine ⟨2 ^ t, ht.trans Nat.lt_two_pow_self.le, fun j hj => ?_⟩
  have hj' := Nat.le_log_of_pow_le (by decide : 1 < 2) hj
  rw [Nat.log_pow (by decide : 1 < 2)] at hj'
  rw [mul_comm, ← pow_add]
  exact he j hj'

end PrefixAndDyadic

/-! ### Finite `q`-kernel automatic sequences -/

section AutomaticSequences

open Set

variable {b q n k : ℕ} {x : ℝ} {d : ℕ → ℤ}

/-- The `q`-kernel `{i ↦ d (q^k * i + r) | r < q^k}` of an infinite sequence `d`. -/
def kernel (q : ℕ) (d : ℕ → ℤ) : Set (ℕ → ℤ) :=
  {f | ∃ k r : ℕ, r < q ^ k ∧ ∀ i, f i = d (q ^ k * i + r)}

/-- A sequence is `q`-automatic if its `q`-kernel is finite. -/
def IsAutomatic (q : ℕ) (d : ℕ → ℤ) : Prop := (kernel q d).Finite

theorem IsAutomatic.finite_range (h : IsAutomatic q d) (hq : 1 < q) :
    (range d).Finite := by
  apply (h.image (fun f => f 0)).subset
  rintro _ ⟨i, rfl⟩
  let k := Nat.log q i + 1
  exact ⟨fun a => d (q ^ k * a + i), ⟨k, i, Nat.lt_pow_succ_log_self hq i, fun _ => rfl⟩,
    by simp⟩

private def record (q : ℕ) (d : ℕ → ℤ) (i : ℕ) (f : kernel q d) : range d :=
  ⟨f.val i, by
    obtain ⟨_, _, -, he⟩ := f.property
    exact ⟨_, (he i).symm⟩⟩

private theorem read_record {i j r : ℕ}
    (h : record q d i = record q d j) (hr : r < q ^ k) :
    d (q ^ k * i + r) = d (q ^ k * j + r) := by
  let f : kernel q d := ⟨fun a => d (q ^ k * a + r), k, r, hr, fun _ => rfl⟩
  exact congrArg Subtype.val (congrFun h f)

private theorem aligned {i j : ℕ} (hn : n ≤ q ^ k)
    (hr : i % q ^ k = j % q ^ k) (h₀ : record q d (i / q ^ k) = record q d (j / q ^ k))
    (h₁ : record q d (i / q ^ k + 1) = record q d (j / q ^ k + 1)) :
    block d n i = block d n j := by
  funext r
  let t := q ^ k
  have ht : 0 < t := r.val.zero_le.trans_lt (r.isLt.trans_le hn)
  have im := Nat.mod_lt i ht
  have idiv := Nat.div_add_mod i t
  have jdiv := Nat.div_add_mod j t
  change i % t = j % t at hr
  change n ≤ t at hn
  by_cases hs : i % t + r.val < t
  · have he := read_record (k := k) h₀ hs
    change d (t * (i / t) + _) = d (t * (j / t) + _) at he
    unfold block
    convert he using 2 <;> omega
  · have he := read_record (k := k) h₁ (show i % t + r.val - t < t by omega)
    rw [Nat.mul_succ, Nat.mul_succ] at he
    change d (t * (i / t) + t + _) = d (t * (j / t) + t + _) at he
    unfold block
    convert he using 2 <;> omega

private theorem aligned_count (hq : 1 < q) (h : IsAutomatic q d)
    (hn : n ≤ q ^ k) (ht : 0 < q ^ k) :
    words d n ≤ q ^ k * ((range d).ncard ^ (kernel q d).ncard) ^ 2 := by
  let E := kernel q d
  have : Finite E := h.to_subtype
  have : Finite (range d) := (h.finite_range hq).to_subtype
  let key (i : ℕ) : Fin (q ^ k) × (E → range d) × (E → range d) :=
    (⟨_, Nat.mod_lt i ht⟩, record q d (i / q ^ k), record q d (i / q ^ k + 1))
  have hf : (block d n).FactorsThrough key := by
    intro i j hij
    exact aligned hn (congrArg (fun a => a.1.val) hij)
      (congrArg (fun a => a.2.1) hij) (congrArg (fun a => a.2.2) hij)
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).mp hf
  unfold words
  rw [hg, range_comp]
  apply le_trans Set.ncard_image_le
  apply (Set.ncard_le_card _).trans
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fun, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, sq]

theorem IsAutomatic.words_le (h : IsAutomatic q d) (hq : 1 < q) (n : ℕ) (hn : 0 < n) :
    words d n ≤ q * ((range d).ncard ^ (kernel q d).ncard) ^ 2 * n := by
  have hl := Nat.lt_pow_succ_log_self hq n
  apply (aligned_count hq h hl.le (hn.trans hl)).trans
  rw [pow_succ', mul_right_comm q _ n]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne'))

/-- Explicit linear factor-complexity bound for a `q`-automatic base-`b` expansion. -/
theorem IsAutomatic.linearBound (h : IsAutomatic q (digit b x)) (hq : 1 < q) (hb : 1 < b) :
    LinearBound b x (q * (b ^ (kernel q (digit b x)).ncard) ^ 2) := by
  have hm : (range (digit b x)).ncard ≤ b := by
    let f (z : range (digit b x)) := digitFin hb x z.property.choose
    have he (z : range (digit b x)) : ((f z).val : ℤ) = z.val :=
      (digitFin_eq hb x _).trans z.property.choose_spec
    have hi : Function.Injective f := by
      intro i j hij
      exact Subtype.ext (by rw [← he i, ← he j, hij])
    simpa [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hi
  intro n hn
  apply (h.words_le hq n hn).trans
  gcongr

end AutomaticSequences

end TruthMines.Core.Combinatorics.Words
