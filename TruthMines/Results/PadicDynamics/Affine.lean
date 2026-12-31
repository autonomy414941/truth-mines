module

public import TruthMines.Core.Combinatorics.Words.FiniteAlphabet
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Sequences

/-!
# Affine branches and their products

A word of length m starting at i represents the composition
`z ↦ part i m + ratio i m * z`. The two coefficients have height
O(m), while the linear coefficient remains an S-unit.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith Core.Combinatorics.Words Filter Real Finset
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K : Type} [Field K] (r t : ℤ → K) (d : ℕ → ℤ)

def ratio (i m : ℕ) := ∏ j ∈ range m, r (d (i+j))

def part (i m : ℕ) := ∑ j ∈ range m, ratio r d i j * t (d (i+j))

@[simp] theorem ratio_zero (i : ℕ) : ratio r d i 0 = 1 := by simp [ratio]
@[simp] theorem part_zero (i : ℕ) : part r t d i 0 = 0 := by simp [part]

theorem ratio_add (i m k : ℕ) :
    ratio r d i (m+k) = ratio r d i m * ratio r d (i+m) k := by
  simp only [ratio, prod_range_add, add_assoc]

theorem part_add (i m k : ℕ) :
    part r t d i (m+k) = part r t d i m + ratio r d i m * part r t d (i+m) k := by
  simp only [part, sum_range_add, mul_sum, ratio_add, mul_assoc, add_assoc]

theorem ratio_step (i m : ℕ) :
    ratio r d i (m+1) = r (d i) * ratio r d (i+1) m := by
  rw [add_comm m, ratio_add]
  simp [ratio]

theorem part_step (i m : ℕ) :
    part r t d i (m+1) = t (d i) + r (d i) * part r t d (i+1) m := by
  rw [add_comm m, part_add]
  simp [part,ratio]

theorem part_last (i m : ℕ) :
    part r t d i (m+1) = part r t d i m + ratio r d i m * t (d (i+m)) := by
  rw [part, sum_range_succ,part]

variable {d} {i j m : ℕ}

theorem ratio_eq (h : block d m i = block d m j) : ratio r d i m = ratio r d j m := by
  refine prod_congr rfl fun k hk => congrArg r ?_
  exact congrFun h ⟨k, mem_range.mp hk⟩

theorem part_eq (h : block d m i = block d m j) : part r t d i m = part r t d j m := by
  refine sum_congr rfl fun k hk => ?_
  have h' : d (i+k) = d (j+k) := congrFun h ⟨k, mem_range.mp hk⟩
  rw [h',ratio_eq r (block_mono h (mem_range.mp hk).le)]

variable [NumberField K] {r t} {v : Place K} {y : ℕ → K}

/-- The branches contract at `v` as maps from the next state to the present state. -/
structure Orbit (v : Place K) (r t : ℤ → K) (d : ℕ → ℤ) (y : ℕ → K) : Prop where
  finite : (Set.range d).Finite
  step : ∀ i, y i = t (d i) + r (d i) * y (i+1)
  unit : ∀ i, v.abv (y i) ≤ 1
  nonzero : ∀ i, r (d i) ≠ 0
  contracts : ∃ c : ℝ, 0 < c ∧ ∀ i, v.abv (r (d i)) ≤ exp (-c)

namespace Orbit

theorem read (h : Orbit v r t d y) (i m : ℕ) :
    y i = part r t d i m + ratio r d i m * y (i+m) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [part_step, ratio_step, h.step i, ih (i+1), show i+(m+1) = i+1+m by omega]
    ring

theorem accuracy (h : Orbit v r t d y) :
    ∃ c : ℝ, 0 < c ∧ ∀ i m, v.abv (ratio r d i m) ≤ exp (-(c * m)) := by
  obtain ⟨c,hc,hr⟩ := h.contracts
  refine ⟨c,hc,fun i m => ?_⟩
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [ratio_step,map_mul]
    refine (mul_le_mul (hr i) (ih (i+1)) (v.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,Nat.cast_succ,show -c + -(c*m) = -(c * (m + 1)) by ring]

theorem ratio_ne (h : Orbit v r t d y) (i : ℕ) {m : ℕ} (hm : 0 < m) :
    ratio r d i m ≠ 1 := by
  obtain ⟨c,hc,hr⟩ := h.accuracy
  have he := (hr i m).trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos
    (mul_pos hc (Nat.cast_pos.mpr hm))))
  exact fun h => he.ne (by rw [h,map_one])

theorem budget (h : Orbit v r t d y) :
    ∃ C : ℝ, 0 ≤ C ∧ log 2 ≤ C ∧ ∀ i m,
      height (part r t d i m) ≤ C * m ∧ height (ratio r d i m) ≤ C * m := by
  obtain ⟨B,hB,hb⟩ := TruthMines.Core.Combinatorics.Words.letter_bound h.finite
    (fun a => height (t a) + height (r a))
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  let C := log 2 + B
  refine ⟨C,add_nonneg hl hB,le_add_of_nonneg_right hB,fun i m => ?_⟩
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hc : C = log 2 + B := rfl
    rw [part_step,ratio_step,Nat.cast_succ,mul_add,mul_one]
    constructor
    · apply (height_add_le ..).trans
      linarith only [hc,hb i,(ih (i+1)).1,height_mul_le (r (d i)) (part r t d (i+1) m)]
    · apply (height_mul_le ..).trans
      linarith only [hc,hb i,(ih (i+1)).2,height_nonneg (t (d i)),hl]

theorem shift [Sampling] (h : Orbit v r t d y) {τ m : ℕ → ℕ} {L : ℕ}
    (hm : ∀ᶠ n in along, m n ≤ L*n) : (fun n => ratio r d (τ n) (m n)) ∈ shifts K := by
  obtain ⟨C,hC,-,hb⟩ := h.budget
  refine ⟨moderate_iff.mpr ⟨C*L+1,by positivity,?_⟩,fun n => prod_ne_zero_iff.mpr fun _ _ => h.nonzero _,?_⟩
  · filter_upwards [hm] with n hn
    refine (hb (τ n) (m n)).2.trans ?_
    rw [add_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hC).trans
      (le_add_of_nonneg_right (by positivity))
  · let : Fintype (Set.range d) := h.finite.fintype
    have hz (a : Set.range d) : r a ≠ 0 := by
      obtain ⟨_,i,rfl⟩ := a
      exact h.nonzero i
    filter_upwards [eventually_all.mpr fun a => Place.eventually_one (hz a)] with w hw n
    rw [ratio,map_prod]
    exact prod_eq_one fun j _ => hw ⟨_,Set.mem_range_self _⟩

end Orbit

end TruthMines.PadicDynamics
