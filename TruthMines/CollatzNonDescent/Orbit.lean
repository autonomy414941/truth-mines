module

public import TruthMines.CollatzNonDescent.Prices
public import Mathlib.Data.Nat.ModEq

/-!
# Parity coding and displacement for the shortcut Collatz map

We use the classical parity bijection and affine iteration formula of
Terras. The additive error after division by the power of three costs
at most the length of the window provided the orbit has not descended
and the starting value is at least that length.
-/

@[expose] public section

namespace TruthMines.CollatzNonDescent

open Finset Function

/-- One step, including the first halving on odd inputs. -/
def T (n : ℕ) := if n % 2 = 0 then n / 2 else (3*n+1)/2

def Survives (m n : ℕ) : Prop := ∀ i ≤ m, n ≤ T^[i] n

theorem Survives.mono {m n l : ℕ} (h : Survives m n) (hl : l ≤ m) :
    Survives l n := fun i hi ↦ h i (hi.trans hl)

def bit (n : ℕ) := decide (n % 2 = 1)

def word (k n : ℕ) : Word k := fun i ↦ bit (T^[i.val] n)

def count (k n : ℕ) := ones (word k n)

theorem count_le (k n : ℕ) : count k n ≤ k := by
  unfold count ones
  simpa using sum_le_card_nsmul univ _ 1 (fun i _ ↦
    show digit (word k n i) ≤ 1 by unfold digit; split <;> decide)

theorem count_range (k n : ℕ) :
    count k n = ∑ i ∈ range k, digit (bit (T^[i] n)) :=
  Fin.sum_univ_eq_sum_range (fun i ↦ digit (bit (T^[i] n))) k

theorem count_add (k b n : ℕ) :
    count (k+b) n = count k n + count b (T^[k] n) := by
  rw [count_range,count_range,count_range,sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [add_comm,iterate_add_apply]

private theorem step_affine (n : ℕ) :
    2*T n = 3^digit (bit n) * n + digit (bit n) := by
  unfold T bit digit
  by_cases hn : n % 2 = 0
  · simp [hn]; omega
  · simp [show n%2 = 1 by omega]; omega

private theorem parity_step {x y k : ℕ} :
    x ≡ y [MOD 2^(k+1)] ↔ bit x = bit y ∧ T x ≡ T y [MOD 2^k] := by
  have he : bit x = bit y ↔ x ≡ y [MOD 2] := by
    unfold bit Nat.ModEq
    simp
    omega
  rw [pow_succ']
  constructor
  · intro h
    have hu := he.mpr (h.of_dvd (dvd_mul_right ..))
    refine ⟨hu,Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) ?_⟩
    rw [step_affine,step_affine,hu]
    exact (h.mul_left _).add_right _
  · rintro ⟨hu,h⟩
    have hm := h.mul_left' 2
    rw [step_affine,step_affine,hu] at hm
    have hc : Nat.Coprime (2*2^k) (3^digit (bit y)) := by
      rw [← pow_succ']
      exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    exact Nat.ModEq.cancel_left_of_coprime hc (hm.add_right_cancel' _)

theorem prefix_iff (k x y : ℕ) :
    (∀ i < k, bit (T^[i] x) = bit (T^[i] y)) ↔ x ≡ y [MOD 2^k] := by
  induction k generalizing x y with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    rw [parity_step,← ih]
    constructor
    · intro h
      exact ⟨h 0 (Nat.zero_lt_succ _),fun i hi ↦ h (i+1) (Nat.succ_lt_succ hi)⟩
    · rintro ⟨h₀,h⟩ (_|i) hi
      · exact h₀
      · exact h i (Nat.lt_of_succ_lt_succ hi)

theorem word_iff {k x y : ℕ} : word k x = word k y ↔ x ≡ y [MOD 2^k] := by
  rw [← prefix_iff]
  exact ⟨fun h i hi ↦ congrFun h ⟨i,hi⟩,fun h ↦ funext fun i ↦ h _ i.isLt⟩

theorem append_iff {r b x y : ℕ} (h : word r x = word r y) :
    word b (T^[r] x) = word b (T^[r] y) ↔ x ≡ y [MOD 2^(r+b)] := by
  rw [word_iff,← prefix_iff,← prefix_iff]
  have h₀ := (prefix_iff r x y).mpr (word_iff.mp h)
  constructor
  · intro ht i hi
    rcases lt_or_ge i r with h'|h'
    · exact h₀ _ h'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [add_comm,iterate_add_apply,iterate_add_apply]
    exact ht _ (by omega)
  · intro ht i hi
    simpa only [iterate_add_apply] using ht (i+r) (by omega)

theorem word_injective {k : ℕ} : Set.InjOn (word k) {x | x < 2^k} :=
  fun _ hx _ hy he ↦ (word_iff.mp he).eq_of_lt_of_lt hx hy

/-- Affine estimate in the original coordinates, with no exponential
loss in the bound on the displacement. -/
theorem affine {k n : ℕ} (h : Survives k n) (hn : k ≤ n) :
    3^count k n * n ≤ 2^k * T^[k] n ∧
    2^k * T^[k] n ≤ 3^count k n * (n+k) := by
  induction k with
  | zero => simp [count_range]
  | succ k ih =>
    obtain ⟨hl,hu⟩ := ih (h.mono (Nat.le_succ k)) (by omega)
    have hpow : 2^k ≤ 2*3^count k n := by
      apply le_of_mul_le_mul_right _ (by omega : 0 < n)
      calc
        _ ≤ 2^k * T^[k] n := Nat.mul_le_mul_left _ (h k (Nat.le_succ _))
        _ ≤ _ := hu
        _ ≤ 3^count k n * (2*n) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have he : count (k+1) n = count k n + digit (bit (T^[k] n)) := by
      rw [count_range,sum_range_succ,← count_range]
    rw [he,pow_add,pow_succ (2:ℕ),mul_assoc (2^k) 2,iterate_succ_apply',step_affine]
    cases hb : bit (T^[k] n) <;> simp only [digit,Bool.false_eq_true,ite_false,ite_true,
      pow_zero,pow_one,one_mul,mul_one,add_zero] <;> constructor <;>
        linarith only [hl,hu,hpow,Nat.zero_le (2^k),Nat.zero_le (3^count k n)]

theorem slope {k n : ℕ} (h : Survives k n) (hn : k ≤ n) (hp : 0 < n) :
    2^k ≤ 2*3^count k n := by
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ 2^k * T^[k] n := Nat.mul_le_mul_left _ (h _ le_rfl)
    _ ≤ _ := (affine h hn).2
    _ ≤ 3^count k n * (2*n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end TruthMines.CollatzNonDescent
