module

public import TruthMines.Results.SevenTermProgressions.LinearCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction of a linear row to the finite certificate

Write 12 times the initial value and step as a multiple of 12 periods,
a cell index times the period, and a remainder. The latter two remainders
generate at most one new carry at each position.
-/

@[expose] public section

namespace TruthMines.Results.SevenTermProgressions.LinearTest

def idx (p x : ℤ) := (12*x / p % 12).toNat

def Valid (p x : ℤ) : Prop :=
  idx p x < 9 ∧ p ≤ 10000*(12*x % p) ∧ p ≤ 10000*(p - 12*x % p)

variable {a b k : ℕ} {p u v z w : ℤ} {f : Seq}

private theorem bits (n : ℕ) (c : Seq) (hc : c 0 = 0)
    (hs : ∀ i, c i ≤ c (i+1) ∧ c (i+1) ≤ c i + 1) :
    ∃ k < 2^n, ∀ i ≤ n, c i = carry k i := by
  induction n generalizing c with
  | zero =>
    exact ⟨0, by decide, fun i hi => by rw [show i = 0 by omega, hc, carry]; rfl⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih (fun i => c (i+1) - c 1) (by simp) (fun i => by
      have hh := hs (i+1)
      omega)
    have hh : c 0 ≤ c 1 ∧ c 1 ≤ c 0 + 1 := hs 0
    refine ⟨2*k + (c 1).toNat, by rw [pow_succ]; omega, ?_⟩
    rintro (_|i) hi
    · simpa [carry]
    have h' := h i (by omega)
    rw [carry, show (2*k + (c 1).toNat)/2 = k by omega,
      show (2*k + (c 1).toNat)%2 = (c 1).toNat by omega]
    omega

private theorem formula (hp : Linear f) (i : ℕ) (hi : i < 7) :
    f i = f 0 + i*(f 1 - f 0) := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more i ih ih' =>
    have h := hp i (by omega)
    unfold d2 at h
    rw [ih (by omega), ih' (by omega)] at h
    push_cast at h ⊢
    linear_combination h

/-- Decomposition of all seven quotient and remainder pairs. -/
def Parts (p : ℤ) (f : Seq) (a b k : ℕ) (z w u v : ℤ) : Prop :=
  ∀ i < 7, 12*f i / p = 12*(z+i*w) + cell a b k i ∧
    12*f i % p = u+i*v-p*carry k i

theorem decompose (hp : 0 < p) (hf : Linear f) (ha : idx p (f 0) < 9) :
    ∃ a b k : ℕ, ∃ z w u v : ℤ, a < 9 ∧ b < 12 ∧ k < 64 ∧ Parts p f a b k z w u v := by
  let x := f 0
  let y := f 1 - f 0
  let z := 12*x / p / 12
  let w := 12*y / p / 12
  let a := idx p x
  let b := idx p y
  let u := 12*x % p
  let v := 12*y % p
  have Eu : u + p*(12*z+a) = 12*x := by
    have e : 12*z + a = 12*x/p := by unfold z a idx; omega
    rw [e]
    exact Int.emod_add_mul_ediv _ _
  have Ev : v + p*(12*w+b) = 12*y := by
    have e : 12*w + b = 12*y/p := by unfold w b idx; omega
    rw [e]
    exact Int.emod_add_mul_ediv _ _
  have hu₀ : 0 ≤ u := Int.emod_nonneg _ hp.ne'
  have hu₁ : u < p := Int.emod_lt_of_pos _ hp
  have hv₀ : 0 ≤ v := Int.emod_nonneg _ hp.ne'
  have hv₁ : v < p := Int.emod_lt_of_pos _ hp
  let c : Seq := fun i => (u+i*v)/p
  have hc : c 0 = 0 := by simpa [c] using Int.ediv_eq_zero_of_lt hu₀ hu₁
  have hs (i : ℕ) : c i ≤ c (i+1) ∧ c (i+1) ≤ c i + 1 := by
    simp only [c, Nat.cast_add, Nat.cast_one]
    constructor
    · exact Int.ediv_le_ediv hp (by linarith)
    · apply (Int.ediv_le_iff_le_mul hp).mpr
      linarith [Int.ediv_mul_add_emod (u+i*v) p, Int.emod_lt_of_pos (u+i*v) hp]
  obtain ⟨k,hk,h⟩ := bits 6 c hc hs
  refine ⟨a,b,k,z,w,u,v,ha,by unfold b idx; omega,hk,?_⟩
  intro i hi
  have he : u + i*v + p*(12*(z+i*w) + ((a : ℤ)+i*b)) = 12*f i := by
    rw [formula hf i hi]
    change _ = 12*(x+i*y)
    linear_combination Eu + i*Ev
  rw [← he, Int.add_mul_ediv_left _ _ hp.ne', Int.add_mul_emod_self_left]
  have hc' : (u+i*v)/p = carry k i := h i (by omega)
  rw [Int.emod_def, hc']
  simp only [cell, Nat.cast_add, Nat.cast_mul]
  exact ⟨by ring, trivial⟩

theorem Parts.index (h : Parts p f a b k z w u v) (i : ℕ) (hi : i < 7) :
    idx p (f i) = label a b k i := by
  unfold idx label
  rw [(h i hi).1]
  omega

private theorem half_eq (hp : 0 < p) (h : Parts p f a b k z w u v)
    (i : ℕ) (hi : i < 7) :
    6*f i % p = 6*f i - p*(6*(z+i*w) + half a b k i) := by
  have e : 6*f i / p = 12*f i / p / 2 := by
    rw [Int.ediv_ediv, ite_eq_right (by omega), sub_zero,
      show 12*f i = 6*f i*2 by ring, Int.mul_ediv_mul_of_pos_left _ _ (by decide)]
  rw [Int.emod_def, e, (h i hi).1]
  unfold half
  congr 2
  omega

theorem Parts.lift (hp : 0 < p) (hf : Linear f) (h : Parts p f a b k z w u v)
    (ha : affine a b k = true) : Linear (fun i => 6*f i % p) := by
  simp only [affine, List.all_eq_true, List.mem_range, beq_iff_eq] at ha
  have he (i : ℕ) (hi : i < 7) :
      6*f i % p = 6*f i - p*(6*(z+i*w) +
        ((half a b k 0 : ℤ) + i*((half a b k 1 : ℤ) - half a b k 0))) := by
    rw [half_eq hp h i hi]
    have eq := congrArg (fun x : ℕ => (x : ℤ)) (ha i hi)
    push_cast at eq
    congr 3
    linarith
  intro i hi
  simp only [d2, he i (by omega), he (i+1) (by omega), he (i+2) (by omega)]
  have g := hf i hi
  unfold d2 at g
  push_cast
  linear_combination 6 * g

end TruthMines.Results.SevenTermProgressions.LinearTest
