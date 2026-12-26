module

public import TruthMines.Results.FixedOrderBases.IntegerDirections
public import TruthMines.Results.FixedOrderBases.Layers
public import TruthMines.Results.CyclicTripleBasis.Digit

/-! # Near-bijective linear rows and bounded carries -/

@[expose] public section

open Finset Matrix TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T : Type} {h C R N : ℕ}

abbrev Rows (p : Fin h → ℕ) := (j : Fin h) → ZMod (p j)

def point (p : Fin h → ℕ) (d : T → Fin h → ℤ) (i : T) (x : Fin N) : Rows p :=
  fun j => ((dig x * d i j : ℤ) : ZMod (p j))

theorem point_inj (s : Scale C R) {p : Fin h → ℕ} (hp : ∀ i, s.PrimeRow (p i))
    (d : T → Fin h → ℤ) (f : Fin h ↪ T) (hd : (columns d f).det ≠ 0)
    (hc : complexity (columns d f) ≤ C) :
    Function.Injective (total (point (N := s.N) p d) f) := by
  intro x y he
  have hh : (fun i => delta (x i) (y i)) = 0 := by
    apply s.decode (columns d f) hd hc p (fun j => Or.inl (hp j).row) _
      (fun i => delta_small _ _)
    intro j
    change (p j : ℤ) ∣ ∑ i, d (f i) j * (dig (x i) - dig (y i))
    simp_rw [mul_sub, sum_sub_distrib]
    apply cast_diff_dvd
    have := congrFun he j
    simpa only [total, Finset.sum_apply, point, Int.cast_sum, mul_comm (dig _) _] using this
  exact funext fun i => delta_zero.mp (congrFun hh i)

/-- Signed carry code. -/
def carryValue (B : ℕ) (k : Fin (2 * B + 1)) : ℤ := k.val - (B : ℤ)

lemma carry_exists {B m : ℕ} (hm : 0 < m) (x : ℤ) (hx : |x| ≤ (B : ℤ) * m)
    (hd : (m : ℤ) ∣ x) : ∃ k : Fin (2 * B + 1), x = m * carryValue B k := by
  obtain ⟨z, rfl⟩ := hd
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m), mul_comm (B : ℤ)] at hx
  have hz := le_of_mul_le_mul_left hx (show 0 < (m : ℤ) by exact_mod_cast hm)
  rw [abs_le] at hz
  refine ⟨⟨(z + B).toNat, by omega⟩, ?_⟩
  congr 1
  unfold carryValue
  simp only
  omega

variable [Fintype T]

def carryBound (d : T → Fin h → ℤ) : ℕ := 3 + ∑ l, ∑ j, (d l j).natAbs

lemma carry_size (d : T → Fin h → ℤ) (S : Finset T) (j : Fin h)
    (u : T → Fin N) {m : ℕ} (hn : N ≤ m) (x y v : ZMod m) [NeZero m] :
    |(y.val : ℤ) - v.val - x.val - ∑ l ∈ S, dig (u l) * d l j| ≤
      (carryBound d : ℤ) * m := by
  let c (l : T) : ℤ := ∑ a, |d l a|
  have hb : |(y.val : ℤ) - v.val - x.val| ≤ 3 * (m : ℤ) := by
    have := x.val_lt
    have := y.val_lt
    have := v.val_lt
    rw [abs_le]
    omega
  have hc : ∀ l, 0 ≤ c l := fun l => sum_nonneg fun _ _ => abs_nonneg _
  have hs : |∑ l ∈ S, dig (u l) * d l j| ≤ (∑ l, c l) * (m : ℤ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun l _ _ => mul_nonneg (hc l) (Int.natCast_nonneg m)))
    apply sum_le_sum
    intro l _
    rw [abs_mul, mul_comm]
    have hu : |dig (u l)| ≤ (m : ℤ) := by unfold dig; rw [abs_le]; omega
    exact mul_le_mul (single_le_sum (f := fun a => |d l a|)
      (fun _ _ => abs_nonneg _) (mem_univ j)) hu (abs_nonneg _) (hc l)
  have he : (carryBound d : ℤ) = 3 + ∑ l, c l := by simp [carryBound, c]
  rw [he, add_mul]
  exact (abs_sub _ _).trans (add_le_add hb hs)

def rep {p : Fin h → ℕ} (x : Rows p) : Fin h → ℤ := fun j => (x j).val

def carryVec (p : Fin h → ℕ) {B : ℕ} (k : Fin h → Fin (2 * B + 1)) : Fin h → ℤ :=
  fun j => (p j : ℤ) * carryValue B (k j)

lemma lift_equation {p : Fin h → ℕ} [∀ j, NeZero (p j)] (hp : ∀ j, N ≤ p j)
    (d : T → Fin h → ℤ) (S : Finset T) (x y v : Rows p) (u : T → Fin N)
    (he : y = v + x + ∑ l ∈ S, point p d l (u l)) :
    ∃ k : Fin h → Fin (2 * carryBound d + 1),
      rep y = rep v + rep x + (∑ l ∈ S, dig (u l) • d l) + carryVec p k := by
  have H (j : Fin h) := carry_size d S j u (hp j) (x j) (y j) (v j)
  have hd (j : Fin h) : (p j : ℤ) ∣ (rep y j - rep v j - rep x j -
      ∑ l ∈ S, dig (u l) * d l j) := by
    rw [sub_sub, sub_sub]
    apply cast_diff_dvd
    have := congrFun he j
    simpa [rep, Finset.sum_apply, point, add_assoc] using this
  choose k hk using fun j => carry_exists (NeZero.pos _) _ (H j) (hd j)
  refine ⟨k, ?_⟩
  ext j
  simp only [rep, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, carryVec, ← hk j]
  abel

end TruthMines.Results.FixedOrderBases
