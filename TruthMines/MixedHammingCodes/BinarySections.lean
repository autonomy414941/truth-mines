module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Binary sections of mixed Hamming codes

Fix one bit and delete it. The two sections retain the original minimum
distance internally, and lose one unit across the cut. The Plotkin bound
on the ternary columns alone bounds both the imbalance of the remaining
bits and the total excess distance inside a section.

The finite hypotheses `NoExtension` in the applications are checked by the
separate verifier in `experiments/mixed-code-sections`.
-/

@[expose] public section

namespace TruthMines.MixedHammingCodes.BinarySections

open Finset

abbrev Word (b t : ℕ) := (Fin b → Fin 2) × (Fin t → Fin 3)

variable {b t d m n q s r : ℕ}

def hamming (x y : Fin n → Fin q) : ℕ :=
  ∑ j, if x j = y j then 0 else 1

def distance (x y : Word b t) : ℕ := hamming x.1 y.1 + hamming x.2 y.2

def Separated (d : ℕ) (w : Fin m → Word b t) : Prop :=
  ∀ i j, i ≠ j → d ≤ distance (w i) (w j)

def HasCode (b t d m : ℕ) : Prop := ∃ w : Fin m → Word b t, Separated d w

def Optimal (b t d m : ℕ) : Prop :=
  HasCode b t d m ∧ ∀ k, HasCode b t d k → k ≤ m

/-- Maximum ordered sum of distances in a single column, for q = 2 or 3. -/
def cap (q m : ℕ) : ℕ := ((q - 1) * (m * m)) / q

/-- The extra inequality is an upper bound on the ternary part of the
distance sum, with both sides counting ordered pairs. -/
def NoExtension (b t d s r : ℕ) : Prop :=
  ¬ ∃ (x : Fin s → Word b t) (y : Fin r → Word b t),
    Separated d x ∧ Separated d y ∧
    (∀ i j, d ≤ 1 + distance (x i) (y j)) ∧
    (∑ i, ∑ j, distance (x i) (x j)) ≤
      (∑ i, ∑ j, hamming (x i).1 (x j).1) + t * cap 3 s

private theorem column_bound (hq : 0 < q) (c : Fin m → Fin q) :
    (∑ i, ∑ j, if c i = c j then (0 : ℕ) else 1) ≤ cap q m := by
  let f (a : Fin q) := (univ.filter fun i => c i = a).card
  have total : ∑ a, f a = m := by
    simpa [f] using sum_fiberwise univ c (fun _ => (1 : ℕ))
  have hs : m * m ≤ q * ∑ a, (f a)^2 := by
    simpa [total, pow_two] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin q => (1 : ℕ)) f
  have diag : (∑ i, ∑ j, if c i = c j then (1 : ℕ) else 0) = ∑ a, (f a)^2 := by
    rw [← sum_fiberwise univ c]
    refine sum_congr rfl fun a _ => ?_
    rw [pow_two]
    refine sum_const_nat ?_
    intro i hi
    rw [(mem_filter.mp hi).2]
    simp [f, eq_comm]
  have both : (∑ i, ∑ j, if c i = c j then (0 : ℕ) else 1) + (∑ a, (f a)^2) =
      m * m := by
    rw [← diag, ← sum_add_distrib]
    have pair (i j : Fin m) : (if c i = c j then (0 : ℕ) else 1) +
        (if c i = c j then 1 else 0) = 1 := by split <;> rfl
    simp only [← sum_add_distrib, pair]
    simp
  rw [cap, Nat.le_div_iff_mul_le hq, Nat.mul_comm _ q, Nat.sub_mul, one_mul]
  have h := congrArg (q * ·) both
  rw [Nat.mul_add] at h
  omega

private theorem block_bound (hq : 0 < q) (w : Fin m → Fin n → Fin q) :
    (∑ i, ∑ j, hamming (w i) (w j)) ≤ n * cap q m := by
  let f (k : Fin n) (i j : Fin m) : ℕ := if w i k = w j k then 0 else 1
  calc
    _ = ∑ k, ∑ i, ∑ j, f k i j := by
      rw [sum_comm (f := fun k i => ∑ j, f k i j)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _ : Fin n, cap q m :=
      sum_le_sum fun k _ => column_bound hq (fun i => w i k)
    _ = _ := by simp

private theorem ternary_bound (w : Fin m → Word b t) :
    (∑ i, ∑ j, distance (w i) (w j)) ≤
      (∑ i, ∑ j, hamming (w i).1 (w j).1) + t * cap 3 m := by
  simp only [distance, sum_add_distrib]
  exact Nat.add_le_add_left (block_bound (by decide : 0 < 3) fun i => (w i).2) _

theorem plotkin {w : Fin m → Word b t} (hd : Separated d w) :
    m * ((m - 1) * d) ≤ b * cap 2 m + t * cap 3 m := by
  have row (i : Fin m) : (m - 1) * d ≤ ∑ j, distance (w i) (w j) := by
    let a := (univ : Finset (Fin m)).erase i
    have low : (∑ _ ∈ a, d) ≤ ∑ j ∈ a, distance (w i) (w j) :=
      sum_le_sum fun j hj => hd i j (mem_erase.mp hj).1.symm
    rw [← sum_erase_add _ _ (mem_univ i)]
    exact le_trans (by simpa [a, card_erase_of_mem] using low) (Nat.le_add_right _ _)
  have low := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at low
  exact low.trans ((ternary_bound w).trans
    (Nat.add_le_add_right (block_bound (by decide : 0 < 2) fun i => (w i).1) _))

def size (w : Fin m → Word (b+1) t) (k : Fin (b+1)) (a : Fin 2) : ℕ :=
  (univ.filter fun i => (w i).1 k = a).card

theorem split_size (w : Fin m → Word (b+1) t) (k : Fin (b+1)) :
    size w k 0 + size w k 1 = m := by
  simpa [size, Fin.sum_univ_two] using
    sum_fiberwise univ (fun i => (w i).1 k) (fun _ => (1 : ℕ))

private def puncture (k : Fin (b+1)) (u : Word (b+1) t) : Word b t :=
  (fun j => u.1 (k.succAbove j), u.2)

private theorem separate {w : Fin m → Word (b+1) t} (hd : Separated d w)
    {k : Fin (b+1)} {a : Fin 2} (h : s ≤ size w k a) :
    ∃ x : Fin s → Word b t, Separated d x ∧
      ∀ i, ∃ l, (w l).1 k = a ∧ x i = puncture k (w l) := by
  obtain ⟨u, sub, hu⟩ := exists_subset_card_eq h
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe u |>.trans hu)).symm
  let f (i) := (e i).val
  have bit (i) : (w (f i)).1 k = a := (mem_filter.mp (sub (e i).property)).2
  refine ⟨fun i => puncture k (w (f i)), ?_, fun i => ⟨f i, bit i, rfl⟩⟩
  intro i j hij
  have ne : f i ≠ f j := (Subtype.val_injective.comp e.injective).ne hij
  have hdist := hd _ _ ne
  unfold distance hamming at hdist
  rw [Fin.sum_univ_succAbove _ k, bit i, bit j, ite_eq_left rfl, zero_add] at hdist
  exact hdist

theorem section_cap {w : Fin m → Word (b+1) t} (hd : Separated d w)
    (ex : b * cap 2 s + t * cap 3 s < s * ((s - 1) * d))
    (k : Fin (b+1)) (a : Fin 2) : size w k a < s := by
  by_contra! h
  obtain ⟨_, hx, _⟩ := separate hd h
  exact ex.not_ge (plotkin hx)

theorem cut {w : Fin m → Word (b+1) t} (hd : Separated d w)
    (ex : NoExtension b t d s r) (k : Fin (b+1)) {a a' : Fin 2} (ne : a ≠ a')
    (h : s ≤ size w k a) (h' : r ≤ size w k a') : False := by
  obtain ⟨x, hx, px⟩ := separate hd h
  obtain ⟨y, hy, py⟩ := separate hd h'
  refine ex ⟨x, y, hx, hy, ?_, ternary_bound x⟩
  intro i j
  obtain ⟨u, hu, eu⟩ := px i
  obtain ⟨v, hv, ev⟩ := py j
  have huv : u ≠ v := fun e => ne (hu.symm.trans (e ▸ hv))
  have hp := hd u v huv
  unfold distance hamming at hp
  rw [Fin.sum_univ_succAbove _ k, hu, hv, ite_eq_right ne, add_assoc] at hp
  rw [eu, ev]
  exact hp

/-- If each section has at most u words, each opposite section contains
at least m - u words. Apply a forbidden pair to improve the bound. -/
theorem limit {u : ℕ} {w : Fin m → Word (b+1) t} (hd : Separated d w)
    (ex : NoExtension b t d s r) (k : Fin (b+1))
    (mx : ∀ a, size w k a ≤ u) (enough : u + r ≤ m) (a : Fin 2) :
    size w k a ≤ s - 1 := by
  have hs := split_size w k
  have ha := mx a
  by_contra! h
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · exact cut hd ex k (a := 0) (a' := 1) (by decide) (by omega) (by omega)
  · exact cut hd ex k (a := 1) (a' := 0) (by decide) (by omega) (by omega)

/-- Shortening on a binary coordinate transfers each upper bound to
one more binary coordinate. -/
theorem shorten {u : ℕ} (h : ∀ i, HasCode b t d i → i ≤ u)
    (k : ℕ) (hk : HasCode (b+1) t d k) : k ≤ 2 * u := by
  obtain ⟨w, hw⟩ := hk
  have bound (a : Fin 2) : size w 0 a ≤ u := by
    obtain ⟨x, hx, _⟩ := separate hw (le_refl (size w 0 a))
    exact h _ ⟨x, hx⟩
  have hs := split_size w 0
  have h₀ := bound 0
  have h₁ := bound 1
  omega

end TruthMines.MixedHammingCodes.BinarySections
