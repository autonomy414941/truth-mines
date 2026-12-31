module

public import TruthMines.Results.TuranSlice.Optimal

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V I : Type} {r a b c t z B R A : ℕ}

lemma dyadic_sum (B n : ℕ) : (∑ i ∈ range n, 2 ^ i * B) + B = 2 ^ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith

lemma sub_dyadic {S : Finset ℕ} {M : ℕ}
    (h : ∀ i ∈ S, 2 ^ i * B ≤ M) : (∑ i ∈ S, 2 ^ i * B) ≤ 2 * M := by
  rcases S.eq_empty_or_nonempty with he|ne
  · simp [he]
  let k := S.max' ne
  have sub : S ⊆ range (k + 1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hj))
  have le := sum_le_sum_of_subset sub (f := fun i => 2 ^ i * B)
  have eq := dyadic_sum B (k + 1)
  rw [pow_succ] at eq
  have top := h k (max'_mem _ ne)
  nlinarith

lemma scale_fit (sc : Scales a t z c B R A) {i : ℕ} (hi : i < R)
    {h : ℕ} (small : h * (2 ^ i * B) ≤ A) :
    z + h + 1 ≤ 2 ^ i * B ∧ 32 * (2 ^ i * B) ≤ a ∧
    t + (h + c) * richCut c (2 ^ i * B) < c * a := by
  obtain ⟨hb,hz,ha,_,hmax,slack⟩ := sc
  have up : 2 ^ i * B ≤ 2 ^ R * B :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi.le)
  have down : B ≤ 2 ^ i * B := Nat.le_mul_of_pos_left _ (by positivity)
  have hh : 2 * h ≤ B := by
    apply Nat.le_of_mul_le_mul_right _ hb
    have le := Nat.mul_le_mul_left h down
    nlinarith
  refine ⟨by omega, by omega, lt_of_le_of_lt ?_ slack⟩
  unfold richCut
  have le := Nat.mul_le_mul_left (4 * (c + 1))
    (Nat.add_le_add small (Nat.mul_le_mul_left c up))
  nlinarith

variable [Fintype V] {G : SimpleGraph V}

@[simp] lemma in_closed {x y : V} : y ∈ closed G x ↔ ¬G.Adj x y := by simp [closed]

@[simp] lemma in_low {v : V} : v ∈ low G a b ↔ (closed G v).card ≤ a + b := by simp [low]

@[simp] lemma in_high {v : V} : v ∈ high G a b ↔ a + b < (closed G v).card := by simp [high]

lemma low_high : Disjoint (low G a b) (high G a b) := by
  exact disjoint_left.mpr (fun _ x y => (in_high.mp y).not_ge (in_low.mp x))

lemma reunite [DecidableEq V] : low G a b ∪ high G a b = univ := by
  ext v
  simp only [mem_union, in_low, in_high, mem_univ, iff_true]
  omega

structure Witness (G : SimpleGraph V) (f : V → Fin r) (a t z : ℕ) : Prop where
  cost : across G univ f ≤ 4 * t
  part : ∀ i, a ≤ (cell univ f i).card + z ∧ (cell univ f i).card ≤ a + z
  width_lt : ∀ v, width G univ f v < z

variable {f : V → Fin r}

lemma weighted_high (G : SimpleGraph V) (a b : ℕ) :
    (high G a b).card * b =
      ∑ v : V, if v ∈ high G a b then b else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  exact (sum_const_nat (fun _ _ => rfl)).symm

lemma scale_exists (d : Witness G f a t z) (sc : Scales a t z c B R A) :
    ∃ i < R, Usable G a t z c (2 ^ i * B) := by
  let m := fun i : ℕ => 2 ^ i * B
  have row (v : V) :
      (∑ i ∈ range R, if v ∈ high G a (m i) then m i else 0)
        ≤ 4 * (holes G univ f v).card := by
    rw [← sum_filter, show 4 * (holes G univ f v).card =
      2 * (2 * (holes G univ f v).card) by omega]
    apply sub_dyadic
    intro i hi
    have e := in_high.mp (mem_filter.mp hi).2
    have l := (d.part (f v)).2
    have eq := row_univ G f v
    have le : B ≤ m i := Nat.le_mul_of_pos_left _ (by positivity)
    have lo := sc.2.1
    change m i ≤ _
    omega
  have cost : (∑ i ∈ range R, (high G a (m i)).card * m i) ≤ 16 * t := by
    simp_rw [weighted_high]
    rw [sum_comm]
    refine (sum_le_sum (fun v _ => row v)).trans ?_
    rw [← mul_sum, ← across_sum]
    have := d.cost
    omega
  by_contra! bad
  have lb : R * A ≤ ∑ i ∈ range R, (high G a (m i)).card * m i := by
    have e : (∑ _i ∈ range R, A) = R * A := by simp
    rw [← e]
    apply sum_le_sum
    intro i hi
    by_contra! lt
    exact bad i (mem_range.mp hi) (scale_fit sc (mem_range.mp hi) lt.le)
  exact sc.2.2.2.1.not_ge (lb.trans cost)

end TruthMines.Results.TuranSlice
