module

public import TruthMines.Results.SidonDistinctDistanceConstant.BinaryWeight
public import TruthMines.Results.SidonDistinctDistanceConstant.DoublingCompletionAndLowerBound

/-!
# A single square for all pair sums

For a finite set `S`, let `A = ∑ 2^x` and `B = ∑ 2^(2*x)` over `x ∈ S`.
In `A*A + B` each unordered pair contributes exactly `2^(x+y+1)`, including
the diagonal. Thus a binary weight of at least `|S|(|S|+1)/2` certifies the
Sidon property. We assemble the two integers in balanced pieces so that the
kernel need not materialize a large power of two separately for every term.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SidonDistinctDistanceConstant.SidonSquare

/-- Pack exponents relative to a lower bound. The split depth affects only cost. -/
def pack (w : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0, lo, xs => (xs.map (fun x => Nat.shiftLeft 1 (w * (x - lo)))).sum
  | d + 1, lo, xs =>
    let n := xs.length / 2
    let r := xs.drop n
    let mid := r.headD lo
    pack w d lo (xs.take n) + Nat.shiftLeft (pack w d mid r) (w * (mid - lo))

private theorem pack_eq (w d lo : ℕ) (xs : List ℕ) (hp : xs.Pairwise (· < ·))
    (hl : ∀ x ∈ xs, lo ≤ x) :
    pack w d lo xs = (xs.map (fun x => 2 ^ (w * (x - lo)))).sum := by
  induction d generalizing lo xs with
  | zero => simp [pack, Nat.shiftLeft_eq]
  | succ d ih =>
    let n := xs.length / 2
    let r := xs.drop n
    let mid := r.headD lo
    have hr : r.Pairwise (· < ·) := hp.sublist (List.drop_sublist _ _)
    have hm : lo ≤ mid ∧ ∀ x ∈ r, mid ≤ x := by
      have h : ∀ x ∈ r, lo ≤ x := fun x hx => hl x (List.mem_of_mem_drop hx)
      unfold mid
      generalize r = ys at h hr ⊢
      cases ys with
      | nil => simp
      | cons a ys =>
        refine ⟨h a List.mem_cons_self, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hr).1 x hx).le
    have hadd : ∀ x ∈ r, 2 ^ (w * (x - mid)) * 2 ^ (w * (mid - lo)) =
        2 ^ (w * (x - lo)) := by
      intro x hx
      rw [← pow_add, ← mul_add, Nat.sub_add_sub_cancel (hm.2 x hx) hm.1]
    rw [pack, Nat.shiftLeft_eq', Nat.shiftLeft_eq,
      ih lo (xs.take n) (hp.sublist (List.take_sublist _ _))
        (fun x hx => hl x (List.mem_of_mem_take hx)),
      ih mid r hr hm.2, ← List.sum_map_mul_right,
      List.map_congr_left hadd, ← List.sum_append, ← List.map_append]
    rw [List.take_append_drop]

private def pairs (s : Finset ℕ) := (s ×ˢ s).filter fun p => p.1 ≤ p.2

private theorem double_pairs (s : Finset ℕ) (f : ℕ → ℕ) :
    2 * ∑ p ∈ pairs s, f (p.1 + p.2) =
      (∑ x ∈ s, ∑ y ∈ s, f (x + y)) + ∑ x ∈ s, f (x + x) := by
  have hd : (∑ x ∈ s, f (x + x)) =
      ∑ x ∈ s, ∑ y ∈ s, if x = y then f (x + y) else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [hx]
  rw [pairs, Finset.sum_filter, Finset.sum_product, two_mul, hd]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy x y with h | rfl | h
  · simp [h.le, h.ne, not_le.mpr h]
  · simp
  · simp [h.le, h.ne', not_le.mpr h, add_comm y x]

private theorem pairs_card (s : Finset ℕ) :
    (pairs s).card = s.card * (s.card + 1) / 2 := by
  have h := double_pairs s (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [Nat.mul_succ, ← h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Packed unordered sums, including the pairs of equal elements. -/
def square (d : ℕ) (xs : List ℕ) : ℕ :=
  let a := pack 1 d 0 xs
  a * a + pack 2 d 0 xs

private theorem square_eq (d : ℕ) (xs : List ℕ) (hp : xs.Pairwise (· < ·)) :
    square d xs = ∑ p ∈ pairs xs.toFinset, 2 ^ (p.1 + p.2 + 1) := by
  have he (w : ℕ) : pack w d 0 xs = ∑ x ∈ xs.toFinset, 2 ^ (w * x) := by
    rw [pack_eq w d 0 xs hp (fun _ _ => Nat.zero_le _), List.sum_toFinset _ hp.nodup]
    simp
  rw [square, he 1, he 2]
  simp only [pow_succ' (2 : ℕ), ← Finset.mul_sum]
  rw [double_pairs xs.toFinset (fun i => 2 ^ i)]
  simp only [one_mul, two_mul, pow_add, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A collision would decrease the weight below the number of unordered pairs. -/
theorem sound {xs : List ℕ} {d k blocks : ℕ} (hk : 0 < k)
    (hs : isStrictlyIncreasingFrom 1 xs = true)
    (h : xs.length * (xs.length + 1) / 2 = BinaryWeight.lower (square d xs) k blocks) :
    IsPositiveSidonFinset xs.toFinset ∧ xs.Nodup := by
  obtain ⟨hpos, hp⟩ := isStrictlyIncreasingFrom_ge_and_pairwise xs 1 hs
  have hw := le_trans (le_of_eq h) (BinaryWeight.lower_le _ _ _ hk)
  rw [square_eq d xs hp, ← List.toFinset_card_of_nodup hp.nodup, ← pairs_card] at hw
  have hinj := BinaryWeight.injOn_of_weight (s := pairs xs.toFinset)
    (f := fun p => p.1 + p.2 + 1) hw
  refine ⟨⟨fun x hx => hpos x (List.mem_toFinset.mp hx), ?_⟩, hp.nodup⟩
  intro a b c e ha hb hc he hab hce hsum
  have hmem {x y : ℕ} (hx : x ∈ xs.toFinset) (hy : y ∈ xs.toFinset) (hxy : x ≤ y) :
      (x, y) ∈ pairs xs.toFinset :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  exact Prod.mk.inj (hinj (hmem ha hb hab) (hmem hc he hce) (congrArg (· + 1) hsum))

end TruthMines.Results.SidonDistinctDistanceConstant.SidonSquare
