module

public import TruthMines.Results.TorusShaping.Energy
public import TruthMines.Results.TorusShaping.PrimeScale

/-!
# Occupancy of the prime-angle grid

Mark the cell containing each a/p with 1 ≤ a ≤ q and q < p ≤ 16q prime.
For distinct primes, the nonzero signed determinant of two fractions identifies
both fractions. A collision forces this determinant to be small.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset

def cell (m p a : ℕ) := 2*m*a / p

def numerators (q : ℕ) := Ioc 0 q

def marks (q : ℕ) : Finset ℕ :=
  ((primes q) ×ˢ numerators q).image
    (fun v => cell (q * (primes q).card) v.1 v.2)

lemma cell_lt {m p a : ℕ} (hm : 0 < m) (ha : a < p) : cell m p a < 2*m :=
  (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (Nat.mul_lt_mul_of_pos_left ha (by omega))

private lemma same_cell {m p r a b : ℕ} (hp : 0 < p) (hr : 0 < r)
    (he : cell m p a = cell m r b) : 2*m*(a*r) < 2*m*(b*p)+p*r := by
  have h₁ : 2*m*a < p * (cell m p a + 1) := Nat.lt_mul_div_succ _ hp
  have h₂ : r * cell m r b ≤ 2*m*b := Nat.mul_div_le _ _
  rw [he] at h₁
  calc
    _ = 2*m*a*r := by ring
    _ < p * (cell m r b + 1) * r := Nat.mul_lt_mul_of_pos_right h₁ hr
    _ = r * cell m r b * p + p*r := by ring
    _ ≤ _ := by rw [← mul_assoc (2*m) b p]; exact Nat.add_le_add_right (Nat.mul_le_mul_right p h₂) _

private lemma eq_of_same_prime {m p a b : ℕ} (hp : 0 < p)
    (hsize : p ≤ 2*m) (he : cell m p a = cell m p b) : a = b := by
  have aux {i j : ℕ} (hij : cell m p i = cell m p j) : i ≤ j := by
    have h₁ : 2*m*i < p * (cell m p i + 1) := Nat.lt_mul_div_succ _ hp
    have h₂ : p * cell m p j ≤ 2*m*j := Nat.mul_div_le _ _
    rw [hij, mul_add, mul_one] at h₁
    by_contra! h
    have hh := Nat.mul_le_mul_left (2*m) (show j+1 ≤ i by omega)
    rw [mul_add, mul_one] at hh
    omega
  exact le_antisymm (aux he) (aux he.symm)

private lemma det_unique {p r a b c d : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) (ha : a < p) (hc : c < p)
    (he : a*r + d*p = c*r + b*p) : a = c ∧ b = d := by
  have hm : a * r ≡ c * r [MOD p] := by
    change a*r % p = c*r % p
    simpa only [Nat.add_mul_mod_self_right] using congrArg (· % p) he
  have hac := (hm.cancel_right_of_coprime ((Nat.coprime_primes hp hr).mpr hne)).eq_of_lt_of_lt ha hc
  subst c
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel he)).symm⟩

private lemma det_bound {q h p r a b : ℕ} (hq : 0 < q) (hh : 0 < h)
    (hp : p ∈ primes q) (hr : r ∈ primes q)
    (he : cell (q*h) p a = cell (q*h) r b) :
    a*r - b*p ≤ 128*q / h := by
  obtain ⟨_,hpp,hp'⟩ := mem_primes.mp hp
  obtain ⟨_,hrr,hr'⟩ := mem_primes.mp hr
  have hs := same_cell hp'.pos hr'.pos he
  have hu := Nat.mul_le_mul hpp hrr
  apply (Nat.le_div_iff_mul_le hh).mpr
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*q)
  calc
    _ = 2*(q*h)*(a*r) - 2*(q*h)*(b*p) := by
      rw [← Nat.mul_sub_left_distrib]
      ring
    _ ≤ 16*q * (16*q) := by omega
    _ = _ := by ring

private def forward (q h p r : ℕ) := ((numerators q) ×ˢ (numerators q)).filter
  (fun v => cell (q*h) p v.1 = cell (q*h) r v.2 ∧ v.2*p < v.1*r)

private lemma count_forward {q h p r : ℕ} (hq : 0 < q) (hh : 0 < h)
    (hp : p ∈ primes q) (hr : r ∈ primes q) (hne : p ≠ r) :
    (forward q h p r).card ≤ 128*q / h := by
  have ha {x : ℕ × ℕ} (hx : x ∈ forward q h p r) : x.1 < p :=
    lt_of_le_of_lt (mem_Ioc.mp (mem_product.mp (mem_filter.mp hx).1).1).2 (mem_primes.mp hp).1
  refine le_trans (card_le_card_of_injOn (fun v : ℕ × ℕ => v.1*r - v.2*p)
    (t := Ioc 0 (128*q / h)) ?_ ?_) (by simp)
  · intro x hx
    obtain ⟨he,hd⟩ := (mem_filter.mp hx).2
    exact mem_Ioc.mpr ⟨Nat.sub_pos_of_lt hd, det_bound hq hh hp hr he⟩
  · intro x hx y hy he
    have hx' := (mem_filter.mp hx).2.2
    have hy' := (mem_filter.mp hy).2.2
    change x.1*r - x.2*p = y.1*r - y.2*p at he
    have hd := det_unique (mem_primes.mp hp).2.2 (mem_primes.mp hr).2.2 hne
      (ha hx) (ha hy) (b := x.2) (d := y.2) (by omega)
    exact Prod.ext hd.1 hd.2

private lemma det_ne {q p r a b : ℕ} (hp : p ∈ primes q) (hr : r ∈ primes q)
    (hne : p ≠ r) (ha : a ∈ numerators q) : a*r ≠ b*p := by
  intro he
  have hz := det_unique (mem_primes.mp hp).2.2 (mem_primes.mp hr).2.2 hne
    (lt_of_le_of_lt (mem_Ioc.mp ha).2 (mem_primes.mp hp).1)
    ((mem_primes.mp hp).2.2.pos) (b := b) (d := 0) (by simpa using he)
  exact (mem_Ioc.mp ha).1.ne' hz.1

private lemma forward_as_sum (q h p r : ℕ) :
    ∑ a ∈ numerators q, ∑ b ∈ numerators q,
      (if cell (q*h) p a = cell (q*h) r b ∧ b*p < a*r then 1 else 0) =
      (forward q h p r).card := by
  unfold forward
  rw [card_filter, sum_product]

private lemma pair_count {q h p r : ℕ} (hq : 0 < q) (hh : 8 ≤ h)
    (hp : p ∈ primes q) (hr : r ∈ primes q) :
    ∑ a ∈ numerators q, ∑ b ∈ numerators q,
      (if cell (q*h) p a = cell (q*h) r b then 1 else 0) ≤
      (if p = r then q else 0) + 2 * (128*q / h) := by
  by_cases hpr : p = r
  · subst r
    have hsize : p ≤ 2*(q*h) := by
      have hu := Nat.mul_le_mul_left q hh
      have h₁ := (mem_primes.mp hp).2.1
      omega
    have hiff (a b : ℕ) : cell (q*h) p a = cell (q*h) p b ↔ a = b :=
      ⟨eq_of_same_prime (mem_primes.mp hp).2.2.pos hsize, fun h => by rw [h]⟩
    have hg : (∑ a ∈ numerators q, ∑ b ∈ numerators q,
        (if cell (q*h) p a = cell (q*h) p b then 1 else 0)) = q := by
      calc
        _ = ∑ _a ∈ numerators q, (1 : ℕ) :=
          sum_congr rfl fun a ha => by simp [hiff,ha]
        _ = _ := by simp [numerators]
    rw [hg]
    simp
  · have eq : (∑ a ∈ numerators q, ∑ b ∈ numerators q,
          (if cell (q*h) p a = cell (q*h) r b then 1 else 0)) =
        (forward q h p r).card + (forward q h r p).card := by
      rw [← forward_as_sum, ← forward_as_sum]
      conv_rhs => rhs; rw [sum_comm]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro b _
      have h₁ := det_ne (b := b) hp hr hpr ha
      split_ifs <;> omega
    rw [eq, two_mul]
    simp only [hpr, ↓reduceIte, zero_add]
    exact Nat.add_le_add (count_forward hq (by omega) hp hr hpr)
      (count_forward hq (by omega) hr hp (Ne.symm hpr))

theorem marks_dense {q : ℕ} (hq : 0 < q) (hh : 8 ≤ (primes q).card) :
    q * (primes q).card ≤ 257 * (marks q).card := by
  let h := (primes q).card
  let X := (primes q) ×ˢ (numerators q)
  let f := fun v : ℕ × ℕ => cell (q*h) v.1 v.2
  have hX : X.card = q * h := by simp [X, numerators, h, mul_comm]
  have hc : X.card ^ 2 ≤ (marks q).card * collisions X f :=
    collisions_bound (fun x hx => mem_image_of_mem _ hx)
  have hs : collisions X f ≤ 257 * (q*h) := by
    calc
      _ = ∑ p ∈ primes q, ∑ r ∈ primes q,
          ∑ a ∈ numerators q, ∑ b ∈ numerators q,
          (if cell (q*h) p a = cell (q*h) r b then 1 else 0) := by
        simp only [collisions, X, f, sum_product]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ p ∈ primes q, ∑ r ∈ primes q,
          ((if p = r then q else 0) + 2 * (128*q / h)) :=
        sum_le_sum fun _ hp => sum_le_sum fun _ hr => pair_count hq hh hp hr
      _ = h * (q + h * (2 * (128*q / h))) := by
        calc
          _ = ∑ _p ∈ primes q, (q + h * (2 * (128*q / h))) :=
            sum_congr rfl fun p hp => by rw [sum_add_distrib]; simp [hp, h]
          _ = _ := by simp [h]
      _ ≤ _ := by
        have hd := Nat.mul_div_le (128*q) h
        calc
          _ = h * (q + 2 * (h * (128*q / h))) := by ring
          _ ≤ h * (q + 2 * (128*q)) := by gcongr
          _ = _ := by ring
  rw [hX, sq] at hc
  have hp : 0 < h := by unfold h; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hp)
  refine (hc.trans (Nat.mul_le_mul_left _ hs)).trans_eq ?_
  ring

theorem marks_subset {q : ℕ} (hq : 0 < q) (hh : 0 < (primes q).card) :
    marks q ⊆ range (2*(q * (primes q).card)) := by
  intro i hi
  obtain ⟨⟨p,a⟩,hv,rfl⟩ := mem_image.mp hi
  obtain ⟨hp,ha⟩ := mem_product.mp hv
  exact mem_range.mpr (cell_lt (Nat.mul_pos hq hh)
    (lt_of_le_of_lt (mem_Ioc.mp ha).2 (mem_primes.mp hp).1))

end TruthMines.Results.TorusShaping

end
