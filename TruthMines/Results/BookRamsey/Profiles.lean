module

public import TruthMines.Results.BookRamsey.Books

/-!
# The exceptional degree profile

The defect matrix has no entries between the two degree classes. Its
commutator with the shifted sign matrix controls the remaining blocks.
-/

@[expose] public section

namespace TruthMines.Results.BookRamsey.System
open Finset
variable {V : Type*} [Fintype V] (s : System V)

theorem clean {i : V} (h : s.d i = 0) (j : V) : s.D i j = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun k _ => s.dnn i k)).mp h j (mem_univ j)

private theorem cube (i j : V) :
    ∑ k, (∑ l, s.M i l * s.M k l) * s.M j k =
    ((Fintype.card V : ℤ) + 4*(1+s.y i)^2) * s.M i j - 4*s.y j -
     4 * ∑ k, s.M j k * s.D i k := by
  classical
  simp_rw [s.gram, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib,
    sum_ite_eq', ite_eq_left (mem_univ i), s.row, mul_assoc, ← mul_sum]
  simp_rw [s.sym j i, mul_comm (s.D i _)]

theorem commute (i j : V) :
    (∑ k, s.M i k * s.D j k) - (∑ k, s.M j k * s.D i k) =
    s.y j - s.y i + s.M i j * ((1+s.y j)^2 - (1+s.y i)^2) := by
  have a := s.cube i j
  have b := s.cube j i
  simp_rw [sum_mul] at a b
  rw [sum_comm] at a
  have e (k l : V) :
      s.M i k * s.M l k * s.M j l = s.M j l * s.M k l * s.M i k := by
    rw [s.sym k l]; ring
  simp_rw [e] at a
  rw [s.sym j i] at b
  linarith

theorem dichotomy (hn : 3 < Fintype.card V) :
    (∀ i, s.y i = 1 ∧ s.d i = 0) ∨ (s.Y = -s.T ∧ ∀ i, s.y i = 0 ∨ s.y i = -1) := by
  obtain ⟨alt, qt, facts⟩ := s.rigidity hn
  by_cases h : s.Y = -s.T
  · right
    refine ⟨h, fun i => ?_⟩
    have e : ∑ i, (|s.y i| + s.y i) = 0 := by
      rw [sum_add_distrib]; change s.T + s.Y = 0; omega
    have l := (sum_eq_zero_iff_of_nonneg
      (fun j _ => show 0 ≤ |s.y j| + s.y j by linarith [neg_le_abs (s.y j)])).mp e i (mem_univ i)
    rcases (facts i).1 with a|a|a
    · exact .inl a
    · rw [a] at l; norm_num at l
    · exact .inr a
  left
  have hp := alt.resolve_right h
  have pos : 0 < s.T := by
    have : 0 ≤ s.T := sum_nonneg fun _ _ => abs_nonneg _
    omega
  have ys (i : V) : s.y i = 0 ∨ s.y i = 1 := by
    have e : ∑ i, (|s.y i| - s.y i) = 0 := by
      rw [sum_sub_distrib]; exact sub_eq_zero.mpr hp.symm
    have l := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      sub_nonneg.mpr (le_abs_self (s.y j)))).mp e i (mem_univ i)
    rcases (facts i).1 with a|a|a
    · exact .inl a
    · exact .inr a
    · rw [a] at l; norm_num at l
  obtain ⟨j,hj⟩ : ∃ j, s.y j = 1 := by
    by_contra! no
    have : s.Y = 0 := sum_eq_zero fun j _ => (ys j).resolve_right (no j)
    omega
  have dn (i : V) (hi : s.y i = 0) : s.d i = s.T+1 := by
    refine ((facts i).2.1 hi).resolve_left fun h0 => ?_
    have e := s.commute i j
    simp only [s.clean h0, s.clean ((facts j).2.2.1 hj), mul_zero, sum_const_zero, hi, hj] at e
    rcases s.sign i j (by rintro rfl; omega) with a|a <;> rw [a] at e <;> norm_num at e
  have e (i : V) : 0 ≤ s.d i + s.y i - 1 := by
    rcases ys i with a|a
    · have := dn i a; omega
    · have := s.dn i; omega
  have f : ∑ i, (s.d i + s.y i - 1) = 0 := by
    rw [sum_sub_distrib, sum_add_distrib, s.budget, sum_const, card_univ, nsmul_eq_mul]
    change _ + s.Y - _ = 0
    linarith
  intro i
  have z := (sum_eq_zero_iff_of_nonneg (fun k _ => e k)).mp f i (mem_univ i)
  rcases ys i with a|a
  · have := dn i a; omega
  exact ⟨a, (facts i).2.2.1 a⟩

/-- Zero-deviation vertices with maximal defect. -/
abbrev Block := {i : V // s.d i = s.T + 1}

abbrev q := s.T+1

theorem qp : 0 < s.q := by
  have : 0 ≤ s.T := sum_nonneg fun _ _ => abs_nonneg _
  unfold q; omega

theorem block_zero (hn : 3 < Fintype.card V) (i : s.Block) : s.y i.val = 0 := by
  have p := i.property
  have := s.qp
  unfold q at this
  have h := (s.rigidity hn).2.2 i.val
  rcases h.1 with a|a|a
  · exact a
  · have := h.2.2.1 a; omega
  · have := h.2.2.2.1 a; omega

theorem on_block (hn : 3 < Fintype.card V) (j : s.Block) (i : V)
    (hi : s.d i ≠ s.q) : s.D j.val i = 0 := by
  have f := (s.rigidity hn).2.2
  by_cases h : s.y i = 0
  · rw [s.dsym]; exact s.clean (((f i).2.1 h).resolve_right hi) _
  exact (f j.val).2.2.2.2 i (by rw [s.block_zero hn]; exact Ne.symm h)

theorem block_sum (f : V → ℤ) (hf : ∀ i, s.d i ≠ s.q → f i = 0) :
    ∑ i : s.Block, f i.val = ∑ i, f i := by
  classical
  unfold Block
  have eq := sum_filter_of_ne (p := fun i => s.d i = s.T+1) (f := f) (s := univ)
    (by intro i _ h; by_contra hn; exact h (hf i hn))
  rw [← eq]
  exact (sum_subtype _ (p := fun i => s.d i = s.T+1) (by simp) f).symm

theorem block_row (hn : 3 < Fintype.card V) (j : s.Block) :
    ∑ i : s.Block, s.D j.val i.val = s.q :=
  (s.block_sum _ (s.on_block hn j)).trans j.property

theorem size (hn : 3 < Fintype.card V) (neg : s.Y = -s.T)
    (ys : ∀ i, s.y i = 0 ∨ s.y i = -1) :
    (Fintype.card V : ℤ) + 4 = Fintype.card s.Block * s.q + (s.q+1)^2 := by
  have e (i : V) : s.d i = -s.y i * (s.T-1) +
      (if s.d i = s.T+1 then s.T+1 else 0) := by
    have f := (s.rigidity hn).2.2 i
    rcases ys i with h|h
    · rcases f.2.1 h with a|a <;> simp [h,a]
    have := f.2.2.2.1 h
    rw [h, ite_eq_right (by omega)]; linarith
  have r := sum_congr (s₁ := univ) rfl fun i _ => e i
  rw [s.budget, sum_add_distrib, ← sum_mul, sum_neg_distrib, ← sum_filter,
    sum_const, nsmul_eq_mul] at r
  have c : Fintype.card s.Block = (univ.filter fun i => s.d i = s.T+1).card := by
    unfold Block; rw [Fintype.card_subtype]
  rw [← c, (s.rigidity hn).2.1] at r
  change _ = -s.Y * _ + _ at r
  rw [neg] at r
  unfold q; linarith

theorem sign_row (hn : 3 < Fintype.card V) (neg : s.Y = -s.T)
    (ys : ∀ i, s.y i = 0 ∨ s.y i = -1) (i : s.Block) :
    ∑ k : s.Block, s.M i.val k.val = 1-s.q := by
  have bi := s.block_zero hn i
  have a (k : V) : (1+s.y k)^2 - s.d k =
      1 + s.T * s.y k - (if s.d k = s.q then s.q else 0) := by
    have facts := (s.rigidity hn).2.2 k
    unfold q
    rcases ys k with h|h
    · rcases facts.2.1 h with p|p <;> simp [h,p]
      split <;> omega
    have := facts.2.2.2.1 h
    rw [h, ite_eq_right (by omega)]; linarith
  have h := s.energy i.val
  have z (k : V) : s.D i.val k * s.y k = 0 := by
    by_cases hz : s.y k = 0
    · rw [hz, mul_zero]
    rw [((s.rigidity hn).2.2 i.val).2.2.2.2 k (by omega), zero_mul]
  simp_rw [z, sum_const_zero, a, mul_sub, mul_add, mul_one, mul_ite, mul_zero,
    mul_left_comm (s.M i.val _) s.T, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    s.row, s.times_y, bi, neg, i.property] at h
  have sub : (∑ k, if s.d k = s.q then s.M i.val k * s.q else 0) =
      (∑ k : s.Block, s.M i.val k.val) * s.q := by
    rw [← sum_filter, sum_mul]
    exact sum_subtype _ (p := fun k => s.d k = s.q) (by simp) _
  rw [sub] at h
  apply mul_right_cancel₀ s.qp.ne'
  unfold q at *
  linarith

theorem attached (hn : 3 < Fintype.card V) (neg : s.Y = -s.T)
    (ys : ∀ i, s.y i = 0 ∨ s.y i = -1) (i : s.Block) {k : V}
    (hk : s.y k = -1) : s.M i.val k = 1 := by
  have bi := s.block_zero hn i
  have ge (j : V) : 0 ≤ s.M i.val j * s.y j - s.y j := by
    rcases ys j with hj|hj
    · simp [hj]
    rcases s.sign i.val j (by rintro rfl; omega) with e|e <;> simp [e,hj]
  have z : ∑ j, (s.M i.val j * s.y j - s.y j) = 0 := by
    rw [sum_sub_distrib, s.times_y, bi, i.property]
    change _ - s.Y = 0
    linarith
  have eq := (sum_eq_zero_iff_of_nonneg fun j _ => ge j).mp z k (mem_univ k)
  rw [hk] at eq
  linarith

theorem outside (hn : 3 < Fintype.card V) (neg : s.Y = -s.T)
    (ys : ∀ i, s.y i = 0 ∨ s.y i = -1) (j : s.Block) (k : V) (hk : s.d k ≠ s.q) :
    ∑ l : s.Block, s.M k l.val * s.D j.val l.val = -s.q * s.y k := by
  rcases ys k with hy|hy
  · have h0 := (((s.rigidity hn).2.2 k).2.1 hy).resolve_right hk
    have c := s.commute k j.val
    simp only [hy, s.block_zero hn, s.clean h0, mul_zero, sum_const_zero] at c
    rw [s.block_sum (fun l => s.M k l * s.D j.val l)
      (by intro l hl; rw [s.on_block hn j l hl, mul_zero]), hy]
    linarith
  have e (l : s.Block) : s.M k l.val = 1 := (s.sym _ _).trans (s.attached hn neg ys l hy)
  simp_rw [e, one_mul, s.block_row hn, hy, mul_neg_one, neg_neg]

/-- On the column space of the remaining defect block, the square of the
principal sign matrix is determined by the defect block. -/
theorem square_on_block (hn : 3 < Fintype.card V) (neg : s.Y = -s.T)
    (ys : ∀ i, s.y i = 0 ∨ s.y i = -1) (i j : s.Block) :
    ∑ k : s.Block, s.M i.val k.val * (∑ l : s.Block, s.M k.val l.val * s.D j.val l.val) =
    (Fintype.card s.Block * s.q + (s.q+1)^2) * s.D j.val i.val -
      4*(∑ l : s.Block, s.D i.val l.val * s.D j.val l.val) - s.q^2 := by
  classical
  let f (k : V) := s.M i.val k * (∑ l : s.Block, s.M k l.val * s.D j.val l.val)
  have ex (k : V) (hk : s.d k ≠ s.q) : f k + s.q * s.y k = 0 := by
    unfold f
    rw [s.outside hn neg ys j k hk]
    rcases ys k with h|h
    · simp [h]
    rw [s.attached hn neg ys i h]; ring
  have h := s.block_sum _ ex
  simp only [s.block_zero hn, mul_zero, add_zero, sum_add_distrib, ← mul_sum] at h
  change _ = _ + s.q * s.Y at h
  rw [neg] at h
  have full : ∑ k, f k =
      ((Fintype.card V : ℤ)+4)*s.D j.val i.val - s.q -
      4*(∑ l : s.Block, s.D i.val l.val * s.D j.val l.val) := by
    unfold f
    simp_rw [mul_sum]
    rw [sum_comm]
    have e (l : s.Block) (k : V) : s.M i.val k * (s.M k l.val * s.D j.val l.val) =
        s.M i.val k * s.M l.val k * s.D j.val l.val := by rw [s.sym k, mul_assoc]
    simp_rw [e, ← sum_mul, s.gram, s.block_zero hn, ← Subtype.ext_iff, sub_mul, ite_mul,
      zero_mul, one_mul, mul_assoc, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ i),
      ← mul_sum, s.block_row hn]
    ring
  rw [full, s.size hn neg ys] at h
  change ∑ k : s.Block, f k.val = _
  rw [h]
  unfold q; ring

end TruthMines.Results.BookRamsey.System
