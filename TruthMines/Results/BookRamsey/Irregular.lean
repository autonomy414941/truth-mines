module

public import TruthMines.Results.BookRamsey.Block
public import TruthMines.Results.BookRamsey.Regular

/-!
# Ruling out the remaining degree profile

Write A for the vertices of deviation −1. With the exceptional block
eliminated, all unused pages are internal to A. In fact there is exactly
one per pair in A. This permits a rank-one correction to the sign matrix.
-/

@[expose] public section

namespace TruthMines.Results.BookRamsey.System
open Finset
variable {V : Type*} [Fintype V] {s : System V}

structure Negative (s : System V) : Prop where
  hn : 3 < Fintype.card V
  neg : s.Y = -s.T
  ys : ∀ i, s.y i = 0 ∨ s.y i = -1

namespace Negative

theorem empty (h : Negative s) : Fintype.card s.Block = 0 := by
  let b : DefectBlock s.Block := {
    q := s.q
    qp := s.qp
    M := fun i j => s.M i.val j.val
    D := fun i j => s.D i.val j.val
    ms := fun i j => s.sym _ _
    md := by intro i; rw [s.diag, s.block_zero h.hn i]; ring
    sign := fun i j ne => s.sign _ _ (fun e => ne (Subtype.ext e))
    mr := s.sign_row h.hn h.neg h.ys
    ds := fun i j => s.dsym _ _
    dn := fun i j => s.dnn _ _
    dz := fun i => s.dz _
    dr := s.block_row h.hn
    square := s.square_on_block h.hn h.neg h.ys }
  exact b.empty

theorem zero (h : Negative s) {i : V} (hi : s.y i = 0) : s.d i = 0 := by
  refine (((s.rigidity h.hn).2.2 i).2.1 hi).resolve_right (fun p => ?_)
  exact (Fintype.card_pos_iff.mpr (show Nonempty s.Block from ⟨⟨i,p⟩⟩)).ne' h.empty

theorem mv (h : Negative s) (i : V) :
    ∑ j, s.M i j * s.y j = 1 + s.T * s.y i := by
  rw [s.times_y]
  rcases h.ys i with a|a
  · rw [h.zero a, a]; ring
  rw [((s.rigidity h.hn).2.2 i).2.2.2.1 a, a]; ring

theorem clique (h : Negative s) {i j : V} (hi : s.y i = -1)
    (hj : s.y j = -1) (ne : i ≠ j) : s.M i j = 1 := by
  classical
  let f (k : V) := s.M i k * s.y k - s.y k + if k = i then s.y k else 0
  have nn (k : V) : 0 ≤ f k := by
    by_cases e : k = i
    · subst k; simp [f,s.diag,hi]
    rcases s.sign i k (Ne.symm e) with a|a <;>
      rcases h.ys k with b|b <;> norm_num [f, e, a, b]
  have z : ∑ k, f k = 0 := by
    simp only [f, sum_add_distrib, sum_sub_distrib, h.mv, sum_ite_eq', mem_univ, ite_true]
    change 1 + s.T * s.y i - s.Y + s.y i = 0
    rw [hi, h.neg]; ring
  have e := (sum_eq_zero_iff_of_nonneg fun k _ => nn k).mp z j (mem_univ j)
  simp [f, Ne.symm ne, hj] at e
  linarith

set_option maxHeartbeats 800000 in
private theorem full (h : Negative s) {i : V} (hi : s.y i = -1) [DecidableEq V] (j : V) :
    s.D i j + (if j = i then 1 else 0) + s.y j = 0 := by
  let f (k : V) := s.D i k + (if k = i then 1 else 0) + s.y k
  have fi : f i = 0 := by simp [f, s.dz, hi]
  have z : ∑ k, f k = 0 := by
    simp only [f, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    change s.d i + 1 + s.Y = 0
    rw [((s.rigidity h.hn).2.2 i).2.2.2.1 hi, h.neg]; ring
  have out (k : V) (hk : s.y k = 0) : f k = 0 := by
    have d := s.dsym i k
    simp [f, d, s.clean (h.zero hk), hk, show k ≠ i by rintro rfl; omega]
  have eig (l : V) : ∑ k, s.M l k * f k = -f l := by
    rcases h.ys l with hl|hl
    · have c := s.commute l i
      simp only [s.clean (h.zero hl), mul_zero, sum_const_zero, hi, hl] at c
      rw [out l hl]
      simp only [f, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq',
        mem_univ, ite_true, h.mv, hl]
      linarith
    have step (k : V) : s.M l k * f k = f k - if k = l then f k else 0 := by
      by_cases e : k = l
      · subst k; simp [s.diag, hl]
      rcases h.ys k with hk|hk
      · simp [out k hk]
      simp [e, h.clique hl hk (Ne.symm e)]
    simp [step, sum_sub_distrib, z]
  have df : ∑ k, s.D i k * f k = 0 := by
    have e : ∑ l, s.M i l * (∑ k, s.M l k * f k) = 0 := by
      simp_rw [eig, mul_neg, sum_neg_distrib, eig, fi, neg_zero]
    have swap (l k : V) : s.M i l * (s.M l k * f k) = s.M i l * s.M k l * f k := by
      rw [s.sym l k, mul_assoc]
    simp_rw [mul_sum, swap] at e
    rw [sum_comm] at e
    simp_rw [← sum_mul, s.gram i, sub_mul, ite_mul, zero_mul, one_mul, mul_assoc] at e
    simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, fi, z, ← mul_sum] at e
    linarith
  have ff : ∑ k, f k * f k = 0 := by
    have step (k : V) : f k * f k = s.D i k * f k - f k := by
      by_cases e : k = i
      · subst k; simp [fi]
      rcases h.ys k with hk|hk
      · simp [out k hk]
      simp only [f, ite_eq_right e, hk]; ring
    simp_rw [step, sum_sub_distrib, df, z, sub_zero]
  have e := (sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (f k)).mp ff j (mem_univ j)
  exact mul_self_eq_zero.mp e

end Negative

def corrected (s : System V) (i j : V) := s.M i j - 2 * s.y i * s.y j
def v (s : System V) (i : V) := 1 + 2*s.y i

namespace Negative

theorem unit (h : Negative s) (i : V) : s.v i * s.v i = 1 := by
  rcases h.ys i with a|a <;> norm_num [v, a]

theorem eigen (h : Negative s) (i : V) :
    ∑ j, s.corrected i j * s.v j = 2*s.v i := by
  have step (j : V) : s.corrected i j * s.v j =
      s.M i j + 2*(s.M i j * s.y j) - 2*s.y i * s.y j - 4*s.y i * s.y j ^ 2 := by
    unfold corrected v; ring
  have y := h.neg
  have q := (s.rigidity h.hn).2.1
  unfold Y at y
  unfold Q at q
  simp only [step, sum_add_distrib, sum_sub_distrib, ← mul_sum, s.row, h.mv, y, q]
  unfold v
  ring

theorem dot [DecidableEq V] (h : Negative s) (i j : V) :
    ∑ k, s.corrected i k * s.corrected j k =
    (if j = i then (Fintype.card V : ℤ) + 2^2 else 0) - s.v i * s.v j := by
  have step (k : V) : s.corrected i k * s.corrected j k =
      s.M i k * s.M j k - 2*s.y j * (s.M i k * s.y k) -
        2*s.y i * (s.M j k * s.y k) + 4*s.y i*s.y j * s.y k ^ 2 := by
    unfold corrected; ring
  have q := (s.rigidity h.hn).2.1
  unfold Q at q
  simp only [step, sum_add_distrib, sum_sub_distrib, ← mul_sum, s.gram, h.mv, q, v]
  rcases h.ys i with a|a
  · rw [s.clean (h.zero a), a]
    split <;> ring
  have e := h.full a j
  rw [a]
  by_cases ij : j = i
  · subst j; rw [s.dz, a]; simp; ring
  simp only [ite_eq_right ij] at e ⊢
  linarith

theorem impossible (h : Negative s) : False := by
  classical
  have sq : (Fintype.card V : ℤ) + 4 = (s.T+2)^2 := by
    have e := s.size h.hn h.neg h.ys
    rw [h.empty, Nat.cast_zero] at e
    unfold q at e
    linarith
  have nn : 0 ≤ s.T := sum_nonneg fun _ _ => abs_nonneg _
  have tp : 2 < s.T+2 := by
    have := h.hn
    by_contra! e
    have z : s.T = 0 := by omega
    rw [z] at sq
    omega
  have ts : ((↑(s.T+2) : ℝ))^2 = (Fintype.card V : ℝ) + (↑(2 : ℤ) : ℝ)^2 := by
    norm_num
    exact_mod_cast sq.symm
  obtain ⟨r,m⟩ := multiplicity s.corrected s.v 2 h.hn
    (by intro i j; unfold corrected; rw [s.sym]; ring) h.unit h.eigen h.dot _
    (by exact_mod_cast (show 0 < s.T+2 by omega)) ts
  have tr : ∑ i, s.corrected i i = 2*(Fintype.card V : ℤ) - 4*s.T := by
    have step (i : V) : s.corrected i i = 2 + 4*s.y i := by
      rcases h.ys i with a|a <;> norm_num [corrected,s.diag,a]
    have y := h.neg
    unfold Y at y
    simp [step, sum_add_distrib, ← mul_sum, y]; ring
  rw [tr] at m
  have mi : (2*r - (Fintype.card V : ℤ) + 1)*(s.T+2) = 2*Fintype.card V - 4*s.T - 2 := by
    exact_mod_cast m
  have d : s.T+2 ∣ 2 := by
    refine ⟨2*(s.T+2)-4-(2*r - (Fintype.card V : ℤ) + 1), ?_⟩
    linear_combination 2*sq + mi
  exact (not_le_of_gt tp) (Int.le_of_dvd (by decide) d)

end Negative
end TruthMines.Results.BookRamsey.System
