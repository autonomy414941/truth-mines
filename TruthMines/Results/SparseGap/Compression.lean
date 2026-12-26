module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compressing an exponent set while preserving moments

Apply simultaneous Dirichlet approximation, then *subtract* the approximating
integer vector. With denominator less than half the selected coordinate, the
remainder has exactly the same short additive relations, including repetitions.
-/

@[expose] public section

namespace TruthMines.Results.SparseGap

open Finset

variable {ι : Type*} {d N q : ℕ}

private def Near (Q d q a b : ℕ) : Prop :=
  Q * (q * a) ≤ Q * (d * b) + d ∧ Q * (d * b) ≤ Q * (q * a) + d

private lemma cell {Q u v : ℕ} (hd : 0 < d)
    (h : Q * (u % d) / d = Q * (v % d) / d) :
    Q * (u % d) ≤ Q * (v % d) + d := by
  have ha := Nat.lt_mul_div_succ (Q * (u % d)) hd
  rw [h, mul_add, mul_one, mul_comm d] at ha
  exact ha.le.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

private lemma approx_sub {Q a x y : ℕ} (hd : 0 < d) (hxy : x ≤ y)
    (h : Q * ((x*a) % d) / d = Q * ((y*a) % d) / d) :
    Near Q d (y-x) a (y*a/d - x*a/d) := by
  have h1 := cell hd h
  have h2 := cell hd h.symm
  have h3 := congrArg (Q * ·) (Nat.div_add_mod (x*a) d)
  have h4 := congrArg (Q * ·) (Nat.div_add_mod (y*a) d)
  have h5 := congrArg (fun z ↦ Q * (z * a)) (Nat.sub_add_cancel hxy)
  have h6 := congrArg (fun z ↦ Q * (d * z)) (Nat.sub_add_cancel
    (Nat.div_le_div_right (Nat.mul_le_mul_right a hxy) (c := d)))
  constructor <;> linarith

private lemma simultaneous [Fintype ι] (a : ι → ℕ) {Q : ℕ} (hQ : 0 < Q) (hd : 0 < d) :
    ∃ (q : ℕ) (b : ι → ℕ), 0 < q ∧ q ≤ Q ^ Fintype.card ι ∧
      (∀ i, Near Q d q (a i) (b i)) ∧ ∀ i, a i = d → b i = q := by
  classical
  let f : Fin (Q ^ Fintype.card ι + 1) → ι → Fin Q := fun j i ↦
    ⟨Q * (((j : ℕ)*a i) % d) / d, (Nat.div_lt_iff_lt_mul hd).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hd) hQ)⟩
  have he : ∃ x y, x < y ∧ f x = f y := by
    obtain ⟨x,y,hne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by simp)
    rcases hne.lt_or_gt with hlt | hlt
    · exact ⟨x,y,hlt,h⟩
    · exact ⟨y,x,hlt,h.symm⟩
  obtain ⟨x,y,hxy,h⟩ := he
  refine ⟨y.val - x.val,fun i ↦ y.val*a i/d - x.val*a i/d,
    Nat.sub_pos_of_lt hxy, (Nat.sub_le _ _).trans (Nat.le_of_lt_succ y.isLt), ?_, ?_⟩
  · intro i
    exact approx_sub hd (Fin.le_iff_val_le_val.mp hxy.le)
      (congrArg Fin.val (congrFun h i))
  · intro i hi
    simp [hi, Nat.mul_div_cancel _ hd]


/-- The relations needed for the even moments through order 2N. -/
def Matches (N : ℕ) (a b : ι → ℕ) : Prop :=
  ∀ n ≤ N, ∀ u v : Fin n → ι, (∑ j, a (u j)) = ∑ j, a (v j) ↔
    (∑ j, b (u j)) = ∑ j, b (v j)

private lemma coord_le {a b : ℕ} (hN : 0 < N) (hd : 2*q < d)
    (h : Near (4*N) d q a b) : b ≤ a := by
  by_contra! hlt
  have hd0 : 0 < d := by omega
  have h1 := Nat.mul_le_mul_left (4*N*d) (show a+1 ≤ b from hlt)
  have h2 := Nat.mul_le_mul_left (4*N*a) (show q ≤ d by omega)
  have h3 := Nat.mul_le_mul_right d (show 1 ≤ N from hN)
  linarith only [h.2,h1,h2,h3,hd0]

private lemma total_error {a b : ι → ℕ} (hN : 0 < N) (hd : 2*q < d)
    (h : ∀ i, Near (4*N) d q (a i) (b i)) {n : ℕ} (hn : n ≤ N) (u : Fin n → ι) :
    let A := ∑ j, a (u j)
    let R := ∑ j, (a (u j) - b (u j))
    4*N*(d-q)*A ≤ 4*N*d*R + N*d ∧ 4*N*d*R ≤ 4*N*(d-q)*A + N*d := by
  let A := ∑ j, a (u j)
  let R := ∑ j, (a (u j) - b (u j))
  let B := ∑ j, b (u j)
  have h1 := sum_le_sum (s := univ) fun j _ ↦ (h (u j)).1
  have h2 := sum_le_sum (s := univ) fun j _ ↦ (h (u j)).2
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1 h2
  have h3 : R + B = A := by
    unfold R B A
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (coord_le hN hd (h (u j)))
  have h4 := congrArg (fun z ↦ 4*N*d*z) h3
  have h5 := congrArg (fun z ↦ 4*N*z*A) (Nat.sub_add_cancel (show q ≤ d by omega))
  change 4*N*(q*A) ≤ 4*N*(d*B) + n*d at h1
  change 4*N*(d*B) ≤ 4*N*(q*A) + n*d at h2
  change 4*N*(d-q)*A ≤ 4*N*d*R + N*d ∧ 4*N*d*R ≤ 4*N*(d-q)*A + N*d
  constructor <;> linarith only [h1,h2,h4,h5,Nat.mul_le_mul_right d hn]

private lemma order_recover {x y u v : ℕ} (hN : 0 < N) (hd : 2*q < d)
    (hx : 4*N*(d-q)*x ≤ 4*N*d*u + N*d)
    (hy : 4*N*d*v ≤ 4*N*(d-q)*y + N*d) (hu : u ≤ v) : x ≤ y := by
  by_contra! hlt
  have h1 := Nat.mul_le_mul_left (4*N*(d-q)) (show y+1 ≤ x from hlt)
  have h2 := Nat.mul_le_mul_left (4*N*d) hu
  have h3 := Nat.mul_lt_mul_of_pos_left (show d < 2*(d-q) by omega) hN
  linarith

private lemma order_forward {x y u v : ℕ} (hN : 0 < N) (hd : 2*q < d)
    (hx : 4*N*d*u ≤ 4*N*(d-q)*x + N*d)
    (hy : 4*N*(d-q)*y ≤ 4*N*d*v + N*d) (he : x ≤ y) : u ≤ v := by
  by_contra! hlt
  have h1 := Nat.mul_le_mul_left (4*N*d) (show v+1 ≤ u from hlt)
  have h2 := Nat.mul_le_mul_left (4*N*(d-q)) he
  have h3 : 0 < N*d := Nat.mul_pos hN (by omega)
  linarith

private lemma subtract_matches {a b : ι → ℕ} (hN : 0 < N) (hd : 2*q < d)
    (h : ∀ i, Near (4*N) d q (a i) (b i)) :
    Matches N a (fun i ↦ a i - b i) := by
  intro n hn u v
  obtain ⟨hu,hu'⟩ := total_error hN hd h hn u
  obtain ⟨hv,hv'⟩ := total_error hN hd h hn v
  exact ⟨fun he ↦ le_antisymm (order_forward hN hd hu' hv he.le)
    (order_forward hN hd hv' hu he.ge),fun he ↦ le_antisymm (order_recover hN hd hu hv' he.le)
    (order_recover hN hd hv hu' he.ge)⟩



/-- Relabel the exponents by a short interval. -/
theorem compress [Fintype ι] (a : ι → ℕ) (ha : Function.Injective a) (hN : 0 < N) :
    ∃ b : ι → ℕ, Function.Injective b ∧ Matches N a b ∧
      ∀ i, b i ≤ 2 * (4*N) ^ Fintype.card ι := by
  classical
  induction hx : ∑ i, a i using Nat.strong_induction_on generalizing a with
  | h x ih =>
    by_cases h : ∀ i, a i ≤ 2 * (4*N) ^ Fintype.card ι
    · exact ⟨a,ha,fun _ _ _ _ ↦ Iff.rfl,h⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨q,b,hq,hq',he,hb⟩ := simultaneous a (show 0 < 4*N by positivity)
      (Nat.zero_lt_of_lt hi)
    have hd : 2*q < a i := (Nat.mul_le_mul_left 2 hq').trans_lt hi
    let r := fun j ↦ a j - b j
    have hr : Matches N a r := subtract_matches hN hd he
    have hir : Function.Injective r := by
      intro j l hjl
      have h := hr 1 hN (fun _ ↦ j) (fun _ ↦ l)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_one,one_mul] at h
      exact ha (h.mpr hjl)
    have hlt : ∑ j, r j < x := by
      rw [← hx]
      apply sum_lt_sum (fun j _ ↦ Nat.sub_le _ _)
      refine ⟨i,mem_univ _,?_⟩
      change a i - b i < a i
      rw [hb i rfl]
      omega
    obtain ⟨c,hc,hmc,hc'⟩ := ih _ hlt r hir rfl
    exact ⟨c,hc,fun n hn u v ↦ (hr n hn u v).trans (hmc n hn u v),hc'⟩


end TruthMines.Results.SparseGap
