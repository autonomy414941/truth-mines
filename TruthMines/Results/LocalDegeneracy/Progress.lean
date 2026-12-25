module

public import TruthMines.Results.LocalDegeneracy.Locality

/-!
# Extending a proper partial coloring
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

open TruthMines.Core.Combinatorics

variable {K : Type*} {A : OrderData V} {x y : V}

namespace Scale

variable {P : Scale} {w : V → K → ℚ} {L : V → Finset K} {W : Finset V}

variable {D : Law K} {Z : Zone V} {f : V → K}

def Prefix (A : OrderData V) (W : Finset V) : Prop :=
  ∀ y ∈ W, A.pred y ⊆ W

theorem Paid.extend (pay : P.Paid A W w) (h : P.Bounded w) (pre : Prefix A W)
    (hx : x ∉ W) (ok : P.Allowed w x D) (i : K) :
    P.Paid A (insert x W) (P.update A w x D i) := by
  intro y c
  have same : (∏ z ∈ A.pred y ∩ W, (1+2*P.update A w x D i z c)) =
      ∏ z ∈ A.pred y ∩ W, (1+2*w z c) := by
    refine prod_congr rfl fun z hz => ?_
    have hn : x ∉ A.pred z := fun e => hx (pre z (mem_inter.mp hz).2 e)
    rw [P.fixed hn]
  by_cases e : x ∈ A.pred y
  · have eq : A.pred y ∩ insert x W = insert x (A.pred y ∩ W) := by
      ext z
      by_cases he : z = x <;> simp [he, e]
    have hn : x ∉ A.pred y ∩ W := fun he => hx (mem_inter.mp he).2
    have ne : x ∉ A.pred x := fun he => lt_irrefl _ (A.earlier he)
    rw [eq, prod_insert hn, same, P.fixed ne]
    refine (ok.growth h A i y c).trans ?_
    have mul := mul_le_mul_of_nonneg_right (pay y c) (by linarith [(h x c).1] :
      0 ≤ 1+2*w x c)
    exact mul.trans_eq (by ring)
  · have eq : A.pred y ∩ insert x W = A.pred y ∩ W := by
      ext z
      by_cases he : z = x <;> simp [he, e]
    rw [eq, same, P.fixed e]
    exact pay y c

structure Valid (P : Scale) (A : OrderData V) (Z : Zone V) (L : V → Finset K)
    (W : Finset V) (w : V → K → ℚ) (f : V → K) : Prop where
  pre : Prefix A W
  pay : P.Paid A W w
  bound : P.Bounded w
  safe : Z.Safe (P.penalty A L w)
  colored : ∀ y ∈ W, f y ∈ L y ∧ 0 < w y (f y) ∧ w y (f y) ≤ P.cap
  blocked : ∀ y, ∀ z ∈ W, z ∈ A.pred y → w y (f z) = 0 ∨ P.cap < w y (f z)

theorem Valid.extend (g : P.Valid A Z L W w f) (hx : x ∉ W) (ready : A.pred x ⊆ W)
    (ok : P.Allowed w x D) {i : K} (hi : i ∈ L x) (pos : 0 < D.mass i)
    (safe : Z.Safe (P.penalty A L (P.update A w x D i))) :
    P.Valid A Z L (insert x W) (P.update A w x D i) (fun y => if y = x then i else f y) := by
  refine ⟨?_, g.pay.extend g.bound g.pre hx ok i, ok.bounds g.bound A i, safe, ?_, ?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact ready.trans (subset_insert _ _)
    · exact (g.pre y hy').trans (subset_insert _ _)
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · have ne : y ∉ A.pred y := fun he => lt_irrefl _ (A.earlier he)
      simp only [ite_true, P.fixed ne]
      exact ⟨hi, pos.trans_le (ok.weight i), ok.active i pos⟩
    · have hn : x ∉ A.pred y := fun he => hx (g.pre y hy' he)
      have ne : y ≠ x := fun e => hx (e ▸ hy')
      simp only [ite_eq_right ne, P.fixed hn]
      exact g.colored y hy'
  intro y z hz edge
  by_cases eq : z = x
  · subst z
    simp only [ite_true, update, skip, edge, true_and, and_true]
    by_cases small : w y i ≤ P.cap
    · simp [small]
    · simp [small, lt_of_not_ge small]
  have hw := (mem_insert.mp hz).resolve_left eq
  simp only [ite_eq_right eq]
  rcases g.blocked y z hw edge with hz0 | high
  · simp [update, skip, hz0]
  · simp [update, skip, high.not_ge, high]

end Scale

end TruthMines.Results.LocalDegeneracy
