module

public import TruthMines.Results.FractionalDP.Scores

/-!
# An ordered graph with sparse earlier neighborhoods
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

/-- An order of the conflict graph. Ties are allowed off the edges. -/
structure Scheme (V : Type*) (t d : ℕ) where
  G : SimpleGraph V
  time : V → ℕ
  pred : V → Finset V
  strict : ∀ {i j}, G.Adj i j → time i ≠ time j
  mem : ∀ {i j}, i ∈ pred j ↔ G.Adj i j ∧ time i < time j
  size : ∀ y, #(pred y) ≤ d
  sparse : ∀ y, Sparse G t (pred y)

variable {t d : ℕ} {S : Scheme V t d} {A : Rates t d}
    {w : V → ℝ} {P : Finset V} {x y : V}

namespace Scheme

structure First (S : Scheme V t d) (P : Finset V) (x : V) : Prop where
  fresh : x ∉ P
  le : ∀ ⦃j⦄, j ∉ P → S.time x ≤ S.time j

theorem First.mem (h : S.First P x) (hy : y ∉ P) : x ∈ S.pred y ↔ S.G.Adj x y := by
  rw [S.mem]
  exact ⟨And.left, fun he => ⟨he, lt_of_le_of_ne (h.le hy) (S.strict he)⟩⟩

/-- Only processed predecessors are used to bound the growth so far. -/
def load (S : Scheme V t d) (P : Finset V) (w : V → ℝ) (y : V) :=
  ∑ i ∈ S.pred y ∩ P, w i

theorem First.load_step (h : S.First P x) (hy : y ∉ P) (b : Bool) :
    S.load (insert x P) (A.play S.G P w x b) y =
      S.load P w y + if S.G.Adj x y then w x else 0 := by
  have he : ∑ i ∈ S.pred y ∩ P, A.play S.G P w x b i = S.load P w y :=
    sum_congr rfl fun _ hi => Rates.play_past (mem_inter.mp hi).2 b
  unfold load
  by_cases e : S.G.Adj x y
  · have hx := (h.mem hy).mpr e
    have eq : S.pred y ∩ insert x P = insert x (S.pred y ∩ P) := by
      ext z
      simp only [mem_inter, mem_insert]
      grind
    rw [eq, sum_insert (fun h' => h.fresh (mem_inter.mp h').2), Rates.play_self,
      he, ite_eq_left e, add_comm]
    rfl
  have hx := mt (h.mem hy).mp e
  have eq : S.pred y ∩ insert x P = S.pred y ∩ P := by
    ext z
    simp only [mem_inter, mem_insert]
    grind
  rw [eq, he, ite_eq_right e, add_zero]
  rfl

end Scheme

namespace Rates

def Growth (A : Rates t d) (S : Scheme V t d) (P : Finset V) (w : V → ℝ) : Prop :=
  ∀ y ∉ P, w y ≤ A.p * Real.exp ((1+2*A.c)*S.load P w y)

theorem Growth.live (h : A.Growth S P w) (good : A.Good w) (hy : y ∉ P)
    (hs : ∑ j ∈ S.pred y, w j ≤ A.L) : w y ≤ A.c := by
  apply (h y hy).trans
  apply le_trans _ A.safe
  apply mul_le_mul_of_nonneg_left _ A.init_pos.le
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ A.coef_pos.le
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_left fun i _ _ => good.nn i).trans hs

end Rates

end TruthMines.Results.FractionalDP
