module

public import TruthMines.Results.FourRendezvous.FractionalCover

/-!
# Accounting for three surcharges

All three positive increments are recorded separately. For any common
prefix, losses in any one account (or in the first two together) are
bounded by total gains along the full word. This remains true when the
other accounts rise in the same step.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {L : ℝ} {A : Automaton Q α}

structure Charges (Q : Type*) (L : ℝ) where
  x : Finset Q → ℝ
  y : Finset Q → ℝ
  z : Finset Q → ℝ
  bounds : ∀ F, (0 ≤ x F ∧ x F ≤ 2*L) ∧ (0 ≤ y F ∧ y F ≤ 2*L) ∧ (0 ≤ z F ∧ z F ≤ 2*L)
  empty : x ∅ = 0 ∧ y ∅ = 0 ∧ z ∅ = 0

noncomputable def rise (A : Automaton Q α) (p : Finset Q → ℝ) (F : Finset Q) (a : α) : ℝ :=
  max (p (A.preimage F [a]) - p F) 0

noncomputable def drop (A : Automaton Q α) (p : Finset Q → ℝ) (F : Finset Q) (u : List α) : ℝ :=
  max (p F - p (A.preimage F u)) 0

namespace Charges
variable (c : Charges Q L)

noncomputable def cost (F : Finset Q) :=
  (if F = ∅ then 0 else L) + c.x F + c.y F + c.z F

omit [Fintype Q] in
@[simp] lemma cost_empty : c.cost ∅ = 0 := by
  simp [cost,c.empty.1,c.empty.2.1,c.empty.2.2]

omit [Fintype Q] in
lemma base {F : Finset Q} (h : F.Nonempty) : L ≤ c.cost F := by
  unfold cost
  rw [ite_eq_right h.ne_empty]
  obtain ⟨hx,hy,hz⟩ := c.bounds F
  linarith

omit [Fintype Q] in
lemma cost_eq {F : Finset Q} (h : F.Nonempty) :
    c.cost F = L + c.x F + c.y F + c.z F := by simp [cost,h.ne_empty]

omit [Fintype Q] in
lemma eligible_bounds {F : Finset Q} (h : Eligible L c.cost F) :
    c.x F < 2*L ∧ c.y F < 2*L ∧ c.z F < 2*L := by
  have ht := h.2.2
  rw [c.cost_eq h.1] at ht
  obtain ⟨hx,hy,hz⟩ := c.bounds F
  constructor
  · linarith
  constructor <;> linarith

noncomputable def inc (A : Automaton Q α) (F : Finset Q) (a : α) : ℝ :=
  rise A c.x F a + rise A c.y F a + rise A c.z F a

noncomputable def gains (A : Automaton Q α) (F : Finset Q) : List α → ℝ
  | [] => 0
  | a :: w => gains A F w + c.inc A (A.preimage F w) a

lemma inc_nonneg (A : Automaton Q α) (F : Finset Q) (a : α) : 0 ≤ c.inc A F a :=
  add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

lemma inc_bound (A : Automaton Q α) (F : Finset Q) (a : α) : c.inc A F a ≤ 6*L := by
  obtain ⟨h₁,h₂,h₃⟩ := c.bounds F
  obtain ⟨h₁',h₂',h₃'⟩ := c.bounds (A.preimage F [a])
  unfold inc rise
  have bound {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 2*L) (hy : 0 ≤ y ∧ y ≤ 2*L) :
      max (y-x) 0 ≤ 2*L := max_le (by linarith) (by linarith)
  linarith only [bound h₁ h₁',bound h₂ h₂',bound h₃ h₃']

lemma gains_nonneg (A : Automaton Q α) (F : Finset Q) (w : List α) : 0 ≤ c.gains A F w := by
  induction w with
  | nil => simp [gains]
  | cons a w ih => rw [gains]; exact add_nonneg ih (c.inc_nonneg _ _ _)

/-- Subtotals whose changes are paid from the gross increments. -/
def Account (p : Finset Q → ℝ) : Prop :=
  p = c.x + c.y ∨ p = c.y ∨ p = c.z ∨ p = c.cost

private lemma one_step (A : Automaton Q α) (F : Finset Q) (a : α)
    {p : Finset Q → ℝ} (hp : c.Account p) :
    p (A.preimage F [a]) - p F ≤ c.inc A F a ∧
    c.cost (A.preimage F [a]) - p (A.preimage F [a]) ≤ c.cost F - p F + c.inc A F a := by
  have hb : (if A.preimage F [a] = ∅ then (0 : ℝ) else L) ≤ (if F = ∅ then 0 else L) := by
    have hl := (c.bounds F).1
    by_cases h : F = ∅
    · simp [h,Automaton.preimage]
    · rw [ite_eq_right h]
      split <;> linarith
  have h (f : Finset Q → ℝ) :
      f (A.preimage F [a]) - f F ≤ rise A f F a ∧ 0 ≤ rise A f F a :=
    ⟨le_max_left _ _,le_max_right _ _⟩
  rcases hp with rfl|rfl|rfl|rfl <;>
    simp only [Pi.add_apply,inc,cost] <;> constructor <;>
      linarith only [hb,h c.x,h c.y,h c.z]

lemma cost_le (A : Automaton Q α) (F : Finset Q) (w : List α) :
    c.cost (A.preimage F w) ≤ c.cost F + c.gains A F w := by
  induction w with
  | nil => simp [gains]
  | cons a w ih =>
    rw [gains, ← List.singleton_append, pull_append]
    linarith only [ih,(c.one_step A (A.preimage F w) a (p := c.cost)
      (Or.inr (Or.inr (Or.inr rfl)))).1]

lemma account (A : Automaton Q α) {p : Finset Q → ℝ} (hp : c.Account p)
    (F : Finset Q) (u w : List α) :
    c.cost (A.preimage F (u ++ w)) + drop A p (A.preimage F w) u ≤
      c.cost F + c.gains A F (u ++ w) := by
  have h : c.cost (A.preimage F (u ++ w)) - p (A.preimage F (u ++ w)) + p (A.preimage F w)
      ≤ c.cost F + c.gains A F (u ++ w) := by
    induction u with
    | nil => simpa using c.cost_le A F w
    | cons a u ih =>
      rw [List.cons_append,gains,← List.singleton_append,pull_append]
      linarith only [ih,(c.one_step A (A.preimage F (u++w)) a hp).2]
  unfold drop
  rw [← pull_append, add_max]
  exact max_le (by linarith only [h]) (by simpa using c.cost_le A F (u++w))

end Charges

namespace Book

variable {c : Charges Q L} (B : Book L c.cost)

noncomputable def gross (A : Automaton Q α) (w : List α) :=
  ∑ i, B.wt i * c.gains A (B.cell i) w

noncomputable def delta (A : Automaton Q α) (p : Finset Q → ℝ) (w : List α) (a : α) :=
  ∑ i, B.wt i * rise A p (A.preimage (B.cell i) w) a

def Small (A : Automaton Q α) (w : List α) :=
  ∀ i, (A.preimage (B.cell i) w).card ≤ 3

@[simp] lemma gross_nil (A : Automaton Q α) : B.gross A [] = 0 := by
  simp [gross,Charges.gains]

lemma gross_nonneg (A : Automaton Q α) (w : List α) : 0 ≤ B.gross A w :=
  sum_nonneg fun i _ => mul_nonneg (B.nonneg i) (c.gains_nonneg A _ w)

lemma gross_cons (A : Automaton Q α) (a : α) (w : List α) :
    B.gross A (a::w) = B.gross A w + (B.delta A c.x w a + B.delta A c.y w a + B.delta A c.z w a) := by
  simp [gross,delta,Charges.gains,Charges.inc,mul_add,sum_add_distrib]

lemma crude (A : Automaton Q α) (a : α) (w : List α) :
    B.gross A (a::w) - B.gross A w ≤ 6*L := by
  simp only [gross,Charges.gains,mul_add,sum_add_distrib,add_sub_cancel_left]
  refine (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (c.inc_bound A (A.preimage (B.cell i) w) a) (B.nonneg i))).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by linarith [B.prices.pos]) B.mass

lemma drops {p : Finset Q → ℝ} (hp : c.Account p)
    {u w : List α} (hw : B.Small A (u ++ w)) :
    ∑ i, B.wt i * drop A p (A.preimage (B.cell i) w) u ≤ B.gross A (u ++ w) := by
  have hl := B.pull_lower A (u++w)
  have hl' := hl.trans (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (B.budget _ (hw i)) (B.nonneg i))
  have hs := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (c.account A hp (B.cell i) u w) (B.nonneg i)
  simp only [mul_add,sum_add_distrib,B.total] at hs
  unfold gross
  linarith only [hs,hl']

/-- The imbalance of each single shifted test is bounded, including
the case where it disappeared completely. -/
lemma balance {w : List α} (hw : B.Small A w) (i : Idx Q) :
    B.wt i * |load B.p (A.preimage (B.cell i) w) - c.cost (B.cell i)| ≤ B.gross A w := by
  let d (j : Idx Q) := B.wt j *
    (c.cost (B.cell j) + c.gains A (B.cell j) w - load B.p (A.preimage (B.cell j) w))
  have hn (j : Idx Q) : 0 ≤ d j := mul_nonneg (B.nonneg _) (sub_nonneg.mpr
    ((B.budget _ (hw j)).trans (c.cost_le A (B.cell j) w)))
  have ht : ∑ j, d j ≤ B.gross A w := by
    simp only [d,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,B.total,gross]
    linarith only [B.pull_lower A w]
  have hi := (single_le_sum (f := d) (fun j _ => hn j) (mem_univ i)).trans ht
  have hg : B.wt i * c.gains A (B.cell i) w ≤ B.gross A w :=
    single_le_sum (f := fun j => B.wt j * c.gains A (B.cell j) w)
      (fun j _ => mul_nonneg (B.nonneg j) (c.gains_nonneg _ _ _)) (mem_univ i)
  unfold d at hi
  rw [← abs_of_nonneg (B.nonneg i), ← abs_mul, abs_le]
  have ht' := mul_le_mul_of_nonneg_left
    ((B.budget _ (hw i)).trans (c.cost_le A (B.cell i) w)) (B.nonneg i)
  constructor <;> linarith only [hi,hg,ht',mul_nonneg (B.nonneg i) (c.gains_nonneg A (B.cell i) w)]

end Book
end TruthMines.Results.FourRendezvous.Cover
