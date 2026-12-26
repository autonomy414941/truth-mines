module

public import TruthMines.Results.OddCycleCapacity.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

/-! A block assigns a family of mass 1/2 to every input on a path.
The ordinary binary expansion is Zhu's, with arbitrary marker updates. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.OddCycleCapacity

def Valid (m x : ℕ) := 0 < x ∧ x ≤ 2*m
def Next (x y : ℕ) := x+1 = y ∨ y+1 = x
def End (m x : ℕ) := x = 1 ∨ x = 2*m

structure Block (k m d : ℕ) where
  table : ℕ → Family k d
  half : ∀ x, Valid m x → (table x).mass = 1/2
  within : ∀ x, Valid m x → ∀ i j, i ≠ j → ((table x).pat i).Sep ((table x).pat j)
  across : ∀ x y, Valid m x → Valid m y → Next x y →
    ∀ i j, ((table x).pat i).Sep ((table y).pat j)
  expose : ∀ x, Valid m x → End m x → ∀ i, ((table x).pat i).Hit

variable {k m d e x y : ℕ} {a b : Fin 2}

def L (x : ℕ) (b : Fin 2) := x + 2*b.val
def R (x : ℕ) (b : Fin 2) := 2*x - b.val

theorem Valid.left (h : Valid m x) (b : Fin 2) : Valid (m+1) (L x b) := by
  unfold Valid L at *
  omega

theorem Valid.right (h : Valid m x) (b : Fin 2) : Valid (2*m) (R x b) := by
  unfold Valid R at *
  omega

theorem End.children (h : End m x) (b : Fin 2) :
    End (m+1) (L x b) ∨ End (2*m) (R x b) := by
  unfold End L R at *
  omega

theorem Next.children (h : Next x y) (a b : Fin 2) :
    Next (L x a) (L y b) ∨ Next (R x a) (R y b) := by
  unfold Next L R at *
  omega

theorem copies (hx : Valid m x) (h : a ≠ b) : Next (R x a) (R x b) := by
  unfold Valid Next R at *
  omega

namespace Block

def Bound (A : Block k m d) (C : ℝ) : Prop := ∀ x, Valid m x → (A.table x).cost ≤ C

theorem Bound.mono {A : Block k m d} {C D : ℝ} (h : A.Bound C) (h' : C ≤ D) :
    A.Bound D := fun x hx => (h x hx).trans h'

/-- The two last right leaves on a distinguished chain use opposite folds.
At side 2k−4 the surplus is folded at the low end. -/
def fold (k m x : ℕ) :=
  if m + 4 = 2*k then
    if x ≤ 2*(m-k) then 2 - x%2 else x - 2*(m-k)
  else if x ≤ 2*k then x else 2*k - x%2

theorem fold_valid (hk : 0 < k) (hm : k ≤ m) (hx : Valid m x) :
    Valid k (fold k m x) := by
  unfold Valid fold at *
  split_ifs <;> omega

theorem fold_next (hk : 0 < k) (hm : k ≤ m) (hx : Valid m x) (hy : Valid m y)
    (h : Next x y) : Next (fold k m x) (fold k m y) := by
  unfold Valid Next fold at *
  split_ifs <;> omega

theorem fold_end (hk : 0 < k) (hm : k ≤ m) (h : End m x) : End k (fold k m x) := by
  unfold End fold at *
  split_ifs <;> omega

def leaf (hk : 0 < k) (hm : k ≤ m) : Block k m 1 where
  table x := Family.pure (Pattern.letter k (fold k m x))
  half x hx := by
    rw [Family.mass_pure, Pattern.weight, Pattern.fixed_letter (fold_valid hk hm hx)]
    simp
  within _ _ i j h := (h (Subsingleton.elim i j)).elim
  across _ _ hx hy h _ _ := Pattern.sep_letter (fold_valid hk hm hx)
    (fold_valid hk hm hy) (fold_next hk hm hx hy h)
  expose _ hx h _ := Pattern.hit_letter (fold_valid hk hm hx).2 (fold_end hk hm h)

theorem bound_leaf (hk : 0 < k) (hm : k ≤ m) : (leaf hk hm).Bound 1 := by
  intro x hx
  simp only [leaf, Family.cost_pure, Pattern.weight, Pattern.fixed_letter (fold_valid hk hm hx)]
  norm_num

def split (A : Block k (m+1) d) (B : Block k (2*m) e)
    (H D : ℕ → Fin 2 → Prop) : Block k m (d+e) where
  table x := Family.two fun b =>
    ((A.table (L x b)).prod (B.table (R x b))).mark (H x b) (D x b)
  half x hx := by
    simp only [Family.mass_two, Family.mass_mark, Family.mass_prod,
      A.half _ (hx.left _), B.half _ (hx.right _)]
    norm_num
  within x hx := by
    rintro ⟨i,u,v⟩ ⟨j,w,z⟩ hn
    by_cases hij : i = j
    · subst j
      by_cases hw : u = w
      · subst w
        exact (B.within _ (hx.right i) v z (by intro h; subst z; contradiction)).right
          ((A.table _).pat u) ((A.table _).pat u)
      · exact (A.within _ (hx.left i) u w hw).left ((B.table _).pat v) ((B.table _).pat z)
    · exact (B.across _ _ (hx.right i) (hx.right j) (copies hx hij) v z).right
        ((A.table _).pat u) ((A.table _).pat w)
  across x y hx hy h := by
    rintro ⟨i,u,v⟩ ⟨j,w,z⟩
    rcases h.children i j with hl | hr
    · exact (A.across _ _ (hx.left i) (hy.left j) hl u w).left
        ((B.table _).pat v) ((B.table _).pat z)
    · exact (B.across _ _ (hx.right i) (hy.right j) hr v z).right
        ((A.table _).pat u) ((A.table _).pat w)
  expose x hx h := by
    rintro ⟨i,u,v⟩
    rcases h.children i with hl | hr
    · exact (A.expose _ (hx.left i) hl u).left ((B.table _).pat v)
    · exact (B.expose _ (hx.right i) hr v).right ((A.table _).pat u)

theorem bound_split {A : Block k (m+1) d} {B : Block k (2*m) e} {C D : ℝ}
    (ha : A.Bound C) (hb : B.Bound D) (h l : ℕ → Fin 2 → Prop) :
    (split A B h l).Bound (C+D) := by
  intro x hx
  simp only [split, Family.cost_two, Family.cost_mark, Family.cost_prod,
    A.half _ (hx.left _), B.half _ (hx.right _)]
  linarith [ha _ (hx.left 0), ha _ (hx.left 1), hb _ (hx.right 0), hb _ (hx.right 1)]

end Block
end TruthMines.Results.OddCycleCapacity
