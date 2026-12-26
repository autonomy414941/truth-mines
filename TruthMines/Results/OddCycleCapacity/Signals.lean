module

public import TruthMines.Results.OddCycleCapacity.Block
import Mathlib.Tactic.SplitIfs

/-!
Signals propagate along the left children of ordinary splits. At side k−1
the right leaf can signal a high hit, and at side k−2 it can signal a low
hit. The key invariant is order on each parity class, up to separation.
-/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.OddCycleCapacity

variable {k m d e : ℕ}

structure Signals (A : Block k m d) : Prop where
  hit : ∀ x, Valid m x → ∀ i, let p := (A.table x).pat i
    p.high ∨ p.low → p.Hit
  ordered : ∀ x y, Valid m x → Valid m y → x ≤ y → x%2 = y%2 →
    ∀ i j, let p := (A.table x).pat i; let q := (A.table y).pat j
    ¬p.Sep q → (p.high → q.high) ∧ (q.low → p.low)

def High (k m x : ℕ) (b : Fin 2) := m+1 = k ∧ k ≤ x ∧ b.val = 0
def Low (k m x : ℕ) (b : Fin 2) := m+2 = k ∧ x < m ∧ b.val = 1

/-- Only the two designated right leaves have to generate new signals. -/
structure Source (m : ℕ) (B : Block k (2*m) e) : Prop where
  hit : ∀ x, Valid m x → ∀ b i, High k m x b ∨ Low k m x b →
    ((B.table (R x b)).pat i).Hit
  ordered : ∀ x y, Valid m x → Valid m y → x ≤ y → ∀ a b i j,
    ¬((B.table (R x a)).pat i).Sep ((B.table (R y b)).pat j) →
    (High k m x a → High k m y b) ∧ (Low k m y b → Low k m x a)

theorem Source.early (B : Block k (2*m) e) (h : m+2 < k) : Source m B where
  hit := by intros; unfold High Low at *; omega
  ordered := by intros; unfold High Low; omega

theorem Source.leaf (hk : 0 < k) (hm : k ≤ 2*m) :
    Source m (Block.leaf hk hm) where
  hit x hx b i h := by
    apply Pattern.hit_letter (Block.fold_valid hk hm (hx.right b)).2
    unfold High Low Valid Block.fold R at *
    split_ifs <;> omega
  ordered x y hx hy he a b i j hn := by
    have neq : ¬ Next (Block.fold k (2*m) (R x a)) (Block.fold k (2*m) (R y b)) :=
      fun h => hn (Pattern.sep_letter (Block.fold_valid hk hm (hx.right a))
        (Block.fold_valid hk hm (hy.right b)) h)
    unfold High Low Valid Next Block.fold R at *
    split_ifs at neq <;> omega

namespace Signals

theorem leaf (hk : 0 < k) (hm : k ≤ m) : Signals (Block.leaf hk hm) where
  hit _ _ _ h := (h.elim id id).elim
  ordered _ _ _ _ _ _ _ _ _ := ⟨id,id⟩

theorem extend {A : Block k (m+1) d} {B : Block k (2*m) e}
    (sa : Signals A) (sb : Source m B) :
    Signals (Block.split A B (High k m) (Low k m)) where
  hit := by
    rintro x hx ⟨b,i,j⟩ p h
    rcases h with (h | h) | (h | h)
    · exact (sa.hit _ (hx.left b) i (Or.inl h)).left ((B.table _).pat j)
    · exact (sb.hit _ hx b j (Or.inl h)).right ((A.table _).pat i)
    · exact (sa.hit _ (hx.left b) i (Or.inr h)).left ((B.table _).pat j)
    · exact (sb.hit _ hx b j (Or.inr h)).right ((A.table _).pat i)
  ordered := by
    rintro x y hx hy he hp ⟨a,i,j⟩ ⟨b,u,v⟩ p q hn
    have nr : ¬((B.table (R x a)).pat j).Sep ((B.table (R y b)).pat v) :=
      fun h => hn (h.right ((A.table _).pat i) ((A.table _).pat u))
    have nl : ¬((A.table (L x a)).pat i).Sep ((A.table (L y b)).pat u) :=
      fun h => hn (h.left ((B.table _).pat j) ((B.table _).pat v))
    have heq : x = y → a = b := by
      intro h
      subst y
      by_contra h'
      exact nr (B.across _ _ (hx.right a) (hx.right b) (copies hx h') j v)
    have h₁ := sa.ordered _ _ (hx.left a) (hy.left b)
      (by unfold L; omega) (by unfold L; omega) i u nl
    have h₂ := sb.ordered x y hx hy he a b j v nr
    exact ⟨Or.imp h₁.1 h₂.1, Or.imp h₁.2 h₂.2⟩

end Signals
end TruthMines.Results.OddCycleCapacity
