module

public import TruthMines.Results.OddCycleCapacity.Release
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

/-! The right child controls a shortcut in the left child. This is
used repeatedly in disjoint subtrees of the original expansion. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.OddCycleCapacity

variable {k m d e f x y : ℕ}

namespace Block

def trigger (b : Fin 2) (p : Pattern k d) : Prop :=
  if b.val = 0 then p.low else p.high

variable (G : Block k (2*m) f) (A : Block k (m+1+1) d) (B : Block k (2*(m+1)) e)

def branch (x : ℕ) (b : Fin 2) : Family k (f+(d+e)) :=
  (G.table (R x b)).bind fun p => A.release B (L x b) b (trigger b p)

private theorem increasing (sg : Signals G) (hx : Valid m x) (hy : Valid m y)
    (h : Next x y) (b c : Fin 2) (he : L x b + 1 = L y c) :
    ∀ i j, ((G.branch A B x b).pat i).Sep ((G.branch A B y c).pat j) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  let p := (G.table (R x b)).pat i
  let q := (G.table (R y c)).pat j
  by_cases hn : p.Sep q
  · exact hn.left ((A.release B (L x b) b (trigger b p)).pat u)
      ((A.release B (L y c) c (trigger c q)).pat v)
  have link (hb : b.val = 1 ∨ c.val = 0) : b = c ∧
      (p.high → q.high) ∧ (q.low → p.low) := by
    have hh : b = c ∧ x+1 = y := by unfold L at he; unfold Next at h; omega
    exact ⟨hh.1, sg.ordered _ _ (hx.right b) (hy.right c) (by unfold R; omega)
      (by unfold Valid at hx; unfold R; omega) i j hn⟩
  have hh : trigger b p → b.val = 1 → trigger c q ∧ c.val = 1 := by
    intro ht hb
    obtain ⟨hc,up,_⟩ := link (Or.inl hb)
    subst c
    exact ⟨by simpa [trigger, hb] using up (by simpa [trigger, hb] using ht), hb⟩
  have hl : trigger c q → c.val = 0 → trigger b p ∧ b.val = 0 := by
    intro ht hc
    obtain ⟨hb,_,down⟩ := link (Or.inr hc)
    subst b
    exact ⟨by simpa [trigger, hc] using down (by simpa [trigger, hc] using ht), hc⟩
  exact (A.release_next B (hx.left b) (hy.left c) he b c _ _ hh hl u v).right p q

def prune (sg : Signals G) : Block k m (f+(d+e)) where
  table x := Family.two (G.branch A B x)
  half x hx := by
    have hh (b : Fin 2) : (G.branch A B x b).mass = 1/4 :=
      Family.mass_bind_half (G.table (R x b))
        (fun p => A.release B (L x b) b (trigger b p))
        (G.half _ (hx.right b))
        fun i => release_half A B (hx.left b) b (trigger b ((G.table (R x b)).pat i))
    rw [Family.mass_two, hh, hh]
    norm_num
  within x hx := by
    rintro ⟨b,i,u⟩ ⟨c,j,v⟩ hn
    by_cases h : b = c
    · subst c
      by_cases he : i = j
      · subst j
        exact (A.release_within B (hx.left b) b (trigger b ((G.table _).pat i))
          u v (by intro h; subst v; contradiction)).right
            ((G.table _).pat i) ((G.table _).pat i)
      · exact (G.within _ (hx.right b) i j he).left
          ((A.release B (L x b) b (trigger b ((G.table (R x b)).pat i))).pat u)
          ((A.release B (L x b) b (trigger b ((G.table (R x b)).pat j))).pat v)
    · exact (G.across _ _ (hx.right b) (hx.right c) (copies hx h) i j).left
        ((A.release B (L x b) b (trigger b ((G.table (R x b)).pat i))).pat u)
          ((A.release B (L x c) c (trigger c ((G.table (R x c)).pat j))).pat v)
  across x y hx hy h := by
    rintro ⟨b,i⟩ ⟨c,j⟩
    rcases h.children b c with (he|he) | hr
    · exact increasing G A B sg hx hy h b c he i j
    · exact (increasing G A B sg hy hx (Or.symm h) c b he j i).symm
    · exact (G.across _ _ (hx.right b) (hy.right c) hr i.1 j.1).left
        ((A.release B (L x b) b (trigger b ((G.table (R x b)).pat i.1))).pat i.2)
        ((A.release B (L y c) c (trigger c ((G.table (R y c)).pat j.1))).pat j.2)
  expose x hx h := by
    rintro ⟨b,i,u⟩
    let p := (G.table (R x b)).pat i
    by_cases ht : trigger b p
    · have hp : p.high ∨ p.low := by unfold trigger at ht; split at ht <;> tauto
      exact (sg.hit _ (hx.right b) i hp).left
        ((A.release B (L x b) b (trigger b ((G.table (R x b)).pat i))).pat u)
    rcases h.children b with hl | hr
    · exact (release_hit A B (hx.left b) hl b ht u).right p
    · exact (G.expose _ (hx.right b) hr i).left
        ((A.release B (L x b) b (trigger b ((G.table (R x b)).pat i))).pat u)

theorem bound_prune {C D F : ℝ} (sg : Signals G) (pg : Frequent G)
    (hg : G.Bound F) (ha : A.Bound C) (hb : B.Bound D) (hd : 0 ≤ D)
    (hk : 2*m+3 ≤ k) :
    (G.prune A B sg).Bound (F + C + 15/16 * D) := by
  intro x hx
  have hh (b : Fin 2) : (G.branch A B x b).cost ≤
      (F + (C+D) - (G.table (R x b)).prob (trigger b) * D) / 2 := by
    have h := (G.table (R x b)).cost_bind_le
      (fun p => A.release B (L x b) b (trigger b p)) (trigger b) (C+D) D
      (G.half _ (hx.right b)) (fun i => release_half A B (hx.left b) b (trigger b ((G.table (R x b)).pat i)))
      (fun i => release_cost A B ha hb (hx.left b) b (trigger b ((G.table (R x b)).pat i)))
    exact h.trans (by linarith [hg _ (hx.right b)])
  have ht : trigger (k := k) (d := f) 0 = Pattern.low := by funext p; simp [trigger]
  have hs : trigger (k := k) (d := f) 1 = Pattern.high := by funext p; simp [trigger]
  have h₀ := hh 0
  have h₁ := hh 1
  rw [ht] at h₀
  rw [hs] at h₁
  have he := mul_le_mul_of_nonneg_right (pg.saving hk hx) hd
  unfold hi lo at he
  change (Family.two (G.branch A B x)).cost ≤ _
  rw [Family.cost_two]
  linarith

end Block
end TruthMines.Results.OddCycleCapacity
