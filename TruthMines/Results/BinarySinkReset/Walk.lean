module

public import TruthMines.Results.BinarySinkReset.Occupancy

@[expose] public section

/-!
# Paying simultaneously for deletions and displacement

The signed displacement adds one on A with an even number of preceding
B's and subtracts one with an odd number. Track two accounts, starting
with opposite signs. Both are monotone on prefixes. On a segment use
the one paying for the sign of its displacement. On the prefix and
suffix use the sum of both accounts. The possible loss is bounded
by 16 at the initial configuration and 5 in total at the two joins.
-/

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.BinarySinkReset

def tick (p : Bool × ℤ) (b : Bool) : Bool × ℤ :=
  if b then (!p.1,p.2) else (p.1,p.2 + if p.1 then -1 else 1)

def orient (w : List Bool) := (w.foldl tick (false,0)).1
def disp (w : List Bool) := (w.foldl tick (false,0)).2

@[simp] lemma orient_nil : orient [] = false := rfl
@[simp] lemma disp_nil : disp [] = 0 := rfl

lemma orient_step (w : List Bool) (b : Bool) :
    orient (w++[b]) = if b then !orient w else orient w := by
  cases b <;> simp [orient,tick]

lemma disp_step (w : List Bool) (b : Bool) :
    disp (w++[b]) = disp w + if b then 0 else if orient w then -1 else 1 := by
  cases b <;> simp [orient,disp,tick]
  rfl

def live (m : ℕ) (w : List Bool) :=
  (engine m).run (univ.erase none) w

lemma live_step (m : ℕ) (w : List Bool) (b : Bool) :
    live m (w++[b]) = (engine m).update (live m w) b := by
  unfold live
  rw [Body.run_append]
  rfl

lemma live_clean (m : ℕ) (w : List Bool) : none ∉ live m w :=
  (engine m).run_clean (notMem_erase _ _) w

lemma live_card (m : ℕ) : (live m []).card = m+9 := by
  simp [live,Place]
  omega

private def plus (m : ℕ) (w : List Bool) : ℤ :=
  w.length + 4 * ((live m w).card : ℤ) - disp w - (bits (live m w)).value (orient w)

private def minus (m : ℕ) (w : List Bool) : ℤ :=
  w.length + 4 * ((live m w).card : ℤ) + disp w - (bits (live m w)).value (!orient w)

private lemma accounts (m : ℕ) (w : List Bool) (b : Bool) :
    plus m w ≤ plus m (w++[b]) ∧ minus m w ≤ minus m (w++[b]) := by
  have hp := (bits (live m w)).valid (orient w)
  have hn := (bits (live m w)).valid (!orient w)
  have hc := live_clean m w
  unfold plus minus
  rw [List.length_append,List.length_singleton,disp_step,orient_step,live_step]
  cases b
  · have hh := shift_card (live m w)
    have h₁ := hp.2.2.2 (bit (live m w) (track (Fin.last m)))
    have h₂ := hn.2.2.2 (bit (live m w) (track (Fin.last m)))
    rw [shift_bits hc]
    cases he : orient w <;> cases hx : (bits (live m w)).x0 <;>
      simp only [he,hx,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
        at h₁ h₂ hh ⊢ <;> omega
  rw [turn_card hc,turn_bits]
  have h₁ := hp.2.2.1
  have h₂ := hn.2.2.1
  simp only [ite_true,Bool.not_not] at h₂ ⊢
  omega

private lemma mono (m : ℕ) {u v : List Bool} (h : u <+: v) :
    plus m u ≤ plus m v ∧ minus m u ≤ minus m v := by
  obtain ⟨t,rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [← List.append_assoc]
    have hh := accounts m (u++t) b
    exact ⟨ih.1.trans hh.1,ih.2.trans hh.2⟩

private lemma between {m : ℕ} {u v w : List Bool} (h : live m w = ∅)
    (hu : u <+: v) (hv : v <+: w) :
    4 * (m+9 : ℤ) + (disp v - disp u) ≤ w.length + 21 ∧
    4 * (m+9 : ℤ) + (disp u - disp v) ≤ w.length + 21 := by
  have hs := mono m (u := []) (v := u) List.nil_prefix
  have hm := mono m hu
  have ht := mono m hv
  have hp := ((bits (live m [])).valid (orient [])).1
  have hn := ((bits (live m [])).valid (!orient [])).1
  have cost (p : List Bool) :
      (bits (live m p)).value (orient p) ≤ (bits (live m p)).value (!orient p) + 5 ∧
      (bits (live m p)).value (!orient p) ≤ (bits (live m p)).value (orient p) + 5 := by
    exact ⟨((bits (live m p)).valid _).2.1,by
      simpa only [Bool.not_not] using ((bits (live m p)).valid (!orient p)).2.1⟩
  have h₁ := cost u
  have h₂ := cost v
  unfold plus minus at hs hm ht
  rw [live_card,List.length_nil] at hs
  rw [h,card_empty] at ht
  omega

theorem pay_range {m : ℕ} {u v w : List Bool} (h : live m w = ∅)
    (hu : u <+: w) (hv : v <+: w) :
    4 * (m+9 : ℤ) + (disp v - disp u) ≤ w.length + 21 := by
  rcases List.prefix_or_prefix_of_prefix hu hv with he|he
  · exact (between h he hv).1
  exact (between h he hu).2

end TruthMines.Results.BinarySinkReset
