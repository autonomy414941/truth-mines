module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import TruthMines.Results.FourRendezvous.Overlap
public import TruthMines.Results.FourRendezvous.Rectangles

/-!
# Stability of rectangles maximizing the score

First choose a short interval on which the maximum drops very little.
A maximizing rectangle at the end of the interval still has nearly
maximal score after any short return. If the total size of its sides
exceeds the maximum closed degree by a margin, any overlap on the
smaller side forces an overlap on the larger one. Uncrossing bounds
the size of the two differences on the smaller side.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open scoped Classical


namespace TruthMines.Results.FourRendezvous

/-- Number of steps in the slow-rectangle argument at precision `1/q`. -/
def steps (q : ℕ) := (4*q+8)*q^4

def cap (q n : ℕ) := (2*q+2)*n^2

variable {q n e D a b t B : ℕ}

lemma steps_pos (hq : 0 < q) : 0 < steps q := by unfold steps; positivity

lemma loss_le (hq : 0 < q) (he : steps q * e ≤ n) : e ≤ n/q^2 := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < q^2)).mpr
  rw [mul_comm]
  apply le_trans _ he
  apply Nat.mul_le_mul_right
  exact (Nat.pow_le_pow_right hq (by decide : 2 ≤ 4)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

private lemma budget (hq : 0 < q) (he : steps q * e ≤ n) :
    cap q n / steps q + (2*q+4)*e*n < (n/q^2+1)^2 := by
  have hh : q^4 * (cap q n / steps q + (2*q+4)*e*n) ≤ n^2 := by
    have hu := Nat.mul_div_le (cap q n) (steps q)
    have hv := Nat.mul_le_mul_right ((2*q+4)*n) he
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4*q+8)
    unfold steps cap at *
    linarith only [hu,hv,Nat.zero_le (n^2)]
  have hs := Nat.lt_mul_div_succ n (show 0 < q^2 by positivity)
  have hsq := Nat.pow_lt_pow_left hs (by decide : 2 ≠ 0)
  rw [mul_pow, ← pow_mul] at hsq
  exact Nat.lt_of_mul_lt_mul_left (hh.trans_lt hsq)

private lemma good_size {x y : ℕ} (hn : 0 < n) (hq : 0 < q) (ha : a ≤ n) (hb : b ≤ n)
    (hx : D + 8*(n/q+1) ≤ x+y) (hs : score (q*n) x y ≤ score (q*n) a b) :
    D + 6*(n/q+1) ≤ a+b := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < q*n)
  unfold score at hs
  linarith only [hs,Nat.zero_le (x^2),Nat.zero_le (y^2),Nat.pow_le_pow_left ha 2,
    Nat.pow_le_pow_left hb 2, Nat.mul_le_mul_left (q*n) hx,
    Nat.mul_le_mul_right n (Nat.lt_mul_div_succ n hq).le]

private lemma square_loss {a' : ℕ} (h : a ≤ a'+e) (ha : a ≤ n) (ha' : a' ≤ n) :
    a^2 ≤ a'^2 + 2*e*n := by
  linarith only [Nat.mul_le_mul_right (a+a') h,
    Nat.mul_le_mul_left e (Nat.add_le_add ha ha')]

private lemma score_loss {a' b' : ℕ} (hx : a ≤ a'+e) (hy : b ≤ b'+e)
    (ha : a ≤ n) (hb : b ≤ n) (ha' : a' ≤ n) (hb' : b' ≤ n) :
    score (q*n) a b ≤ score (q*n) a' b' + (2*q+4)*e*n := by
  unfold score
  linarith only [square_loss hx ha ha',square_loss hy hb hb',
    Nat.mul_le_mul_left (q*n) (Nat.add_le_add hx hy)]

variable {Q α : Type*} {A : Automaton Q α} {R X Y : Finset Q}

private lemma peak_cap (hR : R.card ≤ n) (A : Automaton Q α) (q t : ℕ) :
    peak A R (q*n) t ≤ cap q n := by
  apply peak_le
  intro X Y h
  have hx := (card_le_card h.left).trans hR
  have hy := (card_le_card h.right).trans hR
  unfold score cap
  linarith only [Nat.pow_le_pow_left hx 2, Nat.pow_le_pow_left hy 2,
    Nat.mul_le_mul_left (q*n) (Nat.add_le_add hx hy)]

lemma stable_rectangle (hR : R.card ≤ n) (hn : 0 < n) (hq : 0 < q)
    (f : Rectangle A R (t+steps q*(2*B)) X Y) (hs : D + 8*(n/q+1) ≤ X.card+Y.card) :
    ∃ s U V, t ≤ s ∧ Rectangle A R (s+2*B) U V ∧ U.card ≤ V.card ∧
      D + 6*(n/q+1) ≤ U.card + V.card ∧
      peak A R (q*n) s ≤ score (q*n) U.card V.card + cap q n / steps q := by
  obtain ⟨i,hi,hstep⟩ := exists_calm_step
    (seq := fun s => cap q n - peak A R (q*n) s)
    (fun s => Nat.sub_le_sub_left (peak_mono (Nat.le_succ s)) _)
    (fun _ => Nat.sub_le _ _) (steps_pos hq) t (2*B)
  let s := t+i*(2*B)
  rw [add_mul i, one_mul, ← add_assoc] at hstep
  obtain ⟨U,V,g,hUV,heq⟩ := peak_exists (f.xl.mono f.left) A (q*n) (s+2*B)
  refine ⟨s,U,V,Nat.le_add_right _ _,g,hUV,?_,?_⟩
  · have hlo := Nat.mul_le_mul_right (2*B) hi
    rw [Nat.succ_mul] at hlo
    have hf := f.mono (show s+2*B ≤ t+steps q*(2*B) by unfold s; omega)
    exact good_size hn hq ((card_le_card g.left).trans hR) ((card_le_card g.right).trans hR)
      hs (hf.le_peak.trans heq.le)
  · have := peak_cap hR A q s
    rw [← heq]
    unfold s at *
    omega

variable [DecidableEq Q]

private lemma right_inter {U V : Finset Q}
    (f : Rectangle A R t X Y) (g : Rectangle A R t U V)
    (hd : ∀ x ∈ R, #(bipartiteAbove (Slow A t) R x) ≤ D)
    (hxu : (X ∩ U).Nonempty) (h : D < Y.card+V.card) : (Y ∩ V).Nonempty := by
  have := (f.combine g hxu).right_le hd
  have := card_union_add_card_inter Y V
  rw [← card_pos]
  omega

private lemma overlap_of_product {U V : Finset Q}
    (hu : a ≤ U.card+e) (hv : a ≤ V.card+e) (he : e ≤ b)
    (h : #(U \ V)* #(V \ U) < (b+1)^2) : a ≤ #(U ∩ V) + 2*b := by
  have h₁ := card_sdiff_add_card_inter U V
  have h₂ := card_sdiff_add_card_inter V U
  rw [inter_comm V U] at h₂
  by_contra hh
  rw [sq] at h
  exact (not_le_of_gt h) (Nat.mul_le_mul (by omega) (by omega))

/-- Uniform overlap for every two short translates of the smaller side. -/
lemma large_overlap (hR : R.card ≤ n) (hq : 0 < q) (he : steps q * e ≤ n)
    (hloss : ∀ u, Return A R (2*B) u → R.card ≤ #(A.image R u) + e)
    (hd : ∀ x ∈ R, #(bipartiteAbove (Slow A t) R x) ≤ D)
    (f : Rectangle A R (t+2*B) X Y) (hxy : X.card ≤ Y.card)
    (hs : D + 6*(n/q+1) ≤ X.card+Y.card)
    (hpeak : peak A R (q*n) t ≤ score (q*n) X.card Y.card + cap q n / steps q)
    (u : List α) (hu : Return A R (2*B) u) (w : List α) (hw : Return A R (2*B) w)
    (huw : (A.image X u ∩ A.image X w).Nonempty) :
    X.card ≤ #(A.image X u ∩ A.image X w) + 2*(n/q^2) := by
  have hh := loss_le hq he
  have hr : n/q^2 ≤ n/q := Nat.div_le_div_left (Nat.le_self_pow (by decide) _) hq
  have shift {v} (hv : Return A R (2*B) v) :=
    f.shift (show v.length+t ≤ t+2*B by have := hv.1; omega) hv.2
  have hi := right_inter (shift hu) (shift hw) hd huw (by
    have := loss_on_subset f.right (hloss u hu)
    have := loss_on_subset f.right (hloss w hw)
    omega)
  have close {v} (hv : Return A R (2*B) v) :
      peak A R (q*n) t ≤ score (q*n) #(A.image X v) #(A.image Y v) +
        (cap q n / steps q + (2*q+4)*e*n) := by
    have h := score_loss (q := q) (loss_on_subset f.left (hloss v hv))
      (loss_on_subset f.right (hloss v hv)) ((card_le_card f.left).trans hR)
      ((card_le_card f.right).trans hR) ((card_le_card (shift hv).left).trans hR)
      ((card_le_card (shift hv).right).trans hR)
    omega
  have h := uncross (shift hu) (shift hw) huw hi (fun _ _ g => g.le_peak) (close hu) (close hw)
  exact overlap_of_product (loss_on_subset f.left (hloss u hu))
    (loss_on_subset f.left (hloss w hw)) hh (h.trans_lt (budget hq he))

end TruthMines.Results.FourRendezvous
