module

public import TruthMines.Results.ShortLaw.Spans
public import Mathlib.Data.Nat.ModEq

/-!
# Maximal periodic stretches and their overlaps
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {P n Q i j : ℕ} {I J : Span} {w : Tape}

def Flat (w : Tape) (P : ℕ) (I : Span) :=
  ∀ i, I.lo ≤ i → i+P < I.hi → w i = w (i+P)

theorem Flat.repeat_eq (f : Flat w P I) (hi : I.lo ≤ i) (hj : j < I.hi)
    (e : i % P = j % P) (hij : i ≤ j) : w i = w j := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hij).mp
    (show i ≡ j [MOD P] from e)
  have he : j = i + P*k := by omega
  subst j
  clear hij e hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← add_assoc] at hj ⊢
    exact (ih (by omega)).trans (f _ (by omega) hj)

theorem Flat.eq (f : Flat w P I) (hi : I.lo ≤ i) (hi' : i < I.hi)
    (hj : I.lo ≤ j) (hj' : j < I.hi) (e : i % P = j % P) : w i = w j := by
  rcases le_total i j with h|h
  · exact f.repeat_eq hi hj' e h
  · exact (f.repeat_eq hj hi' e.symm h).symm

theorem Flat.multiple (f : Flat w P I) (h : P ∣ Q) : Flat w Q I := by
  intro i hi hj
  exact f.repeat_eq hi hj (by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, add_zero, Nat.mod_mod]) (by omega)

def Run (w : Tape) (n P : ℕ) (I : Span) : Prop :=
  I.hi ≤ n ∧ I.lo+P < I.hi ∧ Flat w P I ∧
  (∀ J : Span, J.lo ≤ I.lo → I.hi ≤ J.hi → J.hi ≤ n → Flat w P J → I = J)

def runs (w : Tape) (n P Q : ℕ) : Finset Span := by
  classical
  exact (Span.box n).filter fun I => Run w n P I ∧ Q ≤ I.len

theorem in_runs : I ∈ runs w n P Q ↔ Run w n P I ∧ Q ≤ I.len := by
  classical
  simp only [runs, mem_filter,Span.mem_box]
  exact ⟨And.right, fun h => ⟨⟨by have := h.1.1; have := h.1.2.1; omega, h.1.1⟩,h⟩⟩

theorem extend_run (f : Flat w P I) (hn : I.hi ≤ n) (hl : I.lo+P < I.hi) :
    ∃ J : Span, Run w n P J ∧ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := by
  classical
  let A := (Span.box n).filter fun J => J.lo ≤ I.lo ∧ I.hi ≤ J.hi ∧ Flat w P J
  have ha : I ∈ A := mem_filter.mpr ⟨Span.mem_box.mpr ⟨by omega,hn⟩,le_rfl,le_rfl,f⟩
  obtain ⟨J,hj,hm⟩ := exists_max_image A Span.len ⟨I,ha⟩
  obtain ⟨h1,h2,h3,h4⟩ := mem_filter.mp hj
  have hn' := (Span.mem_box.mp h1).2
  refine ⟨J,⟨hn',by omega,h4,?_⟩,h2,h3⟩
  intro K a b c d
  have hk := hm K (mem_filter.mpr ⟨Span.mem_box.mpr ⟨by omega,c⟩,by omega,by omega,d⟩)
  unfold Span.len at hk
  cases J; cases K; simp_all only [Span.mk.injEq]; constructor <;> omega

theorem Run.overlap (h : Run w n P I) (g : Run w n P J)
    (h1 : I.lo + P ≤ J.hi) (h2 : J.lo + P ≤ I.hi) : I = J := by
  let K : Span := ⟨min I.lo J.lo,max I.hi J.hi⟩
  have hn : K.hi ≤ n := max_le h.1 g.1
  have f : Flat w P K := by
    intro i hi hj
    dsimp [K] at hi hj
    by_cases hc : I.lo ≤ i ∧ i+P < I.hi
    · exact h.2.2.1 _ hc.1 hc.2
    exact g.2.2.1 _ (by omega) (by omega)
  exact (h.2.2.2 K (min_le_left ..) (le_max_left ..) hn f).trans
    (g.2.2.2 K (min_le_right ..) (le_max_right ..) hn f).symm

theorem Run.left (h : Run w n P I) (hp : 0 < I.lo) :
    w (I.lo-1) ≠ w (I.lo+P-1) := by
  intro he
  have := h.2.2.2 ⟨I.lo-1,I.hi⟩ (by simp) le_rfl h.1 (by
    intro i a b
    change I.lo-1 ≤ i at a
    by_cases hi : I.lo ≤ i
    · exact h.2.2.1 _ hi b
    rw [show i = I.lo-1 by omega, show I.lo-1+P=I.lo+P-1 by omega]
    exact he)
  have h' := congrArg Span.lo this
  dsimp at h'; omega

theorem Run.right (h : Run w n P I) (hp : I.hi < n) :
    w (I.hi-P) ≠ w I.hi := by
  intro he
  have hl := h.2.1
  have := h.2.2.2 ⟨I.lo,I.hi+1⟩ le_rfl (by simp) hp (by
    intro i a b
    change i+P < I.hi+1 at b
    by_cases hi : i+P < I.hi
    · exact h.2.2.1 _ a hi
    rw [show i+P = I.hi by omega,show i = I.hi-P by omega]
    exact he)
  have h' := congrArg Span.hi this
  dsimp at h'; omega

end TruthMines.Results.ShortLaw
