module

public import TruthMines.Results.FourRendezvous.PairCharges

/-!
# From cell estimates to a bound on total increments

The first two charges share one family of prefixes. The third may use
a different family. In the first application we will also use a bound
on growth from the initial value of the third charge.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {L : ℝ} {D E b h l lo T W : ℕ} {u v : Q → List α} {F : Finset Q} {c : Charges Q L}

structure Control (A : Automaton Q α) (c : Charges Q L) (W b D E h l : ℕ)
    (u v : Q → List α) : Prop where
  len : ∀ x, (u x).length ≤ h
  len' : ∀ x, (v x).length ≤ l
  small : ∀ F, Eligible L c.cost F → ∀ w, w.length ≤ W → (A.preimage F w).card ≤ 3
  first : ∀ F, F.card ≤ 3 → Pays A b D u c.x (c.x+c.y) F
  second : ∀ F, F.card ≤ 3 → Pays A b D u c.y c.y F
  third : ∀ F, Eligible L c.cost F → ∀ w, w.length ≤ W → Pays A b E v c.z c.z (A.preimage F w)

structure Initial (A : Automaton Q α) (c : Charges Q L) (W b : ℕ) (v : Q → List α) : Prop where
  erase : ∀ F, Eligible L c.cost F → 0 < c.z F → ∃ x, c.z (A.preimage F (v x)) = 0
  grow : ∀ F, Eligible L c.cost F → ∀ (w : List α), w.length ≤ W →
    ∀ a, b * rise A c.z (A.preimage F w) a ≤ 2 * (1+c.z F)

noncomputable def withGuard (f : Fee b lo T (pairSkip A T D h) L) (hh : 2*h+1 ≤ lo)
    (g : Finset Q → ℝ) (hg : ∀ F, 0 ≤ g F ∧ g F ≤ 2*L) (hz : g ∅ = 0) : Charges Q L where
  x := diamFee f
  y := minFee f
  z := g
  bounds F := ⟨f.bounds _,f.bounds _,hg F⟩
  empty := ⟨f.cheap (by simp [far]),f.cheap (by simp [near]; omega),hz⟩

namespace Control

variable (C : Control A c W b D E h l u v) (B : Book L c.cost)
include C

lemma small_book {w : List α} (hw : w.length ≤ W) : B.Small A w :=
  fun i => C.small _ (B.valid i) w hw

lemma pair_step {M : ℝ} {w : List α} (a : α) (hw : w.length+h ≤ W)
    (hm : ∀ r : List α, r.length ≤ w.length+h → B.gross A r ≤ M) :
    (D:ℝ) * b * (B.delta A c.x w a + B.delta A c.y w a) ≤ 2*(D + Fintype.card Q*M) := by
  have he (x : Q) : (u x ++ w).length ≤ w.length+h := by
    rw [List.length_append]; have := C.len x; omega
  have hs (x : Q) := C.small_book B ((he x).trans hw)
  have hp := C.small_book B (show w.length ≤ W by omega)
  rw [mul_add,two_mul]
  exact add_le_add
    (B.charge w a (Or.inl rfl) (fun F => (c.bounds F).1.1)
      (fun i => C.first _ (hp i)) hs (fun x => hm _ (he x)))
    (B.charge w a (Or.inr (Or.inl rfl)) (fun F => (c.bounds F).2.1.1)
      (fun i => C.second _ (hp i)) hs (fun x => hm _ (he x)))

lemma third_step {M : ℝ} {w : List α} (a : α) (hw : w.length+l ≤ W)
    (hm : ∀ r : List α, r.length ≤ w.length+l → B.gross A r ≤ M) :
    (E:ℝ) * b * B.delta A c.z w a ≤ E + Fintype.card Q*M := by
  have he (x : Q) : (v x ++ w).length ≤ w.length+l := by
    rw [List.length_append]; have := C.len' x; omega
  exact B.charge w a (Or.inr (Or.inr (Or.inl rfl))) (fun F => (c.bounds F).2.2.1)
    (fun i => C.third _ (B.valid i) w (by omega)) (fun x => C.small_book B ((he x).trans hw))
    (fun x => hm _ (he x))

lemma step {M : ℝ} {w : List α} (a : α) (hl : l ≤ h) (he : E = D)
    (hw : w.length+h ≤ W) (hm : ∀ r : List α, r.length ≤ w.length+h → B.gross A r ≤ M) :
    (D:ℝ) * b * (B.gross A (a::w) - B.gross A w) ≤ 3*(D + Fintype.card Q*M) := by
  subst E
  have hp := C.pair_step B a hw hm
  have hg := C.third_step B a (w := w) (M := M) (by omega) (fun r hr => hm r (by omega))
  rw [B.gross_cons,add_sub_cancel_left,mul_add]
  linarith only [hp,hg]

lemma initial_step (I : Initial A c W b v) {M : ℝ} {w : List α} (a : α)
    (hl : l ≤ W) (hw : w.length ≤ W)
    (hm : ∀ r : List α, r.length ≤ l → B.gross A r ≤ M) :
    b * B.delta A c.z w a ≤ 2 * (1 + Fintype.card Q*M) :=
  B.third_growth (B.initial_fee v (fun i => I.erase _ (B.valid i))
    (fun x => C.small_book B ((C.len' x).trans hl)) (fun x => hm _ (C.len' x))) w a
    (fun i => I.grow _ (B.valid i) w hw a)

lemma imbalance {M : ℝ} {w : List α} {i : Idx Q}
    (hi : 1 ≤ 3 * (Fintype.card Q : ℝ)^3 * B.wt i)
    (hw : w.length ≤ W) (hm : B.gross A w ≤ M) :
    |load B.p (A.preimage (B.cell i) w) - c.cost (B.cell i)| ≤ 3 * (Fintype.card Q : ℝ)^3 * M := by
  have hh := B.balance (C.small_book B hw) i
  exact (le_mul_of_one_le_left (abs_nonneg _) hi).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hh.trans hm) (by positivity))

lemma mandatory [Nonempty Q] {M : ℝ} {H : ℕ} (hH : H ≤ W)
    (hm : ∀ w : List α, w.length ≤ H → B.gross A w ≤ M)
    (hl : 3 * (Fintype.card Q : ℝ)^3 * M < L) :
    ∃ F, Eligible L c.cost F ∧ ∀ w : List α, w.length ≤ H →
      (A.preimage F w).Nonempty ∧ (A.preimage F w).card ≤ 3 := by
  obtain ⟨i,hi⟩ := B.heavy
  refine ⟨_,B.valid i,fun w hw => ⟨?_,C.small_book B (hw.trans hH) i⟩⟩
  by_contra he
  have hd := C.imbalance B hi (hw.trans hH) (hm w hw)
  rw [not_nonempty_iff_eq_empty.mp he,load,sum_empty,zero_sub,abs_neg] at hd
  exact hl.not_ge ((c.base (B.valid i).1).trans ((le_abs_self _).trans hd))

end Control
end TruthMines.Results.FourRendezvous.Cover
