module

public import TruthMines.Core.Automata.Compression
public import TruthMines.Results.FourRendezvous.LastCover
public import TruthMines.Results.FourRendezvous.FrameScales

/-!
# Contradicting short balance by a reset

Append one fixed coordinate to express a constant load as a linear
equation. After resetting outside the cell, the only nonzero test
coordinate is that fixed one. This violates the equation by the
entire price of the cell.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {N : ℕ}

private noncomputable def tests (A : Automaton Q α) (F : Finset Q) :
    Volume.Orbit (Option Q) α where
  step a := Option.map (fun x => A.step x a)
  col w i := match i with
    | none => 1
    | some x => if A.eval x w ∈ F then 1 else 0
  bit w i := by cases i <;> simp; tauto
  cons a w := by ext i; cases i <;> rfl

private noncomputable def row (p : Q → ℝ) (L : ℝ) : Option Q → ℝ
  | none => -L
  | some x => p x

private lemma tests_eq (A : Automaton Q α) (F : Finset Q) (p : Q → ℝ) (L : ℝ) (w : List α) :
    ∑ i, row p L i * (tests A F).col w i = load p (A.preimage F w)-L := by
  rw [Fintype.sum_option]
  simp [tests,row,load,Automaton.preimage,sum_filter,sub_eq_neg_add]

private lemma outside_reset [Nonempty Q] (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 4 ≤ Fintype.card Q) {F : Finset Q} (hF : F.card ≤ 3) :
    ∃ w : List α, w.length ≤ (Fintype.card Q)^3 + Fintype.card Q ∧ A.preimage F w = ∅ := by
  obtain ⟨x,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show F.card < #(univ : Finset Q) by rw [card_univ]; omega)
  obtain ⟨w,hw,y,hy⟩ := A.exists_resetWord_of_isSynchronizing hs
  obtain ⟨r,hr,he⟩ := A.exists_word_le_pred_card hc y x
  have hh := A.six_mul_resetThreshold_le_cube_sub hs
  refine ⟨w++r,by rw [List.length_append]; omega,?_⟩
  ext
  simp [hy,he,hx.2]

lemma strong_impossible (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (s : Scale (Fintype.card Q) N) (hf : NoFour A (2048*N^63)) : False := by
  have : Nonempty Q := Fintype.card_pos_iff.mp (by have := s.four; omega)
  obtain ⟨F,p,L,hF,hl,hp,he⟩ := last_cover hs hc s hf
  obtain ⟨w,hw,hout⟩ := outside_reset hs hc s.four hF
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  apply Volume.short_balance (o := tests A F) (M := 8*N^33)
    (D := 2^(32*N)) (J := N^16) (R := 3*(Fintype.card Q:ℝ)^3*2)
    w (row p L) hL (by positivity)
  · intro i
    cases i with
    | none => simp [row,abs_of_pos hL]
    | some x => simpa [row,abs_of_nonneg (hp x).1] using (hp x).2
  · intro v hv
    rw [tests_eq]
    exact he v hv
  · rw [tests_eq,hout,load,sum_empty,zero_sub,abs_neg,abs_of_pos hL]
  · rw [Fintype.card_option]
    exact s.dimension
  · exact one_le_pow₀ (by norm_num)
  · rw [Fintype.card_option]
    exact s.volume.1
  · rw [Fintype.card_option]
    exact s.volume.2
  · rw [Fintype.card_option]
    exact s.amplification.trans_le hl
  · rw [Fintype.card_option]
    exact s.reset_loss hw

end TruthMines.Results.FourRendezvous.Cover
