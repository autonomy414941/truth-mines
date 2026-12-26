module

public import TruthMines.Results.EDSFixedAlphabet.Questions
public import Mathlib.Data.Fintype.Option

/-!
# Genuine mortality costs on finite subsets

This file compares a literal Bellman step to the completed action.
Completions are only analytical maps, never allowed extra literals.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.Costs

open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Core.Automata

variable {Q α : Type*}

theorem run_append (F : α → Q → Option Q) (u v : List α) (x : Option Q) :
    runPartial F (u ++ v) x = runPartial F v (runPartial F u x) :=
  List.foldl_append

@[simp] theorem run_none (F : α → Q → Option Q) (w : List α) :
    runPartial F w none = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- The exact set killed by a chosen sequence, restricted to a given input set. -/
def Kills (F : α → Q → Option Q) (S : Finset Q) (w : List α) : Prop :=
  ∀ x ∈ S, runPartial F w (some x) = none

def Mortal [Fintype Q] (F : α → Q → Option Q) : Prop :=
  ∃ w : List α, Kills F Finset.univ w

section Finite

variable [Fintype Q] [DecidableEq Q]

/-- The true live image; the single dead value is never included. -/
noncomputable def liveImage (F : α → Q → Option Q) (w : List α) (S : Finset Q) : Finset Q := by
  classical
  exact Finset.univ.filter fun y => ∃ x ∈ S, runPartial F w (some x) = some y

@[simp] theorem mem_liveImage (F : α → Q → Option Q) (w : List α) (S : Finset Q) (y : Q) :
    y ∈ liveImage F w S ↔ ∃ x ∈ S, runPartial F w (some x) = some y := by
  classical
  simp [liveImage]

theorem kills_append (F : α → Q → Option Q) (S : Finset Q) (u v : List α)
    (hv : Kills F (liveImage F u S) v) : Kills F S (u ++ v) := by
  intro x hx
  rw [run_append]
  cases h : runPartial F u (some x) with
  | none => exact run_none F v
  | some y => exact hv y ((mem_liveImage F u S y).mpr ⟨x,hx,h⟩)

private def someEmbedding : Q ↪ Option Q :=
  ⟨some, fun _ _ => Option.some.inj⟩

omit [Fintype Q] [DecidableEq Q] in
@[simp] private theorem someEmbedding_apply (a : Q) : someEmbedding a = some a := rfl

private theorem map_liveImage (F : α → Q → Option Q) (w : List α) (S : Finset Q) :
    (liveImage F w S).map someEmbedding =
      (S.image (fun x => runPartial F w (some x))).erase none := by
  classical
  ext t
  cases t with
  | none => simp [Finset.mem_map]
  | some y =>
    simp [Finset.mem_map, mem_liveImage, Finset.mem_image]

theorem card_liveImage_lt (F : α → Q → Option Q) (w : List α) (S : Finset Q)
    (x : Q) (hx : x ∈ S) (hkill : runPartial F w (some x) = none) :
    (liveImage F w S).card < S.card := by
  classical
  let T := S.image (fun q => runPartial F w (some q))
  have hn : none ∈ T := Finset.mem_image.mpr ⟨x,hx,hkill⟩
  have he : (liveImage F w S).card = T.card-1 := by
    rw [← Finset.card_map someEmbedding, map_liveImage]
    exact Finset.card_erase_of_mem hn
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨none,hn⟩
  have hle : T.card ≤ S.card := Finset.card_image_le
  omega

/-- A single live state can be sent to the absorbing dead state in at
most the number of live vertices, by the shared DFA exit-path lemma. -/
theorem kill_one_length_le (F : α → Q → Option Q) (hF : Mortal F) (x : Q) :
    ∃ w : List α, w.length ≤ Fintype.card Q ∧ runPartial F w (some x) = none := by
  let A : Automaton (Option Q) α := ⟨fun p a => p.bind (F a)⟩
  let live : Finset (Option Q) := Finset.univ.erase none
  have hs : {some x} ⊆ live := Finset.singleton_subset_iff.mpr (by simp [live])
  obtain ⟨u,hu⟩ := hF
  have hExit : ∃ y ∈ ({some x} : Finset (Option Q)), ∃ w, A.eval y w ∉ live := by
    refine ⟨some x, by simp,u,?_⟩
    change runPartial F u (some x) ∉ live
    rw [hu x (Finset.mem_univ x)]
    simp [live]
  obtain ⟨w,hlen,y,hy,hy'⟩ := A.exit_path {some x} live hs hExit
  have hyx := Finset.mem_singleton.mp hy
  subst y
  have hlive : live.card = Fintype.card Q := by
    simp [live, Finset.card_erase_of_mem, Fintype.card_option]
  refine ⟨w, ?_, ?_⟩
  · rw [hlive, Finset.card_singleton] at hlen
    omega
  · change runPartial F w (some x) ∉ live at hy'
    simpa only [live, Finset.mem_erase, Finset.mem_univ, and_true, not_ne_iff] using hy'

/-- A coarse quadratic cap, sufficient for the logarithmic tilt bound.
It does not assert the sharper greedy triangular count. -/
theorem exists_quadratic_kill (F : α → Q → Option Q) (hF : Mortal F) (S : Finset Q) :
    ∃ w : List α, Kills F S w ∧ w.length ≤ Fintype.card Q * S.card := by
  let m := Fintype.card Q
  have aux (k : ℕ) : ∀ A : Finset Q, A.card = k →
      ∃ w : List α, Kills F A w ∧ w.length ≤ m*A.card := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hk
      rcases A.eq_empty_or_nonempty with he | ⟨x,hx⟩
      · subst A
        exact ⟨[],by simp [Kills], by simp⟩
      · obtain ⟨u,hu,huDie⟩ := kill_one_length_le F hF x
        let B := liveImage F u A
        have hlt : B.card < A.card := card_liveImage_lt F u A x hx huDie
        obtain ⟨v,hv,hvLen⟩ := ih B.card (by omega) B rfl
        refine ⟨u++v, kills_append F A u v hv, ?_⟩
        rw [List.length_append]
        calc
          _ ≤ m+m*B.card := Nat.add_le_add hu hvLen
          _ = m*(B.card+1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ m*A.card := Nat.mul_le_mul_left m (by omega)
  exact aux S.card S rfl

/-- Extinction cost is the shortest genuine literal length, not a
relaxation using completion transitions. -/
noncomputable def cost (F : α → Q → Option Q) (S : Finset Q) : ℕ :=
  sInf {n : ℕ | ∃ w : List α, w.length = n ∧ Kills F S w}

omit [DecidableEq Q] in
theorem cost_attained (F : α → Q → Option Q) (hF : Mortal F) (S : Finset Q) :
    ∃ w : List α, w.length = cost F S ∧ Kills F S w := by
  obtain ⟨u,hu⟩ := hF
  have h : ({n : ℕ | ∃ w : List α, w.length = n ∧ Kills F S w} : Set ℕ).Nonempty :=
    ⟨u.length,u,rfl,fun x _ => hu x (Finset.mem_univ x)⟩
  exact Nat.sInf_mem h

omit [Fintype Q] [DecidableEq Q] in
theorem cost_le_word (F : α → Q → Option Q) (S : Finset Q) (w : List α)
    (hw : Kills F S w) : cost F S ≤ w.length :=
  Nat.sInf_le ⟨w,rfl,hw⟩

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem cost_empty (F : α → Q → Option Q) : cost F ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact cost_le_word F ∅ [] (by simp [Kills])

omit [DecidableEq Q] in
theorem cost_mono (F : α → Q → Option Q) (hF : Mortal F) {S T : Finset Q}
    (hST : S ⊆ T) : cost F S ≤ cost F T := by
  obtain ⟨w,hlen,hw⟩ := cost_attained F hF T
  rw [← hlen]
  exact cost_le_word F S w (fun x hx => hw x (hST hx))

theorem cost_cap (F : α → Q → Option Q) (hF : Mortal F) (S : Finset Q) :
    cost F S ≤ Fintype.card Q * Fintype.card Q := by
  obtain ⟨w,hw,hlen⟩ := exists_quadratic_kill F hF S
  exact (cost_le_word F S w hw).trans
    (hlen.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ S)))

theorem bellman (F : α → Q → Option Q) (hF : Mortal F) (S : Finset Q) (a : α) :
    cost F S ≤ cost F (liveImage F [a] S) + 1 := by
  obtain ⟨v,hv,killv⟩ := cost_attained F hF (liveImage F [a] S)
  refine (cost_le_word F S ([a]++v) (kills_append F S [a] v killv)).trans ?_
  rw [List.length_append,hv]
  simp [Nat.add_comm]

/-- The natural drift is bounded in the correct signed direction.
The genuine live image can only be smaller than the completed image. -/
theorem cost_le_completion (F : α → Q → Option Q) (hF : Mortal F)
    (S : Finset Q) (a : α) (P : Equiv.Perm Q)
    (hP : ∀ x y : Q, F a x = some y → P x = y) :
    cost F S ≤ cost F (S.map P.toEmbedding) + 1 := by
  refine (bellman F hF S a).trans (Nat.add_le_add_right (cost_mono F hF ?_) 1)
  intro q hq
  obtain ⟨x,hx,hxx⟩ := (mem_liveImage F [a] S q).mp hq
  exact Finset.mem_map.mpr ⟨x,hx,hP x q hxx⟩

end Finite
end TruthMines.Results.EDSFixedAlphabet.Costs
