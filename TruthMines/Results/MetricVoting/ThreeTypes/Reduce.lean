module

public import TruthMines.Results.MetricVoting.ThreeTypes.Feasible
public import TruthMines.Results.MetricVoting.ThreeTypes.Layers
public import TruthMines.Results.MetricVoting.ThreeTypes.Small
import Mathlib.Tactic.Linarith

/-! # Removing unanimous comparisons and resolving the cases of coincident favorites -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {C : Type} [Fintype C] [Nonempty C] {a : Vec} {L : ℝ} {P : I → C → ℕ}

private theorem undominated (hc : Certificate) (hf : TwoLevel.Family 0 (1+2*L))
    (hL : ref ≤ L) (hl : L ≤ 0.557)
    (inj : ∀ i, Function.Injective (P i)) (split : ∀ i j, i ≠ j → ∃ v, P v i < P v j)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    ∃ p, Good P a L p := by
  obtain ⟨X,top⟩ := minima P
  have half : 1/2 ≤ L := le_trans (by norm_num [ref]) hL
  by_cases pos : ∀ i, 0 < a i
  · by_cases hi : Function.Injective X
    · rcases lt_or_ge (ref * (∑ i, a i / (1-a i))) 1 with h|h
      · let B : Ballots C := ⟨P,inj,X,top,hi,split⟩
        obtain ⟨p,hp⟩ := B.feasible hc hf hL hl pos hs h
        exact ⟨p,hp.good ha hs (by linarith)⟩
      exact odds top ha hs hL h
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,e,ne⟩ := hi
    obtain ⟨k,tr⟩ := Three.third ne
    exact two top ha hs half tr (.inl e)
  push Not at pos
  obtain ⟨i,hi⟩ := pos
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,tr⟩ := Three.third hj.symm
  exact two top ha hs half tr (.inr (le_antisymm hi (ha _)))

omit [Nonempty C] in
private theorem minimal_choice (inj : ∀ i, Function.Injective (P i)) (j : C) :
    ∃ i, (∀ v, P v i ≤ P v j) ∧ ∀ k, i ≠ k → ∃ v, P v i < P v k := by
  let s := univ.filter (fun i => ∀ v, P v i ≤ P v j)
  have ne : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,fun _ => le_rfl⟩⟩
  obtain ⟨i,hi,h⟩ := s.exists_min_image (P 0) ne
  have low := (mem_filter.mp hi).2
  refine ⟨i,low,fun k hk => ?_⟩
  by_contra! hn
  have hmem : k ∈ s := mem_filter.mpr ⟨mem_univ _,fun v => (hn v).trans (low v)⟩
  exact hk (inj _ (le_antisymm (h k hmem) (hn _)))

/-- All lotteries and bias inequalities here are for real frequencies.
Put a zero at an undominated predecessor of any discarded zero. -/
theorem good_exists (hc : Certificate) (hf : TwoLevel.Family 0 (1+2*L))
    (hL : ref ≤ L) (hl : L ≤ 0.557)
    (inj : ∀ i, Function.Injective (P i))
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    ∃ p, Good P a L p := by
  let T := {i : C // ∀ k, i ≠ k → ∃ v, P v i < P v k}
  have cover (j : C) : ∃ i : T, ∀ v, P v i ≤ P v j := by
    obtain ⟨i,hi,h⟩ := minimal_choice inj j
    exact ⟨⟨i,h⟩,hi⟩
  have : Nonempty T := (cover (Classical.arbitrary C)).nonempty
  let Q (v : I) (i : T) := P v i
  have hq (v : I) : Function.Injective (Q v) := (inj v).comp Subtype.val_injective
  have split (i j : T) (h : i ≠ j) : ∃ v, Q v i < Q v j := i.property j (mt Subtype.ext h)
  obtain ⟨q,hq⟩ := undominated hc hf hL hl hq split ha hs
  obtain ⟨p,hp⟩ := image_lottery (fun i : T => i.val) q
  refine ⟨p,fun x D f bias => ?_⟩
  obtain ⟨j,hj⟩ := bias.zero
  obtain ⟨i,hi⟩ := cover j
  let y (k : T) := if k = i then 0 else x k
  have yn (k : T) : 0 ≤ y k := by unfold y; split <;> simp [bias.nn]
  have yl (k : T) : y k ≤ x k := by unfold y; split <;> simp [bias.nn]
  rw [hp]
  apply hq y D (fun v i => f v i) ⟨yn,⟨i,by simp [y]⟩,bias.dn,?_,?_⟩
  · intro v k l he
    refine le_trans (sub_le_sub (yl k) le_rfl) ?_
    by_cases h : l = i
    · subst l
      simpa [y,hj] using bias.drop v k j (le_trans he (hi v))
    simpa [y,h] using bias.drop v k l he
  intro v k l he
  by_cases h : l = i
  · subst l
    simpa [y,hj] using bias.suffix v k j (le_trans he (hi v))
  simpa [y,h] using bias.suffix v k l he

end TruthMines.MetricVoting.ThreeTypes
