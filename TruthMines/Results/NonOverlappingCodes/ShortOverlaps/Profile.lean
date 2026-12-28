/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ShortOverlaps.Layers

/-!
# An integer profile for arbitrary restricted codes

For a nonempty code, both assignments at the first level are
nonempty. The recurrence for later levels follows by counting
available words before each split.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ShortOverlaps

open Finset SecondOrder
noncomputable section

open List

variable {q k n m i j : ℕ} {u v w : List (Fin q)}
variable {L R : ℕ → Finset (List (Fin q))} {C : Finset (List (Fin q))}

namespace System

variable (s : System k L R)
include s

lemma first (hk : 1 ≤ k) : L 1 ∪ R 1 = allWords q 1 := by
  rw [s.cover 1 le_rfl hk]
  ext w
  rw [mem_free,mem_allWords_iff]
  exact ⟨And.left,fun hw => ⟨hw,by intros; omega⟩⟩

private lemma first_pos (hk : 1 ≤ k) (hn : k ≤ n) (hw : w ∈ free L R k n) :
    1 ≤ (L 1).card ∧ 1 ≤ (R 1).card := by
  obtain ⟨hl,ha⟩ := mem_free.mp hw
  obtain ⟨hR,hL⟩ := ha 1 le_rfl hk
  have hp : w.take 1 ∈ L 1 ∪ R 1 := by
    rw [s.first hk,mem_allWords_iff,length_take,hl]; omega
  have hs : w.drop (n-1) ∈ L 1 ∪ R 1 := by
    rw [s.first hk,mem_allWords_iff,length_drop,hl]; omega
  exact ⟨Finset.card_pos.mpr ⟨_,(mem_union.mp hp).resolve_right (fun h => hR _ h (take_prefix _ _))⟩,
    Finset.card_pos.mpr ⟨_,(mem_union.mp hs).resolve_left (fun h => hL _ h (drop_suffix _ _))⟩⟩

lemma profile (hk : 1 ≤ k) (hn : k ≤ n) (hw : w ∈ free L R k n) :
    ∃ F : FeasibleProfile q (k+1), (free L R k n).card = crossing q k n F.l F.r := by
  obtain ⟨hl,hr⟩ := s.first_pos hk hn hw
  have h1 : (L 1).card + (R 1).card = q := by
    rw [← card_union_of_disjoint (s.disj 1 le_rfl hk),s.first hk,card_allWords,pow_one]
  exact ⟨⟨fun i => (L i).card,fun j => (R j).card,hl,hr,h1,fun i hi hu =>
    s.step hi (by omega)⟩,s.crossing_count hk hn⟩

end System

theorem profile_bound (hk : 1 ≤ k) (hn : k ≤ n) (hc : Restricted k n C) (hne : C.Nonempty) :
    ∃ F : FeasibleProfile q (k+1), C.card ≤ crossing q k n F.l F.r := by
  obtain ⟨L,R,s,hs⟩ := cover_code hc
  obtain ⟨w,hw⟩ := hne
  obtain ⟨F,hF⟩ := s.profile hk hn (hs hw)
  exact ⟨F,(card_le_card hs).trans hF.le⟩

end

end TruthMines.NonOverlappingCodes.ShortOverlaps
