module

public import TruthMines.Results.TwoShotSeparation.Pair

/-!
# Opposite probes require at least three marks
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type}

namespace Bank

variable {L : Log P} {c : P} {l : List P} {a b : P → ℕ} {v out : P → Bool}

namespace Layer
variable (E : Layer L c l a b v out) {p q i : P} {k : ℕ}

theorem true_source (st : Start L) (hc : c ∉ l) (hp : p ∈ c :: l) (side : E.side p = true) :
    E.f c < E.s p := by
  rcases List.mem_cons.mp hp with he | hp
  · subst p
    exact (E.before List.mem_cons_self).2.1
  rw [E.challenger hp hc] at side
  rcases E.duel st hc hp with ⟨_,_,h⟩ | ⟨_,h,_⟩
  · exact h
  · simp [side] at h

theorem false_source (st : Start L) (hc : c ∉ l) (hp : p ∈ c :: l) (side : E.side p = false) :
    ∃ i ∈ l, E.side i = false ∧ E.f i < E.s p := by
  have hh := hp
  rcases List.mem_cons.mp hp with he | hp
  · subst p
    exact (E.captain st hc).2 side
  · exact ⟨p,hp,side,(E.before hh).2.1⟩

theorem alone (st : Start L) (hc : c ∉ l) (hp : p ∈ c :: l)
    (only : ∀ i ∈ c :: l, E.f i < E.s p → i = p) : E.side p = team c p := by
  cases h : E.side p with
  | true =>
    have he := only c List.mem_cons_self (E.true_source st hc hp h)
    simp [team,he]
  | false =>
    obtain ⟨i,hi,_,lt⟩ := E.false_source st hc hp h
    have ne : i ≠ c := by rintro rfl; contradiction
    rw [← only i (List.mem_cons_of_mem _ hi) lt]
    simp [team,ne]

theorem no_spoil (st : Start L) (hc : c ∉ l) (hp : p ∈ c :: l)
    (hq : q ∈ c :: l) (ht : E.side p = true) (hf : E.side q = false)
    (hs : E.s q < E.s p) {i j : P}
    (few : ∀ r ∈ c :: l, E.f r < E.s p → r = i ∨ r = j) : False := by
  obtain ⟨r,hr,hr',hr''⟩ := E.false_source st hc hq hf
  have hc' : c ≠ p := by
    rintro rfl
    have he := (E.captain st hc).1.mp ht r hr
    simp [hr'] at he
  have hc'' : c ≠ r := by rintro rfl; contradiction
  have hpr : p ≠ r := by rintro rfl; simp [ht] at hr'
  have x := few p hp (E.before hp).2.1
  have y := few c List.mem_cons_self (E.true_source st hc hp ht)
  have z := few r (List.mem_cons_of_mem _ hr) (hr''.trans hs)
  grind

end Layer

end Bank

end TruthMines.Results.TwoShotSeparation
