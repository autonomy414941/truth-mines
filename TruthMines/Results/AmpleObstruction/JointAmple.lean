module

public import TruthMines.Results.AmpleObstruction.Gluing

/-!
# Ampleness of the joined classes

If the mask contains one complete primary triple, set those three
labels to zero. This reduces shattering to the other copy. In the
remaining case one fixed site in each primary triple suffices.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

theorem read_on {u x y : Row Site} (h : Agree u x y) (a : Bool) :
    Agree (part u a) (readRow x a) (readRow y a) :=
  fun i hi => (read_equal x y a i).mpr (h (embed a i) hi)

theorem read_off {u x y : Row Site} (h : ∀ i, u i = false → x i = y i) (a : Bool) :
    ∀ i, part u a i = false → readRow x a i = readRow y a i :=
  fun i hi => (read_equal x y a i).mpr (h (embed a i) hi)

variable {C : Family Point} {u : Row Site} {p a : Bool}

private theorem full_triple (hu : Sh (joint p C) u)
    (ht : ∀ j, part u (!a) (some (p, j)) = true) :
    Sh C (part u a) ∧ ∀ j, part u (!a) (some (!p, j)) = false := by
  have realize (y : Row Point) (z : Row Point) (hz : ¬Live z p) :
      ∃ x, readRow x a ∈ C ∧ ¬Live (readRow x (!a)) (!p) ∧
        Agree u x (putRow a y z) := by
    obtain ⟨x, hx, he⟩ := hu (putRow a y z)
    have hzero : ¬Live (readRow x (!a)) p := by
      rintro ⟨j, hj⟩
      have hm := read_on he (!a) (some (p, j)) (ht j)
      rw [read_other] at hm
      exact hz ⟨j, hm.symm.trans hj⟩
    exact ⟨x, (hx.2 a hzero).1, (hx.2 a hzero).2, he⟩
  constructor
  · intro y
    obtain ⟨x, hx, _, he⟩ := realize y (fun _ => false) (by simp [Live])
    exact ⟨_, hx, by simpa using read_on he a⟩
  · intro j
    let z : Row Point := fun i => decide (i = some (!p, j))
    obtain ⟨x, _, hn, he⟩ := realize z z (by cases p <;> simp [Live, z])
    by_contra hb
    have hc : part u (!a) (some (!p, j)) = true := by simpa using hb
    exact hn ⟨j, by simpa [z] using read_on he (!a) _ hc⟩

theorem joint_ample (hc : Ample C) (hl : ∀ y ∈ C, Live y p) : Ample (joint p C) := by
  apply ample_of_realize
  intro t ht
  by_cases h : ∃ a : Bool, ∀ j, part t (!a) (some (p, j)) = true
  · obtain ⟨a, ha⟩ := h
    obtain ⟨hs, hz⟩ := full_triple ht ha
    obtain ⟨x, hx⟩ := hc.realize hs
    refine ⟨putRow a x (fun _ => false), ?_⟩
    intro y hy
    refine joint_of_row (a := a) hl (hx _ ?_) ?_
    · simpa only [read_put] using read_off hy a
    · rintro ⟨j, hj⟩
      have := read_off hy (!a) _ (hz j)
      simp [hj] at this
  · obtain ⟨w, hw, he⟩ := ht (fun _ => true)
    obtain ⟨a, ha⟩ := hw.1
    have hz (j : Fin 3) : part t a (some (!p, j)) = false := by
      by_contra hn
      have hc : part t a (some (!p, j)) = true := by simpa using hn
      exact ha ⟨j, by simpa [readRow, embed] using he _ hc⟩
    let x : Row Site
      | none => false
      | some (_, b, _) => decide (b = p)
    refine ⟨x, ?_⟩
    intro y hy
    constructor
    · refine ⟨a, ?_⟩
      rintro ⟨j, hj⟩
      have hj' := read_off hy a _ (hz j)
      rw [hj] at hj'
      cases p <;> simp [x, readRow, embed] at hj'
    · intro b hb
      have hn : ¬∀ j, part t (!b) (some (p, j)) = true := fun e => h ⟨b, e⟩
      push Not at hn
      obtain ⟨j, hj⟩ := hn
      have hj' := read_off hy (!b) (some (p, j)) (by simpa using hj)
      exact (hb ⟨j, by simpa [x, readRow, embed] using hj'.symm⟩).elim

theorem inner_ample : Ample inner := joint_ample first_ample fun _ => first_live
theorem outer_ample : Ample outer := (joint_ample second_ample fun _ => second_live).compl

end TruthMines.Results.AmpleObstruction
