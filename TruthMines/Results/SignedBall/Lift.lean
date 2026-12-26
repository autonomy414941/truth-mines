module

public import TruthMines.Results.SignedBall.Tripod

/-!
# Lifting a walk of masks

Away from its own arm the lifted mask always contains the entire
left block and none of the right block. The three walks therefore
meet at the mask containing all three left blocks.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open AmpleObstruction

def root : Row Site := fun z => !(side z.2)
def lift (i : Arm) (s : Row Point) : Row Site := plant i s (fun k => !(side k))

@[simp] theorem lift_at (i : Arm) (s : Row Point) : rowAt (lift i s) i = s := plant_at ..

theorem lift_other (s : Row Point) {i j : Arm} (h : j ≠ i) (k : Point) :
    lift i s (j,k) = !(side k) := congrFun (plant_other h s _) k

@[simp] theorem lift_seven (i : Arm) : lift i (word 7) = root := by
  funext ⟨j,k⟩
  by_cases h : j = i
  · subst j
    change rowAt (lift i (word 7)) i k = !(side k)
    rw [lift_at]
    rcases k with _ | ⟨p,j⟩
    · rfl
    cases p <;> fin_cases j <;> decide
  exact lift_other _ h k

variable {i : Arm} {s : Row Point} {p : Bool} {C : Family Point} {x : Row Site}

/-- Prescribing baseline on the other primary blocks makes membership
in the tripod imply membership of the distinguished row. -/
theorem lift_absent {v : Row Point}
    (hn : ∀ y, (∀ k, s k = !p → v k = y k) → y ∉ C)
    (he : ∀ a, lift i s a = !p → plant i v base a = x a) : x ∉ tripod p C := by
  intro hx
  have off (j) (hj : j ≠ i) : ¬Active (rowAt x j) p := by
    rintro ⟨k, hk, hdiff⟩
    have eq : rowAt (plant i v base) j k = rowAt x j k :=
      he (j,k) (by rw [lift_other _ hj, hk])
    rw [plant_other hj] at eq
    exact hdiff eq.symm
  apply hn _ _ (hx.2 i off).1
  intro k hk
  have eq : rowAt (plant i v base) i k = rowAt x i k :=
    he (i,k) (by change rowAt (lift i s) i k = !p; rwa [lift_at])
  simpa using eq

theorem lift_gap (i : Arm) (hs : Gap secondClassᶜ firstClass s) :
    Gap large small (lift i s) := by
  obtain ⟨v, hv⟩ := second_ample.compl.realize hs.1
  obtain ⟨u, hu⟩ : ∃ u, Miss firstClass s u := by
    rcases first_ample s with ⟨_, hc⟩ | h
    · exact (hs.2 hc.sh).elim
    exact h
  exact ⟨Cube.sh (x := plant i v base) fun _ he => lift_absent (p := true) hv he,
    Miss.not_sh (x := plant i u base) fun _ he => lift_absent (p := false) hu he⟩

/-- Conversely a matching base row could be extended, keeping the
other primary labels and setting secondary labels to baseline. -/
theorem down_absent (hl : ∀ y ∈ C, Active y p)
    (hn : ∀ y, (∀ a, lift i s a = !p → x a = y a) → y ∉ tripod p C)
    (y : Row Point) (he : ∀ k, s k = !p → rowAt x i k = y k) : y ∉ C := by
  intro hy
  let z : Row Site := fun a => if a.1 = i then y a.2 else
    if side a.2 = p then x a else base a.2
  have hz : rowAt z i = y := by funext k; simp [rowAt, z]
  have ok : z ∈ tripod p C := by
    refine one_arm (i := i) hl (by rwa [hz]) ?_
    intro j hj
    rintro ⟨k, hk, hh⟩
    exact hh (by simp [rowAt, z, hj, hk])
  apply hn z _ ok
  rintro ⟨j,k⟩ h
  by_cases hj : j = i
  · subst j
    change rowAt (lift i s) i k = _ at h
    rw [lift_at] at h
    change rowAt x i k = rowAt z i k
    rw [hz, he k h]
  rw [lift_other _ hj] at h
  simp [z, hj, show side k = p by simpa using h]

theorem projected (hc : Cube large (lift i s) x) (hm : Miss small (lift i s) x) :
    Miss firstClass s (rowAt x i) ∧ Cube secondClassᶜ s (rowAt x i) :=
  ⟨down_absent (p := false) (fun _ h => from_live (first_live h)) hm,
   down_absent (p := true) (fun _ h => from_live (second_live h)) hc⟩

theorem sparse (hc : Cube large root x) (i j : Arm)
    (hi : rowAt x i none = false) (hj : rowAt x j none = false) : i = j := by
  by_contra hn
  let y : Row Site := fun a => if side a.2 then x a else base a.2
  have inside : y ∈ large := by
    apply hc
    rintro ⟨a,k⟩ hk
    simp [y, show side k = true by simpa [root] using hk]
  have live (a) (ha : rowAt x a none = false) : Active (rowAt y a) true := by
    refine ⟨none, rfl, ?_⟩
    change rowAt x a none ≠ true
    simp [ha]
  apply inside
  constructor
  · rintro a b ⟨k,hk,h⟩ _
    exact (h (by simp [rowAt, y, hk])).elim
  intro a ha
  have hia : i = a := by_contra fun h => ha i h (live i hi)
  have hja : j = a := by_contra fun h => ha j h (live j hj)
  exact (hn (hia.trans hja.symm)).elim

end TruthMines.Results.SignedBall
