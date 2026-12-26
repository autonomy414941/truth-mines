module

public import TruthMines.Results.AmpleObstruction.Constraints
public import TruthMines.Results.AmpleObstruction.Fibers

/-!
# Three disjoint copies of a constraint

The first block consists of the left triple, the second of the right
triple *and* the central site. The baseline label is one at the central
site and zero elsewhere. A block is active when it deviates from baseline.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open AmpleObstruction

abbrev Arm := Fin 3
abbrev Site := Arm × Point

def side : Point → Bool
  | none => true
  | some (p, _) => p

def base : Row Point := Option.isNone

def Active (x : Row Point) (p : Bool) : Prop :=
  ∃ k, side k = p ∧ x k ≠ base k

theorem inactive : ∀ p, ¬Active base p := by simp [Active]

theorem from_live {x : Row Point} {p : Bool} (h : Live x p) : Active x p := by
  obtain ⟨j, hj⟩ := h
  exact ⟨some (p,j), rfl, by simp [base, hj]⟩

/-- At most one secondary block can be active. If only one arm can
have an active primary block, its row has to belong to the given
class, and all other arms must be at baseline. -/
def tripod (p : Bool) (C : Family Point) : Family Site :=
  {x | (∀ i j, Active (rowAt x i) (!p) → Active (rowAt x j) (!p) → i = j) ∧
    ∀ i, (∀ j, j ≠ i → ¬Active (rowAt x j) p) →
      rowAt x i ∈ C ∧ ∀ j, j ≠ i → ¬Active (rowAt x j) (!p)}

def small := tripod false firstClass
def large := (tripod true secondClass)ᶜ

variable {p : Bool} {C : Family Point} {i : Arm} {x : Row Site}

theorem one_arm (hl : ∀ y ∈ C, Active y p) (hr : rowAt x i ∈ C)
    (hz : ∀ j, j ≠ i → ¬Active (rowAt x j) (!p)) : x ∈ tripod p C := by
  refine ⟨fun j k hj hk => ?_, fun j hj => ?_⟩
  · have hji : j = i := by_contra fun h => hz j h hj
    have hki : k = i := by_contra fun h => hz k h hk
    exact hji.trans hki.symm
  have he : i = j := by_contra fun h => hj i h (hl _ hr)
  subst j
  exact ⟨hr, hz⟩

theorem nested : small ⊆ large := by
  intro x hx hy
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i → ¬Active (rowAt x j) false := by
    by_cases h : ∃ i, Active (rowAt x i) false
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j hj h => hj (hy.1 j i h hi)⟩
    exact ⟨0, fun j _ hj => h ⟨j, hj⟩⟩
  obtain ⟨hd, hz⟩ := hx.2 i hi
  exact disjoint_base hd (hy.2 i hz).1

def plant (i : Arm) (y z : Row Point) : Row Site :=
  rows fun j => if j = i then y else z

@[simp] theorem plant_at (i : Arm) (y z : Row Point) : rowAt (plant i y z) i = y := by
  simp [plant]

theorem plant_other {i j : Arm} (h : j ≠ i) (y z : Row Point) :
    rowAt (plant i y z) j = z := by simp [plant, h]

theorem tripod_ample (hc : Ample C) (hl : ∀ y ∈ C, Active y p) :
    Ample (tripod p C) := by
  apply ample_of_realize
  intro t ht
  by_cases h : ∃ i : Arm, ∀ j, j ≠ i → ∀ k, side k = p → t (j,k) = true
  · obtain ⟨i, hi⟩ := h
    have get (y z : Row Point) (hz : ¬Active z p) :
        ∃ x, rowAt x i ∈ C ∧ (∀ j, j ≠ i → ¬Active (rowAt x j) (!p)) ∧
          Agree t x (plant i y z) := by
      obtain ⟨x, hx, he⟩ := ht (plant i y z)
      have off (j) (hj : j ≠ i) : ¬Active (rowAt x j) p := by
        rintro ⟨k, hk, hn⟩
        have eq : rowAt x j k = rowAt (plant i y z) j k := he _ (hi j hj k hk)
        rw [plant_other hj] at eq
        exact hz ⟨k, hk, eq ▸ hn⟩
      exact ⟨x, (hx.2 i off).1, (hx.2 i off).2, he⟩
    have hs : Sh C (rowAt t i) := by
      intro y
      obtain ⟨x, hx, _, he⟩ := get y base (inactive p)
      refine ⟨_, hx, fun k hk => ?_⟩
      have hh : rowAt x i k = rowAt (plant i y base) i k := he _ hk
      simpa using hh
    have absent (j) (hj : j ≠ i) (k) (hk : side k = !p) : t (j,k) = false := by
      let z : Row Point := fun a => if side a = p then base a else !(base a)
      have hin : ¬Active z p := by
        rintro ⟨a, ha, hn⟩
        exact hn (by simp [z, ha])
      obtain ⟨x, _, hz, he⟩ := get z z hin
      by_contra hn
      have eq : rowAt x j k = rowAt (plant i z z) j k := he _ (by simpa using hn)
      rw [plant_other hj] at eq
      exact hz j hj ⟨k, hk, by simp [eq, z, hk]⟩
    obtain ⟨x, hx⟩ := hc.realize hs
    refine ⟨plant i x base, fun y hy => one_arm (i := i) hl (hx _ ?_) ?_⟩
    · intro k hk
      have he : rowAt (plant i x base) i k = rowAt y i k := hy _ hk
      simpa using he
    intro j hj
    rintro ⟨k, hk, hn⟩
    have he : rowAt (plant i x base) j k = rowAt y j k := hy _ (absent j hj k hk)
    rw [plant_other hj] at he
    exact hn he.symm
  · obtain ⟨w, hw, he⟩ := ht (fun z => !(base z.2))
    let fixed : Row Site := fun z => if side z.2 = p then !(base z.2) else base z.2
    refine ⟨fixed, fun y hy => ?_⟩
    have transfer (i : Arm) : Active (rowAt y i) (!p) → Active (rowAt w i) (!p) := by
      rintro ⟨k, hk, hn⟩
      have hm : t (i,k) = true := by
        by_contra hh
        have heq : fixed (i,k) = rowAt y i k := hy _ (by simpa using hh)
        exact hn (by simp [← heq, fixed, hk])
      exact ⟨k, hk, by simp [rowAt, he _ hm]⟩
    refine ⟨fun i j hi hj => hw.1 _ _ (transfer i hi) (transfer j hj), ?_⟩
    intro i hi
    push Not at h
    obtain ⟨j, hj, k, hk, hm⟩ := h i
    have heq : fixed (j,k) = rowAt y j k := hy _ (by simpa using hm)
    exact (hi j hj ⟨k, hk, by simp [← heq, fixed, hk]⟩).elim

theorem small_ample : Ample small := tripod_ample first_ample fun _ h => from_live (first_live h)
theorem large_ample : Ample large :=
  (tripod_ample second_ample fun _ h => from_live (second_live h)).compl

end TruthMines.Results.SignedBall
