import TruthMines.SimplexLatticeCoverings.RootLattice

/-!
# Passing to a sublattice by correcting a syndrome

Use the quotient on the coefficient side of the root basis. Reserving one
unit of slack in every coordinate allows both a positive unit vector and
the negative all-ones vector as corrections. Their images in the quotient
sum to zero. This supplies one more generator than just the coordinate
directions, and the same argument works for sums of several corrections.
-/

namespace TruthMines.SimplexLatticeCoverings
open Finset Matrix

variable {d : ℕ} {G : Type*} [AddCommGroup G]

/-- The extra direction is the negative sum of the others. -/
def directions (g : Fin d → G) : Option (Fin d) → G
  | none => -∑ i, g i
  | some i => g i

/-- Sums of at most `r` elements, with repetitions. -/
def Reaches {ι : Type*} (a : ι → G) (r : ℕ) (x : G) : Prop :=
  ∃ l : List ι, l.length ≤ r ∧ (l.map a).sum = x

def syndrome (g : Fin d → G) : Grid d →+ G where
  toFun z := ∑ i, z i • g i
  map_zero' := by simp
  map_add' u v := by simp [add_smul, sum_add_distrib]

private def step : Option (Fin d) → Grid d
  | none => fun _ => -1
  | some j => fun i => if i = j then 1 else 0

private theorem syndrome_step (g : Fin d → G) (j : Option (Fin d)) :
    syndrome g (step j) = directions g j := by
  cases j with
  | none => simp [syndrome, step, directions]
  | some j => simp [syndrome, step, directions, ite_smul]

private theorem step_bounds (j : Option (Fin d)) :
    (∀ i, -1 ≤ rootMap d (step j) i) ∧ (∑ i, step j i) ≤ 1 := by
  cases j with
  | none =>
    simp [rootMap_apply, step]
  | some j =>
    simp [rootMap_apply, step]
    intro i
    split <;> omega

private theorem correction (g : Fin d → G) {r : ℕ} {a : G} (h : Reaches (directions g) r a) :
    ∃ w, syndrome g w = a ∧ (∀ i, -(r : ℤ) ≤ rootMap d w i) ∧ ∑ i, w i ≤ (r : ℤ) := by
  obtain ⟨l, hl, rfl⟩ := h
  induction l generalizing r with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | cons j l ih =>
    cases r with
    | zero => simp at hl
    | succ r =>
      obtain ⟨w, hw, hwle, hsum⟩ := ih (by simpa using hl)
      obtain ⟨he, ht⟩ := step_bounds j
      refine ⟨step j + w, by simp [syndrome_step, hw], ?_, ?_⟩
      · intro i
        rw [map_add, Pi.add_apply]
        have := he i
        have := hwle i
        omega
      · simp only [Pi.add_apply, sum_add_distrib]
        omega

/-- The grid radius of the new cover. -/
def gridRadius (d r : ℕ) : ℤ := ↑(d * (d - 1) / 2 : ℕ) + ((d : ℤ) + 1) * r

/-- Lift a diameter bound for a zero-sum generating tuple in a finite
abelian group to a simplex covering, retaining the group order as an
index factor. The corresponding real radius is `(d+1)(d/2+r)`. -/
theorem lift_cover [Fintype G] (hd : 0 < d) (r : ℕ) (g : Fin d → G)
    (reach : ∀ a, Reaches (directions g) r a) :
    ∃ L : AddSubgroup (Grid d), L.index = Fintype.card G * (d + 1) ^ (d - 1) ∧
      GridCover L (gridRadius d r) ∧ SimplexCover L (gridRadius d r + d) := by
  let L := (syndrome g).ker.map (rootMap d)
  have hi : L.index = Fintype.card G * (d + 1) ^ (d - 1) := by
    have surj : Function.Surjective (syndrome g) := by
      intro a
      obtain ⟨w, hw, _⟩ := correction g (reach a)
      exact ⟨w, hw⟩
    have hinj : Function.Injective (rootMap d) := by
      apply Matrix.mulVec_injective_of_det_ne_zero (M := rootBasis d)
      rw [rootBasis_det hd]
      exact pow_ne_zero _ (by omega)
    unfold L
    rw [AddSubgroup.index_map_of_injective _ hinj, rootMap_index hd,
      AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr surj,
      AddSubgroup.card_top, Nat.card_eq_fintype_card]
  have hc : GridCover L (gridRadius d r) := by
    intro x
    obtain ⟨_, ⟨z, rfl⟩, hle, hs⟩ := rootMap_cover hd (fun i => x i - r)
    obtain ⟨w, hw, hwle, hsum⟩ := correction g (reach (syndrome g z))
    refine ⟨rootMap d (z - w), ⟨z - w, ?_, rfl⟩, ?_, ?_⟩
    · change syndrome g (z - w) = 0
      rw [map_sub, hw, sub_self]
    · intro i
      rw [map_sub, Pi.sub_apply]
      have hzi : rootMap d z i ≤ x i - r := hle i
      linarith [hwle i]
    · simp only [map_sub, Pi.sub_apply, sum_sub_distrib, rootMap_sum,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs ⊢
      unfold gridRadius
      linarith
  exact ⟨L, hi, hc, hc.real⟩

end TruthMines.SimplexLatticeCoverings
