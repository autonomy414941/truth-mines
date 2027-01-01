module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.OrbitData9
import Mathlib.Data.Nat.Bitwise

/-! # Checking the two projective orbits of systematic eight-point arrays -/

@[expose] public section

open Matrix TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

/-- Decode a normalized five-column tail as an eight-point array. -/
def orbitFrame (L : List K9Point) : Matrix (Fin 8) (Fin 5) K9 :=
  systematicArc (fun i => decodeK9 (L[i.val]!).1.val) (fun i => decodeK9 (L[i.val]!).2.val)

def orbitDigit (n i : ℕ) : ℕ := (n >>> (4*i)) &&& 15

def orbitLabel (d : K9Orbit) (i : Fin 8) : Fin 8 := Fin.ofNat 8 (orbitDigit d.perm i.val)
def orbitScalar (d : K9Orbit) (i : Fin 8) := decodeK9 (orbitDigit d.scalars i.val)
def orbitAmbient (d : K9Orbit) : Matrix (Fin 5) (Fin 5) K9 :=
  .of fun i j => decodeK9 (orbitDigit d.ambient (5*i.val+j.val))

def orbitTransform (d : K9Orbit) : Matrix (Fin 8) (Fin 5) K9 :=
  changeRepresentatives ((orbitFrame (orbitRep d.representative)).submatrix (orbitLabel d) id)
    (orbitAmbient d) (orbitScalar d)

/-- Verify the bijection of point labels and all forty coordinates of a projectivity. -/
def orbitPasses (d : K9Orbit) : Bool :=
  decide (∀ i j : Fin 8, orbitLabel d i = orbitLabel d j → i = j) &&
    (decide (∀ i : Fin 8, orbitScalar d i ≠ 0) &&
      decide (∀ (i : Fin 8) (j : Fin 5), encodeK9 (orbitTransform d i j) = encodeK9 (orbitFrame d.key i j)))

private theorem nonsingular_ambient (d : K9Orbit) (he : orbitTransform d = orbitFrame d.key) :
    (orbitAmbient d).det ≠ 0 := by
  classical
  let f := Fin.castLEEmb (by decide : 5 ≤ 8)
  let M := (orbitFrame (orbitRep d.representative)).submatrix (orbitLabel d) id
  have hfront : (orbitTransform d).submatrix f id = 1 := by
    rw [he]
    apply Matrix.ext
    intro i j
    simp [orbitFrame, systematicArc, f, i.isLt]
    rfl
  have hdet := congrArg Matrix.det hfront
  change (.of (fun i j => orbitScalar d (f i) * (M.submatrix f id * orbitAmbient d) i j) :
    Matrix (Fin 5) (Fin 5) K9).det = (1 : Matrix (Fin 5) (Fin 5) K9).det at hdet
  rw [Matrix.det_mul_column, Matrix.det_mul] at hdet
  intro h
  simp [h] at hdet

/-- The point permutation, row scalars, and ambient matrix in a checked
record give a projective equivalence with the named representative. -/
theorem orbitPasses_equivalent (d : K9Orbit) (h : orbitPasses d) :
    ProjectivelyEquivalent (orbitFrame (orbitRep d.representative)) (orbitFrame d.key) := by
  classical
  simp only [orbitPasses, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hinj, hs, he⟩ := h
  let σ := Equiv.ofBijective (orbitLabel d) ⟨hinj, Finite.surjective_of_injective hinj⟩
  have heq : orbitTransform d = orbitFrame d.key := Matrix.ext fun i j => by
    simpa only [decodeK9_encodeK9] using congrArg (fun z : Fin 9 => decodeK9 z.val) (he i j)
  let M := orbitFrame (orbitRep d.representative)
  have hT := nonsingular_ambient d heq
  rw [← heq]
  exact (ProjectivelyEquivalent.reindex M σ).trans
    (ProjectivelyEquivalent.change (M.submatrix σ id) (orbitAmbient d) (orbitScalar d) hT hs)

/-- A verified projectivity preserves the rank and matches its coordinate
units bijectively by the induced permutation of four-subsets. -/
theorem orbitPasses_signature (d : K9Orbit) (h : orbitPasses d) :
    (chowdhury (orbitFrame d.key) 1).rank =
      (chowdhury (orbitFrame (orbitRep d.representative)) 1).rank ∧
    ∃ r : Equiv.Perm (Row 8 4), ∀ C : Row 8 4,
      Pi.single C 1 ∈ Set.range (chowdhury (orbitFrame d.key) 1).mulVec ↔
      Pi.single (r C) 1 ∈ Set.range (chowdhury (orbitFrame (orbitRep d.representative)) 1).mulVec := by
  exact (orbitPasses_equivalent d h).symm.signature 1

/-- A verified orbit record transports a coordinate unit from its representative. -/
theorem orbitPasses_sound (d : K9Orbit) (h : orbitPasses d)
    (hr : ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range
      (chowdhury (orbitFrame (orbitRep d.representative)) 1).mulVec) :
    ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury (orbitFrame d.key) 1).mulVec := by
  obtain ⟨_,r,hu⟩ := orbitPasses_signature d h
  obtain ⟨C,hC⟩ := hr
  obtain ⟨D,rfl⟩ := r.surjective C
  exact ⟨D,(hu D).mpr hC⟩

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
