module

public import TruthMines.Results.ZarankiewiczExtremalBounds.PlaneIncidence
public import TruthMines.Results.ZarankiewiczExtremalBounds.PlaneDeficit

/-!
# Sharpness by plane deletions

The two configurations only use zero and one as grid coordinates and
work in every characteristic.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open Finset Sum

namespace PlaneDeletion

noncomputable section

open scoped Classical

variable {K : Type} [Field K] [Fintype K]

/-- Delete the two grid directions, three corners of the unit square,
the line at infinity and four grid lines. -/
theorem grid_corner {q : ℕ} (hq : Fintype.card K = q) (hl : 10 ≤ q^2+q+1) :
    ZarankiewiczRectangleFreeLower (q^2+q+1-5) ((q+1)*(q^2+q+1-10)+12) := by
  let R : Finset (Index K) := {none, affine (0,0), affine (0,1), affine (1,0), ideal 0}
  let C : Finset (Index K) := {none, affine (0,0), affine (0,-1), ideal 0, ideal 1}
  exact delete hq hl R C (by simp [R, affine, ideal]) (by simp [C, affine, ideal])
    (by simp [block, R, C, affine, ideal, entry, inc])

/-- Include the fourth corner and the line through it and the origin. -/
theorem grid_diagonal {q : ℕ} (hq : Fintype.card K = q) (hl : 12 ≤ q^2+q+1) :
    ZarankiewiczRectangleFreeLower (q^2+q+1-6) ((q+1)*(q^2+q+1-12)+16) := by
  let R : Finset (Index K) := {none, affine (0,0), affine (0,1), affine (1,0), affine (1,1), ideal 0}
  let C : Finset (Index K) := {none, affine (0,0), affine (0,-1), affine (1,0), ideal 0, ideal 1}
  exact delete hq hl R C (by simp [R, affine, ideal]) (by simp [C, affine, ideal])
    (by simp [block, R, C, affine, ideal, entry, inc])

end

end PlaneDeletion

/-- The deletion formula five below the projective-plane order. -/
theorem zarankiewicz_5_below_plane_exact {q : ℕ} (hq : IsPrimePow q) (hl : 25 ≤ q) :
    ZarankiewiczRectangleFreeLower (q^2+q+1-5) ((q+1)*(q^2+q+1-10)+12) ∧
    ZarankiewiczRectangleFreeUpper (q^2+q+1-5) ((q+1)*(q^2+q+1-10)+12) := by
  refine ⟨?_, zarankiewicz_below_plane (t := 5) (m := 1) (by decide) hl
    (by decide) (by decide) (by decide)⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  let : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let := Fintype.ofFinite (GaloisField p k)
  exact PlaneDeletion.grid_corner (K := GaloisField p k)
    (Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')) (by omega)

/-- The deletion formula six below the projective-plane order. -/
theorem zarankiewicz_6_below_plane_exact {q : ℕ} (hq : IsPrimePow q) (hl : 36 ≤ q) :
    ZarankiewiczRectangleFreeLower (q^2+q+1-6) ((q+1)*(q^2+q+1-12)+16) ∧
    ZarankiewiczRectangleFreeUpper (q^2+q+1-6) ((q+1)*(q^2+q+1-12)+16) := by
  refine ⟨?_, zarankiewicz_below_plane (t := 6) (m := 1) (by decide) hl
    (by decide) (by decide) (by decide)⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  let : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let := Fintype.ofFinite (GaloisField p k)
  exact PlaneDeletion.grid_diagonal (K := GaloisField p k)
    (Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')) (by omega)

end TruthMines.Results.ZarankiewiczExtremalBounds
