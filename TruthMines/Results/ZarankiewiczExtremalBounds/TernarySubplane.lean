module

public import TruthMines.Results.ZarankiewiczExtremalBounds.Subplane

/-!
# Three exact families from the strict bound

At deficits 9, 10 and 12 the order-`t` Roman bound is integral, but its
transfer is strict. In characteristic three delete the subplane of order
three except for four, three or one points and lines, respectively.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open Finset Sum PlaneDeletion

open scoped Classical

private theorem restore {b r t z : ℕ} (ht : 2 ≤ t) (hsize : t+r = 13) (hl : t^2 ≤ 3^b)
    (A B : Finset (Index (ZMod 3))) (ha : A.card = r) (hb : B.card = r)
    (hz : z + 8*r = 52 + block A B) :
    let q := 3^b
    ZarankiewiczRectangleFreeLower (q^2+q+1-t) ((q+1)*(q^2+q+1-2*t)+z) := by
  have hb' : b ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hl
    nlinarith
  let := Fintype.ofFinite (GaloisField 3 b)
  apply subplane_except (algebraMap (ZMod 3) (GaloisField 3 b))
    (Fintype.card_eq_nat_card.trans (GaloisField.card 3 b hb')) (ZMod.card 3)
    hsize (by nlinarith) A B ha hb
  linarith only [hz]

theorem zarankiewicz_9_below_plane_exact {b : ℕ} (hb : 81 ≤ 3^b) :
    let q := 3^b
    ZarankiewiczRectangleFreeLower (q^2+q+1-9) ((q+1)*(q^2+q+1-18)+29) ∧
    ZarankiewiczRectangleFreeUpper (q^2+q+1-9) ((q+1)*(q^2+q+1-18)+29) := by
  refine ⟨?_, zarankiewicz_below_plane_strict (t := 9) (m := 2) (by decide) hb
    (by decide) (by decide) (by decide)⟩
  let A : Finset (Index (ZMod 3)) := {affine (0,0), affine (0,1), affine (1,1), ideal 0}
  let B : Finset (Index (ZMod 3)) := {affine (0,0), affine (0,-1), affine (1,0), ideal 0}
  apply restore (r := 4) (by decide) rfl hb A B (by simp [A, affine, ideal]) (by simp [B, affine, ideal])
  simp [block, A, B, entry, inc, affine, ideal]

theorem zarankiewicz_10_below_plane_exact {b : ℕ} (hb : 100 ≤ 3^b) :
    let q := 3^b
    ZarankiewiczRectangleFreeLower (q^2+q+1-10) ((q+1)*(q^2+q+1-20)+34) ∧
    ZarankiewiczRectangleFreeUpper (q^2+q+1-10) ((q+1)*(q^2+q+1-20)+34) := by
  refine ⟨?_, zarankiewicz_below_plane_strict (t := 10) (m := 2) (by decide) hb
    (by decide) (by decide) (by decide)⟩
  let A : Finset (Index (ZMod 3)) := {affine (0,0), affine (0,1), ideal 0}
  let B : Finset (Index (ZMod 3)) := {affine (0,0), affine (0,-1), ideal 0}
  apply restore (r := 3) (by decide) rfl hb A B (by simp [A, affine, ideal]) (by simp [B, affine, ideal])
  simp [block, A, B, entry, inc, affine, ideal]

theorem zarankiewicz_12_below_plane_exact {b : ℕ} (hb : 144 ≤ 3^b) :
    let q := 3^b
    ZarankiewiczRectangleFreeLower (q^2+q+1-12) ((q+1)*(q^2+q+1-24)+45) ∧
    ZarankiewiczRectangleFreeUpper (q^2+q+1-12) ((q+1)*(q^2+q+1-24)+45) := by
  refine ⟨?_, zarankiewicz_below_plane_strict (t := 12) (m := 2) (by decide) hb
    (by decide) (by decide) (by decide)⟩
  apply restore (r := 1) (by decide) rfl hb {affine (0,0)} {affine (0,0)} rfl rfl
  simp [block, entry, inc, affine]

end TruthMines.Results.ZarankiewiczExtremalBounds
