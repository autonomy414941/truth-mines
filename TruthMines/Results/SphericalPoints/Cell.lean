module

public import TruthMines.Results.SphericalPoints.Interior
public import TruthMines.Results.SphericalPoints.Domain

/-!
# Integral vectors in one residue class
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace SphericalPoints

variable {m : ℕ} [NeZero m] {X : ℝ} {u : ℤ × ℤ}

lemma step_pos (m : ℕ) [NeZero m] (hX : 0 < X) : 0 < (m:ℝ)/X := by
  have := NeZero.pos m
  positivity

lemma grid_node {R t : ℝ} {z : ZMod m} (hX : 0 < X) :
    t ∈ (Mesh.shifted R (z.val/X) (step_pos m hX)).nodes ↔
      |t| ≤ R ∧ ∃ a : ℤ, (a : ZMod m) = z ∧ (a:ℝ)/X = t := by
  change t ∈ Mesh.grid _ _ _ _ ↔ _
  rw [Mesh.mem_grid (step_pos m hX), abs_le]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨(z.val:ℤ) + (m:ℤ)*i, ?_, ?_⟩
    · simp
    · push_cast
      ring
  · rintro ⟨a,ha,rfl⟩
    have hc : (((z.val:ℤ) : ZMod m)) = (a : ZMod m) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val,ha]
    obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp hc)
    have he : a = (z.val:ℤ) + (m:ℤ)*i := by omega
    refine ⟨i,?_⟩
    rw [he]
    push_cast
    ring

namespace Region

variable (S : Region) {z : ZMod m × ZMod m}

def cell (z : ZMod m × ZMod m) (X : ℝ) : Finset (ℤ × ℤ) :=
  let I := window (S.R * X)
  (I ×ˢ I).filter fun u => liftVec (ZMod m) u = z ∧ S.test (scaleDown u X)

lemma bound (hX : 0 < X) (hu : S.test (scaleDown u X)) :
    |(u.1:ℝ)| ≤ S.R * X ∧ |(u.2:ℝ)| ≤ S.R * X := by
  have he := S.inside _ hu
  simpa only [scaleDown,abs_div,abs_of_pos hX,div_le_iff₀ hX] using he

omit [NeZero m] in
lemma mem_cell (hX : 0 < X) :
    u ∈ S.cell z X ↔ liftVec (ZMod m) u = z ∧ S.test (scaleDown u X) := by
  rw [cell,mem_filter,mem_product,mem_window,mem_window,and_iff_right_of_imp]
  exact fun h => S.bound hX h.2

def lattice (z : ZMod m × ZMod m) (hX : 0 < X) : Grid S.R :=
  Grid.shifted _ (z.1.val/X) (z.2.val/X) (step_pos m hX)

lemma lat_iff {t : ℝ × ℝ} (hX : 0 < X) :
    t ∈ S.grid (S.lattice z hX).x (S.lattice z hX).y ↔
      ∃ u ∈ S.cell z X, scaleDown u X = t := by
  rw [S.mem_grid]
  simp only [lattice,Grid.shifted,grid_node hX]
  constructor
  · rintro ⟨⟨⟨_,i,hi,he⟩,⟨_,j,hj,hf⟩⟩,ht⟩
    have hv : scaleDown (i,j) X = t := Prod.ext he hf
    exact ⟨(i,j),(S.mem_cell hX).mpr ⟨Prod.ext hi hj,hv.symm ▸ ht⟩,hv⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨hz,ht⟩ := (S.mem_cell hX).mp hu
    obtain ⟨ha,hb⟩ := S.inside _ ht
    exact ⟨⟨⟨ha,u.1,congrArg Prod.fst hz,rfl⟩,
      ⟨hb,u.2,congrArg Prod.snd hz,rfl⟩⟩,ht⟩

lemma mass_lattice (z : ZMod m × ZMod m) (hX : 0 < X) :
    S.mass (S.lattice z hX) = ((m:ℝ)/X)^2 * #(S.cell z X) := by
  let G := S.lattice z hX
  have he : S.grid G.x G.y = (S.cell z X).image (fun u => scaleDown u X) := by
    ext t
    rw [mem_image]
    exact S.lat_iff hX
  have hi : Function.Injective (fun u => scaleDown u X) := by
    intro a b hab
    have hj := (Prod.ext_iff.mp hab)
    simp only [scaleDown,div_left_inj' hX.ne',Int.cast_inj] at hj
    exact Prod.ext hj.1 hj.2
  change ((m:ℝ)/X)^2 * #(S.grid G.x G.y) = _
  rw [he,card_image_of_injective _ hi]

end Region

end SphericalPoints
