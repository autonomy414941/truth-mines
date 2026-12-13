import TruthMines.SphericalPoints.Grid

/-!
# Area from uniform grid comparison

The lower bounds supplied by all grids have a supremum. Every grid also
supplies an upper bound for it. No assumption on smoothness of the
boundary is needed.
-/

open Finset

noncomputable section

namespace SphericalPoints.Region

variable (S : Region)

def lower : Set ℝ := insert 0 (Set.range fun G : Grid S.R => S.mass G - S.err G.h)

def area := sSup S.lower

lemma upper (G : Grid S.R) : S.mass G + S.err G.h ∈ upperBounds S.lower := by
  rintro _ (rfl|⟨H,rfl⟩)
  · exact add_nonneg (by unfold mass; positivity) (S.err_pos G.pos).le
  · exact S.compare H G

lemma bdd : BddAbove S.lower := ⟨_,S.upper (Grid.shifted _ 0 0 S.pos)⟩

lemma area_nonneg : 0 ≤ S.area := le_csSup S.bdd (Set.mem_insert _ _)

lemma area_le (G : Grid S.R) : S.area ≤ S.mass G + S.err G.h :=
  csSup_le ⟨0,Set.mem_insert _ _⟩ (S.upper G)

lemma le_area (G : Grid S.R) : S.mass G - S.err G.h ≤ S.area :=
  le_csSup S.bdd (Set.mem_insert_of_mem _ (Set.mem_range_self G))

lemma approximate (G : Grid S.R) : |S.mass G - S.area| ≤ S.err G.h := by
  rw [abs_le]
  constructor <;> linarith [S.area_le G,S.le_area G]

lemma mass_nonneg (G : Grid S.R) : 0 ≤ S.mass G := by
  unfold mass
  positivity

lemma mass_le (G : Grid S.R) : S.mass G ≤ (2*S.R+G.h)^2 := by
  classical
  have he := Nat.cast_le (α := ℝ) |>.mpr
    (show #(S.grid G.x G.y) ≤ _ from card_filter_le _ _)
  rw [card_product,Nat.cast_mul] at he
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg G.h)).trans ?_
  rw [sq,sq,mul_mul_mul_comm G.h G.h]
  have hy := G.y.width S.pos.le
  rw [G.step] at hy
  exact mul_le_mul (G.x.width S.pos.le) hy
    (mul_nonneg G.pos.le (by positivity)) (by have := S.pos; have := G.pos; positivity)

lemma area_bound : S.area ≤ 15*S.cost*S.R^2 := by
  let G := Grid.shifted S.R 0 0 S.pos
  have hx : G.h = S.R := rfl
  refine (S.area_le G).trans ((add_le_add_left (S.mass_le G) _).trans ?_)
  rw [hx,err]
  linarith only [mul_le_mul_of_nonneg_right S.one_le_cost (sq_nonneg S.R)]

end SphericalPoints.Region
