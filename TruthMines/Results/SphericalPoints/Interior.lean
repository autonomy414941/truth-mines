module

public import TruthMines.Results.SphericalPoints.Area

/-!
# An interior point forces positive area
-/

@[expose] public section

open Finset Filter Topology
open scoped Classical

noncomputable section

namespace SphericalPoints.Region

variable (S : Region) {a b t : ℝ}

lemma rectangle_mass (G : Grid S.R) (ht : 0 < t) (hg : G.h ≤ t/2)
    (hin : ∀ x y, a ≤ x → x ≤ a+t → b ≤ y → y ≤ b+t → S.test (x,y)) :
    (t/2)^2 ≤ S.mass G := by
  obtain ⟨hl,hd⟩ := S.inside _ (hin a b le_rfl (by linarith) le_rfl (by linarith))
  obtain ⟨hr,hu⟩ := S.inside _ (hin (a+t) (b+t) (by linarith) le_rfl (by linarith) le_rfl)
  have he := (abs_le.mp (G.x.approx a (a+t) (abs_le.mp hl).1 (by linarith)
    (abs_le.mp hr).2)).1
  have hf := (abs_le.mp (G.y.approx b (b+t) (abs_le.mp hd).1 (by linarith)
    (abs_le.mp hu).2)).1
  rw [G.step] at hf
  let A := clip G.x.nodes a (a+t)
  let B := clip G.y.nodes b (b+t)
  have ha : t/2 ≤ G.h * #A := by unfold A Grid.h at *; linarith
  have hb : t/2 ≤ G.h * #B := by unfold B Grid.h at *; linarith
  have hsub : A ×ˢ B ⊆ S.grid G.x G.y := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hx₁,hx₂,hx₃⟩ := mem_clip.mp hx
    obtain ⟨hy₁,hy₂,hy₃⟩ := mem_clip.mp hy
    exact (S.mem_grid).mpr ⟨⟨hx₁,hy₁⟩, hin x y hx₂ hx₃ hy₂ hy₃⟩
  have hv := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
  rw [card_product,Nat.cast_mul] at hv
  rw [sq]
  have ht' : 0 ≤ t/2 := by positivity
  refine (mul_le_mul ha hb ht' (ht'.trans ha)).trans ?_
  rw [mul_mul_mul_comm,← sq]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

lemma area_pos_rectangle (ht : 0 < t)
    (hin : ∀ x y, a ≤ x → x ≤ a+t → b ≤ y → y ≤ b+t → S.test (x,y)) :
    0 < S.area := by
  have hp := S.pos
  have hc := S.cost_pos
  let h := min (min S.R (t/2)) (t^2/(48*S.cost*S.R))
  have hh : 0 < h := by unfold h; positivity
  let G := Grid.shifted S.R 0 0 hh
  have hg : G.h ≤ t/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr : h ≤ S.R := (min_le_left _ _).trans (min_le_left _ _)
  have hk : h ≤ t^2/(48*S.cost*S.R) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hk
  have he : S.err G.h < (t/2)^2 := by
    have hu := mul_le_mul_of_nonneg_right hr (mul_pos hc hh).le
    change S.cost * (4*S.R+2*h)*h < _
    linarith only [hk,hu,sq_pos_of_pos ht]
  exact lt_of_lt_of_le (sub_pos.mpr (he.trans_le (S.rectangle_mass G ht hg hin))) (S.le_area G)

lemma area_pos {u : ℝ × ℝ} (hu : ∀ᶠ v in 𝓝 u, S.test v) : 0 < S.area := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hu
  refine S.area_pos_rectangle (a := u.1) (b := u.2) (t := r/2) (by positivity) ?_
  intro x y hx hx' hy hy'
  apply hb
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
  dsimp
  constructor <;> constructor <;> linarith

end SphericalPoints.Region
