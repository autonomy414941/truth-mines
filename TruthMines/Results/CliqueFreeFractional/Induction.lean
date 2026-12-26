module

public import TruthMines.Results.CliqueFreeFractional.Transfer

/-!
# Removing all triangle penalties by induction
-/

@[expose] public noncomputable section

open Finset TruthMines.Core.Combinatorics
open scoped Classical

universe u

namespace TruthMines.Core.Combinatorics

theorem Strict.triangle_free {V : Type u} {G : SimpleGraph V} {S : Finset V} {f : V → ℕ}
    (strict : Strict G f S)
    (small : ∀ y ∈ S, TruthMines.Results.CliqueFreeFractional.triangles G f S y < 1) :
    TruthMines.Results.CliqueFreeFractional.Avoids G S 3 := by
  open TruthMines.Results.CliqueFreeFractional in
  have two {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (yx : G.Adj y x) (yz : G.Adj y z) (xz : G.Adj x z)
      (a : f x < f y) (b : f z < f y) : False := by
    have ux := mem_back.mpr ⟨hx,yx,a⟩
    have uz := mem_back.mpr ⟨hz,yz,b⟩
    apply (small y hy).not_ge
    rcases lt_or_gt_of_ne (strict x hx z hz xz) with e | e
    · exact triangle_present uz (mem_inter.mpr ⟨mem_back.mpr ⟨hx,xz.symm,e⟩,ux⟩)
    exact triangle_present ux (mem_inter.mpr ⟨mem_back.mpr ⟨hz,xz,e⟩,uz⟩)
  intro T sub cl
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := SimpleGraph.is3Clique_iff.mp cl
  simp only [insert_subset_iff, singleton_subset_iff] at sub
  obtain ⟨hx,hy,hz⟩ := sub
  rcases lt_or_gt_of_ne (strict x hx y hy xy) with l | l
  · rcases lt_or_gt_of_ne (strict y hy z hz yz) with h | h
    · exact two hx hz hy xz.symm yz.symm xy (l.trans h) h
    exact two hx hy hz xy.symm yz xz l h
  rcases lt_or_gt_of_ne (strict x hx z hz xz) with h | h
  · exact two hx hz hy xz.symm yz.symm xy h (l.trans h)
  exact two hy hx hz xy xz yz l h

end TruthMines.Core.Combinatorics

namespace TruthMines.Results.CliqueFreeFractional

variable {V : Type u}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}
variable {f : V → ℕ} {a c : ℝ} {m : ℕ}

namespace Strict
export TruthMines.Core.Combinatorics.Strict (triangle_free)
end Strict

/-- At the first scale it suffices to discard all vertices that are
last in a triangle, as well as vertices with more than 2m predecessors. -/
theorem first_scale (base : Sublinear.{u} 3) (ha : 0 < a) (r : ℕ) :
    ∃ m : ℕ, 0 < m ∧ AtScale.{u} r a m (2*(m:ℝ)^2) := by
  obtain ⟨n,h⟩ := base (4*a) (by positivity)
  let m := n+1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨m,hm,?_⟩
  intro V G f S strict _
  let T := S.filter fun y => #(back G f S y) ≤ 2*m ∧ triangles G f S y < 1
  have sub : T ⊆ S := filter_subset _ _
  have small : Bound G f T (2*m) := fun y hy =>
    (card_le_card (back_mono G f sub y)).trans (mem_filter.mp hy).2.1
  have free := (strict.restrict sub).triangle_free (fun y hy =>
    (triangles_mono G f sub y).trans_lt (mem_filter.mp hy).2.2)
  have ok := h (2*m) (by unfold m; omega) (strict.restrict sub) free small
  have coef : 2*(m:ℝ)^2/(m:ℝ)^2 = 2 := by field_simp
  have nn (y) : 0 ≤ 1/(m:ℝ)*degree G f S y := by unfold degree; positivity
  apply ok.extend sub
  · intro y _
    have eq : 4*a / ↑(2*m) = a/m*2 := by push_cast; field_simp; norm_num
    rw [eq, target, coef]
    exact mul_le_mul_of_nonneg_left (by linarith [nn y,triangles_nn G f S y])
      (by positivity)
  intro y hy nmem
  by_cases sz : #(back G f S y) ≤ 2*m
  · have big : 1 ≤ triangles G f S y := le_of_not_gt fun ht =>
      nmem (mem_filter.mpr ⟨hy,sz,ht⟩)
    rw [target,coef]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [nn y])
  exact target_nonpos ha.le (by positivity) hm (lt_of_not_ge sz)

/-- Each step removes 1/6 of a unit from the triangle coefficient.
The required next degree scale can depend on the whole preceding proof. -/
theorem remove_cost (hr : 2 ≤ r) (ih : Sublinear.{u} r) (ha : 0 ≤ a)
    (k : ℕ) (start : ∃ m : ℕ, 0 < m ∧ AtScale.{u} (r+1) a m ((k:ℝ)/6)) :
    ∃ d : ℕ, 0 < d ∧ AtScale.{u} (r+1) a d 0 := by
  induction k with
  | zero => simpa using start
  | succ k prev =>
    obtain ⟨m,hm,h⟩ := start
    rw [Nat.cast_succ,add_div] at h
    exact prev (h.improve hr ih ha (by positivity) hm)

theorem Sublinear.step (base : Sublinear.{u} 3) (hr : 2 ≤ r) (ih : Sublinear.{u} r) :
    Sublinear.{u} (r+1) := by
  intro a ha
  obtain ⟨m,hm,h⟩ := first_scale base ha (r+1)
  have eq : ((12*m^2 : ℕ) : ℝ)/6 = 2*(m:ℝ)^2 := by push_cast; ring
  obtain ⟨k,hk,ready⟩ := remove_cost hr ih ha.le (12*m^2) ⟨m,hm,by rw [eq]; exact h⟩
  refine ⟨k,?_⟩
  intro d hd V G f S strict free bound
  have dp := hk.trans_le hd
  obtain ⟨L,ok⟩ := ready.enlarge ha.le le_rfl hk hd strict free
  refine ⟨L,fun y hy => le_trans ?_ (ok y hy)⟩
  have le : 1/(d:ℝ) * degree G f S y ≤ 1 := by
    rw [one_div, inv_mul_eq_div,div_le_one (by positivity)]
    exact Nat.cast_le.mpr (bound y hy)
  simp only [target,zero_div,zero_mul,sub_zero]
  exact le_mul_of_one_le_right (by positivity) (by linarith)

end TruthMines.Results.CliqueFreeFractional
