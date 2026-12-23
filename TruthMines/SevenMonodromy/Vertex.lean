module

public import TruthMines.SevenMonodromy.Development

/-!
# Exact angle cycle at the common vertex

The four sectors in the link have pairwise disjoint interiors and
tile one closed half-plane. This checks that the link makes a single
half-turn, without using a floating point angle calculation.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Polygon

def Sector (i : Fin 4) (x : Ray) : Prop :=
  cross (rays i.castSucc) x ≤ 0 ∧ 0 ≤ cross (rays i.succ) x

def Interior (i : Fin 4) (x : Ray) : Prop :=
  cross (rays i.castSucc) x < 0 ∧ 0 < cross (rays i.succ) x

theorem cross_identity (r s x : Ray) :
    s 1 * cross r x - r 1 * cross s x = cross r s * x 1 := by
  unfold cross
  ring

theorem sector_lower {i : Fin 4} {x : Ray} (h : Sector i x) : x 1 ≤ 0 := by
  have hc := ray_order i.castSucc i.succ (by fin_cases i <;> decide)
    (by fin_cases i <;> decide)
  have h₀ := mul_nonneg_of_nonpos_of_nonpos (ray_lower i.succ) h.1
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (ray_lower i.castSucc) h.2
  have hp := sub_nonneg.mpr (h₁.trans h₀)
  rw [cross_identity] at hp
  exact le_of_not_gt (fun ht => (mul_neg_of_neg_of_pos hc ht).not_ge hp)

theorem tile (x : Ray) : (∃ i, Sector i x) ↔ x 1 ≤ 0 := by
  constructor
  · rintro ⟨i,hi⟩
    exact sector_lower hi
  intro h
  have h₀ : cross (rays 0) x ≤ 0 := by simpa [cross, ray_boundary.1] using h
  have h₄ : 0 ≤ cross (rays 4) x := by simpa [cross, ray_boundary.2] using h
  rcases le_total 0 (cross (rays 1) x) with h₁ | h₁
  · exact ⟨0,h₀,h₁⟩
  rcases le_total 0 (cross (rays 2) x) with h₂ | h₂
  · exact ⟨1,h₁,h₂⟩
  rcases le_total 0 (cross (rays 3) x) with h₃ | h₃
  · exact ⟨2,h₂,h₃⟩
  exact ⟨3,h₃,h₄⟩

theorem no_overlap {i j : Fin 4} {x : Ray} (hij : i < j)
    (hi : Interior i x) (hj : Interior j x) : False := by
  have hn := sector_lower (i := i) (x := x) ⟨hi.1.le, hi.2.le⟩
  rcases eq_or_lt_of_le (show i.succ ≤ j.castSucc from hij) with he | he
  · exact (show (0 : ℝ) < 0 from hi.2.trans (by rw [he]; exact hj.1)).false
  have hm := ray_order i.succ j.castSucc he (Or.inl (Fin.succ_ne_zero _))
  have hx := mul_nonneg_of_nonpos_of_nonpos hm.le hn
  rw [← cross_identity] at hx
  have hs : rays j.castSucc 1 < 0 := by
    have hp := ray_order 0 j.castSucc (show 0 < j.val from Nat.zero_lt_of_lt hij)
      (by fin_cases j <;> decide)
    simpa [cross, ray_boundary.1] using hp
  have h₁ := mul_neg_of_neg_of_pos hs hi.2
  have h₂ := mul_nonneg_of_nonpos_of_nonpos (ray_lower i.succ) hj.1.le
  exact (sub_neg.mpr (h₁.trans_le h₂)).not_ge hx

theorem vertex_link (x : Ray) :
    ((∃ i, Sector i x) ↔ x 1 ≤ 0) ∧ ∀ i j, Interior i x → Interior j x → i = j := by
  refine ⟨tile x, fun i j hi hj => ?_⟩
  rcases lt_trichotomy i j with he | he | he
  · exact (no_overlap he hi hj).elim
  · exact he
  · exact (no_overlap he hj hi).elim

end Polygon

end

end TruthMines.SevenMonodromy
