module
public import TruthMines.Results.WilsonAdjointEdge.Oscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A large family of cells on which a low energy field is appreciable. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


def trunc (t : ℝ) (g : Grid → ℝ) (z : Grid) := max (g z - t) 0

def lower (t : ℝ) (g : Grid → ℝ) (z : Grid) :=
  max (g z - (t + 4 * Real.sqrt (localSq g z))) 0

def halo (s : Finset Grid) :=
  s.biUnion fun y => (corners 0).image fun w => y - w

def active (s : Finset Grid) (g : Grid → ℝ) (t : ℝ) :=
  (halo s).filter fun z => ∃ y ∈ corners z, t < g y

theorem halo_card (s : Finset Grid) : (halo s).card ≤ 16 * s.card := by
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (g := fun _ => (corners 0).card) fun _ _ =>
    Finset.card_image_le).trans
  simp [corners_card, mul_comm]

variable {s : Finset Grid} {g : Grid → ℝ} {t δ Q : ℝ}

theorem active_iff (ht : 0 ≤ t) (hs : Outside s g) (z : Grid) :
    z ∈ active s g t ↔ ∃ y ∈ corners z, t < g y := by
  rw [active, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨y,hy,hy'⟩
  have hm : y ∈ s := by_contra fun h => (ht.trans_lt hy').ne' (hs _ h)
  exact Finset.mem_biUnion.mpr ⟨y,hm,Finset.mem_image.mpr
    ⟨y-z, corner_diff.mp hy, sub_sub_cancel _ _⟩⟩

theorem trunc_out (ht : 0 ≤ t) (hs : Outside s g) : Outside s (trunc t g) := by
  intro z hz
  rw [trunc, hs z hz, max_eq_right (sub_nonpos.mpr ht)]

theorem trunc_free (s : Finset Grid) (t : ℝ) (g : Grid → ℝ) :
    free s (trunc t g) ≤ free s g := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro z _
  apply sq_le_sq.mpr
  exact abs_max_sub_max_le_abs (g (z + step i) - t) (g z - t) (0:ℝ) |>.trans
    (by rw [sub_sub_sub_cancel_right])

theorem lower_aux {u v : ℝ} (hu : 0 ≤ u) (hd : 0 < δ) :
    δ * (1-δ) * u^2 - v^2 ≤ δ * max (u-v) 0 ^2 := by
  have h : u^2 - 2*u*v ≤ max (u-v) 0 ^2 := by
    rcases le_total (u-v) 0 with h|h
    · rw [max_eq_right h]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hu h]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg v]
  nlinarith [mul_le_mul_of_nonneg_left h hd.le, sq_nonneg (δ*u-v)]

theorem lower_point (hn : ∀ z, 0 ≤ g z) (hd : 0 < δ) (z : Grid) :
    δ * (1-δ) * g z^2 - (2*t^2 + 32 * localSq g z) ≤ δ * lower t g z^2 := by
  apply le_trans _ (lower_aux (v := t+4*Real.sqrt (localSq g z)) (hn z) hd)
  nlinarith [Real.sq_sqrt (localSq_nn g z), sq_nonneg (t-4*Real.sqrt (localSq g z))]

theorem lower_size (hn : ∀ z, 0 ≤ g z) (hs : Outside s g)
    (hg : sizeSq s g = 1) (he : free s g ≤ Q)
    (hd : 0 < δ) (hm : s.card * t^2 ≤ δ^2) :
    1 - 3*δ - 512*Q/δ ≤ sizeSq s (lower t g) := by
  have h := Finset.sum_le_sum (s := s) fun z _ => lower_point (t := t) hn hd z
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at h
  unfold sizeSq at hg ⊢
  rw [hg] at h
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add'] 
  have hs' := (localSq_le hs s).trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 16))
  field_simp
  nlinarith

theorem active_size (hn : ∀ z, 0 ≤ g z) (hs : Outside s g)
    (hg : sizeSq s g = 1) (he : free s g ≤ Q) (hq : 0 < Q)
    (hd : 0 < δ) (ht : 0 ≤ t) (hm : s.card * t^2 ≤ δ^2)
    (hp : 0 ≤ 1 - 3*δ - 512*Q/δ) :
    ballConstant * (1 - 3*δ - 512*Q/δ)^2 ≤ (active s g t).card * Q^2 := by
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (lower_size hn hs hg he hd hm) 2) ballConstant_pos.le).trans
  refine grid_bound (trunc_out ht hs) (fun _ => le_max_right _ _) (fun _ _ => le_max_right _ _)
    ?_ ?_ hq ((trunc_free s t g).trans he)
  · intro z _ y hy
    exact max_le_max (by linarith [(abs_le.mp (osc hy g)).1]) le_rfl
  · rintro z ⟨y,hy,h⟩
    exact (active_iff ht hs z).mpr ⟨y,hy,lt_of_not_ge fun h' =>
      h (max_eq_right (sub_nonpos.mpr h'))⟩

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
