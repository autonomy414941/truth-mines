module

public import TruthMines.Results.StanleyLimits.Dilate
public import TruthMines.Results.AnalyticSpread.Perturbation
import Mathlib.Analysis.Convex.Combination

/-!
# Lattice grids in dilates of an affinely independent simplex

Take a free integer weight below H at each vertex but one. The final
weight makes their sum equal to the scale. This gives exactly H^d
distinct lattice points on the dilated face.
-/

@[expose] public section

namespace TruthMines.Results.StanleyLimits

open Finset AnalyticSpread

variable {ι W : Type} [Fintype ι]

theorem grid_weights (i₀ : ι) (H : ℕ) :
    ∃ w : ({i : ι // i ≠ i₀} → Fin H) → ι → ℕ, Function.Injective w ∧
      ∀ a, ∑ i, w a i = Fintype.card ι * H := by
  classical
  let A := {i : ι // i ≠ i₀} → Fin H
  let v (a : A) (i : ι) := if h : i ≠ i₀ then (a ⟨i,h⟩).val else 0
  let m := Fintype.card ι * H
  let w (a : A) (i : ι) := v a i + if i = i₀ then m - ∑ j, v a j else 0
  refine ⟨w, ?_, ?_⟩
  · intro a b he
    funext i
    apply Fin.ext
    simpa [w, v, i.property] using congrFun he i.val
  intro a
  have hv : ∑ i, v a i ≤ m := by
    refine (sum_le_card_nsmul univ (v a) H ?_).trans (by simp [m])
    intro i _
    unfold v
    split
    · exact (Fin.isLt _).le
    exact Nat.zero_le _
  simpa [w, sum_add_distrib] using Nat.add_sub_of_le hv

def mix (g : ι → W → ℕ) (w : ι → ℕ) : W → ℕ := fun j => ∑ i, w i * g i j

theorem point_mix (g : ι → W → ℕ) (w : ι → ℕ) :
    point (mix g w) = ∑ i, (w i : ℝ) • point (g i) := by
  ext j
  simp [mix, point, sum_apply]

variable {g : ι → W → ℕ} {m : ℕ}

theorem mix_injective (hi : AffineIndependent ℝ (fun i => point (g i)))
    {u v : ι → ℕ} (hu : ∑ i, u i = m) (hv : ∑ i, v i = m)
    (he : mix g u = mix g v) : u = v := by
  have hw : ∑ i, (u i : ℝ) = ∑ i, (v i : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hu, hv]
  have hp := congrArg point he
  rw [point_mix, point_mix] at hp
  exact funext fun i => Nat.cast_inj (R := ℝ) |>.mp
    (hi.eq_of_sum_eq_sum hw hp i (mem_univ i))

theorem mix_minimal {G : Finset (W → ℕ)} {F : Set (W → ℝ)}
    (hf : CompactFace (newton G) F) (hg : ∀ i, point (g i) ∈ F)
    (hm : 0 < m) {w : ι → ℕ} (hw : ∑ i, w i = m) :
    Generator (lattice G m) (mix g w) := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply in_face hf hp
  rw [point_mix, smul_sum]
  simp_rw [smul_smul]
  apply hf.convex.sum_mem (fun i _ => mul_nonneg (inv_pos.mpr hp).le (Nat.cast_nonneg _))
    _ (fun i _ => hg i)
  rw [← mul_sum, ← Nat.cast_sum, hw, inv_mul_cancel₀ hp.ne']

theorem mix_bound [Fintype W] {G : Finset (W → ℕ)} {F : Set (W → ℝ)}
    (hf : CompactFace (newton G) F) (hg : ∀ i, point (g i) ∈ F)
    {w : ι → ℕ} (hw : ∑ i, w i = m) (j : W) : mix g w j ≤ m * cap G := by
  rw [← hw, sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (Nat.cast_le (α := ℝ) |>.mp ((hull_box G (hull_of_face hf (hg i))).2 j))

end TruthMines.Results.StanleyLimits
