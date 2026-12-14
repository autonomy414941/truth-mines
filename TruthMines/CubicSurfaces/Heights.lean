import TruthMines.CubicSurfaces.Algebraic

/-! # Heights of generators for the function field -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith IntermediateField
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} {ι : Type} {u : Ultrafilter ι} {w : ι → Batch F m K l n}

def scale (w : ι → Batch F m K l n) (i : ι) := Real.log (w i).size

lemma tendsto_scale (ht : Tendsto (fun i => (w i).size) u atTop) :
    Tendsto (scale w) u atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)

lemma int_height {z : ℤ} {X d : ℕ} (hX : 1 ≤ X) (hz : z.natAbs ≤ X^d) :
    height (z : ℚ) ≤ d * Real.log X := by
  rw [height_eq,Module.finrank_self,Nat.cast_one,div_one]
  by_cases hn : z = 0
  · rw [hn,Int.cast_zero,Height.logHeight₁_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hX))
  have : NeZero z.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  have he : Height.logHeight₁ (z : ℚ) = Height.logHeight₁ (z.natAbs : ℚ) := by
    rcases le_total 0 z with h|h
    · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
    · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,Height.logHeight₁_neg]
  rw [he,Rat.logHeight₁_natCast,← Real.log_pow,← Nat.cast_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hz)

lemma cheap (ht : Tendsto (fun i => (w i).size) u atTop) :
    ∀ a : generated (coordinates u w) (extension u w),
    ∃ C, ∀ᶠ i in u, height (a.val.rep i) ≤ C * scale w i := by
  let S : Subfield (Limit u) := Ultrafield.bddHeight (tendsto_scale ht)
  let T : IntermediateField ℚ (Limit u) := S.toIntermediateField (fun q => by simp)
  have he {d : ℕ} (z : ι → ℤ) (hz : ∀ i, (z i).natAbs ≤ (w i).size^d) :
      up u (fun i => (z i : ℚ)) ∈ S := by
    apply Ultrafield.mk_mem_bddHeight.mpr
    exact ⟨d,.of_forall fun i => int_height (le_trans (by decide) (w i).pos) (hz i)⟩
  have hh (j : Fin m) (k : Fin 4) :
      up u (fun i => frame ((w i).pts j) ℚ k) ∈ S := by
    have hg (b) := he (fun i => (w i).pts j b) (fun i => ((w i).chart j).small b)
    have h := S.mul_mem (hg k) (S.inv_mem (hg 3))
    rw [up,← Ultrafield.mk_inv,← map_mul] at h
    rw [Pi.mul_def] at h
    simpa only [frame,div_eq_mul_inv,up,Pi.inv_apply] using h
  have hi : generated (coordinates u w) (extension u w) ≤ T := by
    refine adjoin_le_iff.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨j,rfl⟩
      match j with
      | none =>
        exact he (d := 2*K+1) (fun i => slope (w i).size K)
          (fun i => by simp [slope])
      | some (j,k) =>
        fin_cases k
        · exact hh j 0
        · exact hh j 1
    · rintro _ ⟨j,rfl⟩
      exact hh j 2
  exact fun a => Ultrafield.mem_bddHeight.mp (show a.val ∈ S from hi a.property)

end CubicSurfaces
