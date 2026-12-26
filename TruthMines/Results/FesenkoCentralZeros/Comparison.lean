module

public import TruthMines.Results.FesenkoCentralZeros.Orders

/-!
# Exclusion of the unit-corrected boundary pole under equality of ranks
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

private theorem analytic_lower {G : ℂ → ℂ} {n : ℕ} (ha : AnalyticAt ℂ G 1)
    (ho : ↑n ≤ analyticOrderAt G 1) :
    ((n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt G 1 := by
  rw [ha.meromorphicOrderAt_eq]
  generalize analyticOrderAt G 1 = k at ho ⊢
  rcases eq_or_ne k ⊤ with h|h
  · simp [h]
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp h
  rw [ENat.map_natCast, WithTop.coe_le_coe]
  exact_mod_cast ENat.natCast_le_natCast.mp ho

theorem pole_gap {K : Type} [Field K] [NumberField K] {h J l m : ℕ}
    {A c : ℝ} {q : Fin J → ℕ} {F : ℂ → ℂ}
    (ha : MeromorphicAt (horizontal K h * unitCorrected K c A q F) 1)
    (ho : meromorphicOrderAt (horizontal K h * unitCorrected K c A q F) 1 =
      ↑((l : ℤ) - ((2*(J+m+1) : ℕ) : ℤ)))
    (hl : 0 < l) (hr : m + 1 = h) (hu : NumberField.Units.rank K < h + J)
    {U T : ℂ → ℂ} (hu' : AnalyticAt ℂ U 1) (ht : AnalyticAt ℂ T 1) :
    ↑(2 * (NumberField.Units.rank K : ℤ) - 2 * ((h : ℤ) + J)) <
      meromorphicOrderAt (U * (horizontal K h * vertical K c A q F) - T) 1 := by
  let S := fun s : ℂ ↦ meromorphicZeta (poleCleared K) (s-1)
  have hs : AnalyticAt ℂ S 1 := shifted_analytic K
  have hs' : ↑(2*NumberField.Units.rank K) ≤ analyticOrderAt (S^2) 1 := by
    rw [analyticOrderAt_pow hs, two_smul, two_mul, Nat.cast_add]
    exact add_le_add (shifted_order K) (shifted_order K)
  have he : horizontal K h * vertical K c A q F =
      (horizontal K h * unitCorrected K c A q F) * S^2 := by
    ext1 s
    simp only [Pi.mul_apply, Pi.pow_apply, S, vertical, mul_assoc]
  rw [he, sub_eq_add_neg]
  have hmer := (hs.pow 2).meromorphicAt
  refine lt_of_lt_of_le (lt_min ?_ ?_) (meromorphicOrderAt_add
    (hu'.meromorphicAt.mul (ha.mul hmer)) ht.neg.meromorphicAt)
  · rw [meromorphicOrderAt_mul hu'.meromorphicAt (ha.mul hmer),
      meromorphicOrderAt_mul ha hmer, ho]
    refine lt_of_lt_of_le ?_ (add_le_add hu'.meromorphicOrderAt_nonneg
      (add_le_add le_rfl (analytic_lower (hs.pow 2) hs')))
    rw [zero_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
    omega
  · exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : 2 * (NumberField.Units.rank K : ℤ)
      - 2 * ((h : ℤ) + J) < 0)) (by simpa using ht.neg.meromorphicOrderAt_nonneg)

end TruthMines.Results.FesenkoCentralZeros
