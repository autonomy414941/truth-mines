module
import TruthMines.Results.MorreyFlatRowSupport.FirstRowTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Inheritance of the real rank-one segment inequalities and genuine partial
homogeneity by the first-row tangent. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace TruthMines.Results.MorreyFlatRowSupport
variable {P K : Set Row} {h : Row → Row → ℝ}

private theorem eventually_in_row (hP : IsOpen P) (h₀ : (0:Row) ∈ P) (p : Row) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t • p ∈ P := by
  have hc : Continuous fun t : ℝ => t • p := continuous_id.smul continuous_const
  exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (hP.mem_nhds (by simpa using h₀))

theorem firstTangent_homogeneous (hP : IsOpen P) (hcP : Convex ℝ P) (h₀ : (0 : Row) ∈ P)
    (H : RowConvex P K h) (flat : ∀ q ∈ K, h 0 q = 0) (p : Row) {q : Row}
    (hq : q ∈ K) {a : ℝ} (ha : 0 < a) :
    firstTangent h (a • p) q = a * firstTangent h p q := by
  have ht : Tendsto (fun t : ℝ => t*a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using ((continuous_id.mul continuous_const).continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos ht ha
  have hs := ((firstTangent_limit hP hcP h₀ H flat p hq).comp ht).const_mul a
  apply tendsto_nhds_unique (firstTangent_limit hP hcP h₀ H flat (a • p) hq)
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change a * (h ((t*a) • p) q / (t*a)) = h (t • (a • p)) q / t
  rw [mul_smul]
  field_simp

theorem firstTangent_rankOneConvex (hP : IsOpen P) (hcP : Convex ℝ P) (h₀ : (0:Row) ∈ P)
    (hcK : Convex ℝ K) (H : RowConvex P K h) (flat : ∀ q ∈ K, h 0 q = 0) :
    RowConvex univ K (firstTangent h) := by
  intro p _ u _ q hq v hv hdet a b ha hb hab
  have hqv := hcK hq hv ha hb hab
  apply le_of_tendsto_of_tendsto (firstTangent_limit hP hcP h₀ H flat _ hqv)
    (((firstTangent_limit hP hcP h₀ H flat p hq).const_mul a).add
      ((firstTangent_limit hP hcP h₀ H flat u hv).const_mul b))
  filter_upwards [self_mem_nhdsWithin, eventually_in_row hP h₀ p, eventually_in_row hP h₀ u]
    with t ht htp htu
  have hdt : (rows (t • p - t • u) (q-v)).det = 0 := by
    rw [← smul_sub, det_rows] 
    rw [det_rows] at hdet
    change (t * _) * _ - (t * _) * _ = 0
    linear_combination t * hdet
  have Ht := H _ htp _ htu _ hq _ hv hdt a b ha hb hab
  have hre : a • (t • p) + b • (t • u) = t • (a • p + b • u) := by module
  rw [hre] at Ht
  simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right Ht (le_of_lt ht)

@[simp] theorem firstTangent_zero (flat : ∀ q ∈ K, h 0 q = 0) {q : Row} (hq : q ∈ K) :
    firstTangent h 0 q = 0 := by
  simp [firstTangent, ray, flat q hq]

end TruthMines.Results.MorreyFlatRowSupport
end
