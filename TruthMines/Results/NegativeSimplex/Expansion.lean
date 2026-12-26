module

public import TruthMines.Results.NegativeSimplex.Powers
public import TruthMines.Results.NegativeSimplex.Moments

/-!
# Second order noise bounds in arbitrary dimension
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

open Finset
variable {κ : Type*} [Fintype κ]

private def combo (s : Finset E) (a : E → ℝ) : Space E :=
  ∑ x ∈ s, a x • coherent x

private theorem combo_norm (s : Finset E) (a : E → ℝ) :
    ‖combo s a‖^2 = expForm s a 1 := by
  rw [← real_inner_self_eq_norm_sq, combo, sum_inner]
  refine sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right,
    dot_eq _ _ (coherent_ae x) (coherent_ae y), wick_product, one_mul, mul_assoc]

private theorem combo_pair {r : ℝ} (hr : r^2 ≤ 1) (s : Finset E) (a : E → ℝ) :
    ⟪left (combo s a),right hr (combo s a)⟫ = expForm s a r := by
  rw [combo, map_sum, map_sum, sum_inner]
  refine sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
    cross_eq hr _ _ (coherent_ae x) (coherent_ae y), wick_cross hr, mul_assoc]

def truncation (t : ℝ) (b : OrthonormalBasis κ ℝ E) (f : Space E) : ℝ :=
  ⟪f,zeroTest⟫^2 - t * ∑ i, ⟪f,firstTest (b i)⟫^2 +
    t^2/2 * ∑ i, ∑ j, ⟪f,secondTest (b i) (b j)⟫^2

private theorem combo_terms (t : ℝ) (b : OrthonormalBasis κ ℝ E)
    (s : Finset E) (a : E → ℝ) :
    truncation t b (combo s a) = powerForm s a 0 - t * powerForm s a 1 +
      t^2/2 * powerForm s a 2 := by
  simp only [truncation, combo, sum_inner, real_inner_smul_left, wick_zero, wick_first,
    wick_second, mul_one, power_succ b _ _ 1, power_succ b _ _ 0, power_zero, mul_assoc]

theorem term_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : (-t)^2 ≤ 1)
    (b : OrthonormalBasis κ ℝ E) (f : Space E) :
    let δ := ⟪left f,right hr f⟫ - truncation t b f;
    δ ≤ t^4 * ‖f‖^2 := by
  let d (g : Space E) := ⟪left g,right hr g⟫ - truncation t b g
  let S := {g : Space E | d g ≤ t^4*‖g‖^2}
  have hc : Continuous d := by unfold d truncation; fun_prop
  have hs : IsClosed S := isClosed_le hc (by fun_prop)
  have sub : (Submodule.span ℝ (Set.range (coherent (E := E))) : Set (Space E)) ⊆ S := by
    intro g hg
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
    let a : E → ℝ := c
    let s := c.support
    change d (combo s a) ≤ t^4 * ‖combo s a‖^2
    unfold d
    rw [combo_norm, combo_pair, combo_terms]
    exact exp_form_bound s a ht ht'
  apply closure_minimal sub hs
  change f ∈ (Submodule.span ℝ (Set.range (coherent (E := E)))).topologicalClosure
  rw [wick_dense]
  exact Submodule.mem_top

/-- A one-sided form of Gaussian maximal correlation. -/
theorem maximal {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : (-t)^2 ≤ 1)
    (f : Space E) :
    ⟪left f,right hr f⟫ ≤ ⟪f,zeroTest⟫^2 + t * ‖f‖^2 := by
  let S := {g : Space E | ⟪left g,right hr g⟫ ≤ ⟪g,zeroTest⟫^2 + t * ‖g‖^2}
  have hs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have sub : (Submodule.span ℝ (Set.range (coherent (E := E))) : Set (Space E)) ⊆ S := by
    intro g hg
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
    let a : E → ℝ := c
    let s := c.support
    change ⟪left (combo s a),right hr (combo s a)⟫ ≤
      ⟪combo s a,zeroTest⟫^2 + t * ‖combo s a‖^2
    rw [combo_norm, combo_pair, combo, sum_inner]
    simp only [real_inner_smul_left, wick_zero, mul_one, ← power_zero]
    have h := (hasSum_nat_add_iff' 1).mpr (exp_form_series s a (-t))
    have hv := (hasSum_nat_add_iff' 1).mpr (exp_form_series s a 1)
    have htail (n : ℕ) : (-t)^(n+1) ≤ t := by
      apply (le_abs_self _).trans
      rw [abs_pow, abs_neg, abs_of_nonneg ht]
      exact pow_le_of_le_one ht ht' (by omega)
    have hhi := hasSum_le (fun n => by
      simp only [one_pow, one_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (htail n) (power_nonneg ..)) (by positivity))
        h (hv.mul_left t)
    simp only [sum_range_one, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at hhi
    nlinarith [power_nonneg s a 0]
  apply closure_minimal sub hs
  change f ∈ (Submodule.span ℝ (Set.range (coherent (E := E)))).topologicalClosure
  rw [wick_dense]
  exact Submodule.mem_top
