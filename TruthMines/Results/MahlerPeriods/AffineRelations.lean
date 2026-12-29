module

public import TruthMines.Results.MahlerPeriods.DigitRelations

/-!
# The constant in an affine relation

A weighted sum of the expansions is a given period exactly when its
digit sums eventually vanish and the remaining finite prefix evaluates
to that period. The forward implication uses the differential criterion.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter Finset KaehlerDifferential

local notation "P" => Curves.periodField
variable {I : Type} {q b : ℕ}

private theorem digit_summable (hq : 1 < q) (hb : 1 < b)
    {u : ℕ → P} (hu : (Set.range u).Finite) :
    Summable (fun n => (u n : ℂ) * (b : ℂ)⁻¹ ^ (q ^ n)) := by
  obtain ⟨B, hB⟩ := (hu.image (fun z : P => ‖(z : ℂ)‖)).bddAbove
  refine Summable.of_norm_bounded
    ((Gaps.summable_powers hq (Gaps.norm_inv_lt_one hb)).norm.mul_left B) ?_
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB ⟨u n, Set.mem_range_self _, rfl⟩) (norm_nonneg _)

private theorem digit_prefix (hq : 1 < q) (hb : 1 < b)
    (u : I → ℕ → P) (hu : ∀ i, (Set.range (u i)).Finite)
    (s : Finset I) (c : I → P) {N : ℕ} (h : ∀ n ≥ N, ∑ i ∈ s, c i * u i n = 0) :
    ∑ i ∈ s, c i • digitSum q b (u i) =
      algebraMap P ℂ (∑ n ∈ range N, (∑ i ∈ s, c i * u i n) * (b : P)⁻¹ ^ (q ^ n)) := by
  let f (i : I) (n : ℕ) := (c i : ℂ) * ((u i n : ℂ) * (b : ℂ)⁻¹ ^ (q ^ n))
  have hs (i : I) : Summable (f i) := (digit_summable hq hb (hu i)).mul_left _
  have he (n : ℕ) : ∑ i ∈ s, f i n =
      algebraMap P ℂ ((∑ i ∈ s, c i * u i n) * (b : P)⁻¹ ^ (q ^ n)) := by
    simp only [map_mul, map_sum, map_pow, map_inv₀, map_natCast, sum_mul, mul_assoc]
    rfl
  calc
    _ = ∑' n, ∑ i ∈ s, f i n := by
      rw [Summable.tsum_finsetSum fun i _ => hs i]
      apply sum_congr rfl
      intro i _
      exact ((digit_summable hq hb (hu i)).tsum_mul_left (c i : ℂ)).symm
    _ = _ := by
      rw [tsum_eq_sum (s := range N), map_sum]
      · exact sum_congr rfl fun n _ => he n
      · intro n hn
        rw [he, h n (not_lt.mp (mt mem_range.mpr hn)), zero_mul, map_zero]

theorem digitSum_affine_iff (hq : 1 < q) (hb : 1 < b)
    (u : I → ℕ → P) (hu : ∀ i, (Set.range (u i)).Finite)
    (s : Finset I) (c : I → P) (a : P) :
    ∑ i ∈ s, c i • digitSum q b (u i) = algebraMap P ℂ a ↔
      ∃ N : ℕ, (∀ n ≥ N, ∑ i ∈ s, c i * u i n = 0) ∧
        ∑ n ∈ range N, (∑ i ∈ s, c i * u i n) * (b : P)⁻¹ ^ (q ^ n) = a := by
  constructor
  · intro h
    have hd := congrArg (D P ℂ) h
    rw [map_sum, Derivation.map_algebraMap] at hd
    simp only [Derivation.map_smul] at hd
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((digitSum_relations hq hb u hu s (fun i => (c i : ℂ))).mp hd)
    have hz (n) (hn : N ≤ n) : ∑ i ∈ s, c i * u i n = 0 := by
      apply (algebraMap P ℂ).injective
      rw [map_sum, map_zero]
      simp only [map_mul]
      exact hN n hn
    exact ⟨N, hz, (algebraMap P ℂ).injective ((digit_prefix hq hb u hu s c hz).symm.trans h)⟩
  · rintro ⟨N, hN, rfl⟩
    exact digit_prefix hq hb u hu s c hN

end TruthMines.MahlerPeriods
