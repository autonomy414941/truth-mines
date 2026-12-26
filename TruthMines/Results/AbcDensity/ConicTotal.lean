module

public import TruthMines.Results.AbcDensity.ConicCount

/-!
# Summing over the squarefree coefficients

After discarding the restriction on the product, each of the three
divisor sums costs only the square of a harmonic sum.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {X : ℝ}

lemma divisor_average (hx : 1 ≤ X) :
    ∑ n ∈ Icc 1 ⌊X⌋₊, divisor_weight n ≤ (1+log X)^2 := by
  let L := Icc 1 ⌊X⌋₊
  let f (z : ℕ × ℕ) := reciprocal z.1 * reciprocal z.2
  have hd : (L : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro n _ m _ hne
    exact disjoint_left.mpr fun _ hn hm => hne
      ((Nat.mem_divisorsAntidiagonal.mp hn).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hm).1)
  have hs : L.biUnion Nat.divisorsAntidiagonal ⊆ L ×ˢ L := by
    intro z hz
    obtain ⟨n,hn,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hn₀,hn⟩ := mem_Icc.mp hn
    have hu (m : ℕ) (hm : m ∈ n.divisors) : m ∈ L := by
      have hh := (Nat.mem_divisors.mp hm).1
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hh hn₀,(Nat.le_of_dvd hn₀ hh).trans hn⟩
    exact mem_product.mpr ⟨hu _ (Nat.fst_mem_divisors_of_mem_antidiagonal hz),
      hu _ (Nat.snd_mem_divisors_of_mem_antidiagonal hz)⟩
  calc
    _ ≤ ∑ z ∈ L.biUnion Nat.divisorsAntidiagonal, f z := by
      rw [sum_biUnion hd]
      apply sum_le_sum
      intro n hn
      have h : #n.divisors ≤ #n.divisorsAntidiagonal := by
        rw [← Nat.image_fst_divisorsAntidiagonal]
        exact card_image_le
      calc
        _ ≤ ∑ _ ∈ n.divisorsAntidiagonal, (n:ℝ)⁻¹ := by
          rw [sum_const,nsmul_eq_mul,divisor_weight,div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
        _ = _ := sum_congr rfl fun z hz => by
          unfold f reciprocal
          rw [← mul_inv,← Nat.cast_mul,(Nat.mem_divisorsAntidiagonal.mp hz).1]
    _ ≤ ∑ z ∈ L ×ˢ L, f z := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by
      unfold f reciprocal
      positivity)
    _ = (∑ n ∈ L, (n:ℝ)⁻¹)^2 := by simp only [sum_product,f,reciprocal,← mul_sum,← sum_mul,sq]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
      (harmonic_cutoff hx) _

theorem conic_total (hx : 1 ≤ X) (s : Finset RawTriple)
    (hs : ∀ i ∈ s, Admissible i ∧ (i.2.2:ℝ) ≤ X ∧ X < (volume (radicals (repeats i)):ℝ)) :
    (#s:ℝ) ≤ 10*X*(1+log X)^6 := by
  have hx₀ := zero_le_one.trans hx
  have hm : Set.MapsTo coeffs s (cube ⌊X⌋₊) :=
    fun i hi => coeffs_cube (hs i hi).1 (hs i hi).2.1
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  calc
    _ ≤ ∑ t ∈ cube ⌊X⌋₊, 10*X*prod3 divisor_weight t := by
      apply sum_le_sum
      intro t _
      apply coeff_count t hx₀
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨ha,hb,hc⟩ := hs i hi
      rw [← he]
      exact ⟨ha,hb,rfl,coeffs_small ha hb hc⟩
    _ ≤ _ := by
      rw [← mul_sum,prod3_sum,show (1+log X)^6 = ((1+log X)^2)^3 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ =>
        divisor_weight_nonneg _) (divisor_average hx) _) (by positivity)

end TruthMines.Results.AbcDensity
