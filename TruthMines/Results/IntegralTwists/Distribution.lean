module

public import TruthMines.Results.IntegralTwists.Endpoints
public import TruthMines.Results.UniformSquarefree.Costs

/-!
# Total discrepancy of the exact extraction counts

The inclusion-exclusion sums for distinct y can involve the same
modulus m^k. However y must divide m and for a fixed y the index is
unique. The resulting divisor loss fits in the weight of the envelope.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

variable {F : ℤ[X]} {k : ℕ}

private lemma charge_modulus {σ D : ℝ} (hd : ∀ m : ℕ, 0 < m →
      (#m.divisors : ℝ) ≤ D * (m : ℝ)^σ)
    {Y : Finset ℕ} (hy : ∀ y ∈ Y, 0 < y)
    (S : Finset (Finset Nat.Primes)) {E : ℕ → ℝ} (he : ∀ m, 0 ≤ E m)
    {N : ℕ → ℕ} (hu : ∀ m : ℕ, 0 < m → ∀ y ∈ Y,
      (m : ℝ)^σ * discrepancy F k (N y) m ≤ E m) :
    ∑ y ∈ Y, ∑ s ∈ S, discrepancy F k (N y) (y * modulus s) ≤
      D * ∑ m ∈ Y.biUnion (fun y => S.image (fun s => y * modulus s)), E m := by
  let L := Y.biUnion (fun y => S.image (fun s => y * modulus s))
  calc
    _ ≤ ∑ y ∈ Y, ∑ m ∈ L, if y ∈ m.divisors then discrepancy F k (N y) m else 0 := by
      apply sum_le_sum
      intro y h
      rw [← sum_filter, ← sum_image (f := fun m => discrepancy F k (N y) m)
        (index_injective (hy y h)).injOn]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
      intro m hm
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,h,mem_image_of_mem _ hs⟩, Nat.mem_divisors.mpr
        ⟨dvd_mul_right .., (Nat.mul_pos (hy y h) (modulus_pos s)).ne'⟩⟩
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro m hm
      have hp : 0 < m := by
        obtain ⟨y,h,hm⟩ := mem_biUnion.mp hm
        obtain ⟨s,_,rfl⟩ := mem_image.mp hm
        exact Nat.mul_pos (hy y h) (modulus_pos s)
      rw [← sum_filter]
      have hpos : 0 < (m : ℝ)^σ := by positivity
      have hcard : (#(Y.filter (· ∈ m.divisors)) : ℝ) ≤ D * (m : ℝ)^σ := by
        apply le_trans _ (hd m hp)
        exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
      apply le_of_mul_le_mul_left _ hpos
      rw [mul_sum]
      apply (sum_le_sum (fun y h => hu m hp y (mem_filter.mp h).1)).trans
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ D]
      exact mul_le_mul_of_nonneg_right hcard (he m)

/-- The endpoints can vary with the extracted power. -/
theorem extraction_error (hn : F ≠ 0) (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ) (hk : 2 ≤ k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ Y : Finset ℕ, (∀ y ∈ Y, 0 < y) →
      ∀ N : ℕ → ℕ, (∀ y ∈ Y, N y ≤ M) →
      ∑ y ∈ Y, |(extracted F k (N y) y : ℝ) - N y * mass F k y| ≤
        C * (M : ℝ)^(1/(k : ℝ)+ε) := by
  obtain ⟨σ,C,hs,hc,henv⟩ := envelope hn hw hk he
  obtain ⟨D,hd,hdiv⟩ := UniformSquarefree.divisor_cost hs
  have hf : Summable (frequency F k) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact summable_frequency hn hw (by omega)
  refine ⟨D*C,by positivity,?_⟩
  intro M hm Y hy N hN
  obtain ⟨E,hE,hp,hb⟩ := henv M hm
  let f (y : ℕ) (s : Finset Nat.Primes) :=
    (-1 : ℝ)^#s * (actual F k (N y) (y * modulus s) - N y * frequency F k (y * modulus s))
  have hlim (y : ℕ) (h : y ∈ Y) : Tendsto (fun S : Finset (Finset Nat.Primes) =>
      |∑ s ∈ S, f y s|) atTop (𝓝 |(extracted F k (N y) y : ℝ) - N y * mass F k y|) := by
    have hh : HasSum (f y) ((extracted F k (N y) y : ℝ) - N y * mass F k y) := by
      simpa only [f, mul_sub, mul_left_comm (N y : ℝ)] using
        (sieve_actual F (by omega : k ≠ 0) (hy y h) (N y)).sub
          ((sieve_mass hf (hy y h)).mul_left (N y : ℝ))
    exact Tendsto.abs hh
  apply le_of_tendsto (tendsto_finsetSum Y hlim)
  apply Eventually.of_forall
  intro S
  refine (sum_le_sum (fun y _ => abs_sum_le_sum_abs (f y) S)).trans ?_
  simp only [f, abs_mul, abs_neg_one_pow, one_mul]
  rw [mul_assoc]
  exact (charge_modulus hdiv hy S hE (fun m h y h' => hp m h (N y) (hN y h'))).trans
    (mul_le_mul_of_nonneg_left (hb _) hd.le)

end IntegralTwists
