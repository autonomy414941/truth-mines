import TruthMines.PolynomialPowerFree.Growth

/-!
# Large repeated parts of polynomial values

If Y is a threshold for |F(n)| / rad(F(n)), then the projected triples
have radical at most a constant times N/Y times their height. Uniformity
of the count all the way down to arbitrarily small positive ratios is
essential here.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.AbcCounting

noncomputable section

namespace PolynomialPowerFree

variable {F : ℤ[X]}

def weight (F : ℤ[X]) (n : ℕ) : ℝ := excess (value F n)

lemma weight_nonneg (F : ℤ[X]) (n : ℕ) : 0 ≤ weight F n := by unfold weight; positivity

theorem Pullback.bounds (f : Pullback F) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      Solution (f.raw n) ∧ (peak (f.triple n) : ℝ) ≤ K * (n : ℝ)^f.P.natDegree ∧
        (productRad (f.triple n) : ℝ) * weight F n ≤ K * n * peak (f.triple n) := by
  obtain ⟨A,B,hA,hB,hu⟩ := f.growth
  let d : ℝ := f.D.natAbs
  let b : ℝ := f.B.natAbs
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨max (A+d) (d*b*B*d), le_max_of_le_left (by linarith), ?_⟩
  filter_upwards [hu, eventually_ge_atTop 1] with n hn hn'
  obtain ⟨ht,hp,hq⟩ := hn
  have hs := f.solution ht
  obtain ⟨hl,hh⟩ := f.heights hs
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  refine ⟨hs, ?_, ?_⟩
  · have hh' : (peak (f.triple n) : ℝ) ≤ value f.P n + d := by unfold d; exact_mod_cast hh
    calc
      _ ≤ _ := hh'
      _ ≤ A * (n : ℝ)^f.P.natDegree + d * (n : ℝ)^f.P.natDegree :=
        add_le_add hp (le_mul_of_one_le_right hd (one_le_pow₀ hn1))
      _ ≤ _ := by rw [← add_mul]; gcongr; exact le_max_left ..
  · have hl' : (value f.P n : ℝ) ≤ d * peak (f.triple n) := by unfold d; exact_mod_cast hl
    have hg : (productRad (f.triple n) : ℝ) * weight F n ≤ d*b*value f.T n := by
      unfold weight d b
      exact_mod_cast f.radical_gain ht
    calc
      _ ≤ _ := hg
      _ ≤ d*b * (B * (n * (d * peak (f.triple n)))) := by
        have hB' : 0 < B := by linarith
        apply mul_le_mul_of_nonneg_left (hq.trans _) (by positivity)
        gcongr
      _ = d*b*B*d * n * peak (f.triple n) := by ring
      _ ≤ _ := by gcongr; exact le_max_right ..

/-- A weak first moment uniform over all positive real thresholds. -/
def LargeValues (F : ℤ[X]) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (Y : ℝ), 0 < Y →
    ∀ s ⊆ range N, (∀ n ∈ s, Y ≤ weight F n) →
      (#s : ℝ) * Y ≤ C * (N : ℝ) ^ (1 + ε)

private lemma high_values (f : Pullback F) {ε : ℝ}
    (hu : SignedBound (ε / f.P.natDegree)) :
    ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (Y : ℝ), 0 < Y →
      ∀ s ⊆ range N, (∀ n ∈ s, M ≤ n ∧ Y ≤ weight F n) →
        (#s : ℝ) * Y ≤ C * (N : ℝ) ^ (1 + ε) := by
  obtain ⟨K,hK,h⟩ := f.bounds
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  obtain ⟨C,hC,hc⟩ := hu
  let d := f.P.natDegree
  let δ : ℝ := ε / d
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr f.positive
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨M, d*C*K^δ*K, by positivity, ?_⟩
  intro N hN Y hY s hs hy
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn := zero_lt_one.trans_le hN'
  have hu' := hc (K * (N : ℝ)^d) (K*N/Y)
    (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hN')) (by positivity) (s.image f.triple)
  have hc' : (#(s.image f.triple) : ℝ) ≤ C * (K * (N : ℝ)^d)^δ * (K*N/Y) := by
    apply hu'
    intro t ht
    obtain ⟨n,hns,rfl⟩ := mem_image.mp ht
    obtain ⟨hs',hh,hr⟩ := hM n (hy n hns).1
    have hnN : (n : ℝ) ≤ N := Nat.cast_le.mpr (mem_range.mp (hs hns)).le
    refine ⟨primitive_reduce hs', hh.trans ?_, ?_⟩
    · gcongr
    · rw [div_mul_eq_mul_div, le_div_iff₀ hY]
      exact (mul_le_mul_of_nonneg_left (hy n hns).2 (Nat.cast_nonneg _)).trans (hr.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnN hk.le) (Nat.cast_nonneg _)))
  have hs' : (#s : ℝ) ≤ d * (#(s.image f.triple) : ℝ) := by
    exact_mod_cast f.multiplicity s (fun n hn => (hM n (hy n hn).1).1)
  have heq : ((N : ℝ)^d)^δ = (N : ℝ)^ε := by
    rw [← rpow_natCast_mul hn.le, show (d : ℝ) * δ = ε from mul_div_cancel₀ _ hd.ne']
  calc
    _ ≤ d * (C * (K * (N : ℝ)^d)^δ * (K*N/Y)) * Y :=
      mul_le_mul_of_nonneg_right (hs'.trans (mul_le_mul_of_nonneg_left hc' hd.le)) hY.le
    _ = _ := by
      rw [mul_rpow hk.le (by positivity), heq, rpow_add hn, rpow_one]
      field_simp

theorem Simple.large_values (hF : Simple F) (hu : ∀ δ : ℝ, 0 < δ → SignedBound δ)
    {ε : ℝ} (he : 0 < ε) : LargeValues F ε := by
  obtain ⟨f⟩ := hF.cover
  obtain ⟨M,C,hC,h⟩ := high_values f (ε := ε) (hu _ (div_pos he (Nat.cast_pos.mpr f.positive)))
  let B := ∑ n ∈ range M, weight F n
  have hb : 0 ≤ B := sum_nonneg (fun _ _ => weight_nonneg ..)
  refine ⟨B+C, by positivity, ?_⟩
  intro N hN Y hY s hs hy
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hlarge := h N hN Y hY (s \ range M) (sdiff_subset.trans hs)
    (fun n hn => ⟨Nat.le_of_not_gt (fun h => (mem_sdiff.mp hn).2 (mem_range.mpr h)),
      hy n (mem_sdiff.mp hn).1⟩)
  have hsmall : (#(s ∩ range M) : ℝ) * Y ≤ B := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply (sum_le_sum (g := weight F) (fun i hi => hy i (mem_inter.mp hi).1)).trans
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => weight_nonneg ..)
  rw [← card_sdiff_add_card_inter s (range M), Nat.cast_add, add_mul, add_comm B,
    add_mul]
  exact add_le_add hlarge (hsmall.trans (le_mul_of_one_le_right hb (one_le_rpow hn (by linarith))))

end PolynomialPowerFree
