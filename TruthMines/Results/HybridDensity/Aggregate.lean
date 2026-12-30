module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.HybridDensity.Pairs
public import TruthMines.Results.HybridDensity.MovingGram

/-!
# A simultaneous estimate for the nonconstant part of the detector
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (poly)

open HybridDensity Complex Finset

variable {d k : ℕ} {F : Family d} {A a D : ℝ}

def aggregate (S : Finset Mark) (N : ℕ) (w : ℕ → ℝ) (c : ℕ → ℂ) : ℂ :=
  ∑ p ∈ S, poly (twist p.1 (tail c)) N w p.2.1

private theorem aggregate_linear (S : Finset Mark) (N : ℕ) (w : ℕ → ℝ) :
    ∃ y : ℕ → ℂ, ∀ c : ℕ → ℂ,
      aggregate S N w c = ∑ n ∈ Icc 1 N, c n * y n := by
  let y (n : ℕ) := ∑ p ∈ S,
    if n = 1 then (0:ℂ) else p.1.χ n * (n:ℂ)^(-p.2.1) * (w n : ℂ)
  refine ⟨y,fun c => ?_⟩
  unfold aggregate poly
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  unfold y
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : n = 1 <;> simp [twist,tail,h]
  ring

private theorem aggregate_transfer (ha : 0 < a) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Family d) (L : ℝ), 0 < L →
      ∀ (S : Finset Mark) (N : ℕ) (w : ℕ → ℝ) (W : ℝ), 0 ≤ W →
      (∀ t : ℝ, ‖aggregate S N w (shifted F (t/L))‖^2 ≤ (1 + |t|)^m * W) →
      ‖aggregate S N w (coeff F ha L)‖^2 ≤ C * W := by
  obtain ⟨C,hC,hc⟩ := transfer (d := d) ha m
  refine ⟨C,hC,fun F L hL S N w W hW hf => ?_⟩
  obtain ⟨y,hy⟩ := aggregate_linear S N w
  rw [hy]
  simp_rw [hy] at hf
  exact hc F L hL _ y W hW hf

theorem aggregate_bound (hf : F.Admissible) (hF : PrimeBound F A) (hA : 1 ≤ A)
    (ha : 0 < a) (ha' : a ≤ 1) (haD : a ≤ D) (hk : 6 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Finset Mark) (T σ : ℝ), Sample F S T σ →
      16 ≤ Real.log T → 31/32 ≤ σ → ∀ M : ℝ, 0 ≤ M →
      (∀ j ∈ S, spacing S T j ≤ M) →
      ‖aggregate S (length a D T) (test k a D T) (coeff F ha (Real.log T))‖^2 ≤
        C * (S.card * (S.card * T^(-(a/32)) + T^(2*(D+a)*(1-σ)) * M)) := by
  obtain ⟨E,m,hE,he⟩ := energy_polynomial hf hF hA (B := D+a+1) (by linarith)
  obtain ⟨C,hC,hc⟩ := pair_bound F ha ha' haD hk
  obtain ⟨Z,hZ,hz⟩ := aggregate_transfer (d := d) ha (m+1)
  have hc' : 0 < C := by linarith
  have he' : 0 < E := by linarith
  refine ⟨Z * (E*C),one_le_mul_of_one_le_of_one_le hZ
    (one_le_mul_of_one_le_of_one_le hE hC), fun S T σ h hL hσ M hM hm => ?_⟩
  have hT := h.height
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := by linarith
  rw [mul_assoc Z]
  refine hz F _ hl _ _ _ _ (by positivity) (fun t => ?_)
  obtain ⟨hu,hh,hv,hs⟩ := shift_parameters hl t
  have hnon : 0 ≤ 1/Real.log T := by positivity
  have hgram := moving_gram S Prod.fst (fun p => p.2.1) F hh hnon (t / Real.log T)
    (length a D T) (test_bounds k ha haD hT)
  have hi := he _ _ _ _ hu hl hh hv hs _ (log_length_le ha haD hT)
  have hj := hc _ _ _ h hL hσ M _ hu hm
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hgram.trans ((mul_le_mul hi hj (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      (by positivity)).trans ?_))
  calc
    _ ≤ E * (1+|t|)^m * (S.card * (C * ((1+|t|) * (S.card * T^(-(a/32))) +
        (1+|t|) * T^(2*(D+a)*(1-σ)) * M))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hc'.le
      exact add_le_add (le_mul_of_one_le_left (by positivity) hu) le_rfl
    _ = _ := by rw [pow_succ]; ring

end TruthMines.Results.HybridDensity.LogFree
