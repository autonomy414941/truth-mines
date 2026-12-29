module

import TruthMines.Core.Analysis.PolynomialExponentialDecay
public import TruthMines.Results.CompositionVandermonde.Statement
import TruthMines.Results.CompositionVandermonde.Asymptotic

/-!
# Proofs for all-order Vandermonde bounds on the compositional channel
-/

noncomputable section

namespace TruthMines.Results.CompositionVandermonde

open Finset Function Real Filter
open scoped Classical Topology
open TruthMines.Core.InformationTheory.SubsetSum TruthMines.Results.Composition

/-- Multi-band Vandermonde rate upper bound for even-order `q`-ary B–MAC codes (`2s ≥ 4`). -/
public theorem even_compositional_vandermonde_rate : Claim.even_compositional_vandermonde_rate := by
  intro q s m r hq hs hm hr
  let R := compEvenBound q s m
  let K : ℝ := 2 * labels s * inverseChance q (s + m) +
    (inverseChance q (s + m) / inverseChance q m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hK : 0 < K := by
    have := labels_nonneg s
    have := inverseChance_pos hq (s + m)
    have := inverseChance_pos hq m
    dsimp [K]
    positivity
  apply eventually_atTop.1
  filter_upwards [TruthMines.Core.Analysis.eventually_pow_add_one_mul_exp_neg_le 0 (mul_pos hs0 (sub_pos.mpr hr))
    (inv_pos.mpr hK)] with n hn
  intro A _ f hf
  by_cases hsmall : (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * R)
  · exact hsmall.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg n)))
  have hMgt : exp ((n : ℝ) * R) < Fintype.card A := lt_of_not_ge hsmall
  have hMpos : (0 : ℝ) < Fintype.card A := (exp_pos _).trans hMgt
  simp only [pow_zero, one_mul] at hn
  rw [neg_mul, exp_neg] at hn
  have hK_le0 : K ≤ exp ((n : ℝ) * ((s : ℝ) * (r - R))) :=
    (inv_le_inv₀ (exp_pos _) hK).mp hn
  obtain ⟨a, b, hnab, hsplit1, hsplit2⟩ :=
    comp_vandermonde_split (q := q) (s := s) (m := m) (t := 2 * s) hq (by omega) hm (by omega) n
  have hR_eq : max (log (inverseChance q s) * log (inverseChance q m) /
        ((((2 * s : ℕ) : ℝ) - s) *
          (log (inverseChance q s) -
            (log (inverseChance q (s + m)) - log (inverseChance q m))) +
          (s : ℝ) * log (inverseChance q m)))
      ((log (inverseChance q (s + m)) - log (inverseChance q m)) / (s : ℝ)) = R := by
    dsimp [R, compEvenBound]
    congr 2
    push_cast
    ring
  rw [hR_eq] at hsplit1 hsplit2
  subst n
  let fp (x : A) (i : Fin a) : Fin q := f x (Fin.castAdd b i)
  let gp (x : A) (k : Fin b) : Fin q := f x (Fin.natAdd a k)
  have hblk : Blocks s (expand fp) (expand gp) := blocks hf
  have hlow := CQ_lower hq s m fp gp
  have hup := CQ_even_upper (m := m) hq (by omega : 1 ≤ s) hblk
  have hcomb := hlow.trans (mul_le_mul_of_nonneg_left hup
    (mul_nonneg (pow_nonneg (inverseChance_pos hq s).le a)
      (pow_nonneg (inverseChance_pos hq (s + m)).le b)))
  have hdiv : (Fintype.card A : ℝ) ^ (2 * s) ≤
      2 * labels s * (inverseChance q s ^ a * inverseChance q (s + m) ^ b) +
        (inverseChance q s ^ a * (inverseChance q (s + m) / inverseChance q m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s := by
    have hbm_pos : 0 < inverseChance q m ^ b := pow_pos (inverseChance_pos hq m) b
    apply le_of_mul_le_mul_right _ hbm_pos
    refine hcomb.trans_eq ?_
    rw [div_pow, mul_pow (2 * ((2 * s : ℕ) : ℝ) ^ 2) (Fintype.card A : ℝ) s]
    have hne : inverseChance q m ^ b ≠ 0 := hbm_pos.ne'
    field_simp [hne]
  have hexp2s : exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
      exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
    have hMs : exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤ (Fintype.card A : ℝ) ^ s := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hMgt.le s
    have h2 : exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) =
        exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
      rw [← exp_add]
      push_cast
      ring_nf
    rw [h2]
    exact mul_le_mul_of_nonneg_left hMs (exp_pos _).le
  have hMs_bound : (Fintype.card A : ℝ) ^ s ≤
      K * exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hMpos s)
    rw [← pow_add, ← two_mul]
    refine hdiv.trans ?_
    have ht1 : 2 * labels s * (inverseChance q s ^ a * inverseChance q (s + m) ^ b) ≤
        2 * labels s * inverseChance q (s + m) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      have := labels_nonneg s
      have := inverseChance_pos hq (s + m)
      calc
        2 * labels s * (inverseChance q s ^ a * inverseChance q (s + m) ^ b)
          ≤ 2 * labels s * (inverseChance q (s + m) *
              exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) :=
            mul_le_mul_of_nonneg_left hsplit1 (by positivity)
        _ = 2 * labels s * inverseChance q (s + m) *
              exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by ring
        _ ≤ 2 * labels s * inverseChance q (s + m) *
              (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hexp2s (by positivity)
        _ = _ := by ring
    have ht2 : (inverseChance q s ^ a * (inverseChance q (s + m) / inverseChance q m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s ≤
        (inverseChance q (s + m) / inverseChance q m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsplit2 (by positivity))
        (pow_nonneg hMpos.le s)).trans_eq ?_
      ring
    refine (add_le_add ht1 ht2).trans_eq ?_
    dsimp [K]
    ring
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine (hMs_bound.trans (mul_le_mul_of_nonneg_right hK_le0 (exp_pos _).le)).trans_eq ?_
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  ring

/-- Multi-band Vandermonde rate upper bound for odd-order `q`-ary B–MAC codes (`2s - 1 ≥ 3`). -/
public theorem odd_compositional_vandermonde_rate : Claim.odd_compositional_vandermonde_rate := by
  intro q s m r hq hs hm hr
  let R := compOddBound q s m
  let K : ℝ := 2 * labels s * inverseChance q (s + m) +
    (inverseChance q (s + m) / inverseChance q m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hK : 0 < K := by
    have := labels_nonneg s
    have := inverseChance_pos hq (s + m)
    have := inverseChance_pos hq m
    dsimp [K]
    positivity
  apply eventually_atTop.1
  filter_upwards [TruthMines.Core.Analysis.eventually_pow_add_one_mul_exp_neg_le 0 (mul_pos hs0 (sub_pos.mpr hr))
    (inv_pos.mpr hK)] with n hn
  intro A _ f hf
  by_cases hsmall : (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * R)
  · exact hsmall.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg n)))
  have hMgt : exp ((n : ℝ) * R) < Fintype.card A := lt_of_not_ge hsmall
  have hMpos : (0 : ℝ) < Fintype.card A := (exp_pos _).trans hMgt
  simp only [pow_zero, one_mul] at hn
  rw [neg_mul, exp_neg] at hn
  have hK_le0 : K ≤ exp ((n : ℝ) * ((s : ℝ) * (r - R))) :=
    (inv_le_inv₀ (exp_pos _) hK).mp hn
  obtain ⟨a, b, hnab, hsplit1, hsplit2⟩ :=
    comp_vandermonde_split (q := q) (s := s) (m := m) (t := 2 * s - 1) hq
      (by omega) hm (by omega) n
  have hR_eq : max (log (inverseChance q s) * log (inverseChance q m) /
        ((((2 * s - 1 : ℕ) : ℝ) - s) *
          (log (inverseChance q s) -
            (log (inverseChance q (s + m)) - log (inverseChance q m))) +
          (s : ℝ) * log (inverseChance q m)))
      ((log (inverseChance q (s + m)) - log (inverseChance q m)) / (s : ℝ)) = R := by
    dsimp [R, compOddBound]
    congr 2
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)]
    push_cast
    ring
  rw [hR_eq] at hsplit1 hsplit2
  subst n
  let fp (x : A) (i : Fin a) : Fin q := f x (Fin.castAdd b i)
  let gp (x : A) (k : Fin b) : Fin q := f x (Fin.natAdd a k)
  have hsh : Shared s (expand fp) (expand gp) := separates_odd_shared hf
  have hlow := CQ_lower hq s m fp gp
  have hup := CQ_odd_upper (m := m) hq (by omega : 1 ≤ s) hsh
  have hcomb := hlow.trans (mul_le_mul_of_nonneg_left hup
    (mul_nonneg (pow_nonneg (inverseChance_pos hq s).le a)
      (pow_nonneg (inverseChance_pos hq (s + m)).le b)))
  have hdiv : (Fintype.card A : ℝ) ^ (2 * s) ≤
      2 * labels s * (Fintype.card A : ℝ) *
          (inverseChance q s ^ a * inverseChance q (s + m) ^ b) +
        (inverseChance q s ^ a * (inverseChance q (s + m) / inverseChance q m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s := by
    have hbm_pos : 0 < inverseChance q m ^ b := pow_pos (inverseChance_pos hq m) b
    apply le_of_mul_le_mul_right _ hbm_pos
    refine hcomb.trans_eq ?_
    rw [div_pow, mul_pow (2 * ((2 * s : ℕ) : ℝ) ^ 2) (Fintype.card A : ℝ) s]
    have hne : inverseChance q m ^ b ≠ 0 := hbm_pos.ne'
    field_simp [hne]
  have hexp_odd : (Fintype.card A : ℝ) *
      exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
      exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
    have hMs1 : exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
        (Fintype.card A : ℝ) ^ (s - 1) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hMgt.le (s - 1)
    have h2 : exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) =
        exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
      rw [← exp_add, Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_sub (by omega : 1 ≤ s)]
      push_cast
      ring_nf
    rw [h2]
    calc
      (Fintype.card A : ℝ) * (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)))
        ≤ (Fintype.card A : ℝ) * (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
            (Fintype.card A : ℝ) ^ (s - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMs1 (exp_pos _).le) hMpos.le
      _ = exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
            ((Fintype.card A : ℝ) * (Fintype.card A : ℝ) ^ (s - 1)) := by ring
      _ = exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hMs_bound : (Fintype.card A : ℝ) ^ s ≤
      K * exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hMpos s)
    rw [← pow_add, ← two_mul]
    refine hdiv.trans ?_
    have ht1 : 2 * labels s * (Fintype.card A : ℝ) *
          (inverseChance q s ^ a * inverseChance q (s + m) ^ b) ≤
        2 * labels s * inverseChance q (s + m) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      have := labels_nonneg s
      have := inverseChance_pos hq (s + m)
      calc
        2 * labels s * (Fintype.card A : ℝ) *
            (inverseChance q s ^ a * inverseChance q (s + m) ^ b)
          ≤ 2 * labels s * (Fintype.card A : ℝ) *
              (inverseChance q (s + m) *
                exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) :=
            mul_le_mul_of_nonneg_left hsplit1 (by positivity)
        _ = 2 * labels s * inverseChance q (s + m) *
              ((Fintype.card A : ℝ) *
                exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) := by ring
        _ ≤ 2 * labels s * inverseChance q (s + m) *
              (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hexp_odd (by positivity)
        _ = _ := by ring
    have ht2 : (inverseChance q s ^ a * (inverseChance q (s + m) / inverseChance q m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s ≤
        (inverseChance q (s + m) / inverseChance q m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsplit2 (by positivity))
        (pow_nonneg hMpos.le s)).trans_eq ?_
      ring
    refine (add_le_add ht1 ht2).trans_eq ?_
    dsimp [K]
    ring
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine (hMs_bound.trans (mul_le_mul_of_nonneg_right hK_le0 (exp_pos _).le)).trans_eq ?_
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  ring


/-- Fixed-`q`, large-`h` asymptotic lower bound for D'yachkov, Polyanskii, Shchukin and
Vorobyev's multinomial Shannon-entropy benchmark `Composition.benchmark q h`. -/
public theorem benchmark_asymptotic_lower : Claim.benchmark_asymptotic_lower := by
  intro q hq ε hε
  have hq1 : 1 ≤ q := by omega
  obtain ⟨H0, hH0⟩ := eventually_atTop.mp
    (totalEntropy_asymptotic_lower hq1 (ε := ε / 2) (by positivity))
  refine ⟨max H0 1, fun h hh ↦ ?_⟩
  have hh1 : 1 ≤ h := le_of_max_le_right hh
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh1
  have htot := hH0 h (le_of_max_le_left hh)
  unfold totalEntropy at htot
  unfold benchmark
  rw [div_le_div_iff₀ (by positivity) hh_pos]
  nlinarith


/-- All-order rate upper bound for `h`-separable `q`-ary B–MAC codes (`q ≥ 2`, `h ≥ 3`). -/
public theorem compositional_vandermonde_rate : Claim.compositional_vandermonde_rate := by
  intro q h r hq hh hr
  unfold compVandermondeRate at hr
  split_ifs at hr with hpar
  · have hs2 : 2 ≤ h / 2 := by omega
    have heq : 2 * (h / 2) = h := by omega
    obtain ⟨N, hN⟩ := even_compositional_vandermonde_rate hq hs2
      (one_le_vandermondeBand (h / 2)) hr
    exact ⟨N, fun n hn A _ f hf ↦ hN n hn A f (by rwa [heq])⟩
  · have hs2 : 2 ≤ (h + 1) / 2 := by omega
    have heq : 2 * ((h + 1) / 2) - 1 = h := by omega
    obtain ⟨N, hN⟩ := odd_compositional_vandermonde_rate hq hs2
      (one_le_vandermondeBand ((h + 1) / 2)) hr
    exact ⟨N, fun n hn A _ f hf ↦ hN n hn A f (by rwa [heq])⟩


/-- Fixed-`q`, all-order (`h → ∞`, both even and odd) Local-CLT asymptotic for
`compVandermondeRate q h`, eliminating the `+(q - 1) / (2 h)` second-order additive constant
of D'yachkov, Polyanskii, Shchukin and Vorobyev's multinomial entropy benchmark
`Composition.benchmark q h` while matching its leading `(q - 1) ln h / (2 h)` term. -/
public theorem compVandermondeRate_asymptotic : Claim.compVandermondeRate_asymptotic := by
  intro q hq
  let L (k : ℕ) : ℝ :=
    (((q : ℝ) - 1) / 2) * log (4 * π * (k : ℝ) / (q : ℝ)) - log (q : ℝ) / 2
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S₁, hS₁⟩ := (Metric.tendsto_atTop.mp (vandermonde_delta_tendsto hq))
    (ε / 12) (by positivity)
  obtain ⟨S₂, hS₂⟩ := (Metric.tendsto_atTop.mp (log_inverseChance_asymptotic hq))
    (ε / 6) (by positivity)
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.mp (eventually_vandermonde_double_ge hq)
  obtain ⟨H_odd, hH_odd⟩ := exists_nat_gt (3 * ((q : ℝ) - 1) / ε)
  let S₀ : ℕ := max (max S₁ S₂) (max S₃ 2)
  refine ⟨max (max (2 * S₀) H_odd) 4, fun h hh ↦ ?_⟩
  have hh_2S : 2 * S₀ ≤ h := (le_max_left _ _).trans (le_of_max_le_left hh)
  have hh_odd : H_odd ≤ h := (le_max_right _ _).trans (le_of_max_le_left hh)
  have hh4 : 4 ≤ h := le_of_max_le_right hh
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  rw [Real.dist_eq, sub_zero]
  unfold compVandermondeRate
  split_ifs with hpar
  · let s : ℕ := h / 2
    have h2s : 2 * s = h := by omega
    have hsS : S₀ ≤ s := by omega
    have hs1 : S₁ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hsS
    have hs2_idx : S₂ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hsS
    have hs3 : S₃ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hsS
    have hs_ge2 : 2 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hsS
    have hexcess := compEvenBound_excess_le hq hs_ge2 (one_le_vandermondeBand s) (hS₃ s hs3)
    have hdel := hS₁ s hs1
    have hclt := hS₂ s hs2_idx
    rw [Real.dist_eq, sub_zero] at hdel hclt
    change |log (inverseChance q s) - L s| < ε / 6 at hclt
    have hhR : (h : ℝ) = 2 * (s : ℝ) := by exact_mod_cast h2s.symm
    have h4pi : 2 * π * (h : ℝ) / (q : ℝ) = 4 * π * (s : ℝ) / (q : ℝ) := by rw [hhR]; ring
    change |2 * (h : ℝ) * compEvenBound q s (vandermondeBand s) -
      (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ))| < ε
    have hsplit : 2 * (h : ℝ) * compEvenBound q s (vandermondeBand s) -
        (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ)) =
        (2 * (2 * (s : ℝ)) * compEvenBound q s (vandermondeBand s) -
          2 * log (inverseChance q s)) +
        2 * (log (inverseChance q s) - L s) := by
      dsimp [L]
      rw [h4pi, hhR]
      ring
    rw [hsplit]
    rw [abs_lt] at hdel hclt ⊢
    constructor <;> linarith [hexcess.1, hexcess.2]
  · let s : ℕ := (h + 1) / 2
    have h2s : 2 * s - 1 = h := by omega
    have hsS : S₀ ≤ s := by omega
    have hs1 : S₁ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hsS
    have hs2_idx : S₂ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hsS
    have hs3 : S₃ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hsS
    have hs_ge2 : 2 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hsS
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hexcess := compOddBound_excess_le hq hs_ge2 (one_le_vandermondeBand s) (hS₃ s hs3)
    have hdel := hS₁ s hs1
    have hclt := hS₂ s hs2_idx
    rw [Real.dist_eq, sub_zero] at hdel hclt
    change |log (inverseChance q s) - L s| < ε / 6 at hclt
    have hhR : (h : ℝ) = 2 * (s : ℝ) - 1 := by
      have : (h : ℝ) + 1 = 2 * (s : ℝ) := by exact_mod_cast (show h + 1 = 2 * s by omega)
      linarith
    have hshift_eq : 2 * L s - (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ)) =
        ((q : ℝ) - 1) * log ((2 * (s : ℝ)) / (h : ℝ)) := by
      have harg : 4 * π * (s : ℝ) / (q : ℝ) =
          (2 * π * (h : ℝ) / (q : ℝ)) * ((2 * (s : ℝ)) / (h : ℝ)) := by
        field_simp [hq_pos.ne', hh_pos.ne']
        ring
      dsimp [L]
      rw [harg, log_mul (by positivity) (by positivity)]
      ring
    have hshift_nonneg : 0 ≤ ((q : ℝ) - 1) * log ((2 * (s : ℝ)) / (h : ℝ)) :=
      mul_nonneg hq1_pos.le (log_nonneg ((one_le_div hh_pos).mpr (by linarith)))
    have hshift_lt : ((q : ℝ) - 1) * log ((2 * (s : ℝ)) / (h : ℝ)) < ε / 3 := by
      have hlog_le : log ((2 * (s : ℝ)) / (h : ℝ)) ≤ 1 / (h : ℝ) := by
        have hl := log_le_sub_one_of_pos (div_pos (mul_pos two_pos hs_pos) hh_pos)
        have hsub : (2 * (s : ℝ)) / (h : ℝ) - 1 = 1 / (h : ℝ) := by
          rw [div_sub_one hh_pos.ne']
          congr 1
          linarith
        rwa [hsub] at hl
      calc
        ((q : ℝ) - 1) * log ((2 * (s : ℝ)) / (h : ℝ))
          ≤ ((q : ℝ) - 1) * (1 / (h : ℝ)) := mul_le_mul_of_nonneg_left hlog_le hq1_pos.le
        _ = ((q : ℝ) - 1) / (h : ℝ) := mul_one_div _ _
        _ < ε / 3 := by
            rw [div_lt_div_iff₀ hh_pos (by norm_num : (0 : ℝ) < 3)]
            have hh_gt : 3 * ((q : ℝ) - 1) / ε < (h : ℝ) :=
              hH_odd.trans_le (by exact_mod_cast hh_odd)
            rw [div_lt_iff₀ hε] at hh_gt
            linarith
    change |2 * (h : ℝ) * compOddBound q s (vandermondeBand s) -
      (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ))| < ε
    have hsplit : 2 * (h : ℝ) * compOddBound q s (vandermondeBand s) -
        (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ)) =
        (2 * (2 * (s : ℝ) - 1) * compOddBound q s (vandermondeBand s) -
          2 * log (inverseChance q s)) +
        2 * (log (inverseChance q s) - L s) +
        (2 * L s - (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ))) := by
      rw [hhR]
      ring
    rw [hsplit, hshift_eq]
    rw [abs_lt] at hdel hclt ⊢
    constructor <;> linarith [hexcess.1, hexcess.2]

/-- At every fixed alphabet size `q ≥ 2` (with `q ≥ 3` extending the binary `q = 2` result of
`VandermondeSums.tests_asymptotic_rate`), `compVandermondeRate q h` improves the second-order
`O(1 / h)` term of D'yachkov, Polyanskii, Shchukin and Vorobyev's multinomial Shannon-entropy
benchmark `Composition.benchmark q h` by `((q - 1) - ε) / (2 h)` for all sufficiently large `h`
(both even and odd). -/
public theorem compVandermondeRate_beats_benchmark : Claim.compVandermondeRate_beats_benchmark := by
  intro q hq ε hε
  obtain ⟨H₁, hH₁⟩ := (Metric.tendsto_atTop.mp (compVandermondeRate_asymptotic hq))
    (ε / 2) (by positivity)
  obtain ⟨H₂, hH₂⟩ := benchmark_asymptotic_lower hq (ε := ε / 2) (by positivity)
  refine ⟨max (max H₁ H₂) 1, fun h hh ↦ ?_⟩
  have hh1 : H₁ ≤ h := (le_max_left _ _).trans (le_of_max_le_left hh)
  have hh2 : H₂ ≤ h := (le_max_right _ _).trans (le_of_max_le_left hh)
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (le_of_max_le_right hh)
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have hup := hH₁ h hh1
  rw [Real.dist_eq, sub_zero, abs_lt] at hup
  have hbench := hH₂ h hh2
  have hmul : (compVandermondeRate q h + (((q : ℝ) - 1) - ε) / (2 * (h : ℝ))) * (2 * (h : ℝ)) ≤
      (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ) +
        ((q : ℝ) - 1) - ε / 2) := by
    have hdiv : (((q : ℝ) - 1) - ε) / (2 * (h : ℝ)) * (2 * (h : ℝ)) = ((q : ℝ) - 1) - ε :=
      div_mul_cancel₀ _ h2h_pos.ne'
    nlinarith [hup.2]
  exact ((le_div_iff₀ h2h_pos).mpr hmul).trans hbench

/-- Fixed-`q`, all-order second-order separation below `Composition.benchmark q h`: for every fixed
alphabet size `q ≥ 2` and `ε > 0`, for all sufficiently large orders `h` (even or odd), there
exists a strict asymptotic upper rate `r` for `h`-separable `q`-ary B–MAC codes lying at least
`((q - 1) - ε) / (2 h)` nats per test below D'yachkov, Polyanskii, Shchukin and Vorobyev's
multinomial entropy benchmark `Composition.benchmark q h`. -/
public theorem separates_rate_below_benchmark : Claim.separates_rate_below_benchmark := by
  intro q hq ε hε
  obtain ⟨H₀, hH₀⟩ := compVandermondeRate_beats_benchmark hq (ε := ε / 2) (by positivity)
  refine ⟨max H₀ 3, fun h hh ↦ ?_⟩
  have hh0 : H₀ ≤ h := le_of_max_le_left hh
  have hh3 : 3 ≤ h := le_of_max_le_right hh
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    positivity
  let r : ℝ := compVandermondeRate q h + (ε / 2) / (2 * (h : ℝ))
  have hr_gt : compVandermondeRate q h < r := by
    dsimp [r]
    linarith [show (0 : ℝ) < (ε / 2) / (2 * (h : ℝ)) by positivity]
  refine ⟨r, ?_, compositional_vandermonde_rate hq hh3 hr_gt⟩
  have hbeat := hH₀ h hh0
  have heq : r + (((q : ℝ) - 1) - ε) / (2 * (h : ℝ)) =
      compVandermondeRate q h + (((q : ℝ) - 1) - ε / 2) / (2 * (h : ℝ)) := by
    dsimp [r]
    field_simp [h2h_pos.ne']
    ring
  rw [heq]
  exact hbeat

end TruthMines.Results.CompositionVandermonde
