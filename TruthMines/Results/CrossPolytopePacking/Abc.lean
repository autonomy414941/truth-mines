module

public import TruthMines.Results.CrossPolytopePacking.PrimeCodes
public import TruthMines.Core.NumberTheory.AbcCounting.OddPrimeSupply
public import TruthMines.Core.NumberTheory.AbcCounting.PrimeWordCollisions
public import Mathlib.Tactic.FunProp

/-!
# Large exceptional abc triples from the projected spherical tests

For every positive κ with κ² · 0.85172 < 16 · exp 0.89510 there are
arbitrarily large c in coprime a+b=c with
c > rad(abc) · exp(κ √(log c) / log(log c)).
-/

open Filter Finset Real UniqueFactorizationMonoid
  TruthMines.Core.NumberTheory.AbcCounting
  TruthMines.Core.NumberTheory.AbcCounting.PrimeWords
open scoped Topology
@[expose] public noncomputable section

namespace TruthMines.Results.CrossPolytopePacking

variable {κ ε X : ℝ}

private def heightFactor := 0.85172 * exp (-0.89510)

private lemma slack (hlt : κ^2 * 0.85172 < 16 * exp 0.89510) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 0.00002 ∧
      κ^2 * heightFactor < 4 * (2 - ε)^2 * (1 - ε) := by
  let g := fun ε : ℝ => 4 * (2 - ε)^2 * (1 - ε)
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have h₀ : κ^2 * heightFactor < g 0 := by
    rw [heightFactor, ← mul_assoc, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    rwa [show g 0 = 16 by unfold g; norm_num]
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 0.00002 ∧ κ^2 * heightFactor < g ε := by
    filter_upwards [hpos, (hg.eventually_const_lt h₀).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 0.00002)).filter_mono nhdsWithin_le_nhds]
      with ε he hfg he'
    exact ⟨he, he', hfg⟩
  exact hall.exists

private lemma dimension {n N : ℕ} (hε : 0 < ε) (he : ε < 0.00002) (hx : 8 ≤ X)
    (hl : (N : ℝ) + 1 < log X) (hc : 5 * (log X)^3 < ε * (1 - ε) * X)
    (hn : (1 - ε) * X ≤ n * (log X)^2) (hn' : (n : ℝ) ≤ X) :
    N ≤ n ∧ 4 * (n * (exp (-0.89510) * X)^2 + 1) < exp (0.00002 * n) := by
  have hx' : 0 < X := by linarith
  have hlog : 5 * log X < ε * n := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (log X)^2 by positivity)
    linarith only [hc, mul_le_mul_of_nonneg_left hn hε.le]
  have hn'' : ε * n ≤ 0.00002 * n := by gcongr
  have hN : (N : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨by exact_mod_cast hN, ?_⟩
  have hs : exp (-0.89510) * X ≤ X :=
    mul_le_of_le_one_left hx'.le (exp_le_one_iff.mpr (by norm_num))
  have hX₃ : 1 ≤ X ^ 3 := one_le_pow₀ (by linarith)
  calc
    _ ≤ 4 * (X * X ^ 2 + 1) * X := by
      conv_lhs => rw [← mul_one (4 * _)]
      gcongr
      linarith
    _ ≤ 4 * (X ^ 3 + X ^ 3) * X := by rw [← pow_succ']; gcongr
    _ = 8 * X ^ 4 := by ring
    _ ≤ X * X ^ 4 := by gcongr
    _ = exp (5 * log X) := by
      conv_rhs => rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hx']
      ring
    _ < _ := exp_lt_exp.mpr (hlog.trans_le hn'')

/-- Arbitrarily large logarithmic heights with a saving approaching the
constant 4 √(exp(0.89510) / 0.85172). -/
theorem exceptional_log_proof (hκ : 0 < κ) (hlt : κ^2 * 0.85172 < 16 * exp 0.89510) (A : ℝ) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      A < log c ∧ 2 ≤ log (log c) ∧
      log (radical (a * b * c) : ℕ) + κ * √(log c) / log (log c) < log c := by
  obtain ⟨ε, hε, he', hc⟩ := slack hlt
  have he : ε < 1 / 4 := by linarith
  obtain ⟨D, N, _, _, hcodes⟩ := codes
  have hscale : Tendsto (fun X : ℝ => exp (-0.89510) * X) atTop atTop :=
    tendsto_id.const_mul_atTop (exp_pos _)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.eventually (eventually_gt_atTop (max A (exp 2)))).and
    ((tendsto_log_atTop.eventually (eventually_gt_atTop ((N : ℝ) + 1))).and
    ((hscale.eventually (eventually_ge_atTop D)).and
    ((eventually_ge_atTop (8 : ℝ)).and
    ((eventually_log_log hε (log (heightFactor * ε * (1 - ε)))).and
    (eventually_log_cube hε he))))))
  obtain ⟨X, S, hm, hx, hp, hG⟩ := exists_oddPrimes
    (c := 1 - ε) (by linarith) (by linarith) M
  obtain ⟨hA, hN, hs, h8, hj, hcube⟩ := hM X hm
  obtain ⟨hcard, hn, hn'⟩ := oddPrime_card_bounds he hx hp hG
  have hx' : 0 < X := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  obtain ⟨hsize, ht⟩ := dimension hε he' h8 hN hcube hn hn'
  rw [← Fintype.card_coe S] at hsize ht
  let p : S → ℕ := Subtype.val
  obtain ⟨W, _, F, hF⟩ := hcodes hsize _ hs
  obtain ⟨m, x, y, hm', hne, hmod, hd, hd'⟩ := congruence hF p
    (by linarith : 1 ≤ X) (by rw [log_mul (exp_pos _).ne' hx'.ne', log_exp]; ring) ht
  obtain ⟨a, b, c, ha, hb, hab, hcop, hlo, hhi, hrad⟩ :=
    triple_of_collision (p := p) (fun i => (hp i i.property).1) Subtype.val_injective
      (fun i => (hp i i.property).2.1) (fun i => (hp i i.property).2.2)
      (by linarith : 1 ≤ X) hne hmod hd hd'
  have hnpos : (0 : ℝ) < #S := zero_lt_one.trans_le hcard
  rw [Fintype.card_coe] at hm' hhi
  have hheight : max A (exp 2) < log c := by
    have h₁ := mul_le_mul_of_nonneg_right hcard hl.le
    linarith only [h₁, hm', hA, hnpos, hlo, log_pos (by norm_num : (1 : ℝ) < 2)]
  have he₂ : exp 2 < log c := (le_max_right _ _).trans_lt hheight
  have hH := (exp_pos 2).trans he₂
  have hlog : 2 ≤ log (log c) := by simpa using (log_lt_log (exp_pos _) he₂).le
  have hbound : log c ≤ heightFactor * X * #S * log X := by
    refine hhi.trans_eq ?_
    unfold heightFactor
    ring
  have hk : ε * #S ≤ (#S : ℝ) := mul_le_of_le_one_left hnpos.le (by linarith)
  have hf : 0 < heightFactor := by unfold heightFactor; positivity
  have hgain := compare_saving_with_factor hf hκ hε he hc hx' hl hG hn hk hnpos hj hH hlog hbound
  refine ⟨a, b, c, ha, hb, hab, hcop, (le_max_left _ _).trans_lt hheight, hlog, ?_⟩
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hgain
  change m * log 2 + log (radical (a * b * c) : ℕ) ≤
    log c + log 2 + ∑ i : S, log (i.val : ℝ) at hrad
  rw [sum_coe_sort S (fun z : ℕ => log z)] at hrad
  linarith only [hm', hrad, hgain]

/-- Infinitely many distinct heights attain each constant in the stated range. -/
theorem infinitely_many_exceptional_proof (hκ : 0 < κ) (hlt : κ^2 * 0.85172 < 16 * exp 0.89510) :
    Set.Infinite {c : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      (radical (a * b * c) : ℕ) * exp (κ * √(log c) / log (log c)) < (c : ℝ)} := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro R
  obtain ⟨a, b, c, ha, hb, hab, hcop, hR, _, h⟩ := exceptional_log_proof hκ hlt R
  refine ⟨c, ⟨a, b, ha, hb, hab, hcop, ?_⟩, ?_⟩
  · have hr : (0 : ℝ) < (radical (a * b * c) : ℕ) := by exact_mod_cast Nat.radical_pos _
    have hc : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    have h' := exp_lt_exp.mpr h
    rwa [exp_add, exp_log hr, exp_log hc] at h'
  · exact_mod_cast hR.trans_le (log_le_self (Nat.cast_nonneg c))

/-- A numerical specialization above 6.78. -/
theorem infinitely_many_exceptional_67807_proof :
    Set.Infinite {c : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      (radical (a * b * c) : ℕ) * exp (6.7807 * √(log c) / log (log c)) < (c : ℝ)} := by
  apply infinitely_many_exceptional_proof (by norm_num)
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.89510) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

end TruthMines.Results.CrossPolytopePacking
