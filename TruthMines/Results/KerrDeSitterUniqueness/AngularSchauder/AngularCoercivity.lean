/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularSchauder
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularJetLimit

/-! # The coercive angular estimate after removing the constant kernel -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped NNReal ContDiff Topology BoundedContinuousFunction

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {m : ℕ} {α : ℝ≥0}

theorem normalized_kernel_zero (hα : 0<α) (hα₁ : α≤1) (i j : ℕ)
    {k ν : ℝ} (hk : 0<k) (hν : 0≤ν) (u : EvenPeriodic2 (m+2) α)
    (h : weightedAngularOperator hα hα₁ i j k ν u=0)
    (hmean : ν=0→angularMeanCLM i j u=0) : u=0 := by
  by_cases hz : ν=0
  · subst ν
    obtain ⟨c,hc⟩ := weightedAngularOperator_ker_zero hα hα₁ i j hk u h
    have he : u=c • angularOne (m+2) α hα₁ := by
      ext z
      rw [hc z,EvenPeriodic2.smul_apply,angularOne_apply,mul_one]
    have hh := hmean rfl
    rw [he,map_smul,angularMeanCLM_one,smul_eq_mul,mul_one] at hh
    rw [he,hh,zero_smul]
  · exact weightedAngularOperator_ker_pos hα hα₁ i j hk (lt_of_le_of_ne hν (Ne.symm hz)) u h

/-- Uniform coercive bound on the genuine cosine-polynomial subspace,
with the actual weighted mean-zero constraint at zero shift. Compact
uniform jet convergence and the true kernel theorem remove the
zeroth-order error from the Schauder estimate. -/
theorem exists_angularPolynomial_coercive (m : ℕ) (α : ℝ≥0) (hα : 0<α) (hα₁ : α<1)
    (i j : ℕ) {k ν : ℝ} (hk : 0<k) (hν : 0≤ν) :
    ∃ C : ℝ,0<C ∧ ∀ u : EvenPeriodic2 (m+2) α,IsCosinePolynomial (u : ℝ × ℝ→ℝ) →
      (ν=0→angularMeanCLM i j u=0)→‖u‖≤C*‖weightedAngularOperator hα hα₁.le i j k ν u‖ := by
  obtain ⟨A,hA,hS⟩ := exists_angularSchauder_polynomial (i:=i) (j:=j) m α hα hα₁ hk ν
  let L := weightedAngularOperator (m:=m) hα hα₁.le i j k ν
  by_contra! h
  have he (n : ℕ) := h ((n:ℝ)+1) (by positivity)
  choose f hf hfmean hbad using he
  have hpos (n : ℕ) : 0<‖f n‖ := (mul_nonneg (by positivity) (norm_nonneg (L (f n)))).trans_lt (hbad n)
  let u : ℕ→EvenPeriodic2 (m+2) α := fun n=>‖f n‖⁻¹ • f n
  have hu (n : ℕ) : ‖u n‖=1 := by
    dsimp only [u]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (hpos n).ne']
  have hpoly (n : ℕ) : IsCosinePolynomial (u n : ℝ × ℝ→ℝ) :=
    (nativeCosineSubmodule (m+2) α).smul_mem _ (hf n)
  have hmean (n : ℕ) (h0 : ν=0) : angularMeanCLM i j (u n)=0 := by
    dsimp only [u]
    rw [map_smul,hfmean n h0,smul_zero]
  have hL (n : ℕ) : ‖L (u n)‖≤((n:ℝ)+1)⁻¹ := by
    dsimp only [u]
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_comm,← div_eq_mul_inv,
      div_le_iff₀ (hpos n)]
    apply (mul_le_mul_iff_right₀ (show 0<(n:ℝ)+1 by positivity)).1
    calc
      _ ≤ ‖f n‖ := (hbad n).le
      _ = _ := by field_simp
  have hT : Tendsto (fun n=>‖L (u n)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>norm_nonneg _) hL
    have hN : Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hN
  obtain ⟨v,φ,hφ,hv,hjets⟩ := exists_subseq_evenPeriodicJets hα hα₁.le u 1 (fun n=>by rw [hu]; rfl)
  have ht : Tendsto (fun n=>‖L (u (φ n))‖) atTop (𝓝 0) := hT.comp hφ.tendsto_atTop
  have hpt (z : ℝ × ℝ) : Tendsto (fun n=>L (u (φ n)) z) atTop (𝓝 (0:ℝ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact squeeze_zero (fun n=>norm_nonneg _) (fun n=>(L (u (φ n))).val.norm_apply_le z) ht
  have hV : L v=0 := angularOperator_eq_of_jetLimit hα hα₁.le i j k ν hjets hpt
  have hMv : ν=0→angularMeanCLM i j v=0 := by
    intro h0
    have hh := angularMean_tendsto_jet0 i j (hjets 0)
    exact tendsto_nhds_unique hh (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hmean (φ n) h0).symm))
  have hv0 : v=0 := normalized_kernel_zero hα hα₁.le i j hk hν v hV hMv
  rw [hv0] at hjets
  have hU := angularUniformNorm_tendsto_zero (hjets 0)
  have hsum : Tendsto (fun n=>A*(‖L (u (φ n))‖+(u (φ n)).uniformNorm)) atTop (𝓝 0) := by
    simpa using (ht.add hU).const_mul A
  have hall (n : ℕ) : 1≤A*(‖L (u (φ n))‖+(u (φ n)).uniformNorm) := hu (φ n) ▸ hS (u (φ n)) (hpoly (φ n))
  have hfalse := hsum.eventually (gt_mem_nhds (show 0<(1:ℝ) by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hfalse
  exact (not_lt_of_ge (hall N)) (hN N le_rfl)

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
