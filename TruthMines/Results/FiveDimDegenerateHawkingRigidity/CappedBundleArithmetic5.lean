/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.DiophantineSubsequence

@[expose] public noncomputable section

open Filter Finset Function Real Set
open scoped Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Arbitrarily large cap parameters for every irrational angular slope,
including Liouville slopes. The already verified determinant record-jump
bound suffices; no uniform Diophantine exponent is imposed. The inequality
holds on each genuine nonzero torus isotypic sector. -/
theorem exists_bundle_cap_scale {Ω₁ Ω₂ ε c : ℝ}
    (hΩ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (hε : 0<ε) (hc : 0<c) :
    ∃ η>0, ∀ T>0, ∃ τ≥T, 0<τ ∧
      ∀ m₁ m₂ : ℤ, (m₁≠0 ∨ m₂≠0) → ∀ ρ>0, ρ≤η/τ^2 →
        τ^2≤ε*((((m₁:ℝ)*Ω₁+(m₂:ℝ)*Ω₂)/ρ)^2+c*((m₁:ℝ)^2+(m₂:ℝ)^2)) := by
  let L := Real.sqrt (2/(ε*c))+1
  let A := Real.sqrt (1/ε)+1
  have hL : 0<L := by unfold L; positivity
  have hA : 0<A := by unfold A; positivity
  have hL2 : 2≤ε*c*L^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt (2/(ε*c))≤L by unfold L; linarith) 2
    rw [Real.sq_sqrt (by positivity)] at h
    calc
      2=ε*c*(2/(ε*c)) := by field_simp
      _≤ε*c*L^2 := mul_le_mul_of_nonneg_left h (by positivity)
  have hA2 : 1≤ε*A^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt (1/ε)≤A by unfold A; linarith) 2
    rw [Real.sq_sqrt (by positivity)] at h
    calc
      1=ε*(1/ε) := by field_simp
      _≤ε*A^2 := mul_le_mul_of_nonneg_left h hε.le
  let η := |Ω₁|/(3*L*A)
  have hη : 0<η := div_pos (abs_pos.mpr hΩ) (by positivity)
  refine ⟨η,hη,?_⟩
  intro T hT
  obtain ⟨B,hB⟩ := exists_nat_gt (T*L)
  obtain ⟨n,hn,hjump⟩ := exists_record_jump hIrr B
  let Q : ℕ := n+1
  let τ := (Q:ℝ)/L
  have hQ : 0<(Q:ℝ) := by exact_mod_cast Nat.succ_pos n
  have hQ1 : (1:ℝ)≤Q := by exact_mod_cast Nat.succ_pos n
  have hBQ : (B:ℝ)<Q := by exact_mod_cast Nat.lt_succ_of_le hn
  have hτT : T<τ := (lt_div_iff₀ hL).mpr (hB.trans hBQ)
  have hτ : 0<τ := hT.trans hτT
  have hQτ : (Q:ℝ)=L*τ := by unfold τ; field_simp
  refine ⟨τ,hτT.le,hτ,?_⟩
  intro m₁ m₂ hne ρ hρ hρcap
  let p := (m₁:ℝ)
  let q := (m₂:ℝ)
  let W := p*Ω₁+q*Ω₂
  have hnat (z : ℤ) : ((z.natAbs:ℕ):ℝ)=|(z:ℝ)| := by
    rcases Int.natAbs_eq z with h|h
    · have hz : (z:ℝ)=((z.natAbs:ℕ):ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) h
      rw [hz,abs_of_nonneg (Nat.cast_nonneg _)]
    · have hz : (z:ℝ)=-((z.natAbs:ℕ):ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) h
      rw [hz,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  change τ^2≤ε*((W/ρ)^2+c*(p^2+q^2))
  by_cases hlow : m₁.natAbs+m₂.natAbs≤Q
  · have hm₂ : m₂.natAbs≤n+1 := by omega
    have hlin := abs_int_add_mul_gt_of_record_jump hjump hne hm₂
    have hW : W=Ω₁*(p+(Ω₂/Ω₁)*q) := by unfold W p q; field_simp
    have hden : 2*(Q:ℝ)+1≤3*(Q:ℝ) := by linarith
    have hh : |Ω₁|/(3*(Q:ℝ))≤|W| := by
      rw [hW,abs_mul,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [one_div,p,q,Q] using (one_div_le_one_div_of_le (by positivity) hden).trans hlin.le
    have hcap : ρ*τ^2≤η := (le_div_iff₀ (sq_pos_of_ne_zero hτ.ne')).mp hρcap
    have hbig : A*τ≤|W|/ρ := by
      apply (le_div_iff₀ hρ).mpr
      have hsmall : A*τ*ρ≤|Ω₁|/(3*(Q:ℝ)) := by
        rw [hQτ]
        apply (le_div_iff₀ (by positivity)).mpr
        calc
          A*τ*ρ*(3*(L*τ))=(3*L*A)*(ρ*τ^2) := by ring
          _≤(3*L*A)*η := mul_le_mul_of_nonneg_left hcap (by positivity)
          _=|Ω₁| := by unfold η; field_simp
      exact hsmall.trans hh
    have hsq := pow_le_pow_left₀ (by positivity : 0≤A*τ) hbig 2
    have habs : (|W|/ρ)^2=(W/ρ)^2 := by rw [div_pow,div_pow,sq_abs]
    rw [habs] at hsq
    have hmono := mul_le_mul_of_nonneg_left hsq hε.le
    nlinarith [mul_le_mul_of_nonneg_right hA2 (sq_nonneg τ),mul_nonneg hε.le (mul_nonneg hc.le (add_nonneg (sq_nonneg p) (sq_nonneg q)))]
  · have hsum : (Q:ℝ) < |p| + |q| := by
      have h := Nat.lt_of_not_ge hlow
      have hh : (Q:ℝ)<((m₁.natAbs+m₂.natAbs:ℕ):ℝ) := by exact_mod_cast h
      simpa only [Nat.cast_add,hnat,p,q] using hh
    rw [hQτ] at hsum
    have hsq := pow_lt_pow_left₀ hsum (by positivity : 0≤L*τ) (by norm_num : 2≠0)
    have hnorm : (|p| + |q|)^2≤2*(p^2+q^2) := by
      nlinarith [sq_nonneg (|p| - |q|),sq_abs p,sq_abs q]
    have hmono := mul_le_mul_of_nonneg_left (le_of_lt (hsq.trans_le hnorm)) (mul_nonneg hε.le hc.le)
    nlinarith [mul_le_mul_of_nonneg_right hL2 (sq_nonneg τ),mul_nonneg hε.le (sq_nonneg (W/ρ))]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
