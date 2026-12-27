module

public import Scratch15.TwoScales

/-! Comparison to the locked strong BSD statement. Neither existence of
the continuation nor the two limit evaluations is asserted here. -/
@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic Selmer
open TruthMines.Results.BirchSwinnertonDyer
open scoped Classical

namespace Projection.Thermal

variable (F : IntermediateField ℚ ℂ) [NumberField F]
  (W : WeierstrassCurve F) [W.IsElliptic]
  {M : ℂ → ℂ}

omit [W.IsElliptic] in
theorem finite_nonneg_order (hm : HasMeromorphicHasseWeilL W M) :
    ∃ m : ℕ, meromorphicOrderAt M 1 = (m:ℤ) := by
  have he : Germ.EulerContinuation W M := by
    refine ⟨fun z hz => ?_,fun z _ => hm.1 z⟩
    rw [hm.2.2 z hz]
    exact LFunction.hasProd_numberFieldEulerFactor_LSeries W hz
  obtain ⟨m,ho⟩ := he.finite_order
  have hh := hm.2.1.meromorphicOrderAt_nonneg
  rw [ho] at hh
  have hn : 0 ≤ m := WithTop.coe_le_coe.mp hh
  exact ⟨m.toNat,by rw [Int.toNat_of_nonneg hn,ho]⟩

theorem probe_limit {k : ℝ} (hk : 0 < k) (hm : MeromorphicAt M 1)
    (ho : meromorphicOrderAt M 1 = (Module.finrank ℤ W.toAffine.Point:ℤ)) :
    Tendsto (probe F W M k ∘ Nat.factorial) atTop
      (𝓝 ((density F W:ℂ)*meromorphicTrailingCoeffAt M 1)) := by
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp (mass_limit F W hk)).mul
    (normed_at hk hm ho)
  refine ht.congr' ?_
  filter_upwards with n
  have hp : (u k n.factorial:ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold u
    positivity
  simp only [Function.comp_apply,Count.normed,Pi.div_apply,Pi.pow_apply,
    add_sub_cancel_left,probe,Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp

theorem recover_arithmetic (hm : MeromorphicAt M 1)
    (ho : meromorphicOrderAt M 1 = (Module.finrank ℤ W.toAffine.Point:ℤ))
    (h : test F W M 1) :
    Finite (pointSha F W) ∧ meromorphicTrailingCoeffAt M 1 = (bsdLeadingTerm F W:ℂ) := by
  have he := tendsto_nhds_unique (probe_limit F W zero_lt_one hm ho) h
  have hn : (density F W:ℂ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at he
    exact (Complex.ofReal_ne_zero.mpr (omega_pos F W).ne') he.symm
  have hf := (density_ne_iff F W).mp (Complex.ofReal_ne_zero.mp hn)
  refine ⟨hf,mul_left_cancel₀ hn ?_⟩
  rw [he,← Complex.ofReal_mul,density_formula]

theorem probes_of_strong [Finite (pointSha F W)] (hm : MeromorphicAt M 1)
    (ho : meromorphicOrderAt M 1 = (Module.finrank ℤ W.toAffine.Point:ℤ))
    (hlead : meromorphicTrailingCoeffAt M 1 = (bsdLeadingTerm F W:ℂ))
    {k : ℝ} (hk : 0 < k) : test F W M k := by
  have ht := probe_limit F W hk hm ho
  rw [hlead,← Complex.ofReal_mul,density_formula] at ht
  exact ht

theorem strong_iff_tests :
    StrongBSD F W ↔ ∃ M : ℂ → ℂ, HasMeromorphicHasseWeilL W M ∧
      test F W M 1 ∧ test F W M 2 := by
  constructor
  · rintro ⟨hf,M,hm,ho,hl⟩
    exact ⟨M,hm,probes_of_strong F W (hm.1 1) ho hl zero_lt_one,
      probes_of_strong F W (hm.1 1) ho hl (by norm_num)⟩
  rintro ⟨M,hm,h1,h2⟩
  obtain ⟨m,ho⟩ := finite_nonneg_order F W hm
  have hd := rank_of_tests F W (hm.1 1) ho h1 h2
  rw [hd] at ho
  obtain ⟨hf,hl⟩ := recover_arithmetic F W (hm.1 1) ho h1
  exact ⟨hf,M,hm,ho,hl⟩

theorem claim_iff :
    Claim.numberFieldStrongBSD ↔
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
        ∃ M : ℂ → ℂ, HasMeromorphicHasseWeilL E M ∧ test K E M 1 ∧ test K E M 2 := by
  exact ⟨fun h K _ E _ => (strong_iff_tests K E).mp (h K E),
    fun h K _ E _ => (strong_iff_tests K E).mpr (h K E)⟩

end Projection.Thermal
