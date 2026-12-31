module

public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory

open scoped Classical Finset BigOperators NumberField
open NumberField

/-- Degree-normalized logarithmic radical `log rad_K(x, 1 - x, 1)` of an affine `abc` point
`x ∈ K`, summing `log N_{K/ℚ}(𝔭)` over all nonzero prime ideals `𝔭` of `𝓞 K` at which `x` or
`1 - x` fails to be a `𝔭`-adic unit, divided by `[K : ℚ]`. Over `ℚ`, for coprime `a + b = c` and
`x = a / c`, this equals `∑_{p ∣ abc} log p = log rad(abc)`. At `x = 0, 1` the
expression retains the totalized `finsum`; the finite-support interpretation below requires
`x ≠ 0, 1`. -/
noncomputable def logarithmicRadical {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    if v.valuation K x ≠ 1 ∨ v.valuation K (1 - x) ≠ 1 then
      Real.log (Ideal.absNorm v.asIdeal : ℝ)
    else 0) / (Module.finrank ℚ K : ℝ)

/-- Equivalence between `HeightOneSpectrum.valuation K x = 1` and `(FinitePlace.mk v) x = 1`
(valid for all `x : K`, including `x = 0` where both sides are `0 ≠ 1`). -/
lemma heightOneSpectrum_valuation_eq_one_iff {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    v.valuation K x = 1 ↔ (NumberField.FinitePlace.mk v) x = 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hx)]
    push_cast
    rw [zpow_eq_one_iff_right₀ (Nat.cast_nonneg' _)
      (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne')]
    constructor
    · intro h
      rw [h, WithZero.log_one]
    · intro h
      have hne : v.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      rw [← WithZero.exp_log hne, h, WithZero.exp_zero]

/-- Finite set of finite places of `K` at which `x` or `1 - x` fails to be a local unit. -/
noncomputable def abcFinSupport {K : Type*} [Field K] [NumberField K]
    (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : Finset (NumberField.FinitePlace K) :=
  sUnitSupport x hx0 ∪ sUnitSupport (1 - x) (sub_ne_zero.mpr hx1.symm)

lemma mem_abcFinSupport_iff {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (v : NumberField.FinitePlace K) :
    v ∈ abcFinSupport x hx0 hx1 ↔ v x ≠ 1 ∨ v (1 - x) ≠ 1 := by
  simp only [abcFinSupport, Finset.mem_union, mem_sUnitSupport_iff]

/-- Expresses `[K : ℚ] * logarithmicRadical x` as an explicit finite sum over
`abcFinSupport x hx0 hx1`. -/
lemma finrank_mul_logarithmicRadical_eq {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (Module.finrank ℚ K : ℝ) * logarithmicRadical x =
      ∑ v ∈ abcFinSupport x hx0 hx1,
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  unfold logarithmicRadical
  rw [mul_div_cancel₀ _ (finrank_rat_cast_pos K).ne']
  rw [← finsum_comp_equiv (NumberField.FinitePlace.equivHeightOneSpectrum (K := K))]
  have hterm :
      (fun v : NumberField.FinitePlace K =>
        if (NumberField.FinitePlace.equivHeightOneSpectrum v).valuation K x ≠ 1 ∨
            (NumberField.FinitePlace.equivHeightOneSpectrum v).valuation K (1 - x) ≠ 1 then
          Real.log (Ideal.absNorm (NumberField.FinitePlace.equivHeightOneSpectrum v).asIdeal : ℝ)
        else 0) =
      (fun v : NumberField.FinitePlace K =>
        if v ∈ abcFinSupport x hx0 hx1 then
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        else 0) := by
    ext v
    rw [NumberField.FinitePlace.equivHeightOneSpectrum_apply]
    have hiff :
        (v.maximalIdeal.valuation K x ≠ 1 ∨ v.maximalIdeal.valuation K (1 - x) ≠ 1) ↔
          v ∈ abcFinSupport x hx0 hx1 := by
      rw [mem_abcFinSupport_iff hx0 hx1 v, ne_eq, ne_eq,
        heightOneSpectrum_valuation_eq_one_iff v.maximalIdeal x,
        heightOneSpectrum_valuation_eq_one_iff v.maximalIdeal (1 - x),
        NumberField.FinitePlace.mk_maximalIdeal]
    by_cases hv : v ∈ abcFinSupport x hx0 hx1
    · have h1 := hiff.mpr hv
      simp only [hv, h1, ↓reduceIte]
    · have hnot : ¬ (v.maximalIdeal.valuation K x ≠ 1 ∨ v.maximalIdeal.valuation K (1 - x) ≠ 1) :=
        fun h => hv (hiff.mp h)
      simp only [hv, hnot, ↓reduceIte]
  rw [hterm, finsum_eq_sum_of_support_subset _ (s := abcFinSupport x hx0 hx1)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    simp only [hv, ↓reduceIte]
  · intro v hv
    rw [Function.mem_support] at hv
    by_contra hnot
    have hnot' : v ∉ abcFinSupport x hx0 hx1 := fun hm => hnot (Finset.mem_coe.mpr hm)
    simp only [hnot', ↓reduceIte] at hv
    exact hv rfl

lemma logarithmicRadical_nonneg {K : Type*} [Field K] [NumberField K] (x : K) :
    0 ≤ logarithmicRadical x := by
  unfold logarithmicRadical
  refine div_nonneg (finsum_nonneg fun v => ?_) (finrank_rat_cast_pos K).le
  split_ifs
  · exact Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)
  · exact le_rfl

/-- If `x ∈ K \ {0, 1}` satisfies `IsSUnit S x` and `IsSUnit S (1 - x)`, then
`logarithmicRadical x ≤ siegelLogConductor S`. -/
lemma logarithmicRadical_le_siegelLogConductor {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hux : IsSUnit S x) (hu1x : IsSUnit S (1 - x)) :
    logarithmicRadical x ≤ siegelLogConductor S := by
  have hsub : abcFinSupport x hx0 hx1 ⊆ S := by
    intro v hv
    by_contra hnot
    rcases (mem_abcFinSupport_iff hx0 hx1 v).mp hv with h1 | h2
    · exact h1 (hux.2 v hnot)
    · exact h2 (hu1x.2 v hnot)
  have hn_pos := finrank_rat_cast_pos K
  have hsum_le :
      (∑ v ∈ abcFinSupport x hx0 hx1,
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => Real.log_nonneg ?_
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hrad_eq := finrank_mul_logarithmicRadical_eq hx0 hx1
  unfold siegelLogConductor
  rw [le_div_iff₀ hn_pos, mul_comm]
  linarith

end TruthMines.Core.NumberTheory
