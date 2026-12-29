module

public import TruthMines.Results.CanonicalBettiPrefix.Statement
public import TruthMines.Results.CanonicalBettiPrefix.Convolution

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

open TruthMines.Core.RingTheory.LocalHomological

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem sum_pos_of_nonempty (v : List ℕ) (hv : 0 < v.length) (hp : ∀ i ∈ v, 0 < i) : 0 < v.sum := by
  cases v with
  | nil => simp at hv
  | cons a v =>
    have h := hp a (by simp)
    simp
    omega

private theorem family_type_gt_one (v : List ℕ) (hv : 0 < v.length) (hp : ∀ i ∈ v, 0 < i) :
    1 < rationalDualBetti (AugAlg.family v) 0 := by
  have h := congrArg (PowerSeries.coeff 0) (family_series v)
  rw [PowerSeries.coeff_mk,productSeries_zero] at h
  have hvsum := sum_pos_of_nonempty v hv hp
  have hpow : 1 < (2:ℚ)^v.sum := one_lt_pow₀ (by norm_num) hvsum.ne'
  rw [← h] at hpow
  exact_mod_cast hpow

/-- The numerical determination part of Asgharzadeh's Problem 1.1 is
false at every index: equal canonical Betti prefixes coexist with
different next Betti numbers in non-Gorenstein Artinian local rational
algebras with residue field ℚ. No monotonicity conjecture is asserted. -/
theorem noDetermination : Claim.noDetermination := by
  intro N
  let p := (exponents N).1
  let q := (exponents N).2
  let A := AugAlg.family p
  let B := AugAlg.family q
  have hi := exponents_invariants N
  refine ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,A.ε,B.ε,A.ker_eq,B.ker_eq,
    family_type_gt_one p hi.2.2.1 hi.2.2.2.1,
    family_type_gt_one q (hi.1 ▸ hi.2.2.1) hi.2.2.2.2,?_ ,?_⟩
  · intro i hi
    have h := (series_separates N).1 i hi
    rw [← family_series p,← family_series q,PowerSeries.coeff_mk,PowerSeries.coeff_mk] at h
    exact_mod_cast h
  · intro he
    apply (series_separates N).2
    rw [← family_series p,← family_series q,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
    exact_mod_cast he

end TruthMines.Results.CanonicalBettiPrefix
