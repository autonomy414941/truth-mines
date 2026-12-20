module

public import TruthMines.StrongBsdAndTamagawa.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.ModEq

/-!
# Global Minimal Weierstrass Models, Local Nonsingular Reduction Subgroups, Tamagawa Numbers, and Rational Torsion Finiteness

Develops the unconditional algebraic and local-arithmetic foundations of Pillar B for
`TruthMines.StrongBsdAndTamagawa` (`0 sorry`):

1. **Global Minimal Weierstrass Models Over `ℚ` (`exists_isGlobalMinimalModelFor`,
   `exists_int_variableChange_of_isGlobalMinimalModel`)**:
   Proves that every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) admits a global
   `ℤ`-integral Weierstrass model `W_min = C • W` that is simultaneously `ℤ_[p]`-minimal at every
   rational prime `p` (`IsGlobalMinimalModelFor W W_min`), and that any `VariableChange ℚ` between
   two global minimal models has `|(C.u : ℚ)| = 1` and lifts to `VariableChange ℤ` (in particular
   the minimal discriminant `W_min.Δ ∈ ℤ` is an isomorphism invariant of `W / ℚ`).
2. **Chord-and-Tangent Subgroup Closure & Smooth-Locus Reduction Homomorphism
   (`nonsingularReductionSubgroup_coe`, `mem_nonsingularReductionSubgroup_iff`,
   `nonsingularReductionHom`)**:
   Proves over an arbitrary discrete valuation ring `R` (including residue characteristics `2` and
   `3` and singular multiplicative/additive reductions) that `nonsingularReductionSet R W_loc` is
   already closed under `0`, `-`, and `+`, so the underlying set of
   `nonsingularReductionSubgroup R W_loc` equals `nonsingularReductionSet R W_loc` on the nose, and
   reduction modulo the maximal ideal defines a group homomorphism
   `nonsingularReductionSubgroup R W_loc →+ (W_loc.reduction R).toAffine.Point` whose kernel is the
   formal-group subgroup `{0} ∪ {Point.some x y _ | x ∉ Set.range (algebraMap R K)}`.
3. **Invariance and Finite Support of Tamagawa Numbers (`localTamagawaNumber_variableChange`,
   `globalTamagawaProduct_variableChange`, `localTamagawaNumber_eq_index_of_isGlobalMinimalModel`,
   `localTamagawaNumber_eq_one_of_hasGoodReduction`, `localTamagawaNumber_eq_one_of_not_dvd_Δ`,
   `finite_mulSupport_localTamagawaNumber`)**:
   Proves `VariableChange ℚ` invariance of `localTamagawaNumber W p` and `globalTamagawaProduct W`,
   evaluates `localTamagawaNumber W_min p = 1` at every prime `p` not dividing the minimal
   discriminant `W_min.Δ`, and deduces finiteness of the global Tamagawa support
   `(Function.mulSupport fun p : Nat.Primes ↦ @localTamagawaNumber W p.1 ⟨p.2⟩).Finite`.
4. **Rational Torsion Finiteness & Invariance (`finite_torsionSubtype`, `torsionCard_pos`,
   `torsionCard_variableChange`)**:
   Proves finiteness of `{Q : W.toAffine.Point // IsOfFinAddOrder Q}`, strict positivity
   `0 < torsionCard W`, and `VariableChange ℚ` invariance of `torsionCard W`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WithZero
open scoped Classical BigOperators
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: DVR–`p`-Adic Norm Bridge and Global Minimal Weierstrass Models Over `ℚ` -/

section GlobalMinimalModels

private theorem padic_mem_range_algebraMap_iff_norm_le_one
    (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) :
    (∃ z₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z₀ = z) ↔ ‖z‖ ≤ 1 := by
  constructor
  · rintro ⟨z₀, rfl⟩
    exact z₀.2
  · intro hz
    exact ⟨⟨z, hz⟩, rfl⟩

private theorem dvrValuation_padic_le_one_iff_norm_le_one
    (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) z ≤ 1 ↔ ‖z‖ ≤ 1 := by
  rw [← padic_mem_range_algebraMap_iff_norm_le_one p z]
  constructor
  · exact IsDiscreteValuationRing.exists_lift_of_le_one
  · rintro ⟨z₀, rfl⟩
    exact valuation_le_one (maximalIdeal ℤ_[p]) z₀

private theorem dvrValuation_padic_le_iff_norm_le
    (p : ℕ) [Fact p.Prime] (z₁ z₂ : ℚ_[p]) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) z₁ ≤
      valuation ℚ_[p] (maximalIdeal ℤ_[p]) z₂ ↔ ‖z₁‖ ≤ ‖z₂‖ := by
  let v := valuation ℚ_[p] (maximalIdeal ℤ_[p])
  by_cases hz₂ : z₂ = 0
  · subst hz₂
    simp only [Valuation.map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, norm_zero,
      norm_le_zero_iff]
  · have hv₂ : v z₂ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₂
    have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
    have hdiv_v : v z₁ ≤ v z₂ ↔ v (z₁ / z₂) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hv₂)]
    have hdiv_n : ‖z₁‖ ≤ ‖z₂‖ ↔ ‖z₁ / z₂‖ ≤ 1 := by
      rw [norm_div, div_le_one₀ hn₂]
    rw [hdiv_v, hdiv_n]
    exact dvrValuation_padic_le_one_iff_norm_le_one p (z₁ / z₂)

private theorem dvrValuation_padic_eq_iff_norm_eq
    (p : ℕ) [Fact p.Prime] (z₁ z₂ : ℚ_[p]) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) z₁ =
      valuation ℚ_[p] (maximalIdeal ℤ_[p]) z₂ ↔ ‖z₁‖ = ‖z₂‖ := by
  rw [le_antisymm_iff, dvrValuation_padic_le_iff_norm_le, dvrValuation_padic_le_iff_norm_le,
    ← le_antisymm_iff]

private theorem dvrValuation_padic_eq_one_iff_norm_eq_one
    (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) z = 1 ↔ ‖z‖ = 1 := by
  simpa using dvrValuation_padic_eq_iff_norm_eq p z 1

private theorem mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

private theorem rat_mem_range_int_iff_forall_padic_norm_le_one (q : ℚ) :
    (∃ n : ℤ, (n : ℚ) = q) ↔ ∀ (p : ℕ) [Fact p.Prime], ‖(q : ℚ_[p])‖ ≤ 1 := by
  constructor
  · rintro ⟨n, rfl⟩ p _
    have hcast : ((n : ℚ) : ℚ_[p]) = (n : ℚ_[p]) := by push_cast; rfl
    rw [hcast]
    exact Padic.norm_int_le_one n
  · intro hall
    suffices hden : q.den = 1 by
      refine ⟨q.num, ?_⟩
      have h1 := Rat.num_div_den q
      rw [hden, Nat.cast_one, div_one] at h1
      exact h1
    by_contra hne1
    let p : ℕ := q.den.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hne1
    let _ : Fact p.Prime := ⟨hp_prime⟩
    have hp_dvd_den : p ∣ q.den := Nat.minFac_dvd q.den
    have hq_ne0 : q ≠ 0 := by
      intro h0; rw [h0, Rat.den_zero] at hne1; exact hne1 rfl
    have hp_not_dvd_num : ¬ (p : ℤ) ∣ q.num := by
      intro hdvd
      have hdvd_abs : p ∣ q.num.natAbs := Int.natCast_dvd.mp hdvd
      have hcop : q.num.natAbs.gcd q.den = 1 := q.reduced
      have hdvd_gcd : p ∣ q.num.natAbs.gcd q.den := Nat.dvd_gcd hdvd_abs hp_dvd_den
      rw [hcop] at hdvd_gcd
      exact hp_prime.not_dvd_one hdvd_gcd
    have hnum_norm1 : ‖(q.num : ℚ_[p])‖ = 1 := by
      have hnum_ne : (q.num : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq_ne0)
      rw [Padic.norm_eq_zpow_neg_valuation hnum_ne]
      have hcast_n : (q.num : ℚ_[p]) = ((q.num : ℚ) : ℚ_[p]) := by push_cast; rfl
      rw [hcast_n, Padic.valuation_ratCast, padicValRat.of_int,
        padicValInt.eq_zero_of_not_dvd hp_not_dvd_num]
      simp
    obtain ⟨k, hk⟩ := hp_dvd_den
    have hk_ne : k ≠ 0 := fun h0 ↦ q.pos.ne' (by rw [hk, h0, mul_zero])
    have hden_norm_lt1 : ‖(q.den : ℚ_[p])‖ < 1 := by
      rw [hk, Nat.cast_mul, norm_mul, Padic.norm_p]
      have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
      have hk_le1 : ‖(k : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (k : ℤ)
      exact (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) hk_le1).trans_lt hp_inv_lt1
    have hden_pos : 0 < ‖(q.den : ℚ_[p])‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.pos.ne')
    have hq_norm_gt1 : 1 < ‖(q : ℚ_[p])‖ := by
      have hq_cast : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
        conv_lhs => rw [← Rat.num_div_den q]
        push_cast; rfl
      rw [hq_cast, norm_div, hnum_norm1, one_div]
      exact one_lt_inv_iff₀.mpr ⟨hden_pos, hden_norm_lt1⟩
    linarith [hall p]

private theorem isIntegral_int_iff_forall_padic (W : WeierstrassCurve ℚ) :
    WeierstrassCurve.IsIntegral ℤ W ↔
      ∀ (p : ℕ) [Fact p.Prime], WeierstrassCurve.IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := by
  constructor
  · rintro ⟨W_Z, rfl⟩ p _
    refine ⟨W_Z.map (algebraMap ℤ ℤ_[p]), ?_⟩
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  · intro hall
    have ha : ∀ c ∈ ([W.a₁, W.a₂, W.a₃, W.a₄, W.a₆] : List ℚ), ∃ n : ℤ, (n : ℚ) = c := by
      intro c hc
      rw [rat_mem_range_int_iff_forall_padic_norm_le_one]
      intro p _
      obtain ⟨W_p, hW_p⟩ := (hall p).integral
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · have h1 := congrArg WeierstrassCurve.a₁ hW_p
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁] at h1
        exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨W_p.a₁, h1.symm⟩
      · have h1 := congrArg WeierstrassCurve.a₂ hW_p
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂] at h1
        exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨W_p.a₂, h1.symm⟩
      · have h1 := congrArg WeierstrassCurve.a₃ hW_p
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃] at h1
        exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨W_p.a₃, h1.symm⟩
      · have h1 := congrArg WeierstrassCurve.a₄ hW_p
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄] at h1
        exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨W_p.a₄, h1.symm⟩
      · have h1 := congrArg WeierstrassCurve.a₆ hW_p
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₆] at h1
        exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨W_p.a₆, h1.symm⟩
    exact WeierstrassCurve.isIntegral_of_exists_lift ℤ
      (by simpa [Algebra.algebraMap_self] using ha W.a₁ (by simp))
      (by simpa [Algebra.algebraMap_self] using ha W.a₂ (by simp))
      (by simpa [Algebra.algebraMap_self] using ha W.a₃ (by simp))
      (by simpa [Algebra.algebraMap_self] using ha W.a₄ (by simp))
      (by simpa [Algebra.algebraMap_self] using ha W.a₆ (by simp))

private theorem padic_norm_le_one_of_monic_deg2
    {p : ℕ} [Fact p.Prime] {x c₁ c₀ : ℚ_[p]}
    (hc₁ : ‖c₁‖ ≤ 1) (hc₀ : ‖c₀‖ ≤ 1)
    (heq : x ^ 2 + c₁ * x + c₀ = 0) : ‖x‖ ≤ 1 := by
  by_contra hgt
  have h1lt : 1 < ‖x‖ := lt_of_not_ge hgt
  have hsq : ‖x ^ 2‖ = ‖c₁ * x + c₀‖ := by
    have hsub : x ^ 2 = -(c₁ * x + c₀) := by linear_combination heq
    rw [hsub, norm_neg]
  have hle_max : ‖c₁ * x + c₀‖ ≤ max ‖c₁ * x‖ ‖c₀‖ := Padic.nonarchimedean _ _
  have h1 : ‖c₁ * x‖ ≤ ‖x‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg x) hc₁
  have h2 : ‖c₀‖ ≤ ‖x‖ := hc₀.trans h1lt.le
  have hpow : ‖x‖ ^ 2 ≤ ‖x‖ := by
    rw [← norm_pow, hsq]
    exact hle_max.trans (max_le h1 h2)
  nlinarith

private theorem padic_norm_le_one_of_monic_deg4_no_cube
    {p : ℕ} [Fact p.Prime] {x c₂ c₁ c₀ : ℚ_[p]}
    (hc₂ : ‖c₂‖ ≤ 1) (hc₁ : ‖c₁‖ ≤ 1) (hc₀ : ‖c₀‖ ≤ 1)
    (heq : x ^ 4 + c₂ * x ^ 2 + c₁ * x + c₀ = 0) : ‖x‖ ≤ 1 := by
  by_contra hgt
  have h1lt : 1 < ‖x‖ := lt_of_not_ge hgt
  have h4 : ‖x ^ 4‖ = ‖(c₂ * x ^ 2 + c₁ * x) + c₀‖ := by
    have hsub : x ^ 4 = -((c₂ * x ^ 2 + c₁ * x) + c₀) := by linear_combination heq
    rw [hsub, norm_neg]
  have hle1 : ‖(c₂ * x ^ 2 + c₁ * x) + c₀‖ ≤ max (max ‖c₂ * x ^ 2‖ ‖c₁ * x‖) ‖c₀‖ :=
    (Padic.nonarchimedean _ _).trans (max_le_max_right _ (Padic.nonarchimedean _ _))
  have hx2_gt1 : 1 < ‖x‖ ^ 2 := by nlinarith
  have hb2 : ‖c₂ * x ^ 2‖ ≤ ‖x‖ ^ 2 := by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hc₂
  have hb1 : ‖c₁ * x‖ ≤ ‖x‖ ^ 2 := by
    rw [norm_mul]
    have hle_x : ‖c₁‖ * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg x) hc₁
    nlinarith
  have hb0 : ‖c₀‖ ≤ ‖x‖ ^ 2 := hc₀.trans hx2_gt1.le
  have hpow : ‖x‖ ^ 4 ≤ ‖x‖ ^ 2 := by
    rw [← norm_pow, h4]
    exact hle1.trans (max_le (max_le hb2 hb1) hb0)
  nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]

private theorem padic_rst_norm_le_one_of_u_norm_le_one
    {p : ℕ} [Fact p.Prime] {W W' : WeierstrassCurve ℚ_[p]}
    [WeierstrassCurve.IsIntegral ℤ_[p] W] [WeierstrassCurve.IsIntegral ℤ_[p] W']
    {C : VariableChange ℚ_[p]} (hC : C • W = W') (hu : ‖(C.u : ℚ_[p])‖ ≤ 1) :
    ‖C.r‖ ≤ 1 ∧ ‖C.s‖ ≤ 1 ∧ ‖C.t‖ ≤ 1 := by
  have hW_int : ∀ c ∈ ([W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.b₂, W.b₄, W.b₆, W.b₈] : List ℚ_[p]),
      ‖c‖ ≤ 1 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₁_eq ℤ_[p] W⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₂_eq ℤ_[p] W⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₃_eq ℤ_[p] W⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₄_eq ℤ_[p] W⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₆_eq ℤ_[p] W⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_b₂_eq ℤ_[p] W⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_b₄_eq ℤ_[p] W⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_b₆_eq ℤ_[p] W⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_b₈_eq ℤ_[p] W⟩
  have hW'_int : ∀ c ∈ ([W'.a₂, W'.a₆, W'.b₆, W'.b₈] : List ℚ_[p]), ‖c‖ ≤ 1 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₂_eq ℤ_[p] W'⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₆_eq ℤ_[p] W'⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_b₆_eq ℤ_[p] W'⟩
    · exact (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_b₈_eq ℤ_[p] W'⟩
  have hu_ne : (C.u : ℚ_[p]) ≠ 0 := C.u.ne_zero
  have hu_inv_mul : ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (C.u : ℚ_[p]) = 1 := by
    rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ hu_ne]
  have hr_eq :
      C.r ^ 4 + (-W.b₄) * C.r ^ 2 + (-((C.u : ℚ_[p]) ^ 6 * W'.b₆ + 2 * W.b₆)) * C.r +
        (-(W.b₈ - (C.u : ℚ_[p]) ^ 8 * W'.b₈)) = 0 := by
    have hb6 : (C.u : ℚ_[p]) ^ 6 * W'.b₆ = W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂ + 4 * C.r ^ 3 := by
      rw [← hC, variableChange_b₆, Units.val_inv_eq_inv_val]
      field_simp [hu_ne]
    have hb8 : (C.u : ℚ_[p]) ^ 8 * W'.b₈ =
        W.b₈ + 3 * C.r * W.b₆ + 3 * C.r ^ 2 * W.b₄ + C.r ^ 3 * W.b₂ + 3 * C.r ^ 4 := by
      rw [← hC, variableChange_b₈, Units.val_inv_eq_inv_val]
      field_simp [hu_ne]
    rw [hb6, hb8]
    ring
  have hr_le : ‖C.r‖ ≤ 1 := by
    refine padic_norm_le_one_of_monic_deg4_no_cube ?_ ?_ ?_ hr_eq
    · rw [norm_neg]; exact hW_int W.b₄ (by simp)
    · rw [norm_neg]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_pow]
        exact mul_le_one_of_nonneg (pow_le_one₀ (norm_nonneg _) hu) (norm_nonneg _)
          (hW'_int W'.b₆ (by simp))
      · rw [norm_mul]
        exact mul_le_one_of_nonneg (Padic.norm_int_le_one 2) (norm_nonneg _)
          (hW_int W.b₆ (by simp))
    · rw [norm_neg]
      have hsub_le : ‖W.b₈ - (C.u : ℚ_[p]) ^ 8 * W'.b₈‖ ≤
          max ‖W.b₈‖ ‖-((C.u : ℚ_[p]) ^ 8 * W'.b₈)‖ := by
        simpa only [sub_eq_add_neg] using Padic.nonarchimedean W.b₈ (-((C.u : ℚ_[p]) ^ 8 * W'.b₈))
      refine hsub_le.trans (max_le (hW_int W.b₈ (by simp)) ?_)
      rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_one_of_nonneg (pow_le_one₀ (norm_nonneg _) hu) (norm_nonneg _)
        (hW'_int W'.b₈ (by simp))
  have hs_eq :
      C.s ^ 2 + W.a₁ * C.s + ((C.u : ℚ_[p]) ^ 2 * W'.a₂ - W.a₂ - 3 * C.r) = 0 := by
    have ha2 : (C.u : ℚ_[p]) ^ 2 * W'.a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
      rw [← hC, variableChange_a₂, Units.val_inv_eq_inv_val]
      field_simp [hu_ne]
    rw [ha2]
    ring
  have hs_le : ‖C.s‖ ≤ 1 := by
    refine padic_norm_le_one_of_monic_deg2 (hW_int W.a₁ (by simp)) ?_ hs_eq
    have h1 : ‖(C.u : ℚ_[p]) ^ 2 * W'.a₂ - W.a₂ - 3 * C.r‖ ≤
        max (max ‖(C.u : ℚ_[p]) ^ 2 * W'.a₂‖ ‖-W.a₂‖) ‖-(3 * C.r)‖ := by
      simpa only [sub_eq_add_neg] using
        (Padic.nonarchimedean ((C.u : ℚ_[p]) ^ 2 * W'.a₂ + -W.a₂) (-(3 * C.r))).trans
          (max_le_max_right _ (Padic.nonarchimedean _ _))
    refine h1.trans (max_le (max_le ?_ ?_) ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_one_of_nonneg (pow_le_one₀ (norm_nonneg _) hu) (norm_nonneg _)
        (hW'_int W'.a₂ (by simp))
    · rw [norm_neg]; exact hW_int W.a₂ (by simp)
    · rw [norm_neg, norm_mul]
      exact mul_le_one_of_nonneg (Padic.norm_int_le_one 3) (norm_nonneg _) hr_le
  have ht_eq :
      C.t ^ 2 + (W.a₃ + C.r * W.a₁) * C.t +
        ((C.u : ℚ_[p]) ^ 6 * W'.a₆ - W.a₆ - C.r * W.a₄ - C.r ^ 2 * W.a₂ - C.r ^ 3) = 0 := by
    have ha6 : (C.u : ℚ_[p]) ^ 6 * W'.a₆ =
        W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
      rw [← hC, variableChange_a₆, Units.val_inv_eq_inv_val]
      field_simp [hu_ne]
    rw [ha6]
    ring
  have ht_le : ‖C.t‖ ≤ 1 := by
    refine padic_norm_le_one_of_monic_deg2 ?_ ?_ ht_eq
    · refine (Padic.nonarchimedean _ _).trans (max_le (hW_int W.a₃ (by simp)) ?_)
      rw [norm_mul]; exact mul_le_one_of_nonneg hr_le (norm_nonneg _) (hW_int W.a₁ (by simp))
    · have hnorm_le : ∀ {a b : ℚ_[p]}, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a - b‖ ≤ 1 := by
        intro a b ha hb
        have h := Padic.nonarchimedean a (-b)
        rw [norm_neg] at h
        simpa only [sub_eq_add_neg] using h.trans (max_le ha hb)
      refine hnorm_le (hnorm_le (hnorm_le (hnorm_le ?_ (hW_int W.a₆ (by simp))) ?_) ?_)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr_le)
      · rw [norm_mul, norm_pow]
        exact mul_le_one_of_nonneg (pow_le_one₀ (norm_nonneg _) hu) (norm_nonneg _)
          (hW'_int W'.a₆ (by simp))
      · rw [norm_mul]; exact mul_le_one_of_nonneg hr_le (norm_nonneg _) (hW_int W.a₄ (by simp))
      · rw [norm_mul, norm_pow]
        exact mul_le_one_of_nonneg (pow_le_one₀ (norm_nonneg _) hr_le) (norm_nonneg _)
          (hW_int W.a₂ (by simp))
  exact ⟨hr_le, hs_le, ht_le⟩

private theorem isMinimal_padic_of_isIntegral_and_norm_Δ_eq
    {p : ℕ} [Fact p.Prime] {W₁ W₂ : WeierstrassCurve ℚ_[p]}
    [hmin₁ : WeierstrassCurve.IsMinimal ℤ_[p] W₁]
    [hint₂ : WeierstrassCurve.IsIntegral ℤ_[p] W₂]
    {D : VariableChange ℚ_[p]} (hD : D • W₁ = W₂)
    (hΔ : ‖W₂.Δ‖ = ‖W₁.Δ‖) :
    WeierstrassCurve.IsMinimal ℤ_[p] W₂ := by
  have hint₁ : WeierstrassCurve.IsIntegral ℤ_[p] W₁ := by
    have h1 := hmin₁.val_Δ_maximal.1
    dsimp only at h1
    rwa [one_smul] at h1
  have hv_eq : valuation_Δ_aux ℤ_[p] W₂ = valuation_Δ_aux ℤ_[p] W₁ := by
    apply Subtype.ext
    rw [valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W₂, valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W₁]
    exact (dvrValuation_padic_eq_iff_norm_eq p W₂.Δ W₁.Δ).mpr hΔ
  refine ⟨⟨by simpa only [one_smul] using hint₂, ?_⟩⟩
  intro C hintC hle
  have hintCD : WeierstrassCurve.IsIntegral ℤ_[p] ((C * D) • W₁) := by
    rwa [mul_smul, hD]
  have hle' : valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W₁) ≤
      valuation_Δ_aux ℤ_[p] ((C * D) • W₁) := by
    simpa only [one_smul, mul_smul, hD, ← hv_eq] using hle
  have hmax := hmin₁.val_Δ_maximal.2 hintCD hle'
  simpa only [one_smul, mul_smul, hD, ← hv_eq] using hmax

private theorem isMinimal_padic_of_isIntegral_and_norm_Δ_eq_one
    {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ_[p]}
    [hint : WeierstrassCurve.IsIntegral ℤ_[p] W]
    (hΔ : ‖W.Δ‖ = 1) :
    WeierstrassCurve.IsMinimal ℤ_[p] W := by
  have hv1 : (valuation_Δ_aux ℤ_[p] W).1 = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W]
    exact (dvrValuation_padic_eq_one_iff_norm_eq_one p W.Δ).mpr hΔ
  refine ⟨⟨by simpa only [one_smul] using hint, ?_⟩⟩
  intro C _ _
  change (valuation_Δ_aux ℤ_[p] (C • W)).1 ≤ (valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W)).1
  rw [one_smul, hv1]
  exact (valuation_Δ_aux ℤ_[p] (C • W)).2

private theorem isIntegral_padic_of_unit_variableChange
    {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ_[p]}
    [hint : WeierstrassCurve.IsIntegral ℤ_[p] W]
    (D : VariableChange ℚ_[p])
    (hu : ‖(D.u : ℚ_[p])‖ = 1) (hr : ‖D.r‖ ≤ 1) (hs : ‖D.s‖ ≤ 1) (ht : ‖D.t‖ ≤ 1) :
    WeierstrassCurve.IsIntegral ℤ_[p] (D • W) := by
  have hu_inv : ‖((D.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]
  have ha1_W : ‖W.a₁‖ ≤ 1 :=
    (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₁_eq ℤ_[p] W⟩
  have ha2_W : ‖W.a₂‖ ≤ 1 :=
    (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₂_eq ℤ_[p] W⟩
  have ha3_W : ‖W.a₃‖ ≤ 1 :=
    (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₃_eq ℤ_[p] W⟩
  have ha4_W : ‖W.a₄‖ ≤ 1 :=
    (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₄_eq ℤ_[p] W⟩
  have ha6_W : ‖W.a₆‖ ≤ 1 :=
    (padic_mem_range_algebraMap_iff_norm_le_one p _).mp ⟨_, integralModel_a₆_eq ℤ_[p] W⟩
  have hadd : ∀ {x y : ℚ_[p]}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun hx hy ↦
    (Padic.nonarchimedean _ _).trans (max_le hx hy)
  have hsub : ∀ {x y : ℚ_[p]}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := by
    intro x y hx hy
    have h := Padic.nonarchimedean x (-y)
    rw [norm_neg] at h
    simpa only [sub_eq_add_neg] using h.trans (max_le hx hy)
  have hmul : ∀ {x y : ℚ_[p]}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx hy ↦ by
    rw [norm_mul]; exact mul_le_one_of_nonneg hx (norm_nonneg _) hy
  have hpow : ∀ {x : ℚ_[p]} (n : ℕ), ‖x‖ ≤ 1 → ‖x ^ n‖ ≤ 1 := fun n hx ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have hint_c : ∀ k : ℤ, ‖(k : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one
  have h2 : ‖(2 : ℚ_[p])‖ ≤ 1 := by simpa using hint_c 2
  have h3 : ‖(3 : ℚ_[p])‖ ≤ 1 := by simpa using hint_c 3
  have ha₁ : ‖(D • W).a₁‖ ≤ 1 := by
    rw [variableChange_a₁]; exact hmul hu_inv (hadd ha1_W (hmul h2 hs))
  have ha₂ : ‖(D • W).a₂‖ ≤ 1 := by
    rw [variableChange_a₂]
    exact hmul (hpow 2 hu_inv)
      (hsub (hadd (hsub ha2_W (hmul hs ha1_W)) (hmul h3 hr)) (hpow 2 hs))
  have ha₃ : ‖(D • W).a₃‖ ≤ 1 := by
    rw [variableChange_a₃]
    exact hmul (hpow 3 hu_inv) (hadd (hadd ha3_W (hmul hr ha1_W)) (hmul h2 ht))
  have ha₄ : ‖(D • W).a₄‖ ≤ 1 := by
    rw [variableChange_a₄]
    exact hmul (hpow 4 hu_inv)
      (hsub (hadd (hsub (hadd (hsub ha4_W (hmul hs ha3_W)) (hmul (hmul h2 hr) ha2_W))
        (hmul (hadd ht (hmul hr hs)) ha1_W)) (hmul h3 (hpow 2 hr))) (hmul (hmul h2 hs) ht))
  have ha₆ : ‖(D • W).a₆‖ ≤ 1 := by
    rw [variableChange_a₆]
    exact hmul (hpow 6 hu_inv)
      (hsub (hsub (hsub (hadd (hadd (hadd ha6_W (hmul hr ha4_W)) (hmul (hpow 2 hr) ha2_W))
        (hpow 3 hr)) (hmul ht ha3_W)) (hpow 2 ht)) (hmul (hmul hr ht) ha1_W))
  exact WeierstrassCurve.isIntegral_of_exists_lift ℤ_[p]
    ((padic_mem_range_algebraMap_iff_norm_le_one p _).mpr ha₁)
    ((padic_mem_range_algebraMap_iff_norm_le_one p _).mpr ha₂)
    ((padic_mem_range_algebraMap_iff_norm_le_one p _).mpr ha₃)
    ((padic_mem_range_algebraMap_iff_norm_le_one p _).mpr ha₄)
    ((padic_mem_range_algebraMap_iff_norm_le_one p _).mpr ha₆)

private theorem exists_nat_chineseRemainder_prime_pow
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (e a : ℕ → ℕ) :
    ∃ N : ℕ, ∀ p ∈ S, N ≡ a p [MOD p ^ e p] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ by simp at h⟩
  | @insert p₀ S' hp₀_not ih =>
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hp₀ : p₀.Prime := hS p₀ (Finset.mem_insert_self p₀ S')
    obtain ⟨N', hN'⟩ := ih hS'
    let M' : ℕ := ∏ q ∈ S', q ^ e q
    have hcop : Nat.Coprime (p₀ ^ e p₀) M' := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hqp : p₀ ≠ q := fun heq ↦ hp₀_not (heq ▸ hq)
      exact ((hp₀.coprime_iff_not_dvd.mpr fun hdvd ↦
        hqp ((Nat.prime_dvd_prime_iff_eq hp₀ (hS' q hq)).mp hdvd)).pow (e p₀) (e q))
    let k := Nat.chineseRemainder hcop (a p₀) N'
    refine ⟨k.1, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqS'
    · exact k.2.1
    · have hdvd : q ^ e q ∣ M' := Finset.dvd_prod_of_mem (fun x ↦ x ^ e x) hqS'
      exact (k.2.2.of_dvd hdvd).trans (hN' q hqS')

private theorem padic_norm_sub_le_pow_of_modEq
    {p : ℕ} [hp_fact : Fact p.Prime] {M N : ℕ} {x : ℤ_[p]}
    (hmod : N ≡ (PadicInt.toZModPow M x).val [MOD p ^ M]) :
    ‖(N : ℚ_[p]) - (x : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ M := by
  let _ : NeZero (p ^ M) := ⟨pow_ne_zero M hp_fact.out.ne_zero⟩
  have hzmod : ((N : ℕ) : ZMod (p ^ M)) = PadicInt.toZModPow M x := by
    have h1 : ((N : ℕ) : ZMod (p ^ M)) = (((PadicInt.toZModPow M x).val : ℕ) : ZMod (p ^ M)) :=
      (ZMod.natCast_eq_natCast_iff N (PadicInt.toZModPow M x).val (p ^ M)).mpr hmod
    rw [h1, ZMod.natCast_zmod_val]
  have hmem_ker : ((N : ℤ_[p]) - x) ∈ RingHom.ker (PadicInt.toZModPow M) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hzmod, sub_self]
  rw [PadicInt.ker_toZModPow M, Ideal.mem_span_singleton] at hmem_ker
  obtain ⟨y, hy⟩ := hmem_ker
  have hcoe : (N : ℚ_[p]) - (x : ℚ_[p]) = (p : ℚ_[p]) ^ M * (y : ℚ_[p]) := by
    have h1 := congrArg Subtype.val hy
    simpa only [PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow] using h1
  rw [hcoe, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) M) y.2

private theorem padic_norm_natCast_eq_one_of_not_dvd
    {p : ℕ} [hp_fact : Fact p.Prime] {m : ℕ} (hm0 : m ≠ 0) (hndvd : ¬ p ∣ m) :
    ‖(m : ℚ_[p])‖ = 1 := by
  have hcast : (m : ℚ_[p]) = ((m : ℚ) : ℚ_[p]) := by push_cast; rfl
  have hm_rat_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hm_padic_ne : ((m : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hm_rat_ne
  rw [hcast, Padic.norm_eq_zpow_neg_valuation hm_padic_ne, Padic.valuation_ratCast]
  have hv0 : padicValRat p (m : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hndvd, Nat.cast_zero]
  rw [hv0]
  simp

private theorem rat_mul_pow_isInt {q : ℚ} {D k : ℕ} (hk : 1 ≤ k) (hdvd : q.den ∣ D) :
    ∃ n : ℤ, (n : ℚ) = (D : ℚ) ^ k * q := by
  obtain ⟨m, hm⟩ := hdvd
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  set d := q.den
  set a := q.num
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hq : q = (a : ℚ) / (d : ℚ) := (Rat.num_div_den q).symm
  refine ⟨(m : ℤ) * ((D : ℤ) ^ j) * a, ?_⟩
  rw [hq, hm]
  push_cast
  rw [pow_succ]
  field_simp [hd_ne]

private theorem baseChange_variableChange_smul
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (C : VariableChange R) (W : WeierstrassCurve R) :
    (C.baseChange S) • (W.baseChange S) = (C • W).baseChange S := by
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, VariableChange.baseChange,
    VariableChange.map, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, map_ofNat]

/-- **Existence of Global Minimal Weierstrass Models Over `ℚ`** (Tate–Néron):
Every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) admits a `ℤ`-integral Weierstrass
model `W_min = C • W` (`[W_min.IsElliptic]`) whose base change to `ℚ_[p]` is `ℤ_[p]`-minimal at
every rational prime `p`. -/
theorem exists_isGlobalMinimalModelFor (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (W_min : WeierstrassCurve ℚ) (_ : W_min.IsElliptic),
      IsGlobalMinimalModelFor W W_min := by
  -- Step 1: Clear rational denominators of `W` to obtain an initial `ℤ`-integral model `W₀`:
  let D_clear : ℕ := W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den
  have hD_pos : 0 < D_clear :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos W.a₁.pos W.a₂.pos) W.a₃.pos) W.a₄.pos)
      W.a₆.pos
  have hD_ne : (D_clear : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let C₀ : VariableChange ℚ := ⟨Units.mk0 (D_clear : ℚ)⁻¹ (inv_ne_zero hD_ne), 0, 0, 0⟩
  let W₀ : WeierstrassCurve ℚ := C₀ • W
  let _ : W₀.IsElliptic := inferInstance
  have hC₀_u_inv : ((C₀.u⁻¹ : ℚˣ) : ℚ) = (D_clear : ℚ) := by
    rw [Units.val_inv_eq_inv_val]; dsimp [C₀]; exact inv_inv _
  have hdvd₁ : W.a₁.den ∣ D_clear :=
    ⟨W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den, by dsimp [D_clear]; ring⟩
  have hdvd₂ : W.a₂.den ∣ D_clear :=
    ⟨W.a₁.den * W.a₃.den * W.a₄.den * W.a₆.den, by dsimp [D_clear]; ring⟩
  have hdvd₃ : W.a₃.den ∣ D_clear :=
    ⟨W.a₁.den * W.a₂.den * W.a₄.den * W.a₆.den, by dsimp [D_clear]; ring⟩
  have hdvd₄ : W.a₄.den ∣ D_clear :=
    ⟨W.a₁.den * W.a₂.den * W.a₃.den * W.a₆.den, by dsimp [D_clear]; ring⟩
  have hdvd₆ : W.a₆.den ∣ D_clear :=
    ⟨W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den, by dsimp [D_clear]; ring⟩
  have hint₀ : WeierstrassCurve.IsIntegral ℤ W₀ := by
    refine WeierstrassCurve.isIntegral_of_exists_lift ℤ ?_ ?_ ?_ ?_ ?_
    · dsimp [W₀]; rw [variableChange_a₁, hC₀_u_inv]; simp only [C₀, mul_zero, add_zero]
      simpa using rat_mul_pow_isInt (k := 1) le_rfl hdvd₁
    · dsimp [W₀]; rw [variableChange_a₂, hC₀_u_inv]
      simp only [C₀, zero_mul, sub_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      exact rat_mul_pow_isInt (k := 2) (by decide) hdvd₂
    · dsimp [W₀]; rw [variableChange_a₃, hC₀_u_inv]
      simp only [C₀, zero_mul, mul_zero, add_zero]
      exact rat_mul_pow_isInt (k := 3) (by decide) hdvd₃
    · dsimp [W₀]; rw [variableChange_a₄, hC₀_u_inv]
      simp only [C₀, zero_mul, mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
      exact rat_mul_pow_isInt (k := 4) (by decide) hdvd₄
    · dsimp [W₀]; rw [variableChange_a₆, hC₀_u_inv]
      simp only [C₀, zero_mul, mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0)]
      exact rat_mul_pow_isInt (k := 6) (by decide) hdvd₆
  let _ : WeierstrassCurve.IsIntegral ℤ W₀ := hint₀
  let Δ₀ : ℤ := (WeierstrassCurve.integralModel ℤ W₀).Δ
  have hΔ₀_eq : (Δ₀ : ℚ) = W₀.Δ := integralModel_Δ_eq ℤ W₀
  have hW₀_Δ_ne : W₀.Δ ≠ 0 := W₀.isUnit_Δ.ne_zero
  have hΔ₀_ne : Δ₀ ≠ 0 := fun h0 ↦ hW₀_Δ_ne (by rw [← hΔ₀_eq, h0, Int.cast_zero])
  -- Step 2: Extract local minimal models at the finitely many primes `p ∈ S` dividing `|Δ₀|`:
  let S : Finset ℕ := Δ₀.natAbs.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  have hloc : ∀ (p : ℕ) (hp : p ∈ S),
      letI : Fact p.Prime := ⟨hS_prime p hp⟩
      ∃ (e_p : ℕ) (r_p s_p t_p : ℤ_[p]),
        let u_p : ℚ_[p]ˣ :=
          Units.mk0 ((p : ℚ_[p]) ^ e_p)
            (pow_ne_zero e_p (Nat.cast_ne_zero.mpr (hS_prime p hp).ne_zero))
        let C'_p : VariableChange ℚ_[p] := ⟨u_p, (r_p : ℚ_[p]), (s_p : ℚ_[p]), (t_p : ℚ_[p])⟩
        WeierstrassCurve.IsMinimal ℤ_[p] (C'_p • (W₀.baseChange ℚ_[p])) := by
    intro p hpS
    let _ : Fact p.Prime := ⟨hS_prime p hpS⟩
    have hint_p : WeierstrassCurve.IsIntegral ℤ_[p] (W₀.baseChange ℚ_[p]) :=
      (isIntegral_int_iff_forall_padic W₀).mp hint₀ p
    let _ : WeierstrassCurve.IsIntegral ℤ_[p] (W₀.baseChange ℚ_[p]) := hint_p
    obtain ⟨C_p, hmin_p⟩ := WeierstrassCurve.exists_isMinimal ℤ_[p] (W₀.baseChange ℚ_[p])
    let W_p := C_p • (W₀.baseChange ℚ_[p])
    let _ : WeierstrassCurve.IsMinimal ℤ_[p] W_p := hmin_p
    have hint_Wp : WeierstrassCurve.IsIntegral ℤ_[p] W_p := by
      have h1 := hmin_p.val_Δ_maximal.1; dsimp only at h1; rwa [one_smul] at h1
    let _ : WeierstrassCurve.IsIntegral ℤ_[p] W_p := hint_Wp
    have hΔ_le : ‖(W₀.baseChange ℚ_[p]).Δ‖ ≤ ‖W_p.Δ‖ := by
      have hinv : C_p⁻¹ • W_p = W₀.baseChange ℚ_[p] := inv_smul_smul C_p _
      have hint_inv : WeierstrassCurve.IsIntegral ℤ_[p] (C_p⁻¹ • W_p) := hinv.symm ▸ hint_p
      have hv_le : valuation_Δ_aux ℤ_[p] (C_p⁻¹ • W_p) ≤
          valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_p) := by
        by_contra hnot
        have hlt := lt_of_not_ge hnot
        exact hlt.ne (le_antisymm hlt.le (hmin_p.val_Δ_maximal.2 hint_inv hlt.le))
      rw [hinv, one_smul] at hv_le
      have hv_val : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (W₀.baseChange ℚ_[p]).Δ ≤
          valuation ℚ_[p] (maximalIdeal ℤ_[p]) W_p.Δ := by
        have h1 : (valuation_Δ_aux ℤ_[p] (W₀.baseChange ℚ_[p])).1 ≤
            (valuation_Δ_aux ℤ_[p] W_p).1 := hv_le
        rwa [valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (W₀.baseChange ℚ_[p]),
          valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W_p] at h1
      exact (dvrValuation_padic_le_iff_norm_le p _ _).mp hv_val
    have hW₀p_Δ_ne : (W₀.baseChange ℚ_[p]).Δ ≠ 0 := by
      change ((W₀.map (algebraMap ℚ ℚ_[p])).Δ) ≠ 0
      rw [WeierstrassCurve.map_Δ]
      exact fun h ↦ hW₀_Δ_ne ((algebraMap ℚ ℚ_[p]).injective (h.trans (map_zero _).symm))
    have hW₀p_Δ_pos : 0 < ‖(W₀.baseChange ℚ_[p]).Δ‖ := norm_pos_iff.mpr hW₀p_Δ_ne
    have hu_norm_le : ‖(C_p.u : ℚ_[p])‖ ≤ 1 := by
      have hΔ_rel : ‖W_p.Δ‖ = ‖(C_p.u : ℚ_[p])‖⁻¹ ^ 12 * ‖(W₀.baseChange ℚ_[p]).Δ‖ := by
        dsimp [W_p]
        rw [variableChange_Δ, norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv]
      rw [hΔ_rel] at hΔ_le
      have h1le_pow : 1 ≤ ‖(C_p.u : ℚ_[p])‖⁻¹ ^ 12 := by
        have hm : 1 * ‖(W₀.baseChange ℚ_[p]).Δ‖ ≤
            ‖(C_p.u : ℚ_[p])‖⁻¹ ^ 12 * ‖(W₀.baseChange ℚ_[p]).Δ‖ := by linarith
        exact le_of_mul_le_mul_right hm hW₀p_Δ_pos
      by_contra hgt
      have h1lt : 1 < ‖(C_p.u : ℚ_[p])‖ := lt_of_not_ge hgt
      have hinv_lt1 : ‖(C_p.u : ℚ_[p])‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1lt
      have hpow_lt1 : ‖(C_p.u : ℚ_[p])‖⁻¹ ^ 12 < 1 ^ 12 :=
        pow_lt_pow_left₀ hinv_lt1 (inv_nonneg.mpr (norm_nonneg _)) (by decide : 12 ≠ 0)
      linarith
    have hu_ne : (C_p.u : ℚ_[p]) ≠ 0 := C_p.u.ne_zero
    have hval_nonneg : 0 ≤ Padic.valuation (C_p.u : ℚ_[p]) := by
      rw [Padic.norm_eq_zpow_neg_valuation hu_ne] at hu_norm_le
      by_contra hneg
      have h1lt_p : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hS_prime p hpS).one_lt
      have hgt1 : 1 < (p : ℝ) ^ (-Padic.valuation (C_p.u : ℚ_[p])) :=
        one_lt_zpow₀ h1lt_p (by omega)
      linarith
    let e_p : ℕ := (Padic.valuation (C_p.u : ℚ_[p])).toNat
    have he_p : (e_p : ℤ) = Padic.valuation (C_p.u : ℚ_[p]) :=
      Int.toNat_of_nonneg hval_nonneg
    have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (hS_prime p hpS).ne_zero
    have hpow_norm : ‖(p : ℚ_[p]) ^ e_p‖ = ‖(C_p.u : ℚ_[p])‖ := by
      rw [norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hu_ne, ← he_p,
        zpow_neg, zpow_natCast, inv_pow]
    let v_inv : ℚ_[p] := (p : ℚ_[p]) ^ e_p / (C_p.u : ℚ_[p])
    have hv_inv_norm : ‖v_inv‖ = 1 := by
      dsimp [v_inv]; rw [norm_div, hpow_norm, div_self (norm_pos_iff.mpr hu_ne).ne']
    have hv_inv_ne : v_inv ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_inv_norm; norm_num at hv_inv_norm
    let U_v : VariableChange ℚ_[p] := ⟨Units.mk0 v_inv hv_inv_ne, 0, 0, 0⟩
    let C'_p : VariableChange ℚ_[p] := U_v * C_p
    have hC'_u : (C'_p.u : ℚ_[p]) = (p : ℚ_[p]) ^ e_p := by
      dsimp [C'_p, U_v]
      rw [VariableChange.mul_def]
      dsimp [v_inv]
      exact div_mul_cancel₀ _ hu_ne
    have hint_W'p : WeierstrassCurve.IsIntegral ℤ_[p] (U_v • W_p) :=
      isIntegral_padic_of_unit_variableChange U_v hv_inv_norm (by simp [U_v]) (by simp [U_v])
        (by simp [U_v])
    have hsmul_eq : U_v • W_p = C'_p • (W₀.baseChange ℚ_[p]) := (mul_smul U_v C_p _).symm
    let _ : WeierstrassCurve.IsIntegral ℤ_[p] (C'_p • (W₀.baseChange ℚ_[p])) :=
      hsmul_eq ▸ hint_W'p
    have hΔ_eq' : ‖(C'_p • (W₀.baseChange ℚ_[p])).Δ‖ = ‖W_p.Δ‖ := by
      rw [← hsmul_eq, variableChange_Δ, norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv]
      dsimp [U_v]; rw [hv_inv_norm]; simp
    have hmin_W'p : WeierstrassCurve.IsMinimal ℤ_[p] (C'_p • (W₀.baseChange ℚ_[p])) :=
      isMinimal_padic_of_isIntegral_and_norm_Δ_eq hsmul_eq hΔ_eq'
    have hu'_le1 : ‖(C'_p.u : ℚ_[p])‖ ≤ 1 := by
      rw [hC'_u, hpow_norm]; exact hu_norm_le
    obtain ⟨hr_le, hs_le, ht_le⟩ :=
      padic_rst_norm_le_one_of_u_norm_le_one (rfl : C'_p • (W₀.baseChange ℚ_[p]) = _) hu'_le1
    have hC'_eta :
        (⟨Units.mk0 ((p : ℚ_[p]) ^ e_p) (pow_ne_zero e_p hp_ne),
          ((⟨C'_p.r, hr_le⟩ : ℤ_[p]) : ℚ_[p]),
          ((⟨C'_p.s, hs_le⟩ : ℤ_[p]) : ℚ_[p]),
          ((⟨C'_p.t, ht_le⟩ : ℤ_[p]) : ℚ_[p])⟩ : VariableChange ℚ_[p]) = C'_p := by
      revert hr_le hs_le ht_le hC'_u
      cases C'_p with
      | mk u r s t =>
        intro hC'_u _ _ _
        simp only [VariableChange.mk.injEq, and_true]
        exact Units.ext hC'_u.symm
    refine ⟨e_p, ⟨C'_p.r, hr_le⟩, ⟨C'_p.s, hs_le⟩, ⟨C'_p.t, ht_le⟩, ?_⟩
    simpa only [hC'_eta] using hmin_W'p
  -- Step 3: Assemble global CRT variable change `C_glob : VariableChange ℚ`:
  let e_fn : ℕ → ℕ := fun p ↦
    if hp : p ∈ S then
      letI : Fact p.Prime := ⟨hS_prime p hp⟩
      (hloc p hp).choose
    else 0
  let r_loc : ∀ p (hp : p ∈ S), @PadicInt p ⟨hS_prime p hp⟩ := fun p hp ↦
    letI : Fact p.Prime := ⟨hS_prime p hp⟩
    (hloc p hp).choose_spec.choose
  let s_loc : ∀ p (hp : p ∈ S), @PadicInt p ⟨hS_prime p hp⟩ := fun p hp ↦
    letI : Fact p.Prime := ⟨hS_prime p hp⟩
    (hloc p hp).choose_spec.choose_spec.choose
  let t_loc : ∀ p (hp : p ∈ S), @PadicInt p ⟨hS_prime p hp⟩ := fun p hp ↦
    letI : Fact p.Prime := ⟨hS_prime p hp⟩
    (hloc p hp).choose_spec.choose_spec.choose_spec.choose
  let ar_fn : ℕ → ℕ := fun p ↦
    if hp : p ∈ S then
      letI : Fact p.Prime := ⟨hS_prime p hp⟩
      (PadicInt.toZModPow (3 * e_fn p) (r_loc p hp)).val
    else 0
  let as_fn : ℕ → ℕ := fun p ↦
    if hp : p ∈ S then
      letI : Fact p.Prime := ⟨hS_prime p hp⟩
      (PadicInt.toZModPow (3 * e_fn p) (s_loc p hp)).val
    else 0
  let at_fn : ℕ → ℕ := fun p ↦
    if hp : p ∈ S then
      letI : Fact p.Prime := ⟨hS_prime p hp⟩
      (PadicInt.toZModPow (3 * e_fn p) (t_loc p hp)).val
    else 0
  obtain ⟨r_N, hr_N⟩ := exists_nat_chineseRemainder_prime_pow S hS_prime (fun p ↦ 3 * e_fn p) ar_fn
  obtain ⟨s_N, hs_N⟩ := exists_nat_chineseRemainder_prime_pow S hS_prime (fun p ↦ 3 * e_fn p) as_fn
  obtain ⟨t_N, ht_N⟩ := exists_nat_chineseRemainder_prime_pow S hS_prime (fun p ↦ 3 * e_fn p) at_fn
  let U_nat : ℕ := ∏ p ∈ S, p ^ e_fn p
  have hU_pos : 0 < U_nat :=
    Finset.prod_pos fun p hp ↦ Nat.pos_of_ne_zero (pow_ne_zero _ (hS_prime p hp).ne_zero)
  let C_glob : VariableChange ℚ :=
    ⟨Units.mk0 (U_nat : ℚ) (Nat.cast_ne_zero.mpr hU_pos.ne'),
      (r_N : ℚ), (s_N : ℚ), (t_N : ℚ)⟩
  let W_min : WeierstrassCurve ℚ := C_glob • W₀
  let _ : W_min.IsElliptic := inferInstance
  -- Step 4: Verify `IsMinimal ℤ_[p] (W_min.baseChange ℚ_[p])` at every prime `p`:
  have hmin_all : ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.IsMinimal ℤ_[p] (W_min.baseChange ℚ_[p]) := by
    intro p hp_fact
    have hbc_eq : W_min.baseChange ℚ_[p] =
        (C_glob.baseChange ℚ_[p]) • (W₀.baseChange ℚ_[p]) :=
      (baseChange_variableChange_smul C_glob W₀).symm
    by_cases hpS : p ∈ S
    · have he_def : e_fn p =
          (letI : Fact p.Prime := ⟨hS_prime p hpS⟩; (hloc p hpS).choose) := by
        simp [e_fn, hpS]
      have hmin_loc := (hloc p hpS).choose_spec.choose_spec.choose_spec.choose_spec
      let u_p : ℚ_[p]ˣ :=
        Units.mk0 ((p : ℚ_[p]) ^ e_fn p)
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_fact.out.ne_zero))
      let C'_p : VariableChange ℚ_[p] :=
        ⟨u_p, ((r_loc p hpS : ℤ_[p]) : ℚ_[p]),
          ((s_loc p hpS : ℤ_[p]) : ℚ_[p]), ((t_loc p hpS : ℤ_[p]) : ℚ_[p])⟩
      have hmin_C' : WeierstrassCurve.IsMinimal ℤ_[p] (C'_p • (W₀.baseChange ℚ_[p])) := by
        have hfact_eq : (⟨hS_prime p hpS⟩ : Fact p.Prime) = hp_fact := Subsingleton.elim _ _
        subst hfact_eq
        simpa only [C'_p, u_p, he_def, r_loc, s_loc, t_loc] using hmin_loc
      let _ : WeierstrassCurve.IsMinimal ℤ_[p] (C'_p • (W₀.baseChange ℚ_[p])) := hmin_C'
      have hint_C' : WeierstrassCurve.IsIntegral ℤ_[p] (C'_p • (W₀.baseChange ℚ_[p])) := by
        have h1 := hmin_C'.val_Δ_maximal.1; dsimp only at h1; rwa [one_smul] at h1
      let _ : WeierstrassCurve.IsIntegral ℤ_[p] (C'_p • (W₀.baseChange ℚ_[p])) := hint_C'
      let u_D_nat : ℕ := ∏ q ∈ S.erase p, q ^ e_fn q
      have hU_split : u_D_nat * p ^ e_fn p = U_nat :=
        Finset.prod_erase_mul S (fun q ↦ q ^ e_fn q) hpS
      have hu_D_pos : 0 < u_D_nat :=
        Finset.prod_pos fun q hq ↦
          Nat.pos_of_ne_zero (pow_ne_zero _ (hS_prime q (Finset.mem_of_mem_erase hq)).ne_zero)
      have hp_ndvd_uD : ¬ p ∣ u_D_nat := by
        intro hdvd
        obtain ⟨q, hq_er, hdvd_q⟩ := hp_fact.out.prime.exists_mem_finset_dvd hdvd
        have hp_dvd_q : p ∣ q := hp_fact.out.dvd_of_dvd_pow hdvd_q
        have hpq : p = q :=
          (Nat.prime_dvd_prime_iff_eq hp_fact.out (hS_prime q (Finset.mem_of_mem_erase hq_er))).mp
            hp_dvd_q
        exact (Finset.mem_erase.mp hq_er).1 hpq.symm
      have hu_D_norm : ‖(u_D_nat : ℚ_[p])‖ = 1 :=
        padic_norm_natCast_eq_one_of_not_dvd hu_D_pos.ne' hp_ndvd_uD
      have hu_D_ne : (u_D_nat : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hu_D_pos.ne'
      have hp_pow_ne : ((p : ℚ_[p]) ^ e_fn p) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_fact.out.ne_zero)
      have hp_norm_pos : 0 < ‖(p : ℚ_[p])‖ :=
        norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp_fact.out.ne_zero)
      have hp_norm_le1 : ‖(p : ℚ_[p])‖ ≤ 1 := by
        simpa using (Padic.norm_int_le_one (p : ℤ) : ‖((p : ℤ) : ℚ_[p])‖ ≤ 1)
      let r_D : ℚ_[p] :=
        ((r_N : ℚ_[p]) - ((r_loc p hpS : ℤ_[p]) : ℚ_[p])) / ((p : ℚ_[p]) ^ e_fn p) ^ 2
      let s_D : ℚ_[p] :=
        ((s_N : ℚ_[p]) - ((s_loc p hpS : ℤ_[p]) : ℚ_[p])) / ((p : ℚ_[p]) ^ e_fn p)
      let t_D : ℚ_[p] :=
        (((t_N : ℚ_[p]) - ((t_loc p hpS : ℤ_[p]) : ℚ_[p])) -
          ((r_N : ℚ_[p]) - ((r_loc p hpS : ℤ_[p]) : ℚ_[p])) * ((s_loc p hpS : ℤ_[p]) : ℚ_[p])) /
          ((p : ℚ_[p]) ^ e_fn p) ^ 3
      have hr_diff : ‖(r_N : ℚ_[p]) - ((r_loc p hpS : ℤ_[p]) : ℚ_[p])‖ ≤
          ‖(p : ℚ_[p])‖ ^ (3 * e_fn p) := by
        have hm := hr_N p hpS
        have har : ar_fn p = (PadicInt.toZModPow (3 * e_fn p) (r_loc p hpS)).val := by
          simp [ar_fn, hpS]
        rw [har] at hm
        exact padic_norm_sub_le_pow_of_modEq hm
      have hs_diff : ‖(s_N : ℚ_[p]) - ((s_loc p hpS : ℤ_[p]) : ℚ_[p])‖ ≤
          ‖(p : ℚ_[p])‖ ^ (3 * e_fn p) := by
        have hm := hs_N p hpS
        have has : as_fn p = (PadicInt.toZModPow (3 * e_fn p) (s_loc p hpS)).val := by
          simp [as_fn, hpS]
        rw [has] at hm
        exact padic_norm_sub_le_pow_of_modEq hm
      have ht_diff : ‖(t_N : ℚ_[p]) - ((t_loc p hpS : ℤ_[p]) : ℚ_[p])‖ ≤
          ‖(p : ℚ_[p])‖ ^ (3 * e_fn p) := by
        have hm := ht_N p hpS
        have hat : at_fn p = (PadicInt.toZModPow (3 * e_fn p) (t_loc p hpS)).val := by
          simp [at_fn, hpS]
        rw [hat] at hm
        exact padic_norm_sub_le_pow_of_modEq hm
      have hr_D_le1 : ‖r_D‖ ≤ 1 := by
        dsimp [r_D]
        rw [norm_div, norm_pow, norm_pow, ← pow_mul, mul_comm (e_fn p) 2]
        rw [div_le_one₀ (pow_pos hp_norm_pos _)]
        exact hr_diff.trans (pow_le_pow_of_le_one hp_norm_pos.le hp_norm_le1 (by omega))
      have hs_D_le1 : ‖s_D‖ ≤ 1 := by
        dsimp [s_D]
        rw [norm_div, norm_pow, div_le_one₀ (pow_pos hp_norm_pos _)]
        exact hs_diff.trans (pow_le_pow_of_le_one hp_norm_pos.le hp_norm_le1 (by omega))
      have ht_D_le1 : ‖t_D‖ ≤ 1 := by
        dsimp [t_D]
        rw [norm_div, norm_pow, norm_pow, ← pow_mul, mul_comm (e_fn p) 3,
          div_le_one₀ (pow_pos hp_norm_pos _)]
        have hsub_max :
            ‖((t_N : ℚ_[p]) - ((t_loc p hpS : ℤ_[p]) : ℚ_[p])) -
              ((r_N : ℚ_[p]) - ((r_loc p hpS : ℤ_[p]) : ℚ_[p])) *
                ((s_loc p hpS : ℤ_[p]) : ℚ_[p])‖ ≤
            max ‖(t_N : ℚ_[p]) - ((t_loc p hpS : ℤ_[p]) : ℚ_[p])‖
              ‖-((r_N : ℚ_[p]) - ((r_loc p hpS : ℤ_[p]) : ℚ_[p])) *
                ((s_loc p hpS : ℤ_[p]) : ℚ_[p])‖ := by
          simpa only [sub_eq_add_neg, neg_mul] using
            Padic.nonarchimedean ((t_N : ℚ_[p]) - ((t_loc p hpS : ℤ_[p]) : ℚ_[p]))
              (-(((r_N : ℚ_[p]) - ((r_loc p hpS : ℤ_[p]) : ℚ_[p])) *
                ((s_loc p hpS : ℤ_[p]) : ℚ_[p])))
        refine hsub_max.trans (max_le ht_diff ?_)
        rw [norm_mul, norm_neg]
        exact (mul_le_of_le_one_right (norm_nonneg _) (s_loc p hpS).2).trans hr_diff
      let D_p : VariableChange ℚ_[p] := ⟨Units.mk0 (u_D_nat : ℚ_[p]) hu_D_ne, r_D, s_D, t_D⟩
      have hD_mul : D_p * C'_p = C_glob.baseChange ℚ_[p] := by
        rw [VariableChange.mul_def]
        dsimp [D_p, C'_p, u_p, C_glob, VariableChange.baseChange, VariableChange.map]
        congr 1
        · apply Units.ext
          change (u_D_nat : ℚ_[p]) * (p : ℚ_[p]) ^ e_fn p = algebraMap ℚ ℚ_[p] (U_nat : ℚ)
          have h1 : (u_D_nat : ℚ_[p]) * (p : ℚ_[p]) ^ e_fn p =
              ((u_D_nat * p ^ e_fn p : ℕ) : ℚ_[p]) := by push_cast; rfl
          rw [h1, hU_split]
          simp
        · dsimp [r_D]
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hp_pow_ne)]
          simp
        · dsimp [s_D]
          rw [mul_div_cancel₀ _ hp_pow_ne]
          simp
        · dsimp [t_D, r_D]
          rw [div_mul_cancel₀ _ (pow_ne_zero 3 hp_pow_ne)]
          have hr_mul :
              ((r_N : ℚ_[p]) - ↑(r_loc p hpS)) / ((p : ℚ_[p]) ^ e_fn p) ^ 2 *
                ↑(s_loc p hpS) * ((p : ℚ_[p]) ^ e_fn p) ^ 2 =
              ((r_N : ℚ_[p]) - ↑(r_loc p hpS)) * ↑(s_loc p hpS) := by
            field_simp [hp_pow_ne]
          rw [hr_mul]
          simp
      have hD_smul : D_p • (C'_p • (W₀.baseChange ℚ_[p])) = W_min.baseChange ℚ_[p] := by
        rw [← mul_smul, hD_mul, ← hbc_eq]
      have hint_min_p : WeierstrassCurve.IsIntegral ℤ_[p] (W_min.baseChange ℚ_[p]) := by
        rw [← hD_smul]
        exact isIntegral_padic_of_unit_variableChange D_p hu_D_norm hr_D_le1 hs_D_le1 ht_D_le1
      let _ : WeierstrassCurve.IsIntegral ℤ_[p] (W_min.baseChange ℚ_[p]) := hint_min_p
      have hΔ_min_eq : ‖(W_min.baseChange ℚ_[p]).Δ‖ = ‖(C'_p • (W₀.baseChange ℚ_[p])).Δ‖ := by
        rw [← hD_smul, variableChange_Δ, norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv]
        dsimp [D_p]; rw [hu_D_norm]; simp
      exact isMinimal_padic_of_isIntegral_and_norm_Δ_eq hD_smul hΔ_min_eq
    · -- Good-discriminant prime `p ∉ S` (`¬ p ∣ Δ₀.natAbs`):
      have hint_p : WeierstrassCurve.IsIntegral ℤ_[p] (W₀.baseChange ℚ_[p]) :=
        (isIntegral_int_iff_forall_padic W₀).mp hint₀ p
      let _ : WeierstrassCurve.IsIntegral ℤ_[p] (W₀.baseChange ℚ_[p]) := hint_p
      have hp_ndvd_U : ¬ p ∣ U_nat := by
        intro hdvd
        obtain ⟨q, hqS, hdvd_q⟩ := hp_fact.out.prime.exists_mem_finset_dvd hdvd
        have hp_dvd_q : p ∣ q := hp_fact.out.dvd_of_dvd_pow hdvd_q
        have hpq : p = q :=
          (Nat.prime_dvd_prime_iff_eq hp_fact.out (hS_prime q hqS)).mp hp_dvd_q
        exact hpS (hpq ▸ hqS)
      have hU_norm : ‖((C_glob.baseChange ℚ_[p]).u : ℚ_[p])‖ = 1 := by
        change ‖(algebraMap ℚ ℚ_[p] (U_nat : ℚ))‖ = 1
        have hc : algebraMap ℚ ℚ_[p] (U_nat : ℚ) = (U_nat : ℚ_[p]) := by simp
        rw [hc]
        exact padic_norm_natCast_eq_one_of_not_dvd hU_pos.ne' hp_ndvd_U
      have hint_min_p : WeierstrassCurve.IsIntegral ℤ_[p] (W_min.baseChange ℚ_[p]) := by
        rw [hbc_eq]
        refine isIntegral_padic_of_unit_variableChange (C_glob.baseChange ℚ_[p]) hU_norm ?_ ?_ ?_
        · change ‖(algebraMap ℚ ℚ_[p] (r_N : ℚ))‖ ≤ 1
          simpa using Padic.norm_int_le_one (r_N : ℤ)
        · change ‖(algebraMap ℚ ℚ_[p] (s_N : ℚ))‖ ≤ 1
          simpa using Padic.norm_int_le_one (s_N : ℤ)
        · change ‖(algebraMap ℚ ℚ_[p] (t_N : ℚ))‖ ≤ 1
          simpa using Padic.norm_int_le_one (t_N : ℤ)
      let _ : WeierstrassCurve.IsIntegral ℤ_[p] (W_min.baseChange ℚ_[p]) := hint_min_p
      have hp_ndvd_Δ₀ : ¬ p ∣ Δ₀.natAbs := by
        intro hdvd
        exact hpS (Nat.mem_primeFactors.mpr ⟨hp_fact.out, hdvd, Int.natAbs_ne_zero.mpr hΔ₀_ne⟩)
      have hΔ₀_norm1 : ‖(W₀.baseChange ℚ_[p]).Δ‖ = 1 := by
        change ‖(W₀.map (algebraMap ℚ ℚ_[p])).Δ‖ = 1
        rw [WeierstrassCurve.map_Δ, ← hΔ₀_eq]
        set N_abs : ℕ := Δ₀.natAbs
        have hN_eq : Δ₀ = (N_abs : ℤ) ∨ Δ₀ = -(N_abs : ℤ) := Int.natAbs_eq Δ₀
        have habs_norm : ‖(algebraMap ℚ ℚ_[p] (Δ₀ : ℚ))‖ = ‖(N_abs : ℚ_[p])‖ := by
          have hc : algebraMap ℚ ℚ_[p] (Δ₀ : ℚ) = (Δ₀ : ℚ_[p]) := by simp
          rw [hc]
          rcases hN_eq with hpos | hneg
          · rw [hpos]; push_cast; rfl
          · rw [hneg]; push_cast; rw [norm_neg]
        rw [habs_norm]
        exact padic_norm_natCast_eq_one_of_not_dvd (Int.natAbs_ne_zero.mpr hΔ₀_ne) hp_ndvd_Δ₀
      have hΔ_min_norm1 : ‖(W_min.baseChange ℚ_[p]).Δ‖ = 1 := by
        rw [hbc_eq, variableChange_Δ, norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv,
          hU_norm, hΔ₀_norm1]
        simp
      exact isMinimal_padic_of_isIntegral_and_norm_Δ_eq_one hΔ_min_norm1
  have hint_Z : WeierstrassCurve.IsIntegral ℤ W_min :=
    (isIntegral_int_iff_forall_padic W_min).mpr fun p _ ↦ by
      have h1 := (hmin_all p).val_Δ_maximal.1; dsimp only at h1; rwa [one_smul] at h1
  refine ⟨W_min, inferInstance, ⟨⟨C_glob * C₀, ?_⟩, hint_Z, hmin_all⟩⟩
  rw [mul_smul]

/-- **Uniqueness of Global Minimal Weierstrass Models up to `VariableChange ℤ` (`|u| = 1`)**:
Any rational change of variables `C : VariableChange ℚ` carrying one global minimal Weierstrass
model `W₁` (`[W₁.IsElliptic]`) to another global minimal Weierstrass model `W₂ = C • W₁` satisfies
`|(C.u : ℚ)| = 1` (`W₂.Δ = W₁.Δ`) and lifts to an integral variable change `C_Z : VariableChange ℤ`
with `C_Z.baseChange ℚ = C`. -/
theorem exists_int_variableChange_of_isGlobalMinimalModel
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic]
    (h₁ : IsGlobalMinimalModel W₁) (h₂ : IsGlobalMinimalModel W₂)
    {C : VariableChange ℚ} (hC : C • W₁ = W₂) :
    |(C.u : ℚ)| = 1 ∧ ∃ C_Z : VariableChange ℤ, C_Z.baseChange ℚ = C := by
  have hW₁_Δ_ne : W₁.Δ ≠ 0 := W₁.isUnit_Δ.ne_zero
  have hu_padic_norm1 : ∀ (p : ℕ) [Fact p.Prime], ‖((C.u : ℚ) : ℚ_[p])‖ = 1 := by
    intro p _
    let _ : WeierstrassCurve.IsMinimal ℤ_[p] (W₁.baseChange ℚ_[p]) := h₁.2 p
    let _ : WeierstrassCurve.IsMinimal ℤ_[p] (W₂.baseChange ℚ_[p]) := h₂.2 p
    have hint₁ : WeierstrassCurve.IsIntegral ℤ_[p] (W₁.baseChange ℚ_[p]) :=
      (isIntegral_int_iff_forall_padic W₁).mp h₁.1 p
    have hint₂ : WeierstrassCurve.IsIntegral ℤ_[p] (W₂.baseChange ℚ_[p]) :=
      (isIntegral_int_iff_forall_padic W₂).mp h₂.1 p
    let _ := hint₁; let _ := hint₂
    let C_p := C.baseChange ℚ_[p]
    have hCp : C_p • (W₁.baseChange ℚ_[p]) = W₂.baseChange ℚ_[p] := by
      rw [baseChange_variableChange_smul, hC]
    have hCp_inv : C_p⁻¹ • (W₂.baseChange ℚ_[p]) = W₁.baseChange ℚ_[p] := by
      rw [← hCp, inv_smul_smul]
    have hle1 : valuation_Δ_aux ℤ_[p] (W₂.baseChange ℚ_[p]) ≤
        valuation_Δ_aux ℤ_[p] (W₁.baseChange ℚ_[p]) := by
      have hint_C : WeierstrassCurve.IsIntegral ℤ_[p] (C_p • (W₁.baseChange ℚ_[p])) :=
        hCp.symm ▸ hint₂
      by_contra hnot
      have hlt : valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • (W₁.baseChange ℚ_[p])) <
          valuation_Δ_aux ℤ_[p] (C_p • (W₁.baseChange ℚ_[p])) := by
        simpa only [one_smul, hCp] using lt_of_not_ge hnot
      exact hlt.ne (le_antisymm hlt.le ((h₁.2 p).val_Δ_maximal.2 hint_C hlt.le))
    have hle2 : valuation_Δ_aux ℤ_[p] (W₁.baseChange ℚ_[p]) ≤
        valuation_Δ_aux ℤ_[p] (W₂.baseChange ℚ_[p]) := by
      have hint_inv : WeierstrassCurve.IsIntegral ℤ_[p] (C_p⁻¹ • (W₂.baseChange ℚ_[p])) :=
        hCp_inv.symm ▸ hint₁
      by_contra hnot
      have hlt : valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • (W₂.baseChange ℚ_[p])) <
          valuation_Δ_aux ℤ_[p] (C_p⁻¹ • (W₂.baseChange ℚ_[p])) := by
        simpa only [one_smul, hCp_inv] using lt_of_not_ge hnot
      exact hlt.ne (le_antisymm hlt.le ((h₂.2 p).val_Δ_maximal.2 hint_inv hlt.le))
    have hv_eq : valuation_Δ_aux ℤ_[p] (W₂.baseChange ℚ_[p]) =
        valuation_Δ_aux ℤ_[p] (W₁.baseChange ℚ_[p]) := le_antisymm hle1 hle2
    have hnorm_Δ_eq : ‖(W₂.baseChange ℚ_[p]).Δ‖ = ‖(W₁.baseChange ℚ_[p]).Δ‖ := by
      have h1 := congrArg Subtype.val hv_eq
      rw [valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (W₂.baseChange ℚ_[p]),
        valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (W₁.baseChange ℚ_[p])] at h1
      exact (dvrValuation_padic_eq_iff_norm_eq p _ _).mp h1
    have hΔ₁_pos : 0 < ‖(W₁.baseChange ℚ_[p]).Δ‖ := by
      apply norm_pos_iff.mpr
      change (W₁.map (algebraMap ℚ ℚ_[p])).Δ ≠ 0
      rw [WeierstrassCurve.map_Δ]
      exact fun h ↦ hW₁_Δ_ne ((algebraMap ℚ ℚ_[p]).injective (h.trans (map_zero _).symm))
    rw [← hCp, variableChange_Δ, norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv] at hnorm_Δ_eq
    have hpow1 : ‖(C_p.u : ℚ_[p])‖⁻¹ ^ 12 = 1 :=
      mul_right_cancel₀ hΔ₁_pos.ne' (hnorm_Δ_eq.trans (one_mul _).symm)
    have hu_pos : 0 < ‖(C_p.u : ℚ_[p])‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr C_p.u.ne_zero)
    have hinv1 : ‖(C_p.u : ℚ_[p])‖⁻¹ = 1 := by
      rcases lt_trichotomy (‖(C_p.u : ℚ_[p])‖⁻¹) 1 with hlt | heq | hgt
      · have hp12 := pow_lt_pow_left₀ hlt hu_pos.le (by decide : 12 ≠ 0)
        linarith
      · exact heq
      · have hp12 := pow_lt_pow_left₀ hgt zero_le_one (by decide : 12 ≠ 0)
        linarith
    have hu1 : ‖(C_p.u : ℚ_[p])‖ = 1 := inv_eq_one.mp hinv1
    simpa [C_p, VariableChange.baseChange, VariableChange.map] using hu1
  obtain ⟨u_Z, hu_Z⟩ : ∃ n : ℤ, (n : ℚ) = (C.u : ℚ) :=
    (rat_mem_range_int_iff_forall_padic_norm_le_one (C.u : ℚ)).mpr
      (fun p _ ↦ (hu_padic_norm1 p).le)
  obtain ⟨u_inv_Z, hu_inv_Z⟩ : ∃ n : ℤ, (n : ℚ) = ((C.u⁻¹ : ℚˣ) : ℚ) :=
    (rat_mem_range_int_iff_forall_padic_norm_le_one ((C.u⁻¹ : ℚˣ) : ℚ)).mpr (fun p _ ↦ by
      rw [Units.val_inv_eq_inv_val, Rat.cast_inv, norm_inv, hu_padic_norm1 p, inv_one])
  have hu_mul_Z : u_Z * u_inv_Z = 1 := by
    have hq : ((u_Z * u_inv_Z : ℤ) : ℚ) = (1 : ℚ) := by
      push_cast; rw [hu_Z, hu_inv_Z, Units.mul_inv]
    exact_mod_cast hq
  let u_unit : ℤˣ := ⟨u_Z, u_inv_Z, hu_mul_Z, by rw [mul_comm]; exact hu_mul_Z⟩
  have habs_u : |(C.u : ℚ)| = 1 := by
    rw [← hu_Z]
    have habs_Z : |u_Z| = 1 :=
      Int.eq_one_of_mul_eq_one_right (abs_nonneg u_Z) (by rw [← abs_mul, hu_mul_Z, abs_one])
    exact_mod_cast habs_Z
  have hrst_padic : ∀ (p : ℕ) [Fact p.Prime],
      ‖(C.r : ℚ_[p])‖ ≤ 1 ∧ ‖(C.s : ℚ_[p])‖ ≤ 1 ∧ ‖(C.t : ℚ_[p])‖ ≤ 1 := by
    intro p _
    have hint₁ : WeierstrassCurve.IsIntegral ℤ_[p] (W₁.baseChange ℚ_[p]) :=
      (isIntegral_int_iff_forall_padic W₁).mp h₁.1 p
    have hint₂ : WeierstrassCurve.IsIntegral ℤ_[p] (W₂.baseChange ℚ_[p]) :=
      (isIntegral_int_iff_forall_padic W₂).mp h₂.1 p
    let _ := hint₁; let _ := hint₂
    have hCp : (C.baseChange ℚ_[p]) • (W₁.baseChange ℚ_[p]) = W₂.baseChange ℚ_[p] := by
      rw [baseChange_variableChange_smul, hC]
    have hu_le : ‖((C.baseChange ℚ_[p]).u : ℚ_[p])‖ ≤ 1 := by
      simpa [VariableChange.baseChange, VariableChange.map] using (hu_padic_norm1 p).le
    simpa [VariableChange.baseChange, VariableChange.map] using
      padic_rst_norm_le_one_of_u_norm_le_one hCp hu_le
  obtain ⟨r_Z, hr_Z⟩ :=
    (rat_mem_range_int_iff_forall_padic_norm_le_one C.r).mpr (fun p _ ↦ (hrst_padic p).1)
  obtain ⟨s_Z, hs_Z⟩ :=
    (rat_mem_range_int_iff_forall_padic_norm_le_one C.s).mpr (fun p _ ↦ (hrst_padic p).2.1)
  obtain ⟨t_Z, ht_Z⟩ :=
    (rat_mem_range_int_iff_forall_padic_norm_le_one C.t).mpr (fun p _ ↦ (hrst_padic p).2.2)
  refine ⟨habs_u, ⟨u_unit, r_Z, s_Z, t_Z⟩, ?_⟩
  cases C with
  | mk u r s t =>
    simp only [VariableChange.baseChange, VariableChange.map, VariableChange.mk.injEq]
    exact ⟨Units.ext (by simpa [u_unit] using hu_Z),
      by simpa using hr_Z, by simpa using hs_Z, by simpa using ht_Z⟩

end GlobalMinimalModels


/-! ## Section 2: Chord-and-Tangent Subgroup Closure and Smooth-Locus Reduction Homomorphism -/

section LocalNonsingularReductionSubgroup

open Multiplicative

private theorem zm0_one_lt_iff_toAdd_pos {u : Multiplicative ℤ} :
    (1 : ℤᵐ⁰) < (u : ℤᵐ⁰) ↔ 0 < Multiplicative.toAdd u := by
  change ((1 : Multiplicative ℤ) : ℤᵐ⁰) < (u : ℤᵐ⁰) ↔ _
  rw [WithZero.coe_lt_coe]
  rfl

private theorem zm0_coe_lt_coe_iff {u w : Multiplicative ℤ} :
    (u : ℤᵐ⁰) < (w : ℤᵐ⁰) ↔ Multiplicative.toAdd u < Multiplicative.toAdd w := by
  rw [WithZero.coe_lt_coe]
  rfl

private theorem zm0_coe_eq_coe_iff {u w : Multiplicative ℤ} :
    (u : ℤᵐ⁰) = (w : ℤᵐ⁰) ↔ Multiplicative.toAdd u = Multiplicative.toAdd w := by
  rw [WithZero.coe_inj]
  exact Multiplicative.toAdd.injective.eq_iff.symm

private theorem zm0_pow_two_lt_pow_three {a : ℤᵐ⁰} (ha : 1 < a) : a ^ 2 < a ^ 3 := by
  cases a with
  | zero => exact absurd ha (not_lt_of_ge zero_le)
  | coe u =>
    have hu : 0 < Multiplicative.toAdd u := zm0_one_lt_iff_toAdd_pos.mp ha
    change ((u ^ 2 : Multiplicative ℤ) : ℤᵐ⁰) < ((u ^ 3 : Multiplicative ℤ) : ℤᵐ⁰)
    rw [zm0_coe_lt_coe_iff, toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul]
    omega

private theorem zm0_lt_pow_two {a : ℤᵐ⁰} (ha : 1 < a) : a < a ^ 2 := by
  cases a with
  | zero => exact absurd ha (not_lt_of_ge zero_le)
  | coe u =>
    have hu : 0 < Multiplicative.toAdd u := zm0_one_lt_iff_toAdd_pos.mp ha
    change (u : ℤᵐ⁰) < ((u ^ 2 : Multiplicative ℤ) : ℤᵐ⁰)
    rw [zm0_coe_lt_coe_iff, toAdd_pow, nsmul_eq_mul]
    omega

private theorem zm0_lt_pow_three {a : ℤᵐ⁰} (ha : 1 < a) : a < a ^ 3 :=
  (zm0_lt_pow_two ha).trans (zm0_pow_two_lt_pow_three ha)

private theorem zm0_formal_bounds {vx vy : ℤᵐ⁰} (hx : 1 < vx) (heq : vy ^ 2 = vx ^ 3) :
    1 < vy ∧ vx < vy ∧ vy < vx ^ 2 ∧ vx * vy < vx ^ 3 := by
  cases vx with
  | zero => exact absurd hx (not_lt_of_ge zero_le)
  | coe ux =>
    have hux : 0 < Multiplicative.toAdd ux := zm0_one_lt_iff_toAdd_pos.mp hx
    cases vy with
    | zero =>
      change (0 : ℤᵐ⁰) ^ 2 = ((ux ^ 3 : Multiplicative ℤ) : ℤᵐ⁰) at heq
      rw [zero_pow (by decide : 2 ≠ 0)] at heq
      exact absurd heq.symm WithZero.coe_ne_zero
    | coe uy =>
      change ((uy ^ 2 : Multiplicative ℤ) : ℤᵐ⁰) = ((ux ^ 3 : Multiplicative ℤ) : ℤᵐ⁰) at heq
      rw [zm0_coe_eq_coe_iff, toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at heq
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [zm0_one_lt_iff_toAdd_pos]; omega
      · rw [zm0_coe_lt_coe_iff]; omega
      · change (uy : ℤᵐ⁰) < ((ux ^ 2 : Multiplicative ℤ) : ℤᵐ⁰)
        rw [zm0_coe_lt_coe_iff, toAdd_pow, nsmul_eq_mul]; omega
      · change ((ux * uy : Multiplicative ℤ) : ℤᵐ⁰) < ((ux ^ 3 : Multiplicative ℤ) : ℤᵐ⁰)
        rw [zm0_coe_lt_coe_iff, toAdd_mul, toAdd_pow, nsmul_eq_mul]; omega

private theorem zm0_mul_le_of_le_one_left {a b c : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ c) :
    a * b ≤ c := by
  calc a * b ≤ 1 * c := mul_le_mul' ha hb
    _ = c := one_mul c

private theorem zm0_lt_one_of_mul_lt {d x : ℤᵐ⁰} (hd : d ≠ 0) (h : d * x < d) : x < 1 := by
  cases d with
  | zero => exact absurd rfl hd
  | coe ud =>
    cases x with
    | zero => exact zero_lt_one
    | coe ux =>
      change ((ud * ux : Multiplicative ℤ) : ℤᵐ⁰) < (ud : ℤᵐ⁰) at h
      change (ux : ℤᵐ⁰) < ((1 : Multiplicative ℤ) : ℤᵐ⁰)
      rw [zm0_coe_lt_coe_iff, toAdd_mul] at h
      rw [zm0_coe_lt_coe_iff, toAdd_one]
      omega

private theorem zm0_one_lt_div {a b : ℤᵐ⁰} (ha : a = 1) (hb0 : b ≠ 0) (hb : b < 1) :
    1 < a / b := by
  subst ha
  cases b with
  | zero => exact absurd rfl hb0
  | coe ub =>
    change (ub : ℤᵐ⁰) < ((1 : Multiplicative ℤ) : ℤᵐ⁰) at hb
    rw [zm0_coe_lt_coe_iff, toAdd_one] at hb
    change ((1 : Multiplicative ℤ) : ℤᵐ⁰) < ((1 / ub : Multiplicative ℤ) : ℤᵐ⁰)
    rw [zm0_coe_lt_coe_iff, toAdd_one, toAdd_div, toAdd_one]
    omega

private theorem val_add_eq_left_of_lt {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {x y : F}
    (h : v y < v x) : v (x + y) = v x := by
  apply le_antisymm
  · exact (v.map_add x y).trans (max_le le_rfl h.le)
  · by_contra hnot
    have hlt : v (x + y) < v x := lt_of_not_ge hnot
    have hx_eq : x = (x + y) - y := by ring
    have hle : v x ≤ max (v (x + y)) (v y) := by
      conv_lhs => rw [hx_eq]
      exact v.map_sub (x + y) y
    exact not_lt_of_ge hle (max_lt hlt h)

private theorem val_sub_eq_left_of_lt {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {x y : F}
    (h : v y < v x) : v (x - y) = v x := by
  rw [sub_eq_add_neg]
  exact val_add_eq_left_of_lt v (by rwa [v.map_neg])

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem dvr_mem_range_iff_val_le_one (z : K) :
    (∃ z₀ : R, algebraMap R K z₀ = z) ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R) z ≤ 1 := by
  constructor
  · rintro ⟨z₀, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) z₀
  · exact IsDiscreteValuationRing.exists_lift_of_le_one

private theorem dvr_not_mem_range_iff_one_lt_val (z : K) :
    (¬ ∃ z₀ : R, algebraMap R K z₀ = z) ↔
      1 < valuation K (IsDiscreteValuationRing.maximalIdeal R) z := by
  rw [dvr_mem_range_iff_val_le_one, not_le]

private theorem dvr_residue_eq_zero_iff_val_lt_one (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (x₀ : R) :
    IsLocalRing.residue R x₀ = 0 ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x₀) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact (valuation_lt_one_iff_mem (K := K) (IsDiscreteValuationRing.maximalIdeal R) x₀).symm

private theorem dvr_residue_eq_iff_val_sub_lt_one (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (x₀ y₀ : R) :
    IsLocalRing.residue R x₀ = IsLocalRing.residue R y₀ ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K x₀ - algebraMap R K y₀) < 1 := by
  rw [← sub_eq_zero, ← map_sub, dvr_residue_eq_zero_iff_val_lt_one R K, map_sub]

private theorem dvr_exists_lift_div_of_residue_ne_zero (a₀ b₀ : R)
    (hb : IsLocalRing.residue R b₀ ≠ 0) :
    ∃ q₀ : R,
      algebraMap R K q₀ = algebraMap R K a₀ / algebraMap R K b₀ ∧
        IsLocalRing.residue R q₀ = IsLocalRing.residue R a₀ / IsLocalRing.residue R b₀ := by
  have hb_not_mem : b₀ ∉ IsLocalRing.maximalIdeal R := by
    rwa [← IsLocalRing.residue_eq_zero_iff]
  have hb_unit : IsUnit b₀ := IsLocalRing.notMem_maximalIdeal.mp hb_not_mem
  let u_b : Rˣ := hb_unit.unit
  have hub_val : (u_b : R) = b₀ := IsUnit.unit_spec hb_unit
  let q₀ : R := a₀ * (↑u_b⁻¹ : R)
  have hmul_R : q₀ * b₀ = a₀ := by
    dsimp [q₀]
    rw [mul_assoc, ← hub_val, Units.inv_mul, mul_one]
  have hb_K_ne : algebraMap R K b₀ ≠ 0 := by
    intro h0
    apply hb
    have h1 : b₀ = 0 := IsFractionRing.injective R K (h0.trans (map_zero _).symm)
    rw [h1, map_zero]
  refine ⟨q₀, ?_, ?_⟩
  · apply eq_div_of_mul_eq hb_K_ne
    rw [← map_mul, hmul_R]
  · apply eq_div_of_mul_eq hb
    rw [← map_mul, hmul_R]

private theorem dvr_val_poly_le_one {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsIntegral R W_loc] (x₀ : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x₀) ≤ 1 :=
  valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) x₀

/-- On an `R`-integral Weierstrass curve `W_loc`, any affine point `(x, y)` whose `x`-coordinate
lies in `R` also has its `y`-coordinate in `R`. -/
theorem exists_integral_y_of_integral_x {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsIntegral R W_loc] {x y : K}
    (heq : W_loc.toAffine.Equation x y) (hx : ∃ x₀ : R, algebraMap R K x₀ = x) :
    ∃ y₀ : R, algebraMap R K y₀ = y := by
  rw [dvr_mem_range_iff_val_le_one]
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  obtain ⟨x₀, rfl⟩ := hx
  let I := W_loc.integralModel R
  have ha₁ : algebraMap R K I.a₁ = W_loc.a₁ := integralModel_a₁_eq R W_loc
  have ha₂ : algebraMap R K I.a₂ = W_loc.a₂ := integralModel_a₂_eq R W_loc
  have ha₃ : algebraMap R K I.a₃ = W_loc.a₃ := integralModel_a₃_eq R W_loc
  have ha₄ : algebraMap R K I.a₄ = W_loc.a₄ := integralModel_a₄_eq R W_loc
  have ha₆ : algebraMap R K I.a₆ = W_loc.a₆ := integralModel_a₆_eq R W_loc
  by_contra hnot
  have hy_gt1 : 1 < v y := lt_of_not_ge hnot
  have hy_lt_sq : v y < v y ^ 2 := zm0_lt_pow_two hy_gt1
  have hrhs_le1 : v (algebraMap R K x₀ ^ 3 + W_loc.a₂ * algebraMap R K x₀ ^ 2 +
      W_loc.a₄ * algebraMap R K x₀ + W_loc.a₆) ≤ 1 := by
    have hmap : algebraMap R K (x₀ ^ 3 + I.a₂ * x₀ ^ 2 + I.a₄ * x₀ + I.a₆) =
        algebraMap R K x₀ ^ 3 + W_loc.a₂ * algebraMap R K x₀ ^ 2 +
          W_loc.a₄ * algebraMap R K x₀ + W_loc.a₆ := by
      simp only [map_add, map_mul, map_pow, ha₂, ha₄, ha₆]
    rw [← hmap]
    exact valuation_le_one _ _
  have hlin_lt : v ((W_loc.a₁ * algebraMap R K x₀ + W_loc.a₃) * y) < v (y ^ 2) := by
    rw [v.map_mul, v.map_pow]
    have hc_le1 : v (W_loc.a₁ * algebraMap R K x₀ + W_loc.a₃) ≤ 1 := by
      have hmap : algebraMap R K (I.a₁ * x₀ + I.a₃) =
          W_loc.a₁ * algebraMap R K x₀ + W_loc.a₃ := by
        simp only [map_add, map_mul, ha₁, ha₃]
      rw [← hmap]; exact valuation_le_one _ _
    exact (zm0_mul_le_of_le_one_left hc_le1 le_rfl).trans_lt hy_lt_sq
  have hlhs_eq : v (y ^ 2 + W_loc.a₁ * algebraMap R K x₀ * y + W_loc.a₃ * y) = v y ^ 2 := by
    have hrew : y ^ 2 + W_loc.a₁ * algebraMap R K x₀ * y + W_loc.a₃ * y =
        y ^ 2 + (W_loc.a₁ * algebraMap R K x₀ + W_loc.a₃) * y := by ring
    rw [hrew, val_add_eq_left_of_lt v hlin_lt, v.map_pow]
  have heq' := (W_loc.toAffine.equation_iff (algebraMap R K x₀) y).mp heq
  have hv_eq : v y ^ 2 ≤ 1 := by
    rw [← hlhs_eq, heq']
    exact hrhs_le1
  exact not_lt_of_ge hv_eq (hy_gt1.trans hy_lt_sq)

/-- On an `R`-integral Weierstrass curve `W_loc`, any formal-group affine point `(x, y)` with
`1 < v(x)` satisfies `v(y)² = v(x)³` (hence `1 < v(x) < v(y) < v(x)²`). -/
theorem formal_point_val_y_sq_eq_x_cube {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsIntegral R W_loc] {x y : K}
    (heq : W_loc.toAffine.Equation x y)
    (hx : 1 < valuation K (IsDiscreteValuationRing.maximalIdeal R) x) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) y ^ 2 =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) x ^ 3 := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have ha₁ : v W_loc.a₁ ≤ 1 := by
    rw [← integralModel_a₁_eq R W_loc]; exact valuation_le_one _ _
  have ha₂ : v W_loc.a₂ ≤ 1 := by
    rw [← integralModel_a₂_eq R W_loc]; exact valuation_le_one _ _
  have ha₃ : v W_loc.a₃ ≤ 1 := by
    rw [← integralModel_a₃_eq R W_loc]; exact valuation_le_one _ _
  have ha₄ : v W_loc.a₄ ≤ 1 := by
    rw [← integralModel_a₄_eq R W_loc]; exact valuation_le_one _ _
  have ha₆ : v W_loc.a₆ ≤ 1 := by
    rw [← integralModel_a₆_eq R W_loc]; exact valuation_le_one _ _
  have hx2_lt_x3 : v x ^ 2 < v x ^ 3 := zm0_pow_two_lt_pow_three hx
  have hx_lt_x3 : v x < v x ^ 3 := zm0_lt_pow_three hx
  have h1_lt_x3 : (1 : ℤᵐ⁰) < v x ^ 3 := hx.trans hx_lt_x3
  have hrhs_tail : v (W_loc.a₂ * x ^ 2 + W_loc.a₄ * x + W_loc.a₆) < v (x ^ 3) := by
    rw [v.map_pow]
    refine ((v.map_add _ _).trans (max_le_max_right _ (v.map_add _ _))).trans_lt ?_
    refine max_lt (max_lt ?_ ?_) (ha₆.trans_lt h1_lt_x3)
    · rw [v.map_mul, v.map_pow]
      exact (zm0_mul_le_of_le_one_left ha₂ le_rfl).trans_lt hx2_lt_x3
    · rw [v.map_mul]
      exact (zm0_mul_le_of_le_one_left ha₄ le_rfl).trans_lt hx_lt_x3
  have hrhs_val : v (x ^ 3 + W_loc.a₂ * x ^ 2 + W_loc.a₄ * x + W_loc.a₆) = v x ^ 3 := by
    have hrew : x ^ 3 + W_loc.a₂ * x ^ 2 + W_loc.a₄ * x + W_loc.a₆ =
        x ^ 3 + (W_loc.a₂ * x ^ 2 + W_loc.a₄ * x + W_loc.a₆) := by ring
    rw [hrew, val_add_eq_left_of_lt v hrhs_tail, v.map_pow]
  have heq' := (W_loc.toAffine.equation_iff x y).mp heq
  have hx_lt_y : v x < v y := by
    by_contra hle
    have hy_le_x : v y ≤ v x := le_of_not_gt hle
    have hlhs_le : v (y ^ 2 + W_loc.a₁ * x * y + W_loc.a₃ * y) ≤ v x ^ 2 := by
      refine ((v.map_add _ _).trans (max_le_max_right _ (v.map_add _ _))).trans
        (max_le (max_le ?_ ?_) ?_)
      · rw [v.map_pow]; exact pow_le_pow_left' hy_le_x 2
      · rw [v.map_mul, v.map_mul, sq]
        exact mul_le_mul' (zm0_mul_le_of_le_one_left ha₁ le_rfl) hy_le_x
      · rw [v.map_mul]
        exact (zm0_mul_le_of_le_one_left ha₃ hy_le_x).trans (zm0_lt_pow_two hx).le
    have hv_eq : v x ^ 3 ≤ v x ^ 2 := by
      rw [← hrhs_val, ← heq']
      exact hlhs_le
    exact not_lt_of_ge hv_eq hx2_lt_x3
  have hlhs_tail : v ((W_loc.a₁ * x + W_loc.a₃) * y) < v (y ^ 2) := by
    rw [v.map_mul, v.map_pow, sq]
    have hc_le_x : v (W_loc.a₁ * x + W_loc.a₃) ≤ v x := by
      refine (v.map_add _ _).trans (max_le ?_ (ha₃.trans hx.le))
      rw [v.map_mul]; exact zm0_mul_le_of_le_one_left ha₁ le_rfl
    have hy_ne0 : v y ≠ 0 := fun h0 ↦ absurd (hx.trans hx_lt_y) (by rw [h0]; exact not_lt_of_ge zero_le)
    cases hvx : v x with
    | zero => exact absurd hx (by rw [hvx]; exact not_lt_of_ge zero_le)
    | coe ux =>
      cases hvy : v y with
      | zero => exact absurd hvy hy_ne0
      | coe uy =>
        have hlt_u : (ux : ℤᵐ⁰) < (uy : ℤᵐ⁰) := by rwa [← hvx, ← hvy]
        have hle1 : v (W_loc.a₁ * x + W_loc.a₃) * (uy : ℤᵐ⁰) ≤ (ux : ℤᵐ⁰) * (uy : ℤᵐ⁰) :=
          mul_le_mul' (hvx ▸ hc_le_x) le_rfl
        refine hle1.trans_lt ?_
        change ((ux * uy : Multiplicative ℤ) : ℤᵐ⁰) < ((uy * uy : Multiplicative ℤ) : ℤᵐ⁰)
        rw [zm0_coe_lt_coe_iff] at hlt_u ⊢
        rw [toAdd_mul, toAdd_mul]
        omega
  have hlhs_val : v (y ^ 2 + W_loc.a₁ * x * y + W_loc.a₃ * y) = v y ^ 2 := by
    have hrew : y ^ 2 + W_loc.a₁ * x * y + W_loc.a₃ * y =
        y ^ 2 + (W_loc.a₁ * x + W_loc.a₃) * y := by ring
    rw [hrew, val_add_eq_left_of_lt v hlhs_tail, v.map_pow]
  rw [← hlhs_val, heq', hrhs_val]

private theorem reduction_equation_of_lifts {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsMinimal R W_loc] {x y : K}
    (heq : W_loc.toAffine.Equation x y) {x₀ y₀ : R}
    (hx₀ : algebraMap R K x₀ = x) (hy₀ : algebraMap R K y₀ = y) :
    (W_loc.reduction R).toAffine.Equation
      (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) := by
  have heq_R : (W_loc.integralModel R).toAffine.Equation x₀ y₀ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    apply IsFractionRing.injective R K
    simp only [map_add, map_mul, map_pow, hx₀, hy₀,
      integralModel_a₁_eq R W_loc, integralModel_a₂_eq R W_loc,
      integralModel_a₃_eq R W_loc, integralModel_a₄_eq R W_loc,
      integralModel_a₆_eq R W_loc]
    exact (W_loc.toAffine.equation_iff x y).mp heq
  exact heq_R.map (IsLocalRing.residue R)

private theorem unified_slope_of_Y_ne_negY {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hy : y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.slope x₁ x₂ y₁ y₂ =
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) /
        (y₁ + y₂ + W.a₁ * x₂ + W.a₃) := by
  have hden_ne : y₁ + y₂ + W.a₁ * x₂ + W.a₃ ≠ 0 := by
    intro h0
    apply hy
    unfold WeierstrassCurve.Affine.negY
    linear_combination h0
  by_cases hx : x₁ = x₂
  · have hy_eq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx; subst hy_eq
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    congr 1
    · change 3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ = _; ring
    · unfold WeierstrassCurve.Affine.negY; change y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) = _; ring
  · rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [div_eq_div_iff hx_ne hden_ne]
    have heq₁ := (W.toAffine.equation_iff' x₁ y₁).mp h₁
    have heq₂ := (W.toAffine.equation_iff' x₂ y₂).mp h₂
    linear_combination heq₁ - heq₂

/-- **Mixed Formal-Group + Integral Addition Lemma**:
Adding a formal-group point `P₁ = Point.some x₁ y₁ h₁` (`1 < v(x₁)`) to an `R`-integral affine
point `Q = Point.some x₂ y₂ h₂` (`x₂ ∈ range (algebraMap R K)`) produces an `R`-integral affine
point `Point.some x₃ y₃ h₃` congruent to `Q` modulo the maximal ideal (`v(x₃ - x₂) < 1` and
`v(y₃ - y₂) < 1`). -/
private theorem formal_add_integral_val_sub_lt_one {W_loc : WeierstrassCurve K}
    [DecidableEq K] [WeierstrassCurve.IsIntegral R W_loc]
    {x₁ y₁ x₂ y₂ : K}
    {h₁ : W_loc.toAffine.Nonsingular x₁ y₁} {h₂ : W_loc.toAffine.Nonsingular x₂ y₂}
    (hx₁ : 1 < valuation K (IsDiscreteValuationRing.maximalIdeal R) x₁)
    (hx₂ : ∃ x₂₀ : R, algebraMap R K x₂₀ = x₂) :
    ∃ (x₃ y₃ : K) (h₃ : W_loc.toAffine.Nonsingular x₃ y₃),
      Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (x₃ - x₂) < 1 ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (y₃ - y₂) < 1 := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  obtain ⟨y₂₀, hy₂₀⟩ := exists_integral_y_of_integral_x R h₂.1 hx₂
  obtain ⟨x₂₀, hx₂₀⟩ := hx₂
  have hv_x₂ : v x₂ ≤ 1 := hx₂₀ ▸ valuation_le_one _ x₂₀
  have hv_y₂ : v y₂ ≤ 1 := hy₂₀ ▸ valuation_le_one _ y₂₀
  have hx_ne : x₁ ≠ x₂ := by
    intro heq; rw [heq] at hx₁; exact not_lt_of_ge hv_x₂ hx₁
  have hx_sub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx_ne
  have hv_sub_eq : v (x₁ - x₂) = v x₁ := val_sub_eq_left_of_lt v (hv_x₂.trans_lt hx₁)
  have hvy₁_sq : v y₁ ^ 2 = v x₁ ^ 3 := formal_point_val_y_sq_eq_x_cube R h₁.1 hx₁
  obtain ⟨hvy₁_gt1, hvx_lt_vy, hvy_lt_vx2, hvxy_lt_vx3⟩ := zm0_formal_bounds hx₁ hvy₁_sq
  have hvx₁_ne0 : v x₁ ≠ 0 := fun h0 ↦ absurd hx₁ (by rw [h0]; exact not_lt_of_ge zero_le)
  set L : K := W_loc.toAffine.slope x₁ x₂ y₁ y₂
  have hL_eq : L = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx_ne
  set x₃ : K := W_loc.toAffine.addX x₁ x₂ L
  set y₃ : K := W_loc.toAffine.addY x₁ x₂ y₁ L
  have hns₃ : W_loc.toAffine.Nonsingular x₃ y₃ :=
    W_loc.toAffine.nonsingular_add h₁ h₂ (fun h ↦ hx_ne h.1)
  have hsum_eq : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ hns₃ :=
    Point.add_of_X_ne hx_ne
  let I := W_loc.integralModel R
  have ha₁ : algebraMap R K I.a₁ = W_loc.a₁ := integralModel_a₁_eq R W_loc
  have ha₂ : algebraMap R K I.a₂ = W_loc.a₂ := integralModel_a₂_eq R W_loc
  have ha₃ : algebraMap R K I.a₃ = W_loc.a₃ := integralModel_a₃_eq R W_loc
  have ha₄ : algebraMap R K I.a₄ = W_loc.a₄ := integralModel_a₄_eq R W_loc
  have ha₆ : algebraMap R K I.a₆ = W_loc.a₆ := integralModel_a₆_eq R W_loc
  have heq₁ := (W_loc.toAffine.equation_iff' x₁ y₁).mp h₁.1
  have heq₂ := (W_loc.toAffine.equation_iff' x₂ y₂).mp h₂.1
  -- Step A: `v (x₃ - x₂) < 1`:
  let D₀_R : R := -x₂₀ ^ 3 - I.a₃ * y₂₀ + I.a₄ * x₂₀ + 2 * I.a₆
  let Dₓ_R : R := 3 * x₂₀ ^ 2 + 2 * I.a₂ * x₂₀ - I.a₁ * y₂₀ + I.a₄
  let Dᵧ_R : R := -2 * y₂₀ - I.a₁ * x₂₀ - I.a₃
  have hx₃_id : (x₁ - x₂) ^ 2 * (x₃ - x₂) =
      algebraMap R K D₀_R + algebraMap R K Dₓ_R * x₁ + algebraMap R K Dᵧ_R * y₁ := by
    dsimp [x₃, WeierstrassCurve.Affine.addX, D₀_R, Dₓ_R, Dᵧ_R]
    rw [hL_eq]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      ha₁, ha₂, ha₃, ha₄, ha₆, hx₂₀, hy₂₀]
    field_simp [hx_sub_ne]
    linear_combination heq₁ + heq₂
  have hv_x₃_num : v ((x₁ - x₂) ^ 2 * (x₃ - x₂)) < v x₁ ^ 2 := by
    rw [hx₃_id]
    have h1_lt_vx2 : (1 : ℤᵐ⁰) < v x₁ ^ 2 := hx₁.trans (zm0_lt_pow_two hx₁)
    refine ((v.map_add _ _).trans (max_le_max_right _ (v.map_add _ _))).trans_lt ?_
    refine max_lt (max_lt ?_ ?_) ?_
    · exact (valuation_le_one _ D₀_R).trans_lt h1_lt_vx2
    · rw [v.map_mul]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Dₓ_R) le_rfl).trans_lt
        (zm0_lt_pow_two hx₁)
    · rw [v.map_mul]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Dᵧ_R) le_rfl).trans_lt hvy_lt_vx2
  have hv_x₃_lt1 : v (x₃ - x₂) < 1 := by
    rw [v.map_mul, v.map_pow, hv_sub_eq] at hv_x₃_num
    exact zm0_lt_one_of_mul_lt (pow_ne_zero 2 hvx₁_ne0) hv_x₃_num
  -- Step B: `v (y₃ - y₂) < 1`:
  let E₀_R : R :=
    I.a₁ * I.a₄ * x₂₀ ^ 2 + 3 * I.a₁ * I.a₆ * x₂₀ - I.a₂ * I.a₃ * x₂₀ ^ 2 +
      I.a₃ ^ 2 * y₂₀ - I.a₃ * I.a₄ * x₂₀ + I.a₄ * x₂₀ * y₂₀ + 4 * I.a₆ * y₂₀ + x₂₀ ^ 3 * y₂₀
  let Eₓ_R : R :=
    I.a₁ * I.a₂ * x₂₀ ^ 2 + 2 * I.a₁ * I.a₃ * y₂₀ - 3 * I.a₁ * I.a₆ + 2 * I.a₂ * x₂₀ * y₂₀ +
      I.a₃ * I.a₄ - 3 * I.a₃ * x₂₀ ^ 2 + 3 * I.a₄ * y₂₀ - 3 * x₂₀ ^ 2 * y₂₀
  let Eᵧ_R : R :=
    -I.a₁ ^ 2 * x₂₀ ^ 2 - 2 * I.a₁ * I.a₃ * x₂₀ - I.a₁ * x₂₀ * y₂₀ - 2 * I.a₂ * x₂₀ ^ 2 -
      I.a₃ ^ 2 - 3 * I.a₄ * x₂₀ - 4 * I.a₆ - x₂₀ ^ 3
  let Eₓ₂_R : R :=
    I.a₁ ^ 2 * y₂₀ - I.a₁ * I.a₂ * x₂₀ - I.a₁ * I.a₄ + I.a₂ * I.a₃ + 2 * I.a₂ * y₂₀ +
      3 * I.a₃ * x₂₀ + 6 * x₂₀ * y₂₀
  let Eₓᵧ_R : R := I.a₁ * y₂₀ - 2 * I.a₂ * x₂₀ - I.a₄ - 3 * x₂₀ ^ 2
  have hy₃_id : (x₁ - x₂) ^ 3 * (y₃ - y₂) =
      algebraMap R K E₀_R + algebraMap R K Eₓ_R * x₁ + algebraMap R K Eᵧ_R * y₁ +
        algebraMap R K Eₓ₂_R * x₁ ^ 2 + algebraMap R K Eₓᵧ_R * (x₁ * y₁) := by
    dsimp [y₃, x₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, E₀_R, Eₓ_R, Eᵧ_R, Eₓ₂_R, Eₓᵧ_R]
    rw [hL_eq]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      ha₁, ha₂, ha₃, ha₄, ha₆, hx₂₀, hy₂₀]
    field_simp [hx_sub_ne]
    linear_combination
      (-W_loc.a₁ * x₁ + 2 * W_loc.a₁ * x₂ + W_loc.a₃ - y₁ + 3 * y₂) * heq₁ +
      (-2 * W_loc.a₁ * x₁ + W_loc.a₁ * x₂ - W_loc.a₃ - 3 * y₁ + y₂) * heq₂
  have hv_y₃_num : v ((x₁ - x₂) ^ 3 * (y₃ - y₂)) < v x₁ ^ 3 := by
    rw [hy₃_id]
    have hx2_lt_x3 : v x₁ ^ 2 < v x₁ ^ 3 := zm0_pow_two_lt_pow_three hx₁
    have hx_lt_x3 : v x₁ < v x₁ ^ 3 := zm0_lt_pow_three hx₁
    have h1_lt_x3 : (1 : ℤᵐ⁰) < v x₁ ^ 3 := hx₁.trans hx_lt_x3
    have hy_lt_x3 : v y₁ < v x₁ ^ 3 := hvy_lt_vx2.trans hx2_lt_x3
    have hadd5 :
        v (algebraMap R K E₀_R + algebraMap R K Eₓ_R * x₁ + algebraMap R K Eᵧ_R * y₁ +
            algebraMap R K Eₓ₂_R * x₁ ^ 2 + algebraMap R K Eₓᵧ_R * (x₁ * y₁)) ≤
          max (max (max (max (v (algebraMap R K E₀_R)) (v (algebraMap R K Eₓ_R * x₁)))
            (v (algebraMap R K Eᵧ_R * y₁))) (v (algebraMap R K Eₓ₂_R * x₁ ^ 2)))
            (v (algebraMap R K Eₓᵧ_R * (x₁ * y₁))) := by
      refine (v.map_add _ _).trans (max_le_max_right _ ?_)
      refine (v.map_add _ _).trans (max_le_max_right _ ?_)
      refine (v.map_add _ _).trans (max_le_max_right _ (v.map_add _ _))
    refine hadd5.trans_lt (max_lt (max_lt (max_lt (max_lt ?_ ?_) ?_) ?_) ?_)
    · exact (valuation_le_one _ E₀_R).trans_lt h1_lt_x3
    · rw [v.map_mul]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Eₓ_R) le_rfl).trans_lt hx_lt_x3
    · rw [v.map_mul]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Eᵧ_R) le_rfl).trans_lt hy_lt_x3
    · rw [v.map_mul, v.map_pow]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Eₓ₂_R) le_rfl).trans_lt hx2_lt_x3
    · rw [v.map_mul, v.map_mul]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Eₓᵧ_R) le_rfl).trans_lt hvxy_lt_vx3
  have hv_y₃_lt1 : v (y₃ - y₂) < 1 := by
    rw [v.map_mul, v.map_pow, hv_sub_eq] at hv_y₃_num
    exact zm0_lt_one_of_mul_lt (pow_ne_zero 3 hvx₁_ne0) hv_y₃_num
  exact ⟨x₃, y₃, hns₃, hsum_eq, hv_x₃_lt1, hv_y₃_lt1⟩

/-- Total smooth-locus reduction map `W_loc(K) → W̃_ns(k)` (sending `0`, formal-group points, and
singular-reduction points to `0`, and smooth `R`-integral points `(x₀, y₀)` to `(x̄₀, ȳ₀)`). -/
def nonsingularReductionFun (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc]
    (P : W_loc.toAffine.Point) : (W_loc.reduction R).toAffine.Point :=
  match P with
  | 0 => 0
  | Point.some x y _ =>
      if h_ex : ∃ (x₀ y₀ : R), algebraMap R K x₀ = x ∧ algebraMap R K y₀ = y ∧
          (W_loc.reduction R).toAffine.Nonsingular
            (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) then
        Point.some (IsLocalRing.residue R h_ex.choose)
          (IsLocalRing.residue R h_ex.choose_spec.choose)
          h_ex.choose_spec.choose_spec.2.2
      else 0

private theorem nonsingularReductionFun_zero (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] :
    nonsingularReductionFun R W_loc 0 = 0 := rfl

private theorem nonsingularReductionFun_of_not_integral (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] {x y : K}
    {h : W_loc.toAffine.Nonsingular x y}
    (hx : ¬ ∃ x₀ : R, algebraMap R K x₀ = x) :
    nonsingularReductionFun R W_loc (Point.some x y h) = 0 := by
  dsimp [nonsingularReductionFun]
  split_ifs with hex
  · rcases hex with ⟨x₀, _, hx₀, _, _⟩
    exact False.elim (hx ⟨x₀, hx₀⟩)
  · rfl

private theorem nonsingularReductionFun_of_lifts (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] {x y : K}
    {h : W_loc.toAffine.Nonsingular x y}
    {x₀ y₀ : R} (hx₀ : algebraMap R K x₀ = x) (hy₀ : algebraMap R K y₀ = y)
    (hns_red : (W_loc.reduction R).toAffine.Nonsingular
      (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀)) :
    nonsingularReductionFun R W_loc (Point.some x y h) =
      Point.some (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) hns_red := by
  dsimp [nonsingularReductionFun]
  split_ifs with hex
  · have hx_eq : hex.choose = x₀ :=
      IsFractionRing.injective R K (hex.choose_spec.choose_spec.1.trans hx₀.symm)
    have hy_eq : hex.choose_spec.choose = y₀ :=
      IsFractionRing.injective R K (hex.choose_spec.choose_spec.2.1.trans hy₀.symm)
    congr 1
    · exact congrArg (IsLocalRing.residue R) hx_eq
    · exact congrArg (IsLocalRing.residue R) hy_eq
  · exact False.elim (hex ⟨x₀, y₀, hx₀, hy₀, hns_red⟩)

theorem zero_mem_nonsingularReductionSet (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] :
    (0 : W_loc.toAffine.Point) ∈ nonsingularReductionSet R W_loc :=
  trivial

theorem neg_mem_nonsingularReductionSet {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsMinimal R W_loc] {P : W_loc.toAffine.Point}
    (hP : P ∈ nonsingularReductionSet R W_loc) :
    -P ∈ nonsingularReductionSet R W_loc := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, neg_zero]; exact trivial
  · rw [Point.neg_some h]
    rcases hP with hnot | ⟨x₀, y₀, hx₀, hy₀, hns_red⟩
    · exact Or.inl hnot
    · refine Or.inr ⟨x₀, (W_loc.integralModel R).toAffine.negY x₀ y₀, hx₀, ?_, ?_⟩
      · simp only [WeierstrassCurve.Affine.negY, map_sub, map_neg, map_mul,
          hx₀, hy₀, integralModel_a₁_eq R W_loc, integralModel_a₃_eq R W_loc]
      · have hneg_res :
            IsLocalRing.residue R ((W_loc.integralModel R).toAffine.negY x₀ y₀) =
              (W_loc.reduction R).toAffine.negY
                (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) := by
          simp [WeierstrassCurve.reduction, WeierstrassCurve.Affine.negY]
        rw [hneg_res]
        exact ((W_loc.reduction R).toAffine.nonsingular_neg _ _).mpr hns_red

private theorem add_mem_nonsingularReductionSet_and_map_add_formal_left
    {W_loc : WeierstrassCurve K} [WeierstrassCurve.IsMinimal R W_loc]
    {x₁ y₁ : K} {h₁ : W_loc.toAffine.Nonsingular x₁ y₁}
    (hx₁_not : ¬ ∃ x₀ : R, algebraMap R K x₀ = x₁)
    {P₂ : W_loc.toAffine.Point} (hP₂ : P₂ ∈ nonsingularReductionSet R W_loc) :
    Point.some x₁ y₁ h₁ + P₂ ∈ nonsingularReductionSet R W_loc ∧
      nonsingularReductionFun R W_loc (Point.some x₁ y₁ h₁ + P₂) =
        nonsingularReductionFun R W_loc P₂ := by
  let _ : DecidableEq K := Classical.decEq K
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hx₁_gt1 : 1 < v x₁ := (dvr_not_mem_range_iff_one_lt_val R x₁).mp hx₁_not
  rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
  · rw [← Point.zero_def, add_zero]
    exact ⟨Or.inl hx₁_not, nonsingularReductionFun_of_not_integral R W_loc hx₁_not⟩
  · rcases hP₂ with hx₂_not | ⟨x₂₀, y₂₀, hx₂₀, hy₂₀, hns_red₂⟩
    · -- Both `P₁` and `P₂` lie in the formal group (`1 < v(x₁)` and `1 < v(x₂)`):
      have hx₂_gt1 : 1 < v x₂ := (dvr_not_mem_range_iff_one_lt_val R x₂).mp hx₂_not
      rcases hsum_pt : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ with _ | ⟨x₃, y₃, h₃⟩
      · rw [← Point.zero_def]
        exact ⟨trivial,
          (nonsingularReductionFun_zero R W_loc).trans
            (nonsingularReductionFun_of_not_integral R W_loc hx₂_not).symm⟩
      · have hx₃_not : ¬ ∃ x₃₀ : R, algebraMap R K x₃₀ = x₃ := by
          intro hx₃_int
          have hneg₂ : -Point.some x₂ y₂ h₂ =
              Point.some x₂ (W_loc.toAffine.negY x₂ y₂)
                ((W_loc.toAffine.nonsingular_neg x₂ y₂).mpr h₂) :=
            Point.neg_some h₂
          obtain ⟨x₁', y₁', h₁', hsum_back, hv_diff, _⟩ :=
            formal_add_integral_val_sub_lt_one R
              (h₁ := (W_loc.toAffine.nonsingular_neg x₂ y₂).mpr h₂) (h₂ := h₃)
              hx₂_gt1 hx₃_int
          have hback_eq : Point.some x₁' y₁' h₁' = Point.some x₁ y₁ h₁ := by
            rw [← hsum_back, ← hneg₂, ← hsum_pt, add_comm, add_neg_cancel_right]
          have hx₁_eq : x₁' = x₁ := (Point.some.inj hback_eq).1
          rw [hx₁_eq] at hv_diff
          have hvx₃_le1 : v x₃ ≤ 1 := (dvr_mem_range_iff_val_le_one R x₃).mp hx₃_int
          have hvx₁_le1 : v x₁ ≤ 1 := by
            have hrew : x₁ = (x₁ - x₃) + x₃ := by ring
            rw [hrew]
            exact (v.map_add _ _).trans (max_le hv_diff.le hvx₃_le1)
          exact not_lt_of_ge hvx₁_le1 hx₁_gt1
        exact ⟨Or.inl hx₃_not,
          (nonsingularReductionFun_of_not_integral R W_loc hx₃_not).trans
            (nonsingularReductionFun_of_not_integral R W_loc hx₂_not).symm⟩
    · -- `P₁` formal (`1 < v(x₁)`) and `P₂` smooth integral (`(x₂₀, y₂₀)`):
      obtain ⟨x₃, y₃, h₃, hsum_eq, hv_x_lt1, hv_y_lt1⟩ :=
        formal_add_integral_val_sub_lt_one R (h₁ := h₁) (h₂ := h₂) hx₁_gt1 ⟨x₂₀, hx₂₀⟩
      have hv_x₃_le1 : v x₃ ≤ 1 := by
        have hrew : x₃ = (x₃ - x₂) + algebraMap R K x₂₀ := by rw [hx₂₀]; ring
        rw [hrew]
        exact (v.map_add _ _).trans (max_le hv_x_lt1.le (valuation_le_one _ x₂₀))
      have hv_y₃_le1 : v y₃ ≤ 1 := by
        have hrew : y₃ = (y₃ - y₂) + algebraMap R K y₂₀ := by rw [hy₂₀]; ring
        rw [hrew]
        exact (v.map_add _ _).trans (max_le hv_y_lt1.le (valuation_le_one _ y₂₀))
      obtain ⟨x₃₀, hx₃₀⟩ := (dvr_mem_range_iff_val_le_one R x₃).mpr hv_x₃_le1
      obtain ⟨y₃₀, hy₃₀⟩ := (dvr_mem_range_iff_val_le_one R y₃).mpr hv_y₃_le1
      have hres_x : IsLocalRing.residue R x₃₀ = IsLocalRing.residue R x₂₀ := by
        rw [dvr_residue_eq_iff_val_sub_lt_one R K, hx₃₀, hx₂₀]
        exact hv_x_lt1
      have hres_y : IsLocalRing.residue R y₃₀ = IsLocalRing.residue R y₂₀ := by
        rw [dvr_residue_eq_iff_val_sub_lt_one R K, hy₃₀, hy₂₀]
        exact hv_y_lt1
      have hns_red₃ : (W_loc.reduction R).toAffine.Nonsingular
          (IsLocalRing.residue R x₃₀) (IsLocalRing.residue R y₃₀) := by
        rwa [hres_x, hres_y]
      rw [hsum_eq]
      refine ⟨Or.inr ⟨x₃₀, y₃₀, hx₃₀, hy₃₀, hns_red₃⟩, ?_⟩
      rw [nonsingularReductionFun_of_lifts R W_loc hx₃₀ hy₃₀ hns_red₃,
        nonsingularReductionFun_of_lifts R W_loc hx₂₀ hy₂₀ hns_red₂]
      congr 1

private theorem add_mem_nonsingularReductionSet_and_map_add
    {W_loc : WeierstrassCurve K} [WeierstrassCurve.IsMinimal R W_loc]
    {P₁ P₂ : W_loc.toAffine.Point}
    (hP₁ : P₁ ∈ nonsingularReductionSet R W_loc)
    (hP₂ : P₂ ∈ nonsingularReductionSet R W_loc) :
    P₁ + P₂ ∈ nonsingularReductionSet R W_loc ∧
      nonsingularReductionFun R W_loc (P₁ + P₂) =
        nonsingularReductionFun R W_loc P₁ +
          nonsingularReductionFun R W_loc P₂ := by
  let _ : DecidableEq K := Classical.decEq K
  let _ : DecidableEq (ResidueField R) := Classical.decEq (ResidueField R)
  rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
  · rw [← Point.zero_def, zero_add, nonsingularReductionFun_zero, zero_add]
    exact ⟨hP₂, rfl⟩
  · rcases hP₁ with hx₁_not | ⟨x₁₀, y₁₀, hx₁₀, hy₁₀, hns_red₁⟩
    · obtain ⟨hsum, heq⟩ :=
        add_mem_nonsingularReductionSet_and_map_add_formal_left R hx₁_not hP₂
      rw [nonsingularReductionFun_of_not_integral R W_loc hx₁_not, zero_add]
      exact ⟨hsum, heq⟩
    · rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
      · rw [← Point.zero_def, add_zero, nonsingularReductionFun_zero, add_zero]
        exact ⟨Or.inr ⟨x₁₀, y₁₀, hx₁₀, hy₁₀, hns_red₁⟩, rfl⟩
      · rcases hP₂ with hx₂_not | ⟨x₂₀, y₂₀, hx₂₀, hy₂₀, hns_red₂⟩
        · have hmem₁ : Point.some x₁ y₁ h₁ ∈ nonsingularReductionSet R W_loc :=
            Or.inr ⟨x₁₀, y₁₀, hx₁₀, hy₁₀, hns_red₁⟩
          obtain ⟨hsum', heq'⟩ :=
            add_mem_nonsingularReductionSet_and_map_add_formal_left R (W_loc := W_loc)
              hx₂_not hmem₁
          rw [add_comm (Point.some x₁ y₁ h₁) (Point.some x₂ y₂ h₂),
            nonsingularReductionFun_of_not_integral R W_loc hx₂_not, add_zero]
          exact ⟨hsum', heq'⟩
        · -- Both `P₁` and `P₂` are smooth `R`-integral points:
          let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
          let I := W_loc.integralModel R
          let W_red := W_loc.reduction R
          set xr₁ := IsLocalRing.residue R x₁₀
          set yr₁ := IsLocalRing.residue R y₁₀
          set xr₂ := IsLocalRing.residue R x₂₀
          set yr₂ := IsLocalRing.residue R y₂₀
          have hred₁ : nonsingularReductionFun R W_loc (Point.some x₁ y₁ h₁) =
              Point.some xr₁ yr₁ hns_red₁ :=
            nonsingularReductionFun_of_lifts R W_loc hx₁₀ hy₁₀ hns_red₁
          have hred₂ : nonsingularReductionFun R W_loc (Point.some x₂ y₂ h₂) =
              Point.some xr₂ yr₂ hns_red₂ :=
            nonsingularReductionFun_of_lifts R W_loc hx₂₀ hy₂₀ hns_red₂
          have ha₁ : algebraMap R K I.a₁ = W_loc.a₁ := integralModel_a₁_eq R W_loc
          have ha₂ : algebraMap R K I.a₂ = W_loc.a₂ := integralModel_a₂_eq R W_loc
          have ha₃ : algebraMap R K I.a₃ = W_loc.a₃ := integralModel_a₃_eq R W_loc
          have ha₄ : algebraMap R K I.a₄ = W_loc.a₄ := integralModel_a₄_eq R W_loc
          by_cases hxy_red : xr₁ = xr₂ ∧ yr₁ = W_red.toAffine.negY xr₂ yr₂
          · -- Subcase S1: opposite smooth residue points (`red(P₁) + red(P₂) = 0`):
            have hred_sum0 :
                Point.some xr₁ yr₁ hns_red₁ + Point.some xr₂ yr₂ hns_red₂ = 0 :=
              Point.add_of_Y_eq hxy_red.1 hxy_red.2
            by_cases hxy_K : x₁ = x₂ ∧ y₁ = W_loc.toAffine.negY x₂ y₂
            · rw [Point.add_of_Y_eq hxy_K.1 hxy_K.2, hred₁, hred₂, hred_sum0]
              exact ⟨trivial, nonsingularReductionFun_zero R W_loc⟩
            · -- `P₁ + P₂ = Point.some x₃ y₃ h₃` lies in the formal group (`1 < v(x₃)`):
              set L : K := W_loc.toAffine.slope x₁ x₂ y₁ y₂
              set x₃ : K := W_loc.toAffine.addX x₁ x₂ L
              set y₃ : K := W_loc.toAffine.addY x₁ x₂ y₁ L
              have hns₃ : W_loc.toAffine.Nonsingular x₃ y₃ :=
                W_loc.toAffine.nonsingular_add h₁ h₂ hxy_K
              have hsum_eq : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
                  Point.some x₃ y₃ hns₃ :=
                Point.add_some hxy_K
              have hvL_gt1 : 1 < v L := by
                by_cases hybar_eq : yr₁ = yr₂
                · -- Smooth 2-torsion residue point (`yr₁ = yr₂ = negY xr₁ yr₁`):
                  have h2y_zero : 2 * yr₁ + W_red.a₁ * xr₁ + W_red.a₃ = 0 := by
                    have hneg := hxy_red.2
                    rw [← hxy_red.1, ← hybar_eq] at hneg
                    unfold WeierstrassCurve.Affine.negY at hneg
                    linear_combination hneg
                  have hX_deriv_ne :
                      W_red.a₁ * yr₁ - (3 * xr₁ ^ 2 + 2 * W_red.a₂ * xr₁ + W_red.a₄) ≠ 0 :=
                    ((W_red.toAffine.nonsingular_iff' xr₁ yr₁).mp hns_red₁).2.resolve_right
                      (not_not.mpr h2y_zero)
                  let M₀ : R :=
                    x₁₀ ^ 2 + x₁₀ * x₂₀ + x₂₀ ^ 2 + I.a₂ * (x₁₀ + x₂₀) + I.a₄ - I.a₁ * y₁₀
                  have hM₀_res_ne : IsLocalRing.residue R M₀ ≠ 0 := by
                    intro h0
                    apply hX_deriv_ne
                    have hm : IsLocalRing.residue R M₀ =
                        3 * xr₁ ^ 2 + 2 * W_red.a₂ * xr₁ + W_red.a₄ - W_red.a₁ * yr₁ := by
                      have hx12 : IsLocalRing.residue R x₁₀ = IsLocalRing.residue R x₂₀ :=
                        hxy_red.1
                      dsimp [M₀, W_red, WeierstrassCurve.reduction, xr₁, yr₁]
                      simp only [map_sub, map_add, map_mul, map_pow,
                        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄]
                      rw [← hx12]
                      ring
                    rw [hm] at h0
                    linear_combination -h0
                  have hv_M₀ : v (algebraMap R K M₀) = 1 :=
                    le_antisymm (valuation_le_one _ M₀) (le_of_not_gt fun hlt ↦
                      hM₀_res_ne ((dvr_residue_eq_zero_iff_val_lt_one R K M₀).mpr hlt))
                  have hM₀_K_ne : algebraMap R K M₀ ≠ 0 :=
                    fun h0 ↦ by rw [h0, v.map_zero] at hv_M₀; exact zero_ne_one hv_M₀
                  have hM₀_map : algebraMap R K M₀ =
                      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W_loc.a₂ * (x₁ + x₂) +
                        W_loc.a₄ - W_loc.a₁ * y₁ := by
                    dsimp [M₀]
                    simp only [map_sub, map_add, map_mul, map_pow, ha₁, ha₂, ha₄,
                      hx₁₀, hx₂₀, hy₁₀]
                  have hy_ne_negK : y₁ ≠ W_loc.toAffine.negY x₂ y₂ := by
                    intro hy_eqK
                    apply hxy_K
                    refine ⟨?_, hy_eqK⟩
                    have hden0 : y₁ + y₂ + W_loc.a₁ * x₂ + W_loc.a₃ = 0 := by
                      rw [hy_eqK]; unfold WeierstrassCurve.Affine.negY; ring
                    have hdiff_eq :
                        (x₁ - x₂) * algebraMap R K M₀ =
                          (y₁ - y₂) * (y₁ + y₂ + W_loc.a₁ * x₂ + W_loc.a₃) := by
                      rw [hM₀_map]
                      have heq₁ := (W_loc.toAffine.equation_iff' x₁ y₁).mp h₁.1
                      have heq₂ := (W_loc.toAffine.equation_iff' x₂ y₂).mp h₂.1
                      linear_combination heq₂ - heq₁
                    rw [hden0, mul_zero] at hdiff_eq
                    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_eq).resolve_right hM₀_K_ne)
                  have hL_unif : L = algebraMap R K M₀ / (y₁ + y₂ + W_loc.a₁ * x₂ + W_loc.a₃) := by
                    rw [hM₀_map]
                    exact unified_slope_of_Y_ne_negY W_loc h₁.1 h₂.1 hy_ne_negK
                  let D₀ : R := y₁₀ + y₂₀ + I.a₁ * x₂₀ + I.a₃
                  have hD₀_map : algebraMap R K D₀ = y₁ + y₂ + W_loc.a₁ * x₂ + W_loc.a₃ := by
                    dsimp [D₀]
                    simp only [map_add, map_mul, hy₁₀, hy₂₀, hx₂₀, ha₁, ha₃]
                  have hD₀_K_ne : algebraMap R K D₀ ≠ 0 := by
                    rw [hD₀_map]
                    intro h0
                    apply hy_ne_negK
                    unfold WeierstrassCurve.Affine.negY
                    linear_combination h0
                  have hD₀_res0 : IsLocalRing.residue R D₀ = 0 := by
                    dsimp [D₀]
                    simp only [map_add, map_mul]
                    change yr₁ + yr₂ + W_red.a₁ * xr₂ + W_red.a₃ = 0
                    rw [hxy_red.2]
                    unfold WeierstrassCurve.Affine.negY
                    ring
                  have hv_D₀_lt1 : v (algebraMap R K D₀) < 1 :=
                    (dvr_residue_eq_zero_iff_val_lt_one R K D₀).mp hD₀_res0
                  have hv_D₀_ne0 : v (algebraMap R K D₀) ≠ 0 :=
                    (Valuation.ne_zero_iff v).mpr hD₀_K_ne
                  rw [hL_unif, ← hD₀_map, v.map_div]
                  exact zm0_one_lt_div hv_M₀ hv_D₀_ne0 hv_D₀_lt1
                · -- Non-2-torsion residue point (`yr₁ ≠ yr₂`):
                  have hx_ne_K : x₁ ≠ x₂ := by
                    intro hx_eqK
                    have hy_ne_negK : y₁ ≠ W_loc.toAffine.negY x₂ y₂ :=
                      fun hy_eqK ↦ hxy_K ⟨hx_eqK, hy_eqK⟩
                    have hy_eqK : y₁ = y₂ :=
                      WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx_eqK hy_ne_negK
                    have hy₀_eq : y₁₀ = y₂₀ :=
                      IsFractionRing.injective R K (hy₁₀.trans (hy_eqK.trans hy₂₀.symm))
                    exact hybar_eq (congrArg (IsLocalRing.residue R) hy₀_eq)
                  rw [show L = (y₁ - y₂) / (x₁ - x₂) from
                    WeierstrassCurve.Affine.slope_of_X_ne hx_ne_K]
                  have hv_num1 : v (y₁ - y₂) = 1 := by
                    have hmap : algebraMap R K (y₁₀ - y₂₀) = y₁ - y₂ := by
                      rw [map_sub, hy₁₀, hy₂₀]
                    rw [← hmap]
                    apply le_antisymm (valuation_le_one _ _)
                    by_contra hlt
                    have hres0 := (dvr_residue_eq_zero_iff_val_lt_one R K (y₁₀ - y₂₀)).mpr
                      (lt_of_not_ge hlt)
                    rw [map_sub, sub_eq_zero] at hres0
                    exact hybar_eq hres0
                  have hv_den_lt1 : v (x₁ - x₂) < 1 := by
                    rw [← hx₁₀, ← hx₂₀]
                    exact (dvr_residue_eq_iff_val_sub_lt_one R K x₁₀ x₂₀).mp hxy_red.1
                  have hv_den_ne0 : v (x₁ - x₂) ≠ 0 :=
                    (Valuation.ne_zero_iff v).mpr (sub_ne_zero.mpr hx_ne_K)
                  rw [v.map_div]
                  exact zm0_one_lt_div hv_num1 hv_den_ne0 hv_den_lt1
              have hv_x₃_gt1 : 1 < v x₃ := by
                have htail_lt :
                    v (W_loc.a₁ * L - W_loc.a₂ - x₁ - x₂) < v (L ^ 2) := by
                  rw [v.map_pow]
                  have hL_lt_L2 : v L < v L ^ 2 := zm0_lt_pow_two hvL_gt1
                  have h1_lt_L2 : (1 : ℤᵐ⁰) < v L ^ 2 := hvL_gt1.trans hL_lt_L2
                  have hadd4 :
                      v (W_loc.a₁ * L - W_loc.a₂ - x₁ - x₂) ≤
                        max (max (max (v (W_loc.a₁ * L)) (v W_loc.a₂)) (v x₁)) (v x₂) := by
                    refine (v.map_sub _ _).trans (max_le_max_right _ ?_)
                    refine (v.map_sub _ _).trans (max_le_max_right _ (v.map_sub _ _))
                  refine hadd4.trans_lt (max_lt (max_lt (max_lt ?_ ?_) ?_) ?_)
                  · rw [v.map_mul, ← ha₁]
                    exact (zm0_mul_le_of_le_one_left (valuation_le_one _ I.a₁) le_rfl).trans_lt
                      hL_lt_L2
                  · rw [← ha₂]; exact (valuation_le_one _ I.a₂).trans_lt h1_lt_L2
                  · rw [← hx₁₀]; exact (valuation_le_one _ x₁₀).trans_lt h1_lt_L2
                  · rw [← hx₂₀]; exact (valuation_le_one _ x₂₀).trans_lt h1_lt_L2
                have hx₃_rew : x₃ = L ^ 2 + (W_loc.a₁ * L - W_loc.a₂ - x₁ - x₂) := by
                  dsimp [x₃, WeierstrassCurve.Affine.addX]; ring
                rw [hx₃_rew, val_add_eq_left_of_lt v htail_lt, v.map_pow]
                exact hvL_gt1.trans (zm0_lt_pow_two hvL_gt1)
              have hx₃_not : ¬ ∃ x₃₀ : R, algebraMap R K x₃₀ = x₃ :=
                (dvr_not_mem_range_iff_one_lt_val R x₃).mpr hv_x₃_gt1
              rw [hsum_eq, hred₁, hred₂, hred_sum0]
              exact ⟨Or.inl hx₃_not, nonsingularReductionFun_of_not_integral R W_loc hx₃_not⟩
          · -- Subcase S2: non-opposite smooth residue points (`red(P₁) + red(P₂)` is affine smooth):
            have hxy_K : ¬ (x₁ = x₂ ∧ y₁ = W_loc.toAffine.negY x₂ y₂) := by
              rintro ⟨hx_eqK, hy_eqK⟩
              apply hxy_red
              have hx₀_eq : x₁₀ = x₂₀ :=
                IsFractionRing.injective R K (hx₁₀.trans (hx_eqK.trans hx₂₀.symm))
              have hy₀_eq : y₁₀ = I.toAffine.negY x₂₀ y₂₀ := by
                apply IsFractionRing.injective R K
                simp only [WeierstrassCurve.Affine.negY, map_sub, map_neg, map_mul,
                  hy₁₀, hy₂₀, hx₂₀, ha₁, ha₃]
                exact hy_eqK
              refine ⟨congrArg (IsLocalRing.residue R) hx₀_eq, ?_⟩
              have hres_y := congrArg (IsLocalRing.residue R) hy₀_eq
              simpa [W_red, WeierstrassCurve.reduction, WeierstrassCurve.Affine.negY] using hres_y
            set L : K := W_loc.toAffine.slope x₁ x₂ y₁ y₂
            set L_red : ResidueField R := W_red.toAffine.slope xr₁ xr₂ yr₁ yr₂
            obtain ⟨L₀, hL₀_K, hL₀_res⟩ :
                ∃ L₀ : R, algebraMap R K L₀ = L ∧ IsLocalRing.residue R L₀ = L_red := by
              by_cases hx_red : xr₁ = xr₂
              · have hy_red : yr₁ ≠ W_red.toAffine.negY xr₂ yr₂ :=
                  fun hy ↦ hxy_red ⟨hx_red, hy⟩
                let M₀ : R :=
                  x₁₀ ^ 2 + x₁₀ * x₂₀ + x₂₀ ^ 2 + I.a₂ * (x₁₀ + x₂₀) + I.a₄ - I.a₁ * y₁₀
                let D₀ : R := y₁₀ + y₂₀ + I.a₁ * x₂₀ + I.a₃
                have hD₀_res : IsLocalRing.residue R D₀ = yr₁ + yr₂ + W_red.a₁ * xr₂ + W_red.a₃ := by
                  dsimp [D₀, W_red, WeierstrassCurve.reduction, I, xr₂, yr₁, yr₂]
                  simp only [map_add, map_mul, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
                have hD₀_res_ne : IsLocalRing.residue R D₀ ≠ 0 := by
                  rw [hD₀_res]
                  intro h0
                  apply hy_red
                  unfold WeierstrassCurve.Affine.negY
                  linear_combination h0
                have hy_K : y₁ ≠ W_loc.toAffine.negY x₂ y₂ := by
                  intro hy_eqK
                  apply hD₀_res_ne
                  have hD₀_K0 : algebraMap R K D₀ = 0 := by
                    dsimp [D₀]
                    simp only [map_add, map_mul, hy₁₀, hy₂₀, hx₂₀, ha₁, ha₃]
                    rw [hy_eqK]
                    unfold WeierstrassCurve.Affine.negY
                    ring
                  have hD₀_0 : D₀ = 0 :=
                    IsFractionRing.injective R K (hD₀_K0.trans (map_zero _).symm)
                  rw [hD₀_0, map_zero]
                obtain ⟨L₀, hL₀_K, hL₀_res⟩ :=
                  dvr_exists_lift_div_of_residue_ne_zero R (K := K) M₀ D₀ hD₀_res_ne
                refine ⟨L₀, ?_, ?_⟩
                · rw [hL₀_K, show L = _ from unified_slope_of_Y_ne_negY W_loc h₁.1 h₂.1 hy_K]
                  congr 1
                  · dsimp [M₀]
                    simp only [map_sub, map_add, map_mul, map_pow, hx₁₀, hx₂₀, hy₁₀,
                      ha₁, ha₂, ha₄]
                  · dsimp [D₀]
                    simp only [map_add, map_mul, hy₁₀, hy₂₀, hx₂₀, ha₁, ha₃]
                · rw [hL₀_res,
                    show L_red = _ from
                      unified_slope_of_Y_ne_negY W_red hns_red₁.1 hns_red₂.1 hy_red]
                  have hM₀_res : IsLocalRing.residue R M₀ =
                      xr₁ ^ 2 + xr₁ * xr₂ + xr₂ ^ 2 + W_red.a₂ * (xr₁ + xr₂) +
                        W_red.a₄ - W_red.a₁ * yr₁ := by
                    dsimp [M₀, W_red, WeierstrassCurve.reduction, I, xr₁, xr₂, yr₁]
                    simp only [map_sub, map_add, map_mul, map_pow,
                      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄]
                  rw [hM₀_res, hD₀_res]
              · have hx_K : x₁ ≠ x₂ := fun hx_eqK ↦ hx_red <|
                  congrArg (IsLocalRing.residue R)
                    (IsFractionRing.injective R K (hx₁₀.trans (hx_eqK.trans hx₂₀.symm)))
                have hden_res_ne : IsLocalRing.residue R (x₁₀ - x₂₀) ≠ 0 := by
                  rw [map_sub]; exact sub_ne_zero.mpr hx_red
                obtain ⟨L₀, hL₀_K, hL₀_res⟩ :=
                  dvr_exists_lift_div_of_residue_ne_zero R (K := K) (y₁₀ - y₂₀) (x₁₀ - x₂₀) hden_res_ne
                refine ⟨L₀, ?_, ?_⟩
                · rw [hL₀_K, show L = (y₁ - y₂) / (x₁ - x₂) from
                    WeierstrassCurve.Affine.slope_of_X_ne hx_K, map_sub, map_sub,
                    hx₁₀, hx₂₀, hy₁₀, hy₂₀]
                · rw [hL₀_res, show L_red = (yr₁ - yr₂) / (xr₁ - xr₂) from
                    WeierstrassCurve.Affine.slope_of_X_ne hx_red, map_sub, map_sub]
            let x₃₀ : R := I.toAffine.addX x₁₀ x₂₀ L₀
            let y₃₀ : R := I.toAffine.addY x₁₀ x₂₀ y₁₀ L₀
            set x₃ : K := W_loc.toAffine.addX x₁ x₂ L
            set y₃ : K := W_loc.toAffine.addY x₁ x₂ y₁ L
            have hx₃₀ : algebraMap R K x₃₀ = x₃ := by
              dsimp [x₃₀, x₃, WeierstrassCurve.Affine.addX]
              simp only [map_sub, map_add, map_mul, map_pow, hL₀_K, ha₁, ha₂, hx₁₀, hx₂₀]
            have hy₃₀ : algebraMap R K y₃₀ = y₃ := by
              dsimp [y₃₀, y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
                WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX]
              simp only [map_sub, map_neg, map_add, map_mul, map_pow, hL₀_K,
                ha₁, ha₂, ha₃, hx₁₀, hx₂₀, hy₁₀]
            have hx₃₀_res : IsLocalRing.residue R x₃₀ = W_red.toAffine.addX xr₁ xr₂ L_red := by
              dsimp [x₃₀, W_red, WeierstrassCurve.reduction, WeierstrassCurve.Affine.addX,
                xr₁, xr₂]
              simp only [map_sub, map_add, map_mul, map_pow, hL₀_res]
              rfl
            have hy₃₀_res : IsLocalRing.residue R y₃₀ = W_red.toAffine.addY xr₁ xr₂ yr₁ L_red := by
              dsimp [y₃₀, W_red, WeierstrassCurve.reduction, WeierstrassCurve.Affine.addY,
                WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.addX, xr₁, xr₂, yr₁]
              simp only [map_sub, map_neg, map_add, map_mul, map_pow, hL₀_res]
              rfl
            have hns_red₃ : W_red.toAffine.Nonsingular
                (IsLocalRing.residue R x₃₀) (IsLocalRing.residue R y₃₀) := by
              rw [hx₃₀_res, hy₃₀_res]
              exact W_red.toAffine.nonsingular_add hns_red₁ hns_red₂ hxy_red
            have hns₃ : W_loc.toAffine.Nonsingular x₃ y₃ :=
              W_loc.toAffine.nonsingular_add h₁ h₂ hxy_K
            have hsum_eq : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
                Point.some x₃ y₃ hns₃ :=
              Point.add_some hxy_K
            rw [hsum_eq, hred₁, hred₂, Point.add_some hxy_red]
            refine ⟨Or.inr ⟨x₃₀, y₃₀, hx₃₀, hy₃₀, hns_red₃⟩, ?_⟩
            rw [nonsingularReductionFun_of_lifts R W_loc hx₃₀ hy₃₀ hns_red₃]
            congr 1

theorem add_mem_nonsingularReductionSet {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsMinimal R W_loc]
    {P₁ P₂ : W_loc.toAffine.Point}
    (hP₁ : P₁ ∈ nonsingularReductionSet R W_loc)
    (hP₂ : P₂ ∈ nonsingularReductionSet R W_loc) :
    P₁ + P₂ ∈ nonsingularReductionSet R W_loc :=
  (add_mem_nonsingularReductionSet_and_map_add R hP₁ hP₂).1

/-- **Underlying-Set Theorem for `nonsingularReductionSubgroup`**:
Over any discrete valuation ring `R` (including residue characteristics `2` and `3` and singular
special fibers), `nonsingularReductionSet R W_loc` is already closed under `0`, `+`, and `-`, so
the carrier set of `nonsingularReductionSubgroup R W_loc` equals `nonsingularReductionSet R W_loc`. -/
theorem nonsingularReductionSubgroup_coe (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] :
    (nonsingularReductionSubgroup R W_loc : Set W_loc.toAffine.Point) =
      nonsingularReductionSet R W_loc := by
  let H : AddSubgroup W_loc.toAffine.Point :=
    { carrier := nonsingularReductionSet R W_loc
      zero_mem' := zero_mem_nonsingularReductionSet R W_loc
      add_mem' := fun h₁ h₂ ↦ add_mem_nonsingularReductionSet R h₁ h₂
      neg_mem' := fun h ↦ neg_mem_nonsingularReductionSet R h }
  change (AddSubgroup.closure (H : Set W_loc.toAffine.Point) : Set W_loc.toAffine.Point) =
    (H : Set W_loc.toAffine.Point)
  rw [AddSubgroup.closure_eq]

theorem mem_nonsingularReductionSubgroup_iff (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] (P : W_loc.toAffine.Point) :
    P ∈ nonsingularReductionSubgroup R W_loc ↔ P ∈ nonsingularReductionSet R W_loc := by
  rw [← SetLike.mem_coe, nonsingularReductionSubgroup_coe]

theorem nonsingularReductionFun_add {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsMinimal R W_loc]
    {P₁ P₂ : W_loc.toAffine.Point}
    (hP₁ : P₁ ∈ nonsingularReductionSet R W_loc)
    (hP₂ : P₂ ∈ nonsingularReductionSet R W_loc) :
    nonsingularReductionFun R W_loc (P₁ + P₂) =
      nonsingularReductionFun R W_loc P₁ + nonsingularReductionFun R W_loc P₂ :=
  (add_mem_nonsingularReductionSet_and_map_add R hP₁ hP₂).2

/-- **Smooth-Locus Reduction Homomorphism `W_{loc, 0}(K) →+ W̃_ns(k)`**:
Reduction modulo the maximal ideal of `R` defines an additive group homomorphism from
`nonsingularReductionSubgroup R W_loc` to `(W_loc.reduction R).toAffine.Point`. -/
def nonsingularReductionHom (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] :
    nonsingularReductionSubgroup R W_loc →+ (W_loc.reduction R).toAffine.Point where
  toFun P := nonsingularReductionFun R W_loc P.1
  map_zero' := rfl
  map_add' P₁ P₂ :=
    nonsingularReductionFun_add R
      ((mem_nonsingularReductionSubgroup_iff R W_loc P₁.1).mp P₁.2)
      ((mem_nonsingularReductionSubgroup_iff R W_loc P₂.1).mp P₂.2)

end LocalNonsingularReductionSubgroup

/-! ## Section 3: Tamagawa Number Invariance, Good-Reduction Evaluation, and Finite Support -/

section TamagawaInvarianceAndSupport

section DVRMinimalEquivalence

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem dvr_valuation_u_eq_one_and_integral_variableChange_of_isMinimal
    {W₁ W₂ : WeierstrassCurve K} (hΔ : W₁.Δ ≠ 0)
    [hW₁ : WeierstrassCurve.IsMinimal R W₁] [hW₂ : WeierstrassCurve.IsMinimal R W₂]
    {CK : VariableChange K} (hCK : CK • W₁ = W₂) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (CK.u : K) = 1 ∧
      ∃ CR : VariableChange R, CR.baseChange K = CK := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hIntW₁ : WeierstrassCurve.IsIntegral R W₁ := inferInstance
  have hIntW₂ : WeierstrassCurve.IsIntegral R W₂ := inferInstance
  have hle1 : valuation_Δ_aux R (CK • W₁) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W₁) := by
    have hIntCK : WeierstrassCurve.IsIntegral R (CK • W₁) := hCK.symm ▸ hIntW₂
    by_contra hnot
    have hlt : valuation_Δ_aux R ((1 : VariableChange K) • W₁) < valuation_Δ_aux R (CK • W₁) :=
      lt_of_not_ge hnot
    exact hlt.ne (le_antisymm hlt.le (hW₁.val_Δ_maximal.2 hIntCK hlt.le))
  have hCK_inv : CK⁻¹ • W₂ = W₁ := by rw [← hCK, inv_smul_smul]
  have hle2 : valuation_Δ_aux R (CK⁻¹ • W₂) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W₂) := by
    have hIntInv : WeierstrassCurve.IsIntegral R (CK⁻¹ • W₂) := hCK_inv.symm ▸ hIntW₁
    by_contra hnot
    have hlt : valuation_Δ_aux R ((1 : VariableChange K) • W₂) < valuation_Δ_aux R (CK⁻¹ • W₂) :=
      lt_of_not_ge hnot
    exact hlt.ne (le_antisymm hlt.le (hW₂.val_Δ_maximal.2 hIntInv hlt.le))
  rw [one_smul, hCK] at hle1
  rw [one_smul, hCK_inv] at hle2
  have hval_aux_eq : valuation_Δ_aux R W₂ = valuation_Δ_aux R W₁ := le_antisymm hle1 hle2
  have hval_Δ_eq : v W₂.Δ = v W₁.Δ := by
    have h1 := congrArg Subtype.val hval_aux_eq
    rwa [valuation_Δ_aux_eq_of_isIntegral R W₂, valuation_Δ_aux_eq_of_isIntegral R W₁] at h1
  have hval_Δ_ne0 : v W₁.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ
  have hval_u12 : (v (CK.u : K))⁻¹ ^ 12 = 1 := by
    have hΔ_rel : W₂.Δ = (↑CK.u⁻¹ : K) ^ 12 * W₁.Δ := by
      rw [← hCK, variableChange_Δ]
    rw [hΔ_rel, Valuation.map_mul, Valuation.map_pow, Units.val_inv_eq_inv_val, map_inv₀]
      at hval_Δ_eq
    exact mul_right_cancel₀ hval_Δ_ne0 (hval_Δ_eq.trans (one_mul _).symm)
  have hval_u_ne0 : v (CK.u : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr CK.u.ne_zero
  have hval_u_eq1 : v (CK.u : K) = 1 := by
    rcases lt_trichotomy (v (CK.u : K)) 1 with hlt | heq | hgt
    · have hgt_inv : (1 : ℤᵐ⁰) < (v (CK.u : K))⁻¹ :=
        one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hval_u_ne0, hlt⟩
      exact absurd hval_u12 (one_lt_pow' hgt_inv (by decide : 12 ≠ 0)).ne'
    · exact heq
    · have hlt_inv : (v (CK.u : K))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hpow_lt : (v (CK.u : K))⁻¹ ^ 12 < 1 ^ 12 :=
        pow_lt_pow_left₀ hlt_inv zero_le (by decide : 12 ≠ 0)
      rw [one_pow] at hpow_lt
      exact absurd hval_u12 hpow_lt.ne
  refine ⟨hval_u_eq1, ?_⟩
  obtain ⟨u₀, hu₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hval_u_eq1.le
  have hinv1 : v (↑CK.u⁻¹ : K) ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hval_u_eq1, inv_one]
  obtain ⟨v₀, hv₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hinv1
  have huv : u₀ * v₀ = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, hu₀, hv₀, Units.mul_inv]
  let u_unit : Rˣ := ⟨u₀, v₀, huv, mul_comm u₀ v₀ ▸ huv⟩
  exact variableChange_integral_of_u_integral hCK (u := u_unit) hu₀

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem dvr_integralModel_smul_eq_of_baseChange
    {W₁ W₂ : WeierstrassCurve K} [WeierstrassCurve.IsIntegral R W₁]
    [WeierstrassCurve.IsIntegral R W₂]
    {CR : VariableChange R} (hCR : CR.baseChange K • W₁ = W₂) :
    CR • W₁.integralModel R = W₂.integralModel R := by
  have hinj := IsFractionRing.injective R K
  have heq_map : (CR • W₁.integralModel R).baseChange K = (W₂.integralModel R).baseChange K := by
    calc (CR • W₁.integralModel R).baseChange K
        = (CR.map (algebraMap R K)) • ((W₁.integralModel R).map (algebraMap R K)) :=
            (WeierstrassCurve.map_variableChange (W₁.integralModel R) CR (algebraMap R K)).symm
      _ = CR.baseChange K • (W₁.integralModel R).baseChange K := rfl
      _ = W₂ := by rw [baseChange_integralModel_eq R W₁, hCR]
      _ = (W₂.integralModel R).baseChange K := (baseChange_integralModel_eq R W₂).symm
  ext <;> apply hinj
  · exact congrArg WeierstrassCurve.a₁ heq_map
  · exact congrArg WeierstrassCurve.a₂ heq_map
  · exact congrArg WeierstrassCurve.a₃ heq_map
  · exact congrArg WeierstrassCurve.a₄ heq_map
  · exact congrArg WeierstrassCurve.a₆ heq_map

private theorem addSubgroup_index_eq_of_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₂ ≃+ G₁) (H₁ : AddSubgroup G₁) (H₂ : AddSubgroup G₂)
    (hmem : ∀ x : G₂, x ∈ H₂ ↔ e x ∈ H₁) :
    H₂.index = H₁.index := by
  unfold AddSubgroup.index
  have hle₁ : H₂ ≤ H₁.comap e.toAddMonoidHom := fun x hx ↦ (hmem x).mp hx
  have hle₂ : H₁ ≤ H₂.comap e.symm.toAddMonoidHom := fun y hy ↦
    (hmem (e.symm y)).mpr (by simpa using hy)
  let f := QuotientAddGroup.map H₂ H₁ e.toAddMonoidHom hle₁
  let g := QuotientAddGroup.map H₁ H₂ e.symm.toAddMonoidHom hle₂
  refine Nat.card_congr
    { toFun := f
      invFun := g
      left_inv := fun q ↦ by
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          change QuotientAddGroup.mk (e.symm (e x)) = QuotientAddGroup.mk x
          rw [e.symm_apply_apply]
      right_inv := fun q ↦ by
        induction q using QuotientAddGroup.induction_on with
        | H y =>
          change QuotientAddGroup.mk (e (e.symm y)) = QuotientAddGroup.mk y
          rw [e.apply_symm_apply] }

/-- **Local Tamagawa Index Invariance Across `R`-Minimal Weierstrass Models**:
Over any discrete valuation ring `R` with fraction field `K`, any `CK : VariableChange K` between
two `R`-minimal Weierstrass models `W₁` (`W₁.Δ ≠ 0`) and `W₂ = CK • W₁` induces an index-preserving
isomorphism between `nonsingularReductionSubgroup R W₂` and `nonsingularReductionSubgroup R W₁`. -/
theorem nonsingularReductionSubgroup_index_eq_of_isMinimal
    {W₁ W₂ : WeierstrassCurve K} (hΔ : W₁.Δ ≠ 0)
    [WeierstrassCurve.IsMinimal R W₁] [WeierstrassCurve.IsMinimal R W₂]
    {CK : VariableChange K} (hCK : CK • W₁ = W₂) :
    (nonsingularReductionSubgroup R W₂).index = (nonsingularReductionSubgroup R W₁).index := by
  subst hCK
  obtain ⟨_, CR, hCR⟩ :=
    dvr_valuation_u_eq_one_and_integral_variableChange_of_isMinimal R hΔ (CK := CK) rfl
  have hIM : CR • W₁.integralModel R = (CK • W₁).integralModel R :=
    dvr_integralModel_smul_eq_of_baseChange R (hCR ▸ rfl)
  have hred : (CR.map (IsLocalRing.residue R)) • W₁.reduction R = (CK • W₁).reduction R := by
    dsimp [WeierstrassCurve.reduction]
    rw [WeierstrassCurve.map_variableChange (W₁.integralModel R) CR (IsLocalRing.residue R), hIM]
  have hu_K : algebraMap R K (CR.u : R) = (CK.u : K) := by
    rw [← hCR]; rfl
  have hr_K : algebraMap R K CR.r = CK.r := by
    rw [← hCR]; rfl
  have hs_K : algebraMap R K CR.s = CK.s := by
    rw [← hCR]; rfl
  have ht_K : algebraMap R K CR.t = CK.t := by
    rw [← hCR]; rfl
  have hu_ne : (CK.u : K) ≠ 0 := CK.u.ne_zero
  have hu_mul_inv : (CR.u : R) * (↑CR.u⁻¹ : R) = 1 := Units.mul_inv CR.u
  have hinv_mul_u : (↑CR.u⁻¹ : R) * (CR.u : R) = 1 := Units.inv_mul CR.u
  refine addSubgroup_index_eq_of_addEquiv (variableChangePointEquiv CK W₁)
    (nonsingularReductionSubgroup R W₁) (nonsingularReductionSubgroup R (CK • W₁)) ?_
  intro P
  rw [mem_nonsingularReductionSubgroup_iff, mem_nonsingularReductionSubgroup_iff]
  cases P with
  | zero =>
    change True ↔ variableChangePointFun CK W₁ 0 ∈ nonsingularReductionSet R W₁
    simp [variableChangePointFun, nonsingularReductionSet]
  | some x' y' hns' =>
    change ((¬ ∃ x'₀ : R, algebraMap R K x'₀ = x') ∨
        ∃ (x'₀ y'₀ : R), algebraMap R K x'₀ = x' ∧ algebraMap R K y'₀ = y' ∧
          ((CK • W₁).reduction R).toAffine.Nonsingular
            (IsLocalRing.residue R x'₀) (IsLocalRing.residue R y'₀)) ↔
      ((¬ ∃ x₀ : R, algebraMap R K x₀ = variableChangeX CK x') ∨
        ∃ (x₀ y₀ : R), algebraMap R K x₀ = variableChangeX CK x' ∧
          algebraMap R K y₀ = variableChangeY CK x' y' ∧
          (W₁.reduction R).toAffine.Nonsingular
            (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀))
    have hx_int_iff :
        (∃ x'₀ : R, algebraMap R K x'₀ = x') ↔
          (∃ x₀ : R, algebraMap R K x₀ = variableChangeX CK x') := by
      constructor
      · rintro ⟨x'₀, hx'₀⟩
        refine ⟨(CR.u : R) ^ 2 * x'₀ + CR.r, ?_⟩
        simp only [variableChangeX, map_add, map_mul, map_pow, hu_K, hr_K, hx'₀]
      · rintro ⟨x₀, hx₀⟩
        refine ⟨(↑CR.u⁻¹ : R) ^ 2 * (x₀ - CR.r), ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero 2 hu_ne)
        have h1 : (CK.u : K) ^ 2 * algebraMap R K ((↑CR.u⁻¹ : R) ^ 2 * (x₀ - CR.r)) =
            algebraMap R K (((CR.u : R) * (↑CR.u⁻¹ : R)) ^ 2 * (x₀ - CR.r)) := by
          simp only [map_mul, map_pow, map_sub, hu_K]
          ring
        rw [h1, hu_mul_inv, one_pow, one_mul, map_sub, hx₀, hr_K]
        unfold variableChangeX
        ring
    refine or_congr (not_congr hx_int_iff) ?_
    constructor
    · rintro ⟨x'₀, y'₀, hx'₀, hy'₀, hns_red'⟩
      let x₀ : R := (CR.u : R) ^ 2 * x'₀ + CR.r
      let y₀ : R := (CR.u : R) ^ 3 * y'₀ + (CR.u : R) ^ 2 * CR.s * x'₀ + CR.t
      have hx₀ : algebraMap R K x₀ = variableChangeX CK x' := by
        dsimp [x₀, variableChangeX]
        simp only [map_add, map_mul, map_pow, hu_K, hr_K, hx'₀]
      have hy₀ : algebraMap R K y₀ = variableChangeY CK x' y' := by
        dsimp [y₀, variableChangeY]
        simp only [map_add, map_mul, map_pow, hu_K, hs_K, ht_K, hx'₀, hy'₀]
      have hx₀_res : IsLocalRing.residue R x₀ =
          variableChangeX (CR.map (IsLocalRing.residue R)) (IsLocalRing.residue R x'₀) := by
        dsimp [x₀, variableChangeX]
        simp only [map_add, map_mul, map_pow]
        rfl
      have hy₀_res : IsLocalRing.residue R y₀ =
          variableChangeY (CR.map (IsLocalRing.residue R))
            (IsLocalRing.residue R x'₀) (IsLocalRing.residue R y'₀) := by
        dsimp [y₀, variableChangeY]
        simp only [map_add, map_mul, map_pow]
        rfl
      rw [← hred] at hns_red'
      have hns_red : (W₁.reduction R).toAffine.Nonsingular
          (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) := by
        rw [hx₀_res, hy₀_res]
        exact (variableChange_nonsingular_iff
          (CR.map (IsLocalRing.residue R)) (W₁.reduction R) _ _).mp hns_red'
      exact ⟨x₀, y₀, hx₀, hy₀, hns_red⟩
    · rintro ⟨x₀, y₀, hx₀, hy₀, hns_red⟩
      let x'₀ : R := (↑CR.u⁻¹ : R) ^ 2 * (x₀ - CR.r)
      let y'₀ : R := (↑CR.u⁻¹ : R) ^ 3 * (y₀ - CR.s * (x₀ - CR.r) - CR.t)
      have hx₀_back : (CR.u : R) ^ 2 * x'₀ + CR.r = x₀ := by
        dsimp [x'₀]
        calc (CR.u : R) ^ 2 * ((↑CR.u⁻¹ : R) ^ 2 * (x₀ - CR.r)) + CR.r
            = ((CR.u : R) * (↑CR.u⁻¹ : R)) ^ 2 * (x₀ - CR.r) + CR.r := by ring
          _ = x₀ := by rw [hu_mul_inv]; ring
      have hy₀_back : (CR.u : R) ^ 3 * y'₀ + (CR.u : R) ^ 2 * CR.s * x'₀ + CR.t = y₀ := by
        dsimp [x'₀, y'₀]
        calc (CR.u : R) ^ 3 * ((↑CR.u⁻¹ : R) ^ 3 * (y₀ - CR.s * (x₀ - CR.r) - CR.t)) +
              (CR.u : R) ^ 2 * CR.s * ((↑CR.u⁻¹ : R) ^ 2 * (x₀ - CR.r)) + CR.t
            = ((CR.u : R) * (↑CR.u⁻¹ : R)) ^ 3 * (y₀ - CR.s * (x₀ - CR.r) - CR.t) +
                ((CR.u : R) * (↑CR.u⁻¹ : R)) ^ 2 * CR.s * (x₀ - CR.r) + CR.t := by ring
          _ = y₀ := by rw [hu_mul_inv]; ring
      have hx'₀ : algebraMap R K x'₀ = x' := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hu_ne)
        have h1 : (CK.u : K) ^ 2 * algebraMap R K x'₀ + CK.r = algebraMap R K x₀ := by
          rw [← hu_K, ← hr_K, ← map_pow, ← map_mul, ← map_add, hx₀_back]
        rw [hx₀] at h1
        unfold variableChangeX at h1
        linear_combination h1
      have hy'₀ : algebraMap R K y'₀ = y' := by
        apply mul_left_cancel₀ (pow_ne_zero 3 hu_ne)
        have h1 : (CK.u : K) ^ 3 * algebraMap R K y'₀ +
            (CK.u : K) ^ 2 * CK.s * algebraMap R K x'₀ + CK.t = algebraMap R K y₀ := by
          rw [← hu_K, ← hs_K, ← ht_K, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul,
            ← map_add, ← map_add, hy₀_back]
        rw [hx'₀, hy₀] at h1
        unfold variableChangeY at h1
        linear_combination h1
      have hx₀_res : IsLocalRing.residue R x₀ =
          variableChangeX (CR.map (IsLocalRing.residue R)) (IsLocalRing.residue R x'₀) := by
        rw [← hx₀_back]
        dsimp [variableChangeX]
        simp only [map_add, map_mul, map_pow]
        rfl
      have hy₀_res : IsLocalRing.residue R y₀ =
          variableChangeY (CR.map (IsLocalRing.residue R))
            (IsLocalRing.residue R x'₀) (IsLocalRing.residue R y'₀) := by
        rw [← hy₀_back]
        dsimp [variableChangeY]
        simp only [map_add, map_mul, map_pow]
        rfl
      have hns_red' : ((CK • W₁).reduction R).toAffine.Nonsingular
          (IsLocalRing.residue R x'₀) (IsLocalRing.residue R y'₀) := by
        rw [← hred, variableChange_nonsingular_iff, ← hx₀_res, ← hy₀_res]
        exact hns_red
      exact ⟨x'₀, y'₀, hx'₀, hy'₀, hns_red'⟩

/-- **Good-Reduction Evaluation on Any `R`-Minimal Model**:
If `W_loc : WeierstrassCurve K` has good reduction over `R` (`[WeierstrassCurve.HasGoodReduction R W_loc]`),
then every `K`-rational point reduces to a nonsingular point of the special fiber
(`nonsingularReductionSet R W_loc = Set.univ`), so `nonsingularReductionSubgroup R W_loc = ⊤` and
its index `(nonsingularReductionSubgroup R W_loc).index` equals `1`. -/
theorem nonsingularReductionSet_eq_univ_of_hasGoodReduction
    (W_loc : WeierstrassCurve K) [hgood : WeierstrassCurve.HasGoodReduction R W_loc] :
    nonsingularReductionSet R W_loc = Set.univ := by
  let _ : (W_loc.reduction R).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
  ext P
  simp only [Set.mem_univ, iff_true]
  cases P with
  | zero => trivial
  | some x y hns =>
    by_cases hx : ∃ x₀ : R, algebraMap R K x₀ = x
    · right
      obtain ⟨y₀, hy₀⟩ := exists_integral_y_of_integral_x R hns.1 hx
      obtain ⟨x₀, hx₀⟩ := hx
      have heq_int : (W_loc.integralModel R).toAffine.Equation x₀ y₀ := by
        have heqK := hns.1
        rw [← baseChange_integralModel_eq R W_loc] at heqK
        rw [WeierstrassCurve.Affine.equation_iff] at heqK ⊢
        apply IsFractionRing.injective R K
        simpa only [WeierstrassCurve.baseChange, map_add, map_sub, map_mul, map_pow, map_ofNat,
          WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, hx₀, hy₀] using heqK
      have heq_red : (W_loc.reduction R).toAffine.Equation
          (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) := by
        rw [WeierstrassCurve.Affine.equation_iff] at heq_int ⊢
        have hmap := congrArg (IsLocalRing.residue R) heq_int
        simpa only [WeierstrassCurve.reduction, map_add, map_sub, map_mul, map_pow, map_ofNat,
          WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using hmap
      have hns_red : (W_loc.reduction R).toAffine.Nonsingular
          (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) :=
        ((W_loc.reduction R).toAffine.equation_iff_nonsingular).mp heq_red
      exact ⟨x₀, y₀, hx₀, hy₀, hns_red⟩
    · exact Or.inl hx

theorem nonsingularReductionSubgroup_index_eq_one_of_hasGoodReduction
    (W_loc : WeierstrassCurve K) [WeierstrassCurve.HasGoodReduction R W_loc] :
    (nonsingularReductionSubgroup R W_loc).index = 1 := by
  have htop : nonsingularReductionSubgroup R W_loc = ⊤ := by
    apply SetLike.ext'
    rw [nonsingularReductionSubgroup_coe, nonsingularReductionSet_eq_univ_of_hasGoodReduction]
    rfl
  rw [htop, AddSubgroup.index_top]

end DVRMinimalEquivalence

/-- **`VariableChange ℚ` Invariance of `localTamagawaNumber W p`**:
At every rational prime `p` (including `p = 2, 3` and bad primes), `localTamagawaNumber (C • W) p`
equals `localTamagawaNumber W p`. -/
theorem localTamagawaNumber_variableChange
    (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] :
    localTamagawaNumber (C • W) p = localTamagawaNumber W p := by
  unfold localTamagawaNumber
  let W_p : WeierstrassCurve ℚ_[p] := W.baseChange ℚ_[p]
  let CW_p : WeierstrassCurve ℚ_[p] := (C • W).baseChange ℚ_[p]
  have hCW_p : CW_p = (C.baseChange ℚ_[p]) • W_p := by
    dsimp [CW_p, W_p, WeierstrassCurve.baseChange, VariableChange.baseChange]
    exact WeierstrassCurve.map_variableChange W C (algebraMap ℚ ℚ_[p])
  let W₁ : WeierstrassCurve ℚ_[p] := W_p.minimal ℤ_[p]
  let W₂ : WeierstrassCurve ℚ_[p] := CW_p.minimal ℤ_[p]
  let C₁ : VariableChange ℚ_[p] := (W_p.exists_isMinimal ℤ_[p]).choose
  let C₂ : VariableChange ℚ_[p] := (CW_p.exists_isMinimal ℤ_[p]).choose
  have hW₁ : W₁ = C₁ • W_p := rfl
  have hW₂ : W₂ = C₂ • CW_p := rfl
  let CK : VariableChange ℚ_[p] := C₂ * C.baseChange ℚ_[p] * C₁⁻¹
  have hCK : CK • W₁ = W₂ := by
    rw [hW₁, hW₂, hCW_p]
    change ((C₂ * C.baseChange ℚ_[p]) * C₁⁻¹) • (C₁ • W_p) = _
    rw [mul_smul, inv_smul_smul, mul_smul]
  have hWp_Δ : W_p.Δ ≠ 0 := by
    change (W.map (algebraMap ℚ ℚ_[p])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 ↦ W.Δ'.ne_zero ((algebraMap ℚ ℚ_[p]).injective (h0.trans (map_zero _).symm))
  have hΔ₁ : W₁.Δ ≠ 0 := by
    rw [hW₁, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hWp_Δ
  exact nonsingularReductionSubgroup_index_eq_of_isMinimal ℤ_[p] hΔ₁ hCK

/-- **`VariableChange ℚ` Invariance of `globalTamagawaProduct W`**. -/
theorem globalTamagawaProduct_variableChange
    (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    globalTamagawaProduct (C • W) = globalTamagawaProduct W := by
  unfold globalTamagawaProduct
  congr 1
  funext p
  exact @localTamagawaNumber_variableChange C W _ p.1 ⟨p.2⟩

/-- On any global minimal Weierstrass model `W_min` (`IsGlobalMinimalModel W_min`),
`localTamagawaNumber W_min p` agrees directly with the index of
`nonsingularReductionSubgroup ℤ_[p] (W_min.baseChange ℚ_[p])`. -/
theorem localTamagawaNumber_eq_index_of_isGlobalMinimalModel
    {W_min : WeierstrassCurve ℚ} [W_min.IsElliptic]
    (hmin : IsGlobalMinimalModel W_min) (p : ℕ) [Fact p.Prime] :
    letI : WeierstrassCurve.IsMinimal ℤ_[p] (W_min.baseChange ℚ_[p]) := hmin.2 p
    localTamagawaNumber W_min p =
      (nonsingularReductionSubgroup ℤ_[p] (W_min.baseChange ℚ_[p])).index := by
  let _ : WeierstrassCurve.IsMinimal ℤ_[p] (W_min.baseChange ℚ_[p]) := hmin.2 p
  unfold localTamagawaNumber
  let W_p : WeierstrassCurve ℚ_[p] := W_min.baseChange ℚ_[p]
  let C₁ : VariableChange ℚ_[p] := (W_p.exists_isMinimal ℤ_[p]).choose
  have hCK : C₁ • W_p = W_p.minimal ℤ_[p] := rfl
  have hWp_Δ : W_p.Δ ≠ 0 := by
    change (W_min.map (algebraMap ℚ ℚ_[p])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 ↦ W_min.Δ'.ne_zero ((algebraMap ℚ ℚ_[p]).injective (h0.trans (map_zero _).symm))
  exact nonsingularReductionSubgroup_index_eq_of_isMinimal ℤ_[p] hWp_Δ hCK

/-- If `W_min` is a global minimal model over `ℤ` and `p` does not divide the integer minimal
discriminant `(W_min.integralModel ℤ).Δ`, then `W_min` has good reduction at `p` and
`localTamagawaNumber W_min p = 1`. -/
theorem localTamagawaNumber_eq_one_of_not_dvd_Δ
    {W_min : WeierstrassCurve ℚ} [W_min.IsElliptic]
    (hmin : IsGlobalMinimalModel W_min)
    (p : ℕ) [Fact p.Prime]
    {Δ₀ : ℤ} (hΔ₀ : (Δ₀ : ℚ) = W_min.Δ) (hndvd : ¬ (p : ℤ) ∣ Δ₀) :
    localTamagawaNumber W_min p = 1 := by
  let _ : WeierstrassCurve.IsMinimal ℤ_[p] (W_min.baseChange ℚ_[p]) := hmin.2 p
  rw [localTamagawaNumber_eq_index_of_isGlobalMinimalModel hmin p]
  have hΔ_map : (W_min.baseChange ℚ_[p]).Δ = (Δ₀ : ℚ_[p]) := by
    change (W_min.map (algebraMap ℚ ℚ_[p])).Δ = (Δ₀ : ℚ_[p])
    rw [WeierstrassCurve.map_Δ, ← hΔ₀]
    simp
  have hnorm1 : ‖(W_min.baseChange ℚ_[p]).Δ‖ = 1 := by
    rw [hΔ_map]
    have hΔ₀_ne : Δ₀ ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero (p : ℤ))
    have hcast_ne : (Δ₀ : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hΔ₀_ne
    rw [Padic.norm_eq_zpow_neg_valuation hcast_ne]
    have hcast_q : (Δ₀ : ℚ_[p]) = ((Δ₀ : ℚ) : ℚ_[p]) := by push_cast; rfl
    rw [hcast_q, Padic.valuation_ratCast, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd hndvd]
    simp
  have hval1 : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (W_min.baseChange ℚ_[p]).Δ = 1 :=
    (dvrValuation_padic_eq_one_iff_norm_eq_one p _).mpr hnorm1
  let _ : WeierstrassCurve.HasGoodReduction ℤ_[p] (W_min.baseChange ℚ_[p]) :=
    WeierstrassCurve.HasGoodReduction.mk hval1
  exact nonsingularReductionSubgroup_index_eq_one_of_hasGoodReduction ℤ_[p] (W_min.baseChange ℚ_[p])

/-- **Finiteness of the Global Tamagawa Multiplicative Support**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), `localTamagawaNumber W p = 1`
for all primes `p` outside the finite set of prime divisors of the minimal discriminant `Δ_min ≠ 0`;
in particular `(Function.mulSupport fun p : Nat.Primes ↦ @localTamagawaNumber W p.1 ⟨p.2⟩).Finite`. -/
theorem finite_mulSupport_localTamagawaNumber (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (Function.mulSupport fun p : Nat.Primes ↦ @localTamagawaNumber W p.1 ⟨p.2⟩).Finite := by
  obtain ⟨W_min, hEll_min, ⟨⟨C, hCW⟩, hmin⟩⟩ := exists_isGlobalMinimalModelFor W
  let _ : WeierstrassCurve.IsIntegral ℤ W_min := hmin.1
  let _ : W_min.IsElliptic := hEll_min
  let Δ₀ : ℤ := (W_min.integralModel ℤ).Δ
  have hΔ₀ : (Δ₀ : ℚ) = W_min.Δ := by
    have hbc : ((W_min.integralModel ℤ).baseChange ℚ).Δ = W_min.Δ :=
      congrArg WeierstrassCurve.Δ (baseChange_integralModel_eq ℤ W_min)
    have hmap : ((W_min.integralModel ℤ).baseChange ℚ).Δ = (Δ₀ : ℚ) := by
      change ((W_min.integralModel ℤ).map (algebraMap ℤ ℚ)).Δ = (Δ₀ : ℚ)
      rw [WeierstrassCurve.map_Δ]
      rfl
    exact hmap.symm.trans hbc
  have hΔ₀_ne : Δ₀ ≠ 0 := by
    intro h0
    apply W_min.Δ'.ne_zero
    rw [WeierstrassCurve.coe_Δ', ← hΔ₀, h0, Int.cast_zero]
  have habs_ne : Δ₀.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ₀_ne
  have hfin_pre :
      (Subtype.val ⁻¹' (↑(Nat.divisors Δ₀.natAbs) : Set ℕ) : Set Nat.Primes).Finite :=
    (Finset.finite_toSet (Nat.divisors Δ₀.natAbs)).preimage Subtype.coe_injective.injOn
  refine hfin_pre.subset ?_
  intro p hp
  rw [Function.mem_mulSupport] at hp
  have hc_eq : @localTamagawaNumber W p.1 ⟨p.2⟩ = @localTamagawaNumber W_min p.1 ⟨p.2⟩ := by
    rw [← hCW]
    exact (@localTamagawaNumber_variableChange C W _ p.1 ⟨p.2⟩).symm
  rw [hc_eq] at hp
  have hdvd_Z : (p.1 : ℤ) ∣ Δ₀ := by
    by_contra hndvd
    exact hp (@localTamagawaNumber_eq_one_of_not_dvd_Δ W_min hEll_min hmin p.1 ⟨p.2⟩ Δ₀ hΔ₀ hndvd)
  have hdvd_nat : p.1 ∣ Δ₀.natAbs := Int.natCast_dvd.mp hdvd_Z
  exact Nat.mem_divisors.mpr ⟨hdvd_nat, habs_ne⟩

end TamagawaInvarianceAndSupport

/-! ## Section 4: Rational Torsion Finiteness and `VariableChange ℚ` Invariance -/

section RationalTorsionFiniteness

/-- Every torsion point `Q ∈ W(ℚ)` has canonical Néron–Tate height `0`. -/
theorem neronTateHeight_eq_zero_of_isOfFinAddOrder
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {Q : W.toAffine.Point}
    (hQ : IsOfFinAddOrder Q) :
    neronTateHeight W Q = 0 := by
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hQ
  have hns : neronTateHeight W (n • Q) = (n : ℝ) ^ 2 * neronTateHeight W Q :=
    neronTateHeight_nsmul W Q n
  rw [hn0, neronTateHeight_zero] at hns
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn_pos.ne')
  exact (mul_eq_zero.mp hns.symm).resolve_left hn2

/-- **Finiteness of the Rational Torsion Subgroup `{Q : W.toAffine.Point // IsOfFinAddOrder Q}`**:
Follows unconditionally for every `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) by combining
vanishing of `neronTateHeight` on torsion points, bounded difference between naive and canonical
heights (`exists_naiveHeight_sub_two_neronTateHeight_le`), and Northcott finiteness
(`Northcott.finite_le`). -/
theorem finite_torsionSubtype (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Finite {Q : W.toAffine.Point // IsOfFinAddOrder Q} := by
  obtain ⟨c, _, hc⟩ := exists_naiveHeight_sub_two_neronTateHeight_le W
  have hsub : {Q : W.toAffine.Point | IsOfFinAddOrder Q} ⊆
      {Q : W.toAffine.Point | Point.naiveHeight Q ≤ c} := by
    intro Q hQ
    have h0 : neronTateHeight W Q = 0 := neronTateHeight_eq_zero_of_isOfFinAddOrder W hQ
    have hbound := (abs_le.mp (hc Q)).2
    rw [h0] at hbound
    change Point.naiveHeight Q ≤ c
    linarith
  exact ((Northcott.finite_le c).subset hsub).to_subtype

/-- Strict positivity `0 < torsionCard W` (`0 ∈ W(ℚ)_tors` and `W(ℚ)_tors` is finite). -/
theorem torsionCard_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 < torsionCard W := by
  have _ : Finite {Q : W.toAffine.Point // IsOfFinAddOrder Q} := finite_torsionSubtype W
  have _ : Nonempty {Q : W.toAffine.Point // IsOfFinAddOrder Q} :=
    ⟨⟨0, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, nsmul_zero 1⟩⟩⟩
  unfold torsionCard
  exact Nat.card_pos

/-- `VariableChange ℚ` invariance of `torsionCard W`. -/
theorem torsionCard_variableChange
    (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    torsionCard (C • W) = torsionCard W := by
  unfold torsionCard
  let e := variableChangePointEquiv C W
  have hord : ∀ P : (C • W).toAffine.Point, IsOfFinAddOrder P ↔ IsOfFinAddOrder (e P) := by
    intro P
    simp only [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
    rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff]
  exact Nat.card_congr
    { toFun := fun ⟨P, hP⟩ ↦ ⟨e P, (hord P).mp hP⟩
      invFun := fun ⟨Q, hQ⟩ ↦ ⟨e.symm Q, (hord (e.symm Q)).mpr (by simpa using hQ)⟩
      left_inv := fun ⟨P, _⟩ ↦ Subtype.ext (e.symm_apply_apply P)
      right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext (e.apply_symm_apply Q) }

end RationalTorsionFiniteness

end TruthMines.StrongBsdAndTamagawa

end
