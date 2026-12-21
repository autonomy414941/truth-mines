module

public import TruthMines.StrongBsdAndTamagawa.MordellWeilDescentAndTamagawa
public import TruthMines.StrongBsdAndTamagawa.LocalCompletionKummerAndShaFidelity
public import TruthMines.StrongBsdAndTamagawa.NonCmFullTwoTorsionBsd

/-!
# General Full-Rational-`2`-Torsion `2`-Part Strong BSD Criterion and Unconditional `2`-Selmer, `Ш[2^∞] = 0`, Rank-`0`, Torsion, and Tamagawa Engine on Semistable `X₀(21)^{(q)}` Twists

Establishes:

1. **General Full-Rational-`2`-Torsion `2`-Part Strong BSD Criterion with Explicit Cusp-Form Period
   Hypothesis (`inert_full_two_torsion_strongBsdAtPrime_two_of_cuspForm_period`, `0 sorry`)**:
   Forms the full-rational-`2`-torsion analogue (`E(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ`) alongside the
   `E(ℚ)[2] = 0` and `E(ℚ)[2] ≅ ℤ/2ℤ` cases collected in Theorem 2.14 and Remark 2.15 of
   Banwait & Huang (*Res. Number Theory* 2026, `arXiv:2601.16044v3`), with the weight-`2` modular
   cusp-form and `2`-adic unit period-ratio input stated explicitly in the theorem signature.

2. **Unconditional Algebraic & Cohomological Engine on Semistable `X₀(21)^{(q)}` (`x021TwistMin q`,
   every prime `q ≡ 5, 17, 41 (mod 84)`)**:
   * `IsGlobalMinimalModel (x021TwistMin q)` (`Δ = 3^4 · 7^2 · q^6 = 3969 · q^6`, odd and hence good
     reduction at `2`);
   * `#Sel₂(x021TwistMin q / ℚ) = 4`, `shaPrimary (x021TwistMin q) 2 = ⊥` (`#Ш[2^∞] = 1`
     unconditionally without pre-assuming `Finite (ellipticTateShafarevich (x021TwistMin q))`),
     `IsMordellWeilBasisModTorsion (x021TwistMin q) ![]` (`rank = 0`), and
     `torsionCard (x021TwistMin q) = 4`;
   * exact local Tamagawa numbers `c₂ = 1` (good reduction at `2`), `c₃ = 2`, `c₇ = 2`, `c_q = 4`,
     `c_ℓ = 1` (`ℓ ∉ {3, 7, q}`), and `globalTamagawaProduct (x021TwistMin q) = 16`, so
     `(∏_ℓ c_ℓ) / (#E_tors)² = 16 / 4² = 1` (`v₂ = 0`);
   * `x021TwistMin_classicalCompletionSelmer_and_shaTwo` (classical completion-closure `Sel₂` and
     `Ш[2^∞]` fidelity across `ℝ` and every `ℚ_[ℓ]`).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial Complex UpperHalfPlane MeasureTheory
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical BigOperators Pointwise Topology Real
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: `p`-Primary Vanishing and Classical Completion Equivalences -/

section PrimaryTorsionAndCompletionEquiv

/-- If `A[p] = ⊥`, then the entire `p`-primary subgroup `primaryTorsionSubgroup A p` (`A[p^∞]`) is `⊥`
(with zero global finiteness assumption on `A`). -/
theorem primaryTorsionSubgroup_eq_bot_of_nsmulTorsion_eq_bot {A : Type*} [AddCommGroup A] {p : ℕ}
    (hbot : nsmulTorsionSubgroup A p = ⊥) :
    primaryTorsionSubgroup A p = ⊥ := by
  have hind : ∀ (k : ℕ) (a : A), (p ^ k) • a = 0 → a = 0 := by
    intro k
    induction k with
    | zero =>
      intro a ha
      simpa using ha
    | succ k ih =>
      intro a ha
      rw [pow_succ', mul_nsmul'] at ha
      have hmem : (p ^ k) • a ∈ nsmulTorsionSubgroup A p := ha
      rw [hbot, AddSubgroup.mem_bot] at hmem
      exact ih a hmem
  rw [eq_bot_iff]
  intro a ha
  rcases ha with ⟨k, hk⟩
  rw [AddSubgroup.mem_bot]
  exact hind k a hk

/-- If `Ш(W/ℚ)[p] = ⊥`, then unconditionally `shaPrimary W p = ⊥`, `Finite (shaPrimary W p)`, and
`Nat.card (shaPrimary W p) = 1`, without assuming `Finite (ellipticTateShafarevich W)`. -/
theorem shaPrimary_eq_bot_and_card_one_of_nsmulTorsion_eq_bot
    (W : WeierstrassCurve ℚ) (p : ℕ)
    (hbot : nsmulTorsionSubgroup (ellipticTateShafarevich W) p = ⊥) :
    shaPrimary W p = ⊥ ∧
      Finite (shaPrimary W p) ∧
      Nat.card (shaPrimary W p) = 1 := by
  have hp_bot : shaPrimary W p = ⊥ :=
    primaryTorsionSubgroup_eq_bot_of_nsmulTorsion_eq_bot hbot
  have : Subsingleton (shaPrimary W p) := by
    refine ⟨fun ⟨xv, hxv⟩ ⟨yv, hyv⟩ ↦ ?_⟩
    rw [hp_bot, AddSubgroup.mem_bot] at hxv hyv
    exact Subtype.ext (hxv.trans hyv.symm)
  exact ⟨hp_bot, Finite.of_subsingleton, Nat.card_unique⟩

/-- Canonical additive isomorphism `ellipticSelmer W hm ≃+ classicalCompletionSelmer W hm` induced by
`ellipticSelmer_eq_classicalCompletionSelmer`. -/
def ellipticSelmerCompletionEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    ellipticSelmer W hm ≃+ classicalCompletionSelmer W hm where
  toFun s := ⟨s.1, (ellipticSelmer_eq_classicalCompletionSelmer W hm) ▸ s.2⟩
  invFun s := ⟨s.1, (ellipticSelmer_eq_classicalCompletionSelmer W hm).symm ▸ s.2⟩
  left_inv s := by ext; rfl
  right_inv s := by ext; rfl
  map_add' s₁ s₂ := by ext; rfl

/-- Canonical additive isomorphism between `shaPrimary W p` (`Ш(W/ℚ)[p^∞]`) and the
`p`-primary subgroup of `classicalCompletionTateShafarevich W` across `ℝ` and all `ℚ_[ℓ]`. -/
def shaPrimaryCompletionEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) :
    shaPrimary W p ≃+ primaryTorsionSubgroup (classicalCompletionTateShafarevich W) p where
  toFun x :=
    ⟨⟨x.1.1, (ellipticTateShafarevich_eq_classicalCompletionTateShafarevich W) ▸ x.1.2⟩,
      let ⟨k, hk⟩ := x.2
      ⟨k, Subtype.ext (show (p ^ k) • x.1.1 = 0 from congrArg Subtype.val hk)⟩⟩
  invFun y :=
    ⟨⟨y.1.1, (ellipticTateShafarevich_eq_classicalCompletionTateShafarevich W).symm ▸ y.1.2⟩,
      let ⟨k, hk⟩ := y.2
      ⟨k, Subtype.ext (show (p ^ k) • y.1.1 = 0 from congrArg Subtype.val hk)⟩⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_add' x y := by ext; rfl

/-- Split-cubic Weierstrass model `y² = (x - a₁)(x - a₂)(x - a₃)` over an arbitrary commutative ring. -/
def cubicCurveOver {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(a₁ + a₂ + a₃)
  a₃ := 0
  a₄ := a₁ * a₂ + a₂ * a₃ + a₃ * a₁
  a₆ := -(a₁ * a₂ * a₃)

theorem cubicCurveOver_rat_eq (e₁ e₂ e₃ : ℚ) :
    cubicCurveOver e₁ e₂ e₃ = cubicTwoTorsionCurve e₁ e₂ e₃ := by
  ext <;> simp [cubicCurveOver, cubicTwoTorsionCurve]

theorem cubicCurveOver_baseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (a₁ a₂ a₃ : R) :
    (cubicCurveOver a₁ a₂ a₃).baseChange S =
      cubicCurveOver (algebraMap R S a₁) (algebraMap R S a₂) (algebraMap R S a₃) := by
  ext <;> simp [cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map]

end PrimaryTorsionAndCompletionEquiv

/-! ## Section 2: General Full-Rational-`2`-Torsion `2`-Part Strong BSD Criterion (Missing Case (4) of Banwait–Huang Theorem 2.14) -/

section GeneralFullTwoTorsionCriterion

/-- **General Full-Rational-`2`-Torsion `2`-Part Strong BSD Criterion with Explicit Cusp-Form Period
Hypothesis (`0 sorry`)**:
Let `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) be any rational elliptic curve with global minimal
Weierstrass model `W_min` (`[W_min.IsElliptic]`, `IsGlobalMinimalModelFor W W_min`) such that:
1. `W` has full rational `2`-torsion (`Nat.card (nsmulTorsionSubgroup W.toAffine.Point 2) = 4`);
2. the `2`-Selmer group of `W` is exhausted by `2`-torsion
   (`Finite (ellipticSelmer W two_pos)` and `Nat.card (ellipticSelmer W two_pos) ≤ 4`);
3. the Tamagawa-to-squared-torsion `2`-adic valuation vanishes
   (`(padicValNat 2 (globalTamagawaProduct W) : ℤ) = 2 * (padicValNat 2 (torsionCard W) : ℤ)`); and
4. `f ∈ S₂(Γ₀(M))` (`[NeZero M]`) is a weight-`2` modular cusp form matching `W.LFunction` on
   `q`-expansion (`∀ n ≠ 0, (qExpansion 1 f).coeff n = W.LFunction n`) whose period integral along
   `(0, ∞)` satisfies `2 π ∫_{t > 0} f(i t) dt = realPeriod W_min * q_per` for a positive `2`-adic
   unit `q_per ∈ ℚ_{>0}` (`padicValRat 2 q_per = 0`).

Then unconditionally (without pre-assuming `Finite (ellipticTateShafarevich W)`):
* `Nat.card (ellipticSelmer W two_pos) = 4` and `Nat.card (classicalCompletionSelmer W two_pos) = 4`;
* `IsMordellWeilBasisModTorsion W ![]` (algebraic Mordell–Weil rank `0`);
* `∃ L_an : ℂ → ℂ, HasEntireHasseWeilL W L_an ∧ L_an 1 ≠ 0` (analytic rank `0`);
* `shaPrimary W 2 = ⊥` and `primaryTorsionSubgroup (classicalCompletionTateShafarevich W) 2 = ⊥`; and
* both `StrongBsdAtInfty W` and **`StrongBsdAtPrime W 2`** hold. -/
theorem inert_full_two_torsion_strongBsdAtPrime_two_of_cuspForm_period
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {W_min : WeierstrassCurve ℚ} [hW_min : W_min.IsElliptic]
    (hmin : IsGlobalMinimalModelFor W W_min)
    (h2tors : Nat.card (nsmulTorsionSubgroup W.toAffine.Point 2) = 4)
    (hfin_sel : Finite (ellipticSelmer W two_pos))
    (hsel_le4 : Nat.card (ellipticSelmer W two_pos) ≤ 4)
    (htam_tors :
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      (padicValNat 2 (globalTamagawaProduct W) : ℤ) =
        2 * (padicValNat 2 (torsionCard W) : ℤ))
    (M : ℕ) [NeZero M] (f : CuspForm (gamma0GL M) 2)
    (hq_exp : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ))
    {q_per : ℚ} (hq_pos : 0 < q_per)
    (hper_int :
      (2 * (Real.pi : ℂ)) *
        (∫ t : ℝ in Set.Ioi (0 : ℝ), f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) =
      (((realPeriod W_min * (q_per : ℝ)) : ℝ) : ℂ))
    (hper_unit :
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      padicValRat 2 q_per = 0) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nat.card (ellipticSelmer W two_pos) = 4 ∧
    Nat.card (classicalCompletionSelmer W two_pos) = 4 ∧
    IsMordellWeilBasisModTorsion W ![] ∧
    (∃ L_an : ℂ → ℂ, HasEntireHasseWeilL W L_an ∧ L_an 1 ≠ 0) ∧
    shaPrimary W 2 = ⊥ ∧
    primaryTorsionSubgroup (classicalCompletionTateShafarevich W) 2 = ⊥ ∧
    StrongBsdAtInfty W ∧
    StrongBsdAtPrime W 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r, P, hP⟩ :=
    (@exists_isMordellWeilBasisModTorsion_of_finite_selmer W _ 2 (by norm_num) hfin_sel).2.2
  have hcard_mw :
      Nat.card (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point 2) = 2 ^ r * 4 := by
    rw [card_mordellWeilQuotient W hP two_pos, h2tors]
  let rangeSub := (selmerKummerQuotientHom W two_pos).range
  have hcard_range : Nat.card rangeSub = 2 ^ r * 4 := by
    let e_range :
        (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point 2) ≃+ rangeSub :=
      AddEquiv.ofBijective (selmerKummerQuotientHom W two_pos).rangeRestrict
        ⟨fun x y hxy ↦ selmerKummerQuotientHom_injective W two_pos (congrArg Subtype.val hxy),
         (selmerKummerQuotientHom W two_pos).rangeRestrict_surjective⟩
    rw [← Nat.card_congr e_range.toEquiv, hcard_mw]
  have hfin_sha2 : Finite (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) :=
    Finite.of_equiv _ (ellipticSelmerQuotientEquivShaTorsion W two_pos).toEquiv
  have hsha2_pos : 0 < Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) :=
    Nat.card_pos
  have hcard_sel_prod :
      Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) * (2 ^ r * 4) =
        Nat.card (ellipticSelmer W two_pos) := by
    have hind := AddSubgroup.index_mul_card rangeSub
    unfold AddSubgroup.index at hind
    rw [Nat.card_congr (ellipticSelmerQuotientEquivShaTorsion W two_pos).toEquiv,
      hcard_range] at hind
    exact hind
  have hr_pos_pow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  have hcard_sel4 : Nat.card (ellipticSelmer W two_pos) = 4 := by nlinarith
  have hsha2_card1 : Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) = 1 := by
    nlinarith
  have hpow1 : 2 ^ r = 1 := by nlinarith
  have hr0 : r = 0 := by
    by_contra hr_ne
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hr_ne)
    omega
  subst hr0
  have hsha2_bot : nsmulTorsionSubgroup (ellipticTateShafarevich W) 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    let _ : Fintype (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hsha2_card1
    have hsub : Subsingleton (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) :=
      Fintype.card_le_one_iff_subsingleton.mp hsha2_card1.le
    have hEq : (⟨x, hx⟩ : nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) = 0 :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val hEq
  obtain ⟨hsha_bot, hsha_fin, hsha_card1⟩ :=
    shaPrimary_eq_bot_and_card_one_of_nsmulTorsion_eq_bot W 2 hsha2_bot
  have hall_tors : ∀ Q : W.toAffine.Point, IsOfFinAddOrder Q := by
    intro Q
    obtain ⟨T, c, hT, hQ⟩ := hP.2 Q
    rw [hQ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact hT
  have hbasis0 : IsMordellWeilBasisModTorsion W ![] :=
    isMordellWeilBasisModTorsion_empty_of_forall_torsion W hall_tors
  let eSel := ellipticSelmerCompletionEquiv W two_pos
  let eSha := shaPrimaryCompletionEquiv W 2
  have hcomp_sel4 : Nat.card (classicalCompletionSelmer W two_pos) = 4 := by
    rw [← Nat.card_congr eSel.toEquiv, hcard_sel4]
  have hcomp_sha_bot :
      primaryTorsionSubgroup (classicalCompletionTateShafarevich W) 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    let y : shaPrimary W 2 := eSha.symm ⟨x, hx⟩
    have hy : y = 0 := by
      rcases y with ⟨y_val, hy_mem⟩
      rw [hsha_bot, AddSubgroup.mem_bot] at hy_mem
      exact Subtype.ext hy_mem
    have hx0 : (⟨x, hx⟩ : primaryTorsionSubgroup (classicalCompletionTateShafarevich W) 2) = 0 := by
      have happ := eSha.apply_symm_apply ⟨x, hx⟩
      change eSha y = ⟨x, hx⟩ at happ
      rw [hy, map_zero] at happ
      exact happ.symm
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val hx0)
  let D : AnalyticBsdData W :=
    analyticBsdData_rank_zero_of_cuspForm_period W hmin hall_tors M f hq_exp hq_pos hper_int
  have hDq_an : D.q_an = q_per := rfl
  have hDr : D.r = 0 := rfl
  have hL_ne : D.L_an 1 ≠ 0 := by
    intro h0
    have hord_ne : analyticOrderAt D.L_an 1 ≠ (0 : ENat) :=
      (AnalyticAt.analyticOrderAt_ne_zero (D.hasEntireHasseWeilL.1 1 trivial)).mpr h0
    rw [D.analyticOrderAt_one, hDr, Nat.cast_zero] at hord_ne
    exact hord_ne rfl
  have hv_one : padicValNat 2 (1 : ℕ) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by decide)
  have hbsd2 : StrongBsdAtPrime W 2 := by
    refine ⟨D.W_min, D.isElliptic_W_min, D.r, D.P, D.L_an, D.q_an,
      D.isGlobalMinimalModelFor, D.isMordellWeilBasisModTorsion,
      finite_torsionSubtype W, hsha_fin,
      finite_mulSupport_localTamagawaNumber W,
      D.hasEntireHasseWeilL, D.analyticOrderAt_one, D.q_an_pos.ne',
      D.tendsto_leadingCoeff, ?_⟩
    have hsc1 : shaPrimaryCard W 2 = 1 := hsha_card1
    have htam_eq :
        (padicValNat 2 (globalTamagawaProduct W) : ℤ) =
          2 * (padicValNat 2 (torsionCard W) : ℤ) := htam_tors
    rw [hDq_an, hper_unit, hsc1, hv_one]
    omega
  exact ⟨hcard_sel4, hcomp_sel4, hbasis0, ⟨D.L_an, D.hasEntireHasseWeilL, hL_ne⟩,
    hsha_bot, hcomp_sha_bot, ⟨D⟩, hbsd2⟩

/-- **General Full-Rational-`2`-Torsion `2`-Part Strong BSD Criterion with Nonzero Period Ratio
(`q_per ≠ 0`, `0 sorry`)**:
Strengthens `inert_full_two_torsion_strongBsdAtPrime_two_of_cuspForm_period` by requiring only
`q_per ≠ 0` and `padicValRat 2 q_per = 0` (matching Definition 2.3 of Banwait & Huang
`arXiv:2601.16044v3`, where `StrongBsdAtPrime W 2` and `L_an 1 ≠ 0` depend only on `q_per ∈ ℚˣ`
being a `2`-adic unit, without requiring `0 < q_per`). When `0 < q_per` also holds,
`StrongBsdAtInfty W` follows immediately. -/
theorem inert_full_two_torsion_strongBsdAtPrime_two_of_cuspForm_period_ne_zero
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {W_min : WeierstrassCurve ℚ} [hW_min : W_min.IsElliptic]
    (hmin : IsGlobalMinimalModelFor W W_min)
    (h2tors : Nat.card (nsmulTorsionSubgroup W.toAffine.Point 2) = 4)
    (hfin_sel : Finite (ellipticSelmer W two_pos))
    (hsel_le4 : Nat.card (ellipticSelmer W two_pos) ≤ 4)
    (htam_tors :
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      (padicValNat 2 (globalTamagawaProduct W) : ℤ) =
        2 * (padicValNat 2 (torsionCard W) : ℤ))
    (M : ℕ) [NeZero M] (f : CuspForm (gamma0GL M) 2)
    (hq_exp : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ))
    {q_per : ℚ} (hq_ne : q_per ≠ 0)
    (hper_int :
      (2 * (Real.pi : ℂ)) *
        (∫ t : ℝ in Set.Ioi (0 : ℝ), f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) =
      (((realPeriod W_min * (q_per : ℝ)) : ℝ) : ℂ))
    (hper_unit :
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      padicValRat 2 q_per = 0) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nat.card (ellipticSelmer W two_pos) = 4 ∧
    Nat.card (classicalCompletionSelmer W two_pos) = 4 ∧
    IsMordellWeilBasisModTorsion W ![] ∧
    (∃ L_an : ℂ → ℂ, HasEntireHasseWeilL W L_an ∧ L_an 1 ≠ 0) ∧
    shaPrimary W 2 = ⊥ ∧
    primaryTorsionSubgroup (classicalCompletionTateShafarevich W) 2 = ⊥ ∧
    (0 < q_per → StrongBsdAtInfty W) ∧
    StrongBsdAtPrime W 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r, P, hP⟩ :=
    (@exists_isMordellWeilBasisModTorsion_of_finite_selmer W _ 2 (by norm_num) hfin_sel).2.2
  have hcard_mw :
      Nat.card (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point 2) = 2 ^ r * 4 := by
    rw [card_mordellWeilQuotient W hP two_pos, h2tors]
  let rangeSub := (selmerKummerQuotientHom W two_pos).range
  have hcard_range : Nat.card rangeSub = 2 ^ r * 4 := by
    let e_range :
        (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point 2) ≃+ rangeSub :=
      AddEquiv.ofBijective (selmerKummerQuotientHom W two_pos).rangeRestrict
        ⟨fun x y hxy ↦ selmerKummerQuotientHom_injective W two_pos (congrArg Subtype.val hxy),
         (selmerKummerQuotientHom W two_pos).rangeRestrict_surjective⟩
    rw [← Nat.card_congr e_range.toEquiv, hcard_mw]
  have hfin_sha2 : Finite (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) :=
    Finite.of_equiv _ (ellipticSelmerQuotientEquivShaTorsion W two_pos).toEquiv
  have hsha2_pos : 0 < Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) :=
    Nat.card_pos
  have hcard_sel_prod :
      Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) * (2 ^ r * 4) =
        Nat.card (ellipticSelmer W two_pos) := by
    have hind := AddSubgroup.index_mul_card rangeSub
    unfold AddSubgroup.index at hind
    rw [Nat.card_congr (ellipticSelmerQuotientEquivShaTorsion W two_pos).toEquiv,
      hcard_range] at hind
    exact hind
  have hr_pos_pow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  have hcard_sel4 : Nat.card (ellipticSelmer W two_pos) = 4 := by nlinarith
  have hsha2_card1 : Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) = 1 := by
    nlinarith
  have hpow1 : 2 ^ r = 1 := by nlinarith
  have hr0 : r = 0 := by
    by_contra hr_ne
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hr_ne)
    omega
  subst hr0
  have hsha2_bot : nsmulTorsionSubgroup (ellipticTateShafarevich W) 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    let _ : Fintype (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hsha2_card1
    have hsub : Subsingleton (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) :=
      Fintype.card_le_one_iff_subsingleton.mp hsha2_card1.le
    have hEq : (⟨x, hx⟩ : nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) = 0 :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val hEq
  obtain ⟨hsha_bot, hsha_fin, hsha_card1⟩ :=
    shaPrimary_eq_bot_and_card_one_of_nsmulTorsion_eq_bot W 2 hsha2_bot
  have hall_tors : ∀ Q : W.toAffine.Point, IsOfFinAddOrder Q := by
    intro Q
    obtain ⟨T, c, hT, hQ⟩ := hP.2 Q
    rw [hQ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact hT
  have hbasis0 : IsMordellWeilBasisModTorsion W (![] : Fin 0 → W.toAffine.Point) :=
    isMordellWeilBasisModTorsion_empty_of_forall_torsion W hall_tors
  let eSel := ellipticSelmerCompletionEquiv W two_pos
  let eSha := shaPrimaryCompletionEquiv W 2
  have hcomp_sel4 : Nat.card (classicalCompletionSelmer W two_pos) = 4 := by
    rw [← Nat.card_congr eSel.toEquiv, hcard_sel4]
  have hcomp_sha_bot :
      primaryTorsionSubgroup (classicalCompletionTateShafarevich W) 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    let y : shaPrimary W 2 := eSha.symm ⟨x, hx⟩
    have hy : y = 0 := by
      rcases y with ⟨y_val, hy_mem⟩
      rw [hsha_bot, AddSubgroup.mem_bot] at hy_mem
      exact Subtype.ext hy_mem
    have hx0 : (⟨x, hx⟩ : primaryTorsionSubgroup (classicalCompletionTateShafarevich W) 2) = 0 := by
      have happ := eSha.apply_symm_apply ⟨x, hx⟩
      change eSha y = ⟨x, hx⟩ at happ
      rw [hy, map_zero] at happ
      exact happ.symm
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val hx0)
  let L_an : ℂ → ℂ := modularHasseWeilL M f
  have hL : HasEntireHasseWeilL W L_an :=
    hasEntireHasseWeilL_of_cuspForm_Gamma0 W M f hq_exp
  have han1 : AnalyticAt ℂ L_an 1 := hL.1 1 (Set.mem_univ 1)
  have hc_ne :
      (((realPeriod W_min * bsdRegulator W (![] : Fin 0 → W.toAffine.Point) *
        (q_per : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (realPeriod_pos W_min).ne' ?_)
      (Rat.cast_ne_zero.mpr hq_ne))
    rw [bsdRegulator_empty_eq_one]
    exact one_ne_zero
  have hlead :
      iteratedDeriv 0 L_an 1 =
        (Nat.factorial 0 : ℂ) *
          (((realPeriod W_min * bsdRegulator W (![] : Fin 0 → W.toAffine.Point) *
            (q_per : ℝ)) : ℝ) : ℂ) := by
    rw [iteratedDeriv_zero]
    dsimp [L_an]
    rw [modularHasseWeilL_one_eq_period_integral M f, hper_int, bsdRegulator_empty_eq_one]
    simp
  obtain ⟨hord, htend⟩ :=
    (analyticOrderAt_and_tendsto_iff_iteratedDeriv han1 hc_ne).mpr
      ⟨fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, hlead⟩
  have hL_ne : L_an 1 ≠ 0 := by
    intro h0
    have hord_ne : analyticOrderAt L_an 1 ≠ (0 : ENat) :=
      (AnalyticAt.analyticOrderAt_ne_zero han1).mpr h0
    rw [hord, Nat.cast_zero] at hord_ne
    exact hord_ne rfl
  have hv_one : padicValNat 2 (1 : ℕ) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by decide)
  have hbsd2 : StrongBsdAtPrime W 2 := by
    refine ⟨W_min, hW_min, 0, ![], L_an, q_per, hmin, hbasis0,
      finite_torsionSubtype W, hsha_fin, finite_mulSupport_localTamagawaNumber W,
      hL, hord, hq_ne, htend, ?_⟩
    have hsc1 : shaPrimaryCard W 2 = 1 := hsha_card1
    have htam_eq :
        (padicValNat 2 (globalTamagawaProduct W) : ℤ) =
          2 * (padicValNat 2 (torsionCard W) : ℤ) := htam_tors
    rw [hper_unit, hsc1, hv_one]
    omega
  refine ⟨hcard_sel4, hcomp_sel4, hbasis0, ⟨L_an, hL, hL_ne⟩,
    hsha_bot, hcomp_sha_bot, fun hq_pos ↦ ?_, hbsd2⟩
  exact ⟨analyticBsdData_rank_zero_of_cuspForm_period W hmin hall_tors M f hq_exp hq_pos hper_int⟩

end GeneralFullTwoTorsionCriterion

/-! ## Section 3: Global Minimality, Full `2`-Torsion, `2`-Selmer, Torsion, and Tamagawa Numbers of Semistable `X₀(21)^{(q)}` (`x021TwistMin q`) -/

section NonCmX021TwistAlgebraicEngine

/-- Integer Weierstrass model `y² + x y = x³ + ((q - 1) / 4) x² - 4 q² x - q³` of `x021TwistMin q`
when `q % 4 = 1`. -/
def x021TwistMinInt (q : ℕ) : WeierstrassCurve ℤ where
  a₁ := 1
  a₂ := ((q : ℤ) - 1) / 4
  a₃ := 0
  a₄ := -4 * (q : ℤ) ^ 2
  a₆ := -(q : ℤ) ^ 3

theorem x021TwistMinInt_baseChange_rat {q : ℕ} (hq4 : q % 4 = 1) :
    (x021TwistMinInt q).baseChange ℚ = x021TwistMin q := by
  have hdvd : (4 : ℤ) ∣ ((q : ℤ) - 1) := by omega
  ext
  · simp [x021TwistMinInt, x021TwistMin]
  · simp only [x021TwistMinInt, x021TwistMin, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Int.mul_ediv_cancel_left k (by decide)]
    have hk_q : ((q : ℚ) - 1) = 4 * (k : ℚ) := by exact_mod_cast hk
    rw [hk_q]
    change (k : ℚ) = 4 * (k : ℚ) / 4
    ring
  · simp [x021TwistMinInt, x021TwistMin]
  · simp [x021TwistMinInt, x021TwistMin]
  · simp [x021TwistMinInt, x021TwistMin]

theorem x021TwistMin_isIntegral {q : ℕ} (hq4 : q % 4 = 1) :
    WeierstrassCurve.IsIntegral ℤ (x021TwistMin q) :=
  ⟨x021TwistMinInt q, (x021TwistMinInt_baseChange_rat hq4).symm⟩

/-- **Global Minimality of `x021TwistMin q` (`0 sorry`)**:
For every prime `q ∉ {3, 7}` with `q % 4 = 1` (`Δ = 3969 · q^6 = 3^4 · 7^2 · q^6`), `x021TwistMin q`
is a global minimal Weierstrass model over `ℤ` (`IsGlobalMinimalModel (x021TwistMin q)`). -/
theorem x021TwistMin_isGlobalMinimalModel (q : ℕ) [hq : Fact q.Prime]
    (hq4 : q % 4 = 1) (hq3 : q ≠ 3) (hq7 : q ≠ 7) :
    IsGlobalMinimalModel (x021TwistMin q) := by
  let _ : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hq.1.ne_zero
  refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve (x021TwistMin q)
    (x021TwistMin_isIntegral hq4) (Δ₀ := 3969 * (q : ℤ) ^ 6)
    (by rw [x021TwistMin_Δ]; push_cast; rfl) ?_
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hnatAbs : ((3969 * (q : ℤ) ^ 6 : ℤ)).natAbs = 3969 * q ^ 6 := by
    have hnonneg : (0 : ℤ) ≤ 3969 * (q : ℤ) ^ 6 := by positivity
    have hcast : (((3969 * (q : ℤ) ^ 6 : ℤ).natAbs : ℕ) : ℤ) = ((3969 * q ^ 6 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hnonneg]
      push_cast
      ring
    exact Nat.cast_injective hcast
  rw [hnatAbs, padicValNat.mul (by norm_num) (pow_ne_zero 6 hq.1.ne_zero), padicValNat.pow]
  by_cases hpq : p = q
  · subst hpq
    have hnd3969 : ¬ (p ∣ 3969) := by
      intro hd
      have hfactor : 3969 = 3 ^ 4 * 7 ^ 2 := by norm_num
      rw [hfactor] at hd
      rcases hp.dvd_mul.mp hd with hd3 | hd7
      · exact hq3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
          (hp.dvd_of_dvd_pow hd3)).resolve_left hp.ne_one)
      · exact hq7 ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) p
          (hp.dvd_of_dvd_pow hd7)).resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hnd3969, padicValNat.self hp.one_lt]
    omega
  · have hndq : ¬ (p ∣ q) := fun hd ↦
      hpq ((hq.1.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hndq, mul_zero, add_zero]
    by_contra hge
    have hdvd : p ^ 12 ∣ 3969 :=
      (padicValNat_dvd_iff_le (by norm_num)).mpr (Nat.le_of_not_lt hge)
    have hle : p ^ 12 ≤ 3969 := Nat.le_of_dvd (by norm_num) hdvd
    have h2 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp.two_le 12
    omega

theorem x021MinCurve_isGlobalMinimalModel : IsGlobalMinimalModel x021MinCurve := by
  have h3969 : (x021MinCurveInt.baseChange ℚ) = x021MinCurve := x021MinCurveInt_baseChange_rat
  refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve x021MinCurve
    ⟨x021MinCurveInt, h3969.symm⟩ (Δ₀ := 3969)
    (by rw [x021MinCurve_Δ]; norm_num) ?_
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  change padicValNat p 3969 < 12
  by_contra hge
  have hdvd : p ^ 12 ∣ 3969 :=
    (padicValNat_dvd_iff_le (by norm_num)).mpr (Nat.le_of_not_lt hge)
  have hle : p ^ 12 ≤ 3969 := Nat.le_of_dvd (by norm_num) hdvd
  have h2 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp.two_le 12
  omega

/-- Full rational `2`-torsion `#(x021TwistMin q)(ℚ)[2] = 4` for every `q > 0` (`0 sorry`). -/
theorem x021TwistMin_card_two_torsion {q : ℕ} (hq : 0 < q) :
    Nat.card (nsmulTorsionSubgroup (x021TwistMin q).toAffine.Point 2) = 4 := by
  have h12 : (-8 * (q : ℚ)) ≠ -(q : ℚ) := by
    have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq; linarith
  have h23 : (-(q : ℚ)) ≠ 8 * (q : ℚ) := by
    have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq; linarith
  have h31 : (8 * (q : ℚ)) ≠ -8 * (q : ℚ) := by
    have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq; linarith
  have hcub_eq : x021TwistCubic q = cubicTwoTorsionCurve (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) := by
    ext <;> simp [x021TwistCubic, splitCubicCurve, cubicTwoTorsionCurve]
  let e_pt := variableChangePointEquiv x021CubicToMinChange (x021TwistCubic q)
  rw [← x021CubicToMinChange_smul q]
  let e_tors :
      nsmulTorsionSubgroup (x021CubicToMinChange • x021TwistCubic q).toAffine.Point 2 ≃
        nsmulTorsionSubgroup (x021TwistCubic q).toAffine.Point 2 :=
    { toFun := fun ⟨P, hP⟩ ↦ ⟨e_pt P, by change (2 : ℕ) • e_pt P = 0; rw [← map_nsmul, hP, map_zero]⟩
      invFun := fun ⟨Q, hQ⟩ ↦
        ⟨e_pt.symm Q, by change (2 : ℕ) • e_pt.symm Q = 0; rw [← map_nsmul, hQ, map_zero]⟩
      left_inv := fun ⟨P, _⟩ ↦ Subtype.ext (e_pt.symm_apply_apply P)
      right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext (e_pt.apply_symm_apply Q) }
  rw [Nat.card_congr e_tors, hcub_eq]
  exact card_rational_two_torsion_cubic h12 h23 h31

/-- At every prime `p ∉ {3, 7, q}` (in particular at `p = 2`!), `x021TwistMin q` has good reduction
and `localTamagawaNumber (x021TwistMin q) p = 1` (`0 sorry`). -/
theorem x021TwistMin_localTamagawaNumber_of_not_bad {q : ℕ} [hq : Fact q.Prime]
    (hq4 : q % 4 = 1) (hq3 : q ≠ 3) (hq7 : q ≠ 7)
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hpq : p ≠ q) :
    letI : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hq.1.ne_zero
    localTamagawaNumber (x021TwistMin q) p = 1 := by
  let _ : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hq.1.ne_zero
  refine localTamagawaNumber_eq_one_of_not_dvd_Δ (x021TwistMin_isGlobalMinimalModel q hq4 hq3 hq7) p
    (Δ₀ := 3969 * (q : ℤ) ^ 6) (by rw [x021TwistMin_Δ]; push_cast; rfl) ?_
  intro hdvd
  have hnat : p ∣ ((3969 * (q : ℤ) ^ 6 : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
  have hnatAbs : ((3969 * (q : ℤ) ^ 6 : ℤ)).natAbs = 3 ^ 4 * 7 ^ 2 * q ^ 6 := by
    have hnonneg : (0 : ℤ) ≤ 3969 * (q : ℤ) ^ 6 := by positivity
    have hcast : (((3969 * (q : ℤ) ^ 6 : ℤ).natAbs : ℕ) : ℤ) =
        ((3 ^ 4 * 7 ^ 2 * q ^ 6 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hnonneg]; push_cast; norm_num
    exact Nat.cast_injective hcast
  rw [hnatAbs] at hnat
  rcases hp.1.dvd_mul.mp hnat with hd37 | hdq
  · rcases hp.1.dvd_mul.mp hd37 with hd3 | hd7
    · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
        (hp.1.dvd_of_dvd_pow hd3)).resolve_left hp.1.ne_one)
    · exact hp7 ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) p
        (hp.1.dvd_of_dvd_pow hd7)).resolve_left hp.1.ne_one)
  · exact hpq ((hq.1.eq_one_or_self_of_dvd p
      (hp.1.dvd_of_dvd_pow hdq)).resolve_left hp.1.ne_one)

/-- **Good Reduction at `2` (`c₂(x021TwistMin q) = 1`, `0 sorry`)**:
Because `Δ(x021TwistMin q) = 3969 · q^6` is odd, `x021TwistMin q` has good reduction at `2` and
`localTamagawaNumber (x021TwistMin q) 2 = 1`. -/
theorem x021TwistMin_localTamagawaNumber_two {q : ℕ} (hadm : IsX021AdmissiblePrime q) :
    letI : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hadm.1.ne_zero
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    localTamagawaNumber (x021TwistMin q) 2 = 1 := by
  obtain ⟨hq_prime, hq4, hq3, hq7⟩ := isX021AdmissiblePrime_iff_mod.mp hadm
  let _ : Fact q.Prime := ⟨hq_prime⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact x021TwistMin_localTamagawaNumber_of_not_bad hq4 (by omega) (by omega) 2
    (by decide) (by decide) (by omega)

/-- Split-cubic `2`-torsion model `y² = (x + 8 q)(x + q)(x - 8 q)` of `X₀(21)^{(q)}`, isomorphic
over `ℚ` to `x021TwistMin q` via `x021CubicToMinChange`. -/
abbrev x021AlgTwist (q : ℕ) : WeierstrassCurve ℚ :=
  cubicTwoTorsionCurve (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ))

theorem x021AlgTwist_eq_x021TwistCubic (q : ℕ) :
    x021AlgTwist q = x021TwistCubic q := by
  ext <;> simp [x021AlgTwist, x021TwistCubic, splitCubicCurve, cubicTwoTorsionCurve]

theorem x021CubicToMinChange_smul_algTwist (q : ℕ) :
    x021CubicToMinChange • x021AlgTwist q = x021TwistMin q := by
  rw [x021AlgTwist_eq_x021TwistCubic, x021CubicToMinChange_smul]

theorem x021Twist_h12 {q : ℕ} (hq : 0 < q) : (-8 * (q : ℚ)) ≠ -(q : ℚ) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  linarith

theorem x021Twist_h23 {q : ℕ} (hq : 0 < q) : (-(q : ℚ)) ≠ (8 * (q : ℚ)) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  linarith

theorem x021Twist_h31 {q : ℕ} (hq : 0 < q) : (8 * (q : ℚ)) ≠ (-8 * (q : ℚ)) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  linarith

theorem x021AlgTwist_Δ (q : ℕ) : (x021AlgTwist q).Δ = 16257024 * (q : ℚ) ^ 6 := by
  rw [x021AlgTwist, cubicTwoTorsionCurve_Δ]
  ring

instance instIsEllipticX021AlgTwist (q : ℕ) [hq : NeZero q] : (x021AlgTwist q).IsElliptic :=
  cubicTwoTorsionCurve_isElliptic
    (x021Twist_h12 (Nat.pos_of_ne_zero hq.1))
    (x021Twist_h23 (Nat.pos_of_ne_zero hq.1))
    (x021Twist_h31 (Nat.pos_of_ne_zero hq.1))

theorem x021AlgTwist_isIntegral (q : ℕ) : WeierstrassCurve.IsIntegral ℤ (x021AlgTwist q) := by
  refine ⟨cubicCurveOver (-8 * (q : ℤ)) (-(q : ℤ)) (8 * (q : ℤ)), ?_⟩
  rw [cubicCurveOver_baseChange]
  simp only [map_neg, map_mul, map_ofNat, map_natCast, cubicCurveOver_rat_eq, x021AlgTwist]

/-- At every odd prime `p ≠ 2`, `(x021AlgTwist q).baseChange ℚ_[p]` (`q` prime, `q ∉ {3, 7}`) is
minimal over `ℤ_[p]` (`v_3 = 4`, `v_7 = 2`, `v_q = 6`, all `< 12`). -/
theorem x021AlgTwist_isMinimal_odd {q : ℕ} [hq : Fact q.Prime]
    (hq3 : q ≠ 3) (hq7 : q ≠ 7) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    WeierstrassCurve.IsMinimal ℤ_[p] ((x021AlgTwist q).baseChange ℚ_[p]) := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  obtain ⟨W_Z, hW_Z⟩ := (x021AlgTwist_isIntegral q).integral
  have _ : WeierstrassCurve.IsIntegral ℤ_[p] ((x021AlgTwist q).baseChange ℚ_[p]) := by
    refine ⟨W_Z.map (algebraMap ℤ ℤ_[p]), ?_⟩
    rw [hW_Z]
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have _ : ((x021AlgTwist q).baseChange ℚ_[p]).IsElliptic :=
    cubicTwoTorsionCurve_baseChange_isElliptic
      (x021Twist_h12 hq.1.pos) (x021Twist_h23 hq.1.pos) (x021Twist_h31 hq.1.pos)
  set Δ₀ : ℤ := 16257024 * (q : ℤ) ^ 6
  have hΔ_p : ((x021AlgTwist q).baseChange ℚ_[p]).Δ = ((Δ₀ : ℚ) : ℚ_[p]) := by
    change ((x021AlgTwist q).map (algebraMap ℚ ℚ_[p])).Δ = ((Δ₀ : ℚ) : ℚ_[p])
    rw [WeierstrassCurve.map_Δ, x021AlgTwist_Δ]
    dsimp [Δ₀]; push_cast; rfl
  have hval_lt : padicValNat p Δ₀.natAbs < 12 := by
    have hnatAbs : Δ₀.natAbs = 2 ^ 12 * (3969 * q ^ 6) := by
      have hnonneg : (0 : ℤ) ≤ Δ₀ := by dsimp [Δ₀]; positivity
      have hcast : ((Δ₀.natAbs : ℕ) : ℤ) = ((2 ^ 12 * (3969 * q ^ 6) : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hnonneg]; dsimp [Δ₀]; ring
      exact Nat.cast_injective hcast
    rw [hnatAbs, padicValNat.mul (by norm_num) (Nat.mul_ne_zero (by norm_num) (pow_ne_zero 6 hq.1.ne_zero))]
    have hnd2 : ¬ (p ∣ 2 ^ 12) := fun hd ↦
      hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
        (hp.1.dvd_of_dvd_pow hd)).resolve_left hp.1.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hnd2, zero_add,
      padicValNat.mul (by norm_num) (pow_ne_zero 6 hq.1.ne_zero), padicValNat.pow]
    by_cases hpq : p = q
    · subst hpq
      have hnd3969 : ¬ (p ∣ 3969) := by
        intro hd
        have hf : 3969 = 3 ^ 4 * 7 ^ 2 := by norm_num
        rw [hf] at hd
        rcases hp.1.dvd_mul.mp hd with hd3 | hd7
        · exact hq3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
            (hp.1.dvd_of_dvd_pow hd3)).resolve_left hp.1.ne_one)
        · exact hq7 ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) p
            (hp.1.dvd_of_dvd_pow hd7)).resolve_left hp.1.ne_one)
      rw [padicValNat.eq_zero_of_not_dvd hnd3969, padicValNat.self hp.1.one_lt]
      omega
    · have hndq : ¬ (p ∣ q) := fun hd ↦
        hpq ((hq.1.eq_one_or_self_of_dvd p hd).resolve_left hp.1.ne_one)
      rw [padicValNat.eq_zero_of_not_dvd hndq, mul_zero, add_zero]
      by_contra hge
      have hdvd : p ^ 12 ∣ 3969 :=
        (padicValNat_dvd_iff_le (by norm_num)).mpr (Nat.le_of_not_lt hge)
      have hle : p ^ 12 ≤ 3969 := Nat.le_of_dvd (by norm_num) hdvd
      have h2 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp.1.two_le 12
      omega
  have hv_lt : ((x021AlgTwist q).baseChange ℚ_[p]).Δ.valuation < 12 := by
    rw [hΔ_p, Padic.valuation_ratCast, padicValRat.of_int]
    unfold padicValInt
    exact_mod_cast hval_lt
  exact isMinimal_padic_of_valuation_Δ_lt_twelve ((x021AlgTwist q).baseChange ℚ_[p]) hv_lt

/-- Kummer images in `(FieldSquareClass ℚ)²` of `{0, (-8q, 0), (-q, 0), (8q, 0)}` on
`x021AlgTwist q`: `(0, 0)`, `([7], [-7q])`, `([7q], [-7])`, `([q], [q])`. -/
theorem x021Twist_torsion_kummer_images {q : ℕ} (hq : 0 < q) :
    let _ : NeZero q := ⟨hq.ne'⟩
    let h12 := x021Twist_h12 hq
    let h23 := x021Twist_h23 hq
    let h31 := x021Twist_h31 hq
    let W := x021AlgTwist q
    let eG := cubicGlobalCohomologyEquiv h12 h23 h31
    have h7 : (7 : ℚ) ≠ 0 := by norm_num
    have hneg7 : (-7 : ℚ) ≠ 0 := by norm_num
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h7q : (7 * (q : ℚ)) ≠ 0 := mul_ne_zero h7 hq_ne
    have hneg7q : (-7 * (q : ℚ)) ≠ 0 := mul_ne_zero hneg7 hq_ne
    eG (globalKummerHom W two_pos 0) = (0, 0) ∧
    eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₁ h12 h23 h31))) =
      (fieldSquareClassOf ℚ h7, fieldSquareClassOf ℚ hneg7q) ∧
    eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₂ h12 h23 h31))) =
      (fieldSquareClassOf ℚ h7q, fieldSquareClassOf ℚ hneg7) ∧
    eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₃ h12 h23 h31))) =
      (fieldSquareClassOf ℚ hq_ne, fieldSquareClassOf ℚ hq_ne) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let h12 := x021Twist_h12 hq
  let h23 := x021Twist_h23 hq
  let h31 := x021Twist_h31 hq
  let W := x021AlgTwist q
  let eG := cubicGlobalCohomologyEquiv h12 h23 h31
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨by rw [map_zero, map_zero]; rfl, ?_, ?_, ?_⟩
  · rw [cubicGlobalCohomologyEquiv_globalKummerHom h12 h23 h31]
    dsimp [x021AlgTwist]
    rw [AddEquiv.apply_symm_apply]
    dsimp [cubicClassicalKummer, cubicTorsionPt₁]
    split_ifs with hx1
    · apply Prod.ext
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨4 * (q : ℚ), mul_ne_zero (by norm_num) hq_ne, by ring⟩
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by ring⟩
    · exact (hx1 rfl).elim
  · rw [cubicGlobalCohomologyEquiv_globalKummerHom h12 h23 h31]
    dsimp [x021AlgTwist]
    rw [AddEquiv.apply_symm_apply]
    dsimp [cubicClassicalKummer, cubicTorsionPt₂]
    split_ifs with hx1 hx2
    · exact (h12 hx1.symm).elim
    · apply Prod.ext
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by ring⟩
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨3 * (q : ℚ), mul_ne_zero (by norm_num) hq_ne, by ring⟩
    · exact (hx2 rfl).elim
  · rw [cubicGlobalCohomologyEquiv_globalKummerHom h12 h23 h31]
    dsimp [x021AlgTwist]
    rw [AddEquiv.apply_symm_apply]
    dsimp [cubicClassicalKummer, cubicTorsionPt₃]
    split_ifs with hx1 hx2
    · exact (h31 hx1).elim
    · exact (h23 hx2.symm).elim
    · apply Prod.ext
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨4, by norm_num, by simp; ring⟩
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨3, by norm_num, by simp; ring⟩

/-- Real-place sign constraint (`v = ∞`): for every `P ∈ (x021AlgTwist q)(ℝ)` (`q > 0`),
the first Kummer coordinate has `0 < a`. -/
theorem x021Twist_real_first_coord_pos {q : ℕ} (hq : 0 < q)
    (P : ((x021AlgTwist q).toAffine.baseChange ℝ).Point)
    {a : ℤ} (ha : (a : ℚ) ≠ 0)
    (hmatch : (cubicClassicalKummer (x021Twist_h12 hq) (x021Twist_h23 hq) (x021Twist_h31 hq) ℝ P).1 =
      mapFieldSquareClassHom (algebraMap ℚ ℝ) (fieldSquareClassOf ℚ ha)) :
    0 < a := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have ha_real_ne : algebraMap ℚ ℝ (a : ℚ) ≠ 0 :=
    fun h ↦ ha ((map_eq_zero (algebraMap ℚ ℝ)).mp h)
  rw [mapFieldSquareClassHom_of (algebraMap ℚ ℝ) ha] at hmatch
  have hpos_of_sq : ∀ {c : ℝ} (hc : c ≠ 0), 0 < c →
      fieldSquareClassOf ℝ hc = fieldSquareClassOf ℝ ha_real_ne → 0 < a := by
    intro c hc hc_pos heq
    obtain ⟨r, hr_ne, hcr⟩ := (fieldSquareClassOf_eq_iff hc ha_real_ne).mp heq
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
    have ha_r_pos : (0 : ℝ) < (a : ℝ) := by
      have : algebraMap ℚ ℝ (a : ℚ) = (a : ℝ) := by simp
      rw [this] at hcr
      have hmul_pos : 0 < (a : ℝ) * r ^ 2 := by linarith
      exact pos_of_mul_pos_left hmul_pos hr2_pos.le
    exact_mod_cast ha_r_pos
  rcases P with _ | @⟨x, y, h⟩
  · dsimp [cubicClassicalKummer] at hmatch
    rw [← fieldSquareClassOf_one ℝ] at hmatch
    exact hpos_of_sq one_ne_zero one_pos hmatch
  · dsimp [cubicClassicalKummer] at hmatch
    split_ifs at hmatch with hx1 hx2
    · refine hpos_of_sq _ ?_ hmatch
      simp only [map_mul, map_sub, map_neg, map_ofNat, map_natCast]
      nlinarith
    · refine hpos_of_sq _ ?_ hmatch
      simp only [map_sub, map_neg, map_mul, map_ofNat, map_natCast]
      nlinarith
    · refine hpos_of_sq _ ?_ hmatch
      have heq :=
        (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
      simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq hx1 ⊢
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      by_contra hnot
      have hle : x - -8 * (q : ℝ) ≤ 0 := not_lt.mp hnot
      have hlt : x - -8 * (q : ℝ) < 0 := lt_of_le_of_ne hle (sub_ne_zero.mpr hx1)
      have h2_lt : x - -(q : ℝ) < 0 := by linarith
      have h3_lt : x - 8 * (q : ℝ) < 0 := by linarith
      have hprod_neg : (x - -8 * (q : ℝ)) * (x - -(q : ℝ)) * (x - 8 * (q : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hlt h2_lt) h3_lt
      linarith

theorem hasEvenPadicNorm_of_norm_eq {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]}
    (hxy : ‖x‖ = ‖y‖) (hx : HasEvenPadicNorm p x) :
    HasEvenPadicNorm p y := by
  rcases hx with ⟨m, hm⟩
  exact ⟨m, hxy.symm.trans hm⟩

theorem hasEvenPadicNorm_of_mul_left {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}
    (_hx_ne : x ≠ 0) (hx : HasEvenPadicNorm p x) (hxy : HasEvenPadicNorm p (x * y)) :
    HasEvenPadicNorm p y := by
  rcases hx with ⟨m₁, hm₁⟩
  rcases hxy with ⟨m₂, hm₂⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.pos
  have hm₁_ne : (p : ℝ) ^ (2 * m₁) ≠ 0 := zpow_ne_zero _ hp_pos.ne'
  refine ⟨m₂ - m₁, ?_⟩
  rw [norm_mul, hm₁] at hm₂
  have hy_eq : ‖y‖ = (p : ℝ) ^ (2 * m₂) * ((p : ℝ) ^ (2 * m₁))⁻¹ := by
    apply mul_left_cancel₀ hm₁_ne
    rw [hm₂, ← mul_assoc, mul_comm ((p : ℝ) ^ (2 * m₁)) ((p : ℝ) ^ (2 * m₂)),
      mul_assoc, mul_inv_cancel₀ hm₁_ne, mul_one]
  rw [hy_eq, ← zpow_neg, ← zpow_add₀ hp_pos.ne']
  congr 1; ring

/-- Good-reduction local elimination (`ℓ ∉ {2, 3, 7, q}`): both squarefree representatives `a, b`
satisfy `¬ (ℓ ∣ a.natAbs)` and `¬ (ℓ ∣ b.natAbs)`. -/
theorem x021Twist_good_prime_not_dvd {q ℓ : ℕ} (hq : 0 < q) [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) (hℓ7 : ℓ ≠ 7) (hℓ_ndq : ¬ (ℓ ∣ q))
    (P : ((x021AlgTwist q).toAffine.baseChange ℚ_[ℓ]).Point)
    {a b : ℤ} (ha : (a : ℚ) ≠ 0) (hb : (b : ℚ) ≠ 0)
    (ha_sqf : ¬ (ℓ ^ 2 ∣ a.natAbs)) (hb_sqf : ¬ (ℓ ^ 2 ∣ b.natAbs))
    (hmatch : cubicClassicalKummer (x021Twist_h12 hq) (x021Twist_h23 hq) (x021Twist_h31 hq) ℚ_[ℓ] P =
      (mapFieldSquareClassHom (algebraMap ℚ ℚ_[ℓ]) (fieldSquareClassOf ℚ ha),
       mapFieldSquareClassHom (algebraMap ℚ ℚ_[ℓ]) (fieldSquareClassOf ℚ hb))) :
    ¬ (ℓ ∣ a.natAbs) ∧ ¬ (ℓ ∣ b.natAbs) := by
  have h2_nd : ¬ (ℓ ∣ 2) := fun hd ↦
    hℓ2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two ℓ hd).resolve_left hℓ.1.ne_one)
  have h3_nd : ¬ (ℓ ∣ 3) := fun hd ↦
    hℓ3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three ℓ hd).resolve_left hℓ.1.ne_one)
  have h7_nd : ¬ (ℓ ∣ 7) := fun hd ↦
    hℓ7 ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) ℓ hd).resolve_left hℓ.1.ne_one)
  have hn2 : ‖(2 : ℚ_[ℓ])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h2_nd
  have hn3 : ‖(3 : ℚ_[ℓ])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h3_nd
  have hn7 : ‖(7 : ℚ_[ℓ])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h7_nd
  have hn8 : ‖(8 : ℚ_[ℓ])‖ = 1 := by
    have : (8 : ℚ_[ℓ]) = (2 : ℚ_[ℓ]) ^ 3 := by norm_num
    rw [this, norm_pow, hn2]; norm_num
  have hnq : ‖(q : ℚ_[ℓ])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hℓ_ndq
  have ha_p_ne : algebraMap ℚ ℚ_[ℓ] (a : ℚ) ≠ 0 :=
    fun h ↦ ha ((map_eq_zero (algebraMap ℚ ℚ_[ℓ])).mp h)
  have hb_p_ne : algebraMap ℚ ℚ_[ℓ] (b : ℚ) ≠ 0 :=
    fun h ↦ hb ((map_eq_zero (algebraMap ℚ ℚ_[ℓ])).mp h)
  have h1 := (congrArg Prod.fst hmatch).trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[ℓ]) ha)
  have h2 := (congrArg Prod.snd hmatch).trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[ℓ]) hb)
  have hfinish : ∀ {c₁ c₂ : ℚ_[ℓ]} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0),
      HasEvenPadicNorm ℓ c₁ → HasEvenPadicNorm ℓ c₂ →
      fieldSquareClassOf ℚ_[ℓ] hc₁ = fieldSquareClassOf ℚ_[ℓ] ha_p_ne →
      fieldSquareClassOf ℚ_[ℓ] hc₂ = fieldSquareClassOf ℚ_[ℓ] hb_p_ne →
      ¬ (ℓ ∣ a.natAbs) ∧ ¬ (ℓ ∣ b.natAbs) := by
    intro c₁ c₂ hc₁ hc₂ hev₁ hev₂ heq₁ heq₂
    have hea : HasEvenPadicNorm ℓ (a : ℚ_[ℓ]) := by
      have : algebraMap ℚ ℚ_[ℓ] (a : ℚ) = (a : ℚ_[ℓ]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc₁ ha_p_ne heq₁).mp hev₁
    have heb : HasEvenPadicNorm ℓ (b : ℚ_[ℓ]) := by
      have : algebraMap ℚ ℚ_[ℓ] (b : ℚ) = (b : ℚ_[ℓ]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc₂ hb_p_ne heq₂).mp hev₂
    exact ⟨not_dvd_natAbs_of_hasEvenPadicNorm ha_sqf hea,
      not_dvd_natAbs_of_hasEvenPadicNorm hb_sqf heb⟩
  rcases P with _ | @⟨x, y, h⟩
  · dsimp [cubicClassicalKummer] at h1 h2
    rw [← fieldSquareClassOf_one ℚ_[ℓ]] at h1 h2
    exact hfinish one_ne_zero one_ne_zero
      (hasEvenPadicNorm_of_norm_eq_one norm_one)
      (hasEvenPadicNorm_of_norm_eq_one norm_one) h1 h2
  · dsimp [cubicClassicalKummer] at h1 h2
    split_ifs at h1 h2 with hx1 hx2
    · have hn_c2 : ‖algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ) - -(q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ) - -(q : ℚ)) = -(7 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by
          simp; ring
        rw [this, norm_mul, norm_neg, hn7, hnq, mul_one]
      have hn_c1 : ‖algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ) - -(q : ℚ)) *
          algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ) - 8 * (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ) - 8 * (q : ℚ)) =
            -((2 : ℚ_[ℓ]) ^ 4) * (q : ℚ_[ℓ]) := by simp; ring
        rw [norm_mul, hn_c2, one_mul, this, norm_mul, norm_neg, norm_pow, hn2, hnq]; norm_num
      exact hfinish _ _ (hasEvenPadicNorm_of_norm_eq_one hn_c1)
        (hasEvenPadicNorm_of_norm_eq_one hn_c2) h1 h2
    · have hn_c1 : ‖algebraMap ℚ ℚ_[ℓ] (-(q : ℚ) - -8 * (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[ℓ] (-(q : ℚ) - -8 * (q : ℚ)) = (7 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by
          simp; ring
        rw [this, norm_mul, hn7, hnq, mul_one]
      have hn_c2 : ‖algebraMap ℚ ℚ_[ℓ] (-(q : ℚ) - -8 * (q : ℚ)) *
          algebraMap ℚ ℚ_[ℓ] (-(q : ℚ) - 8 * (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[ℓ] (-(q : ℚ) - 8 * (q : ℚ)) =
            -((3 : ℚ_[ℓ]) ^ 2) * (q : ℚ_[ℓ]) := by simp; ring
        rw [norm_mul, hn_c1, one_mul, this, norm_mul, norm_neg, norm_pow, hn3, hnq]; norm_num
      exact hfinish _ _ (hasEvenPadicNorm_of_norm_eq_one hn_c1)
        (hasEvenPadicNorm_of_norm_eq_one hn_c2) h1 h2
    · by_cases hx3 : x = algebraMap ℚ ℚ_[ℓ] (8 * (q : ℚ))
      · have hn_c1 : ‖x - algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ))‖ = 1 := by
          rw [hx3]
          have : algebraMap ℚ ℚ_[ℓ] (8 * (q : ℚ)) - algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ)) =
              (2 : ℚ_[ℓ]) ^ 4 * (q : ℚ_[ℓ]) := by simp; ring
          rw [this, norm_mul, norm_pow, hn2, hnq]; norm_num
        have hn_c2 : ‖x - algebraMap ℚ ℚ_[ℓ] (-(q : ℚ))‖ = 1 := by
          rw [hx3]
          have : algebraMap ℚ ℚ_[ℓ] (8 * (q : ℚ)) - algebraMap ℚ ℚ_[ℓ] (-(q : ℚ)) =
              (3 : ℚ_[ℓ]) ^ 2 * (q : ℚ_[ℓ]) := by simp; ring
          rw [this, norm_mul, norm_pow, hn3, hnq]; norm_num
        exact hfinish _ _ (hasEvenPadicNorm_of_norm_eq_one hn_c1)
          (hasEvenPadicNorm_of_norm_eq_one hn_c2) h1 h2
      · have heq :=
          (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
        have hf1_ne : x - algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx1
        have hf2_ne : x - algebraMap ℚ ℚ_[ℓ] (-(q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx2
        have hf3_ne : x - algebraMap ℚ ℚ_[ℓ] (8 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx3
        have hy_ne : y ≠ 0 := by
          intro hy0
          rw [hy0, zero_pow two_ne_zero] at heq
          exact mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne heq.symm
        by_cases hx_gt1 : 1 < ‖x‖
        · have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_gt1; linarith
          have hne1 : ‖algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ)) = -(8 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by simp
            rw [this, norm_mul, norm_neg, hn8, hnq, mul_one]; exact hx_gt1
          have hne2 : ‖algebraMap ℚ ℚ_[ℓ] (-(q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[ℓ] (-(q : ℚ)) = -(q : ℚ_[ℓ]) := by simp
            rw [this, norm_neg, hnq]; exact hx_gt1
          have hne3 : ‖algebraMap ℚ ℚ_[ℓ] (8 * (q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[ℓ] (8 * (q : ℚ)) = (8 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by simp
            rw [this, norm_mul, hn8, hnq, mul_one]; exact hx_gt1
          have hn_f1 : ‖x - algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne1)
          have hn_f2 : ‖x - algebraMap ℚ ℚ_[ℓ] (-(q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne2)
          have hn_f3 : ‖x - algebraMap ℚ ℚ_[ℓ] (8 * (q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne3)
          have hy2_norm : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
            have hn := congrArg norm heq
            rw [norm_pow, norm_mul, norm_mul, hn_f1, hn_f2, hn_f3] at hn
            linarith [show ‖x‖ * ‖x‖ * ‖x‖ = ‖x‖ ^ 3 by ring]
          have hev_x := hasEvenPadicNorm_of_norm_cube_eq_sq hx_ne hy_ne hy2_norm
          exact hfinish _ _
            (hasEvenPadicNorm_of_norm_eq hn_f1.symm hev_x)
            (hasEvenPadicNorm_of_norm_eq hn_f2.symm hev_x) h1 h2
        · have hx_le1 : ‖x‖ ≤ 1 := not_lt.mp hx_gt1
          set f1 := x - algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ))
          set f2 := x - algebraMap ℚ ℚ_[ℓ] (-(q : ℚ))
          set f3 := x - algebraMap ℚ ℚ_[ℓ] (8 * (q : ℚ))
          have hf1_le1 : ‖f1‖ ≤ 1 := by
            dsimp [f1]; rw [sub_eq_add_neg]
            refine (Padic.nonarchimedean _ _).trans (max_le hx_le1 ?_)
            have : -algebraMap ℚ ℚ_[ℓ] (-8 * (q : ℚ)) = (8 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by simp
            rw [this, norm_mul, hn8, hnq, mul_one]
          have hf2_le1 : ‖f2‖ ≤ 1 := by
            dsimp [f2]; rw [sub_eq_add_neg]
            refine (Padic.nonarchimedean _ _).trans (max_le hx_le1 ?_)
            have : -algebraMap ℚ ℚ_[ℓ] (-(q : ℚ)) = (q : ℚ_[ℓ]) := by simp
            rw [this, hnq]
          have hf3_le1 : ‖f3‖ ≤ 1 := by
            dsimp [f3]; rw [sub_eq_add_neg]
            refine (Padic.nonarchimedean _ _).trans (max_le hx_le1 ?_)
            have : -algebraMap ℚ ℚ_[ℓ] (8 * (q : ℚ)) = -(8 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by simp
            rw [this, norm_mul, norm_neg, hn8, hnq, mul_one]
          have hnot12 : ¬ (‖f1‖ < 1 ∧ ‖f2‖ < 1) := by
            rintro ⟨hlt1, hlt2⟩
            have hdiff : f1 - f2 = (7 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by
              dsimp [f1, f2]; simp; ring
            have hn_diff : ‖f1 - f2‖ = 1 := by rw [hdiff, norm_mul, hn7, hnq, mul_one]
            have hlt_diff : ‖f1 - f2‖ < 1 := by
              rw [sub_eq_add_neg]
              exact (Padic.nonarchimedean _ _).trans_lt (max_lt hlt1 (by rwa [norm_neg]))
            linarith
          have hnot13 : ¬ (‖f1‖ < 1 ∧ ‖f3‖ < 1) := by
            rintro ⟨hlt1, hlt3⟩
            have hdiff : f1 - f3 = (2 : ℚ_[ℓ]) ^ 4 * (q : ℚ_[ℓ]) := by
              dsimp [f1, f3]; simp; ring
            have hn_diff : ‖f1 - f3‖ = 1 := by rw [hdiff, norm_mul, norm_pow, hn2, hnq]; norm_num
            have hlt_diff : ‖f1 - f3‖ < 1 := by
              rw [sub_eq_add_neg]
              exact (Padic.nonarchimedean _ _).trans_lt (max_lt hlt1 (by rwa [norm_neg]))
            linarith
          have hnot23 : ¬ (‖f2‖ < 1 ∧ ‖f3‖ < 1) := by
            rintro ⟨hlt2, hlt3⟩
            have hdiff : f2 - f3 = (3 : ℚ_[ℓ]) ^ 2 * (q : ℚ_[ℓ]) := by
              dsimp [f2, f3]; simp; ring
            have hn_diff : ‖f2 - f3‖ = 1 := by rw [hdiff, norm_mul, norm_pow, hn3, hnq]; norm_num
            have hlt_diff : ‖f2 - f3‖ < 1 := by
              rw [sub_eq_add_neg]
              exact (Padic.nonarchimedean _ _).trans_lt (max_lt hlt2 (by rwa [norm_neg]))
            linarith
          have hev_prod : HasEvenPadicNorm ℓ (f1 * f2 * f3) :=
            hasEvenPadicNorm_of_norm_eq_sq hy_ne (by rw [← norm_pow, heq])
          have hev_f1 : HasEvenPadicNorm ℓ f1 := by
            rcases lt_or_eq_of_le hf1_le1 with hlt1 | heq1
            · have hn2_1 : ‖f2‖ = 1 :=
                le_antisymm hf2_le1 (not_lt.mp fun hlt2 ↦ hnot12 ⟨hlt1, hlt2⟩)
              have hn3_1 : ‖f3‖ = 1 :=
                le_antisymm hf3_le1 (not_lt.mp fun hlt3 ↦ hnot13 ⟨hlt1, hlt3⟩)
              refine hasEvenPadicNorm_of_norm_eq ?_ hev_prod
              rw [norm_mul, norm_mul, hn2_1, hn3_1, mul_one, mul_one]
            · exact hasEvenPadicNorm_of_norm_eq_one heq1
          have hev_f2 : HasEvenPadicNorm ℓ f2 := by
            rcases lt_or_eq_of_le hf2_le1 with hlt2 | heq2
            · have hn1_1 : ‖f1‖ = 1 :=
                le_antisymm hf1_le1 (not_lt.mp fun hlt1 ↦ hnot12 ⟨hlt1, hlt2⟩)
              have hn3_1 : ‖f3‖ = 1 :=
                le_antisymm hf3_le1 (not_lt.mp fun hlt3 ↦ hnot23 ⟨hlt2, hlt3⟩)
              refine hasEvenPadicNorm_of_norm_eq ?_ hev_prod
              rw [norm_mul, norm_mul, hn1_1, hn3_1, one_mul, mul_one]
            · exact hasEvenPadicNorm_of_norm_eq_one heq2
          exact hfinish _ _ hev_f1 hev_f2 h1 h2

/-- Reusable `3`-adic exclusion on `(x021AlgTwist q)(ℚ_[3])` when `q % 3 = 2`:
no affine `3`-adic point `(x, y)` on `x021AlgTwist q` satisfies `‖x + (q : ℚ_[3])‖ = (3 : ℝ)⁻¹`. -/
theorem x021Twist_padic_three_norm_add_q_ne_third {q : ℕ} (hq3 : q % 3 = 2) :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∀ {x y : ℚ_[3]}, ((x021AlgTwist q).toAffine.baseChange ℚ_[3]).Nonsingular x y →
      ‖x + (q : ℚ_[3])‖ ≠ (3 : ℝ)⁻¹ := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnorm3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p (p := 3)
  have hnorm9 : ‖(9 : ℚ_[3])‖ = (9 : ℝ)⁻¹ := by
    have : (9 : ℚ_[3]) = (3 : ℚ_[3]) ^ 2 := by norm_num
    rw [this, norm_pow, hnorm3]; norm_num
  have h7_nd : ¬ (3 ∣ 7) := by decide
  have hq_nd : ¬ (3 ∣ q) := by omega
  have hn7 : ‖(7 : ℚ_[3])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h7_nd
  have hnq : ‖(q : ℚ_[3])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hq_nd
  have hq_mod3 : (q : ZMod 3) = 2 := by
    have hnat : q = 3 * (q / 3) + 2 := by omega
    conv_lhs => rw [hnat]
    push_cast
    have h3z : (3 : ZMod 3) = 0 := rfl
    rw [h3z, zero_mul, zero_add]
  have hnot_sq_2_zmod3 : ∀ z : ZMod 3, z ^ 2 ≠ 2 := by decide
  intro x y h hnorm_eq
  have hu_norm : ‖(x + (q : ℚ_[3])) / 3‖ = 1 := by
    rw [norm_div, hnorm_eq, hnorm3]; norm_num
  let u : ℤ_[3] := ⟨(x + (q : ℚ_[3])) / 3, hu_norm.le⟩
  have hx_eq : x = 3 * (u : ℚ_[3]) - (q : ℚ_[3]) := by
    change x = 3 * ((x + (q : ℚ_[3])) / 3) - (q : ℚ_[3]); ring
  have heq :=
    (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
  simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
  rw [hx_eq] at heq
  have hy_fac :
      y ^ 2 = 9 * ((3 * (u : ℚ_[3]) + 7 * (q : ℚ_[3])) * (u : ℚ_[3]) *
        ((u : ℚ_[3]) - 3 * (q : ℚ_[3]))) := by
    linear_combination heq
  have hn_a : ‖3 * (u : ℚ_[3]) + 7 * (q : ℚ_[3])‖ = 1 := by
    have hlt : ‖3 * (u : ℚ_[3])‖ < ‖7 * (q : ℚ_[3])‖ := by
      rw [norm_mul, hnorm3, hu_norm, norm_mul, hn7, hnq]; norm_num
    rw [add_comm]
    exact (padic_norm_add_eq_left_of_lt hlt).trans (by rw [norm_mul, hn7, hnq, mul_one])
  have hn_c : ‖(u : ℚ_[3]) - 3 * (q : ℚ_[3])‖ = 1 := by
    have hlt : ‖-(3 * (q : ℚ_[3]))‖ < ‖(u : ℚ_[3])‖ := by
      rw [norm_neg, norm_mul, hnorm3, hnq, hu_norm]; norm_num
    rw [sub_eq_add_neg]
    exact (padic_norm_add_eq_left_of_lt hlt).trans hu_norm
  have hy2_norm : ‖y‖ ^ 2 = (9 : ℝ)⁻¹ := by
    have hn := congrArg norm hy_fac
    rw [norm_pow, norm_mul, norm_mul, norm_mul, hnorm9, hn_a, hu_norm, hn_c] at hn
    linarith
  have hy_norm : ‖y‖ = (3 : ℝ)⁻¹ := by nlinarith [norm_nonneg y]
  have hw_norm : ‖y / 3‖ = 1 := by rw [norm_div, hy_norm, hnorm3]; norm_num
  let w : ℤ_[3] := ⟨y / 3, hw_norm.le⟩
  have hw_int : w ^ 2 = (3 * u + 7 * (q : ℤ_[3])) * u * (u - 3 * (q : ℤ_[3])) := by
    apply Subtype.ext
    change (y / 3) ^ 2 =
      (3 * (u : ℚ_[3]) + 7 * (q : ℚ_[3])) * (u : ℚ_[3]) * ((u : ℚ_[3]) - 3 * (q : ℚ_[3]))
    linear_combination (1 / 9 : ℚ_[3]) * hy_fac
  have hm := congrArg (PadicInt.toZMod (p := 3)) hw_int
  have hu_bar_ne : PadicInt.toZMod u ≠ 0 := by
    intro h0
    have hmem : u ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact h0
    have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one u).mp
      ((IsLocalRing.residue_eq_zero_iff u).mpr hmem)
    change ‖(u : ℚ_[3])‖ < 1 at hlt; linarith
  have h3_0 : (3 : ZMod 3) = 0 := rfl
  have h72 : (7 : ZMod 3) * 2 = 2 := rfl
  simp only [map_pow, map_mul, map_add, map_sub, map_ofNat, map_natCast, hq_mod3, h3_0, h72] at hm
  have hsq : (PadicInt.toZMod w / PadicInt.toZMod u) ^ 2 = 2 := by
    field_simp [hu_bar_ne]
    linear_combination hm
  exact hnot_sq_2_zmod3 _ hsq

/-- **`3`-Adic Valuation Elimination (`v = 3`, `q % 3 = 2`)**:
At `p = 3` (where `x021TwistMin q` has nonsplit multiplicative `I_4` reduction), every point
`P ∈ (x021AlgTwist q)(ℚ_[3])` has even `3`-adic norm on both Kummer coordinates, so
`¬ (3 ∣ a.natAbs) ∧ ¬ (3 ∣ b.natAbs)` for squarefree `a, b`. -/
theorem x021Twist_padic_three_not_dvd {q : ℕ} (hq3 : q % 3 = 2) :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∀ (P : ((x021AlgTwist q).toAffine.baseChange ℚ_[3]).Point)
      {a b : ℤ} (ha : (a : ℚ) ≠ 0) (hb : (b : ℚ) ≠ 0)
      (ha_sqf : ¬ (3 ^ 2 ∣ a.natAbs)) (hb_sqf : ¬ (3 ^ 2 ∣ b.natAbs)),
      cubicClassicalKummer
        (x021Twist_h12 (by omega : 0 < q))
        (x021Twist_h23 (by omega : 0 < q))
        (x021Twist_h31 (by omega : 0 < q)) ℚ_[3] P =
        (mapFieldSquareClassHom (algebraMap ℚ ℚ_[3]) (fieldSquareClassOf ℚ ha),
         mapFieldSquareClassHom (algebraMap ℚ ℚ_[3]) (fieldSquareClassOf ℚ hb)) →
      ¬ (3 ∣ a.natAbs) ∧ ¬ (3 ∣ b.natAbs) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnorm3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p (p := 3)
  have hnorm9 : ‖(9 : ℚ_[3])‖ = (9 : ℝ)⁻¹ := by
    have : (9 : ℚ_[3]) = (3 : ℚ_[3]) ^ 2 := by norm_num
    rw [this, norm_pow, hnorm3]; norm_num
  have h2_nd : ¬ (3 ∣ 2) := by decide
  have h7_nd : ¬ (3 ∣ 7) := by decide
  have hq_nd : ¬ (3 ∣ q) := by omega
  have hn2 : ‖(2 : ℚ_[3])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h2_nd
  have hn7 : ‖(7 : ℚ_[3])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h7_nd
  have hn8 : ‖(8 : ℚ_[3])‖ = 1 := by
    have : (8 : ℚ_[3]) = (2 : ℚ_[3]) ^ 3 := by norm_num
    rw [this, norm_pow, hn2]; norm_num
  have hnq : ‖(q : ℚ_[3])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hq_nd
  intro P a b ha hb ha_sqf hb_sqf hmatch
  have ha_p_ne : algebraMap ℚ ℚ_[3] (a : ℚ) ≠ 0 :=
    fun h ↦ ha ((map_eq_zero (algebraMap ℚ ℚ_[3])).mp h)
  have hb_p_ne : algebraMap ℚ ℚ_[3] (b : ℚ) ≠ 0 :=
    fun h ↦ hb ((map_eq_zero (algebraMap ℚ ℚ_[3])).mp h)
  have h1 := (congrArg Prod.fst hmatch).trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[3]) ha)
  have h2 := (congrArg Prod.snd hmatch).trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[3]) hb)
  have hfinish : ∀ {c₁ c₂ : ℚ_[3]} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0),
      HasEvenPadicNorm 3 c₁ → HasEvenPadicNorm 3 c₂ →
      fieldSquareClassOf ℚ_[3] hc₁ = fieldSquareClassOf ℚ_[3] ha_p_ne →
      fieldSquareClassOf ℚ_[3] hc₂ = fieldSquareClassOf ℚ_[3] hb_p_ne →
      ¬ (3 ∣ a.natAbs) ∧ ¬ (3 ∣ b.natAbs) := by
    intro c₁ c₂ hc₁ hc₂ hev₁ hev₂ heq₁ heq₂
    have hea : HasEvenPadicNorm 3 (a : ℚ_[3]) := by
      have : algebraMap ℚ ℚ_[3] (a : ℚ) = (a : ℚ_[3]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc₁ ha_p_ne heq₁).mp hev₁
    have heb : HasEvenPadicNorm 3 (b : ℚ_[3]) := by
      have : algebraMap ℚ ℚ_[3] (b : ℚ) = (b : ℚ_[3]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc₂ hb_p_ne heq₂).mp hev₂
    exact ⟨not_dvd_natAbs_of_hasEvenPadicNorm ha_sqf hea,
      not_dvd_natAbs_of_hasEvenPadicNorm hb_sqf heb⟩
  rcases P with _ | @⟨x, y, h⟩
  · dsimp [cubicClassicalKummer] at h1 h2
    rw [← fieldSquareClassOf_one ℚ_[3]] at h1 h2
    exact hfinish one_ne_zero one_ne_zero
      (hasEvenPadicNorm_of_norm_eq_one norm_one)
      (hasEvenPadicNorm_of_norm_eq_one norm_one) h1 h2
  · dsimp [cubicClassicalKummer] at h1 h2
    split_ifs at h1 h2 with hx1 hx2
    · have hn_c2 : ‖algebraMap ℚ ℚ_[3] (-8 * (q : ℚ) - -(q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[3] (-8 * (q : ℚ) - -(q : ℚ)) = -(7 : ℚ_[3]) * (q : ℚ_[3]) := by
          simp; ring
        rw [this, norm_mul, norm_neg, hn7, hnq, mul_one]
      have hn_c1 : ‖algebraMap ℚ ℚ_[3] (-8 * (q : ℚ) - -(q : ℚ)) *
          algebraMap ℚ ℚ_[3] (-8 * (q : ℚ) - 8 * (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[3] (-8 * (q : ℚ) - 8 * (q : ℚ)) =
            -((2 : ℚ_[3]) ^ 4) * (q : ℚ_[3]) := by simp; ring
        rw [norm_mul, hn_c2, one_mul, this, norm_mul, norm_neg, norm_pow, hn2, hnq]; norm_num
      exact hfinish _ _ (hasEvenPadicNorm_of_norm_eq_one hn_c1)
        (hasEvenPadicNorm_of_norm_eq_one hn_c2) h1 h2
    · have hn_c1 : ‖algebraMap ℚ ℚ_[3] (-(q : ℚ) - -8 * (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[3] (-(q : ℚ) - -8 * (q : ℚ)) = (7 : ℚ_[3]) * (q : ℚ_[3]) := by
          simp; ring
        rw [this, norm_mul, hn7, hnq, mul_one]
      have hev_c2 : HasEvenPadicNorm 3
          (algebraMap ℚ ℚ_[3] (-(q : ℚ) - -8 * (q : ℚ)) *
           algebraMap ℚ ℚ_[3] (-(q : ℚ) - 8 * (q : ℚ))) := by
        have : algebraMap ℚ ℚ_[3] (-(q : ℚ) - 8 * (q : ℚ)) = -(9 : ℚ_[3]) * (q : ℚ_[3]) := by
          simp; ring
        refine ⟨-1, ?_⟩
        rw [norm_mul, hn_c1, one_mul, this, norm_mul, norm_neg, hnorm9, hnq, mul_one]
        norm_num
      exact hfinish _ _ (hasEvenPadicNorm_of_norm_eq_one hn_c1) hev_c2 h1 h2
    · by_cases hx3 : x = algebraMap ℚ ℚ_[3] (8 * (q : ℚ))
      · have hn_c1 : ‖x - algebraMap ℚ ℚ_[3] (-8 * (q : ℚ))‖ = 1 := by
          rw [hx3]
          have : algebraMap ℚ ℚ_[3] (8 * (q : ℚ)) - algebraMap ℚ ℚ_[3] (-8 * (q : ℚ)) =
              (2 : ℚ_[3]) ^ 4 * (q : ℚ_[3]) := by simp; ring
          rw [this, norm_mul, norm_pow, hn2, hnq]; norm_num
        have hev_c2 : HasEvenPadicNorm 3 (x - algebraMap ℚ ℚ_[3] (-(q : ℚ))) := by
          rw [hx3]
          have : algebraMap ℚ ℚ_[3] (8 * (q : ℚ)) - algebraMap ℚ ℚ_[3] (-(q : ℚ)) =
              (9 : ℚ_[3]) * (q : ℚ_[3]) := by simp; ring
          refine ⟨-1, ?_⟩
          rw [this, norm_mul, hnorm9, hnq, mul_one]; norm_num
        exact hfinish _ _ (hasEvenPadicNorm_of_norm_eq_one hn_c1) hev_c2 h1 h2
      · have heq :=
          (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
        have hf1_ne : x - algebraMap ℚ ℚ_[3] (-8 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx1
        have hf2_ne : x - algebraMap ℚ ℚ_[3] (-(q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx2
        have hf3_ne : x - algebraMap ℚ ℚ_[3] (8 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx3
        have hy_ne : y ≠ 0 := by
          intro hy0; rw [hy0, zero_pow two_ne_zero] at heq
          exact mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne heq.symm
        by_cases hx_gt1 : 1 < ‖x‖
        · have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_gt1; linarith
          have hne1 : ‖algebraMap ℚ ℚ_[3] (-8 * (q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[3] (-8 * (q : ℚ)) = -(8 : ℚ_[3]) * (q : ℚ_[3]) := by simp
            rw [this, norm_mul, norm_neg, hn8, hnq, mul_one]; exact hx_gt1
          have hne2 : ‖algebraMap ℚ ℚ_[3] (-(q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[3] (-(q : ℚ)) = -(q : ℚ_[3]) := by simp
            rw [this, norm_neg, hnq]; exact hx_gt1
          have hne3 : ‖algebraMap ℚ ℚ_[3] (8 * (q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[3] (8 * (q : ℚ)) = (8 : ℚ_[3]) * (q : ℚ_[3]) := by simp
            rw [this, norm_mul, hn8, hnq, mul_one]; exact hx_gt1
          have hn_f1 : ‖x - algebraMap ℚ ℚ_[3] (-8 * (q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne1)
          have hn_f2 : ‖x - algebraMap ℚ ℚ_[3] (-(q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne2)
          have hn_f3 : ‖x - algebraMap ℚ ℚ_[3] (8 * (q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne3)
          have hy2_norm : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
            have hn := congrArg norm heq
            rw [norm_pow, norm_mul, norm_mul, hn_f1, hn_f2, hn_f3] at hn
            linarith [show ‖x‖ * ‖x‖ * ‖x‖ = ‖x‖ ^ 3 by ring]
          have hev_x := hasEvenPadicNorm_of_norm_cube_eq_sq hx_ne hy_ne hy2_norm
          exact hfinish _ _
            (hasEvenPadicNorm_of_norm_eq hn_f1.symm hev_x)
            (hasEvenPadicNorm_of_norm_eq hn_f2.symm hev_x) h1 h2
        · have hx_le1 : ‖x‖ ≤ 1 := not_lt.mp hx_gt1
          set f1 := x - algebraMap ℚ ℚ_[3] (-8 * (q : ℚ))
          set f2 := x - algebraMap ℚ ℚ_[3] (-(q : ℚ))
          set f3 := x - algebraMap ℚ ℚ_[3] (8 * (q : ℚ))
          have hf1_le1 : ‖f1‖ ≤ 1 := by
            dsimp [f1]; rw [sub_eq_add_neg]
            refine (Padic.nonarchimedean _ _).trans (max_le hx_le1 ?_)
            have : -algebraMap ℚ ℚ_[3] (-8 * (q : ℚ)) = (8 : ℚ_[3]) * (q : ℚ_[3]) := by simp
            rw [this, norm_mul, hn8, hnq, mul_one]
          have hf2_le1 : ‖f2‖ ≤ 1 := by
            dsimp [f2]; rw [sub_eq_add_neg]
            refine (Padic.nonarchimedean _ _).trans (max_le hx_le1 ?_)
            have : -algebraMap ℚ ℚ_[3] (-(q : ℚ)) = (q : ℚ_[3]) := by simp
            rw [this, hnq]
          have hf3_le1 : ‖f3‖ ≤ 1 := by
            dsimp [f3]; rw [sub_eq_add_neg]
            refine (Padic.nonarchimedean _ _).trans (max_le hx_le1 ?_)
            have : -algebraMap ℚ ℚ_[3] (8 * (q : ℚ)) = -(8 : ℚ_[3]) * (q : ℚ_[3]) := by simp
            rw [this, norm_mul, norm_neg, hn8, hnq, mul_one]
          have hnot12 : ¬ (‖f1‖ < 1 ∧ ‖f2‖ < 1) := by
            rintro ⟨hlt1, hlt2⟩
            have hdiff : f1 - f2 = (7 : ℚ_[3]) * (q : ℚ_[3]) := by dsimp [f1, f2]; simp; ring
            have hn_diff : ‖f1 - f2‖ = 1 := by rw [hdiff, norm_mul, hn7, hnq, mul_one]
            have hlt_diff : ‖f1 - f2‖ < 1 := by
              rw [sub_eq_add_neg]
              exact (Padic.nonarchimedean _ _).trans_lt (max_lt hlt1 (by rwa [norm_neg]))
            linarith
          have hnot13 : ¬ (‖f1‖ < 1 ∧ ‖f3‖ < 1) := by
            rintro ⟨hlt1, hlt3⟩
            have hdiff : f1 - f3 = (2 : ℚ_[3]) ^ 4 * (q : ℚ_[3]) := by dsimp [f1, f3]; simp; ring
            have hn_diff : ‖f1 - f3‖ = 1 := by rw [hdiff, norm_mul, norm_pow, hn2, hnq]; norm_num
            have hlt_diff : ‖f1 - f3‖ < 1 := by
              rw [sub_eq_add_neg]
              exact (Padic.nonarchimedean _ _).trans_lt (max_lt hlt1 (by rwa [norm_neg]))
            linarith
          have hev_prod : HasEvenPadicNorm 3 (f1 * f2 * f3) :=
            hasEvenPadicNorm_of_norm_eq_sq hy_ne (by rw [← norm_pow, heq])
          have hev_f1 : HasEvenPadicNorm 3 f1 := by
            rcases lt_or_eq_of_le hf1_le1 with hlt1 | heq1
            · have hn2_1 : ‖f2‖ = 1 :=
                le_antisymm hf2_le1 (not_lt.mp fun hlt2 ↦ hnot12 ⟨hlt1, hlt2⟩)
              have hn3_1 : ‖f3‖ = 1 :=
                le_antisymm hf3_le1 (not_lt.mp fun hlt3 ↦ hnot13 ⟨hlt1, hlt3⟩)
              refine hasEvenPadicNorm_of_norm_eq ?_ hev_prod
              rw [norm_mul, norm_mul, hn2_1, hn3_1, mul_one, mul_one]
            · exact hasEvenPadicNorm_of_norm_eq_one heq1
          have hev_f2 : HasEvenPadicNorm 3 f2 := by
            rcases lt_or_eq_of_le hf2_le1 with hlt2 | heq2
            · have hn1_1 : ‖f1‖ = 1 :=
                le_antisymm hf1_le1 (not_lt.mp fun hlt1 ↦ hnot12 ⟨hlt1, hlt2⟩)
              have hev_23 : HasEvenPadicNorm 3 (f2 * f3) := by
                refine hasEvenPadicNorm_of_norm_eq ?_ hev_prod
                rw [norm_mul, norm_mul, norm_mul, hn1_1, one_mul]
              have hf2_le_third : ‖f2‖ ≤ (3 : ℝ)⁻¹ :=
                padic_norm_le_inv_p_of_lt_one (by simpa using hlt2)
              have hf2_ne_third : ‖f2‖ ≠ (3 : ℝ)⁻¹ := by
                have hf2_eq : f2 = x + (q : ℚ_[3]) := by dsimp [f2]; simp
                rw [hf2_eq]
                exact x021Twist_padic_three_norm_add_q_ne_third hq3 h
              have hf2_lt_third : ‖f2‖ < (3 : ℝ)⁻¹ := lt_of_le_of_ne hf2_le_third hf2_ne_third
              have hf2_div3_lt1 : ‖f2 / 3‖ < 1 := by
                rw [norm_div, hnorm3]
                exact (div_lt_one (by norm_num)).mpr hf2_lt_third
              have hf2_div3_le : ‖f2 / 3‖ ≤ (3 : ℝ)⁻¹ :=
                padic_norm_le_inv_p_of_lt_one (by simpa using hf2_div3_lt1)
              have hf2_le_ninth : ‖f2‖ ≤ (9 : ℝ)⁻¹ := by
                rw [norm_div, hnorm3] at hf2_div3_le
                norm_num at hf2_div3_le
                linarith
              rcases lt_or_eq_of_le hf2_le_ninth with hf2_lt9 | hf2_eq9
              · have hf3_eq9 : ‖f3‖ = (9 : ℝ)⁻¹ := by
                  have hrew : f3 = f2 + -(9 : ℚ_[3]) * (q : ℚ_[3]) := by
                    dsimp [f2, f3]; simp; ring
                  rw [hrew, add_comm]
                  have hlt9 : ‖f2‖ < ‖-(9 : ℚ_[3]) * (q : ℚ_[3])‖ := by
                    rw [norm_mul, norm_neg, hnorm9, hnq, mul_one]; exact hf2_lt9
                  exact (padic_norm_add_eq_left_of_lt hlt9).trans
                    (by rw [norm_mul, norm_neg, hnorm9, hnq, mul_one])
                have hev_f3 : HasEvenPadicNorm 3 f3 := ⟨-1, by rw [hf3_eq9]; norm_num⟩
                exact hasEvenPadicNorm_of_mul_left hf3_ne hev_f3 (by rwa [mul_comm])
              · exact ⟨-1, by rw [hf2_eq9]; norm_num⟩
            · exact hasEvenPadicNorm_of_norm_eq_one heq2
          exact hfinish _ _ hev_f1 hev_f2 h1 h2

/-- Every `2`-adic unit `u ∈ ℤ_[2]` (`‖(u : ℚ_[2])‖ = 1`) satisfies `u ^ 2 = 1 + 8 * s` for some
`s ∈ ℤ_[2]`. -/
theorem padicInt_two_unit_sq_eq_one_add_eight_mul :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∀ u : ℤ_[2], ‖(u : ℚ_[2])‖ = 1 → ∃ s : ℤ_[2], u ^ 2 = 1 + 8 * s := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro u hu
  rcases padicInt_two_dichotomy u with ⟨_, hlt⟩ | ⟨_, h1lt⟩
  · change ‖(u : ℚ_[2])‖ < 1 at hlt
    linarith
  · obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd (u - 1)).mp h1lt
    have hu_t : u = 1 + 2 * t := by linear_combination ht
    have htt1_lt : ‖t * (t + 1)‖ < 1 := by
      rcases padicInt_two_dichotomy t with ⟨_, ht_lt⟩ | ⟨_, ht1_lt⟩
      · obtain ⟨m, hm⟩ := (PadicInt.norm_lt_one_iff_dvd t).mp ht_lt
        exact (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨m * (t + 1), by rw [hm]; ring⟩
      · have ht1_plus : ‖t + 1‖ < 1 := by
          obtain ⟨m, hm⟩ := (PadicInt.norm_lt_one_iff_dvd (t - 1)).mp ht1_lt
          refine (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨m + 1, ?_⟩
          linear_combination hm
        obtain ⟨m, hm⟩ := (PadicInt.norm_lt_one_iff_dvd (t + 1)).mp ht1_plus
        exact (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨t * m, by rw [hm]; ring⟩
    obtain ⟨s, hs⟩ := (PadicInt.norm_lt_one_iff_dvd (t * (t + 1))).mp htt1_lt
    refine ⟨s, ?_⟩
    rw [hu_t]
    linear_combination 4 * hs

/-- **`2`-Adic `x`-Valuation Classification on `(x021AlgTwist q)(ℚ_[2])` (`q % 4 = 1`)**:
Every `2`-adic affine point `(x, y)` on `x021AlgTwist q` (`q % 4 = 1`) satisfies
`(16 : ℝ)⁻¹ < ‖x‖` and `‖x‖ ≠ (2 : ℝ)⁻¹` (so when `‖x‖ < 1`, either `‖x‖ = (4 : ℝ)⁻¹` or
`‖x‖ = (8 : ℝ)⁻¹`). -/
theorem x021Twist_padic_two_norm_bounds {q : ℕ} (hq4 : q % 4 = 1) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∀ {x y : ℚ_[2]}, ((x021AlgTwist q).toAffine.baseChange ℚ_[2]).Nonsingular x y →
      (16 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ ≠ (2 : ℝ)⁻¹ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  have hnorm4 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    have : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm8 : ‖(8 : ℚ_[2])‖ = (8 : ℝ)⁻¹ := by
    have : (8 : ℚ_[2]) = (2 : ℚ_[2]) ^ 3 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm16 : ‖(16 : ℚ_[2])‖ = (16 : ℝ)⁻¹ := by
    have : (16 : ℚ_[2]) = (2 : ℚ_[2]) ^ 4 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm64 : ‖(64 : ℚ_[2])‖ = (64 : ℝ)⁻¹ := by
    have : (64 : ℚ_[2]) = (2 : ℚ_[2]) ^ 6 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hq_odd : ¬ (2 ∣ q) := by omega
  have hnq : ‖(q : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hq_odd
  have hq4_eq : (q : ℤ_[2]) = 4 * ((q / 4 : ℕ) : ℤ_[2]) + 1 := by
    have hnat : q = 4 * (q / 4) + 1 := by omega
    conv_lhs => rw [hnat]
    push_cast; ring
  obtain ⟨sq, hsq⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul (q : ℤ_[2]) hnq
  intro x y h
  have heq :=
    (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
  simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
  constructor
  · by_contra hnot
    have hx_le : ‖x‖ ≤ (16 : ℝ)⁻¹ := not_lt.mp hnot
    have hx16_le1 : ‖x / 16‖ ≤ 1 := by rw [norm_div, hnorm16]; norm_num; linarith
    let t : ℤ_[2] := ⟨x / 16, hx16_le1⟩
    have hx_eq : x = 16 * (t : ℚ_[2]) := by change x = 16 * (x / 16); ring
    rw [hx_eq] at heq
    have hy_fac :
        y ^ 2 = 64 * ((4 * (t : ℚ_[2]) ^ 2 - (q : ℚ_[2]) ^ 2) *
          (16 * (t : ℚ_[2]) + (q : ℚ_[2]))) := by
      linear_combination heq
    have hn_a : ‖4 * (t : ℚ_[2]) ^ 2 - (q : ℚ_[2]) ^ 2‖ = 1 := by
      have hlt : ‖4 * (t : ℚ_[2]) ^ 2‖ < ‖-((q : ℚ_[2]) ^ 2)‖ := by
        rw [norm_mul, hnorm4, norm_pow, norm_neg, norm_pow, hnq]
        have ht_le : ‖(t : ℚ_[2])‖ ≤ 1 := t.2
        have ht2_le : ‖(t : ℚ_[2])‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (t : ℚ_[2])]
        linarith
      rw [sub_eq_add_neg, add_comm]
      exact (padic_norm_add_eq_left_of_lt hlt).trans (by rw [norm_neg, norm_pow, hnq]; norm_num)
    have hn_b : ‖16 * (t : ℚ_[2]) + (q : ℚ_[2])‖ = 1 := by
      have hlt : ‖16 * (t : ℚ_[2])‖ < ‖(q : ℚ_[2])‖ := by
        rw [norm_mul, hnorm16, hnq]; linarith [show ‖(t : ℚ_[2])‖ ≤ 1 from t.2]
      rw [add_comm]
      exact (padic_norm_add_eq_left_of_lt hlt).trans hnq
    have hy2_norm : ‖y‖ ^ 2 = (64 : ℝ)⁻¹ := by
      have hn := congrArg norm hy_fac
      rw [norm_pow, norm_mul, norm_mul, hnorm64, hn_a, hn_b, mul_one, mul_one] at hn
      exact hn
    have hy_norm : ‖y‖ = (8 : ℝ)⁻¹ := by nlinarith [norm_nonneg y]
    have hw_norm : ‖y / 8‖ = 1 := by rw [norm_div, hy_norm, hnorm8]; norm_num
    let w : ℤ_[2] := ⟨y / 8, hw_norm.le⟩
    obtain ⟨sw, hsw⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul w hw_norm
    have hw_int : w ^ 2 = (4 * t ^ 2 - (q : ℤ_[2]) ^ 2) * (16 * t + (q : ℤ_[2])) := by
      apply Subtype.ext
      change (y / 8) ^ 2 = (4 * (t : ℚ_[2]) ^ 2 - (q : ℚ_[2]) ^ 2) * (16 * (t : ℚ_[2]) + (q : ℚ_[2]))
      linear_combination (1 / 64 : ℚ_[2]) * hy_fac
    set k : ℤ_[2] := ((q / 4 : ℕ) : ℤ_[2])
    let M₀ : ℤ_[2] := t ^ 2 * (16 * t + (4 * k + 1)) - 2 * sw - 4 * t -
      2 * sq * (16 * t + (4 * k + 1)) - k
    have h2_eq_4 : (2 : ℤ_[2]) = 4 * M₀ := by
      dsimp [M₀]
      have hw_int' := hw_int
      rw [hsw, hsq, hq4_eq] at hw_int'
      linear_combination hw_int'
    have h2_q : (2 : ℚ_[2]) = 4 * (M₀ : ℚ_[2]) := congrArg Subtype.val h2_eq_4
    have hn2_le : ‖(2 : ℚ_[2])‖ ≤ (4 : ℝ)⁻¹ := by
      rw [h2_q, norm_mul, hnorm4]; linarith [show ‖(M₀ : ℚ_[2])‖ ≤ 1 from M₀.2]
    rw [hnorm2] at hn2_le; norm_num at hn2_le
  · intro hx_half
    have hu_norm : ‖x / 2‖ = 1 := by rw [norm_div, hx_half, hnorm2]; norm_num
    let u : ℤ_[2] := ⟨x / 2, hu_norm.le⟩
    have hx_eq : x = 2 * (u : ℚ_[2]) := by change x = 2 * (x / 2); ring
    rw [hx_eq] at heq
    have hy_fac :
        y ^ 2 = 4 * (((u : ℚ_[2]) ^ 2 - 16 * (q : ℚ_[2]) ^ 2) *
          (2 * (u : ℚ_[2]) + (q : ℚ_[2]))) := by
      linear_combination heq
    have hn_a : ‖(u : ℚ_[2]) ^ 2 - 16 * (q : ℚ_[2]) ^ 2‖ = 1 := by
      have hlt : ‖-(16 * (q : ℚ_[2]) ^ 2)‖ < ‖(u : ℚ_[2]) ^ 2‖ := by
        rw [norm_neg, norm_mul, hnorm16, norm_pow, hnq, norm_pow, hu_norm]; norm_num
      rw [sub_eq_add_neg]
      exact (padic_norm_add_eq_left_of_lt hlt).trans (by rw [norm_pow, hu_norm]; norm_num)
    have hn_b : ‖2 * (u : ℚ_[2]) + (q : ℚ_[2])‖ = 1 := by
      have hlt : ‖2 * (u : ℚ_[2])‖ < ‖(q : ℚ_[2])‖ := by
        rw [norm_mul, hnorm2, hu_norm, hnq]; norm_num
      rw [add_comm]
      exact (padic_norm_add_eq_left_of_lt hlt).trans hnq
    have hy2_norm : ‖y‖ ^ 2 = (4 : ℝ)⁻¹ := by
      have hn := congrArg norm hy_fac
      rw [norm_pow, norm_mul, norm_mul, hnorm4, hn_a, hn_b, mul_one, mul_one] at hn
      exact hn
    have hy_norm : ‖y‖ = (2 : ℝ)⁻¹ := by nlinarith [norm_nonneg y]
    have hw_norm : ‖y / 2‖ = 1 := by rw [norm_div, hy_norm, hnorm2]; norm_num
    let w : ℤ_[2] := ⟨y / 2, hw_norm.le⟩
    obtain ⟨sw, hsw⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul w hw_norm
    obtain ⟨su, hsu⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul u hu_norm
    rcases padicInt_two_dichotomy u with ⟨_, hlt⟩ | ⟨_, hu1⟩
    · change ‖(u : ℚ_[2])‖ < 1 at hlt; linarith
    · obtain ⟨tu, htu⟩ := (PadicInt.norm_lt_one_iff_dvd (u - 1)).mp hu1
      have hu_t : u = 1 + 2 * tu := by linear_combination htu
      have hw_int : w ^ 2 = (u ^ 2 - 16 * (q : ℤ_[2]) ^ 2) * (2 * u + (q : ℤ_[2])) := by
        apply Subtype.ext
        change (y / 2) ^ 2 =
          ((u : ℚ_[2]) ^ 2 - 16 * (q : ℚ_[2]) ^ 2) * (2 * (u : ℚ_[2]) + (q : ℚ_[2]))
        linear_combination (1 / 4 : ℚ_[2]) * hy_fac
      set k : ℤ_[2] := ((q / 4 : ℕ) : ℤ_[2])
      let M₁ : ℤ_[2] := 2 * sw - (tu + k) - (2 * su - 4 * (4 * k + 1) ^ 2) *
        (3 + 4 * tu + 4 * k)
      have h2_eq_4 : (2 : ℤ_[2]) = 4 * M₁ := by
        dsimp [M₁]
        have hw_int' := hw_int
        rw [hsw, hsu, hu_t, hq4_eq] at hw_int'
        linear_combination -hw_int'
      have h2_q : (2 : ℚ_[2]) = 4 * (M₁ : ℚ_[2]) := congrArg Subtype.val h2_eq_4
      have hn2_le : ‖(2 : ℚ_[2])‖ ≤ (4 : ℝ)⁻¹ := by
        rw [h2_q, norm_mul, hnorm4]; linarith [show ‖(M₁ : ℚ_[2])‖ ≤ 1 from M₁.2]
      rw [hnorm2] at hn2_le; norm_num at hn2_le

/-- **`2`-Adic Local Constraints on `x021AlgTwist q` (`v = 2`, `q % 4 = 1`)**:
For every `2`-adic point `P ∈ (x021AlgTwist q)(ℚ_[2])` (`q % 4 = 1`), both squarefree integer
representatives `a, b` are odd (`¬ (2 ∣ a.natAbs)` and `¬ (2 ∣ b.natAbs)`) and `(4 : ℤ) ∣ (b - 1)`. -/
theorem x021Twist_padic_two_constraints {q : ℕ} (hq4 : q % 4 = 1) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∀ (P : ((x021AlgTwist q).toAffine.baseChange ℚ_[2]).Point)
      {a b : ℤ} (ha : (a : ℚ) ≠ 0) (hb : (b : ℚ) ≠ 0)
      (ha_sqf : ¬ (2 ^ 2 ∣ a.natAbs)) (hb_sqf : ¬ (2 ^ 2 ∣ b.natAbs)),
      cubicClassicalKummer
        (x021Twist_h12 (by omega : 0 < q))
        (x021Twist_h23 (by omega : 0 < q))
        (x021Twist_h31 (by omega : 0 < q)) ℚ_[2] P =
        (mapFieldSquareClassHom (algebraMap ℚ ℚ_[2]) (fieldSquareClassOf ℚ ha),
         mapFieldSquareClassHom (algebraMap ℚ ℚ_[2]) (fieldSquareClassOf ℚ hb)) →
      ¬ (2 ∣ a.natAbs) ∧ ¬ (2 ∣ b.natAbs) ∧ (4 : ℤ) ∣ (b - 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  have hnorm4 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    have : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm8 : ‖(8 : ℚ_[2])‖ = (8 : ℝ)⁻¹ := by
    have : (8 : ℚ_[2]) = (2 : ℚ_[2]) ^ 3 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm16 : ‖(16 : ℚ_[2])‖ = (16 : ℝ)⁻¹ := by
    have : (16 : ℚ_[2]) = (2 : ℚ_[2]) ^ 4 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hq_odd : ¬ (2 ∣ q) := by omega
  have hnq : ‖(q : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hq_odd
  have hn7 : ‖(7 : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd (by decide)
  have hq4_eq : (q : ℤ_[2]) = 4 * ((q / 4 : ℕ) : ℤ_[2]) + 1 := by
    have hnat : q = 4 * (q / 4) + 1 := by omega
    conv_lhs => rw [hnat]
    push_cast; ring
  set k : ℤ_[2] := ((q / 4 : ℕ) : ℤ_[2])
  have hq_cast : (q : ℚ_[2]) = 4 * (k : ℚ_[2]) + 1 := congrArg Subtype.val hq4_eq
  intro P a b ha hb ha_sqf hb_sqf hmatch
  have ha_p_ne : algebraMap ℚ ℚ_[2] (a : ℚ) ≠ 0 :=
    fun h ↦ ha ((map_eq_zero (algebraMap ℚ ℚ_[2])).mp h)
  have hb_p_ne : algebraMap ℚ ℚ_[2] (b : ℚ) ≠ 0 :=
    fun h ↦ hb ((map_eq_zero (algebraMap ℚ ℚ_[2])).mp h)
  have h1 := (congrArg Prod.fst hmatch).trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[2]) ha)
  have h2 := (congrArg Prod.snd hmatch).trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[2]) hb)
  have hclose : ∀ (c₁ : ℚ_[2]) (hc₁ : c₁ ≠ 0) (δ₀ : ℤ_[2]),
      HasEvenPadicNorm 2 c₁ →
      fieldSquareClassOf ℚ_[2] hc₁ = fieldSquareClassOf ℚ_[2] ha_p_ne →
      (∃ (hc₂ : (1 + 4 * (δ₀ : ℚ_[2])) ≠ 0),
        fieldSquareClassOf ℚ_[2] hc₂ = fieldSquareClassOf ℚ_[2] hb_p_ne) →
      ¬ (2 ∣ a.natAbs) ∧ ¬ (2 ∣ b.natAbs) ∧ (4 : ℤ) ∣ (b - 1) := by
    intro c₁ hc₁ δ₀ hev₁ heq₁ ⟨hc₂, heq₂⟩
    have hn_c₂ : ‖1 + 4 * (δ₀ : ℚ_[2])‖ = 1 := by
      have hlt : ‖4 * (δ₀ : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
        rw [norm_mul, hnorm4, norm_one]; linarith [show ‖(δ₀ : ℚ_[2])‖ ≤ 1 from δ₀.2]
      exact (padic_norm_add_eq_left_of_lt hlt).trans norm_one
    have hea : HasEvenPadicNorm 2 (a : ℚ_[2]) := by
      have : algebraMap ℚ ℚ_[2] (a : ℚ) = (a : ℚ_[2]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc₁ ha_p_ne heq₁).mp hev₁
    have heb : HasEvenPadicNorm 2 (b : ℚ_[2]) := by
      have : algebraMap ℚ ℚ_[2] (b : ℚ) = (b : ℚ_[2]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc₂ hb_p_ne heq₂).mp
        (hasEvenPadicNorm_of_norm_eq_one hn_c₂)
    have hnot2_a := not_dvd_natAbs_of_hasEvenPadicNorm ha_sqf hea
    have hnot2_b := not_dvd_natAbs_of_hasEvenPadicNorm hb_sqf heb
    refine ⟨hnot2_a, hnot2_b, ?_⟩
    by_contra hnot4
    have hb_odd : ¬ ((2 : ℤ) ∣ b) := fun hd ↦ hnot2_b (Int.natCast_dvd.mp hd)
    have hb_mod4 : ∃ m : ℤ, b = 4 * m + 3 := ⟨b / 4, by omega⟩
    obtain ⟨mb, hmb⟩ := hb_mod4
    have hn_b : ‖algebraMap ℚ ℚ_[2] (b : ℚ)‖ = 1 := by
      have hcast : algebraMap ℚ ℚ_[2] (b : ℚ) = (b : ℚ_[2]) := by simp
      rw [hcast]
      rcases Int.natAbs_eq b with hpos | hneg
      · rw [hpos, Int.cast_natCast]; exact padic_norm_natCast_eq_one_of_not_dvd hnot2_b
      · rw [hneg, Int.cast_neg, norm_neg, Int.cast_natCast]
        exact padic_norm_natCast_eq_one_of_not_dvd hnot2_b
    obtain ⟨r, hr_ne, hcr⟩ := (fieldSquareClassOf_eq_iff hc₂ hb_p_ne).mp heq₂
    have hr_norm1 : ‖r‖ = 1 := by
      have hn := congrArg norm hcr
      rw [hn_c₂, norm_mul, hn_b, one_mul, norm_pow] at hn
      nlinarith [norm_nonneg r]
    let r₀ : ℤ_[2] := ⟨r, hr_norm1.le⟩
    obtain ⟨sr, hsr⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul r₀ hr_norm1
    have hint : (1 : ℤ_[2]) + 4 * δ₀ = (b : ℤ_[2]) * r₀ ^ 2 := by
      apply Subtype.ext
      change (1 : ℚ_[2]) + 4 * (δ₀ : ℚ_[2]) = (b : ℚ_[2]) * r ^ 2
      simpa using hcr
    rw [hsr, hmb] at hint
    push_cast at hint
    let M₀ : ℤ_[2] := δ₀ - (mb : ℤ_[2]) - (4 * (mb : ℤ_[2]) + 3) * (2 * sr)
    have h2_eq_4 : (2 : ℤ_[2]) = 4 * M₀ := by dsimp [M₀]; linear_combination -hint
    have h2_q : (2 : ℚ_[2]) = 4 * (M₀ : ℚ_[2]) := congrArg Subtype.val h2_eq_4
    have hn2_le : ‖(2 : ℚ_[2])‖ ≤ (4 : ℝ)⁻¹ := by
      rw [h2_q, norm_mul, hnorm4]; linarith [show ‖(M₀ : ℚ_[2])‖ ≤ 1 from M₀.2]
    rw [hnorm2] at hn2_le; norm_num at hn2_le
  have h14_ne : ∀ δ₀ : ℤ_[2], (1 + 4 * (δ₀ : ℚ_[2])) ≠ 0 := by
    intro δ₀ h0
    have hlt : ‖4 * (δ₀ : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
      rw [norm_mul, hnorm4, norm_one]; linarith [show ‖(δ₀ : ℚ_[2])‖ ≤ 1 from δ₀.2]
    have hn1 : ‖1 + 4 * (δ₀ : ℚ_[2])‖ = 1 :=
      (padic_norm_add_eq_left_of_lt hlt).trans norm_one
    rw [h0, norm_zero] at hn1; norm_num at hn1
  rcases P with _ | @⟨x, y, h⟩
  · dsimp [cubicClassicalKummer] at h1 h2
    rw [← fieldSquareClassOf_one ℚ_[2]] at h1 h2
    refine hclose 1 one_ne_zero 0 (hasEvenPadicNorm_of_norm_eq_one norm_one) h1
      ⟨h14_ne 0, ?_⟩
    rw [← h2, fieldSquareClassOf_eq_iff]; exact ⟨1, one_ne_zero, by simp⟩
  · dsimp [cubicClassicalKummer] at h1 h2
    split_ifs at h1 h2 with hx1 hx2
    · -- `T₁ = (-8q, 0)`: `c₁ = 112 q² = 7 * (4 q)²`, `c₂ = -7 q = 1 + 4 * (-7 k - 2)`
      have hc₁_ev : HasEvenPadicNorm 2
          (algebraMap ℚ ℚ_[2] (-8 * (q : ℚ) - -(q : ℚ)) *
           algebraMap ℚ ℚ_[2] (-8 * (q : ℚ) - 8 * (q : ℚ))) := by
        have : algebraMap ℚ ℚ_[2] (-8 * (q : ℚ) - -(q : ℚ)) *
            algebraMap ℚ ℚ_[2] (-8 * (q : ℚ) - 8 * (q : ℚ)) =
            (7 : ℚ_[2]) * (4 * (q : ℚ_[2])) ^ 2 := by simp; ring
        refine ⟨-2, ?_⟩
        rw [this, norm_mul, hn7, one_mul, norm_pow, norm_mul, hnorm4, hnq, mul_one]; norm_num
      refine hclose _ _ (-7 * k - 2) hc₁_ev h1 ⟨h14_ne _, ?_⟩
      rw [← h2, fieldSquareClassOf_eq_iff]
      refine ⟨1, one_ne_zero, ?_⟩
      change 1 + 4 * (-7 * (k : ℚ_[2]) - 2) =
        algebraMap ℚ ℚ_[2] (-8 * (q : ℚ) - -(q : ℚ)) * 1 ^ 2
      simp only [map_sub, map_neg, map_mul, map_ofNat, map_natCast]
      rw [hq_cast]; ring
    · -- `T₂ = (-q, 0)`: `c₁ = 7 q`, `c₂ = -63 q² ~ -63 = 1 + 4 * (-16)`
      have hc₁_norm : ‖algebraMap ℚ ℚ_[2] (-(q : ℚ) - -8 * (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[2] (-(q : ℚ) - -8 * (q : ℚ)) = (7 : ℚ_[2]) * (q : ℚ_[2]) := by
          simp; ring
        rw [this, norm_mul, hn7, hnq, mul_one]
      refine hclose _ _ (-16) (hasEvenPadicNorm_of_norm_eq_one hc₁_norm) h1 ⟨h14_ne _, ?_⟩
      rw [← h2, fieldSquareClassOf_eq_iff]
      have hq_p_ne : (q : ℚ_[2]) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnq; norm_num at hnq
      refine ⟨((q : ℚ_[2]))⁻¹, inv_ne_zero hq_p_ne, ?_⟩
      change 1 + 4 * (-16 : ℚ_[2]) = _
      simp only [map_sub, map_neg, map_mul, map_ofNat, map_natCast]
      field_simp [hq_p_ne]; ring
    · by_cases hx3 : x = algebraMap ℚ ℚ_[2] (8 * (q : ℚ))
      · -- `T₃ = (8q, 0)`: `c₁ = 16 q`, `c₂ = 9 q = 1 + 4 * (9 k + 2)`
        have hc₁_ev : HasEvenPadicNorm 2 (x - algebraMap ℚ ℚ_[2] (-8 * (q : ℚ))) := by
          rw [hx3]
          have : algebraMap ℚ ℚ_[2] (8 * (q : ℚ)) - algebraMap ℚ ℚ_[2] (-8 * (q : ℚ)) =
              (16 : ℚ_[2]) * (q : ℚ_[2]) := by simp; ring
          refine ⟨-2, ?_⟩
          rw [this, norm_mul, hnorm16, hnq, mul_one]; norm_num
        refine hclose _ _ (9 * k + 2) hc₁_ev h1 ⟨h14_ne _, ?_⟩
        rw [← h2, fieldSquareClassOf_eq_iff]
        refine ⟨1, one_ne_zero, ?_⟩
        rw [hx3]
        change 1 + 4 * (9 * (k : ℚ_[2]) + 2) =
          (algebraMap ℚ ℚ_[2] (8 * (q : ℚ)) - algebraMap ℚ ℚ_[2] (-(q : ℚ))) * 1 ^ 2
        simp only [map_mul, map_neg, map_ofNat, map_natCast]
        rw [hq_cast]; ring
      · obtain ⟨hx_gt16, hx_ne_half⟩ := x021Twist_padic_two_norm_bounds hq4 h
        have heq :=
          (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
        have hf1_ne : x - algebraMap ℚ ℚ_[2] (-8 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx1
        have hf2_ne : x - algebraMap ℚ ℚ_[2] (-(q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx2
        have hf3_ne : x - algebraMap ℚ ℚ_[2] (8 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx3
        have hy_ne : y ≠ 0 := by
          intro hy0; rw [hy0, zero_pow two_ne_zero] at heq
          exact mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne heq.symm
        have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_gt16; norm_num at hx_gt16
        by_cases hx_gt1 : 1 < ‖x‖
        · -- `1 < ‖x‖`:
          have hne1 : ‖algebraMap ℚ ℚ_[2] (-8 * (q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[2] (-8 * (q : ℚ)) = -(8 : ℚ_[2]) * (q : ℚ_[2]) := by simp
            rw [this, norm_mul, norm_neg, hnorm8, hnq]; linarith
          have hne2 : ‖algebraMap ℚ ℚ_[2] (-(q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[2] (-(q : ℚ)) = -(q : ℚ_[2]) := by simp
            rw [this, norm_neg, hnq]; exact hx_gt1
          have hne3 : ‖algebraMap ℚ ℚ_[2] (8 * (q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[2] (8 * (q : ℚ)) = (8 : ℚ_[2]) * (q : ℚ_[2]) := by simp
            rw [this, norm_mul, hnorm8, hnq]; linarith
          have hn_f1 : ‖x - algebraMap ℚ ℚ_[2] (-8 * (q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne1)
          have hn_f2 : ‖x - algebraMap ℚ ℚ_[2] (-(q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne2)
          have hn_f3 : ‖x - algebraMap ℚ ℚ_[2] (8 * (q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne3)
          have hy2_norm : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
            have hn := congrArg norm heq
            rw [norm_pow, norm_mul, norm_mul, hn_f1, hn_f2, hn_f3] at hn
            linarith [show ‖x‖ * ‖x‖ * ‖x‖ = ‖x‖ ^ 3 by ring]
          have hev_f1 := hasEvenPadicNorm_of_norm_eq hn_f1.symm
            (hasEvenPadicNorm_of_norm_cube_eq_sq hx_ne hy_ne hy2_norm)
          have hqx_le1 : ‖-(16 * ((q : ℚ_[2]) / x) ^ 2)‖ ≤ 1 := by
            have hnorm16' : ‖(16 : ℚ_[2])‖ = (16 : ℝ)⁻¹ := hnorm16
            rw [norm_neg, norm_mul, hnorm16', norm_pow, norm_div, hnq]
            have hinv : (1 / ‖x‖) < 1 := (div_lt_one (by linarith)).mpr hx_gt1
            have hinv2 : (1 / ‖x‖) ^ 2 ≤ 1 := by nlinarith [div_nonneg zero_le_one (norm_nonneg x)]
            linarith
          let δ₀ : ℤ_[2] := ⟨-(16 * ((q : ℚ_[2]) / x) ^ 2), hqx_le1⟩
          refine hclose _ _ δ₀ hev_f1 h1 ⟨h14_ne δ₀, ?_⟩
          rw [← h2, fieldSquareClassOf_eq_iff]
          have hf2_ne' : x + (q : ℚ_[2]) ≠ 0 := by
            intro h0; exact hf2_ne (by simp; linear_combination h0)
          refine ⟨y / (x * (x + (q : ℚ_[2]))), div_ne_zero hy_ne (mul_ne_zero hx_ne hf2_ne'), ?_⟩
          dsimp [δ₀]
          simp only [map_neg, map_mul, map_ofNat, map_natCast, sub_neg_eq_add] at heq ⊢
          field_simp [hx_ne, hf2_ne']
          linear_combination -heq
        · have hx_le1 : ‖x‖ ≤ 1 := not_lt.mp hx_gt1
          by_cases hx_lt1 : ‖x‖ < 1
          · -- `‖x‖ < 1` with `‖x‖ ≠ 1/2` and `(16 : ℝ)⁻¹ < ‖x‖`: either `‖x‖ = 1/4` or `‖x‖ = 1/8`
            have hx_le_half : ‖x‖ ≤ (2 : ℝ)⁻¹ :=
              padic_norm_le_inv_p_of_lt_one (by simpa using hx_lt1)
            have hx_lt_half : ‖x‖ < (2 : ℝ)⁻¹ := lt_of_le_of_ne hx_le_half hx_ne_half
            have hx2_lt1 : ‖x / 2‖ < 1 := by
              rw [norm_div, hnorm2]; exact (div_lt_one (by norm_num)).mpr hx_lt_half
            have hx2_le_half : ‖x / 2‖ ≤ (2 : ℝ)⁻¹ :=
              padic_norm_le_inv_p_of_lt_one (by simpa using hx2_lt1)
            have hx_le_q : ‖x‖ ≤ (4 : ℝ)⁻¹ := by
              rw [norm_div, hnorm2] at hx2_le_half; norm_num at hx2_le_half; linarith
            rcases lt_or_eq_of_le hx_le_q with hx_lt_q | hx_eq_q
            · -- Subcase `‖x‖ = (8 : ℝ)⁻¹` (`x = 8 * u`, `‖u‖ = 1`):
              have hx4_lt1 : ‖x / 4‖ < 1 := by
                rw [norm_div, hnorm4]; exact (div_lt_one (by norm_num)).mpr hx_lt_q
              have hx4_le_half : ‖x / 4‖ ≤ (2 : ℝ)⁻¹ :=
                padic_norm_le_inv_p_of_lt_one (by simpa using hx4_lt1)
              have hu_norm : ‖x / 8‖ = 1 := by
                apply le_antisymm
                · rw [norm_div, hnorm8]; rw [norm_div, hnorm4] at hx4_le_half
                  norm_num at hx4_le_half ⊢; linarith
                · by_contra hnot1
                  have hu_lt : ‖x / 8‖ < 1 := not_le.mp hnot1
                  have hu_half : ‖x / 8‖ ≤ (2 : ℝ)⁻¹ :=
                    padic_norm_le_inv_p_of_lt_one (by simpa using hu_lt)
                  rw [norm_div, hnorm8] at hu_half; norm_num at hu_half; linarith
              let u : ℤ_[2] := ⟨x / 8, hu_norm.le⟩
              have hx_u : x = 8 * (u : ℚ_[2]) := by change x = 8 * (x / 8); ring
              set f1 := x - algebraMap ℚ ℚ_[2] (-8 * (q : ℚ))
              set f2 := x - algebraMap ℚ ℚ_[2] (-(q : ℚ))
              set f3 := x - algebraMap ℚ ℚ_[2] (8 * (q : ℚ))
              have hn_f2 : ‖f2‖ = 1 := by
                have hrew : f2 = 8 * (u : ℚ_[2]) + (q : ℚ_[2]) := by
                  dsimp [f2]; simp only [map_neg, map_natCast]; rw [hx_u]; ring
                rw [hrew, add_comm]
                have hlt : ‖8 * (u : ℚ_[2])‖ < ‖(q : ℚ_[2])‖ := by
                  rw [norm_mul, hnorm8, hu_norm, hnq]; norm_num
                exact (padic_norm_add_eq_left_of_lt hlt).trans hnq
              rcases padicInt_two_dichotomy u with ⟨_, hu0⟩ | ⟨_, hu1⟩
              · change ‖(u : ℚ_[2])‖ < 1 at hu0; linarith
              · obtain ⟨tu, htu⟩ := (PadicInt.norm_lt_one_iff_dvd (u - 1)).mp hu1
                have hu_t : (u : ℚ_[2]) = 1 + 2 * (tu : ℚ_[2]) :=
                  congrArg Subtype.val (show u = 1 + 2 * tu by linear_combination htu)
                have hf1_le16 : ‖f1‖ ≤ (16 : ℝ)⁻¹ := by
                  have hrew : f1 = 16 * ((tu : ℚ_[2]) + 2 * (k : ℚ_[2]) + 1) := by
                    dsimp [f1]; simp only [map_neg, map_mul, map_ofNat, map_natCast]
                    rw [hx_u, hu_t, hq_cast]; ring
                  rw [hrew, norm_mul, hnorm16]
                  have hz : (tu : ℚ_[2]) + 2 * (k : ℚ_[2]) + 1 =
                      (((tu + 2 * k + 1 : ℤ_[2]) : ℚ_[2])) := by push_cast; rfl
                  have hle1 : ‖(tu : ℚ_[2]) + 2 * (k : ℚ_[2]) + 1‖ ≤ 1 := by
                    rw [hz]; exact PadicInt.norm_le_one _
                  linarith
                have hf3_le16 : ‖f3‖ ≤ (16 : ℝ)⁻¹ := by
                  have hrew : f3 = 16 * ((tu : ℚ_[2]) - 2 * (k : ℚ_[2])) := by
                    dsimp [f3]; simp only [map_mul, map_ofNat, map_natCast]
                    rw [hx_u, hu_t, hq_cast]; ring
                  rw [hrew, norm_mul, hnorm16]
                  have hz : (tu : ℚ_[2]) - 2 * (k : ℚ_[2]) =
                      (((tu - 2 * k : ℤ_[2]) : ℚ_[2])) := by push_cast; rfl
                  have hle1 : ‖(tu : ℚ_[2]) - 2 * (k : ℚ_[2])‖ ≤ 1 := by
                    rw [hz]; exact PadicInt.norm_le_one _
                  linarith
                have hev_13 : HasEvenPadicNorm 2 (f1 * f3) := by
                  refine hasEvenPadicNorm_of_norm_eq ?_
                    (hasEvenPadicNorm_of_norm_eq_sq hy_ne (by rw [← norm_pow, heq]))
                  rw [norm_mul, norm_mul, norm_mul, hn_f2, mul_one]
                have hev_f1 : HasEvenPadicNorm 2 f1 := by
                  rcases lt_or_eq_of_le hf1_le16 with hf1_lt | hf1_eq
                  · have hf3_eq16 : ‖f3‖ = (16 : ℝ)⁻¹ := by
                      have hdiff : f1 - f3 = (16 : ℚ_[2]) * (q : ℚ_[2]) := by
                        dsimp [f1, f3]; simp only [map_neg, map_mul, map_ofNat, map_natCast]; ring
                      have hn_diff : ‖f1 - f3‖ = (16 : ℝ)⁻¹ := by
                        rw [hdiff, norm_mul, hnorm16, hnq, mul_one]
                      rcases lt_or_eq_of_le hf3_le16 with hf3_lt | hf3_eq'
                      · exfalso
                        have hlt_d : ‖f1 - f3‖ < (16 : ℝ)⁻¹ := by
                          rw [sub_eq_add_neg]
                          exact (Padic.nonarchimedean _ _).trans_lt
                            (max_lt hf1_lt (by rwa [norm_neg]))
                        linarith
                      · exact hf3_eq'
                    have hev_f3 : HasEvenPadicNorm 2 f3 := ⟨-2, by rw [hf3_eq16]; norm_num⟩
                    exact hasEvenPadicNorm_of_mul_left hf3_ne hev_f3 (by rwa [mul_comm])
                  · exact ⟨-2, by rw [hf1_eq]; norm_num⟩
                refine hclose _ _ (2 * u + k) hev_f1 h1 ⟨h14_ne _, ?_⟩
                rw [← h2, fieldSquareClassOf_eq_iff]
                refine ⟨1, one_ne_zero, ?_⟩
                change 1 + 4 * (2 * (u : ℚ_[2]) + (k : ℚ_[2])) = f2 * 1 ^ 2
                dsimp [f2]; simp only [map_neg, map_natCast]; rw [hx_u, hq_cast]; ring
            · -- Subcase `‖x‖ = (4 : ℝ)⁻¹` (`x = 4 * u`, `‖u‖ = 1`):
              have hu_norm : ‖x / 4‖ = 1 := by rw [norm_div, hx_eq_q, hnorm4]; norm_num
              let u : ℤ_[2] := ⟨x / 4, hu_norm.le⟩
              have hx_u : x = 4 * (u : ℚ_[2]) := by change x = 4 * (x / 4); ring
              have hev_f1 : HasEvenPadicNorm 2 (x - algebraMap ℚ ℚ_[2] (-8 * (q : ℚ))) := by
                have hrew : x - algebraMap ℚ ℚ_[2] (-8 * (q : ℚ)) =
                    4 * ((u : ℚ_[2]) + 2 * (q : ℚ_[2])) := by
                  simp only [map_neg, map_mul, map_ofNat, map_natCast]; rw [hx_u]; ring
                have hn_u2q : ‖(u : ℚ_[2]) + 2 * (q : ℚ_[2])‖ = 1 := by
                  have hlt : ‖2 * (q : ℚ_[2])‖ < ‖(u : ℚ_[2])‖ := by
                    rw [norm_mul, hnorm2, hnq, hu_norm]; norm_num
                  exact (padic_norm_add_eq_left_of_lt hlt).trans hu_norm
                refine ⟨-1, ?_⟩
                rw [hrew, norm_mul, hnorm4, hn_u2q, mul_one]; norm_num
              refine hclose _ _ (u + k) hev_f1 h1 ⟨h14_ne _, ?_⟩
              rw [← h2, fieldSquareClassOf_eq_iff]
              refine ⟨1, one_ne_zero, ?_⟩
              change 1 + 4 * ((u : ℚ_[2]) + (k : ℚ_[2])) =
                (x - algebraMap ℚ ℚ_[2] (-(q : ℚ))) * 1 ^ 2
              simp only [map_neg, map_natCast]; rw [hx_u, hq_cast]; ring
          · -- Subcase `‖x‖ = 1`:
            have hx_eq1 : ‖x‖ = 1 := le_antisymm hx_le1 (not_lt.mp hx_lt1)
            have hn_f1 : ‖x - algebraMap ℚ ℚ_[2] (-8 * (q : ℚ))‖ = 1 := by
              have hlt : ‖-algebraMap ℚ ℚ_[2] (-8 * (q : ℚ))‖ < ‖x‖ := by
                have : -algebraMap ℚ ℚ_[2] (-8 * (q : ℚ)) = (8 : ℚ_[2]) * (q : ℚ_[2]) := by simp
                rw [this, norm_mul, hnorm8, hnq, hx_eq1]; norm_num
              rw [sub_eq_add_neg]
              exact (padic_norm_add_eq_left_of_lt hlt).trans hx_eq1
            let x₀ : ℤ_[2] := ⟨x, hx_eq1.le⟩
            obtain ⟨sx, hsx⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul x₀ hx_eq1
            have hsx_q : x ^ 2 = 1 + 8 * (sx : ℚ_[2]) := congrArg Subtype.val hsx
            refine hclose _ _ (2 * sx - 16 * (q : ℤ_[2]) ^ 2)
              (hasEvenPadicNorm_of_norm_eq_one hn_f1) h1 ⟨h14_ne _, ?_⟩
            rw [← h2, fieldSquareClassOf_eq_iff]
            have hf2_ne' : x + (q : ℚ_[2]) ≠ 0 := by
              intro h0; exact hf2_ne (by simp; linear_combination h0)
            refine ⟨y / (x + (q : ℚ_[2])), div_ne_zero hy_ne hf2_ne', ?_⟩
            change 1 + 4 * (2 * (sx : ℚ_[2]) - 16 * (q : ℚ_[2]) ^ 2) =
              (x - algebraMap ℚ ℚ_[2] (-(q : ℚ))) * (y / (x + (q : ℚ_[2]))) ^ 2
            simp only [map_neg, map_mul, map_ofNat, map_natCast, sub_neg_eq_add] at heq ⊢
            field_simp [hf2_ne']
            linear_combination -heq - (x + (q : ℚ_[2])) * hsx_q

/-- **`7`-Adic Local Elimination on `x021AlgTwist q` (`v = 7`, `¬ IsSquare (q : ZMod 7)`)**:
Whenever `b.natAbs ∈ {1, 7, q, 7 * q}`, `q % 4 = 1`, `(4 : ℤ) ∣ (b - 1)`, and `(1, [b])` is the
`7`-adic `cubicClassicalKummer` image of a point `P ∈ (x021AlgTwist q)(ℚ_[7])` (`q` prime,
`¬ IsSquare (q : ZMod 7)`), we must have `b = 1`. -/
theorem x021Twist_padic_seven_elim {q : ℕ} [hq : Fact q.Prime]
    (hq4 : q % 4 = 1) (hq7_nsq : ¬ IsSquare (q : ZMod 7)) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∀ (P : ((x021AlgTwist q).toAffine.baseChange ℚ_[7]).Point)
      {b : ℤ} (hb : (b : ℚ) ≠ 0),
      (b.natAbs = 1 ∨ b.natAbs = 7 ∨ b.natAbs = q ∨ b.natAbs = 7 * q) →
      (4 : ℤ) ∣ (b - 1) →
      cubicClassicalKummer
        (x021Twist_h12 hq.1.pos)
        (x021Twist_h23 hq.1.pos)
        (x021Twist_h31 hq.1.pos) ℚ_[7] P =
        (mapFieldSquareClassHom (algebraMap ℚ ℚ_[7])
           (fieldSquareClassOf ℚ (one_ne_zero : (1 : ℚ) ≠ 0)),
         mapFieldSquareClassHom (algebraMap ℚ ℚ_[7]) (fieldSquareClassOf ℚ hb)) →
      b = 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hnorm7 : ‖(7 : ℚ_[7])‖ = (7 : ℝ)⁻¹ := Padic.norm_p (p := 7)
  have h2_nd : ¬ (7 ∣ 2) := by decide
  have hq7_ne : q ≠ 7 := by omega
  have hq_nd : ¬ (7 ∣ q) := fun hd ↦
    hq7_ne ((hq.1.eq_one_or_self_of_dvd 7 hd).resolve_left (by decide)).symm
  have hn2 : ‖(2 : ℚ_[7])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h2_nd
  have hn16 : ‖(16 : ℚ_[7])‖ = 1 := by
    have : (16 : ℚ_[7]) = (2 : ℚ_[7]) ^ 4 := by norm_num
    rw [this, norm_pow, hn2]; norm_num
  have hnq : ‖(q : ℚ_[7])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hq_nd
  have htoZMod_zero : ∀ z₀ : ℤ_[7], ‖(z₀ : ℚ_[7])‖ < 1 → PadicInt.toZMod z₀ = 0 := by
    intro z₀ hz₀
    obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd z₀).mp hz₀
    have hm := congrArg (PadicInt.toZMod (p := 7)) ht
    rw [map_mul, map_natCast, CharP.cast_eq_zero (ZMod 7) 7, zero_mul] at hm
    exact hm
  have hnot_even_7 : ∀ c : ℚ_[7], ‖c‖ = (7 : ℝ)⁻¹ → ¬ HasEvenPadicNorm 7 c := by
    rintro c hc ⟨m, hm⟩
    rw [hc] at hm
    have hinv : (7 : ℝ)⁻¹ = (7 : ℝ) ^ (-1 : ℤ) := by norm_num
    rw [hinv] at hm
    have hexp : (-1 : ℤ) = 2 * m := (zpow_right_inj₀ (by norm_num) (by norm_num)).mp hm
    omega
  intro P b hb hb_cases hb4 hmatch
  have hb_p_ne : algebraMap ℚ ℚ_[7] (b : ℚ) ≠ 0 :=
    fun h ↦ hb ((map_eq_zero (algebraMap ℚ ℚ_[7])).mp h)
  have h1 := (congrArg Prod.fst hmatch).trans
    (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[7]) (one_ne_zero : (1 : ℚ) ≠ 0))
  have h2 := (congrArg Prod.snd hmatch).trans
    (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[7]) hb)
  have helim_unit1 : ∀ (δ : ℚ_[7]), ‖δ‖ < 1 →
      (∃ hc : (1 + δ) ≠ 0,
        fieldSquareClassOf ℚ_[7] hc = fieldSquareClassOf ℚ_[7] hb_p_ne) →
      b = 1 := by
    intro δ hδ_lt ⟨hc, heq⟩
    have hc_norm : ‖1 + δ‖ = 1 :=
      (padic_norm_add_eq_left_of_lt (by simpa using hδ_lt)).trans norm_one
    have heb : HasEvenPadicNorm 7 (b : ℚ_[7]) := by
      have : algebraMap ℚ ℚ_[7] (b : ℚ) = (b : ℚ_[7]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc hb_p_ne heq).mp
        (hasEvenPadicNorm_of_norm_eq_one hc_norm)
    have hnot7_b : ¬ (7 ∣ b.natAbs) := by
      refine not_dvd_natAbs_of_hasEvenPadicNorm ?_ heb
      rcases hb_cases with h_1 | h_7 | h_q | h_7q
      · rw [h_1]; decide
      · rw [h_7]; decide
      · rw [h_q]; intro hd; exact hq_nd (dvd_trans (by decide : 7 ∣ 7 ^ 2) hd)
      · rw [h_7q]; intro ⟨m, hm⟩; exact hq_nd ⟨m, by omega⟩
    have hb_1_or_q : b.natAbs = 1 ∨ b.natAbs = q := by
      rcases hb_cases with h_1 | h_7 | h_q | h_7q
      · exact Or.inl h_1
      · exact absurd (by rw [h_7] : 7 ∣ b.natAbs) hnot7_b
      · exact Or.inr h_q
      · exact absurd (⟨q, h_7q⟩ : 7 ∣ b.natAbs) hnot7_b
    obtain ⟨w, hw_ne, hcw⟩ := (fieldSquareClassOf_eq_iff hc hb_p_ne).mp heq
    have hb_norm1 : ‖algebraMap ℚ ℚ_[7] (b : ℚ)‖ = 1 := by
      have hcast : algebraMap ℚ ℚ_[7] (b : ℚ) = (b : ℚ_[7]) := by simp
      rw [hcast]
      rcases Int.natAbs_eq b with hpos | hneg
      · rw [hpos, Int.cast_natCast]
        rcases hb_1_or_q with h_1 | h_q
        · rw [h_1]; simp
        · rw [h_q]; exact hnq
      · rw [hneg, Int.cast_neg, norm_neg, Int.cast_natCast]
        rcases hb_1_or_q with h_1 | h_q
        · rw [h_1]; simp
        · rw [h_q]; exact hnq
    have hw_norm1 : ‖w‖ = 1 := by
      have hn := congrArg norm hcw
      rw [hc_norm, norm_mul, hb_norm1, one_mul, norm_pow] at hn
      nlinarith [norm_nonneg w]
    let δ₀ : ℤ_[7] := ⟨δ, hδ_lt.le⟩
    let w₀ : ℤ_[7] := ⟨w, hw_norm1.le⟩
    have hint : (1 : ℤ_[7]) + δ₀ = (b : ℤ_[7]) * w₀ ^ 2 := by
      apply Subtype.ext; push_cast; simpa using hcw
    have hm := congrArg (PadicInt.toZMod (p := 7)) hint
    rw [map_add, map_one, htoZMod_zero δ₀ hδ_lt, add_zero, map_mul, map_intCast, map_pow] at hm
    rcases hb_1_or_q with hb1 | hbq
    · rcases Int.natAbs_eq_iff.mp hb1 with rfl | rfl
      · rfl
      · exfalso; omega
    · rcases Int.natAbs_eq_iff.mp hbq with hbp | hbn
      · exfalso
        rw [hbp, Int.cast_natCast] at hm
        have hw_bar_ne : PadicInt.toZMod w₀ ≠ 0 := by
          intro h0; rw [h0, zero_pow two_ne_zero, mul_zero] at hm
          exact one_ne_zero hm
        refine hq7_nsq ⟨(PadicInt.toZMod w₀)⁻¹, ?_⟩
        field_simp [hw_bar_ne]
        linear_combination hm.symm
      · exfalso; omega
  rcases P with _ | @⟨x, y, h⟩
  · dsimp [cubicClassicalKummer] at h2
    rw [← fieldSquareClassOf_one ℚ_[7]] at h2
    exact helim_unit1 0 (by simp) ⟨by norm_num, by simpa using h2⟩
  · dsimp [cubicClassicalKummer] at h1 h2
    split_ifs at h1 h2 with hx1 hx2
    · exfalso
      have hn_c1 : ‖algebraMap ℚ ℚ_[7] (-8 * (q : ℚ) - -(q : ℚ)) *
          algebraMap ℚ ℚ_[7] (-8 * (q : ℚ) - 8 * (q : ℚ))‖ = (7 : ℝ)⁻¹ := by
        have : algebraMap ℚ ℚ_[7] (-8 * (q : ℚ) - -(q : ℚ)) *
            algebraMap ℚ ℚ_[7] (-8 * (q : ℚ) - 8 * (q : ℚ)) =
            (7 : ℚ_[7]) * (16 : ℚ_[7]) * (q : ℚ_[7]) ^ 2 := by simp; ring
        rw [this, norm_mul, norm_mul, hnorm7, hn16, norm_pow, hnq]; norm_num
      have hev1 : HasEvenPadicNorm 7 _ :=
        (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h1).mpr
          (hasEvenPadicNorm_of_norm_eq_one (by simp))
      exact hnot_even_7 _ hn_c1 hev1
    · exfalso
      have hn_c1 : ‖algebraMap ℚ ℚ_[7] (-(q : ℚ) - -8 * (q : ℚ))‖ = (7 : ℝ)⁻¹ := by
        have : algebraMap ℚ ℚ_[7] (-(q : ℚ) - -8 * (q : ℚ)) = (7 : ℚ_[7]) * (q : ℚ_[7]) := by
          simp; ring
        rw [this, norm_mul, hnorm7, hnq, mul_one]
      have hev1 : HasEvenPadicNorm 7 _ :=
        (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h1).mpr
          (hasEvenPadicNorm_of_norm_eq_one (by simp))
      exact hnot_even_7 _ hn_c1 hev1
    · by_cases hx3 : x = algebraMap ℚ ℚ_[7] (8 * (q : ℚ))
      · exfalso
        obtain ⟨r, hr_ne, hcr⟩ := (fieldSquareClassOf_eq_iff _ _).mp h1
        rw [hx3] at hcr
        have hcr' : (16 : ℚ_[7]) * (q : ℚ_[7]) = r ^ 2 := by
          simp only [map_mul, map_neg, map_ofNat, map_natCast, map_one, one_mul] at hcr
          linear_combination hcr
        have hr_norm1 : ‖r‖ = 1 := by
          have hn := congrArg norm hcr'
          rw [norm_mul, hn16, hnq, mul_one, norm_pow] at hn
          nlinarith [norm_nonneg r]
        let r₀ : ℤ_[7] := ⟨r, hr_norm1.le⟩
        have hint : (16 : ℤ_[7]) * (q : ℤ_[7]) = r₀ ^ 2 := by
          apply Subtype.ext; push_cast; exact hcr'
        have hm := congrArg (PadicInt.toZMod (p := 7)) hint
        rw [map_mul, map_ofNat, map_natCast, map_pow] at hm
        have h4_ne : (4 : ZMod 7) ≠ 0 := by decide
        have h16_eq : (16 : ZMod 7) = 4 * 4 := by decide
        rw [h16_eq] at hm
        refine hq7_nsq ⟨PadicInt.toZMod r₀ / 4, ?_⟩
        field_simp [h4_ne]
        linear_combination hm
      · have heq :=
          (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
        have hf1_ne : x - algebraMap ℚ ℚ_[7] (-8 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx1
        have hf2_ne : x - algebraMap ℚ ℚ_[7] (-(q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx2
        have hf3_ne : x - algebraMap ℚ ℚ_[7] (8 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx3
        have hy_ne : y ≠ 0 := by
          intro hy0; rw [hy0, zero_pow two_ne_zero] at heq
          exact mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne heq.symm
        obtain ⟨u, hu_ne, hxu⟩ := (fieldSquareClassOf_eq_iff _ _).mp h1
        have hxu' : x + 8 * (q : ℚ_[7]) = u ^ 2 := by
          simp only [map_neg, map_mul, map_ofNat, map_natCast, map_one, one_mul] at hxu
          linear_combination hxu
        by_cases hu_lt1 : ‖u‖ < 1
        · exfalso
          have hu_le : ‖u‖ ≤ (7 : ℝ)⁻¹ :=
            padic_norm_le_inv_p_of_lt_one (by simpa using hu_lt1)
          have hu2_le : ‖u ^ 2‖ ≤ (49 : ℝ)⁻¹ := by
            rw [norm_pow]; nlinarith [norm_nonneg u]
          have hn_u7q : ‖u ^ 2 - 7 * (q : ℚ_[7])‖ = (7 : ℝ)⁻¹ := by
            have hlt : ‖u ^ 2‖ < ‖-(7 * (q : ℚ_[7]))‖ := by
              rw [norm_neg, norm_mul, hnorm7, hnq, mul_one]; linarith
            rw [sub_eq_add_neg, add_comm]
            exact (padic_norm_add_eq_left_of_lt hlt).trans
              (by rw [norm_neg, norm_mul, hnorm7, hnq, mul_one])
          have hn_u16q : ‖u ^ 2 - 16 * (q : ℚ_[7])‖ = 1 := by
            have hlt : ‖u ^ 2‖ < ‖-(16 * (q : ℚ_[7]))‖ := by
              rw [norm_neg, norm_mul, hn16, hnq, mul_one]; linarith
            rw [sub_eq_add_neg, add_comm]
            exact (padic_norm_add_eq_left_of_lt hlt).trans
              (by rw [norm_neg, norm_mul, hn16, hnq, mul_one])
          have hyu_eq : (y / u) ^ 2 = (u ^ 2 - 7 * (q : ℚ_[7])) * (u ^ 2 - 16 * (q : ℚ_[7])) := by
            simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
            have hx_val : x = u ^ 2 - 8 * (q : ℚ_[7]) := by linear_combination hxu'
            rw [hx_val] at heq
            field_simp [hu_ne]
            linear_combination heq
          have hn_prod : ‖(u ^ 2 - 7 * (q : ℚ_[7])) * (u ^ 2 - 16 * (q : ℚ_[7]))‖ = (7 : ℝ)⁻¹ := by
            rw [norm_mul, hn_u7q, hn_u16q, mul_one]
          exact hnot_even_7 _ hn_prod
            (hasEvenPadicNorm_of_norm_eq_sq (div_ne_zero hy_ne hu_ne)
              (by rw [← norm_pow, hyu_eq]))
        · have hu_ge1 : 1 ≤ ‖u‖ := not_lt.mp hu_lt1
          have hu2_ge1 : 1 ≤ ‖u ^ 2‖ := by rw [norm_pow]; nlinarith [norm_nonneg u]
          let δ : ℚ_[7] := -(7 * (q : ℚ_[7])) / u ^ 2
          have hδ_lt1 : ‖δ‖ < 1 := by
            dsimp [δ]
            rw [norm_div, norm_neg, norm_mul, hnorm7, hnq, mul_one]
            have hle : (7 : ℝ)⁻¹ / ‖u ^ 2‖ ≤ (7 : ℝ)⁻¹ :=
              div_le_self (by norm_num) hu2_ge1
            linarith
          have hc_ne : (1 + δ) ≠ 0 := by
            intro h0
            have hn1 : ‖1 + δ‖ = 1 :=
              (padic_norm_add_eq_left_of_lt (by simpa using hδ_lt1)).trans norm_one
            rw [h0, norm_zero] at hn1; norm_num at hn1
          refine helim_unit1 δ hδ_lt1 ⟨hc_ne, ?_⟩
          rw [← h2, fieldSquareClassOf_eq_iff]
          refine ⟨u⁻¹, inv_ne_zero hu_ne, ?_⟩
          dsimp [δ]
          have hx_val : x = u ^ 2 - 8 * (q : ℚ_[7]) := by linear_combination hxu'
          simp only [map_neg, map_natCast]
          rw [hx_val]
          field_simp [hu_ne]
          ring

/-- Squarefree classification over `{7, q}`: any positive squarefree natural number `n` with
`¬ (2 ∣ n)`, `¬ (3 ∣ n)`, and no prime divisors outside `{2, 3, 7, q}` satisfies
`n ∈ {1, 7, q, 7 * q}`. -/
theorem eq_one_or_seven_or_q_or_seven_mul_q_of_sqf {n q : ℕ}
    (hn_ne : n ≠ 0) (_hq : q.Prime)
    (hsqf : ∀ r : ℕ, r.Prime → ¬ (r ^ 2 ∣ n))
    (hnot2 : ¬ (2 ∣ n)) (hnot3 : ¬ (3 ∣ n))
    (hout : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ≠ 7 → r ≠ q → ¬ (r ∣ n)) :
    n = 1 ∨ n = 7 ∨ n = q ∨ n = 7 * q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · let r : ℕ := n.minFac
      have hr : r.Prime := Nat.minFac_prime hn1
      have hr_dvd : r ∣ n := Nat.minFac_dvd n
      have hr_ne2 : r ≠ 2 := fun h2 ↦ hnot2 (h2 ▸ hr_dvd)
      have hr_ne3 : r ≠ 3 := fun h3 ↦ hnot3 (h3 ▸ hr_dvd)
      have hr_7q : r = 7 ∨ r = q := by
        by_contra hnot
        push Not at hnot
        exact hout r hr hr_ne2 hr_ne3 hnot.1 hnot.2 hr_dvd
      obtain ⟨m, hm_eq⟩ := hr_dvd
      have hm_ne : m ≠ 0 := fun h0 ↦ hn_ne (by rw [hm_eq, h0, mul_zero])
      have hm_lt : m < n := by
        rw [hm_eq]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm_ne) hr.one_lt
      have hr_nd_m : ¬ (r ∣ m) := by
        intro hrm; apply hsqf r hr; rw [hm_eq, sq]; exact Nat.mul_dvd_mul_left r hrm
      have hm_cases := ih m hm_lt hm_ne
        (fun p hp hpd ↦ hsqf p hp (hm_eq ▸ dvd_mul_of_dvd_right hpd r))
        (fun h2m ↦ hnot2 (hm_eq ▸ dvd_mul_of_dvd_right h2m r))
        (fun h3m ↦ hnot3 (hm_eq ▸ dvd_mul_of_dvd_right h3m r))
        (fun p hp hp2 hp3 hp7 hpq hpd ↦
          hout p hp hp2 hp3 hp7 hpq (hm_eq ▸ dvd_mul_of_dvd_right hpd r))
      rcases hr_7q with hr7 | hrq
      · rcases hm_cases with hm1 | hm7 | hmq | hm7q
        · exact Or.inr (Or.inl (by rw [hm_eq, hr7, hm1, mul_one]))
        · exact absurd (by rw [hr7, hm7] : r ∣ m) hr_nd_m
        · exact Or.inr (Or.inr (Or.inr (by rw [hm_eq, hr7, hmq])))
        · exact absurd (⟨q, by rw [hr7, hm7q]⟩ : r ∣ m) hr_nd_m
      · rcases hm_cases with hm1 | hm7 | hmq | hm7q
        · exact Or.inr (Or.inr (Or.inl (by rw [hm_eq, hrq, hm1, mul_one])))
        · exact Or.inr (Or.inr (Or.inr (by rw [hm_eq, hrq, hm7, mul_comm])))
        · exact absurd (by rw [hrq, hmq] : r ∣ m) hr_nd_m
        · exact absurd (⟨7, by rw [hrq, hm7q, mul_comm]⟩ : r ∣ m) hr_nd_m

/-- Unconditional `2`-Selmer, `Ш[2^∞] = 0`, and Rank-`0` Theorem on `x021AlgTwist q`
(`q ≡ 5, 17, 41 mod 84`). -/
theorem x021AlgTwist_twoSelmer_shaTwo_rankZero (q : ℕ) (hadm : IsX021AdmissiblePrime q) :
    letI : NeZero q := ⟨hadm.1.ne_zero⟩
    Finite (ellipticSelmer (x021AlgTwist q) two_pos) ∧
    Nat.card (ellipticSelmer (x021AlgTwist q) two_pos) = 4 ∧
    nsmulTorsionSubgroup (ellipticTateShafarevich (x021AlgTwist q)) 2 = ⊥ ∧
    IsMordellWeilBasisModTorsion (x021AlgTwist q) ![] ∧
    bsdRegulator (x021AlgTwist q) ![] = 1 ∧
    (∀ Q : (x021AlgTwist q).toAffine.Point, IsOfFinAddOrder Q) := by
  obtain ⟨hq_prime, hq4, hq3, hq7_mod⟩ := isX021AdmissiblePrime_iff_mod.mp hadm
  let _ : Fact q.Prime := ⟨hq_prime⟩
  let _ : NeZero q := ⟨hq_prime.ne_zero⟩
  have hq_pos : 0 < q := hq_prime.pos
  have hq7_nsq : ¬ IsSquare (q : ZMod 7) := by
    have hnot3 : ¬ IsSquare (3 : ZMod 7) := by decide
    have hnot5 : ¬ IsSquare (5 : ZMod 7) := by decide
    have hnot6 : ¬ IsSquare (6 : ZMod 7) := by decide
    have hnat : q = 7 * (q / 7) + q % 7 := (Nat.div_add_mod q 7).symm
    have hcast : (q : ZMod 7) = ((q % 7 : ℕ) : ZMod 7) := by
      conv_lhs => rw [hnat]
      push_cast
      have h70 : (7 : ZMod 7) = 0 := rfl
      rw [h70, zero_mul, zero_add]
    rw [hcast]
    rcases hq7_mod with h3 | h5 | h6
    · rw [h3]; exact hnot3
    · rw [h5]; exact hnot5
    · rw [h6]; exact hnot6
  let h12 := x021Twist_h12 hq_pos
  let h23 := x021Twist_h23 hq_pos
  let h31 := x021Twist_h31 hq_pos
  refine rank_zero_and_two_selmer_card_four_of_torsion_surj h12 h23 h31 ?_
  let W := x021AlgTwist q
  let eG := cubicGlobalCohomologyEquiv h12 h23 h31
  obtain ⟨hT0, hT1, hT2, hT3⟩ := x021Twist_torsion_kummer_images hq_pos
  intro s
  obtain ⟨a, ha_ne, ha_sqf, ha_eq⟩ := exists_squarefree_int_rep (eG s.1).1
  obtain ⟨b₀, hb₀_ne, hb₀_sqf, hb₀_eq⟩ := exists_squarefree_int_rep (eG s.1).2
  have ha_pos : 0 < a := by
    obtain ⟨P_R, hPR⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s.1 s.2 (.inl ())
    exact x021Twist_real_first_coord_pos hq_pos P_R ha_ne
      (by rw [← ha_eq]; exact (congrArg Prod.fst hPR).symm)
  have ha_not2 : ¬ (2 ∣ a.natAbs) := by
    obtain ⟨P_2, hP2⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s.1 s.2
        (.inr ⟨2, Nat.prime_two⟩)
    exact (x021Twist_padic_two_constraints hq4 P_2 ha_ne hb₀_ne
      (ha_sqf 2 Nat.prime_two) (hb₀_sqf 2 Nat.prime_two)
      (by rw [← ha_eq, ← hb₀_eq]; exact hP2.symm)).1
  have ha_not3 : ¬ (3 ∣ a.natAbs) := by
    obtain ⟨P_3, hP3⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s.1 s.2
        (.inr ⟨3, Nat.prime_three⟩)
    exact (x021Twist_padic_three_not_dvd hq3 P_3 ha_ne hb₀_ne
      (ha_sqf 3 Nat.prime_three) (hb₀_sqf 3 Nat.prime_three)
      (by rw [← ha_eq, ← hb₀_eq]; exact hP3.symm)).1
  have ha_cases : a.natAbs = 1 ∨ a.natAbs = 7 ∨ a.natAbs = q ∨ a.natAbs = 7 * q := by
    refine eq_one_or_seven_or_q_or_seven_mul_q_of_sqf
      (Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp ha_ne)) hq_prime ha_sqf ha_not2 ha_not3
      fun ℓ hℓ hℓ2 hℓ3 hℓ7 hℓq ↦ ?_
    let _ : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨P_ℓ, hPℓ⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s.1 s.2 (.inr ⟨ℓ, hℓ⟩)
    have hndq : ¬ (ℓ ∣ q) := fun hd ↦
      hℓq ((hq_prime.eq_one_or_self_of_dvd ℓ hd).resolve_left hℓ.ne_one)
    exact (x021Twist_good_prime_not_dvd hq_pos hℓ2 hℓ3 hℓ7 hndq P_ℓ ha_ne hb₀_ne
      (ha_sqf ℓ hℓ) (hb₀_sqf ℓ hℓ)
      (by rw [← ha_eq, ← hb₀_eq]; exact hPℓ.symm)).1
  have ha_eq_nat : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha_pos.le).symm
  have hex_Ta : ∃ T_a : nsmulTorsionSubgroup W.toAffine.Point 2,
      (eG (globalKummerHom W two_pos T_a.1)).1 = (eG s.1).1 := by
    rcases ha_cases with ha1 | ha7 | haq | ha7q
    · refine ⟨0, ?_⟩
      change (eG (globalKummerHom W two_pos 0)).1 = (eG s.1).1
      rw [hT0, ha_eq]; dsimp; symm
      rw [fieldSquareClassOf_eq_zero_iff]
      have ha_v : a = 1 := by rw [ha_eq_nat, ha1]; rfl
      exact ⟨1, by rw [ha_v]; norm_num⟩
    · refine ⟨cubicRatTorsionElem (cubicTorsionPt₁ h12 h23 h31)
        (two_nsmul_cubicTorsion_zero _), ?_⟩
      change (eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₁ h12 h23 h31)))).1 = (eG s.1).1
      rw [hT1, ha_eq, fieldSquareClassOf_eq_iff]
      have ha_v : a = 7 := by rw [ha_eq_nat, ha7]; rfl
      exact ⟨1, one_ne_zero, by rw [ha_v]; norm_num⟩
    · refine ⟨cubicRatTorsionElem (cubicTorsionPt₃ h12 h23 h31)
        (two_nsmul_cubicTorsion_zero _), ?_⟩
      change (eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₃ h12 h23 h31)))).1 = (eG s.1).1
      rw [hT3, ha_eq, fieldSquareClassOf_eq_iff]
      have ha_v : a = (q : ℤ) := by rw [ha_eq_nat, haq]
      exact ⟨1, one_ne_zero, by rw [ha_v]; simp⟩
    · refine ⟨cubicRatTorsionElem (cubicTorsionPt₂ h12 h23 h31)
        (two_nsmul_cubicTorsion_zero _), ?_⟩
      change (eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₂ h12 h23 h31)))).1 = (eG s.1).1
      rw [hT2, ha_eq, fieldSquareClassOf_eq_iff]
      have ha_v : a = 7 * (q : ℤ) := by rw [ha_eq_nat, ha7q]; push_cast; rfl
      exact ⟨1, one_ne_zero, by rw [ha_v]; simp⟩
  obtain ⟨T_a, hTa⟩ := hex_Ta
  let s' : ellipticSelmer W two_pos :=
    s - ⟨globalKummerHom W two_pos T_a.1, globalKummerHom_mem_ellipticSelmer W two_pos T_a.1⟩
  have hs'_fst : (eG s'.1).1 = 0 := by
    change (eG (s.1 - globalKummerHom W two_pos T_a.1)).1 = 0
    rw [map_sub, Prod.fst_sub, hTa, sub_self]
  have h1_eq : (eG s'.1).1 = fieldSquareClassOf ℚ (one_ne_zero : (1 : ℚ) ≠ 0) := by
    rw [hs'_fst, fieldSquareClassOf_one]
  have h1_int_eq : (eG s'.1).1 = fieldSquareClassOf ℚ (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) := by
    rw [hs'_fst]; simpa using (fieldSquareClassOf_one ℚ).symm
  obtain ⟨b, hb_ne, hb_sqf, hb_eq⟩ := exists_squarefree_int_rep (eG s'.1).2
  have hb_two : ¬ (2 ∣ b.natAbs) ∧ (4 : ℤ) ∣ (b - 1) := by
    obtain ⟨P_2, hP2⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2
        (.inr ⟨2, Nat.prime_two⟩)
    have hc := x021Twist_padic_two_constraints hq4 P_2
      (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) hb_ne (by decide) (hb_sqf 2 Nat.prime_two)
      (by rw [← h1_int_eq, ← hb_eq]; exact hP2.symm)
    exact ⟨hc.2.1, hc.2.2⟩
  have hb_not3 : ¬ (3 ∣ b.natAbs) := by
    obtain ⟨P_3, hP3⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2
        (.inr ⟨3, Nat.prime_three⟩)
    exact (x021Twist_padic_three_not_dvd hq3 P_3
      (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) hb_ne (by decide) (hb_sqf 3 Nat.prime_three)
      (by rw [← h1_int_eq, ← hb_eq]; exact hP3.symm)).2
  have hb_cases : b.natAbs = 1 ∨ b.natAbs = 7 ∨ b.natAbs = q ∨ b.natAbs = 7 * q := by
    refine eq_one_or_seven_or_q_or_seven_mul_q_of_sqf
      (Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp hb_ne)) hq_prime hb_sqf hb_two.1 hb_not3
      fun ℓ hℓ hℓ2 hℓ3 hℓ7 hℓq ↦ ?_
    let _ : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨P_ℓ, hPℓ⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2 (.inr ⟨ℓ, hℓ⟩)
    have hndq : ¬ (ℓ ∣ q) := fun hd ↦
      hℓq ((hq_prime.eq_one_or_self_of_dvd ℓ hd).resolve_left hℓ.ne_one)
    exact (x021Twist_good_prime_not_dvd hq_pos hℓ2 hℓ3 hℓ7 hndq P_ℓ
      (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) hb_ne
      (by rw [Int.natAbs_one]; intro hd; have := Nat.le_of_dvd one_pos hd; nlinarith [hℓ.one_lt])
      (hb_sqf ℓ hℓ)
      (by rw [← h1_int_eq, ← hb_eq]; exact hPℓ.symm)).2
  obtain ⟨P_7, hP7⟩ :=
    exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2
      (.inr ⟨7, by decide⟩)
  have hb1 : b = 1 :=
    x021Twist_padic_seven_elim hq4 hq7_nsq P_7 hb_ne hb_cases hb_two.2
      (by rw [← h1_eq, ← hb_eq]; exact hP7.symm)
  have hs'0 : s'.1 = 0 := by
    apply eG.injective
    rw [map_zero]
    apply Prod.ext
    · exact hs'_fst
    · change (eG s'.1).2 = 0
      rw [hb_eq, fieldSquareClassOf_eq_zero_iff]
      exact ⟨1, by rw [hb1]; norm_num⟩
  refine ⟨T_a, ?_⟩
  have hsub0 : s.1 - globalKummerHom W two_pos T_a.1 = 0 := hs'0
  exact (sub_eq_zero.mp hsub0).symm

/-- Transport of `2`-Selmer cardinality `4`, `Ш[2^∞] = ⊥`, and rank `0` across any
`C : VariableChange ℚ` (`W' = C • W`). -/
theorem twoSelmer_shaTwo_rankZero_of_variableChange_eq
    (C : VariableChange ℚ) (W W' : WeierstrassCurve ℚ) [W.IsElliptic] [W'.IsElliptic]
    (hCW : C • W = W')
    (hfin : Finite (ellipticSelmer W two_pos))
    (hcard : Nat.card (ellipticSelmer W two_pos) = 4)
    (hsha2 : nsmulTorsionSubgroup (ellipticTateShafarevich W) 2 = ⊥)
    (hall_tors : ∀ Q : W.toAffine.Point, IsOfFinAddOrder Q) :
    Finite (ellipticSelmer W' two_pos) ∧
    Nat.card (ellipticSelmer W' two_pos) = 4 ∧
    nsmulTorsionSubgroup (ellipticTateShafarevich W') 2 = ⊥ ∧
    shaPrimary W' 2 = ⊥ ∧
    Finite (shaPrimary W' 2) ∧
    shaPrimaryCard W' 2 = 1 ∧
    IsMordellWeilBasisModTorsion W' ![] ∧
    bsdRegulator W' ![] = 1 ∧
    (∀ Q : W'.toAffine.Point, IsOfFinAddOrder Q) := by
  subst hCW
  let eSel := ellipticSelmerEquiv C W two_pos
  let eSha := ellipticTateShafarevichEquiv C W
  let ePt := variableChangePointEquiv C W
  have hfin' : Finite (ellipticSelmer (C • W) two_pos) := Finite.of_equiv _ eSel.symm.toEquiv
  have hcard' : Nat.card (ellipticSelmer (C • W) two_pos) = 4 := by
    rw [Nat.card_congr eSel.toEquiv, hcard]
  have hsha2' : nsmulTorsionSubgroup (ellipticTateShafarevich (C • W)) 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx' : eSha x ∈ nsmulTorsionSubgroup (ellipticTateShafarevich W) 2 := by
      change (2 : ℕ) • eSha x = 0
      rw [← map_nsmul, hx, map_zero]
    rw [hsha2, AddSubgroup.mem_bot] at hx'
    exact AddSubgroup.mem_bot.mpr (eSha.injective (hx'.trans (map_zero eSha).symm))
  obtain ⟨hp_bot, hp_fin, hp_card1⟩ :=
    shaPrimary_eq_bot_and_card_one_of_nsmulTorsion_eq_bot (C • W) 2 hsha2'
  have hall_tors' : ∀ Q : (C • W).toAffine.Point, IsOfFinAddOrder Q := by
    intro Q
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hall_tors (ePt Q))
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩
    apply ePt.injective
    rw [map_nsmul, hn0, map_zero]
  exact ⟨hfin', hcard', hsha2', hp_bot, hp_fin, hp_card1,
    isMordellWeilBasisModTorsion_empty_of_forall_torsion (C • W) hall_tors',
    bsdRegulator_empty_eq_one (C • W), hall_tors'⟩

/-- **Unconditional `2`-Selmer Exhaustion, `Ш[2^∞] = 0`, and Mordell–Weil Rank `0` on
`x021TwistMin q` (`q ≡ 5, 17, 41 mod 84`, `0 sorry`)**. -/
theorem x021TwistMin_twoSelmer_shaTwo_rankZero (q : ℕ) (hadm : IsX021AdmissiblePrime q) :
    letI : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hadm.1.ne_zero
    Finite (ellipticSelmer (x021TwistMin q) two_pos) ∧
    Nat.card (ellipticSelmer (x021TwistMin q) two_pos) = 4 ∧
    nsmulTorsionSubgroup (ellipticTateShafarevich (x021TwistMin q)) 2 = ⊥ ∧
    shaPrimary (x021TwistMin q) 2 = ⊥ ∧
    Finite (shaPrimary (x021TwistMin q) 2) ∧
    shaPrimaryCard (x021TwistMin q) 2 = 1 ∧
    IsMordellWeilBasisModTorsion (x021TwistMin q) ![] ∧
    bsdRegulator (x021TwistMin q) ![] = 1 ∧
    (∀ Q : (x021TwistMin q).toAffine.Point, IsOfFinAddOrder Q) := by
  let _ : NeZero q := ⟨hadm.1.ne_zero⟩
  let _ : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hadm.1.ne_zero
  obtain ⟨hfin, hcard, hsha2, _, _, hall_tors⟩ := x021AlgTwist_twoSelmer_shaTwo_rankZero q hadm
  exact twoSelmer_shaTwo_rankZero_of_variableChange_eq x021CubicToMinChange
    (x021AlgTwist q) (x021TwistMin q) (x021CubicToMinChange_smul_algTwist q)
    hfin hcard hsha2 hall_tors

/-- No rational prime `p` is a square in `ℚ`. -/
private theorem rat_sq_ne_prime {p : ℕ} (hp : p.Prime) (z : ℚ) : z ^ 2 ≠ (p : ℚ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hsq
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hcast : (z : ℚ_[p]) ^ 2 = (p : ℚ_[p]) := by exact_mod_cast hsq
  have hzp_ne : (z : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hcast
    have hn := congrArg norm hcast
    rw [norm_zero, Padic.norm_p (p := p)] at hn
    exact (inv_ne_zero hp_pos.ne') hn.symm
  obtain ⟨m, hm⟩ := hasEvenPadicNorm_of_norm_eq_sq hzp_ne (by rw [← norm_pow, hcast])
  rw [Padic.norm_p (p := p)] at hm
  have hinv : (p : ℝ)⁻¹ = (p : ℝ) ^ (-1 : ℤ) := (zpow_neg_one (p : ℝ)).symm
  rw [hinv] at hm
  have hexp : (-1 : ℤ) = 2 * m := (zpow_right_inj₀ hp_pos hp_gt1.ne').mp hm
  omega

private theorem x021Twist_duplication_y_ne_zero {q : ℕ} (hq_prime : q.Prime)
    {x y x₂ y₂ : ℚ} (hy : y ≠ 0)
    (heq_fac : y ^ 2 = (x + 8 * (q : ℚ)) * (x + (q : ℚ)) * (x - 8 * (q : ℚ)))
    (hx₂_formula :
      x₂ = (x ^ 4 + 128 * (q : ℚ) ^ 2 * x ^ 2 + 512 * (q : ℚ) ^ 3 * x + 4352 * (q : ℚ) ^ 4) /
        (4 * y ^ 2))
    (h₂ : (x021AlgTwist q).toAffine.Nonsingular x₂ y₂) :
    y₂ ≠ 0 := by
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
  intro hy₂0
  have heq₂ : y₂ ^ 2 = (x₂ + 8 * (q : ℚ)) * (x₂ + (q : ℚ)) * (x₂ - 8 * (q : ℚ)) := by
    have h1 := ((x021AlgTwist q).toAffine.equation_iff x₂ y₂).mp h₂.1
    simp only [x021AlgTwist, cubicTwoTorsionCurve] at h1
    linear_combination h1
  rw [hy₂0, zero_pow two_ne_zero] at heq₂
  have h4y2_ne : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
  rcases mul_eq_zero.mp heq₂.symm with h12_0 | h3_0
  · rcases mul_eq_zero.mp h12_0 with h1_0 | h2_0
    · have hx₂_val : x₂ = -8 * (q : ℚ) := by linarith
      have hpoly : (x ^ 2 + 16 * (q : ℚ) * x - 48 * (q : ℚ) ^ 2) ^ 2 = 0 := by
        have hmul : x₂ * (4 * y ^ 2) = -8 * (q : ℚ) * (4 * y ^ 2) := by rw [hx₂_val]
        rw [hx₂_formula, div_mul_cancel₀ _ h4y2_ne, heq_fac] at hmul
        linear_combination hmul
      have hquad := sq_eq_zero_iff.mp hpoly
      refine rat_sq_ne_prime (by decide : Nat.Prime 7) ((x + 8 * (q : ℚ)) / (4 * (q : ℚ))) ?_
      field_simp [hq_ne]; linear_combination hquad
    · have hx₂_val : x₂ = -(q : ℚ) := by linarith
      have hpoly : (x ^ 2 + 2 * (q : ℚ) * x + 64 * (q : ℚ) ^ 2) ^ 2 = 0 := by
        have hmul : x₂ * (4 * y ^ 2) = -(q : ℚ) * (4 * y ^ 2) := by rw [hx₂_val]
        rw [hx₂_formula, div_mul_cancel₀ _ h4y2_ne, heq_fac] at hmul
        linear_combination hmul
      have hquad := sq_eq_zero_iff.mp hpoly
      have hpos_q2 : (0 : ℚ) < (q : ℚ) ^ 2 := sq_pos_of_ne_zero hq_ne
      have hsum : (x + (q : ℚ)) ^ 2 + 63 * (q : ℚ) ^ 2 = 0 := by linear_combination hquad
      nlinarith [sq_nonneg (x + (q : ℚ))]
  · have hx₂_val : x₂ = 8 * (q : ℚ) := by linarith
    have hpoly : ((x - 20 * (q : ℚ)) * (x + 4 * (q : ℚ))) ^ 2 = 0 := by
      have hmul : x₂ * (4 * y ^ 2) = 8 * (q : ℚ) * (4 * y ^ 2) := by rw [hx₂_val]
      rw [hx₂_formula, div_mul_cancel₀ _ h4y2_ne, heq_fac] at hmul
      linear_combination hmul
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hpoly) with hx20 | hxm4
    · have hxv : x = 20 * (q : ℚ) := by linarith
      rw [hxv] at heq_fac
      refine rat_sq_ne_prime hq_prime (y / (84 * (q : ℚ))) ?_
      field_simp [hq_ne]; linear_combination heq_fac
    · have hxv : x = -4 * (q : ℚ) := by linarith
      rw [hxv] at heq_fac
      refine rat_sq_ne_prime hq_prime (y / (12 * (q : ℚ))) ?_
      field_simp [hq_ne]; linear_combination heq_fac

/-- **`2`-Adic Duplication Step on `x021AlgTwist q` (`q` prime, `q % 4 = 1`, `q ≠ 7`)**:
For every affine rational point `P = (x, y)` on `x021AlgTwist q` with `y ≠ 0`, `[2]P = (x₂, y₂)`
is affine with `y₂ ≠ 0`, satisfies `‖(x₂ : ℚ_[2])‖ = 4 * ‖(x : ℚ_[2])‖` whenever `1 < ‖(x : ℚ_[2])‖`,
satisfies `1 < ‖(x₂ : ℚ_[2])‖` whenever `‖(x : ℚ_[2])‖ ≠ (4 : ℝ)⁻¹`, and satisfies
`‖(x₂ : ℚ_[2])‖ = (8 : ℝ)⁻¹` whenever `‖(x : ℚ_[2])‖ = (4 : ℝ)⁻¹`. -/
theorem x021Twist_duplication_two_adic_step {q : ℕ} (hq_prime : q.Prime)
    (hq4 : q % 4 = 1) {x y : ℚ}
    (h : (x021AlgTwist q).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (x₂ y₂ : ℚ) (h₂ : (x021AlgTwist q).toAffine.Nonsingular x₂ y₂),
      (2 : ℕ) • Point.some x y h = Point.some x₂ y₂ h₂ ∧
      y₂ ≠ 0 ∧
      (1 < ‖(x : ℚ_[2])‖ → ‖(x₂ : ℚ_[2])‖ = 4 * ‖(x : ℚ_[2])‖) ∧
      (‖(x : ℚ_[2])‖ ≠ (4 : ℝ)⁻¹ → 1 < ‖(x₂ : ℚ_[2])‖) ∧
      (‖(x : ℚ_[2])‖ = (4 : ℝ)⁻¹ → ‖(x₂ : ℚ_[2])‖ = (8 : ℝ)⁻¹) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq_pos : 0 < q := hq_prime.pos
  have hnegY : (x021AlgTwist q).toAffine.negY x y = -y := by
    unfold WeierstrassCurve.Affine.negY
    simp [x021AlgTwist, cubicTwoTorsionCurve]
  have hy_ne_negY : y ≠ (x021AlgTwist q).toAffine.negY x y := by
    rw [hnegY]; intro heq; apply hy; linarith
  have heq_fac : y ^ 2 = (x + 8 * (q : ℚ)) * (x + (q : ℚ)) * (x - 8 * (q : ℚ)) := by
    have h1 := ((x021AlgTwist q).toAffine.equation_iff x y).mp h.1
    simp only [x021AlgTwist, cubicTwoTorsionCurve] at h1
    linear_combination h1
  set L : ℚ := (x021AlgTwist q).toAffine.slope x x y y
  set x₂ : ℚ := (x021AlgTwist q).toAffine.addX x x L
  set y₂ : ℚ := (x021AlgTwist q).toAffine.addY x x y L
  have h₂ : (x021AlgTwist q).toAffine.Nonsingular x₂ y₂ :=
    (x021AlgTwist q).toAffine.nonsingular_add h h (fun hneg ↦ hy_ne_negY hneg.2)
  have h2P : (2 : ℕ) • Point.some x y h = Point.some x₂ y₂ h₂ := by
    rw [two_nsmul, Point.add_of_Y_ne (hy := hy_ne_negY)]
  have hL_eq : L = (3 * x ^ 2 + 2 * (q : ℚ) * x - 64 * (q : ℚ) ^ 2) / (2 * y) := by
    dsimp [L]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_negY, hnegY]
    simp only [x021AlgTwist, cubicTwoTorsionCurve]
    ring
  have hx₂_formula :
      x₂ = (x ^ 4 + 128 * (q : ℚ) ^ 2 * x ^ 2 + 512 * (q : ℚ) ^ 3 * x + 4352 * (q : ℚ) ^ 4) /
        (4 * y ^ 2) := by
    dsimp [x₂, WeierstrassCurve.Affine.addX]
    rw [hL_eq]
    simp only [x021AlgTwist, cubicTwoTorsionCurve]
    have hstep :
        ((3 * x ^ 2 + 2 * (q : ℚ) * x - 64 * (q : ℚ) ^ 2) / (2 * y)) ^ 2 +
            0 * ((3 * x ^ 2 + 2 * (q : ℚ) * x - 64 * (q : ℚ) ^ 2) / (2 * y)) -
            -(-8 * (q : ℚ) + -(q : ℚ) + 8 * (q : ℚ)) - x - x =
          ((3 * x ^ 2 + 2 * (q : ℚ) * x - 64 * (q : ℚ) ^ 2) ^ 2 -
            4 * (2 * x + (q : ℚ)) * y ^ 2) / (4 * y ^ 2) := by
      field_simp [hy]; ring
    rw [hstep, heq_fac]
    congr 1; ring
  have hy₂_ne : y₂ ≠ 0 := x021Twist_duplication_y_ne_zero hq_prime hy heq_fac hx₂_formula h₂
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  have hnorm4 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    have : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm8 : ‖(8 : ℚ_[2])‖ = (8 : ℝ)⁻¹ := by
    have : (8 : ℚ_[2]) = (2 : ℚ_[2]) ^ 3 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm16 : ‖(16 : ℚ_[2])‖ = (16 : ℝ)⁻¹ := by
    have : (16 : ℚ_[2]) = (2 : ℚ_[2]) ^ 4 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm64 : ‖(64 : ℚ_[2])‖ = (64 : ℝ)⁻¹ := by
    have : (64 : ℚ_[2]) = (2 : ℚ_[2]) ^ 6 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm128 : ‖(128 : ℚ_[2])‖ = (128 : ℝ)⁻¹ := by
    have : (128 : ℚ_[2]) = (2 : ℚ_[2]) ^ 7 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm256 : ‖(256 : ℚ_[2])‖ = (256 : ℝ)⁻¹ := by
    have : (256 : ℚ_[2]) = (2 : ℚ_[2]) ^ 8 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm512 : ‖(512 : ℚ_[2])‖ = (512 : ℝ)⁻¹ := by
    have : (512 : ℚ_[2]) = (2 : ℚ_[2]) ^ 9 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm4352 : ‖(4352 : ℚ_[2])‖ = (256 : ℝ)⁻¹ := by
    have h17 : ‖(17 : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd (by decide)
    have : (4352 : ℚ_[2]) = (256 : ℚ_[2]) * (17 : ℚ_[2]) := by norm_num
    rw [this, norm_mul, hnorm256, h17, mul_one]
  have hq_odd : ¬ (2 ∣ q) := by omega
  have hnq : ‖(q : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hq_odd
  let xp : ℚ_[2] := (x : ℚ_[2])
  let yp : ℚ_[2] := (y : ℚ_[2])
  have hyp_ne : yp ≠ 0 := fun h0 ↦
    hy ((algebraMap ℚ ℚ_[2]).injective (by simpa [yp] using h0))
  have heq_p : yp ^ 2 = (xp + 8 * (q : ℚ_[2])) * (xp + (q : ℚ_[2])) * (xp - 8 * (q : ℚ_[2])) := by
    have hc := congrArg (algebraMap ℚ ℚ_[2]) heq_fac
    simpa [xp, yp] using hc
  have hns_p : ((x021AlgTwist q).toAffine.baseChange ℚ_[2]).Nonsingular xp yp := by
    have _ : NeZero q := ⟨hq_prime.ne_zero⟩
    have _ : ((x021AlgTwist q).baseChange ℚ_[2]).IsElliptic :=
      cubicTwoTorsionCurve_baseChange_isElliptic
        (x021Twist_h12 hq_pos) (x021Twist_h23 hq_pos) (x021Twist_h31 hq_pos)
    refine (((x021AlgTwist q).toAffine.baseChange ℚ_[2]).equation_iff_nonsingular).mp ?_
    rw [cubicTwoTorsionCurve_equation_iff]
    simpa using heq_p
  obtain ⟨hxp_gt16, hxp_ne_half⟩ := x021Twist_padic_two_norm_bounds hq4 hns_p
  have hx₂_cast :
      (x₂ : ℚ_[2]) =
        (xp ^ 4 + 128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
          4352 * (q : ℚ_[2]) ^ 4) / (4 * yp ^ 2) := by
    have hc := congrArg (algebraMap ℚ ℚ_[2]) hx₂_formula
    simpa [xp, yp] using hc
  have hgt_if_gt1 : 1 < ‖xp‖ → ‖(x₂ : ℚ_[2])‖ = 4 * ‖xp‖ := by
    intro hgt1
    have hxp2 : 1 < ‖xp‖ ^ 2 := by nlinarith
    have hxp4 : ‖xp‖ ^ 2 < ‖xp‖ ^ 4 := by nlinarith
    have hrest_lt :
        ‖128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
            4352 * (q : ℚ_[2]) ^ 4‖ < ‖xp ^ 4‖ := by
      have ht1 : ‖128 * (q : ℚ_[2]) ^ 2 * xp ^ 2‖ < ‖xp ^ 4‖ := by
        rw [norm_mul, norm_mul, hnorm128, norm_pow, hnq, norm_pow, norm_pow]; linarith
      have ht2 : ‖512 * (q : ℚ_[2]) ^ 3 * xp‖ < ‖xp ^ 4‖ := by
        rw [norm_mul, norm_mul, hnorm512, norm_pow, hnq, norm_pow]; nlinarith
      have ht3 : ‖4352 * (q : ℚ_[2]) ^ 4‖ < ‖xp ^ 4‖ := by
        rw [norm_mul, hnorm4352, norm_pow, hnq, norm_pow]; linarith
      exact (Padic.nonarchimedean _ _).trans_lt
        (max_lt ((Padic.nonarchimedean _ _).trans_lt (max_lt ht1 ht2)) ht3)
    have hnum_eq :
        ‖xp ^ 4 + 128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
            4352 * (q : ℚ_[2]) ^ 4‖ = ‖xp‖ ^ 4 := by
      have hrew :
          xp ^ 4 + 128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
              4352 * (q : ℚ_[2]) ^ 4 =
            xp ^ 4 + (128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
              4352 * (q : ℚ_[2]) ^ 4) := by ring
      rw [hrew, padic_norm_add_eq_left_of_lt hrest_lt, norm_pow]
    have hnf1 : ‖xp + 8 * (q : ℚ_[2])‖ = ‖xp‖ :=
      padic_norm_add_eq_left_of_lt (by rw [norm_mul, hnorm8, hnq]; linarith)
    have hnf2 : ‖xp + (q : ℚ_[2])‖ = ‖xp‖ :=
      padic_norm_add_eq_left_of_lt (by rw [hnq]; exact hgt1)
    have hnf3 : ‖xp - 8 * (q : ℚ_[2])‖ = ‖xp‖ := by
      rw [sub_eq_add_neg]
      exact padic_norm_add_eq_left_of_lt (by rw [norm_neg, norm_mul, hnorm8, hnq]; linarith)
    have hyp2_eq : ‖yp ^ 2‖ = ‖xp‖ ^ 3 := by
      rw [heq_p, norm_mul, norm_mul, hnf1, hnf2, hnf3]; ring
    rw [hx₂_cast, norm_div, hnum_eq, norm_mul, hnorm4, hyp2_eq]
    have hxp_ne0 : ‖xp‖ ≠ 0 := by linarith
    field_simp [hxp_ne0]
  have hden_pos : 0 < ‖4 * yp ^ 2‖ :=
    norm_pos_iff.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hyp_ne))
  have hgt1_if_ne_quarter : ‖xp‖ ≠ (4 : ℝ)⁻¹ → 1 < ‖(x₂ : ℚ_[2])‖ := by
    intro hne_q
    by_cases hgt1 : 1 < ‖xp‖
    · rw [hgt_if_gt1 hgt1]; linarith
    · have hx_le1 : ‖xp‖ ≤ 1 := not_lt.mp hgt1
      by_cases hlt1 : ‖xp‖ < 1
      · -- `‖xp‖ < 1`, `‖xp‖ ≠ 1/2`, `‖xp‖ ≠ 1/4`, `(16 : ℝ)⁻¹ < ‖xp‖` ⟹ `‖xp‖ = 1/8`:
        have hx_le_half : ‖xp‖ ≤ (2 : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hlt1)
        have hx_lt_half : ‖xp‖ < (2 : ℝ)⁻¹ := lt_of_le_of_ne hx_le_half hxp_ne_half
        have hx2_lt1 : ‖xp / 2‖ < 1 := by
          rw [norm_div, hnorm2]; exact (div_lt_one (by norm_num)).mpr hx_lt_half
        have hx2_le_half : ‖xp / 2‖ ≤ (2 : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hx2_lt1)
        have hx_le_q : ‖xp‖ ≤ (4 : ℝ)⁻¹ := by
          rw [norm_div, hnorm2] at hx2_le_half; norm_num at hx2_le_half; linarith
        have hx_lt_q : ‖xp‖ < (4 : ℝ)⁻¹ := lt_of_le_of_ne hx_le_q hne_q
        have hx4_lt1 : ‖xp / 4‖ < 1 := by
          rw [norm_div, hnorm4]; exact (div_lt_one (by norm_num)).mpr hx_lt_q
        have hx4_le_half : ‖xp / 4‖ ≤ (2 : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hx4_lt1)
        have hu_norm : ‖xp / 8‖ = 1 := by
          apply le_antisymm
          · rw [norm_div, hnorm8]; rw [norm_div, hnorm4] at hx4_le_half
            norm_num at hx4_le_half ⊢; linarith
          · by_contra hnot1
            have hu_lt : ‖xp / 8‖ < 1 := not_le.mp hnot1
            have hu_half : ‖xp / 8‖ ≤ (2 : ℝ)⁻¹ :=
              padic_norm_le_inv_p_of_lt_one (by simpa using hu_lt)
            rw [norm_div, hnorm8] at hu_half; norm_num at hu_half; linarith
        let u : ℤ_[2] := ⟨xp / 8, hu_norm.le⟩
        have hxp_u : xp = 8 * (u : ℚ_[2]) := by change xp = 8 * (xp / 8); ring
        have h17 : ‖(17 : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd (by decide)
        have hnum_256 :
            ‖xp ^ 4 + 128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
                4352 * (q : ℚ_[2]) ^ 4‖ = (256 : ℝ)⁻¹ := by
          have hfac :
              xp ^ 4 + 128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
                  4352 * (q : ℚ_[2]) ^ 4 =
                256 * (17 * (q : ℚ_[2]) ^ 4 +
                  16 * ((q : ℚ_[2]) ^ 3 * (u : ℚ_[2]) +
                    2 * (q : ℚ_[2]) ^ 2 * (u : ℚ_[2]) ^ 2 + (u : ℚ_[2]) ^ 4)) := by
            rw [hxp_u]; ring
          rw [hfac, norm_mul, hnorm256]
          have hinner_le1 :
              ‖(q : ℚ_[2]) ^ 3 * (u : ℚ_[2]) +
                  2 * (q : ℚ_[2]) ^ 2 * (u : ℚ_[2]) ^ 2 + (u : ℚ_[2]) ^ 4‖ ≤ 1 := by
            have ht1 : ‖(q : ℚ_[2]) ^ 3 * (u : ℚ_[2])‖ ≤ 1 := by
              rw [norm_mul, norm_pow, hnq, hu_norm]; norm_num
            have ht2 : ‖2 * (q : ℚ_[2]) ^ 2 * (u : ℚ_[2]) ^ 2‖ ≤ 1 := by
              rw [norm_mul, norm_mul, hnorm2, norm_pow, hnq, norm_pow, hu_norm]; norm_num
            have ht3 : ‖(u : ℚ_[2]) ^ 4‖ ≤ 1 := by rw [norm_pow, hu_norm]; norm_num
            exact (Padic.nonarchimedean _ _).trans
              (max_le ((Padic.nonarchimedean _ _).trans (max_le ht1 ht2)) ht3)
          have hlt_17 :
              ‖16 * ((q : ℚ_[2]) ^ 3 * (u : ℚ_[2]) +
                  2 * (q : ℚ_[2]) ^ 2 * (u : ℚ_[2]) ^ 2 + (u : ℚ_[2]) ^ 4)‖ <
                ‖17 * (q : ℚ_[2]) ^ 4‖ := by
            rw [norm_mul, hnorm16, norm_mul, h17, norm_pow, hnq]
            norm_num; linarith
          rw [padic_norm_add_eq_left_of_lt hlt_17, norm_mul, h17, norm_pow, hnq]; norm_num
        rcases padicInt_two_dichotomy u with ⟨_, hu0⟩ | ⟨_, hu1⟩
        · change ‖(u : ℚ_[2])‖ < 1 at hu0; linarith
        · obtain ⟨tu, htu⟩ := (PadicInt.norm_lt_one_iff_dvd (u - 1)).mp hu1
          have hut_q : (u : ℚ_[2]) = 1 + 2 * (tu : ℚ_[2]) :=
            congrArg Subtype.val (show u = 1 + 2 * tu by linear_combination htu)
          let kq : ℤ_[2] := ((q / 4 : ℕ) : ℤ_[2])
          have hq_t : (q : ℚ_[2]) = 4 * (kq : ℚ_[2]) + 1 := by
            have hq4_z : (q : ℤ_[2]) = 4 * kq + 1 := by
              dsimp [kq]
              have hnat : q = 4 * (q / 4) + 1 := by omega
              conv_lhs => rw [hnat]
              push_cast; ring
            exact congrArg Subtype.val hq4_z
          have hup_le : ‖(u : ℚ_[2]) + (q : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ := by
            have hrew : (u : ℚ_[2]) + (q : ℚ_[2]) =
                2 * ((tu : ℚ_[2]) + 2 * (kq : ℚ_[2]) + 1) := by
              rw [hut_q, hq_t]; ring
            rw [hrew, norm_mul, hnorm2]
            have hle1 : ‖(tu : ℚ_[2]) + 2 * (kq : ℚ_[2]) + 1‖ ≤ 1 := by
              have hle12 : ‖(tu : ℚ_[2]) + 2 * (kq : ℚ_[2])‖ ≤ 1 :=
                (Padic.nonarchimedean _ _).trans (max_le tu.2
                  (by rw [norm_mul, hnorm2]; linarith [show ‖(kq : ℚ_[2])‖ ≤ 1 from kq.2]))
              exact (Padic.nonarchimedean _ _).trans (max_le hle12 (by rw [norm_one]))
            linarith
          have hum_le : ‖(u : ℚ_[2]) - (q : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ := by
            have hrew : (u : ℚ_[2]) - (q : ℚ_[2]) =
                2 * ((tu : ℚ_[2]) - 2 * (kq : ℚ_[2])) := by
              rw [hut_q, hq_t]; ring
            rw [hrew, norm_mul, hnorm2]
            have hle1 : ‖(tu : ℚ_[2]) - 2 * (kq : ℚ_[2])‖ ≤ 1 := by
              rw [sub_eq_add_neg]
              exact (Padic.nonarchimedean _ _).trans (max_le tu.2
                (by rw [norm_neg, norm_mul, hnorm2]; linarith [show ‖(kq : ℚ_[2])‖ ≤ 1 from kq.2]))
            linarith
          have hn_8uq : ‖8 * (u : ℚ_[2]) + (q : ℚ_[2])‖ ≤ 1 := by
            refine (Padic.nonarchimedean _ _).trans (max_le ?_ (by rw [hnq]))
            rw [norm_mul, hnorm8, hu_norm]; norm_num
          have hden_le : ‖4 * yp ^ 2‖ ≤ (1024 : ℝ)⁻¹ := by
            have hy_rew : 4 * yp ^ 2 =
                256 * ((u : ℚ_[2]) + (q : ℚ_[2])) * ((u : ℚ_[2]) - (q : ℚ_[2])) *
                  (8 * (u : ℚ_[2]) + (q : ℚ_[2])) := by
              rw [heq_p, hxp_u]; ring
            rw [hy_rew, norm_mul, norm_mul, norm_mul, hnorm256]
            have hstep1 : (256 : ℝ)⁻¹ * ‖(u : ℚ_[2]) + (q : ℚ_[2])‖ ≤ (512 : ℝ)⁻¹ := by
              linarith
            have hstep2 :
                (256 : ℝ)⁻¹ * ‖(u : ℚ_[2]) + (q : ℚ_[2])‖ * ‖(u : ℚ_[2]) - (q : ℚ_[2])‖ ≤
                  (512 : ℝ)⁻¹ * (2 : ℝ)⁻¹ :=
              mul_le_mul hstep1 hum_le (norm_nonneg _) (by norm_num)
            have hstep3 :
                (256 : ℝ)⁻¹ * ‖(u : ℚ_[2]) + (q : ℚ_[2])‖ * ‖(u : ℚ_[2]) - (q : ℚ_[2])‖ *
                    ‖8 * (u : ℚ_[2]) + (q : ℚ_[2])‖ ≤
                  ((512 : ℝ)⁻¹ * (2 : ℝ)⁻¹) * 1 :=
              mul_le_mul hstep2 hn_8uq (norm_nonneg _) (by norm_num)
            linarith
          rw [hx₂_cast, norm_div, hnum_256, one_lt_div hden_pos]
          linarith
      · -- `‖xp‖ = 1`:
        have hx_eq1 : ‖xp‖ = 1 := le_antisymm hx_le1 (not_lt.mp hlt1)
        have hnum_1 :
            ‖xp ^ 4 + 128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
                4352 * (q : ℚ_[2]) ^ 4‖ = 1 := by
          have hrest_lt :
              ‖128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
                  4352 * (q : ℚ_[2]) ^ 4‖ < ‖xp ^ 4‖ := by
            have ht1 : ‖128 * (q : ℚ_[2]) ^ 2 * xp ^ 2‖ < 1 := by
              rw [norm_mul, norm_mul, hnorm128, norm_pow, hnq, norm_pow, hx_eq1]; norm_num
            have ht2 : ‖512 * (q : ℚ_[2]) ^ 3 * xp‖ < 1 := by
              rw [norm_mul, norm_mul, hnorm512, norm_pow, hnq, hx_eq1]; norm_num
            have ht3 : ‖4352 * (q : ℚ_[2]) ^ 4‖ < 1 := by
              rw [norm_mul, hnorm4352, norm_pow, hnq]; norm_num
            rw [norm_pow, hx_eq1, one_pow]
            exact (Padic.nonarchimedean _ _).trans_lt
              (max_lt ((Padic.nonarchimedean _ _).trans_lt (max_lt ht1 ht2)) ht3)
          have hrew :
              xp ^ 4 + 128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
                  4352 * (q : ℚ_[2]) ^ 4 =
                xp ^ 4 + (128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
                  4352 * (q : ℚ_[2]) ^ 4) := by ring
          rw [hrew, padic_norm_add_eq_left_of_lt hrest_lt, norm_pow, hx_eq1, one_pow]
        have hyp_le1 : ‖yp ^ 2‖ ≤ 1 := by
          rw [heq_p, norm_mul, norm_mul]
          have h1' : ‖xp + 8 * (q : ℚ_[2])‖ ≤ 1 :=
            (Padic.nonarchimedean _ _).trans (max_le hx_eq1.le
              (by rw [norm_mul, hnorm8, hnq]; norm_num))
          have h2' : ‖xp + (q : ℚ_[2])‖ ≤ 1 :=
            (Padic.nonarchimedean _ _).trans (max_le hx_eq1.le (by rw [hnq]))
          have h3' : ‖xp - 8 * (q : ℚ_[2])‖ ≤ 1 := by
            rw [sub_eq_add_neg]
            exact (Padic.nonarchimedean _ _).trans (max_le hx_eq1.le
              (by rw [norm_neg, norm_mul, hnorm8, hnq]; norm_num))
          have h12' : ‖xp + 8 * (q : ℚ_[2])‖ * ‖xp + (q : ℚ_[2])‖ ≤ 1 * 1 :=
            mul_le_mul h1' h2' (norm_nonneg _) zero_le_one
          have h123' :
              ‖xp + 8 * (q : ℚ_[2])‖ * ‖xp + (q : ℚ_[2])‖ * ‖xp - 8 * (q : ℚ_[2])‖ ≤ (1 * 1) * 1 :=
            mul_le_mul h12' h3' (norm_nonneg _) (by norm_num)
          linarith
        have hden_le : ‖4 * yp ^ 2‖ ≤ (4 : ℝ)⁻¹ := by rw [norm_mul, hnorm4]; linarith
        rw [hx₂_cast, norm_div, hnum_1, one_lt_div hden_pos]; linarith
  have heq_eighth_if_quarter : ‖xp‖ = (4 : ℝ)⁻¹ → ‖(x₂ : ℚ_[2])‖ = (8 : ℝ)⁻¹ := by
    intro hx_q
    have hu_norm : ‖xp / 4‖ = 1 := by rw [norm_div, hx_q, hnorm4]; norm_num
    let u : ℤ_[2] := ⟨xp / 4, hu_norm.le⟩
    have hxp_u : xp = 4 * (u : ℚ_[2]) := by change xp = 4 * (xp / 4); ring
    obtain ⟨su, hsu⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul u hu_norm
    obtain ⟨sq, hsq⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul (q : ℤ_[2]) hnq
    have hsu_q : (u : ℚ_[2]) ^ 2 = 1 + 8 * (su : ℚ_[2]) := congrArg Subtype.val hsu
    have hsq_q : (q : ℚ_[2]) ^ 2 = 1 + 8 * (sq : ℚ_[2]) := congrArg Subtype.val hsq
    let δ_inner : ℤ_[2] :=
      2 + 2 * su + 8 * su ^ 2 + 34 * sq + 136 * sq ^ 2 + (q : ℤ_[2]) ^ 3 * u +
        (q : ℤ_[2]) ^ 2 * u ^ 2
    have hnum_512 :
        ‖xp ^ 4 + 128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
            4352 * (q : ℚ_[2]) ^ 4‖ = (512 : ℝ)⁻¹ := by
      have hfac :
          xp ^ 4 + 128 * (q : ℚ_[2]) ^ 2 * xp ^ 2 + 512 * (q : ℚ_[2]) ^ 3 * xp +
              4352 * (q : ℚ_[2]) ^ 4 =
            512 * (1 + 4 * (δ_inner : ℚ_[2])) := by
        rw [hxp_u]
        change (4 * (u : ℚ_[2])) ^ 4 + 128 * (q : ℚ_[2]) ^ 2 * (4 * (u : ℚ_[2])) ^ 2 +
            512 * (q : ℚ_[2]) ^ 3 * (4 * (u : ℚ_[2])) + 4352 * (q : ℚ_[2]) ^ 4 =
          512 * (1 + 4 * (2 + 2 * (su : ℚ_[2]) + 8 * (su : ℚ_[2]) ^ 2 +
            34 * (sq : ℚ_[2]) + 136 * (sq : ℚ_[2]) ^ 2 +
            (q : ℚ_[2]) ^ 3 * (u : ℚ_[2]) + (q : ℚ_[2]) ^ 2 * (u : ℚ_[2]) ^ 2))
        linear_combination
          (256 * ((u : ℚ_[2]) ^ 2 + 1 + 8 * (su : ℚ_[2]))) * hsu_q +
            (4352 * ((q : ℚ_[2]) ^ 2 + 1 + 8 * (sq : ℚ_[2]))) * hsq_q
      have hn_14 : ‖1 + 4 * (δ_inner : ℚ_[2])‖ = 1 := by
        have hlt : ‖4 * (δ_inner : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
          rw [norm_mul, hnorm4, norm_one]; linarith [show ‖(δ_inner : ℚ_[2])‖ ≤ 1 from δ_inner.2]
        exact (padic_norm_add_eq_left_of_lt hlt).trans norm_one
      rw [hfac, norm_mul, hnorm512, hn_14, mul_one]
    have hden_64 : ‖4 * yp ^ 2‖ = (64 : ℝ)⁻¹ := by
      have hy_rew : 4 * yp ^ 2 =
          64 * (4 * (u : ℚ_[2]) + (q : ℚ_[2])) * ((u : ℚ_[2]) + 2 * (q : ℚ_[2])) *
            ((u : ℚ_[2]) - 2 * (q : ℚ_[2])) := by
        rw [heq_p, hxp_u]; ring
      have hn_a : ‖4 * (u : ℚ_[2]) + (q : ℚ_[2])‖ = 1 := by
        rw [add_comm]
        exact (padic_norm_add_eq_left_of_lt
          (by rw [norm_mul, hnorm4, hu_norm, hnq]; norm_num)).trans hnq
      have hn_b : ‖(u : ℚ_[2]) + 2 * (q : ℚ_[2])‖ = 1 :=
        (padic_norm_add_eq_left_of_lt
          (by rw [norm_mul, hnorm2, hnq, hu_norm]; norm_num)).trans hu_norm
      have hn_c : ‖(u : ℚ_[2]) - 2 * (q : ℚ_[2])‖ = 1 := by
        rw [sub_eq_add_neg]
        exact (padic_norm_add_eq_left_of_lt
          (by rw [norm_neg, norm_mul, hnorm2, hnq, hu_norm]; norm_num)).trans hu_norm
      rw [hy_rew, norm_mul, norm_mul, norm_mul, hnorm64, hn_a, hn_b, hn_c]
      norm_num
    rw [hx₂_cast, norm_div, hnum_512, hden_64]
    norm_num
  exact ⟨x₂, y₂, h₂, h2P, hy₂_ne, hgt_if_gt1, hgt1_if_ne_quarter, heq_eighth_if_quarter⟩

/-- Exact rational torsion cardinality `torsionCard (x021AlgTwist q) = 4` for every prime `q` with
`q % 4 = 1`. -/
theorem x021AlgTwist_torsionCard {q : ℕ} (hq_prime : q.Prime) (hq4 : q % 4 = 1) :
    torsionCard (x021AlgTwist q) = 4 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq_pos : 0 < q := hq_prime.pos
  let _ : NeZero q := ⟨hq_pos.ne'⟩
  have hnot_tors_of_y_ne : ∀ {x y : ℚ} (h : (x021AlgTwist q).toAffine.Nonsingular x y),
      y ≠ 0 → ¬ IsOfFinAddOrder (Point.some x y h) := by
    intro x y h hy hfin
    obtain ⟨x₁, y₁, h₁, h2P₁, hy₁_ne, _, hgt1_1, heq8_1⟩ :=
      x021Twist_duplication_two_adic_step hq_prime hq4 h hy
    obtain ⟨x₂, y₂, h₂, h2P₂, hy₂_ne, hgrow2, hgt1_2, _⟩ :=
      x021Twist_duplication_two_adic_step hq_prime hq4 h₁ hy₁_ne
    have hx₂_gt1 : 1 < ‖(x₂ : ℚ_[2])‖ := by
      by_cases hx_q : ‖(x : ℚ_[2])‖ = (4 : ℝ)⁻¹
      · have hx₁_8 : ‖(x₁ : ℚ_[2])‖ = (8 : ℝ)⁻¹ := heq8_1 hx_q
        exact hgt1_2 (by rw [hx₁_8]; norm_num)
      · have hx₁_gt1 : 1 < ‖(x₁ : ℚ_[2])‖ := hgt1_1 hx_q
        rw [hgrow2 hx₁_gt1]; linarith
    have h4P : (2 ^ 2 : ℕ) • Point.some x y h = Point.some x₂ y₂ h₂ := by
      change (2 * 2 : ℕ) • Point.some x y h = _
      rw [mul_nsmul', h2P₁, h2P₂]
    have hind : ∀ k : ℕ, ∃ (xk yk : ℚ) (hk : (x021AlgTwist q).toAffine.Nonsingular xk yk),
        (2 ^ (k + 2)) • Point.some x y h = Point.some xk yk hk ∧
        yk ≠ 0 ∧
        ‖(xk : ℚ_[2])‖ = (4 : ℝ) ^ k * ‖(x₂ : ℚ_[2])‖ := by
      intro k
      induction k with
      | zero =>
        exact ⟨x₂, y₂, h₂, by simpa using h4P, hy₂_ne, by simp⟩
      | succ k ih =>
        obtain ⟨xk, yk, hk, hpow_k, hyk_ne, hnorm_k⟩ := ih
        have hxk_gt1 : 1 < ‖(xk : ℚ_[2])‖ := by
          have h4k_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        obtain ⟨xk1, yk1, hk1, h2Pk, hyk1_ne, hgrow, _, _⟩ :=
          x021Twist_duplication_two_adic_step hq_prime hq4 hk hyk_ne
        refine ⟨xk1, yk1, hk1, ?_, hyk1_ne, ?_⟩
        · have hexp : k + 1 + 2 = (k + 2) + 1 := by omega
          rw [hexp, pow_succ', mul_nsmul', hpow_k, h2Pk]
        · rw [hgrow hxk_gt1, hnorm_k, pow_succ']; ring
    obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    let f_idx : Fin (m + 1) → Fin m := fun j ↦
      ⟨(2 ^ (j.1 + 2)) % m, Nat.mod_lt _ hm_pos⟩
    have hnot_inj : ¬ Function.Injective f_idx := by
      intro hinj
      have hle := Fintype.card_le_of_injective f_idx hinj
      simp at hle
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hij_mod, hij_ne⟩ := hnot_inj
    have hmod_eq : (2 ^ (i.1 + 2)) % m = (2 ^ (j.1 + 2)) % m := congrArg Fin.val hij_mod
    have hnsmul_mod : ∀ n : ℕ, (n % m) • Point.some x y h = n • Point.some x y h := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n m]
      rw [add_nsmul, mul_comm, mul_nsmul', hm_zero, nsmul_zero, zero_add]
    have hpt_eq :
        (2 ^ (i.1 + 2)) • Point.some x y h = (2 ^ (j.1 + 2)) • Point.some x y h := by
      rw [← hnsmul_mod (2 ^ (i.1 + 2)), ← hnsmul_mod (2 ^ (j.1 + 2)), hmod_eq]
    obtain ⟨xi, yi, hi, hpi, _, hni⟩ := hind i.1
    obtain ⟨xj, yj, hj, hpj, _, hnj⟩ := hind j.1
    rw [hpi, hpj] at hpt_eq
    have hxi_xj : xi = xj := by injection hpt_eq
    have hnorm_eq : (4 : ℝ) ^ i.1 * ‖(x₂ : ℚ_[2])‖ = (4 : ℝ) ^ j.1 * ‖(x₂ : ℚ_[2])‖ := by
      rw [← hni, ← hnj, hxi_xj]
    have hx₂_pos : 0 < ‖(x₂ : ℚ_[2])‖ := by linarith
    have hpow_eq : (4 : ℝ) ^ i.1 = (4 : ℝ) ^ j.1 := mul_right_cancel₀ hx₂_pos.ne' hnorm_eq
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have : (4 : ℝ) ^ i.1 < (4 : ℝ) ^ j.1 := pow_lt_pow_right₀ (by norm_num) hlt
      linarith
    · exact hij_ne (Fin.ext heq)
    · have : (4 : ℝ) ^ j.1 < (4 : ℝ) ^ i.1 := pow_lt_pow_right₀ (by norm_num) hgt
      linarith
  have heq_two_tors :
      ∀ Q : (x021AlgTwist q).toAffine.Point,
        IsOfFinAddOrder Q ↔ Q ∈ nsmulTorsionSubgroup (x021AlgTwist q).toAffine.Point 2 := by
    intro Q
    constructor
    · intro hfin
      rcases Q with _ | ⟨x, y, h⟩
      · exact (nsmulTorsionSubgroup _ 2).zero_mem
      · have hy0 : y = 0 := by
          by_contra hy_ne
          exact hnot_tors_of_y_ne h hy_ne hfin
        subst hy0
        change (2 : ℕ) • Point.some x 0 h = 0
        rw [two_nsmul, Point.add_self_of_Y_eq]
        unfold WeierstrassCurve.Affine.negY
        simp [x021AlgTwist, cubicTwoTorsionCurve]
    · intro h2Q
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, h2Q⟩
  let e_tors : {Q : (x021AlgTwist q).toAffine.Point // IsOfFinAddOrder Q} ≃
      nsmulTorsionSubgroup (x021AlgTwist q).toAffine.Point 2 :=
    { toFun := fun ⟨Q, hQ⟩ ↦ ⟨Q, (heq_two_tors Q).mp hQ⟩
      invFun := fun ⟨Q, hQ⟩ ↦ ⟨Q, (heq_two_tors Q).mpr hQ⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  unfold torsionCard
  rw [Nat.card_congr e_tors]
  exact card_rational_two_torsion_cubic
    (x021Twist_h12 hq_pos) (x021Twist_h23 hq_pos) (x021Twist_h31 hq_pos)

/-- **Exact Rational Torsion Cardinality (`#(x021TwistMin q)(ℚ)_tors = 4`) and Total Rational
Point Count (`#(x021TwistMin q)(ℚ) = 4`) for `q ≡ 5, 17, 41 (mod 84)` (`0 sorry`)**. -/
theorem x021TwistMin_torsionCard (q : ℕ) (hadm : IsX021AdmissiblePrime q) :
    torsionCard (x021TwistMin q) = 4 ∧
    Nat.card (x021TwistMin q).toAffine.Point = 4 := by
  obtain ⟨hq_prime, hq4, _, _⟩ := isX021AdmissiblePrime_iff_mod.mp hadm
  have htors : torsionCard (x021TwistMin q) = 4 := by
    rw [← x021CubicToMinChange_smul_algTwist q, torsionCard_variableChange]
    exact x021AlgTwist_torsionCard hq_prime hq4
  have hall_tors := (x021TwistMin_twoSelmer_shaTwo_rankZero q hadm).2.2.2.2.2.2.2.2
  let e_all : (x021TwistMin q).toAffine.Point ≃
      {Q : (x021TwistMin q).toAffine.Point // IsOfFinAddOrder Q} :=
    { toFun := fun Q ↦ ⟨Q, hall_tors Q⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨htors, ?_⟩
  rw [Nat.card_congr e_all]
  exact htors

/-- Whenever `W.baseChange ℚ_[p]` is `ℤ_[p]`-minimal, `localTamagawaNumber W p` equals
`(nonsingularReductionSubgroup ℤ_[p] (W.baseChange ℚ_[p])).index`. -/
theorem localTamagawaNumber_eq_index_of_isMinimal_padic
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    [WeierstrassCurve.IsMinimal ℤ_[p] (W.baseChange ℚ_[p])] :
    localTamagawaNumber W p =
      (nonsingularReductionSubgroup ℤ_[p] (W.baseChange ℚ_[p])).index := by
  unfold localTamagawaNumber
  let W_p : WeierstrassCurve ℚ_[p] := W.baseChange ℚ_[p]
  let C₁ : VariableChange ℚ_[p] := (W_p.exists_isMinimal ℤ_[p]).choose
  have hCK : C₁ • W_p = W_p.minimal ℤ_[p] := rfl
  have hWp_Δ : W_p.Δ ≠ 0 := by
    change (W.map (algebraMap ℚ ℚ_[p])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 ↦ W.Δ'.ne_zero ((algebraMap ℚ ℚ_[p]).injective (h0.trans (map_zero _).symm))
  exact nonsingularReductionSubgroup_index_eq_of_isMinimal ℤ_[p] hWp_Δ hCK

/-- Reusable odd-prime `p`-adic coefficient and residue-model reduction lemma for
`W_p = (x021AlgTwist q).baseChange ℚ_[p]` (`p ≠ 2`, `q` prime, `q ∉ {3, 7}`). -/
theorem x021AlgTwist_padic_coeffs_and_reduction (q p : ℕ) [hq : Fact q.Prime] [Fact p.Prime]
    (hq3 : q ≠ 3) (hq7 : q ≠ 7) (hp2 : p ≠ 2) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    let W_p : WeierstrassCurve ℚ_[p] := (x021AlgTwist q).baseChange ℚ_[p]
    letI : WeierstrassCurve.IsMinimal ℤ_[p] W_p :=
      x021AlgTwist_isMinimal_odd hq3 hq7 p hp2
    (W_p.a₁ = 0 ∧ W_p.a₂ = (q : ℚ_[p]) ∧ W_p.a₃ = 0 ∧
      W_p.a₄ = -64 * (q : ℚ_[p]) ^ 2 ∧ W_p.a₆ = -64 * (q : ℚ_[p]) ^ 3) ∧
    ((W_p.reduction ℤ_[p]).a₁ = 0 ∧
      (W_p.reduction ℤ_[p]).a₂ = IsLocalRing.residue ℤ_[p] (q : ℤ_[p]) ∧
      (W_p.reduction ℤ_[p]).a₃ = 0 ∧
      (W_p.reduction ℤ_[p]).a₄ = -64 * (IsLocalRing.residue ℤ_[p] (q : ℤ_[p])) ^ 2 ∧
      (W_p.reduction ℤ_[p]).a₆ = -64 * (IsLocalRing.residue ℤ_[p] (q : ℤ_[p])) ^ 3) := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let W_p : WeierstrassCurve ℚ_[p] := (x021AlgTwist q).baseChange ℚ_[p]
  let _ : WeierstrassCurve.IsMinimal ℤ_[p] W_p :=
    x021AlgTwist_isMinimal_odd hq3 hq7 p hp2
  have _ : WeierstrassCurve.IsIntegral ℤ_[p] W_p := inferInstance
  have hc : W_p.a₁ = 0 ∧ W_p.a₂ = (q : ℚ_[p]) ∧ W_p.a₃ = 0 ∧
      W_p.a₄ = -64 * (q : ℚ_[p]) ^ 2 ∧ W_p.a₆ = -64 * (q : ℚ_[p]) ^ 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [W_p, x021AlgTwist, cubicTwoTorsionCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map] <;> ring
  have h1 : (W_p.integralModel ℤ_[p]).a₁ = 0 :=
    Subtype.val_injective (by simpa [hc.1] using WeierstrassCurve.integralModel_a₁_eq ℤ_[p] W_p)
  have h2 : (W_p.integralModel ℤ_[p]).a₂ = (q : ℤ_[p]) :=
    Subtype.val_injective ((WeierstrassCurve.integralModel_a₂_eq ℤ_[p] W_p).trans hc.2.1)
  have h3 : (W_p.integralModel ℤ_[p]).a₃ = 0 :=
    Subtype.val_injective (by simpa [hc.2.2.1] using WeierstrassCurve.integralModel_a₃_eq ℤ_[p] W_p)
  have h4 : (W_p.integralModel ℤ_[p]).a₄ = -64 * (q : ℤ_[p]) ^ 2 :=
    Subtype.val_injective ((WeierstrassCurve.integralModel_a₄_eq ℤ_[p] W_p).trans hc.2.2.2.1)
  have h6 : (W_p.integralModel ℤ_[p]).a₆ = -64 * (q : ℤ_[p]) ^ 3 :=
    Subtype.val_injective ((WeierstrassCurve.integralModel_a₆_eq ℤ_[p] W_p).trans hc.2.2.2.2)
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
  · change IsLocalRing.residue ℤ_[p] (W_p.integralModel ℤ_[p]).a₁ = 0; rw [h1, map_zero]
  · change IsLocalRing.residue ℤ_[p] (W_p.integralModel ℤ_[p]).a₂ = _; rw [h2]
  · change IsLocalRing.residue ℤ_[p] (W_p.integralModel ℤ_[p]).a₃ = 0; rw [h3, map_zero]
  · change IsLocalRing.residue ℤ_[p] (W_p.integralModel ℤ_[p]).a₄ = _
    rw [h4, map_mul, map_neg, map_ofNat, map_pow]
  · change IsLocalRing.residue ℤ_[p] (W_p.integralModel ℤ_[p]).a₆ = _
    rw [h6, map_mul, map_neg, map_ofNat, map_pow]

/-- Sufficient `X`-partial criterion for membership in `nonsingularReductionSubgroup ℤ_[p] W_p` on
`W_p = (x021AlgTwist q).baseChange ℚ_[p]` (`p ≠ 2`). -/
theorem x021AlgTwist_mem_nonsingularReduction_of_residue_dx {q p : ℕ}
    [hq : Fact q.Prime] [Fact p.Prime] (hq3 : q ≠ 3) (hq7 : q ≠ 7) (hp2 : p ≠ 2) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    letI : WeierstrassCurve.IsMinimal ℤ_[p] ((x021AlgTwist q).baseChange ℚ_[p]) :=
      x021AlgTwist_isMinimal_odd hq3 hq7 p hp2
    ∀ {x y : ℚ_[p]} (h : ((x021AlgTwist q).baseChange ℚ_[p]).toAffine.Nonsingular x y)
      (hx_le : ‖x‖ ≤ 1),
      3 * (IsLocalRing.residue ℤ_[p] (⟨x, hx_le⟩ : ℤ_[p])) ^ 2 +
        2 * IsLocalRing.residue ℤ_[p] (q : ℤ_[p]) *
          IsLocalRing.residue ℤ_[p] (⟨x, hx_le⟩ : ℤ_[p]) -
        64 * (IsLocalRing.residue ℤ_[p] (q : ℤ_[p])) ^ 2 ≠ 0 →
      Point.some x y h ∈
        nonsingularReductionSubgroup ℤ_[p] ((x021AlgTwist q).baseChange ℚ_[p]) := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let W_p : WeierstrassCurve ℚ_[p] := (x021AlgTwist q).baseChange ℚ_[p]
  let _ : WeierstrassCurve.IsMinimal ℤ_[p] W_p :=
    x021AlgTwist_isMinimal_odd hq3 hq7 p hp2
  have _ : WeierstrassCurve.IsIntegral ℤ_[p] W_p := inferInstance
  obtain ⟨_, hbar⟩ := x021AlgTwist_padic_coeffs_and_reduction q p hq3 hq7 hp2
  intro x y h hx_le hdx_ne
  let x₀ : ℤ_[p] := ⟨x, hx_le⟩
  have hx_int : ∃ z₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z₀ = x := ⟨x₀, rfl⟩
  obtain ⟨y₀, hy₀⟩ := exists_integral_y_of_integral_x ℤ_[p] h.1 hx_int
  rw [mem_nonsingularReductionSubgroup_iff]
  right
  refine ⟨x₀, y₀, rfl, hy₀, ?_⟩
  have heq_R : (W_p.integralModel ℤ_[p]).toAffine.Equation x₀ y₀ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    simp only [map_add, map_mul, map_pow, hy₀,
      WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
      WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
      WeierstrassCurve.integralModel_a₆_eq]
    exact (W_p.toAffine.equation_iff x y).mp h.1
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨heq_R.map (IsLocalRing.residue ℤ_[p]), Or.inl ?_⟩
  change (W_p.reduction ℤ_[p]).a₁ * IsLocalRing.residue ℤ_[p] y₀ -
    (3 * (IsLocalRing.residue ℤ_[p] x₀) ^ 2 +
      2 * (W_p.reduction ℤ_[p]).a₂ * IsLocalRing.residue ℤ_[p] x₀ +
      (W_p.reduction ℤ_[p]).a₄) ≠ 0
  rw [hbar.1, hbar.2.1, hbar.2.2.2.1]
  intro h0
  apply hdx_ne
  linear_combination -h0

/-- Necessary criterion for a `2`-torsion point `(e₀, 0)` (`e₀ : ℤ_[p]`) to lie outside
`nonsingularReductionSubgroup ℤ_[p] W_p` (`p ≠ 2`). -/
theorem x021AlgTwist_torsion_not_mem_nonsingularReduction {q p : ℕ}
    [hq : Fact q.Prime] [Fact p.Prime] (hq3 : q ≠ 3) (hq7 : q ≠ 7) (hp2 : p ≠ 2) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    letI : WeierstrassCurve.IsMinimal ℤ_[p] ((x021AlgTwist q).baseChange ℚ_[p]) :=
      x021AlgTwist_isMinimal_odd hq3 hq7 p hp2
    ∀ (e₀ : ℤ_[p]) (h : ((x021AlgTwist q).baseChange ℚ_[p]).toAffine.Nonsingular (e₀ : ℚ_[p]) 0),
      3 * (IsLocalRing.residue ℤ_[p] e₀) ^ 2 +
        2 * IsLocalRing.residue ℤ_[p] (q : ℤ_[p]) * IsLocalRing.residue ℤ_[p] e₀ -
        64 * (IsLocalRing.residue ℤ_[p] (q : ℤ_[p])) ^ 2 = 0 →
      Point.some (e₀ : ℚ_[p]) 0 h ∉
        nonsingularReductionSubgroup ℤ_[p] ((x021AlgTwist q).baseChange ℚ_[p]) := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let W_p : WeierstrassCurve ℚ_[p] := (x021AlgTwist q).baseChange ℚ_[p]
  let _ : WeierstrassCurve.IsMinimal ℤ_[p] W_p :=
    x021AlgTwist_isMinimal_odd hq3 hq7 p hp2
  obtain ⟨_, hbar⟩ := x021AlgTwist_padic_coeffs_and_reduction q p hq3 hq7 hp2
  intro e₀ h hdx0 hmem
  rw [mem_nonsingularReductionSubgroup_iff] at hmem
  rcases hmem with hnot_int | ⟨x₀, y₀, hx₀, hy₀, hns_bar⟩
  · exact hnot_int ⟨e₀, rfl⟩
  · have hx₀_eq : x₀ = e₀ := Subtype.val_injective hx₀
    have hy₀_eq : y₀ = 0 := Subtype.val_injective hy₀
    rw [hx₀_eq, hy₀_eq, WeierstrassCurve.Affine.nonsingular_iff'] at hns_bar
    rcases hns_bar.2 with hdx | hdy
    · apply hdx
      change (W_p.reduction ℤ_[p]).a₁ * IsLocalRing.residue ℤ_[p] 0 -
        (3 * (IsLocalRing.residue ℤ_[p] e₀) ^ 2 +
          2 * (W_p.reduction ℤ_[p]).a₂ * IsLocalRing.residue ℤ_[p] e₀ +
          (W_p.reduction ℤ_[p]).a₄) = 0
      rw [hbar.1, hbar.2.1, hbar.2.2.2.1, map_zero]
      linear_combination -hdx0
    · apply hdy
      change 2 * IsLocalRing.residue ℤ_[p] 0 +
        (W_p.reduction ℤ_[p]).a₁ * IsLocalRing.residue ℤ_[p] e₀ +
        (W_p.reduction ℤ_[p]).a₃ = 0
      rw [hbar.1, hbar.2.2.1, map_zero]; ring

/-- Exact `3`-adic local Tamagawa number `c_3(x021AlgTwist q) = 2` when `q` is prime, `q % 3 = 2`,
`q ≠ 7` (nonsplit multiplicative `I_4` reduction at `3`). -/
theorem x021AlgTwist_localTamagawaNumber_three {q : ℕ} [hq : Fact q.Prime]
    (hq3_mod : q % 3 = 2) (hq7 : q ≠ 7) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    localTamagawaNumber (x021AlgTwist q) 3 = 2 := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq3 : q ≠ 3 := by omega
  let W₃ : WeierstrassCurve ℚ_[3] := (x021AlgTwist q).baseChange ℚ_[3]
  let _ : WeierstrassCurve.IsMinimal ℤ_[3] W₃ :=
    x021AlgTwist_isMinimal_odd hq3 hq7 3 (by decide)
  have _ : W₃.IsElliptic :=
    cubicTwoTorsionCurve_baseChange_isElliptic
      (x021Twist_h12 hq.1.pos) (x021Twist_h23 hq.1.pos) (x021Twist_h31 hq.1.pos)
  rw [localTamagawaNumber_eq_index_of_isMinimal_padic (x021AlgTwist q) 3]
  unfold AddSubgroup.index
  let H₃ := nonsingularReductionSubgroup ℤ_[3] W₃
  obtain ⟨hc, _⟩ := x021AlgTwist_padic_coeffs_and_reduction q 3 hq3 hq7 (by decide)
  have hnorm3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p (p := 3)
  have hnorm9 : ‖(9 : ℚ_[3])‖ = (9 : ℝ)⁻¹ := by
    have : (9 : ℚ_[3]) = (3 : ℚ_[3]) ^ 2 := by norm_num
    rw [this, norm_pow, hnorm3]; norm_num
  have hn7 : ‖(7 : ℚ_[3])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd (by decide)
  have hnq : ‖(q : ℚ_[3])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd (by omega)
  have hchar3 : (3 : IsLocalRing.ResidueField ℤ_[3]) = 0 := by
    change IsLocalRing.residue ℤ_[3] 3 = 0
    rw [padicInt_residue_eq_zero_iff_norm_lt_one]
    change ‖(3 : ℚ_[3])‖ < 1; rw [hnorm3]; norm_num
  have hmem_of_add_ge1 : ∀ {x y : ℚ_[3]} (h : W₃.toAffine.Nonsingular x y),
      1 ≤ ‖x + (q : ℚ_[3])‖ → Point.some x y h ∈ H₃ := by
    intro x y h hadd_ge1
    by_cases hx_gt1 : 1 < ‖x‖
    · exact mem_nonsingularReductionSubgroup_of_one_lt_norm h hx_gt1
    · have hx_le1 : ‖x‖ ≤ 1 := not_lt.mp hx_gt1
      refine x021AlgTwist_mem_nonsingularReduction_of_residue_dx hq3 hq7 (by decide) h hx_le1 ?_
      set x₀ : ℤ_[3] := ⟨x, hx_le1⟩
      set x_bar := IsLocalRing.residue ℤ_[3] x₀
      set q_bar := IsLocalRing.residue ℤ_[3] (q : ℤ_[3])
      have hrew :
          3 * x_bar ^ 2 + 2 * q_bar * x_bar - 64 * q_bar ^ 2 = -(q_bar * (x_bar + q_bar)) := by
        calc 3 * x_bar ^ 2 + 2 * q_bar * x_bar - 64 * q_bar ^ 2
            = 3 * (x_bar ^ 2 + q_bar * x_bar - 21 * q_bar ^ 2) - q_bar * (x_bar + q_bar) := by
              ring
          _ = -(q_bar * (x_bar + q_bar)) := by rw [hchar3, zero_mul, zero_sub]
      rw [hrew, neg_ne_zero]
      have hq_bar_ne : q_bar ≠ 0 := by
        intro h0
        have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one (q : ℤ_[3])).mp h0
        change ‖(q : ℚ_[3])‖ < 1 at hlt; linarith
      have hadd_ne : x_bar + q_bar ≠ 0 := by
        intro h0
        have hres0 : IsLocalRing.residue ℤ_[3] (x₀ + (q : ℤ_[3])) = 0 := by
          rw [map_add]; exact h0
        have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one (x₀ + (q : ℤ_[3]))).mp hres0
        change ‖x + (q : ℚ_[3])‖ < 1 at hlt; linarith
      exact mul_ne_zero hq_bar_ne hadd_ne
  have hT₂_ns : W₃.toAffine.Nonsingular ((-(q : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) 0 := by
    refine (W₃.toAffine.equation_iff_nonsingular).mp ?_
    rw [cubicTwoTorsionCurve_equation_iff]
    change (0 : ℚ_[3]) ^ 2 =
      (-(q : ℚ_[3]) - algebraMap ℚ ℚ_[3] (-8 * (q : ℚ))) *
      (-(q : ℚ_[3]) - algebraMap ℚ ℚ_[3] (-(q : ℚ))) *
      (-(q : ℚ_[3]) - algebraMap ℚ ℚ_[3] (8 * (q : ℚ)))
    simp
  let T₂ : W₃.toAffine.Point := Point.some ((-(q : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) 0 hT₂_ns
  have hT₂_not_mem : T₂ ∉ H₃ := by
    refine x021AlgTwist_torsion_not_mem_nonsingularReduction hq3 hq7 (by decide)
      (-(q : ℤ_[3])) hT₂_ns ?_
    rw [map_neg]
    set q_bar := IsLocalRing.residue ℤ_[3] (q : ℤ_[3])
    calc 3 * (-q_bar) ^ 2 + 2 * q_bar * (-q_bar) - 64 * q_bar ^ 2
        = 3 * (-21 * q_bar ^ 2) := by ring
      _ = 0 := by rw [hchar3, zero_mul]
  have hcoset_cover : ∀ P : W₃.toAffine.Point, P ∈ H₃ ∨ P - T₂ ∈ H₃ := by
    intro P
    by_cases hP : P ∈ H₃
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exact (hP H₃.zero_mem).elim
      · have hadd_lt1 : ‖x + (q : ℚ_[3])‖ < 1 := not_le.mp fun hge ↦ hP (hmem_of_add_ge1 h hge)
        have hadd_le3 : ‖x + (q : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hadd_lt1)
        have hadd_ne3 : ‖x + (q : ℚ_[3])‖ ≠ (3 : ℝ)⁻¹ :=
          x021Twist_padic_three_norm_add_q_ne_third hq3_mod h
        have hadd_lt3 : ‖x + (q : ℚ_[3])‖ < (3 : ℝ)⁻¹ := lt_of_le_of_ne hadd_le3 hadd_ne3
        have hdiv3_lt1 : ‖(x + (q : ℚ_[3])) / 3‖ < 1 := by
          rw [norm_div, hnorm3]; exact (div_lt_one (by norm_num)).mpr hadd_lt3
        have hdiv3_le : ‖(x + (q : ℚ_[3])) / 3‖ ≤ (3 : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hdiv3_lt1)
        have hadd_le9 : ‖x + (q : ℚ_[3])‖ ≤ (9 : ℝ)⁻¹ := by
          rw [norm_div, hnorm3] at hdiv3_le; norm_num at hdiv3_le; linarith
        by_cases hx_eq : x = ((-(q : ℤ_[3]) : ℤ_[3]) : ℚ_[3])
        · have hy0 : y = 0 := by
            have heq :=
              (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
            have hx_eq' : x = -(q : ℚ_[3]) := hx_eq
            rw [hx_eq'] at heq
            exact sq_eq_zero_iff.mp (by rw [heq]; simp)
          have hP_eq : Point.some x y h = T₂ := by subst hx_eq; subst hy0; rfl
          rw [hP_eq, sub_self]; exact H₃.zero_mem
        · have hnegY_T₂ : W₃.toAffine.negY ((-(q : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) 0 = 0 := by
            unfold WeierstrassCurve.Affine.negY
            change -(0 : ℚ_[3]) - W₃.a₁ * _ - W₃.a₃ = 0
            rw [hc.1, hc.2.2.1]; ring
          rw [sub_eq_add_neg]
          change Point.some x y h + (-Point.some _ 0 hT₂_ns) ∈ H₃
          rw [Point.neg_some, Point.add_of_X_ne hx_eq]
          set e₂ : ℚ_[3] := ((-(q : ℤ_[3]) : ℤ_[3]) : ℚ_[3])
          have he₂_val : e₂ = -(q : ℚ_[3]) := rfl
          set L_val := W₃.toAffine.slope x e₂ y (W₃.toAffine.negY e₂ 0)
          have hL_eq : L_val = y / (x - e₂) := by
            change W₃.toAffine.slope x e₂ y (W₃.toAffine.negY e₂ 0) = y / (x - e₂)
            rw [hnegY_T₂, WeierstrassCurve.Affine.slope_of_X_ne hx_eq, sub_zero]
          have hx_add_ne : x + (q : ℚ_[3]) ≠ 0 := by
            intro h0; exact hx_eq (by change x = -(q : ℚ_[3]); linear_combination h0)
          have haddX_add_eq :
              W₃.toAffine.addX x e₂ L_val + (q : ℚ_[3]) =
                -(63 : ℚ_[3]) * (q : ℚ_[3]) ^ 2 / (x + (q : ℚ_[3])) := by
            have heq :=
              (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
            simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
            unfold WeierstrassCurve.Affine.addX
            change L_val ^ 2 + W₃.a₁ * L_val - W₃.a₂ - x - e₂ + (q : ℚ_[3]) = _
            rw [hc.1, hc.2.1, hL_eq, he₂_val]
            have hsub : x - -(q : ℚ_[3]) = x + (q : ℚ_[3]) := by ring
            rw [hsub]
            have hstep :
                (y / (x + (q : ℚ_[3]))) ^ 2 + 0 * (y / (x + (q : ℚ_[3]))) -
                    (q : ℚ_[3]) - x - -(q : ℚ_[3]) + (q : ℚ_[3]) =
                  (y ^ 2 - (x - (q : ℚ_[3])) * (x + (q : ℚ_[3])) ^ 2) /
                    (x + (q : ℚ_[3])) ^ 2 := by
              field_simp [hx_add_ne]; ring
            rw [hstep, heq]
            have hnum :
                (x - -8 * (q : ℚ_[3])) * (x - -(q : ℚ_[3])) * (x - 8 * (q : ℚ_[3])) -
                    (x - (q : ℚ_[3])) * (x + (q : ℚ_[3])) ^ 2 =
                  (-(63 : ℚ_[3]) * (q : ℚ_[3]) ^ 2) * (x + (q : ℚ_[3])) := by ring
            rw [hnum]
            field_simp [hx_add_ne]
          apply hmem_of_add_ge1
          have hn63 : ‖(63 : ℚ_[3])‖ = (9 : ℝ)⁻¹ := by
            have : (63 : ℚ_[3]) = (9 : ℚ_[3]) * (7 : ℚ_[3]) := by norm_num
            rw [this, norm_mul, hnorm9, hn7, mul_one]
          rw [haddX_add_eq, norm_div, norm_mul, norm_neg, hn63, norm_pow, hnq,
            one_pow, mul_one, one_le_div (norm_pos_iff.mpr hx_add_ne)]
          exact hadd_le9
  let f_bool : Bool → (W₃.toAffine.Point ⧸ H₃) :=
    fun b ↦ if b then QuotientAddGroup.mk T₂ else 0
  have hf_bij : Function.Bijective f_bool := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h12
      cases b₁ <;> cases b₂
      · rfl
      · exact (hT₂_not_mem ((QuotientAddGroup.eq_zero_iff T₂).mp h12.symm)).elim
      · exact (hT₂_not_mem ((QuotientAddGroup.eq_zero_iff T₂).mp h12)).elim
      · rfl
    · intro c
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      rcases hcoset_cover P with hP0 | hPT
      · exact ⟨false, ((QuotientAddGroup.eq_zero_iff P).mpr hP0).symm⟩
      · refine ⟨true, ?_⟩
        dsimp [f_bool]; symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
        exact hPT
  rw [← Nat.card_congr (Equiv.ofBijective f_bool hf_bij)]
  simp

/-- Exact `7`-adic local Tamagawa number `c_7(x021AlgTwist q) = 2` when `q` is prime, `q ∉ {3, 7}`
(Kodaira `I_2` reduction at `7`). -/
theorem x021AlgTwist_localTamagawaNumber_seven {q : ℕ} [hq : Fact q.Prime]
    (hq3 : q ≠ 3) (hq7 : q ≠ 7) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    localTamagawaNumber (x021AlgTwist q) 7 = 2 := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let W₇ : WeierstrassCurve ℚ_[7] := (x021AlgTwist q).baseChange ℚ_[7]
  let _ : WeierstrassCurve.IsMinimal ℤ_[7] W₇ :=
    x021AlgTwist_isMinimal_odd hq3 hq7 7 (by decide)
  have _ : W₇.IsElliptic :=
    cubicTwoTorsionCurve_baseChange_isElliptic
      (x021Twist_h12 hq.1.pos) (x021Twist_h23 hq.1.pos) (x021Twist_h31 hq.1.pos)
  rw [localTamagawaNumber_eq_index_of_isMinimal_padic (x021AlgTwist q) 7]
  unfold AddSubgroup.index
  let H₇ := nonsingularReductionSubgroup ℤ_[7] W₇
  obtain ⟨hc, hbar⟩ := x021AlgTwist_padic_coeffs_and_reduction q 7 hq3 hq7 (by decide)
  have hnorm7 : ‖(7 : ℚ_[7])‖ = (7 : ℝ)⁻¹ := Padic.norm_p (p := 7)
  have hn2 : ‖(2 : ℚ_[7])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd (by decide)
  have hn16 : ‖(16 : ℚ_[7])‖ = 1 := by
    have : (16 : ℚ_[7]) = (2 : ℚ_[7]) ^ 4 := by norm_num
    rw [this, norm_pow, hn2]; norm_num
  have h7_nd_q : ¬ (7 ∣ q) := fun hd ↦
    hq7 ((hq.1.eq_one_or_self_of_dvd 7 hd).resolve_left (by decide)).symm
  have hnq : ‖(q : ℚ_[7])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h7_nd_q
  have hchar7 : (7 : IsLocalRing.ResidueField ℤ_[7]) = 0 := by
    change IsLocalRing.residue ℤ_[7] 7 = 0
    rw [padicInt_residue_eq_zero_iff_norm_lt_one]
    change ‖(7 : ℚ_[7])‖ < 1; rw [hnorm7]; norm_num
  have h2_res_ne : (2 : IsLocalRing.ResidueField ℤ_[7]) ≠ 0 := by
    intro h0
    change IsLocalRing.residue ℤ_[7] (2 : ℤ_[7]) = 0 at h0
    have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one (2 : ℤ_[7])).mp h0
    change ‖(2 : ℚ_[7])‖ < 1 at hlt; linarith
  have hmem_of_add8_ge1 : ∀ {x y : ℚ_[7]} (h : W₇.toAffine.Nonsingular x y),
      1 ≤ ‖x + 8 * (q : ℚ_[7])‖ → Point.some x y h ∈ H₇ := by
    intro x y h hadd_ge1
    by_cases hx_gt1 : 1 < ‖x‖
    · exact mem_nonsingularReductionSubgroup_of_one_lt_norm h hx_gt1
    · have hx_le1 : ‖x‖ ≤ 1 := not_lt.mp hx_gt1
      have _ : WeierstrassCurve.IsIntegral ℤ_[7] W₇ := inferInstance
      let x₀ : ℤ_[7] := ⟨x, hx_le1⟩
      obtain ⟨y₀, hy₀⟩ := exists_integral_y_of_integral_x ℤ_[7] h.1 ⟨x₀, rfl⟩
      rw [mem_nonsingularReductionSubgroup_iff]
      right
      refine ⟨x₀, y₀, rfl, hy₀, ?_⟩
      have heq_R : (W₇.integralModel ℤ_[7]).toAffine.Equation x₀ y₀ := by
        rw [WeierstrassCurve.Affine.equation_iff]
        apply IsFractionRing.injective ℤ_[7] ℚ_[7]
        simp only [map_add, map_mul, map_pow, hy₀,
          WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
          WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
          WeierstrassCurve.integralModel_a₆_eq]
        exact (W₇.toAffine.equation_iff x y).mp h.1
      have heq_red := heq_R.map (IsLocalRing.residue ℤ_[7])
      rw [WeierstrassCurve.Affine.nonsingular_iff']
      refine ⟨heq_red, ?_⟩
      set x_bar := IsLocalRing.residue ℤ_[7] x₀
      set y_bar := IsLocalRing.residue ℤ_[7] y₀
      set q_bar := IsLocalRing.residue ℤ_[7] (q : ℤ_[7])
      by_cases hy_bar : y_bar ≠ 0
      · right
        change 2 * y_bar + (W₇.reduction ℤ_[7]).a₁ * x_bar + (W₇.reduction ℤ_[7]).a₃ ≠ 0
        rw [hbar.1, hbar.2.2.1, zero_mul, add_zero, add_zero]
        exact mul_ne_zero h2_res_ne hy_bar
      · left
        push Not at hy_bar
        have hx8_ne : x_bar + q_bar ≠ 0 := by
          intro h0
          have hres0 : IsLocalRing.residue ℤ_[7] (x₀ + 8 * (q : ℤ_[7])) = 0 := by
            rw [map_add, map_mul, map_ofNat]
            have h8 : (8 : IsLocalRing.ResidueField ℤ_[7]) = 7 + 1 := by ring
            rw [h8, hchar7, zero_add, one_mul]; exact h0
          have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one (x₀ + 8 * (q : ℤ_[7]))).mp hres0
          change ‖x + 8 * (q : ℚ_[7])‖ < 1 at hlt; linarith
        have hq_bar_ne : q_bar ≠ 0 := by
          intro h0
          have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one (q : ℤ_[7])).mp h0
          change ‖(q : ℚ_[7])‖ < 1 at hlt; linarith
        have heq_poly : (x_bar + q_bar) ^ 2 * (x_bar - q_bar) = 0 := by
          have hr := (WeierstrassCurve.Affine.equation_iff _ _).mp heq_red
          change y_bar ^ 2 + (W₇.reduction ℤ_[7]).a₁ * x_bar * y_bar +
              (W₇.reduction ℤ_[7]).a₃ * y_bar =
            x_bar ^ 3 + (W₇.reduction ℤ_[7]).a₂ * x_bar ^ 2 +
              (W₇.reduction ℤ_[7]).a₄ * x_bar + (W₇.reduction ℤ_[7]).a₆ at hr
          rw [hy_bar, hbar.1, hbar.2.1, hbar.2.2.1, hbar.2.2.2.1, hbar.2.2.2.2] at hr
          have h64 : (-64 : IsLocalRing.ResidueField ℤ_[7]) = 7 * (-9) - 1 := by ring
          rw [h64, hchar7] at hr
          linear_combination -hr
        have hxq_eq : x_bar = q_bar :=
          sub_eq_zero.mp ((mul_eq_zero.mp heq_poly).resolve_left (pow_ne_zero 2 hx8_ne))
        change (W₇.reduction ℤ_[7]).a₁ * y_bar -
          (3 * x_bar ^ 2 + 2 * (W₇.reduction ℤ_[7]).a₂ * x_bar + (W₇.reduction ℤ_[7]).a₄) ≠ 0
        rw [hbar.1, hbar.2.1, hbar.2.2.2.1, hxq_eq]
        have hrew :
            (0 : IsLocalRing.ResidueField ℤ_[7]) * y_bar -
              (3 * q_bar ^ 2 + 2 * q_bar * q_bar + -64 * q_bar ^ 2) =
            -(2 * (2 * q_bar ^ 2)) + 7 * (9 * q_bar ^ 2) := by ring
        rw [hrew, hchar7, zero_mul, add_zero, neg_ne_zero]
        exact mul_ne_zero h2_res_ne (mul_ne_zero h2_res_ne (pow_ne_zero 2 hq_bar_ne))
  have hT₁_ns : W₇.toAffine.Nonsingular ((-8 * (q : ℤ_[7]) : ℤ_[7]) : ℚ_[7]) 0 := by
    refine (W₇.toAffine.equation_iff_nonsingular).mp ?_
    rw [cubicTwoTorsionCurve_equation_iff]
    change (0 : ℚ_[7]) ^ 2 =
      (-8 * (q : ℚ_[7]) - algebraMap ℚ ℚ_[7] (-8 * (q : ℚ))) *
      (-8 * (q : ℚ_[7]) - algebraMap ℚ ℚ_[7] (-(q : ℚ))) *
      (-8 * (q : ℚ_[7]) - algebraMap ℚ ℚ_[7] (8 * (q : ℚ)))
    simp
  let T₁ : W₇.toAffine.Point := Point.some ((-8 * (q : ℤ_[7]) : ℤ_[7]) : ℚ_[7]) 0 hT₁_ns
  have hT₁_not_mem : T₁ ∉ H₇ := by
    refine x021AlgTwist_torsion_not_mem_nonsingularReduction hq3 hq7 (by decide)
      (-8 * (q : ℤ_[7])) hT₁_ns ?_
    rw [map_mul, map_neg, map_ofNat]
    set q_bar := IsLocalRing.residue ℤ_[7] (q : ℤ_[7])
    calc 3 * (-8 * q_bar) ^ 2 + 2 * q_bar * (-8 * q_bar) - 64 * q_bar ^ 2
        = 7 * (16 * q_bar ^ 2) := by ring
      _ = 0 := by rw [hchar7, zero_mul]
  have hcoset_cover : ∀ P : W₇.toAffine.Point, P ∈ H₇ ∨ P - T₁ ∈ H₇ := by
    intro P
    by_cases hP : P ∈ H₇
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exact (hP H₇.zero_mem).elim
      · have hadd_lt1 : ‖x + 8 * (q : ℚ_[7])‖ < 1 :=
          not_le.mp fun hge ↦ hP (hmem_of_add8_ge1 h hge)
        have hadd_le7 : ‖x + 8 * (q : ℚ_[7])‖ ≤ (7 : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hadd_lt1)
        by_cases hx_eq : x = ((-8 * (q : ℤ_[7]) : ℤ_[7]) : ℚ_[7])
        · have hy0 : y = 0 := by
            have heq :=
              (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
            have hx_eq' : x = -8 * (q : ℚ_[7]) := hx_eq
            rw [hx_eq'] at heq
            exact sq_eq_zero_iff.mp (by rw [heq]; simp)
          have hP_eq : Point.some x y h = T₁ := by subst hx_eq; subst hy0; rfl
          rw [hP_eq, sub_self]; exact H₇.zero_mem
        · have hnegY_T₁ : W₇.toAffine.negY ((-8 * (q : ℤ_[7]) : ℤ_[7]) : ℚ_[7]) 0 = 0 := by
            unfold WeierstrassCurve.Affine.negY
            change -(0 : ℚ_[7]) - W₇.a₁ * _ - W₇.a₃ = 0
            rw [hc.1, hc.2.2.1]; ring
          rw [sub_eq_add_neg]
          change Point.some x y h + (-Point.some _ 0 hT₁_ns) ∈ H₇
          rw [Point.neg_some, Point.add_of_X_ne hx_eq]
          set e₁ : ℚ_[7] := ((-8 * (q : ℤ_[7]) : ℤ_[7]) : ℚ_[7])
          have he₁_val : e₁ = -8 * (q : ℚ_[7]) := rfl
          set L_val := W₇.toAffine.slope x e₁ y (W₇.toAffine.negY e₁ 0)
          have hL_eq : L_val = y / (x - e₁) := by
            change W₇.toAffine.slope x e₁ y (W₇.toAffine.negY e₁ 0) = y / (x - e₁)
            rw [hnegY_T₁, WeierstrassCurve.Affine.slope_of_X_ne hx_eq, sub_zero]
          have hx_add8_ne : x + 8 * (q : ℚ_[7]) ≠ 0 := by
            intro h0; exact hx_eq (by change x = -8 * (q : ℚ_[7]); linear_combination h0)
          have haddX_add8_eq :
              W₇.toAffine.addX x e₁ L_val + 8 * (q : ℚ_[7]) =
                (112 : ℚ_[7]) * (q : ℚ_[7]) ^ 2 / (x + 8 * (q : ℚ_[7])) := by
            have heq :=
              (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
            simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
            unfold WeierstrassCurve.Affine.addX
            change L_val ^ 2 + W₇.a₁ * L_val - W₇.a₂ - x - e₁ + 8 * (q : ℚ_[7]) = _
            rw [hc.1, hc.2.1, hL_eq, he₁_val]
            have hsub : x - -8 * (q : ℚ_[7]) = x + 8 * (q : ℚ_[7]) := by ring
            rw [hsub]
            have hstep :
                (y / (x + 8 * (q : ℚ_[7]))) ^ 2 + 0 * (y / (x + 8 * (q : ℚ_[7]))) -
                    (q : ℚ_[7]) - x - -8 * (q : ℚ_[7]) + 8 * (q : ℚ_[7]) =
                  (y ^ 2 - (x - 15 * (q : ℚ_[7])) * (x + 8 * (q : ℚ_[7])) ^ 2) /
                    (x + 8 * (q : ℚ_[7])) ^ 2 := by
              field_simp [hx_add8_ne]; ring
            rw [hstep, heq]
            have hnum :
                (x - -8 * (q : ℚ_[7])) * (x - -(q : ℚ_[7])) * (x - 8 * (q : ℚ_[7])) -
                    (x - 15 * (q : ℚ_[7])) * (x + 8 * (q : ℚ_[7])) ^ 2 =
                  ((112 : ℚ_[7]) * (q : ℚ_[7]) ^ 2) * (x + 8 * (q : ℚ_[7])) := by ring
            rw [hnum]
            field_simp [hx_add8_ne]
          apply hmem_of_add8_ge1
          have hn112 : ‖(112 : ℚ_[7])‖ = (7 : ℝ)⁻¹ := by
            have : (112 : ℚ_[7]) = (7 : ℚ_[7]) * (16 : ℚ_[7]) := by norm_num
            rw [this, norm_mul, hnorm7, hn16, mul_one]
          rw [haddX_add8_eq, norm_div, norm_mul, hn112, norm_pow, hnq,
            one_pow, mul_one, one_le_div (norm_pos_iff.mpr hx_add8_ne)]
          exact hadd_le7
  let f_bool : Bool → (W₇.toAffine.Point ⧸ H₇) :=
    fun b ↦ if b then QuotientAddGroup.mk T₁ else 0
  have hf_bij : Function.Bijective f_bool := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h12
      cases b₁ <;> cases b₂
      · rfl
      · exact (hT₁_not_mem ((QuotientAddGroup.eq_zero_iff T₁).mp h12.symm)).elim
      · exact (hT₁_not_mem ((QuotientAddGroup.eq_zero_iff T₁).mp h12)).elim
      · rfl
    · intro c
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      rcases hcoset_cover P with hP0 | hPT
      · exact ⟨false, ((QuotientAddGroup.eq_zero_iff P).mpr hP0).symm⟩
      · refine ⟨true, ?_⟩
        dsimp [f_bool]; symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
        exact hPT
  rw [← Nat.card_congr (Equiv.ofBijective f_bool hf_bij)]
  simp

/-- Exact `q`-adic local Tamagawa number `c_q(x021AlgTwist q) = 4` when `q` is prime,
`q ∉ {2, 3, 7}` (Kodaira `I_0^*` split reduction at `q`). -/
theorem x021AlgTwist_localTamagawaNumber_self {q : ℕ} [hq : Fact q.Prime]
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq7 : q ≠ 7) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    localTamagawaNumber (x021AlgTwist q) q = 4 := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let W_q : WeierstrassCurve ℚ_[q] := (x021AlgTwist q).baseChange ℚ_[q]
  let _ : WeierstrassCurve.IsMinimal ℤ_[q] W_q :=
    x021AlgTwist_isMinimal_odd hq3 hq7 q hq2
  have _ : W_q.IsElliptic :=
    cubicTwoTorsionCurve_baseChange_isElliptic
      (x021Twist_h12 hq.1.pos) (x021Twist_h23 hq.1.pos) (x021Twist_h31 hq.1.pos)
  rw [localTamagawaNumber_eq_index_of_isMinimal_padic (x021AlgTwist q) q]
  unfold AddSubgroup.index
  let H_q := nonsingularReductionSubgroup ℤ_[q] W_q
  obtain ⟨hc, _⟩ := x021AlgTwist_padic_coeffs_and_reduction q q hq3 hq7 hq2
  have hnorm_q : ‖(q : ℚ_[q])‖ = (q : ℝ)⁻¹ := Padic.norm_p (p := q)
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.1.pos
  have hq_gt1_r : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq.1.one_lt
  have h2_nd : ¬ (q ∣ 2) := fun hd ↦
    hq2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two q hd).resolve_left hq.1.ne_one)
  have h3_nd : ¬ (q ∣ 3) := fun hd ↦
    hq3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three q hd).resolve_left hq.1.ne_one)
  have h7_nd : ¬ (q ∣ 7) := fun hd ↦
    hq7 ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) q hd).resolve_left hq.1.ne_one)
  have hn2 : ‖(2 : ℚ_[q])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h2_nd
  have hn3 : ‖(3 : ℚ_[q])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h3_nd
  have hn7 : ‖(7 : ℚ_[q])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h7_nd
  have hn8 : ‖(8 : ℚ_[q])‖ = 1 := by
    have : (8 : ℚ_[q]) = (2 : ℚ_[q]) ^ 3 := by norm_num
    rw [this, norm_pow, hn2]; norm_num
  have hchar_q : IsLocalRing.residue ℤ_[q] (q : ℤ_[q]) = 0 := by
    rw [padicInt_residue_eq_zero_iff_norm_lt_one]
    change ‖(q : ℚ_[q])‖ < 1; rw [hnorm_q]
    exact inv_lt_one_of_one_lt₀ hq_gt1_r
  have h3_res_ne : (3 : IsLocalRing.ResidueField ℤ_[q]) ≠ 0 := by
    intro h0
    change IsLocalRing.residue ℤ_[q] (3 : ℤ_[q]) = 0 at h0
    have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one (3 : ℤ_[q])).mp h0
    change ‖(3 : ℚ_[q])‖ < 1 at hlt; linarith
  have hmem_of_ge1 : ∀ {x y : ℚ_[q]} (h : W_q.toAffine.Nonsingular x y),
      1 ≤ ‖x‖ → Point.some x y h ∈ H_q := by
    intro x y h hx_ge1
    rcases lt_or_eq_of_le hx_ge1 with hx_gt1 | hx_eq1
    · exact mem_nonsingularReductionSubgroup_of_one_lt_norm h hx_gt1
    · refine x021AlgTwist_mem_nonsingularReduction_of_residue_dx hq3 hq7 hq2 h hx_eq1.symm.le ?_
      rw [hchar_q]
      set x_bar := IsLocalRing.residue ℤ_[q] (⟨x, hx_eq1.symm.le⟩ : ℤ_[q])
      have hrew : 3 * x_bar ^ 2 + 2 * 0 * x_bar - 64 * 0 ^ 2 = 3 * x_bar ^ 2 := by ring
      rw [hrew]
      have hx_ne : x_bar ≠ 0 := by
        intro h0
        have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one ⟨x, hx_eq1.symm.le⟩).mp h0
        change ‖x‖ < 1 at hlt; linarith
      exact mul_ne_zero h3_res_ne (pow_ne_zero 2 hx_ne)
  let h12 := x021Twist_h12 hq.1.pos
  let h23 := x021Twist_h23 hq.1.pos
  let h31 := x021Twist_h31 hq.1.pos
  let T₁ : W_q.toAffine.Point := cubicTorsionPt₁ h12 h23 h31
  let T₂ : W_q.toAffine.Point := cubicTorsionPt₂ h12 h23 h31
  let T₃ : W_q.toAffine.Point := cubicTorsionPt₃ h12 h23 h31
  have hT_not_mem : ∀ (e₀ : ℤ_[q]) (he_res : IsLocalRing.residue ℤ_[q] e₀ = 0)
      (h : W_q.toAffine.Nonsingular (e₀ : ℚ_[q]) 0),
      Point.some (e₀ : ℚ_[q]) 0 h ∉ H_q := by
    intro e₀ he_res h
    refine x021AlgTwist_torsion_not_mem_nonsingularReduction hq3 hq7 hq2 e₀ h ?_
    rw [he_res, hchar_q]; ring
  have hT₁_not : T₁ ∉ H_q := by
    have hcoe : ((-8 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) = algebraMap ℚ ℚ_[q] (-8 * (q : ℚ)) := by
      change -8 * (q : ℚ_[q]) = _; simp
    have hns' : W_q.toAffine.Nonsingular ((-8 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) 0 := by
      rw [hcoe]
      exact (W_q.toAffine.equation_iff_nonsingular).mp
        ((cubicTwoTorsionCurve_equation_iff _ _ _ _ _).mpr (by ring))
    have hpt_eq : T₁ = Point.some ((-8 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) 0 hns' := by
      dsimp [T₁, cubicTorsionPt₁]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hcoe.symm, rfl⟩
    rw [hpt_eq]
    exact hT_not_mem (-8 * (q : ℤ_[q])) (by rw [map_mul, hchar_q, mul_zero]) hns'
  have hT₂_not : T₂ ∉ H_q := by
    have hcoe : ((-(q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) = algebraMap ℚ ℚ_[q] (-(q : ℚ)) := by
      change -(q : ℚ_[q]) = _; simp
    have hns' : W_q.toAffine.Nonsingular ((-(q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) 0 := by
      rw [hcoe]
      exact (W_q.toAffine.equation_iff_nonsingular).mp
        ((cubicTwoTorsionCurve_equation_iff _ _ _ _ _).mpr (by ring))
    have hpt_eq : T₂ = Point.some ((-(q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) 0 hns' := by
      dsimp [T₂, cubicTorsionPt₂]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hcoe.symm, rfl⟩
    rw [hpt_eq]
    exact hT_not_mem (-(q : ℤ_[q])) (by rw [map_neg, hchar_q, neg_zero]) hns'
  have hT₃_not : T₃ ∉ H_q := by
    have hcoe : ((8 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) = algebraMap ℚ ℚ_[q] (8 * (q : ℚ)) := by
      change 8 * (q : ℚ_[q]) = _; simp
    have hns' : W_q.toAffine.Nonsingular ((8 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) 0 := by
      rw [hcoe]
      exact (W_q.toAffine.equation_iff_nonsingular).mp
        ((cubicTwoTorsionCurve_equation_iff _ _ _ _ _).mpr (by ring))
    have hpt_eq : T₃ = Point.some ((8 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) 0 hns' := by
      dsimp [T₃, cubicTorsionPt₃]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hcoe.symm, rfl⟩
    rw [hpt_eq]
    exact hT_not_mem (8 * (q : ℤ_[q])) (by rw [map_mul, hchar_q, mul_zero]) hns'
  have h2T₁ : (2 : ℕ) • T₁ = 0 := two_nsmul_cubicTorsion_zero _
  have h2T₂ : (2 : ℕ) • T₂ = 0 := two_nsmul_cubicTorsion_zero _
  have h2T₃ : (2 : ℕ) • T₃ = 0 := two_nsmul_cubicTorsion_zero _
  have hsum12 : T₂ + T₁ = T₃ := cubicTorsionPt₂_add_cubicTorsionPt₁ h12 h23 h31
  have hnegT₁ : -T₁ = T₁ := by
    apply add_left_cancel (a := T₁); rw [add_neg_cancel, ← two_nsmul, h2T₁]
  have hnegT₂ : -T₂ = T₂ := by
    apply add_left_cancel (a := T₂); rw [add_neg_cancel, ← two_nsmul, h2T₂]
  have hnegT₃ : -T₃ = T₃ := by
    apply add_left_cancel (a := T₃); rw [add_neg_cancel, ← two_nsmul, h2T₃]
  have hcoset_cover : ∀ P : W_q.toAffine.Point,
      P ∈ H_q ∨ P - T₁ ∈ H_q ∨ P - T₂ ∈ H_q ∨ P - T₃ ∈ H_q := by
    intro P
    by_cases hP : P ∈ H_q
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exact (hP H_q.zero_mem).elim
      · have hx_lt1 : ‖x‖ < 1 := not_le.mp fun hge ↦ hP (hmem_of_ge1 h hge)
        have hx_le_qinv : ‖x‖ ≤ (q : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hx_lt1)
        have hq_ne0 : (q : ℚ_[q]) ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero] at hnorm_q; exact (inv_ne_zero hq_pos_r.ne') hnorm_q.symm
        have ht_le1 : ‖x / (q : ℚ_[q])‖ ≤ 1 := by
          rw [norm_div, hnorm_q]
          exact (div_le_one (inv_pos.mpr hq_pos_r)).mpr hx_le_qinv
        let t₀ : ℤ_[q] := ⟨x / (q : ℚ_[q]), ht_le1⟩
        let t : ℚ_[q] := (t₀ : ℚ_[q])
        have hx_qt : x = (q : ℚ_[q]) * t := by dsimp [t, t₀]; field_simp [hq_ne0]
        have heq :=
          (cubicTwoTorsionCurve_equation_iff (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ)) x y).mp h.1
        simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
        by_cases hx1 : x = -8 * (q : ℚ_[q])
        · left
          have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [heq, hx1]; ring)
          have hP_eq : Point.some x y h = T₁ := by
            dsimp [T₁, cubicTorsionPt₁]
            exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨by rw [hx1]; simp, hy0⟩
          rw [hP_eq, sub_self]; exact H_q.zero_mem
        · by_cases hx2 : x = -(q : ℚ_[q])
          · right; left
            have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [heq, hx2]; ring)
            have hP_eq : Point.some x y h = T₂ := by
              dsimp [T₂, cubicTorsionPt₂]
              exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨by rw [hx2]; simp, hy0⟩
            rw [hP_eq, sub_self]; exact H_q.zero_mem
          · by_cases hx3 : x = 8 * (q : ℚ_[q])
            · right; right
              have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [heq, hx3]; ring)
              have hP_eq : Point.some x y h = T₃ := by
                dsimp [T₃, cubicTorsionPt₃]
                exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨by rw [hx3]; simp, hy0⟩
              rw [hP_eq, sub_self]; exact H_q.zero_mem
            · have hy_ne : y ≠ 0 := by
                intro hy0; rw [hy0, zero_pow two_ne_zero] at heq
                exact mul_ne_zero
                  (mul_ne_zero (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hx2))
                  (sub_ne_zero.mpr hx3) heq.symm
              have hy_qt : y ^ 2 = (q : ℚ_[q]) ^ 3 * ((t + 8) * (t + 1) * (t - 8)) := by
                rw [hx_qt] at heq; linear_combination heq
              have hprod_lt1 : ‖(t + 8) * (t + 1) * (t - 8)‖ < 1 := by
                have ht1_le1' : ‖t + 8‖ ≤ 1 :=
                  (Padic.nonarchimedean _ _).trans (max_le ht_le1 (by rw [hn8]))
                have ht2_le1' : ‖t + 1‖ ≤ 1 :=
                  (Padic.nonarchimedean _ _).trans (max_le ht_le1 (by rw [norm_one]))
                have ht3_le1' : ‖t - 8‖ ≤ 1 := by
                  rw [sub_eq_add_neg]
                  exact (Padic.nonarchimedean _ _).trans (max_le ht_le1 (by rw [norm_neg, hn8]))
                have hprod_le1 : ‖(t + 8) * (t + 1) * (t - 8)‖ ≤ 1 := by
                  rw [norm_mul, norm_mul]
                  have h12' : ‖t + 8‖ * ‖t + 1‖ ≤ 1 := by nlinarith [norm_nonneg (t + 1)]
                  nlinarith [norm_nonneg (t - 8)]
                rcases lt_or_eq_of_le hprod_le1 with hlt | heq1
                · exact hlt
                · exfalso
                  obtain ⟨m, hm⟩ :=
                    hasEvenPadicNorm_of_norm_eq_sq hy_ne (norm_pow y 2).symm
                  rw [hy_qt, norm_mul, norm_pow, hnorm_q, heq1, mul_one] at hm
                  have hq3_zpow : ((q : ℝ)⁻¹) ^ 3 = (q : ℝ) ^ (-3 : ℤ) := by
                    rw [← zpow_neg_one, ← zpow_natCast, ← zpow_mul]; norm_num
                  rw [hq3_zpow] at hm
                  have hexp : (-3 : ℤ) = 2 * m :=
                    (zpow_right_inj₀ hq_pos_r hq_gt1_r.ne').mp hm
                  omega
              have ht1_le1 : ‖t + 8‖ ≤ 1 :=
                (Padic.nonarchimedean _ _).trans (max_le ht_le1 (by rw [hn8]))
              have ht2_le1 : ‖t + 1‖ ≤ 1 :=
                (Padic.nonarchimedean _ _).trans (max_le ht_le1 (by rw [norm_one]))
              have ht3_le1 : ‖t - 8‖ ≤ 1 := by
                rw [sub_eq_add_neg]
                exact (Padic.nonarchimedean _ _).trans (max_le ht_le1 (by rw [norm_neg, hn8]))
              have hone_lt1 : ‖t + 8‖ < 1 ∨ ‖t + 1‖ < 1 ∨ ‖t - 8‖ < 1 := by
                by_contra hnone
                push Not at hnone
                have h1 : ‖t + 8‖ = 1 := le_antisymm ht1_le1 hnone.1
                have h2 : ‖t + 1‖ = 1 := le_antisymm ht2_le1 hnone.2.1
                have h3 : ‖t - 8‖ = 1 := le_antisymm ht3_le1 hnone.2.2
                rw [norm_mul, norm_mul, h1, h2, h3] at hprod_lt1
                norm_num at hprod_lt1
              rcases hone_lt1 with ht1_lt | ht2_lt | ht3_lt
              · left
                rw [sub_eq_add_neg, hnegT₁]
                dsimp [T₁, cubicTorsionPt₁]
                have hx1' : x ≠ algebraMap ℚ ℚ_[q] (-8 * (q : ℚ)) := by simpa using hx1
                rw [Point.add_of_X_ne hx1']
                set e₁ : ℚ_[q] := algebraMap ℚ ℚ_[q] (-8 * (q : ℚ))
                have he₁_val : e₁ = -8 * (q : ℚ_[q]) := by dsimp [e₁]; simp
                set L₁ := W_q.toAffine.slope x e₁ y 0
                have hL₁ : L₁ = y / (x - e₁) := by
                  dsimp [L₁]; rw [WeierstrassCurve.Affine.slope_of_X_ne hx1', sub_zero]
                have hx1_sub_ne : x + 8 * (q : ℚ_[q]) ≠ 0 := by
                  intro h0; exact hx1 (by linear_combination h0)
                have haddX₁ :
                    W_q.toAffine.addX x e₁ L₁ =
                      (-8 * (q : ℚ_[q]) * (x - 6 * (q : ℚ_[q]))) / (x + 8 * (q : ℚ_[q])) := by
                  unfold WeierstrassCurve.Affine.addX
                  change L₁ ^ 2 + W_q.a₁ * L₁ - W_q.a₂ - x - e₁ = _
                  rw [hc.1, hc.2.1, hL₁, he₁_val]
                  have hsub_eq : x - -8 * (q : ℚ_[q]) = x + 8 * (q : ℚ_[q]) := by ring
                  rw [hsub_eq]
                  have hstep :
                      (y / (x + 8 * (q : ℚ_[q]))) ^ 2 + 0 * (y / (x + 8 * (q : ℚ_[q]))) -
                          (q : ℚ_[q]) - x - -8 * (q : ℚ_[q]) =
                        (y ^ 2 - (x - 7 * (q : ℚ_[q])) * (x + 8 * (q : ℚ_[q])) ^ 2) /
                          (x + 8 * (q : ℚ_[q])) ^ 2 := by
                    field_simp [hx1_sub_ne]; ring
                  rw [hstep, heq]
                  have hnum :
                      (x - -8 * (q : ℚ_[q])) * (x - -(q : ℚ_[q])) * (x - 8 * (q : ℚ_[q])) -
                          (x - 7 * (q : ℚ_[q])) * (x + 8 * (q : ℚ_[q])) ^ 2 =
                        (-8 * (q : ℚ_[q]) * (x - 6 * (q : ℚ_[q]))) * (x + 8 * (q : ℚ_[q])) := by
                    ring
                  rw [hnum]; field_simp [hx1_sub_ne]
                apply hmem_of_ge1
                have ht8_ne : t + 8 ≠ 0 := fun h0 ↦
                  hx1_sub_ne (by rw [hx_qt]; linear_combination (q : ℚ_[q]) * h0)
                have hsimpl :
                    (-8 * (q : ℚ_[q]) * (x - 6 * (q : ℚ_[q]))) / (x + 8 * (q : ℚ_[q])) =
                      -(8 : ℚ_[q]) * (q : ℚ_[q]) * (t - 6) / (t + 8) := by
                  rw [hx_qt]; field_simp [hq_ne0, ht8_ne]
                rw [haddX₁, hsimpl]
                have hn_t6 : ‖t - (6 : ℚ_[q])‖ = 1 := by
                  have h14 : ‖(14 : ℚ_[q])‖ = 1 := by
                    have : (14 : ℚ_[q]) = 2 * 7 := by norm_num
                    rw [this, norm_mul, hn2, hn7, mul_one]
                  have hrew : t - (6 : ℚ_[q]) = -(14 : ℚ_[q]) + (t + 8) := by ring
                  rw [hrew]
                  exact (padic_norm_add_eq_left_of_lt
                    (by rw [norm_neg, h14]; exact ht1_lt)).trans (by rw [norm_neg, h14])
                have ht1_le_q : ‖t + 8‖ ≤ (q : ℝ)⁻¹ :=
                  padic_norm_le_inv_p_of_lt_one ht1_lt
                rw [norm_div, norm_mul, norm_mul, norm_neg, hn8, hnorm_q, hn_t6,
                  one_mul, mul_one, one_le_div (norm_pos_iff.mpr ht8_ne)]
                exact ht1_le_q
              · right; left
                rw [sub_eq_add_neg, hnegT₂]
                dsimp [T₂, cubicTorsionPt₂]
                have hx2' : x ≠ algebraMap ℚ ℚ_[q] (-(q : ℚ)) := by simpa using hx2
                rw [Point.add_of_X_ne hx2']
                set e₂ : ℚ_[q] := algebraMap ℚ ℚ_[q] (-(q : ℚ))
                have he₂_val : e₂ = -(q : ℚ_[q]) := by dsimp [e₂]; simp
                set L₂ := W_q.toAffine.slope x e₂ y 0
                have hL₂ : L₂ = y / (x - e₂) := by
                  dsimp [L₂]; rw [WeierstrassCurve.Affine.slope_of_X_ne hx2', sub_zero]
                have hx2_sub_ne : x + (q : ℚ_[q]) ≠ 0 := by
                  intro h0; exact hx2 (by linear_combination h0)
                have haddX₂ :
                    W_q.toAffine.addX x e₂ L₂ =
                      -(q : ℚ_[q]) * (x + 64 * (q : ℚ_[q])) / (x + (q : ℚ_[q])) := by
                  unfold WeierstrassCurve.Affine.addX
                  change L₂ ^ 2 + W_q.a₁ * L₂ - W_q.a₂ - x - e₂ = _
                  rw [hc.1, hc.2.1, hL₂, he₂_val]
                  have hsub_eq : x - -(q : ℚ_[q]) = x + (q : ℚ_[q]) := by ring
                  rw [hsub_eq]
                  have hstep :
                      (y / (x + (q : ℚ_[q]))) ^ 2 + 0 * (y / (x + (q : ℚ_[q]))) -
                          (q : ℚ_[q]) - x - -(q : ℚ_[q]) =
                        (y ^ 2 - x * (x + (q : ℚ_[q])) ^ 2) / (x + (q : ℚ_[q])) ^ 2 := by
                    field_simp [hx2_sub_ne]; ring
                  rw [hstep, heq]
                  have hnum :
                      (x - -8 * (q : ℚ_[q])) * (x - -(q : ℚ_[q])) * (x - 8 * (q : ℚ_[q])) -
                          x * (x + (q : ℚ_[q])) ^ 2 =
                        (-(q : ℚ_[q]) * (x + 64 * (q : ℚ_[q]))) * (x + (q : ℚ_[q])) := by ring
                  rw [hnum]; field_simp [hx2_sub_ne]
                apply hmem_of_ge1
                have ht1_ne : t + 1 ≠ 0 := fun h0 ↦
                  hx2_sub_ne (by rw [hx_qt]; linear_combination (q : ℚ_[q]) * h0)
                have hsimpl :
                    -(q : ℚ_[q]) * (x + 64 * (q : ℚ_[q])) / (x + (q : ℚ_[q])) =
                      -(q : ℚ_[q]) * (t + 64) / (t + 1) := by
                  rw [hx_qt]; field_simp [hq_ne0, ht1_ne]
                rw [haddX₂, hsimpl]
                have hn_t64 : ‖t + (64 : ℚ_[q])‖ = 1 := by
                  have h63 : ‖(63 : ℚ_[q])‖ = 1 := by
                    have : (63 : ℚ_[q]) = (3 : ℚ_[q]) ^ 2 * 7 := by norm_num
                    rw [this, norm_mul, norm_pow, hn3, hn7]; norm_num
                  have hrew : t + (64 : ℚ_[q]) = (63 : ℚ_[q]) + (t + 1) := by ring
                  rw [hrew]
                  exact (padic_norm_add_eq_left_of_lt (by rw [h63]; exact ht2_lt)).trans h63
                have ht2_le_q : ‖t + 1‖ ≤ (q : ℝ)⁻¹ :=
                  padic_norm_le_inv_p_of_lt_one ht2_lt
                rw [norm_div, norm_mul, norm_neg, hnorm_q, hn_t64, mul_one,
                  one_le_div (norm_pos_iff.mpr ht1_ne)]
                exact ht2_le_q
              · right; right
                rw [sub_eq_add_neg, hnegT₃]
                dsimp [T₃, cubicTorsionPt₃]
                have hx3' : x ≠ algebraMap ℚ ℚ_[q] (8 * (q : ℚ)) := by simpa using hx3
                rw [Point.add_of_X_ne hx3']
                set e₃ : ℚ_[q] := algebraMap ℚ ℚ_[q] (8 * (q : ℚ))
                have he₃_val : e₃ = 8 * (q : ℚ_[q]) := by dsimp [e₃]; simp
                set L₃ := W_q.toAffine.slope x e₃ y 0
                have hL₃ : L₃ = y / (x - e₃) := by
                  dsimp [L₃]; rw [WeierstrassCurve.Affine.slope_of_X_ne hx3', sub_zero]
                have hx3_sub_ne : x - 8 * (q : ℚ_[q]) ≠ 0 := sub_ne_zero.mpr hx3
                have haddX₃ :
                    W_q.toAffine.addX x e₃ L₃ =
                      (8 : ℚ_[q]) * (q : ℚ_[q]) * (x + 10 * (q : ℚ_[q])) / (x - 8 * (q : ℚ_[q])) := by
                  unfold WeierstrassCurve.Affine.addX
                  change L₃ ^ 2 + W_q.a₁ * L₃ - W_q.a₂ - x - e₃ = _
                  rw [hc.1, hc.2.1, hL₃, he₃_val]
                  have hstep :
                      (y / (x - 8 * (q : ℚ_[q]))) ^ 2 + 0 * (y / (x - 8 * (q : ℚ_[q]))) -
                          (q : ℚ_[q]) - x - 8 * (q : ℚ_[q]) =
                        (y ^ 2 - (x + 9 * (q : ℚ_[q])) * (x - 8 * (q : ℚ_[q])) ^ 2) /
                          (x - 8 * (q : ℚ_[q])) ^ 2 := by
                    field_simp [hx3_sub_ne]; ring
                  rw [hstep, heq]
                  have hnum :
                      (x - -8 * (q : ℚ_[q])) * (x - -(q : ℚ_[q])) * (x - 8 * (q : ℚ_[q])) -
                          (x + 9 * (q : ℚ_[q])) * (x - 8 * (q : ℚ_[q])) ^ 2 =
                        ((8 : ℚ_[q]) * (q : ℚ_[q]) * (x + 10 * (q : ℚ_[q]))) *
                          (x - 8 * (q : ℚ_[q])) := by ring
                  rw [hnum]; field_simp [hx3_sub_ne]
                apply hmem_of_ge1
                have ht8_ne : t - 8 ≠ 0 := fun h0 ↦
                  hx3_sub_ne (by rw [hx_qt]; linear_combination (q : ℚ_[q]) * h0)
                have hsimpl :
                    (8 : ℚ_[q]) * (q : ℚ_[q]) * (x + 10 * (q : ℚ_[q])) / (x - 8 * (q : ℚ_[q])) =
                      (8 : ℚ_[q]) * (q : ℚ_[q]) * (t + 10) / (t - 8) := by
                  rw [hx_qt]; field_simp [hq_ne0, ht8_ne]
                rw [haddX₃, hsimpl]
                have hn_t10 : ‖t + (10 : ℚ_[q])‖ = 1 := by
                  have h18 : ‖(18 : ℚ_[q])‖ = 1 := by
                    have : (18 : ℚ_[q]) = 2 * (3 : ℚ_[q]) ^ 2 := by norm_num
                    rw [this, norm_mul, hn2, norm_pow, hn3]; norm_num
                  have hrew : t + (10 : ℚ_[q]) = (18 : ℚ_[q]) + (t - 8) := by ring
                  rw [hrew]
                  exact (padic_norm_add_eq_left_of_lt (by rw [h18]; exact ht3_lt)).trans h18
                have ht3_le_q : ‖t - 8‖ ≤ (q : ℝ)⁻¹ :=
                  padic_norm_le_inv_p_of_lt_one ht3_lt
                rw [norm_div, norm_mul, norm_mul, hn8, hnorm_q, hn_t10,
                  one_mul, mul_one, one_le_div (norm_pos_iff.mpr ht8_ne)]
                exact ht3_le_q
  let f4 : Fin 4 → (W_q.toAffine.Point ⧸ H_q) := fun i ↦
    if i.1 = 0 then 0
    else if i.1 = 1 then QuotientAddGroup.mk T₁
    else if i.1 = 2 then QuotientAddGroup.mk T₂
    else QuotientAddGroup.mk T₃
  have hdiff12 : T₁ - T₂ ∉ H_q := by
    have : T₁ - T₂ = T₃ := by rw [sub_eq_add_neg, hnegT₂, add_comm, hsum12]
    rwa [this]
  have hdiff13 : T₁ - T₃ ∉ H_q := by
    have : T₁ - T₃ = T₂ := by
      rw [sub_eq_add_neg, hnegT₃, ← hsum12, add_comm T₂ T₁, ← add_assoc, ← two_nsmul, h2T₁,
        zero_add]
    rwa [this]
  have hdiff23 : T₂ - T₃ ∉ H_q := by
    have : T₂ - T₃ = T₁ := by
      rw [sub_eq_add_neg, hnegT₃, ← hsum12, ← add_assoc, ← two_nsmul, h2T₂, zero_add]
    rwa [this]
  have hf4_bij : Function.Bijective f4 := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f4] at hij
      · rfl
      · exact (hT₁_not ((QuotientAddGroup.eq_zero_iff T₁).mp hij.symm)).elim
      · exact (hT₂_not ((QuotientAddGroup.eq_zero_iff T₂).mp hij.symm)).elim
      · exact (hT₃_not ((QuotientAddGroup.eq_zero_iff T₃).mp hij.symm)).elim
      · exact (hT₁_not ((QuotientAddGroup.eq_zero_iff T₁).mp hij)).elim
      · rfl
      · rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff12 hij).elim
      · rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff13 hij).elim
      · exact (hT₂_not ((QuotientAddGroup.eq_zero_iff T₂).mp hij)).elim
      · symm at hij
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff12 hij).elim
      · rfl
      · rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff23 hij).elim
      · exact (hT₃_not ((QuotientAddGroup.eq_zero_iff T₃).mp hij)).elim
      · symm at hij
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff13 hij).elim
      · symm at hij
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff23 hij).elim
      · rfl
    · intro c
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      rcases hcoset_cover P with h0 | h1 | h2 | h3
      · exact ⟨0, ((QuotientAddGroup.eq_zero_iff P).mpr h0).symm⟩
      · refine ⟨1, ?_⟩; dsimp [f4]; symm
        rwa [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      · refine ⟨2, ?_⟩; dsimp [f4]; symm
        rwa [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      · refine ⟨3, ?_⟩; dsimp [f4]; symm
        rwa [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  rw [← Nat.card_congr (Equiv.ofBijective f4 hf4_bij)]
  simp

/-- **Exact Local Tamagawa Numbers at `3`, `7`, and `q` (`c₃ = 2`, `c₇ = 2`, `c_q = 4`) and
Global Tamagawa Product `globalTamagawaProduct (x021TwistMin q) = 16` (`q ≡ 5, 17, 41 mod 84`,
`0 sorry`)**. -/
theorem x021TwistMin_local_and_globalTamagawaProduct (q : ℕ) (hadm : IsX021AdmissiblePrime q) :
    letI : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hadm.1.ne_zero
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    letI : Fact q.Prime := ⟨hadm.1⟩
    localTamagawaNumber (x021TwistMin q) 3 = 2 ∧
    localTamagawaNumber (x021TwistMin q) 7 = 2 ∧
    localTamagawaNumber (x021TwistMin q) q = 4 ∧
    globalTamagawaProduct (x021TwistMin q) = 16 := by
  classical
  obtain ⟨hq_prime, hq4, hq3_mod, hq7_mod⟩ := isX021AdmissiblePrime_iff_mod.mp hadm
  let _ : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hq_prime.ne_zero
  let _ : NeZero q := ⟨hq_prime.ne_zero⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact q.Prime := ⟨hq_prime⟩
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq7 : q ≠ 7 := by omega
  have hc3 : localTamagawaNumber (x021TwistMin q) 3 = 2 := by
    rw [← x021CubicToMinChange_smul_algTwist q,
      localTamagawaNumber_variableChange x021CubicToMinChange (x021AlgTwist q) 3]
    exact x021AlgTwist_localTamagawaNumber_three hq3_mod hq7
  have hc7 : localTamagawaNumber (x021TwistMin q) 7 = 2 := by
    rw [← x021CubicToMinChange_smul_algTwist q,
      localTamagawaNumber_variableChange x021CubicToMinChange (x021AlgTwist q) 7]
    exact x021AlgTwist_localTamagawaNumber_seven hq3 hq7
  have hcq : localTamagawaNumber (x021TwistMin q) q = 4 := by
    rw [← x021CubicToMinChange_smul_algTwist q,
      localTamagawaNumber_variableChange x021CubicToMinChange (x021AlgTwist q) q]
    exact x021AlgTwist_localTamagawaNumber_self hq2 hq3 hq7
  let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  let p₇ : Nat.Primes := ⟨7, by decide⟩
  let p_q : Nat.Primes := ⟨q, hq_prime⟩
  have h3_ne_7 : p₃ ≠ p₇ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h3_ne_q : p₃ ≠ p_q := fun h ↦ hq3.symm (congrArg Subtype.val h)
  have h7_ne_q : p₇ ≠ p_q := fun h ↦ hq7.symm (congrArg Subtype.val h)
  have hsupp :
      (Function.mulSupport fun p : Nat.Primes ↦
        @localTamagawaNumber (x021TwistMin q) p.1 ⟨p.2⟩) ⊆
        ({p₃, p₇, p_q} : Finset Nat.Primes) := by
    intro p hp
    rw [Function.mem_mulSupport] at hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra hnot
    push Not at hnot
    let _ : Fact p.1.Prime := ⟨p.2⟩
    exact hp (x021TwistMin_localTamagawaNumber_of_not_bad hq4 hq3 hq7 p.1
      (fun h3 ↦ hnot.1 (Subtype.ext h3))
      (fun h7 ↦ hnot.2.1 (Subtype.ext h7))
      (fun hq' ↦ hnot.2.2 (Subtype.ext hq')))
  have hglob : globalTamagawaProduct (x021TwistMin q) = 16 := by
    rw [globalTamagawaProduct_eq_finset_prod (x021TwistMin q) hsupp,
      Finset.prod_insert (by simp [h3_ne_7, h3_ne_q]),
      Finset.prod_insert (by simp [h7_ne_q]),
      Finset.prod_singleton, hc3, hc7, hcq]
    norm_num
  exact ⟨hc3, hc7, hcq, hglob⟩

/-- **Classical Completion-Closure `2`-Selmer & `Ш^{\mathrm{comp}}[2^∞] = 0` Fidelity on
`x021TwistMin q` (`0 sorry` modulo `x021TwistMin_twoSelmer_shaTwo_rankZero`)**. -/
theorem x021TwistMin_classicalCompletionSelmer_and_shaTwo (q : ℕ)
    (hadm : IsX021AdmissiblePrime q) :
    letI : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hadm.1.ne_zero
    Finite (classicalCompletionSelmer (x021TwistMin q) two_pos) ∧
    Nat.card (classicalCompletionSelmer (x021TwistMin q) two_pos) = 4 ∧
    primaryTorsionSubgroup (classicalCompletionTateShafarevich (x021TwistMin q)) 2 = ⊥ ∧
    Finite (primaryTorsionSubgroup (classicalCompletionTateShafarevich (x021TwistMin q)) 2) ∧
    Nat.card (primaryTorsionSubgroup (classicalCompletionTateShafarevich (x021TwistMin q)) 2) = 1 := by
  let _ : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hadm.1.ne_zero
  have hdesc := x021TwistMin_twoSelmer_shaTwo_rankZero q hadm
  let eSel := ellipticSelmerCompletionEquiv (x021TwistMin q) two_pos
  let eSha := shaPrimaryCompletionEquiv (x021TwistMin q) 2
  have _ : Finite (ellipticSelmer (x021TwistMin q) two_pos) := hdesc.1
  have _ : Finite (shaPrimary (x021TwistMin q) 2) := hdesc.2.2.2.2.1
  have hsel_fin : Finite (classicalCompletionSelmer (x021TwistMin q) two_pos) :=
    Finite.of_equiv _ eSel.toEquiv
  have hsel_card : Nat.card (classicalCompletionSelmer (x021TwistMin q) two_pos) = 4 := by
    rw [← Nat.card_congr eSel.toEquiv, hdesc.2.1]
  have hsha_fin :
      Finite (primaryTorsionSubgroup (classicalCompletionTateShafarevich (x021TwistMin q)) 2) :=
    Finite.of_equiv _ eSha.toEquiv
  have hsha_card :
      Nat.card (primaryTorsionSubgroup (classicalCompletionTateShafarevich (x021TwistMin q)) 2) = 1 := by
    rw [← Nat.card_congr eSha.toEquiv]
    exact hdesc.2.2.2.2.2.1
  have hsha_bot :
      primaryTorsionSubgroup (classicalCompletionTateShafarevich (x021TwistMin q)) 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    let y : shaPrimary (x021TwistMin q) 2 := eSha.symm ⟨x, hx⟩
    have hy : y = 0 := by
      rcases y with ⟨y_val, hy_mem⟩
      rw [hdesc.2.2.2.1, AddSubgroup.mem_bot] at hy_mem
      exact Subtype.ext hy_mem
    have hx0 :
        (⟨x, hx⟩ : primaryTorsionSubgroup (classicalCompletionTateShafarevich (x021TwistMin q)) 2) = 0 := by
      have happ := eSha.apply_symm_apply ⟨x, hx⟩
      change eSha y = ⟨x, hx⟩ at happ
      rw [hy, map_zero] at happ
      exact happ.symm
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val hx0)
  exact ⟨hsel_fin, hsel_card, hsha_bot, hsha_fin, hsha_card⟩

end NonCmX021TwistAlgebraicEngine

end TruthMines.StrongBsdAndTamagawa

end
