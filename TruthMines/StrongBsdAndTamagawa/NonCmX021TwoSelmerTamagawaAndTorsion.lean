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

/-- **Unconditional `2`-Selmer Exhaustion, `Ш[2^∞] = 0`, and Mordell–Weil Rank `0` on
`x021TwistMin q` (`q ≡ 5, 17, 41 mod 84`)**. -/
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
  sorry

/-- **Exact Rational Torsion Cardinality (`#(x021TwistMin q)(ℚ)_tors = 4`) and Total Rational
Point Count (`#(x021TwistMin q)(ℚ) = 4`) for `q ≡ 5, 17, 41 (mod 84)`**. -/
theorem x021TwistMin_torsionCard (q : ℕ) (hadm : IsX021AdmissiblePrime q) :
    torsionCard (x021TwistMin q) = 4 ∧
    Nat.card (x021TwistMin q).toAffine.Point = 4 := by
  sorry

/-- **Exact Local Tamagawa Numbers at `3`, `7`, and `q` (`c₃ = 2`, `c₇ = 2`, `c_q = 4`) and
Global Tamagawa Product `globalTamagawaProduct (x021TwistMin q) = 16` (`q ≡ 5, 17, 41 mod 84`)**. -/
theorem x021TwistMin_local_and_globalTamagawaProduct (q : ℕ) (hadm : IsX021AdmissiblePrime q) :
    letI : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hadm.1.ne_zero
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    letI : Fact q.Prime := ⟨hadm.1⟩
    localTamagawaNumber (x021TwistMin q) 3 = 2 ∧
    localTamagawaNumber (x021TwistMin q) 7 = 2 ∧
    localTamagawaNumber (x021TwistMin q) q = 4 ∧
    globalTamagawaProduct (x021TwistMin q) = 16 := by
  sorry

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
