module

public import TruthMines.TsallisMutualInformation.RelativeConvexity
public import TruthMines.Core.BooleanAnalysis.ActiveCoordinates
public import TruthMines.Core.BooleanAnalysis.Hypercontractivity

/-!
# Complementary High- and Low-Correlation Proof Engines for Conjecture 3.11

Machine-checked proof infrastructure for the two complementary correlation regimes of the
Order-1/2 Tsallis Mutual Information Conjecture (`arXiv:2612.11578`, Conjecture 3.11):

1. **High-Correlation Asymmetric Profile & Active-Coordinate Induction Engine**:
   * Characterization of monotone Boolean functions with at most one active coordinate
     (`isConst_of_activeSet_empty`, `eq_sgn_of_monotone_card_activeSet_eq_one`,
     `DDeficit_of_monotone_card_activeSet_le_one`);
   * Active-coordinate pigeonhole split (`monotone_active_split_step`) on `(E f, fc f {i}) ∈ Ω`
     with strictly decreasing active-coordinate count on `secMinus` and `secPlus`;
   * Proposition A.1(1) of `arXiv:2612.11578` (`profile_criterion_implies_tsallis_and_shannon`),
     upgrading any monotone nonnegative-mean lower profile `L(E[h]) ≤ E[D(T_|ρ| h)]` with
     `D(m) - L(m) ≤ √2 - D(ρ)` on `[0, 1]` into Conjecture 3.11 (nonstrict) *and* the General
     Unbalanced Courtade–Kumar Theorem *with automatic strict dictator uniqueness*.
2. **Low- and Moderate-Correlation Differential Tsallis Dissipation & Biased Hypercontractivity**:
   * Exact correlation derivative `d/dr E[D(T_r f)] = E[D'(T_r f) · (d/dr T_r f)]` on `(-1, 1)`
     for non-constant Boolean functions (`hasDerivAt_E_D_T`);
   * Semigroup dissipation integration bridge (`DDeficit_le_of_differential_dissipation`,
     `tsallisMI_and_shannonMI_of_differential_dissipation`): the differential dissipation bound
     `-d/dr E[D(T_r f)] ≤ -D'(r)` on `r ∈ (0, ρ)` integrates to Conjecture 3.11 and Unbalanced
     Courtade–Kumar across the entire interval `[0, ρ]`;
   * Unconditional strict verification for all higher-degree Walsh parities `χ_S` (`|S| ≥ 2`) and
     proof that degree-2 parity strictly satisfies the differential dissipation inequality across
     `r ∈ (0, 3/4]` (`parity_two_differential_dissipation`);
   * Biased Bonami `L⁴`/`L⁶` centered noise bounds (`centered_T_pow_four_le`,
     `centered_T_pow_six_le`) and the Sub-Gaussian Level-1 Weight Inequality
     `W₁(2g - 1)^m ≤ 4^m (2m - 1)!! p^{2m - 1}` (`level_one_pow_le_of_isZeroOne`), eliminating the
     `p → 0` boundary curvature singularity `-D''(2p - 1) ∼ p^{-3/2}`.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open Finset Real TruthMines.Core.BooleanAnalysis TruthMines.Core.BooleanAnalysis.Compression
open scoped Nat

/-! ## Part I: Active-Coordinate Induction & Asymmetric Profile Criterion -/

section ActiveCoordinateEngine

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma chi_flipAt_of_mem {S : Finset ι} {i : ι} (hi : i ∈ S) (x : ι → Bool) :
    chi S (flipAt i x) = -chi S x := by
  unfold chi
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S (fun j => sgn (x j)) hi]
  have hhead : sgn (flipAt i x i) = -sgn (x i) := by
    rw [flipAt_apply_self]
    cases x i <;> simp [sgn]
  have htail : ∏ j ∈ S.erase i, sgn (flipAt i x j) = ∏ j ∈ S.erase i, sgn (x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [flipAt_apply_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hhead, htail]
  ring

/-- A function on `ι → Bool` with no active coordinates is constant. -/
theorem isConst_of_activeSet_empty {f : (ι → Bool) → ℝ} (hemp : activeSet f = ∅) :
    IsConst f := by
  have hindep : ∀ i : ι, ∀ x : ι → Bool, f (flipAt i x) = f x := by
    intro i x
    have hnot : ¬ IsActive f i := by
      have hmem : i ∉ activeSet f := by simp [hemp]
      simpa [activeSet] using hmem
    have hnot' : ∀ y, f (Function.update y i true) = f (Function.update y i false) :=
      fun y => Classical.not_not.mp fun hne => hnot ⟨y, hne⟩
    rw [flipAt_eq_update]
    cases hxi : x i
    · have hx : Function.update x i false = x := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [hxi]
        · simp [hji]
      simpa [hxi, hx] using hnot' x
    · have hx : Function.update x i true = x := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [hxi]
        · simp [hji]
      simpa [hxi, hx] using (hnot' x).symm
  have hfc_zero : ∀ S : Finset ι, S ≠ ∅ → fc f S = 0 := by
    intro S hSne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    unfold fc E
    have hsum : ∑ x : ι → Bool, f x * chi S x = -(∑ x : ι → Bool, f x * chi S x) := by
      conv_lhs => rw [← sum_comp_flipAt i (fun x => f x * chi S x)]
      simp only [hindep i, chi_flipAt_of_mem hi, mul_neg, Finset.sum_neg_distrib]
    have h0 : ∑ x : ι → Bool, f x * chi S x = 0 := by linarith
    rw [h0, zero_div]
  have hfeq : ∀ x, f x = E f := by
    intro x
    rw [fourier_expansion f x]
    rw [Finset.sum_eq_single ∅]
    · rw [fc_empty, chi_empty, mul_one]
    · intro S _ hSne
      rw [hfc_zero S hSne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  intro x y
  rw [hfeq x, hfeq y]

/-- Any monotone Boolean function with exactly one active coordinate is a positive coordinate dictator. -/
theorem eq_sgn_of_monotone_card_activeSet_eq_one {f : (ι → Bool) → ℝ}
    (hf : IsBoolean f) (hmono : Monotone f) (hcard : (activeSet f).card = 1) :
    ∃ i : ι, ∀ x, f x = sgn (x i) := by
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard
  have hi_mem : i ∈ activeSet f := by simp [hi_eq]
  obtain ⟨hlt_minus, hlt_plus⟩ := card_activeSet_sec_lt hi_mem
  rw [hcard] at hlt_minus hlt_plus
  have hemp_minus : activeSet (secMinus i f) = ∅ :=
    Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt_minus)
  have hemp_plus : activeSet (secPlus i f) = ∅ :=
    Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt_plus)
  have hc_minus : IsConst (secMinus i f) := isConst_of_activeSet_empty hemp_minus
  have hc_plus : IsConst (secPlus i f) := isConst_of_activeSet_empty hemp_plus
  have hact : IsActive f i := by simpa [activeSet] using hi_mem
  obtain ⟨x₀, hx₀_ne⟩ := hact
  have hx₀_le := secMinus_le_secPlus i hmono x₀
  have hB_minus := isBoolean_secMinus i hf x₀
  have hB_plus := isBoolean_secPlus i hf x₀
  have hval_minus : secMinus i f x₀ = -1 := by
    rcases hB_minus with hm | hm <;> rcases hB_plus with hp | hp
    · exact absurd (hp.trans hm.symm) hx₀_ne
    · linarith
    · exact hm
    · exact absurd (hp.trans hm.symm) hx₀_ne
  have hval_plus : secPlus i f x₀ = 1 := by
    rcases hB_plus with hp | hp
    · exact hp
    · exact absurd (hp.trans hval_minus.symm) hx₀_ne
  refine ⟨i, fun x => ?_⟩
  cases hxi : x i
  · have hupd : Function.update x i false = x := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [hji]
    calc f x = secMinus i f x := by unfold secMinus; rw [hupd]
      _ = secMinus i f x₀ := hc_minus x x₀
      _ = -1 := hval_minus
      _ = sgn false := by simp [sgn]
  · have hupd : Function.update x i true = x := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [hji]
    calc f x = secPlus i f x := by unfold secPlus; rw [hupd]
      _ = secPlus i f x₀ := hc_plus x x₀
      _ = 1 := hval_plus
      _ = sgn true := by simp [sgn]

/-- Unconditional verification of Conjecture 3.11 on monotone Boolean functions with at most one
active coordinate. -/
theorem DDeficit_of_monotone_card_activeSet_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (hmono : Monotone f)
    (hcard : (activeSet f).card ≤ 1) :
    DDeficit ρ f ≤ Real.sqrt 2 - D ρ ∧
    (0 < |ρ| → |ρ| < 1 → DDeficit ρ f = Real.sqrt 2 - D ρ → IsDictator f) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
  · have hconst := isConst_of_activeSet_empty (Finset.card_eq_zero.mp hc0)
    rw [DDeficit_of_isConst ρ hconst]
    refine ⟨by linarith [D_le_sqrt_two ρ], fun h0 _ heq => ?_⟩
    exfalso
    linarith [D_lt_sqrt_two h0 hρ]
  · obtain ⟨i, hi⟩ := eq_sgn_of_monotone_card_activeSet_eq_one hf hmono hc1
    have hdict : IsDictator f := ⟨i, Or.inl hi⟩
    rw [DDeficit_of_isDictator ρ hdict]
    exact ⟨le_rfl, fun _ _ _ => hdict⟩

/-- **Active-Coordinate Inductive Split Step**:
every monotone Boolean function `f` with at least `4` active coordinates admits an active coordinate
`i` with `(E f, fc f {i}) ∈ Ω` (`0 < fc f {i} ≤ bcap (E f)`), monotone Boolean sections
`secMinus i f` and `secPlus i f` having strictly fewer active coordinates, exact section means
`E f ∓ fc f {i}`, and two-point noise decomposition of `E[D(T_ρ f)]`. -/
theorem monotone_active_split_step (ρ : ℝ) {f : (ι → Bool) → ℝ}
    (hf : IsBoolean f) (hmono : Monotone f) (hcard : 4 ≤ (activeSet f).card) :
    ∃ i ∈ activeSet f,
      0 < fc f {i} ∧
      InOmega (E f) (fc f {i}) ∧
      IsBoolean (secMinus i f) ∧ Monotone (secMinus i f) ∧
      IsBoolean (secPlus i f) ∧ Monotone (secPlus i f) ∧
      (activeSet (secMinus i f)).card < (activeSet f).card ∧
      (activeSet (secPlus i f)).card < (activeSet f).card ∧
      E (secMinus i f) = E f - fc f {i} ∧
      E (secPlus i f) = E f + fc f {i} ∧
      E (fun x => D (T ρ f x)) =
        E (fun x => (D (T ρ (secS i f) x + ρ * T ρ (secD i f) x) +
          D (T ρ (secS i f) x - ρ * T ρ (secD i f) x)) / 2) := by
  obtain ⟨i, hi_mem, hfc_pos, hfc_bcap, hEm, hEp⟩ :=
    exists_active_coord_le_bcap hf hmono hcard
  obtain ⟨hcard_m, hcard_p⟩ := card_activeSet_sec_lt hi_mem
  have hEf : |E f| ≤ 1 := abs_E_le_one_of_isBounded (TruthMines.Core.BooleanAnalysis.isBounded_of_isBoolean hf)
  exact ⟨i, hi_mem, hfc_pos, (inOmega_of_le_bcap hEf hfc_pos.le hfc_bcap).1,
    isBoolean_secMinus i hf, monotone_secMinus i hmono,
    isBoolean_secPlus i hf, monotone_secPlus i hmono,
    hcard_m, hcard_p, hEm, hEp, E_comp_T_eq D ρ i f⟩

/-- **Proposition A.1(1) Profile-to-Deficit Criterion (`arXiv:2612.11578`) with Automatic
Courtade–Kumar Dictator Rigidity**:
if at correlation `ρ` (`0 < |ρ| < 1`), a lower profile `L : ℝ → ℝ` bounds `E[D(T_|ρ| h)] ≥ L(E[h])`
for all monotone Boolean `h : (ι → Bool) → ℝ` with `0 ≤ E[h]` and satisfies
`D(m) - L(m) ≤ √2 - D(ρ)` for all `m ∈ [0, 1]`, then *every* `{0, 1}` Boolean function `g`
(arbitrary bias, non-monotone) satisfies:
1. the Order-1/2 Tsallis Mutual Information bound `tsallisMI ρ g ≤ b(1/2) - b(d(ρ))`, and
2. the General Unbalanced Courtade–Kumar inequality `shannonMI ρ g ≤ log 2 - h₂(d(ρ))` *with
   strict dictator/anti-dictator uniqueness*! -/
theorem profile_criterion_implies_tsallis_and_shannon {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    {L : ℝ → ℝ}
    (hL_bound : ∀ {h : (ι → Bool) → ℝ}, IsBoolean h → Monotone h → 0 ≤ E h →
      L (E h) ≤ E (fun x => D (T |ρ| h x)))
    (hL_cap : ∀ m ∈ Set.Icc (0 : ℝ) 1, D m - L m ≤ Real.sqrt 2 - D ρ)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) → IsZeroOneDictator g) := by
  let f := signedOfZeroOne g
  have hf : IsBoolean f := isBoolean_signedOfZeroOne_iff.mpr hg
  have hD_def_le : DDeficit ρ f ≤ Real.sqrt 2 - D ρ := by
    have hDabs : DDeficit ρ f = DDeficit |ρ| f := by
      rcases le_or_gt 0 ρ with h0 | hneg
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg hneg, DDeficit_neg_corr]
    rw [hDabs]
    let f₀ : (ι → Bool) → ℝ := if 0 ≤ E f then f else fun x => -f x
    have hf₀B : IsBoolean f₀ := by
      unfold f₀; split_ifs
      · exact hf
      · intro x; rcases hf x with h | h <;> simp [h]
    have hf₀E : 0 ≤ E f₀ := by
      unfold f₀; split_ifs with h
      · exact h
      · rw [E_neg]; linarith
    have hf₀_def : DDeficit |ρ| f₀ = DDeficit |ρ| f := by
      unfold f₀; split_ifs
      · rfl
      · exact DDeficit_neg_fun |ρ| f
    rw [← hf₀_def]
    obtain ⟨h, hhB, hhM, hhE, hhle, _⟩ := compression_main hf₀B hρ0.le hρ1.le
    have hh_nonneg : 0 ≤ E h := by rwa [hhE]
    have hh_le1 : E h ≤ 1 := (abs_le.mp (abs_E_le_one_of_isBounded (TruthMines.Core.BooleanAnalysis.isBounded_of_isBoolean hhB))).2
    have hprof := hL_bound hhB hhM hh_nonneg
    have hcap := hL_cap (E h) ⟨hh_nonneg, hh_le1⟩
    unfold DDeficit
    rw [← hhE]
    linarith
  have hgU := isUnitBounded_of_isZeroOne hg
  have hts : tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) := by
    rw [tsallisMI_eq_two_mul_DDeficit hρ1.le hgU, tsallisHalf_half_sub_bscCrossover hρ1.le]
    linarith
  obtain ⟨hsh, hdict⟩ := shannonMI_le_and_dictator_of_tsallisMI_le hρ1.le hg hts
  exact ⟨hts, hsh, hdict hρ0 hρ1⟩


/-- **Strict Proposition A.1(1) Profile-to-Conjecture-3.11 Criterion with Full Tsallis and Shannon
Dictator Uniqueness**:
if at correlation `ρ` (`0 < |ρ| < 1`), a lower profile `L : ℝ → ℝ` satisfies
1. `L(E[h]) ≤ E[D(T_|ρ| h)]` for every monotone Boolean `h` with `0 ≤ E[h]`,
2. strict inequality `L(E[h]) < E[D(T_|ρ| h)]` whenever `h` is neither constant nor a dictator, and
3. the profile cap `D(m) - L(m) ≤ √2 - D(ρ)` for all `m ∈ [0, 1]`,
then *every* `{0, 1}` Boolean function `g` satisfies Conjecture 3.11 **with strict order-1/2 Tsallis
dictator/anti-dictator equality characterization** as well as the Unbalanced Courtade–Kumar Theorem
with strict Shannon dictator/anti-dictator equality characterization. -/
theorem strict_profile_criterion_implies_conjecture {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    {L : ℝ → ℝ}
    (hL_bound : ∀ {h : (ι → Bool) → ℝ}, IsBoolean h → Monotone h → 0 ≤ E h →
      L (E h) ≤ E (fun x => D (T |ρ| h x)) ∧
      (¬ IsConst h → ¬ IsDictator h → L (E h) < E (fun x => D (T |ρ| h x))))
    (hL_cap : ∀ m ∈ Set.Icc (0 : ℝ) 1, D m - L m ≤ Real.sqrt 2 - D ρ)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) → IsZeroOneDictator g) := by
  let f := signedOfZeroOne g
  have hf : IsBoolean f := isBoolean_signedOfZeroOne_iff.mpr hg
  have hred := monotone_nonneg_mean_reduction (ρ := ρ) hρ0 hρ1
    (fun {h} hhB hhM hh0 => by
      have hh1 : E h ≤ 1 :=
        (abs_le.mp (abs_E_le_one_of_isBounded (TruthMines.Core.BooleanAnalysis.isBounded_of_isBoolean hhB))).2
      have hcap := hL_cap (E h) ⟨hh0, hh1⟩
      rw [← D_abs ρ] at hcap
      obtain ⟨hbd, hstr⟩ := hL_bound hhB hhM hh0
      have hle : DDeficit |ρ| h ≤ Real.sqrt 2 - D |ρ| := by
        unfold DDeficit; linarith
      refine ⟨hle, fun heq => ?_⟩
      by_cases hc : IsConst h
      · exfalso
        rw [DDeficit_of_isConst |ρ| hc] at heq
        have hlt : D |ρ| < Real.sqrt 2 := D_lt_sqrt_two (by rwa [abs_abs]) (by rw [abs_abs]; exact hρ1.le)
        linarith
      · by_contra hnd
        have hlt := hstr hc hnd
        unfold DDeficit at heq
        linarith) hf
  have hgU := isUnitBounded_of_isZeroOne hg
  have hts : tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) := by
    rw [tsallisMI_eq_two_mul_DDeficit hρ1.le hgU, tsallisHalf_half_sub_bscCrossover hρ1.le]
    linarith [hred.1]
  have hts_eq : tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔
      IsZeroOneDictator g := by
    constructor
    · intro heq
      rw [tsallisMI_eq_two_mul_DDeficit hρ1.le hgU, tsallisHalf_half_sub_bscCrossover hρ1.le] at heq
      exact isDictator_signedOfZeroOne_iff.mp (hred.2 (by linarith))
    · exact tsallisMI_of_isZeroOneDictator hρ1.le
  obtain ⟨hsh, hsh_dict⟩ := shannonMI_le_and_dictator_of_tsallisMI_le hρ1.le hg hts
  exact ⟨hts, hts_eq, hsh, hsh_dict hρ0 hρ1⟩

end ActiveCoordinateEngine

/-! ## Part II: Differential Order-1/2 Tsallis Entropy Dissipation Engine -/

section DifferentialDissipation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Derivative `D'(t) = -t / (2 √(1 - t²) D(t))` of `D` on `(-1, 1)`. -/
noncomputable def derivD (t : ℝ) : ℝ :=
  -t / (2 * Real.sqrt (1 - t ^ 2) * D t)

/-- Correlation derivative `(d/dr T_r f)(x) = Σ_{|S| ≥ 1} |S| r^{|S| - 1} f̂(S) χ_S(x)`. -/
noncomputable def TDeriv (r : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => 1 ≤ S.card),
    (S.card : ℝ) * r ^ (S.card - 1) * fc f S * chi S x

theorem continuous_D : Continuous D := by
  unfold D
  exact (continuous_const.add ((continuous_const.sub (continuous_pow 2)).sqrt)).sqrt

theorem continuous_T_corr (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    Continuous (fun r : ℝ => T r f x) := by
  have h : (fun r : ℝ => T r f x) =
      fun r : ℝ => ∑ S : Finset ι, r ^ S.card * fc f S * chi S x := by
    funext r; exact T_eq_sum_fc r f x
  rw [h]
  refine continuous_finsetSum _ fun S _ => ?_
  exact ((continuous_pow S.card).mul continuous_const).mul continuous_const

theorem hasDerivAt_D {t : ℝ} (ht : |t| < 1) :
    HasDerivAt D (derivD t) t := by
  have ht2 : 0 < 1 - t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hinner_pos : 0 < 1 + Real.sqrt (1 - t ^ 2) := by positivity
  have hpoly : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
    have h : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - 2 * t ^ (2 - 1)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
    exact (show (0 : ℝ) - 2 * t ^ (2 - 1) = -2 * t by ring) ▸ h
  have hsq1 : HasDerivAt (fun x : ℝ => 1 + Real.sqrt (1 - x ^ 2))
      ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).add (hpoly.sqrt ht2.ne')
    rwa [zero_add] at h
  have hsq2 : HasDerivAt D
      (((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) / (2 * D t)) t :=
    hsq1.sqrt hinner_pos.ne'
  have hval : ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) / (2 * D t) = derivD t := by
    unfold derivD
    have h1 : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr ht2).ne'
    have h2 : D t ≠ 0 := (lt_trans zero_lt_one (D_gt_one ht)).ne'
    field_simp
  rwa [hval] at hsq2

private lemma hasDerivAt_finset_sum {α : Type*} (s : Finset α)
    (F : α → ℝ → ℝ) (F' : α → ℝ) (r : ℝ)
    (h : ∀ a ∈ s, HasDerivAt (F a) (F' a) r) :
    HasDerivAt (fun z => ∑ a ∈ s, F a z) (∑ a ∈ s, F' a) r := by
  induction s using Finset.cons_induction with
  | empty =>
      simpa using hasDerivAt_const r (0 : ℝ)
  | cons a s has ih =>
      have ha := h a (Finset.mem_cons_self a s)
      have hs := ih (fun b hb => h b (Finset.mem_cons.mpr (Or.inr hb)))
      have hadd : HasDerivAt (fun z => F a z + ∑ b ∈ s, F b z) (F' a + ∑ b ∈ s, F' b) r :=
        ha.add hs
      simpa only [Finset.sum_cons has] using hadd

theorem hasDerivAt_T_corr (r : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    HasDerivAt (fun z => T z f x) (TDeriv r f x) r := by
  have hfun : (fun z : ℝ => T z f x) =
      fun z : ℝ => ∑ S : Finset ι, z ^ S.card * (fc f S * chi S x) := by
    funext z
    rw [T_eq_sum_fc]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [hfun]
  have hsum := hasDerivAt_finset_sum (Finset.univ : Finset (Finset ι))
    (fun S z => z ^ S.card * (fc f S * chi S x))
    (fun S => ((S.card : ℝ) * r ^ (S.card - 1)) * (fc f S * chi S x)) r
    (fun S _ => (hasDerivAt_pow S.card r).mul_const (fc f S * chi S x))
  have hval : (∑ S : Finset ι, ((S.card : ℝ) * r ^ (S.card - 1)) * (fc f S * chi S x)) =
      TDeriv r f x := by
    unfold TDeriv
    rw [← Finset.sum_subset (Finset.filter_subset (fun S : Finset ι => 1 ≤ S.card) Finset.univ)]
    · exact Finset.sum_congr rfl fun S _ => by ring
    · intro S _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.lt_one_iff] at hnot
      simp [hnot]
  rwa [hval] at hsum

/-- Exact correlation derivative of `E[D(T_r f)]` on `r ∈ (-1, 1)` for any non-constant Boolean `f`. -/
theorem hasDerivAt_E_D_T {r : ℝ} (hr : |r| < 1) {f : (ι → Bool) → ℝ}
    (hf : IsBoolean f) (hnc : ¬ IsConst f) :
    HasDerivAt (fun z => E (fun x => D (T z f x)))
      (E (fun x => derivD (T r f x) * TDeriv r f x)) r := by
  unfold E
  have hsum := hasDerivAt_finset_sum (Finset.univ : Finset (ι → Bool))
    (fun x z => D (T z f x))
    (fun x => derivD (T r f x) * TDeriv r f x) r
    (fun x _ => by
      have h := HasDerivAt.comp r
        (hasDerivAt_D (abs_T_lt_one_of_not_isConst hr hf hnc x))
        (hasDerivAt_T_corr r f x)
      exact h)
  exact hsum.div_const ((2 : ℝ) ^ Fintype.card ι)

/-- **Semigroup Differential Dissipation Integration Bridge (Signed Form)**:
let `0 < ρ ≤ 1` and let `f` be a non-constant Boolean function. If for every `r ∈ (0, ρ)`,
the Differential Order-1/2 Tsallis Entropy Dissipation Inequality holds:
`derivD r ≤ E (fun x => derivD (T r f x) * TDeriv r f x)`
(equivalently `-d/dr E[D(T_r f)] ≤ -D'(r)`),
then `DDeficit r f ≤ √2 - D r` holds across the entire closed interval `r ∈ [0, ρ]`. -/
theorem DDeficit_le_of_differential_dissipation {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (hnc : ¬ IsConst f)
    (hdiss : ∀ r ∈ Set.Ioo 0 ρ, derivD r ≤ E (fun x => derivD (T r f x) * TDeriv r f x))
    {s : ℝ} (hs : s ∈ Set.Icc 0 ρ) :
    DDeficit s f ≤ Real.sqrt 2 - D s := by
  let G : ℝ → ℝ := fun z => E (fun x => D (T z f x)) - D z
  have hcontE : Continuous (fun z : ℝ => E (fun x => D (T z f x))) := by
    unfold E
    exact (continuous_finsetSum _ fun x _ =>
      continuous_D.comp (continuous_T_corr f x)).div_const _
  have hG_cont : ContinuousOn G (Set.Icc 0 ρ) :=
    (hcontE.sub continuous_D).continuousOn
  have hG_deriv : ∀ r ∈ interior (Set.Icc 0 ρ),
      HasDerivWithinAt G
        (E (fun x => derivD (T r f x) * TDeriv r f x) - derivD r)
        (interior (Set.Icc 0 ρ)) r := by
    rw [interior_Icc]
    intro r hr
    have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], lt_of_lt_of_le hr.2 hρ1⟩
    exact ((hasDerivAt_E_D_T hr_abs hf hnc).sub (hasDerivAt_D hr_abs)).hasDerivWithinAt
  have hG_nonneg : ∀ r ∈ interior (Set.Icc 0 ρ),
      0 ≤ E (fun x => derivD (T r f x) * TDeriv r f x) - derivD r := by
    rw [interior_Icc]
    intro r hr
    linarith [hdiss r hr]
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ρ) hG_cont hG_deriv hG_nonneg
  have hle := hmono ⟨le_rfl, hρ0.le⟩ hs hs.1
  have hG0 : (E fun x => D (T 0 f x)) - D 0 = D (E f) - Real.sqrt 2 := by
    simp only [T_zero, E_const, D_zero]
  dsimp only [G] at hle
  rw [hG0] at hle
  unfold DDeficit
  linarith

/-- **Semigroup Differential Dissipation Bridge (`{0, 1}` Tsallis & Shannon Form)**:
if `-d/dr E[D(T_r (2g - 1))] ≤ -D'(r)` holds on `r ∈ (0, ρ)` (`0 < ρ ≤ 1`), then *both*
Conjecture 3.11 (nonstrict) and the Unbalanced Courtade–Kumar Theorem (with strict dictator
uniqueness for `s ∈ (0, 1)`) hold for `g` at every `s ∈ [0, ρ]`. -/
theorem tsallisMI_and_shannonMI_of_differential_dissipation {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) (hnc : ¬ IsConst (signedOfZeroOne g))
    (hdiss : ∀ r ∈ Set.Ioo 0 ρ,
      derivD r ≤ E (fun x => derivD (T r (signedOfZeroOne g) x) *
        TDeriv r (signedOfZeroOne g) x))
    {s : ℝ} (hs : s ∈ Set.Icc 0 ρ) :
    tsallisMI s g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover s) ∧
    shannonMI s g ≤ Real.log 2 - binEntropy (bscCrossover s) ∧
    (0 < s → s < 1 → shannonMI s g = Real.log 2 - binEntropy (bscCrossover s) →
      IsZeroOneDictator g) := by
  have hf : IsBoolean (signedOfZeroOne g) := isBoolean_signedOfZeroOne_iff.mpr hg
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.trans hρ1⟩
  have hdef := DDeficit_le_of_differential_dissipation hρ0 hρ1 hf hnc hdiss hs
  have hgU := isUnitBounded_of_isZeroOne hg
  have hts : tsallisMI s g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover s) := by
    rw [tsallisMI_eq_two_mul_DDeficit hs_abs hgU, tsallisHalf_half_sub_bscCrossover hs_abs]
    linarith
  obtain ⟨hsh, hdict⟩ := shannonMI_le_and_dictator_of_tsallisMI_le hs_abs hg hts
  refine ⟨hts, hsh, fun hs0 hs1 heq => hdict ?_ ?_ heq⟩
  · rwa [abs_of_pos hs0]
  · rwa [abs_of_pos hs0]

/-! ### Unconditional Higher-Degree Parity Bounds and the `r ≤ 3/4` Parity Dissipation Threshold -/


/-- **Strict Anchored Differential Dissipation Bridge (Signed Form)**:
if a non-constant Boolean function `f` satisfies the *strict* order-1/2 Tsallis deficit bound
`DDeficit r₀ f < √2 - D r₀` at an anchor `0 < r₀ ≤ ρ ≤ 1` together with nonstrict differential
dissipation `derivD r ≤ E[derivD(T_r f) * TDeriv r f]` on `r ∈ (r₀, ρ)`, then strict inequality
`DDeficit s f < √2 - D s` persists across all `s ∈ [r₀, ρ]`. -/
theorem DDeficit_lt_of_anchor_and_dissipation {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hr₀ρ : r₀ ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (hnc : ¬ IsConst f)
    (hanchor : DDeficit r₀ f < Real.sqrt 2 - D r₀)
    (hdiss : ∀ r ∈ Set.Ioo r₀ ρ, derivD r ≤ E (fun x => derivD (T r f x) * TDeriv r f x))
    {s : ℝ} (hs : s ∈ Set.Icc r₀ ρ) :
    DDeficit s f < Real.sqrt 2 - D s := by
  let G : ℝ → ℝ := fun z => E (fun x => D (T z f x)) - D z
  have hcontE : Continuous (fun z : ℝ => E (fun x => D (T z f x))) := by
    unfold E
    exact (continuous_finsetSum _ fun x _ =>
      continuous_D.comp (continuous_T_corr f x)).div_const _
  have hG_cont : ContinuousOn G (Set.Icc r₀ ρ) :=
    (hcontE.sub continuous_D).continuousOn
  have hG_deriv : ∀ r ∈ interior (Set.Icc r₀ ρ),
      HasDerivWithinAt G
        (E (fun x => derivD (T r f x) * TDeriv r f x) - derivD r)
        (interior (Set.Icc r₀ ρ)) r := by
    rw [interior_Icc]
    intro r hr
    have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], lt_of_lt_of_le hr.2 hρ1⟩
    exact ((hasDerivAt_E_D_T hr_abs hf hnc).sub (hasDerivAt_D hr_abs)).hasDerivWithinAt
  have hG_nonneg : ∀ r ∈ interior (Set.Icc r₀ ρ),
      0 ≤ E (fun x => derivD (T r f x) * TDeriv r f x) - derivD r := by
    rw [interior_Icc]
    intro r hr
    linarith [hdiss r hr]
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r₀ ρ) hG_cont hG_deriv hG_nonneg
  have hle := hmono ⟨le_rfl, hr₀ρ⟩ hs hs.1
  dsimp only [G] at hle
  unfold DDeficit at hanchor ⊢
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem isBoolean_chi (S : Finset ι) : IsBoolean (chi S) := by
  intro x
  unfold chi
  induction S using Finset.cons_induction with
  | empty => left; simp
  | cons i S hi ih =>
      rw [Finset.prod_cons hi]
      rcases sgn_eq_or (x i) with h1 | h1 <;> rcases ih with h2 | h2 <;>
        rw [h1, h2] <;> norm_num

/-- Every Walsh parity `χ_S` of degree `|S| ≥ 2` strictly satisfies Conjecture 3.11 for `0 < |ρ| < 1`. -/
theorem DDeficit_chi_lt {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    {S : Finset ι} (hS : 2 ≤ S.card) :
    DDeficit ρ (chi S) < Real.sqrt 2 - D ρ := by
  have hS_ne : S ≠ ∅ := by
    intro h; subst h; simp at hS
  have hE : E (chi S) = 0 := by
    have h := E_chi_mul_chi S ∅
    simpa [chi_empty, hS_ne] using h
  have hT : ∀ x, D (T ρ (chi S) x) = D (|ρ| ^ S.card) := by
    intro x
    rw [T_chi]
    rcases isBoolean_chi S x with h1 | h1 <;> rw [h1]
    · simp [← D_abs (ρ ^ S.card), abs_pow]
    · simp [D_neg, ← D_abs (ρ ^ S.card), abs_pow]
  unfold DDeficit
  rw [hE, D_zero]
  simp only [hT, E_const, ← D_abs ρ]
  have hpow_lt : |ρ| ^ S.card < |ρ| := by
    calc |ρ| ^ S.card ≤ |ρ| ^ 2 := pow_le_pow_of_le_one hρ0.le hρ1.le hS
      _ < |ρ| := by nlinarith
  have hD_gt : D |ρ| < D (|ρ| ^ S.card) :=
    D_strictAntiOn ⟨by positivity, hpow_lt.le.trans hρ1.le⟩ ⟨hρ0.le, hρ1.le⟩ hpow_lt
  linarith

/-- Exact dissipation rate of degree-2 parity `χ_S` (`|S| = 2`):
`E[D'(T_r χ_S) · (d/dr T_r χ_S)] = 2 r D'(r²)` for all `r ∈ (-1, 1)`. -/
theorem parity_two_dissipation_eq (r : ℝ) {S : Finset ι} (hS : S.card = 2) :
    E (fun x => derivD (T r (chi S) x) * TDeriv r (chi S) x) = 2 * r * derivD (r ^ 2) := by
  have hTD : ∀ x, TDeriv r (chi S) x = 2 * r * chi S x := by
    intro x
    unfold TDeriv
    rw [Finset.sum_eq_single S]
    · simp only [fc_chi, ite_true, hS]
      norm_num
    · intro U _ hUS
      have hne : S ≠ U := Ne.symm hUS
      simp only [fc_chi, hne, ite_false, mul_zero, zero_mul]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ S, by omega⟩
  have hpt : ∀ x, derivD (T r (chi S) x) * TDeriv r (chi S) x = 2 * r * derivD (r ^ 2) := by
    intro x
    rw [T_chi, hTD, hS]
    rcases isBoolean_chi S x with h1 | h1 <;> rw [h1]
    · simp only [mul_one]
      ring
    · unfold derivD
      simp only [mul_neg, mul_one, D_neg, neg_sq]
      ring
  simp only [hpt, E_const]

/-- **Strict Differential Dissipation for Degree-2 Parity Across `(0, 3/4]`**:
for all `r ∈ (0, 3/4]`, `-d/dr E[D(T_r χ_S)] < -D'(r)` (`derivD r < 2 r derivD (r²)`). -/
theorem parity_two_differential_dissipation {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 3 / 4) :
    derivD r < 2 * r * derivD (r ^ 2) := by
  have hr_lt1 : r < 1 := by linarith
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith
  have hr4_lt1 : r ^ 4 < 1 := by nlinarith
  have h1r2 : 0 < 1 - r ^ 2 := by linarith
  have h1r4 : 0 < 1 - r ^ 4 := by linarith
  have hDr_pos : 0 < D r := lt_trans zero_lt_one (D_gt_one (abs_lt.mpr ⟨by linarith, hr_lt1⟩))
  have hDr2_pos : 0 < D (r ^ 2) :=
    lt_trans zero_lt_one (D_gt_one (abs_lt.mpr ⟨by nlinarith, hr2_lt1⟩))
  have hden1 : 0 < 2 * Real.sqrt (1 - r ^ 2) * D r := by
    have := Real.sqrt_pos.mpr h1r2; positivity
  have hden2 : 0 < 2 * Real.sqrt (1 - (r ^ 2) ^ 2) * D (r ^ 2) := by
    have h4 : 0 < 1 - (r ^ 2) ^ 2 := by nlinarith
    have := Real.sqrt_pos.mpr h4; positivity
  -- Key polynomial comparison after squaring:
  -- (2 r² √(1 - r²) D(r))² = 4 r⁴ (1 - r²) (1 + √(1 - r²))
  -- < (1 - r⁴) (1 + √(1 - r⁴)) = (√(1 - r⁴) D(r²))².
  let A : ℝ := 2 * r ^ 2 * Real.sqrt (1 - r ^ 2) * D r
  let B : ℝ := Real.sqrt (1 - (r ^ 2) ^ 2) * D (r ^ 2)
  have hB_pos : 0 < B := by
    dsimp only [B]
    have h4 : 0 < 1 - (r ^ 2) ^ 2 := by nlinarith
    exact mul_pos (Real.sqrt_pos.mpr h4) hDr2_pos
  have hA_sq : A ^ 2 = 4 * r ^ 4 * (1 - r ^ 2) * (1 + Real.sqrt (1 - r ^ 2)) := by
    dsimp only [A]
    unfold D
    have hs1 : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r2.le
    have hs2 : Real.sqrt (1 + Real.sqrt (1 - r ^ 2)) ^ 2 = 1 + Real.sqrt (1 - r ^ 2) :=
      Real.sq_sqrt (by positivity)
    calc (2 * r ^ 2 * Real.sqrt (1 - r ^ 2) * Real.sqrt (1 + Real.sqrt (1 - r ^ 2))) ^ 2
        = 4 * r ^ 4 * Real.sqrt (1 - r ^ 2) ^ 2 * Real.sqrt (1 + Real.sqrt (1 - r ^ 2)) ^ 2 := by
            ring
      _ = 4 * r ^ 4 * (1 - r ^ 2) * (1 + Real.sqrt (1 - r ^ 2)) := by rw [hs1, hs2]
  have hB_sq : B ^ 2 = (1 - r ^ 2) * ((1 + r ^ 2) * (1 + Real.sqrt (1 - r ^ 4))) := by
    dsimp only [B]
    unfold D
    have hpow4 : (r ^ 2) ^ 2 = r ^ 4 := by ring
    rw [hpow4]
    have hs1 : Real.sqrt (1 - r ^ 4) ^ 2 = 1 - r ^ 4 := Real.sq_sqrt h1r4.le
    have hs2 : Real.sqrt (1 + Real.sqrt (1 - r ^ 4)) ^ 2 = 1 + Real.sqrt (1 - r ^ 4) :=
      Real.sq_sqrt (by positivity)
    calc (Real.sqrt (1 - r ^ 4) * Real.sqrt (1 + Real.sqrt (1 - r ^ 4))) ^ 2
        = Real.sqrt (1 - r ^ 4) ^ 2 * Real.sqrt (1 + Real.sqrt (1 - r ^ 4)) ^ 2 := by ring
      _ = (1 - r ^ 4) * (1 + Real.sqrt (1 - r ^ 4)) := by rw [hs1, hs2]
      _ = (1 - r ^ 2) * ((1 + r ^ 2) * (1 + Real.sqrt (1 - r ^ 4))) := by ring
  have hsq_lt : A ^ 2 < B ^ 2 := by
    rw [hA_sq, hB_sq]
    have hsqrt_r2 : Real.sqrt (1 - r ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [sq_nonneg r]
    have hsqrt_r4 : 1 - r ^ 4 ≤ Real.sqrt (1 - r ^ 4) := by
      rw [Real.le_sqrt h1r4.le h1r4.le]
      have hr4_nn : 0 ≤ r ^ 4 := by positivity
      nlinarith
    have hu_le : r ^ 2 ≤ 9 / 16 := by nlinarith
    have hu2_le : r ^ 4 ≤ (9 / 16) ^ 2 := by nlinarith
    have hu3_le : r ^ 6 ≤ (9 / 16) ^ 3 := by nlinarith
    have hfactor : 4 * r ^ 4 * (1 + Real.sqrt (1 - r ^ 2)) <
        (1 + r ^ 2) * (1 + Real.sqrt (1 - r ^ 4)) := by
      calc 4 * r ^ 4 * (1 + Real.sqrt (1 - r ^ 2))
          ≤ 4 * r ^ 4 * 2 := by nlinarith
        _ < (1 + r ^ 2) * (2 - r ^ 4) := by nlinarith
        _ ≤ (1 + r ^ 2) * (1 + Real.sqrt (1 - r ^ 4)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hAB_lt : A < B := by
    by_contra hge
    have hA_nn : 0 ≤ A := le_trans hB_pos.le (not_lt.mp hge)
    have hge_sq : B ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hB_pos.le (not_lt.mp hge) 2
    linarith
  unfold derivD
  have hrew1 : -r / (2 * Real.sqrt (1 - r ^ 2) * D r) <
      2 * r * (-r ^ 2 / (2 * Real.sqrt (1 - (r ^ 2) ^ 2) * D (r ^ 2))) ↔
      r * A < r * B := by
    dsimp only [A, B]
    rw [div_lt_iff₀ hden1]
    have h2 : 2 * r * (-r ^ 2 / (2 * Real.sqrt (1 - (r ^ 2) ^ 2) * D (r ^ 2))) *
        (2 * Real.sqrt (1 - r ^ 2) * D r) =
        -(r * (2 * r ^ 2 * Real.sqrt (1 - r ^ 2) * D r)) /
          (Real.sqrt (1 - (r ^ 2) ^ 2) * D (r ^ 2)) := by
      ring
    rw [h2, lt_div_iff₀ hB_pos]
    constructor <;> intro h <;> linarith
  exact hrew1.mpr (mul_lt_mul_of_pos_left hAB_lt hr0)

end DifferentialDissipation

/-! ## Part III: Biased Hypercontractivity & Sub-Gaussian Level-1 Weight Bounds -/

section BiasedHypercontractivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem E_centered_sq_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    E (fun x => (f x - E f) ^ 2) = 1 - E f ^ 2 := by
  have hB : ∀ x, f x ^ 2 = 1 := by
    intro x; rcases hf x with h | h <;> rw [h] <;> norm_num
  have hexp : (fun x => (f x - E f) ^ 2) = fun x => (f x ^ 2 - 2 * E f * f x) + E f ^ 2 := by
    funext x; ring
  rw [hexp, E_add, E_sub, E_const]
  simp only [hB, E_const]
  have hmul : (fun x => 2 * E f * f x) = fun x => (2 * E f) * f x := by funext x; ring
  rw [hmul, E_smul]
  ring

/-- **Biased Bonami `L⁴` Centered Noise Bound**:
for any Boolean function `f` of arbitrary mean `m = E[f]` and any `ρ` with `3 ρ² ≤ 1`,
`E[(T_ρ f - E[f])⁴] ≤ 9 ρ⁴ (1 - m²)²`. -/
theorem centered_T_pow_four_le {ρ : ℝ} (hρ : 3 * ρ ^ 2 ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    E (fun x => (T ρ f x - E f) ^ 4) ≤ 9 * ρ ^ 4 * (1 - E f ^ 2) ^ 2 := by
  let h : (ι → Bool) → ℝ := fun x => f x - E f
  have hfc0 : ∀ S : Finset ι, S.card < 1 → fc h S = 0 := by
    intro S hS
    rw [Nat.lt_one_iff, Finset.card_eq_zero] at hS
    subst hS
    rw [fc_empty]
    dsimp only [h]
    rw [E_sub, E_const, sub_self]
  have hTh : ∀ x, T ρ h x = T ρ f x - E f := by
    intro x
    dsimp only [h]
    rw [T_sub, T_const]
  have hhc := hypercontractive_four_level hρ 1 h hfc0
  dsimp only [h] at hhc
  rw [show (fun x => T ρ (fun y => f y - E f) x ^ 4) = fun x => (T ρ f x - E f) ^ 4 by
    funext x; dsimp only [h] at hTh; rw [hTh]] at hhc
  rw [E_centered_sq_of_isBoolean hf] at hhc
  calc E (fun x => (T ρ f x - E f) ^ 4)
      ≤ (3 * ρ ^ 2) ^ (2 * 1) * (1 - E f ^ 2) ^ 2 := hhc
    _ = 9 * ρ ^ 4 * (1 - E f ^ 2) ^ 2 := by ring

/-- **Biased Bonami `L⁶` Centered Noise Bound**:
for any Boolean function `f` of arbitrary mean `m = E[f]` and any `ρ` with `5 ρ² ≤ 1`,
`E[(T_ρ f - E[f])⁶] ≤ 125 ρ⁶ (1 - m²)³`. -/
theorem centered_T_pow_six_le {ρ : ℝ} (hρ : 5 * ρ ^ 2 ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    E (fun x => (T ρ f x - E f) ^ 6) ≤ 125 * ρ ^ 6 * (1 - E f ^ 2) ^ 3 := by
  let h : (ι → Bool) → ℝ := fun x => f x - E f
  have hfc0 : ∀ S : Finset ι, S.card < 1 → fc h S = 0 := by
    intro S hS
    rw [Nat.lt_one_iff, Finset.card_eq_zero] at hS
    subst hS
    rw [fc_empty]
    dsimp only [h]
    rw [E_sub, E_const, sub_self]
  have hTh : ∀ x, T ρ h x = T ρ f x - E f := by
    intro x
    dsimp only [h]
    rw [T_sub, T_const]
  have hhc := hypercontractive_six_level hρ 1 h hfc0
  dsimp only [h] at hhc
  rw [show (fun x => T ρ (fun y => f y - E f) x ^ 6) = fun x => (T ρ f x - E f) ^ 6 by
    funext x; dsimp only [h] at hTh; rw [hTh]] at hhc
  rw [E_centered_sq_of_isBoolean hf] at hhc
  calc E (fun x => (T ρ f x - E f) ^ 6)
      ≤ (5 * ρ ^ 2) ^ (3 * 1) * (1 - E f ^ 2) ^ 3 := hhc
    _ = 125 * ρ ^ 6 * (1 - E f ^ 2) ^ 3 := by ring

/-- **Sub-Gaussian Level-1 Weight Inequality (`W₁(2g - 1)^m ≤ 4^m (2m - 1)!! p^{2m - 1}`)**:
for every `{0, 1}` Boolean function `g : (ι → Bool) → ℝ` of bias `p = E[g]` and every `m ≥ 1`,
the degree-1 Fourier weight `W₁(2g - 1)` satisfies both
`W₁(2g - 1)^m ≤ 4^m (2m - 1)!! p^{2m - 1}` and
`W₁(2g - 1)^m ≤ 4^m (2m - 1)!! (1 - p)^{2m - 1}`. -/
theorem level_one_pow_le_of_isZeroOne_left {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    {m : ℕ} (hm : 1 ≤ m) :
    W1 (signedOfZeroOne g) ^ m ≤
      (4 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) * (E g) ^ (2 * m - 1) := by
  let f := signedOfZeroOne g
  let b : ι → ℝ := fun i => fc f {i}
  let u : (ι → Bool) → ℝ := radSum b
  have hgU := isUnitBounded_of_isZeroOne hg
  have hp0 : 0 ≤ E g := (E_mem_Icc_of_isUnitBounded hgU).1
  have hW1_nn : 0 ≤ W1 f := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpow_sum : pow_sum b 2 = W1 f := rfl
  -- Step 1: E[g · u] = W₁(f) / 2.
  have hEu : E u = 0 := by
    change E (fun x => ∑ i : ι, b i * sgn (x i)) = 0
    rw [E_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [E_smul, E_sgn, mul_zero]
  have hEfu : E (fun x => f x * u x) = W1 f := by
    have hfun : (fun x => f x * u x) =
        fun x => ∑ i : ι, fc f {i} * (f x * chi {i} x) := by
      funext x
      dsimp only [u, radSum, b]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [chi_singleton]
      ring
    rw [hfun, E_sum]
    unfold W1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [E_smul, sq]
    rfl
  have hEgu : E (fun x => g x * u x) = W1 f / 2 := by
    have h2g : (fun x => 2 * (g x * u x)) = fun x => f x * u x + u x := by
      funext x
      dsimp only [f, signedOfZeroOne]
      ring
    have hE2 := congrArg E h2g
    rw [E_smul, E_add, hEfu, hEu, add_zero] at hE2
    linarith
  -- Step 2: Handle p = E[g] = 0 vs p > 0.
  rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
  · have hg_zero : ∀ x, g x = 0 :=
      HC.eq_zero_of_E_nonpos (fun x => (hgU x).1) hp_zero.symm.le
    have hW1_zero : W1 f = 0 := by
      have : E (fun x => g x * u x) = 0 := by simp [hg_zero, E_const]
      linarith
    rw [hW1_zero, zero_pow (by omega), ← hp_zero, zero_pow (by omega), mul_zero]
  · -- Step 3: Conditional Jensen on t ↦ t^{2m} with weights w(x) = g(x) / (2^|ι| · p).
    have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ (2 * m)) := by
      have hp_ge1 : (1 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
      exact (convexOn_rpow hp_ge1).congr fun t _ => Real.rpow_natCast t (2 * m)
    let N : ℝ := (2 : ℝ) ^ Fintype.card ι
    have hN_pos : 0 < N := by positivity
    let w : (ι → Bool) → ℝ := fun x => g x / (N * E g)
    have hw0 : ∀ x ∈ (Finset.univ : Finset (ι → Bool)), 0 ≤ w x := by
      intro x _
      dsimp only [w]
      exact div_nonneg (hgU x).1 (mul_pos hN_pos hp_pos).le
    have hw1 : ∑ x ∈ (Finset.univ : Finset (ι → Bool)), w x = 1 := by
      have hsum : (∑ x : ι → Bool, w x) = E g / E g := by
        dsimp only [w, N]
        simp only [← div_div, ← Finset.sum_div]
        rfl
      rw [hsum, div_self hp_pos.ne']
    have hj := hconv.map_sum_le (t := Finset.univ) (w := w) (p := fun x => |u x|)
      hw0 hw1 (fun x _ => Set.mem_Ici.mpr (abs_nonneg _))
    have hsum_lhs : (∑ x : ι → Bool, w x • |u x|) = E (fun x => g x * |u x|) / E g := by
      dsimp only [w, N]
      simp only [smul_eq_mul]
      calc (∑ x : ι → Bool, g x / ((2 : ℝ) ^ Fintype.card ι * E g) * |u x|)
          = ∑ x : ι → Bool, ((g x * |u x|) / (2 : ℝ) ^ Fintype.card ι) / E g :=
              Finset.sum_congr rfl fun x _ => by ring
        _ = E (fun x => g x * |u x|) / E g := by
              rw [← Finset.sum_div, ← Finset.sum_div]
              rfl
    have hsum_rhs : (∑ x : ι → Bool, w x • |u x| ^ (2 * m)) ≤
        E (fun x => u x ^ (2 * m)) / E g := by
      have habs_even : ∀ x, |u x| ^ (2 * m) = u x ^ (2 * m) := by
        intro x
        rw [pow_mul, pow_mul, sq_abs]
      have hle_pt : ∀ x : ι → Bool, w x • |u x| ^ (2 * m) ≤
          (u x ^ (2 * m) / N) / E g := by
        intro x
        dsimp only [w]
        rw [smul_eq_mul, habs_even x]
        have hgx1 : g x ≤ 1 := (hgU x).2
        have hu_even_nn : 0 ≤ u x ^ (2 * m) := by rw [← habs_even x]; exact pow_nonneg (abs_nonneg _) _
        have hmul_le : g x * u x ^ (2 * m) ≤ 1 * u x ^ (2 * m) :=
          mul_le_mul_of_nonneg_right hgx1 hu_even_nn
        rw [one_mul] at hmul_le
        calc g x / (N * E g) * u x ^ (2 * m)
            = (g x * u x ^ (2 * m)) / (N * E g) := by ring
          _ ≤ u x ^ (2 * m) / (N * E g) :=
              div_le_div_of_nonneg_right hmul_le (mul_pos hN_pos hp_pos).le
          _ = (u x ^ (2 * m) / N) / E g := by rw [div_div]
      calc (∑ x : ι → Bool, w x • |u x| ^ (2 * m))
          ≤ ∑ x : ι → Bool, (u x ^ (2 * m) / N) / E g := Finset.sum_le_sum fun x _ => hle_pt x
        _ = E (fun x => u x ^ (2 * m)) / E g := by
            rw [← Finset.sum_div, ← Finset.sum_div]; rfl
    rw [hsum_lhs] at hj
    have hj' := hj.trans hsum_rhs
    have hgu_le_abs : W1 f / 2 ≤ E (fun x => g x * |u x|) := by
      rw [← hEgu]
      exact E_mono fun x => mul_le_mul_of_nonneg_left (le_abs_self _) (hgU x).1
    have hpow_mono : (W1 f / 2 / E g) ^ (2 * m) ≤
        (E (fun x => g x * |u x|) / E g) ^ (2 * m) :=
      pow_le_pow_left₀ (div_nonneg (by linarith [hW1_nn]) hp_pos.le)
        (div_le_div_of_nonneg_right hgu_le_abs hp_pos.le) (2 * m)
    have hrad := E_radSum_pow_le b m
    rw [hpow_sum] at hrad
    have hcomb : (W1 f / 2 / E g) ^ (2 * m) ≤
        (((2 * m - 1)‼ : ℝ) * W1 f ^ m) / E g :=
      (hpow_mono.trans hj').trans (div_le_div_of_nonneg_right hrad hp_pos.le)
    -- Clear (E g)^(2m) and cancel W₁(f)^m.
    have hp2m_pos : 0 < (E g) ^ (2 * m) := pow_pos hp_pos (2 * m)
    have hmul_p := (div_pow (W1 f / 2) (E g) (2 * m)) ▸ hcomb
    have hcleared : (W1 f / 2) ^ (2 * m) ≤
        (((2 * m - 1)‼ : ℝ) * W1 f ^ m) * (E g) ^ (2 * m - 1) := by
      have h1 := (div_le_iff₀ hp2m_pos).mp hmul_p
      have hp_split : (E g) ^ (2 * m) = E g * (E g) ^ (2 * m - 1) := by
        conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
      rw [hp_split] at h1
      have h2 : (((2 * m - 1)‼ : ℝ) * W1 f ^ m) / E g * (E g * E g ^ (2 * m - 1)) =
          (((2 * m - 1)‼ : ℝ) * W1 f ^ m) * (E g) ^ (2 * m - 1) := by
        field_simp [hp_pos.ne']
      rwa [h2] at h1
    have h4m : (W1 f / 2) ^ (2 * m) = W1 f ^ m * W1 f ^ m / (4 : ℝ) ^ m := by
      have h24 : ((2 : ℝ) ^ (2 * m)) = (4 : ℝ) ^ m := by
        rw [pow_mul]; norm_num
      rw [div_pow, h24, show 2 * m = m + m by omega, pow_add]
    rw [h4m] at hcleared
    have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have hcleared4 : W1 f ^ m * W1 f ^ m ≤
        ((4 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) * (E g) ^ (2 * m - 1)) * W1 f ^ m := by
      have h1 := (div_le_iff₀ h4m_pos).mp hcleared
      linarith [show (((2 * m - 1)‼ : ℝ) * W1 f ^ m) * E g ^ (2 * m - 1) * (4 : ℝ) ^ m =
        ((4 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) * (E g) ^ (2 * m - 1)) * W1 f ^ m by ring]
    rcases eq_or_lt_of_le (pow_nonneg hW1_nn m) with hW0 | hWpos
    · rw [← hW0]
      positivity
    · exact le_of_mul_le_mul_right hcleared4 hWpos

theorem level_one_pow_le_of_isZeroOne {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    {m : ℕ} (hm : 1 ≤ m) :
    W1 (signedOfZeroOne g) ^ m ≤
      (4 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) * (E g) ^ (2 * m - 1) ∧
    W1 (signedOfZeroOne g) ^ m ≤
      (4 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) * (1 - E g) ^ (2 * m - 1) := by
  refine ⟨level_one_pow_le_of_isZeroOne_left hg hm, ?_⟩
  let g' : (ι → Bool) → ℝ := fun x => 1 - g x
  have hg' : IsZeroOne g' := by
    intro x
    rcases hg x with h | h
    · right; dsimp only [g']; rw [h]; norm_num
    · left; dsimp only [g']; rw [h]; norm_num
  have hEg' : E g' = 1 - E g := by
    dsimp only [g']
    rw [E_sub, E_const]
  have hW1_eq : W1 (signedOfZeroOne g') = W1 (signedOfZeroOne g) := by
    unfold W1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfc_neg : fc (signedOfZeroOne g') {i} = -fc (signedOfZeroOne g) {i} := by
      unfold fc signedOfZeroOne
      dsimp only [g']
      have heq : (fun x => (2 * (1 - g x) - 1) * chi {i} x) =
          fun x => -((2 * g x - 1) * chi {i} x) := by
        funext x; ring
      rw [heq, E_neg]
    rw [hfc_neg, neg_sq]
  have hright := level_one_pow_le_of_isZeroOne_left hg' hm
  rwa [hW1_eq, hEg'] at hright

end BiasedHypercontractivity

end TruthMines.TsallisMutualInformation
end
