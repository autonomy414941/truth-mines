module

public import TruthMines.TwinPrimeParityBarrier.TwoPointProgressionShiftAndSliceDuality

/-!
# Local-Scale Top-Band Maynard II Bridge, Finite Well-Factorable Sums, and Box/Modulus-Weighted Two-Point Dispersion

This module resolves four structural refinements on top of
`TwoPointProgressionShiftAndSliceDuality.lean`:

1. **Finite Sums of `J` Odd-Supported Well-Factorable Sieve Weights (`IsOddWellFactorableSum`) &
   Unconditional Inverse-Totient Sum (`self_le_card_divisors_mul_totient`, `sum_Icc_inv_totient_le`)**:
   In Rosser–Iwaniec linear upper-bound sieves (Iwaniec 1980, *Acta Arith.* 36, Lemma 2; Maynard II
   `arXiv:2006.07088`, Section 9, p. 23), the upper-bound weight `λ^+(d) = ∑_{j < J} λ^{(j)}(d)` is a
   finite sum of `J` well-factorable weights rather than a single convolution. We formalize
   `IsOddWellFactorableSum J Q lam`, prove `IsWellFactorable.abs_le_one`,
   `IsOddWellFactorableSum.abs_le_card`, `IsOddWellFactorableSum.mono`, and the `J`-piece discrepancy
   transfer `abs_sum_of_isOddWellFactorableSum`, alongside the 3-line Euler-totient inequality
   `d ≤ τ(d) * φ(d)` and `∑_{d ≤ X} 1 / φ(d) ≤ (1 + log X)^2`.

2. **Sub-Top vs. Top-Band Triprime Box Split (`triprimeTopBandBoxes`, `x_b = Q₂ * L₂ > N^{99/100}`) &
   Exact Per-Box Local-Scale Maynard II / BFI Exponent Verification**:
   In Maynard II Proposition 8.2 (`arXiv:2006.07088`, p. 19), the ambient scale on a decoupled box `b`
   is the local product `x_b = Q₂ * L₂`, not `N`. We prove both:
   - the explicit local-scale obstruction `maynardII_doubleFactorable_obstruction_on_subTop_box_87`
     showing that sub-top boxes with `(q₁, q₂, q₃) ≍ (N^{0.28}, N^{0.29}, N^{0.30})` (`x_b ≍ N^{0.87}`,
     `θ_loc = 54/87`, `ν_loc = 28/87`, `5 θ_loc - 3 ν_loc = 186/87 > 2`) violate double-factorable
     Maynard II Proposition 8.2; and
   - the clean resolution: splitting off sub-top boxes `Q₂ * L₂ ≤ ⌊N^{99/100}⌋₊`
     (`triprimeSubTopBoxes`), discharging **both** their unsigned triple count (`≤ N^{99/100} = o(W)`,
     requiring **zero** sieve application in `siftedTriprimeShifts_card_le_topBandMain_add_discrepancy`)
     **and** their `1 / φ(d)` main term (`≤ B * N^{99/100} * (1 + log D_switch)^2 = o(W)` via
     `abs_sum_triprimeSubTopBoxes_mainTerm_le`), while proving in
     `eventually_triprimeTopBandBoxes_localScale_maynardII_doubleFactorable` that **100% of remaining
     top-band boxes** `b ∈ triprimeTopBandBoxes` satisfy all four `MaynardIIConvolutionExponents`
     inequalities at `q₃ = 0` (`Q₃ = 1`, Bombieri–Friedlander–Iwaniec 1986 Theorem 1 / Maynard II
     Proposition 8.2) **in their actual local scale `x_b = triQ₂ N b * triL₂ N b`**!

3. **Unconditional Box-and-Modulus Weighted Two-Point Dispersion (`weightedLongInnerTwoPointSum`,
   `abs_vaughanTypeIISmoothBoxFiberSum_le_of_weightedFourthMoment`)**:
   Eliminates the uniform pointwise `∀ b ∈ subBVLongInnerFineBoxes N, ∀ e ∈ smoothShortOddModuli`
   quantifiers from Type-II dispersion via double Cauchy–Schwarz across `(b, e)` and the 2-to-1
   coordinate-swap involution `swapBoxIdx`, proving an **unconditional** upper bound on
   `|vaughanTypeIISmoothBoxFiberSum|` in terms of the single global weighted average
   `weightedLongInnerTwoPointSum` (calibrated unconditionally at `≤ 4 * N * (1 + log N)^2`, and
   requiring only `≤ C_avg * N / (1 + log N)^21` on average across all `(b, e)`).

4. **Global 4-Slice Regime-I/II Duality, Smooth-Part Cutoff Vanishing, & Upgraded Master Reduction
   (`twinPrimeConjecture_of_weightedTwoPoint_topBandMaynardII_and_roughPartSlices`)**:
   Proves `oddHyperbolaRegimeII_eq_zero_of_smoothPart_le` (`smoothPart z k ≤ E₀ → oddHyperbolaRegimeII = 0`),
   combines the four slice dualities into `crossingCollarRoughPartSlices_global_duality`, and proves
   the upgraded master theorem for `TwinPrimeConjecture` ($H_1 = 2$).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Finite Sums of `J` Odd Well-Factorable Weights & Unconditional `∑ 1 / φ(d)` Bound -/

/-- Every weight satisfying `IsWellFactorable Q lam` (`1 ≤ Q`) is pointwise `1`-bounded (`|lam d| ≤ 1`). -/
theorem IsWellFactorable.abs_le_one
    {Q : ℝ} (hQ : 1 ≤ Q) {lam : ℕ → ℝ} (hwf : IsWellFactorable Q lam) (d : ℕ) :
    |lam d| ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [hwf.1 0 (Or.inl rfl), abs_zero]; exact zero_le_one
  · rcases hwf.2 1 Q le_rfl hQ (one_mul Q).symm with ⟨γ₁, γ₂, hγ₁, hγ₂, hconv⟩
    rw [hconv d hd_pos]
    have hsingle :
        (∑ p ∈ d.divisorsAntidiagonal, γ₁ p.1 * γ₂ p.2) = γ₁ 1 * γ₂ d := by
      rw [Finset.sum_eq_single (1, d)]
      · intro p hp hne
        have hmul : p.1 * p.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hp1_ne1 : p.1 ≠ 1 := by
          intro h1
          apply hne
          rcases p with ⟨a, b⟩
          dsimp at h1 hmul
          subst h1
          rw [one_mul] at hmul
          subst hmul
          rfl
        have hzero : γ₁ p.1 = 0 := by
          rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
          · exact (hγ₁ p.1).2 (Or.inl h0)
          · have hgt1 : (1 : ℝ) < (p.1 : ℝ) := by
              exact_mod_cast (show 1 < p.1 by omega)
            exact (hγ₁ p.1).2 (Or.inr hgt1)
        rw [hzero, zero_mul]
      · intro hnot
        exfalso
        exact hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul d, hd_pos.ne'⟩)
    rw [hsingle, abs_mul]
    exact (mul_le_mul (hγ₁ 1).1 (hγ₂ d).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- **Finite Sum of `J` Odd-Supported Well-Factorable Weights (`arXiv:2006.07088`, Section 9;
Iwaniec 1980, Lemma 2)**:
Encodes a sieve weight `lam d = ∑ j : Fin J, f j d` assembled from `J` odd-supported doubly
well-factorable pieces `f j` of level `Q`, matching the Rosser–Iwaniec linear upper-bound sieve
construction where `J` depends only on the fixed discretization parameter `ε`. -/
def IsOddWellFactorableSum (J : ℕ) (Q : ℝ) (lam : ℕ → ℝ) : Prop :=
  ∃ f : Fin J → ℕ → ℝ,
    (∀ j : Fin J, IsOddWellFactorable Q (f j)) ∧
    ∀ d : ℕ, lam d = ∑ j : Fin J, f j d

/-- Every single `IsOddWellFactorable Q lam` weight is an `IsOddWellFactorableSum 1 Q lam`. -/
theorem IsOddWellFactorable.toSum_one
    {Q : ℝ} {lam : ℕ → ℝ} (h : IsOddWellFactorable Q lam) :
    IsOddWellFactorableSum 1 Q lam :=
  ⟨fun _ => lam, fun _ => h, fun d => by simp⟩

/-- Support vanishing outside `(0, Q]` for `IsOddWellFactorableSum J Q lam`. -/
theorem IsOddWellFactorableSum.support_zero
    {J : ℕ} {Q : ℝ} {lam : ℕ → ℝ} (h : IsOddWellFactorableSum J Q lam)
    (d : ℕ) (hd : d = 0 ∨ Q < (d : ℝ)) :
    lam d = 0 := by
  rcases h with ⟨f, hf, hsum⟩
  rw [hsum d]
  exact Finset.sum_eq_zero fun j _ => (hf j).1.1 d hd

/-- Even-modulus vanishing (`2 ∣ d → lam d = 0`) for `IsOddWellFactorableSum J Q lam`. -/
theorem IsOddWellFactorableSum.even_zero
    {J : ℕ} {Q : ℝ} {lam : ℕ → ℝ} (h : IsOddWellFactorableSum J Q lam)
    (d : ℕ) (heven : Even d) :
    lam d = 0 := by
  rcases h with ⟨f, hf, hsum⟩
  rw [hsum d]
  exact Finset.sum_eq_zero fun j _ => (hf j).2 d heven

/-- Pointwise `|lam d| ≤ J` bound for `IsOddWellFactorableSum J Q lam` (`1 ≤ Q`). -/
theorem IsOddWellFactorableSum.abs_le_card
    {J : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) {lam : ℕ → ℝ} (h : IsOddWellFactorableSum J Q lam) (d : ℕ) :
    |lam d| ≤ (J : ℝ) := by
  rcases h with ⟨f, hf, hsum⟩
  rw [hsum d]
  calc
    |∑ j : Fin J, f j d| ≤ ∑ j : Fin J, |f j d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin J, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => IsWellFactorable.abs_le_one hQ (hf j).1 d
    _ = (J : ℝ) := by simp

/-- Level monotonicity `Q ≤ Q'` for `IsOddWellFactorableSum J`. -/
theorem IsOddWellFactorableSum.mono
    {J : ℕ} {Q Q' : ℝ} (hQ1 : 1 ≤ Q) (hle : Q ≤ Q') {lam : ℕ → ℝ}
    (h : IsOddWellFactorableSum J Q lam) :
    IsOddWellFactorableSum J Q' lam := by
  rcases h with ⟨f, hf, hsum⟩
  exact ⟨f, fun j => ⟨isWellFactorable_mono hQ1 hle (hf j).1, (hf j).2⟩, hsum⟩

/-- Multi-piece diverging-scale witness: `brunPairSieveWeight y` (split across `J ≥ 1` equal pieces)
is an `IsOddWellFactorableSum J Q` whenever `y ^ 4 ≤ Q` and `1 ≤ y`. -/
theorem isOddWellFactorableSum_brunPairSieveWeight
    {J : ℕ} (hJ : 1 ≤ J) {y : ℕ} {Q : ℝ} (hy : 1 ≤ y) (hQ : ((y : ℝ) ^ 4) ≤ Q) :
    IsOddWellFactorableSum J Q (brunPairSieveWeight y) := by
  have h1 : IsOddWellFactorable Q (brunPairSieveWeight y) :=
    isOddWellFactorable_brunPairSieveWeight hy hQ
  have hscale : IsOddWellFactorable Q (fun d => (1 / (J : ℝ)) * brunPairSieveWeight y d) := by
    have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
    have hinv_le1 : |(1 : ℝ) / (J : ℝ)| ≤ 1 := by
      rw [abs_of_pos (div_pos zero_lt_one hJ_pos)]
      exact div_le_one_of_le₀ (by exact_mod_cast hJ) hJ_pos.le
    refine ⟨⟨fun d hd => by dsimp only; rw [h1.1.1 d hd, mul_zero], ?_⟩,
      fun d hev => by dsimp only; rw [h1.2 d hev, mul_zero]⟩
    intro Q₁ Q₂ hQ₁ hQ₂ hmul
    rcases h1.1.2 Q₁ Q₂ hQ₁ hQ₂ hmul with ⟨γ₁, γ₂, hγ₁, hγ₂, hconv⟩
    refine ⟨fun d₁ => (1 / (J : ℝ)) * γ₁ d₁, γ₂, ?_, hγ₂, ?_⟩
    · intro d₁
      refine ⟨by
          dsimp only
          rw [abs_mul]
          exact (mul_le_mul hinv_le1 (hγ₁ d₁).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1),
        fun hd => by dsimp only; rw [(hγ₁ d₁).2 hd, mul_zero]⟩
    · intro d hd
      dsimp only
      rw [hconv d hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
  refine ⟨fun _ d => (1 / (J : ℝ)) * brunPairSieveWeight y d, fun _ => hscale, fun d => ?_⟩
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hJ_ne]

/-- **Exact `J`-Piece Discrepancy Transfer**:
Any single-weight `IsOddWellFactorable Q` remainder bound `E_single ≥ 0` transfers directly to
every `IsOddWellFactorableSum J Q lam` at cost `(J : ℝ) * E_single`. -/
theorem abs_sum_of_isOddWellFactorableSum
    {J : ℕ} {Q E_single : ℝ} (_hE_nn : 0 ≤ E_single) (S : Finset ℕ) (Δ : ℕ → ℝ)
    (hsingle : ∀ g : ℕ → ℝ, IsOddWellFactorable Q g → |∑ d ∈ S, g d * Δ d| ≤ E_single)
    {lam : ℕ → ℝ} (hsum : IsOddWellFactorableSum J Q lam) :
    |∑ d ∈ S, lam d * Δ d| ≤ (J : ℝ) * E_single := by
  rcases hsum with ⟨f, hf, hlam⟩
  have hrew :
      (∑ d ∈ S, lam d * Δ d) = ∑ j : Fin J, ∑ d ∈ S, f j d * Δ d := by
    calc
      (∑ d ∈ S, lam d * Δ d)
          = ∑ d ∈ S, (∑ j : Fin J, f j d) * Δ d :=
            Finset.sum_congr rfl fun d _ => by rw [hlam d]
      _ = ∑ d ∈ S, ∑ j : Fin J, f j d * Δ d :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
      _ = ∑ j : Fin J, ∑ d ∈ S, f j d * Δ d := Finset.sum_comm
  rw [hrew]
  calc
    |∑ j : Fin J, ∑ d ∈ S, f j d * Δ d|
        ≤ ∑ j : Fin J, |∑ d ∈ S, f j d * Δ d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin J, E_single := Finset.sum_le_sum fun j _ => hsingle (f j) (hf j)
    _ = (J : ℝ) * E_single := by simp [nsmul_eq_mul]

/-- **Unconditional Arithmetic Totient-Divisor Inequality `d ≤ τ(d) * φ(d)`**:
By Euler's divisor-sum identity `∑_{c ∣ d} φ(c) = d` and `c ∣ d → φ(c) ∣ φ(d)`, every `d ≥ 1`
satisfies `d ≤ d.divisors.card * d.totient`. -/
theorem self_le_card_divisors_mul_totient {d : ℕ} (hd : 1 ≤ d) :
    d ≤ d.divisors.card * d.totient := by
  have htot_pos : 0 < d.totient := Nat.totient_pos.mpr hd
  calc
    d = ∑ c ∈ d.divisors, c.totient := (Nat.sum_totient d).symm
    _ ≤ ∑ _c ∈ d.divisors, d.totient := by
          refine Finset.sum_le_sum fun c hc => ?_
          exact Nat.le_of_dvd htot_pos (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hc))
    _ = d.divisors.card * d.totient := by simp

/-- **Unconditional Inverse-Totient Sum Bound `∑_{d ≤ X} 1 / φ(d) ≤ (1 + log X)^2`**:
Follows from `self_le_card_divisors_mul_totient` (`1 / φ(d) ≤ τ(d) / d`) and Dirichlet's divisor
comparison `(∑_{d ≤ X} τ(d) / d) ≤ (∑_{a ≤ X} 1 / a)^2 ≤ (1 + log X)^2`. -/
theorem sum_Icc_inv_totient_le {X : ℕ} (hX : 1 ≤ X) :
    (∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (Nat.totient d : ℝ)) ≤
      (1 + Real.log (X : ℝ)) ^ 2 := by
  have hstep1 :
      (∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (Nat.totient d : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hφ_pos : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
    rw [div_le_div_iff₀ hφ_pos hd_pos, one_mul]
    exact_mod_cast self_le_card_divisors_mul_totient hd1
  have hstep2 :
      (∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ)) ≤
        (∑ a ∈ Finset.Icc 1 X, (1 : ℝ) / (a : ℝ)) *
          (∑ b ∈ Finset.Icc 1 X, (1 : ℝ) / (b : ℝ)) := by
    let P := Finset.Icc 1 X ×ˢ Finset.Icc 1 X
    have hprod_eq :
        (∑ a ∈ Finset.Icc 1 X, (1 : ℝ) / (a : ℝ)) *
          (∑ b ∈ Finset.Icc 1 X, (1 : ℝ) / (b : ℝ)) =
        ∑ ab ∈ P, (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun ab _ => ?_
      push_cast; ring
    rw [hprod_eq]
    have hrew_lhs :
        (∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ)) =
          ∑ d ∈ Finset.Icc 1 X,
            ∑ ab ∈ d.divisors.image (fun c => (c, d / c)),
              (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hinj_d : Set.InjOn (fun c : ℕ => (c, d / c)) (d.divisors : Set ℕ) := by
        intro c₁ _ c₂ _ h; exact (Prod.mk.inj h).1
      rw [Finset.sum_image hinj_d]
      have hcongr :
          (∑ c ∈ d.divisors, (1 : ℝ) / ((c * (d / c) : ℕ) : ℝ)) =
            ∑ _c ∈ d.divisors, (1 : ℝ) / (d : ℝ) :=
        Finset.sum_congr rfl fun c hc => by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hc)]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_div]
    rw [hrew_lhs]
    have hdisj :
        ((Finset.Icc 1 X : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun d => d.divisors.image (fun c => (c, d / c))) := by
      intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ab h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨c₁, hc₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨c₂, hc₂, heq⟩
      have hm₁ : c₁ * (d₁ / c₁) = d₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hc₁)
      have hm₂ : c₂ * (d₂ / c₂) = d₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hc₂)
      rcases Prod.mk.inj heq with ⟨rfl, hdiv_eq⟩
      exact hne (hm₁.symm.trans (by rw [← hdiv_eq]; exact hm₂))
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro ab hab
    rcases Finset.mem_biUnion.mp hab with ⟨d, hd_Icc, hab_img⟩
    rcases Finset.mem_Icc.mp hd_Icc with ⟨hd1, hdX⟩
    rcases Finset.mem_image.mp hab_img with ⟨c, hc_div, rfl⟩
    have hmul : c * (d / c) = d := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hc_div)
    have ha1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | hp
      · rw [h0, zero_mul] at hmul; omega
      · exact hp
    have hb1 : 1 ≤ d / c := by
      rcases Nat.eq_zero_or_pos (d / c) with h0 | hp
      · rw [h0, mul_zero] at hmul; omega
      · exact hp
    have haX : c ≤ X :=
      (Nat.le_mul_of_pos_right c hb1).trans (hmul.le.trans hdX)
    have hbX : d / c ≤ X :=
      (Nat.le_mul_of_pos_left (d / c) ha1).trans (hmul.le.trans hdX)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haX⟩, Finset.mem_Icc.mpr ⟨hb1, hbX⟩⟩
  have hharm := harmonicSum_Icc_le_one_add_log hX
  have hharm_nn : (0 : ℝ) ≤ ∑ a ∈ Finset.Icc 1 X, (1 : ℝ) / (a : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc
    (∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (Nat.totient d : ℝ))
        ≤ (∑ a ∈ Finset.Icc 1 X, (1 : ℝ) / (a : ℝ)) *
            (∑ b ∈ Finset.Icc 1 X, (1 : ℝ) / (b : ℝ)) := hstep1.trans hstep2
    _ ≤ (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) :=
          mul_le_mul hharm hharm hharm_nn (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hX)])
    _ = (1 + Real.log (X : ℝ)) ^ 2 := (sq _).symm

/-! ### Part 2: Sub-Top vs. Top-Band Triprime Split & Exact Per-Box Local-Scale Maynard II Bridge -/

/-- **Explicit Local-Scale Double-Factorable Obstruction on Sub-Top Box `(0.28, 0.29, 0.30)`**:
On a sub-top box with prime exponents `(0.28, 0.29, 0.30)`, the local product scale is
`x_b ≍ N^{0.87}`, so global sieve level `N^{0.54}` has local exponent `θ_loc = 54 / 87` and local
short-prime exponent `ν_loc = 28 / 87`, giving `5 θ_loc - 3 ν_loc = 186 / 87 > 2` — violating the
fourth inequality of `MaynardIIConvolutionExponents` at `q₃ = 0` for every `ε ≥ 0` and every
split `q₁ + q₂ = 54 / 87`. -/
theorem maynardII_doubleFactorable_obstruction_on_subTop_box_87
    {ε q₁ q₂ : ℝ} (hε : 0 ≤ ε) (hsum : q₁ + q₂ = 54 / 87) :
    ¬ MaynardIIConvolutionExponents ε (28 / 87) q₁ q₂ 0 := by
  rintro ⟨_, _, _, h1, _, _, h4⟩
  linarith

/-- **Unique Factorization of Ordered Triprimes (`q₁ ≤ q₂ ≤ q₃`)**:
If `q₁ ≤ q₂ ≤ q₃` and `p₁ ≤ p₂ ≤ p₃` are primes with `q₁ * q₂ * q₃ = p₁ * p₂ * p₃`, then
`(q₁, q₂, q₃) = (p₁, p₂, p₃)`. -/
theorem ordered_triprime_unique
    {q₁ q₂ q₃ p₁ p₂ p₃ : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hq₃ : Nat.Prime q₃)
    (hq₁₂ : q₁ ≤ q₂) (hq₂₃ : q₂ ≤ q₃)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (hp₁₂ : p₁ ≤ p₂) (hp₂₃ : p₂ ≤ p₃)
    (hmul : q₁ * q₂ * q₃ = p₁ * p₂ * p₃) :
    q₁ = p₁ ∧ q₂ = p₂ ∧ q₃ = p₃ := by
  have hp₁_le_q₁ : p₁ ≤ q₁ := by
    have hdvd : q₁ ∣ (p₁ * p₂) * p₃ := ⟨q₂ * q₃, by linarith⟩
    rcases hq₁.dvd_mul.mp hdvd with h12 | h3
    · rcases hq₁.dvd_mul.mp h12 with h1 | h2
      · have heq := (hp₁.dvd_iff_eq hq₁.ne_one).mp h1; omega
      · have heq := (hp₂.dvd_iff_eq hq₁.ne_one).mp h2; omega
    · have heq := (hp₃.dvd_iff_eq hq₁.ne_one).mp h3; omega
  have hq₁_le_p₁ : q₁ ≤ p₁ := by
    have hdvd : p₁ ∣ (q₁ * q₂) * q₃ := ⟨p₂ * p₃, by linarith⟩
    rcases hp₁.dvd_mul.mp hdvd with h12 | h3
    · rcases hp₁.dvd_mul.mp h12 with h1 | h2
      · have heq := (hq₁.dvd_iff_eq hp₁.ne_one).mp h1; omega
      · have heq := (hq₂.dvd_iff_eq hp₁.ne_one).mp h2; omega
    · have heq := (hq₃.dvd_iff_eq hp₁.ne_one).mp h3; omega
  have h1_eq : q₁ = p₁ := le_antisymm hq₁_le_p₁ hp₁_le_q₁
  subst h1_eq
  have hmul23 : q₂ * q₃ = p₂ * p₃ :=
    Nat.eq_of_mul_eq_mul_left hq₁.pos (by linarith)
  exact ⟨rfl, ordered_semiprime_unique hq₂ hq₃ hq₂₃ hp₂ hp₃ hp₂₃ hmul23⟩

open Classical in
/-- **Top-Band Short-Prime Triprime Boxes (`z ≤ triQ₂ N b` and `N^{99/100} < Q₂ * L₂ ≤ N + 2`)**:
Retains only nonempty short-prime boxes whose local product scale `x_b = triQ₂ N b * triL₂ N b`
exceeds `⌊N^{99/100}⌋₊` (`(N : ℝ)^{99/100} < x_b ≤ N + 2`), ensuring that global switching level
`D_switch ≍ N^{54/100}` has local exponent `θ_b < 54.5 / 99 ≈ 0.5505` and satisfies all four
Maynard II Proposition 8.2 / BFI Theorem 1 double-factorable conditions in the local scale `x_b`. -/
noncomputable def triprimeTopBandBoxes (z D N : ℕ) : Finset ℕ :=
  (triprimeShortPrimeBoxes D N).filter fun b =>
    z ≤ triQ₂ N b ∧ ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ < triQ₂ N b * triL₂ N b

open Classical in
/-- **Sub-Top Short-Prime Triprime Boxes (`z ≤ triQ₂ N b` and `Q₂ * L₂ ≤ ⌊N^{99/100}⌋₊`)**:
Contains all nonempty short-prime boxes with small local product scale `Q₂ * L₂ ≤ ⌊N^{99/100}⌋₊`,
discharged unconditionally in `O(N^{99/100}) = o(W)` without applying the switched sieve. -/
noncomputable def triprimeSubTopBoxes (z D N : ℕ) : Finset ℕ :=
  (triprimeShortPrimeBoxes D N).filter fun b =>
    z ≤ triQ₂ N b ∧ triQ₂ N b * triL₂ N b ≤ ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊

/-- Polynomial-in-`log N` box count `(triprimeTopBandBoxes z D N).card ≤ O((log N)^{38})`. -/
theorem triprimeTopBandBoxes_card_le (z D N : ℕ) :
    (triprimeTopBandBoxes z D N).card ≤
      (Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2 :=
  (Finset.card_filter_le _ _).trans (triprimeShortPrimeBoxes_card_le D N)

/-- Whenever `1 ≤ z` and `triQ₂ N b < z`, `triprimeShortPrimeBoxTriples z N b = ∅`. -/
theorem triprimeShortPrimeBoxTriples_eq_empty_of_lt
    {z N b : ℕ} (hz : 1 ≤ z) (hlt : triQ₂ N b < z) :
    triprimeShortPrimeBoxTriples z N b = ∅ := by
  unfold triprimeShortPrimeBoxTriples
  have hempty :
      (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter Nat.Prime = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q₁ hq₁ _
    rcases Finset.mem_Ioc.mp hq₁ with ⟨hlo, hhi⟩
    have hge : z - 1 ≤ triprimeShortPrimeLo z N b := le_max_left _ _
    omega
  simp [hempty]

/-- Whenever `1 ≤ z` and `triQ₂ N b < z`, `triprimeShortPrimeMainTerm z N b d = 0`. -/
theorem triprimeShortPrimeMainTerm_eq_zero_of_lt
    {z N b : ℕ} (hz : 1 ≤ z) (hlt : triQ₂ N b < z) (d : ℕ) :
    triprimeShortPrimeMainTerm z N b d = 0 := by
  unfold triprimeShortPrimeMainTerm
  have hempty :
      (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
        (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ d) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q₁ hq₁ _
    rcases Finset.mem_Ioc.mp hq₁ with ⟨hlo, hhi⟩
    have hge : z - 1 ≤ triprimeShortPrimeLo z N b := le_max_left _ _
    omega
  simp [hempty]

/-- Whenever `1 ≤ z` and `triQ₂ N b < z`, `triprimeShortPrimeDiscrepancy z N b d = 0`. -/
theorem triprimeShortPrimeDiscrepancy_eq_zero_of_lt
    {z N b : ℕ} (hz : 1 ≤ z) (hlt : triQ₂ N b < z) (d : ℕ) :
    triprimeShortPrimeDiscrepancy z N b d = 0 := by
  unfold triprimeShortPrimeDiscrepancy
  rw [triprimeShortPrimeMainTerm_eq_zero_of_lt hz hlt d, sub_zero]
  refine Finset.sum_eq_zero fun m₂₃ _ => ?_
  have hempty :
      (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
        (fun q₁ => Nat.Prime q₁ ∧ d ∣ (q₁ * m₂₃ - 2)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q₁ hq₁ _
    rcases Finset.mem_Ioc.mp hq₁ with ⟨hlo, hhi⟩
    have hge : z - 1 ≤ triprimeShortPrimeLo z N b := le_max_left _ _
    omega
  simp [hempty]

/-- Every triple `(q₁, q₂, q₃) ∈ triprimeShortPrimeBoxTriples z N b` is an ordered prime triple
with `q₁ * q₂ * q₃ ≤ triQ₂ N b * triL₂ N b` and `1 ≤ q₁ * q₂ * q₃`. -/
private lemma mem_triprimeShortPrimeBoxTriples_props
    {z N b : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ triprimeShortPrimeBoxTriples z N b) :
    Nat.Prime t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2 ∧
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      1 ≤ t.1 * t.2.1 * t.2.2 ∧
      t.1 * t.2.1 * t.2.2 ≤ triQ₂ N b * triL₂ N b ∧
      t.1 ∈ Finset.Ioc (triQ₁ N b) (triQ₂ N b) ∧
      t.2.1 * t.2.2 ∈ Finset.Ioc (triL₁ N b) (triL₂ N b) := by
  unfold triprimeShortPrimeBoxTriples at ht
  rcases Finset.mem_image.mp ht with ⟨⟨q₁, ⟨q₂, q₃⟩⟩, hprod, rfl⟩
  rcases Finset.mem_product.mp hprod with ⟨hq₁_f, hpq_f⟩
  rcases Finset.mem_filter.mp hq₁_f with ⟨hq₁_ioc, hq₁_pr⟩
  rcases Finset.mem_Ioc.mp hq₁_ioc with ⟨hq₁_lo, hq₁_hi⟩
  rcases Finset.mem_filter.mp hpq_f with ⟨hpq_prod, hm_ioc, hQ₂_le_q₂, hq₂₃⟩
  rcases Finset.mem_product.mp hpq_prod with ⟨hq₂_f, hq₃_f⟩
  have hq₂_pr : Nat.Prime q₂ := (Finset.mem_filter.mp hq₂_f).2
  have hq₃_pr : Nat.Prime q₃ := (Finset.mem_filter.mp hq₃_f).2
  have hQ₁_lt : triQ₁ N b < q₁ := lt_of_le_of_lt (le_max_right _ _) hq₁_lo
  have hm_hi : q₂ * q₃ ≤ triL₂ N b := (Finset.mem_Ioc.mp hm_ioc).2
  have hpos : 1 ≤ q₁ * q₂ * q₃ :=
    Nat.mul_pos (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos) hq₃_pr.pos
  have hprod_hi : q₁ * q₂ * q₃ ≤ triQ₂ N b * triL₂ N b := by
    calc q₁ * q₂ * q₃ = q₁ * (q₂ * q₃) := by ring
      _ ≤ triQ₂ N b * triL₂ N b := Nat.mul_le_mul hq₁_hi hm_hi
  exact ⟨hq₁_pr, hq₂_pr, hq₃_pr, hq₁_hi.trans hQ₂_le_q₂, hq₂₃, hpos, hprod_hi,
    Finset.mem_Ioc.mpr ⟨hQ₁_lt, hq₁_hi⟩, hm_ioc⟩

/-- **Unconditional Cardinality Bound `≤ ⌊N^{99/100}⌋₊` on All Sub-Top Box Triples**:
Because `(q₁, q₂, q₃) ↦ q₁ * q₂ * q₃` is strictly injective on ordered prime triples
(`ordered_triprime_unique`) and maps every sub-top box triple into `Icc 1 ⌊N^{99/100}⌋₊`, the
entire union over `triprimeSubTopBoxes z D N` has cardinality at most `⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊`. -/
theorem card_biUnion_triprimeSubTopBoxes_le (z D N : ℕ) :
    ((triprimeSubTopBoxes z D N).biUnion (triprimeShortPrimeBoxTriples z N)).card ≤
      ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ := by
  let U := (triprimeSubTopBoxes z D N).biUnion (triprimeShortPrimeBoxTriples z N)
  let prodMap : ℕ × ℕ × ℕ → ℕ := fun t => t.1 * t.2.1 * t.2.2
  have hinj : Set.InjOn prodMap (U : Set (ℕ × ℕ × ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases Finset.mem_biUnion.mp ht₁ with ⟨b₁, _, h₁⟩
    rcases Finset.mem_biUnion.mp ht₂ with ⟨b₂, _, h₂⟩
    rcases mem_triprimeShortPrimeBoxTriples_props h₁ with
      ⟨hq₁, hq₂, hq₃, hq₁₂, hq₂₃, _, _, _, _⟩
    rcases mem_triprimeShortPrimeBoxTriples_props h₂ with
      ⟨hp₁, hp₂, hp₃, hp₁₂, hp₂₃, _, _, _, _⟩
    rcases ordered_triprime_unique hq₁ hq₂ hq₃ hq₁₂ hq₂₃ hp₁ hp₂ hp₃ hp₁₂ hp₂₃ heq with
      ⟨h1, h2, h3⟩
    rcases t₁ with ⟨a₁, a₂, a₃⟩
    rcases t₂ with ⟨c₁, c₂, c₃⟩
    dsimp at h1 h2 h3
    subst h1 h2 h3
    rfl
  have himg : U.image prodMap ⊆ Finset.Icc 1 ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
    rcases Finset.mem_biUnion.mp ht with ⟨b, hb, htb⟩
    have hb_hi : triQ₂ N b * triL₂ N b ≤ ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ :=
      (Finset.mem_filter.mp hb).2.2
    rcases mem_triprimeShortPrimeBoxTriples_props htb with ⟨_, _, _, _, _, hpos, hle, _, _⟩
    exact Finset.mem_Icc.mpr ⟨hpos, hle.trans hb_hi⟩
  calc
    U.card = (U.image prodMap).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊).card := Finset.card_le_card himg
    _ = ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ := by simp

/-- **Unconditional `o(W)` Discharge of Sub-Top Triprime Boxes**:
`((triprimeSubTopBoxes z D N).biUnion (triprimeShortPrimeBoxTriples z N)).card ≤ N^{99/100} < ε₀ * W`
eventually for every `C₂ > 0` and `ε₀ > 0`. -/
theorem eventually_triprimeSubTopBoxes_triples_card_lt
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) (z D : ℕ → ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (((triprimeSubTopBoxes (z N) (D N) N).biUnion
        (triprimeShortPrimeBoxTriples (z N) N)).card : ℝ) <
        ε₀ * twinSieveScale C₂ N := by
  have hr1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 200 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3,
    hr1.eventually_gt_atTop ((400 : ℝ) ^ 2 / (2 * C₂ * ε₀))] with N hN3 hr_gt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hcard_le :
      (((triprimeSubTopBoxes (z N) (D N) N).biUnion
        (triprimeShortPrimeBoxTriples (z N) N)).card : ℝ) ≤
        (N : ℝ) ^ (99 / 100 : ℝ) :=
    (Nat.cast_le.mpr (card_biUnion_triprimeSubTopBoxes_le (z N) (D N) N)).trans
      (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
  have hlog_le : Real.log (N : ℝ) ≤ 400 * (N : ℝ) ^ (1 / 400 : ℝ) := by
    have hexp := Real.add_one_le_exp (Real.log ((N : ℝ) ^ (1 / 400 : ℝ)))
    rw [Real.exp_log (Real.rpow_pos_of_pos hN_pos _), Real.log_rpow hN_pos] at hexp
    linarith only [hexp]
  have hlog2_le : (Real.log (N : ℝ)) ^ 2 ≤ (400 : ℝ) ^ 2 * (N : ℝ) ^ (1 / 200 : ℝ) := by
    calc (Real.log (N : ℝ)) ^ 2
        ≤ (400 * (N : ℝ) ^ (1 / 400 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_pos.le hlog_le 2
      _ = (400 : ℝ) ^ 2 * ((N : ℝ) ^ (1 / 400 : ℝ)) ^ (2 : ℕ) := by ring
      _ = (400 : ℝ) ^ 2 * (N : ℝ) ^ (1 / 200 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 400 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
            norm_num
  unfold twinSieveScale
  have hlog2_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  have hlt_main : (N : ℝ) ^ (99 / 100 : ℝ) <
      ε₀ * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    rw [mul_div_assoc', lt_div_iff₀ hlog2_pos]
    have hsplit_N : (N : ℝ) =
        (N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      congr 1; norm_num
    have hC_lt : (400 : ℝ) ^ 2 < (2 * C₂ * ε₀) * (N : ℝ) ^ (1 / 200 : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * C₂ * ε₀)).mp hr_gt
      linarith
    calc
      (N : ℝ) ^ (99 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 2
          ≤ (N : ℝ) ^ (99 / 100 : ℝ) * ((400 : ℝ) ^ 2 * (N : ℝ) ^ (1 / 200 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2_le (Real.rpow_nonneg hN_pos.le _)
      _ = (400 : ℝ) ^ 2 * ((N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ)) := by ring
      _ < ((2 * C₂ * ε₀) * (N : ℝ) ^ (1 / 200 : ℝ)) *
            ((N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ)) :=
            mul_lt_mul_of_pos_right hC_lt (by positivity)
      _ = ε₀ * (2 * C₂ *
            ((N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ))) := by
            ring
      _ = ε₀ * (2 * C₂ * (N : ℝ)) := by rw [← hsplit_N]
  exact hcard_le.trans_lt hlt_main

/-- On every `b ∈ triprimeSubTopBoxes z D N`, `0 ≤ triprimeShortPrimeMainTerm z N b d` and
`triprimeShortPrimeMainTerm z N b d ≤ (N : ℝ) ^ (99 / 100 : ℝ) / (Nat.totient d : ℝ)`. -/
theorem triprimeShortPrimeMainTerm_subTop_le
    {z D N b : ℕ} (hb : b ∈ triprimeSubTopBoxes z D N) (d : ℕ) :
    0 ≤ triprimeShortPrimeMainTerm z N b d ∧
      triprimeShortPrimeMainTerm z N b d ≤
        (N : ℝ) ^ (99 / 100 : ℝ) / (Nat.totient d : ℝ) := by
  have hb_hi : triQ₂ N b * triL₂ N b ≤ ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ :=
    (Finset.mem_filter.mp hb).2.2
  unfold triprimeShortPrimeMainTerm
  have hsum_nn :
      0 ≤ ∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d),
            triprimeUpperSemiprimeCoeff N b m₂₃ :=
    Finset.sum_nonneg fun m _ => (triprimeUpperSemiprimeCoeff_bounds N b m).1
  refine ⟨by positivity, ?_⟩
  have hL_le :
      (∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d),
        triprimeUpperSemiprimeCoeff N b m₂₃) ≤ (triL₂ N b : ℝ) := by
    calc
      (∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d),
        triprimeUpperSemiprimeCoeff N b m₂₃)
          ≤ ∑ _m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d),
              (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => (triprimeUpperSemiprimeCoeff_bounds N b m).2
      _ = (((Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d)).card : ℝ) := by
            simp
      _ ≤ ((Finset.Ioc (triL₁ N b) (triL₂ N b)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ ≤ (triL₂ N b : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le (triL₂ N b) (triL₁ N b)
  have hQ_le :
      ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
        (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ d)).card : ℕ) : ℝ) ≤ (triQ₂ N b : ℝ) := by
    calc
      ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
        (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ d)).card : ℕ) : ℝ)
          ≤ ((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ ≤ (triQ₂ N b : ℝ) := by
            rw [Nat.card_Ioc]
            exact_mod_cast Nat.sub_le (triQ₂ N b) (triprimeShortPrimeLo z N b)
  have hprod_le : (triL₂ N b : ℝ) * (triQ₂ N b : ℝ) ≤ (N : ℝ) ^ (99 / 100 : ℝ) := by
    have h1 : ((triQ₂ N b * triL₂ N b : ℕ) : ℝ) ≤ (N : ℝ) ^ (99 / 100 : ℝ) :=
      (Nat.cast_le.mpr hb_hi).trans (Nat.floor_le (by positivity))
    push_cast at h1
    linarith [mul_comm (triQ₂ N b : ℝ) (triL₂ N b : ℝ)]
  calc
    (1 / (Nat.totient d : ℝ)) *
        (∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d),
          triprimeUpperSemiprimeCoeff N b m₂₃) *
        ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
          (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ d)).card : ℕ) : ℝ)
        ≤ (1 / (Nat.totient d : ℝ)) * ((triL₂ N b : ℝ) * (triQ₂ N b : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hL_le hQ_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    _ ≤ (1 / (Nat.totient d : ℝ)) * (N : ℝ) ^ (99 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (N : ℝ) ^ (99 / 100 : ℝ) / (Nat.totient d : ℝ) := one_div_mul_eq_div _ _

/-- **Unconditional Sub-Top Main-Term Bound (`O(B_lam * N^{99/100} * (log N)^{40}) = o(W)`)**:
For any `B_lam`-bounded sieve weight (`|lam d| ≤ B_lam`) up to `D_switch` (`1 ≤ D_switch`), the
`1 / φ(d)` main-term sum over `triprimeSubTopBoxes z D N` is bounded by
`B_lam * #(triprimeSubTopBoxes z D N) * N^{99/100} * (1 + log D_switch)^2`, certifying that
restricting the switched-sieve main term from `triprimeShortPrimeBoxes` to `triprimeTopBandBoxes`
changes it by `o(W)`. -/
theorem abs_sum_triprimeSubTopBoxes_mainTerm_le
    {z D N D_switch : ℕ} (hDs : 1 ≤ D_switch)
    {B_lam : ℝ} (hB_nn : 0 ≤ B_lam) (lam : ℕ → ℝ)
    (hlam : ∀ d ∈ Finset.Icc 1 D_switch, |lam d| ≤ B_lam) :
    |∑ d ∈ Finset.Icc 1 D_switch,
      lam d * ∑ b ∈ triprimeSubTopBoxes z D N, triprimeShortPrimeMainTerm z N b d| ≤
      B_lam * ((triprimeSubTopBoxes z D N).card : ℝ) *
        (N : ℝ) ^ (99 / 100 : ℝ) * (1 + Real.log (D_switch : ℝ)) ^ 2 := by
  have hpt : ∀ d ∈ Finset.Icc 1 D_switch,
      |lam d * ∑ b ∈ triprimeSubTopBoxes z D N, triprimeShortPrimeMainTerm z N b d| ≤
        (B_lam * ((triprimeSubTopBoxes z D N).card : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ)) *
          ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro d hd
    have hsum_nn : 0 ≤ ∑ b ∈ triprimeSubTopBoxes z D N, triprimeShortPrimeMainTerm z N b d :=
      Finset.sum_nonneg fun b hb => (triprimeShortPrimeMainTerm_subTop_le hb d).1
    have hsum_hi :
        (∑ b ∈ triprimeSubTopBoxes z D N, triprimeShortPrimeMainTerm z N b d) ≤
          ((triprimeSubTopBoxes z D N).card : ℝ) *
            ((N : ℝ) ^ (99 / 100 : ℝ) / (Nat.totient d : ℝ)) := by
      calc
        (∑ b ∈ triprimeSubTopBoxes z D N, triprimeShortPrimeMainTerm z N b d)
            ≤ ∑ _b ∈ triprimeSubTopBoxes z D N,
                ((N : ℝ) ^ (99 / 100 : ℝ) / (Nat.totient d : ℝ)) :=
              Finset.sum_le_sum fun b hb => (triprimeShortPrimeMainTerm_subTop_le hb d).2
        _ = ((triprimeSubTopBoxes z D N).card : ℝ) *
              ((N : ℝ) ^ (99 / 100 : ℝ) / (Nat.totient d : ℝ)) := by simp [nsmul_eq_mul]
    rw [abs_mul, abs_of_nonneg hsum_nn]
    calc
      |lam d| * (∑ b ∈ triprimeSubTopBoxes z D N, triprimeShortPrimeMainTerm z N b d)
          ≤ B_lam * (((triprimeSubTopBoxes z D N).card : ℝ) *
              ((N : ℝ) ^ (99 / 100 : ℝ) / (Nat.totient d : ℝ))) :=
            mul_le_mul (hlam d hd) hsum_hi hsum_nn hB_nn
      _ = (B_lam * ((triprimeSubTopBoxes z D N).card : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ)) *
            ((1 : ℝ) / (Nat.totient d : ℝ)) := by ring
  calc
    |∑ d ∈ Finset.Icc 1 D_switch,
        lam d * ∑ b ∈ triprimeSubTopBoxes z D N, triprimeShortPrimeMainTerm z N b d|
        ≤ ∑ d ∈ Finset.Icc 1 D_switch,
            |lam d * ∑ b ∈ triprimeSubTopBoxes z D N, triprimeShortPrimeMainTerm z N b d| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 D_switch,
          (B_lam * ((triprimeSubTopBoxes z D N).card : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ)) *
            ((1 : ℝ) / (Nat.totient d : ℝ)) := Finset.sum_le_sum hpt
    _ = (B_lam * ((triprimeSubTopBoxes z D N).card : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D_switch, (1 : ℝ) / (Nat.totient d : ℝ) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (B_lam * ((triprimeSubTopBoxes z D N).card : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ)) *
          (1 + Real.log (D_switch : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_totient_le hDs) (by positivity)
    _ = B_lam * ((triprimeSubTopBoxes z D N).card : ℝ) *
          (N : ℝ) ^ (99 / 100 : ℝ) * (1 + Real.log (D_switch : ℝ)) ^ 2 := by ring

/-- Exact identity splitting `triprimeShortPrimeMainTerm` across `triprimeTopBandBoxes` and
`triprimeSubTopBoxes` whenever `1 ≤ z` (empty boxes `triQ₂ N b < z` vanish identically). -/
theorem sum_triprimeShortPrimeBoxes_mainTerm_eq_topBand_add_subTop
    {z : ℕ} (hz : 1 ≤ z) (D N d : ℕ) :
    (∑ b ∈ triprimeShortPrimeBoxes D N, triprimeShortPrimeMainTerm z N b d) =
      (∑ b ∈ triprimeTopBandBoxes z D N, triprimeShortPrimeMainTerm z N b d) +
        (∑ b ∈ triprimeSubTopBoxes z D N, triprimeShortPrimeMainTerm z N b d) := by
  classical
  let S_ge := (triprimeShortPrimeBoxes D N).filter fun b => z ≤ triQ₂ N b
  have hge_eq :
      (∑ b ∈ triprimeShortPrimeBoxes D N, triprimeShortPrimeMainTerm z N b d) =
        ∑ b ∈ S_ge, triprimeShortPrimeMainTerm z N b d := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
    have hlt : triQ₂ N b < z := by
      by_contra hge
      exact hnot (Finset.mem_filter.mpr ⟨hb, not_lt.mp hge⟩)
    exact triprimeShortPrimeMainTerm_eq_zero_of_lt hz hlt d
  rw [hge_eq]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S_ge
    (fun b => ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ < triQ₂ N b * triL₂ N b)
    (fun b => triprimeShortPrimeMainTerm z N b d)).symm
  rw [hsplit]
  have hset1 :
      S_ge.filter (fun b => ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ < triQ₂ N b * triL₂ N b) =
        triprimeTopBandBoxes z D N := by
    ext b
    simp only [triprimeTopBandBoxes, S_ge, Finset.mem_filter]
    tauto
  have hset2 :
      S_ge.filter (fun b => ¬ ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ < triQ₂ N b * triL₂ N b) =
        triprimeSubTopBoxes z D N := by
    ext b
    simp only [triprimeSubTopBoxes, S_ge, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hb, hz_le⟩, hnot_lt⟩; exact ⟨hb, hz_le, not_lt.mp hnot_lt⟩
    · rintro ⟨hb, hz_le, hle⟩; exact ⟨⟨hb, hz_le⟩, not_lt.mpr hle⟩
  rw [hset1, hset2]

/-- **Top-Band Switched Linear-Sieve Upper Bound (`lamPlus` Applied Exclusively to `triprimeTopBandBoxes`)**:
For `1 ≤ z`, `1 ≤ D_switch`, and any upper-bound sieve weight `lamPlus : ℕ → ℝ`,
`(siftedTriprimeShifts z D N).card` is bounded by:
1. `triprimeShortPrimeUncovered z D N` (`O(N / (log N)^{16}) = o(W)`),
2. the unsigned triple count of `triprimeSubTopBoxes z D N` (`≤ ⌊N^{99/100}⌋₊ = o(W)`, with **zero**
   sieve weights applied to sub-top boxes!),
3. the `1 / φ(d)` main term over **`triprimeTopBandBoxes z D N`**, and
4. the uncoupled short-prime Type-II discrepancy over **`triprimeTopBandBoxes z D N`** (on 100% of
   which `x_b = triQ₂ N b * triL₂ N b > N^{99/100}`). -/
theorem siftedTriprimeShifts_card_le_topBandMain_add_discrepancy
    {z D N D_switch : ℕ} (hz : 1 ≤ z) (_hDs : 1 ≤ D_switch) (lamPlus : ℕ → ℝ)
    (hnn : ∀ n : ℕ, 1 ≤ n →
      0 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ n then lamPlus d else 0)
    (hprime : ∀ p : ℕ, Nat.Prime p → D < p →
      1 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ p then lamPlus d else 0) :
    ((siftedTriprimeShifts z D N).card : ℝ) ≤
      ((triprimeShortPrimeUncovered z D N).card : ℝ) +
        (((triprimeSubTopBoxes z D N).biUnion (triprimeShortPrimeBoxTriples z N)).card : ℝ) +
        (∑ d ∈ Finset.Icc 1 D_switch,
          lamPlus d *
            ∑ b ∈ triprimeTopBandBoxes z D N, triprimeShortPrimeMainTerm z N b d) +
        (∑ d ∈ Finset.Icc 1 D_switch,
          lamPlus d *
            ∑ b ∈ triprimeTopBandBoxes z D N, triprimeShortPrimeDiscrepancy z N b d) := by
  classical
  let M₃ := orderedTriprimeTriples z D N
  let P₃ := M₃.filter (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))
  let CovAll := (triprimeShortPrimeBoxes D N).biUnion (triprimeShortPrimeBoxTriples z N)
  let CovSub := (triprimeSubTopBoxes z D N).biUnion (triprimeShortPrimeBoxTriples z N)
  let CovTop := (triprimeTopBandBoxes z D N).biUnion (triprimeShortPrimeBoxTriples z N)
  let W (m : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ m then lamPlus d else 0
  have hcov_split : CovAll ⊆ CovSub ∪ CovTop := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨b, hb, htb⟩
    by_cases hlt_z : triQ₂ N b < z
    · rw [triprimeShortPrimeBoxTriples_eq_empty_of_lt hz hlt_z] at htb
      exact absurd htb (Finset.notMem_empty t)
    · have hz_le : z ≤ triQ₂ N b := not_lt.mp hlt_z
      rw [Finset.mem_union]
      by_cases htop : ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ < triQ₂ N b * triL₂ N b
      · right
        exact Finset.mem_biUnion.mpr
          ⟨b, Finset.mem_filter.mpr ⟨hb, hz_le, htop⟩, htb⟩
      · left
        exact Finset.mem_biUnion.mpr
          ⟨b, Finset.mem_filter.mpr ⟨hb, hz_le, not_lt.mp htop⟩, htb⟩
  have hbij_card : (siftedTriprimeShifts z D N).card ≤ P₃.card := by
    have hsurj_img : siftedTriprimeShifts z D N ⊆
        P₃.image (fun t => t.1 * t.2.1 * t.2.2 - 2) := by
      intro p hp
      simp only [siftedTriprimeShifts, siftedTwinCandidates, Finset.mem_filter,
        Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨⟨hDp, hpN⟩, hp_prime, hrough⟩, hΩ3⟩
      rcases exists_ordered_triprime_of_bigOmega_eq_three hrough hΩ3 with
        ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hzq₁, hq₁₂, hq₂₃, hmul⟩
      refine Finset.mem_image.mpr ⟨(q₁, q₂, q₃), ?_, by dsimp; omega⟩
      simp only [P₃, M₃, orderedTriprimeTriples, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_Icc]
      refine ⟨⟨(q₁, q₂), ?_, q₃, ⟨⟨hq₂₃, ?_⟩, hq₃, by dsimp; omega⟩, rfl⟩, ?_⟩
      · simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hq₁_le : q₁ ≤ N + 2 := by
          have : 1 ≤ q₂ * q₃ := Nat.mul_pos hq₂.pos hq₃.pos
          have : q₁ * 1 ≤ q₁ * (q₂ * q₃) := Nat.mul_le_mul_left q₁ this
          rw [← mul_assoc, hmul] at this; omega
        have hq₂_le : q₂ ≤ N + 2 := by
          have : 1 ≤ q₁ * q₃ := Nat.mul_pos hq₁.pos hq₃.pos
          have : 1 * q₂ ≤ (q₁ * q₃) * q₂ := Nat.mul_le_mul_right q₂ this
          have hrew : (q₁ * q₃) * q₂ = q₁ * q₂ * q₃ := by ring
          rw [hrew, hmul] at this; omega
        have hsq : q₁ * q₂ * q₂ ≤ N + 2 := by
          have : q₁ * q₂ * q₂ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) hq₂₃
          omega
        exact ⟨⟨⟨hzq₁, hq₁_le⟩, ⟨le_trans hzq₁ hq₁₂, hq₂_le⟩⟩, hq₁, hq₂, hq₁₂, hsq⟩
      · exact (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁.pos hq₂.pos)).mpr
          (by rw [mul_comm, hmul]; omega)
      · have heq_p : q₁ * q₂ * q₃ - 2 = p := by omega
        rwa [heq_p]
    exact (Finset.card_le_card hsurj_img).trans Finset.card_image_le
  have hP_split :
      P₃.card ≤ (triprimeShortPrimeUncovered z D N).card + CovSub.card + (P₃ ∩ CovTop).card := by
    have hsub_u : P₃ ⊆ (triprimeShortPrimeUncovered z D N ∪ CovSub) ∪ (P₃ ∩ CovTop) := by
      intro t ht
      by_cases hcov : t ∈ CovAll
      · rcases Finset.mem_union.mp (hcov_split hcov) with hsub | htop
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hsub)))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨ht, htop⟩))
      · have hunc : t ∈ triprimeShortPrimeUncovered z D N :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ht).1, hcov⟩
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hunc)))
    calc
      P₃.card ≤ ((triprimeShortPrimeUncovered z D N ∪ CovSub) ∪ (P₃ ∩ CovTop)).card :=
        Finset.card_le_card hsub_u
      _ ≤ (triprimeShortPrimeUncovered z D N ∪ CovSub).card + (P₃ ∩ CovTop).card :=
        Finset.card_union_le _ _
      _ ≤ (triprimeShortPrimeUncovered z D N).card + CovSub.card + (P₃ ∩ CovTop).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hbox_gt_D : ∀ b ∈ triprimeTopBandBoxes z D N, ∀ t ∈ triprimeShortPrimeBoxTriples z N b,
      D + 2 < t.1 * t.2.1 * t.2.2 := by
    intro b hb t ht
    have hb_sp : b ∈ triprimeShortPrimeBoxes D N := (Finset.mem_filter.mp hb).1
    unfold triprimeShortPrimeBoxes triprimeDecoupledBoxes at hb_sp
    have hlow : D + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb_sp).1).2.1
    rcases mem_triprimeShortPrimeBoxTriples_props ht with ⟨_, _, _, _, _, _, _, hq_ioc, hl_ioc⟩
    have hq_gt : triQ₁ N b < t.1 := (Finset.mem_Ioc.mp hq_ioc).1
    have hl_gt : triL₁ N b < t.2.1 * t.2.2 := (Finset.mem_Ioc.mp hl_ioc).1
    calc D + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) := hlow
      _ ≤ (t.2.1 * t.2.2) * t.1 := Nat.mul_le_mul (by omega) (by omega)
      _ = t.1 * t.2.1 * t.2.2 := by ring
  have hcov_sieve :
      ((P₃ ∩ CovTop).card : ℝ) ≤
        ∑ b ∈ triprimeTopBandBoxes z D N,
          ∑ t ∈ triprimeShortPrimeBoxTriples z N b, W (t.1 * t.2.1 * t.2.2 - 2) := by
    have hsub_b : P₃ ∩ CovTop ⊆
        (triprimeTopBandBoxes z D N).biUnion
          (fun b => (triprimeShortPrimeBoxTriples z N b).filter
            (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))) := by
      intro t ht
      rcases Finset.mem_inter.mp ht with ⟨ht_P, ht_cov⟩
      rcases Finset.mem_biUnion.mp ht_cov with ⟨b, hb, htb⟩
      exact Finset.mem_biUnion.mpr
        ⟨b, hb, Finset.mem_filter.mpr ⟨htb, (Finset.mem_filter.mp ht_P).2⟩⟩
    have hcard_b :
        ((P₃ ∩ CovTop).card : ℝ) ≤
          ∑ b ∈ triprimeTopBandBoxes z D N,
            (((triprimeShortPrimeBoxTriples z N b).filter
              (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_b).trans Finset.card_biUnion_le
    refine hcard_b.trans (Finset.sum_le_sum fun b hb => ?_)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_le_sum fun t ht => ?_
    have hgtD : D + 2 < t.1 * t.2.1 * t.2.2 := hbox_gt_D b hb t ht
    by_cases hpr : Nat.Prime (t.1 * t.2.1 * t.2.2 - 2)
    · simp only [hpr, ↓reduceIte]
      exact hprime _ hpr (by omega)
    · simp only [hpr, ↓reduceIte]
      exact hnn _ (by omega)
  have hbox_id : ∀ b ∈ triprimeTopBandBoxes z D N,
      (∑ t ∈ triprimeShortPrimeBoxTriples z N b, W (t.1 * t.2.1 * t.2.2 - 2)) =
        ∑ d ∈ Finset.Icc 1 D_switch,
          lamPlus d *
            (triprimeShortPrimeMainTerm z N b d + triprimeShortPrimeDiscrepancy z N b d) := by
    intro b _
    dsimp [W]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h1 :
        (∑ t ∈ triprimeShortPrimeBoxTriples z N b,
          if d ∣ (t.1 * t.2.1 * t.2.2 - 2) then lamPlus d else 0) =
        lamPlus d *
          (((triprimeShortPrimeBoxTriples z N b).filter
            (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, triprimeShortPrimeBoxTriples_dvd_card_eq_decoupledBilinear]
    unfold triprimeShortPrimeDiscrepancy
    ring
  have hsum_top :
      (∑ b ∈ triprimeTopBandBoxes z D N,
        ∑ t ∈ triprimeShortPrimeBoxTriples z N b, W (t.1 * t.2.1 * t.2.2 - 2)) =
      (∑ d ∈ Finset.Icc 1 D_switch,
        lamPlus d *
          ∑ b ∈ triprimeTopBandBoxes z D N, triprimeShortPrimeMainTerm z N b d) +
      (∑ d ∈ Finset.Icc 1 D_switch,
        lamPlus d *
          ∑ b ∈ triprimeTopBandBoxes z D N, triprimeShortPrimeDiscrepancy z N b d) := by
    rw [Finset.sum_congr rfl hbox_id, Finset.sum_comm]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcard_le :
      ((siftedTriprimeShifts z D N).card : ℝ) ≤
        ((triprimeShortPrimeUncovered z D N).card : ℝ) + (CovSub.card : ℝ) +
          ((P₃ ∩ CovTop).card : ℝ) := by
    exact_mod_cast hbij_card.trans hP_split
  linarith only [hcard_le, hcov_sieve, hsum_top]

/-- **Exact Per-Box Local-Scale Satisfaction of Maynard II Proposition 8.2 / BFI Theorem 1 Across
100% of `triprimeTopBandBoxes` (`x_b = Q₂ * L₂ ∈ (N^{99/100}, N + 2]`, `q₃ = 0`)**:
For every `θ_switch ∈ [54 / 100, 545 / 1000]` and `0 < ε_loc ≤ 1 / 1000`, eventually for **every**
box `b ∈ triprimeTopBandBoxes ⌊N^{27/100}⌋₊ ⌊N^{27/100}⌋₊ N`, in the box's **actual local product
scale** `x_b = (triQ₂ N b * triL₂ N b : ℝ)`, the local short-prime exponent
`ν_b = log(triQ₂ N b) / log(x_b)` lies in `[269 / 1000, 338 / 1000]`, the local switching-level
exponent `θ_b = log(N^{θ_switch}) / log(x_b)` lies in `[53 / 100, 109 / 198]`, and the pure
double-well-factorable split `(ν_b - 2 * ε_loc, θ_b - ν_b + 2 * ε_loc, 0)` satisfies
`MaynardIIConvolutionExponents ε_loc ν_b (ν_b - 2 * ε_loc) (θ_b - ν_b + 2 * ε_loc) 0`. -/
theorem eventually_triprimeTopBandBoxes_localScale_maynardII_doubleFactorable
    {θ_switch ε_loc : ℝ}
    (hθ_lo : 54 / 100 ≤ θ_switch) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε_loc) (hε_hi : ε_loc ≤ 1 / 1000) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        let x_b : ℝ := ((triQ₂ N b * triL₂ N b : ℕ) : ℝ)
        let ν_b : ℝ := Real.log (triQ₂ N b : ℝ) / Real.log x_b
        let θ_b : ℝ := Real.log ((N : ℝ) ^ θ_switch) / Real.log x_b
        (N : ℝ) ^ (99 / 100 : ℝ) < x_b ∧
          x_b ≤ (N : ℝ) + 2 ∧
          269 / 1000 ≤ ν_b ∧ ν_b ≤ 338 / 1000 ∧
          (ν_b - 2 * ε_loc) + (θ_b - ν_b + 2 * ε_loc) + 0 = θ_b ∧
          MaynardIIConvolutionExponents ε_loc ν_b
            (ν_b - 2 * ε_loc) (θ_b - ν_b + 2 * ε_loc) 0 := by
  have hr_tiny : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop
  have hr_386 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (386 / 100000 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 386 / 100000)).comp tendsto_natCast_atTop_atTop
  have hr_54 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 53 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 53)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16,
    hr_tiny.eventually_ge_atTop 4,
    hr_386.eventually_ge_atTop 2,
    hr_54.eventually_ge_atTop 2]
    with N hN16 hr1000 hr386 hr53 b hb
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set x_b : ℝ := ((triQ₂ N b * triL₂ N b : ℕ) : ℝ)
  set ν_b : ℝ := Real.log (triQ₂ N b : ℝ) / Real.log x_b
  set θ_b : ℝ := Real.log ((N : ℝ) ^ θ_switch) / Real.log x_b
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN16
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  rcases Finset.mem_filter.mp hb with ⟨hb_sp, hz_le_Q₂, hfl_lt_xb⟩
  have hcube_le : ((triQ₂ N b : ℝ)) ^ 3 ≤ (N : ℝ) + 2 := by
    exact_mod_cast triprimeShortPrimeBoxes_triQ₂_cube_le hb_sp
  have hxb_hi : x_b ≤ (N : ℝ) + 2 := by
    unfold triprimeShortPrimeBoxes triprimeDecoupledBoxes at hb_sp
    have hhi_nat : triL₂ N b * triQ₂ N b ≤ N + 2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb_sp).1).2.2
    have hhi_r : ((triL₂ N b * triQ₂ N b : ℕ) : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hhi_nat
    dsimp [x_b]
    rwa [mul_comm (triQ₂ N b) (triL₂ N b)]
  have hxb_lo : (N : ℝ) ^ (99 / 100 : ℝ) < x_b := by
    have hlt_fl : (N : ℝ) ^ (99 / 100 : ℝ) < (⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hfl1_nat : ⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ + 1 ≤ triQ₂ N b * triL₂ N b := hfl_lt_xb
    have hfl1_le : (⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ : ℝ) + 1 ≤ x_b := by
      dsimp [x_b]; exact_mod_cast hfl1_nat
    linarith only [hlt_fl, hfl1_le]
  have h1_lt_xb : (1 : ℝ) < x_b := by
    have h1_lt_N99 : (1 : ℝ) < (N : ℝ) ^ (99 / 100 : ℝ) :=
      Real.one_lt_rpow (by linarith) (by norm_num)
    exact lt_trans h1_lt_N99 hxb_lo
  have hlog_xb_pos : 0 < Real.log x_b := Real.log_pos h1_lt_xb
  have hlog_xb_lo : (99 / 100 : ℝ) * Real.log (N : ℝ) < Real.log x_b := by
    have := Real.log_lt_log (Real.rpow_pos_of_pos hN_pos _) hxb_lo
    rwa [Real.log_rpow hN_pos] at this
  have h2N : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
  -- Lower bound `ν_b ≥ 269 / 1000`:
  have hν_lo : 269 / 1000 ≤ ν_b := by
    dsimp [ν_b]
    rw [le_div_iff₀ hlog_xb_pos]
    -- Show `(N + 2)^{269/1000} ≤ z ≤ triQ₂ N b`:
    have hz_ge : (2 : ℝ) * (N : ℝ) ^ (269 / 1000 : ℝ) ≤ (z : ℝ) := by
      have hfl : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (z : ℝ) := Nat.sub_one_lt_floor _
      have hsplit : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (269 / 1000 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have h269_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (269 / 1000 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith only [hfl, hsplit, h269_ge1, hr1000]
    have hxb_rpow_le : x_b ^ (269 / 1000 : ℝ) ≤ (triQ₂ N b : ℝ) := by
      have h1 : x_b ^ (269 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (269 / 1000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (hxb_hi.trans h2N) (by norm_num)
      have h2 : (2 * (N : ℝ)) ^ (269 / 1000 : ℝ) ≤ (2 : ℝ) * (N : ℝ) ^ (269 / 1000 : ℝ) := by
        rw [Real.mul_rpow zero_le_two hN_pos.le]
        have h2_le : (2 : ℝ) ^ (269 / 1000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h2_le
        exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hN_pos.le _)
      exact (h1.trans h2).trans (hz_ge.trans (Nat.cast_le.mpr hz_le_Q₂))
    have hlog_cmp := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hxb_rpow_le
    rwa [Real.log_rpow (by positivity)] at hlog_cmp
  -- Upper bound `ν_b ≤ 338 / 1000`:
  have hν_hi : ν_b ≤ 338 / 1000 := by
    dsimp [ν_b]
    rw [div_le_iff₀ hlog_xb_pos]
    -- Show `(triQ₂ N b : ℝ)^3 ≤ 2 * N ≤ N^{1 + 386/100000} = (N^{99/100})^{3 * 338 / 1000} < x_b^{3 * 338 / 1000}`:
    have hQ₂_pos : (0 : ℝ) < (triQ₂ N b : ℝ) := by
      have hz_pos : 1 ≤ z := by
        have h1_le : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) := by
          push_cast
          exact Real.one_le_rpow (by linarith : (1 : ℝ) ≤ (N : ℝ))
            (by norm_num : (0 : ℝ) ≤ 27 / 100)
        exact Nat.le_floor h1_le
      exact Nat.cast_pos.mpr (le_trans hz_pos hz_le_Q₂)
    have h3_le : (triQ₂ N b : ℝ) ^ 3 ≤ (x_b ^ (338 / 1000 : ℝ)) ^ (3 : ℕ) := by
      have hrpow_N : ((N : ℝ) ^ (99 / 100 : ℝ)) ^ (1014 / 1000 : ℝ) =
          (N : ℝ) ^ (386 / 100000 : ℝ) * (N : ℝ) := by
        rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add_one hN_pos.ne']
        congr 1; norm_num
      have hxb_pow :
          (((N : ℝ) ^ (99 / 100 : ℝ)) ^ (1014 / 1000 : ℝ)) ≤
            (x_b ^ (338 / 1000 : ℝ)) ^ (3 : ℕ) := by
        have hxb_eq : (x_b ^ (338 / 1000 : ℝ)) ^ (3 : ℕ) = x_b ^ (1014 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast (x_b ^ (338 / 1000 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        rw [hxb_eq]
        exact Real.rpow_le_rpow (by positivity) hxb_lo.le (by norm_num)
      calc (triQ₂ N b : ℝ) ^ 3
          ≤ (N : ℝ) + 2 := hcube_le
        _ ≤ 2 * (N : ℝ) := h2N
        _ ≤ (N : ℝ) ^ (386 / 100000 : ℝ) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hr386 hN_pos.le
        _ = ((N : ℝ) ^ (99 / 100 : ℝ)) ^ (1014 / 1000 : ℝ) := hrpow_N.symm
        _ ≤ (x_b ^ (338 / 1000 : ℝ)) ^ (3 : ℕ) := hxb_pow
    have hlog3 := Real.log_le_log (pow_pos hQ₂_pos 3) h3_le
    rw [Real.log_pow, Real.log_pow, Real.log_rpow (by positivity)] at hlog3
    push_cast at hlog3
    linarith only [hlog3]
  -- Bounds on `θ_b ∈ [53 / 100, 109 / 198]`:
  have hθb_hi : θ_b < 109 / 198 := by
    dsimp [θ_b]
    rw [Real.log_rpow hN_pos, div_lt_iff₀ hlog_xb_pos]
    have h1 : θ_switch * Real.log (N : ℝ) ≤ (545 / 1000 : ℝ) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hθ_hi hlogN_pos.le
    have h2 : (545 / 1000 : ℝ) * Real.log (N : ℝ) =
        (109 / 198 : ℝ) * ((99 / 100 : ℝ) * Real.log (N : ℝ)) := by ring
    have h3 : (109 / 198 : ℝ) * ((99 / 100 : ℝ) * Real.log (N : ℝ)) <
        (109 / 198 : ℝ) * Real.log x_b :=
      mul_lt_mul_of_pos_left hlog_xb_lo (by norm_num)
    linarith only [h1, h2, h3]
  have hθb_lo : 53 / 100 ≤ θ_b := by
    dsimp [θ_b]
    rw [Real.log_rpow hN_pos, le_div_iff₀ hlog_xb_pos]
    have hxb_le_N54 : x_b ≤ (N : ℝ) ^ (54 / 53 : ℝ) := by
      have hsplit : (N : ℝ) ^ (54 / 53 : ℝ) = (N : ℝ) ^ (1 / 53 : ℝ) * (N : ℝ) := by
        rw [← Real.rpow_add_one hN_pos.ne']; congr 1; norm_num
      calc x_b ≤ 2 * (N : ℝ) := hxb_hi.trans h2N
        _ ≤ (N : ℝ) ^ (1 / 53 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hr53 hN_pos.le
        _ = (N : ℝ) ^ (54 / 53 : ℝ) := hsplit.symm
    have hlog_xb_hi : Real.log x_b ≤ (54 / 53 : ℝ) * Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) hxb_le_N54
      rwa [Real.log_rpow hN_pos] at this
    have h1 : (53 / 100 : ℝ) * Real.log x_b ≤ (54 / 100 : ℝ) * Real.log (N : ℝ) := by
      nlinarith only [hlog_xb_hi]
    have h2 : (54 / 100 : ℝ) * Real.log (N : ℝ) ≤ θ_switch * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hθ_lo hlogN_pos.le
    linarith only [h1, h2]
  refine ⟨hxb_lo, hxb_hi, hν_lo, hν_hi, by ring, ?_⟩
  unfold MaynardIIConvolutionExponents
  refine ⟨by linarith, by linarith, le_rfl, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Part 3: Unconditional Box-and-Modulus Weighted Two-Point Type-II Dispersion -/

open Classical in
/-- **Global Box-and-Modulus Weighted 2-Point Constant-Shift Progression Correlation Sum**:
Aggregates `positiveShiftTwoPointAbsSum` across all long-inner-sum sub-BV boxes
`b ∈ subBVLongInnerFineBoxes N` (`concreteU₂ N b ≤ concreteV₂ N b`) and all squarefree `< z`-smooth
odd moduli `e ∈ smoothShortOddModuli z E₀` with weight `e / ΔU_b` (equivalent to weighting the
dimensionless 2-point correlation ratio `e^2 * positiveShiftTwoPointAbsSum / ((ΔU_b)^2 * ΔV_b)` by
the box-and-modulus harmonic area `(ΔU_b * ΔV_b) / e`). -/
noncomputable def weightedLongInnerTwoPointSum (z E₀ N : ℕ) : ℝ :=
  ∑ b ∈ subBVLongInnerFineBoxes N,
    ∑ e ∈ smoothShortOddModuli z E₀,
      ((e : ℝ) / ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
        positiveShiftTwoPointAbsSum
          (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e

/-- Unconditional nonnegativity `0 ≤ weightedLongInnerTwoPointSum z E₀ N`. -/
theorem weightedLongInnerTwoPointSum_nonneg (z E₀ N : ℕ) :
    0 ≤ weightedLongInnerTwoPointSum z E₀ N := by
  classical
  unfold weightedLongInnerTwoPointSum
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  unfold positiveShiftTwoPointAbsSum
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- **Pointwise-to-Weighted Implication**:
Any pointwise `(b, e)` bound `positiveShiftTwoPointAbsSum ≤ η₂ * ((ΔU_b)^2 * ΔV_b) / e^2` across
`b ∈ subBVLongInnerFineBoxes N` and `e ∈ smoothShortOddModuli z E₀` (`1 ≤ E₀`) implies
`weightedLongInnerTwoPointSum z E₀ N ≤ η₂ * (∑_{b ∈ subBVFineBoxes N} ΔU_b * ΔV_b) * (1 + log E₀)`
— certifying that the global weighted average hypothesis is strictly weaker than the uniform
per-box, per-modulus hypothesis. -/
theorem weightedLongInnerTwoPointSum_le_of_pointwise
    {z E₀ N : ℕ} (hE₀ : 1 ≤ E₀) {η₂ : ℝ} (hη₂ : 0 ≤ η₂)
    (hpt : ∀ b ∈ subBVLongInnerFineBoxes N,
      ∀ e ∈ smoothShortOddModuli z E₀,
        positiveShiftTwoPointAbsSum
          (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
          η₂ * (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ) ^ 2) :
    weightedLongInnerTwoPointSum z E₀ N ≤
      η₂ *
        (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
        (1 + Real.log (E₀ : ℝ)) := by
  classical
  unfold weightedLongInnerTwoPointSum
  have hsub_E : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ :=
    (smoothShortOddModuli_subset_shortOddModuli z E₀).trans (Finset.filter_subset _ _)
  have hsub_B : subBVLongInnerFineBoxes N ⊆ subBVFineBoxes N := Finset.filter_subset _ _
  have hbox_le : ∀ b ∈ subBVLongInnerFineBoxes N,
      (∑ e ∈ smoothShortOddModuli z E₀,
        ((e : ℝ) / ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
          positiveShiftTwoPointAbsSum
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e) ≤
      (η₂ * (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) * (1 + Real.log (E₀ : ℝ)) := by
    intro b hb
    set ΔU : ℝ := ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)
    set ΔV : ℝ := ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)
    by_cases hΔU0 : ΔU = 0
    · have hzero :
          (∑ e ∈ smoothShortOddModuli z E₀,
            ((e : ℝ) / ΔU) *
              positiveShiftTwoPointAbsSum
                (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e) = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [hΔU0, div_zero, zero_mul]
      rw [hzero]
      have h1log_nn : 0 ≤ 1 + Real.log (E₀ : ℝ) :=
        add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀))
      positivity
    · have he_le : ∀ e ∈ smoothShortOddModuli z E₀,
          ((e : ℝ) / ΔU) *
            positiveShiftTwoPointAbsSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
          (η₂ * (ΔU * ΔV)) * ((1 : ℝ) / (e : ℝ)) := by
        intro e he
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp (hsub_E he)).1
        have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
        calc
          ((e : ℝ) / ΔU) *
              positiveShiftTwoPointAbsSum
                (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e
              ≤ ((e : ℝ) / ΔU) * (η₂ * (ΔU ^ 2 * ΔV) / (e : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left (hpt b hb e he)
                  (div_nonneg he_pos.le (Nat.cast_nonneg _))
          _ = (η₂ * (ΔU * ΔV)) * ((1 : ℝ) / (e : ℝ)) := by
                field_simp [hΔU0, he_pos.ne']
      calc
        (∑ e ∈ smoothShortOddModuli z E₀,
          ((e : ℝ) / ΔU) *
            positiveShiftTwoPointAbsSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e)
            ≤ ∑ e ∈ smoothShortOddModuli z E₀, (η₂ * (ΔU * ΔV)) * ((1 : ℝ) / (e : ℝ)) :=
              Finset.sum_le_sum he_le
        _ ≤ ∑ e ∈ Finset.Icc 1 E₀, (η₂ * (ΔU * ΔV)) * ((1 : ℝ) / (e : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_E (fun _ _ _ => by positivity)
        _ = (η₂ * (ΔU * ΔV)) * ∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (η₂ * (ΔU * ΔV)) * (1 + Real.log (E₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonicSum_Icc_le_one_add_log hE₀) (by positivity)
  have h1log_nn : 0 ≤ 1 + Real.log (E₀ : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀))
  calc
    (∑ b ∈ subBVLongInnerFineBoxes N,
      ∑ e ∈ smoothShortOddModuli z E₀,
        ((e : ℝ) / ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
          positiveShiftTwoPointAbsSum
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e)
        ≤ ∑ b ∈ subBVLongInnerFineBoxes N,
            (η₂ * (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) * (1 + Real.log (E₀ : ℝ)) :=
          Finset.sum_le_sum hbox_le
    _ ≤ ∑ b ∈ subBVFineBoxes N,
          (η₂ * (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) * (1 + Real.log (E₀ : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_B (fun _ _ _ => by positivity)
    _ = η₂ *
          (∑ b ∈ subBVFineBoxes N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (1 + Real.log (E₀ : ℝ)) := by
          simp_rw [mul_assoc η₂ _ (1 + Real.log (E₀ : ℝ)), ← Finset.mul_sum,
            ← Finset.sum_mul]

/-- **Unconditional Trivial Scale Calibration of `weightedLongInnerTwoPointSum`**:
Eventually `weightedLongInnerTwoPointSum ⌊N^{27/100}⌋₊ (R_scale (10/100) N) N ≤ 4 * N * (1 + log N)^2`,
certifying that `weightedLongInnerTwoPointSum ≤ C_avg * N / (1 + log N)^21` represents an exact
`(1 + log N)^{-23}` average saving across all boxes and moduli. -/
theorem eventually_weightedLongInnerTwoPointSum_le_trivial :
    ∀ᶠ N : ℕ in Filter.atTop,
      weightedLongInnerTwoPointSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
        (R_scale (10 / 100) N) N ≤
        4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_subBVFineBoxes_mass,
    eventually_subBVFineBoxes_fine] with N hN1 hmass hfine
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  have hE₀1 : 1 ≤ E₀ := one_le_R_scale (10 / 100) N
  have hpt : ∀ b ∈ subBVLongInnerFineBoxes N,
      ∀ e ∈ smoothShortOddModuli z E₀,
        positiveShiftTwoPointAbsSum
          (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
          4 * (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ) ^ 2 := by
    intro b hb e he
    have hb_all : b ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb).1
    have hR_le_V : E₀ ≤ concreteV₂ N b - concreteV₁ N b :=
      (hfine b hb_all).2.2.2.2.2.2.2.2.2.1
    have he_sh := smoothShortOddModuli_subset_shortOddModuli z E₀ he
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_sh).1 with ⟨he1, heE₀⟩
    exact positiveShiftTwoPointAbsSum_le_trivial he1 (le_trans heE₀ hR_le_V)
  have h1 := weightedLongInnerTwoPointSum_le_of_pointwise hE₀1 (by norm_num : (0 : ℝ) ≤ 4) hpt
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have h1logN_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg hN1_r)
  have hE₀_le_N : (E₀ : ℝ) ≤ (N : ℝ) := by
    unfold E₀ R_scale
    have hfl : ((⌊(N : ℝ) ^ (10 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
      (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)).trans_eq (Real.rpow_one _))
    push_cast
    exact max_le hN1_r hfl
  have h1logE_le : 1 + Real.log (E₀ : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_le_log (Nat.cast_pos.mpr hE₀1) hE₀_le_N
    linarith
  have hm1 :
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    simpa using hmass
  have h1logE_nn : (0 : ℝ) ≤ 1 + Real.log (E₀ : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀1))
  calc
    weightedLongInnerTwoPointSum z E₀ N
        ≤ 4 *
            (∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
            (1 + Real.log (E₀ : ℝ)) := h1
    _ ≤ 4 * ((N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + Real.log (N : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hm1 (by norm_num)) h1logE_le h1logE_nn ?_
          positivity
    _ = 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by ring

private theorem sum_unitResiduesMod_vaughanAlpha_sq_le_Ioc'
    (V₀ U₁ U₂ e : ℕ) :
    (∑ a ∈ unitResiduesMod e,
      ∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2) ≤
      ∑ u ∈ Finset.Ioc U₁ U₂, (vaughanAlpha V₀ u) ^ 2 := by
  have hdisj : (unitResiduesMod e : Set ℕ).PairwiseDisjoint
      (fun a => residueFiber (Finset.Ioc U₁ U₂) e a) := by
    intro a₁ _ a₂ _ hne s hs₁ hs₂ u hu
    have h1 := (Finset.mem_filter.mp (hs₁ hu)).2
    have h2 := (Finset.mem_filter.mp (hs₂ hu)).2
    exact absurd (h1.symm.trans h2) hne
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro u hu
  rcases Finset.mem_biUnion.mp hu with ⟨a, _, hua⟩
  exact (Finset.mem_filter.mp hua).1

/-- **Box-and-Modulus Weighted Subdivision-Free Type-II Bilinear Dispersion**:
Upgrades `abs_vaughanTypeIISmoothBoxFiberSum_le_subdivisionFree` from a uniform constant `η₄` to an
arbitrary per-`(b, e)` nonnegative factor `η_loc b e`, bounding the entire off-diagonal Type-II sum
via double Cauchy–Schwarz across `(b, e) ∈ B ×ˢ smoothShortOddModuli z E₀` in terms of the single
global weighted sum `∑ b ∈ B, ∑ e ∈ smoothShortOddModuli z E₀, η_loc b e * (ΔU_b * ΔV_b / e)`. -/
theorem abs_vaughanTypeIISmoothBoxFiberSum_le_of_weightedFourthMoment
    (B : Finset ℕ) {z E₀ U₀ V₀ D N : ℕ}
    (hN : 1 ≤ N) (hE₀ : 1 ≤ E₀)
    (U₁ U₂ V₁ V₂ : ℕ → ℕ)
    (hbox_sub : ∀ b ∈ B, typeIIBox U₁ U₂ V₁ V₂ b ⊆ typeIIHyperbolaSet U₀ V₀ D N)
    (hbox_disj : (B : Set ℕ).PairwiseDisjoint (typeIIBox U₁ U₂ V₁ V₂))
    (hbox : ∀ b ∈ B,
      1 ≤ U₂ b ∧ 2 ≤ V₂ b ∧ V₁ b ≤ V₂ b ∧ E₀ ≤ V₂ b - V₁ b)
    (η_loc : ℕ → ℕ → ℝ)
    (hη_nn : ∀ b ∈ B, ∀ e ∈ smoothShortOddModuli z E₀, 0 ≤ η_loc b e)
    (havg : ∀ b ∈ B, ∀ e ∈ smoothShortOddModuli z E₀,
      (∑ a ∈ unitResiduesMod e,
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
          (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))) ≤
        η_loc b e * (((U₂ b - U₁ b : ℕ) : ℝ) ^ 2 * ((V₂ b - V₁ b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) :
    |vaughanTypeIISmoothBoxFiberSum z E₀ U₀ V₀ B U₁ U₂ V₁ V₂| ≤
      (∑ b ∈ B,
        4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
          Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) +
      4 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
        Real.sqrt (1 + Real.log (E₀ : ℝ)) *
        Real.sqrt (Real.sqrt
          ((∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) *
            (1 + Real.log (E₀ : ℝ)))) *
        Real.sqrt (Real.sqrt
          (∑ b ∈ B, ∑ e ∈ smoothShortOddModuli z E₀,
            η_loc b e *
              ((((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) / (e : ℝ)))) := by
  classical
  unfold vaughanTypeIISmoothBoxFiberSum
  let E_set := smoothShortOddModuli z E₀
  let dom := B.sigma fun _b => E_set.sigma fun e => unitResiduesMod e
  let enc : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun x => encodeFiberIdx x.1 x.2.1 x.2.2
  have hinj : Set.InjOn enc (dom : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)) := by
    rintro ⟨b₁, e₁, a₁⟩ _ ⟨b₂, e₂, a₂⟩ _ heq
    have h := congrArg decodeFiberIdx heq
    simp only [enc, decodeFiberIdx_encodeFiberIdx] at h
    rcases Prod.mk.inj h with ⟨hb, h2⟩
    rcases Prod.mk.inj h2 with ⟨he, ha⟩
    subst hb he ha
    rfl
  have hstep_abs :
      |∑ j ∈ smoothShortFiberSet B z E₀,
        ((ArithmeticFunction.moebius (decodeFiberIdx j).2.1 : ℝ) /
          Real.log (((U₂ (decodeFiberIdx j).1 * V₂ (decodeFiberIdx j).1 : ℕ)) : ℝ)) *
          bilinearCorrelation
            (shortModulusUFiber U₁ U₂ j) (shortModulusVFiber V₁ V₂ j)
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
        ∑ b ∈ B, ∑ e ∈ E_set, ∑ a ∈ unitResiduesMod e,
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
            |bilinearCorrelation
              (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
              (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
              (vaughanAlpha V₀) (vaughanBeta U₀)
              (fun n => (liouvilleSign (n + 2) : ℝ))| := by
    change |∑ j ∈ dom.image enc, _| ≤ _
    rw [Finset.sum_image hinj, Finset.sum_sigma]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
    rw [Finset.sum_sigma]
    rcases hbox b hb with ⟨hU₂, hV₂, _, _⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    simp only [enc, shortModulusUFiber, shortModulusVFiber, decodeFiberIdx_encodeFiberIdx]
    have hlog_pos : 0 < Real.log ((U₂ b * V₂ b : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < U₂ b * V₂ b by nlinarith))
    rw [abs_mul, abs_div, abs_of_pos hlog_pos]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact div_le_div_of_nonneg_right (by simpa using abs_moebius_cast_le_one e) hlog_pos.le
  let Sα : ℕ → ℝ := fun b => ∑ u ∈ Finset.Ioc (U₁ b) (U₂ b), (vaughanAlpha V₀ u) ^ 2
  have hSα_nn : ∀ b, 0 ≤ Sα b := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsub_Icc : E_set ⊆ Finset.Icc 1 E₀ :=
    (smoothShortOddModuli_subset_shortOddModuli z E₀).trans (Finset.filter_subset _ _)
  -- Per-`(b, e)` bound:
  have hbe_bound : ∀ b ∈ B, ∀ e ∈ E_set,
      (∑ a ∈ unitResiduesMod e,
        (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
          |bilinearCorrelation
            (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
            (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
      (2 * ((V₂ b - V₁ b : ℕ) : ℝ) * Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) *
        ((1 : ℝ) / Real.sqrt (e : ℝ)) +
      2 * (Real.sqrt ((Sα b * ((V₂ b - V₁ b : ℕ) : ℝ)) / (e : ℝ)) *
        (Real.sqrt (Real.sqrt (η_loc b e)) *
          Real.sqrt ((((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) / (e : ℝ)))) := by
    intro b hb e he_sm
    rcases hbox b hb with ⟨hU₂, hV₂, _, hEV⟩
    let ΔU : ℝ := ((U₂ b - U₁ b : ℕ) : ℝ)
    let ΔV : ℝ := ((V₂ b - V₁ b : ℕ) : ℝ)
    let L3 : ℝ := (1 + Real.log (U₂ b : ℝ)) ^ 3
    have hΔU_nn : 0 ≤ ΔU := Nat.cast_nonneg _
    have hΔV_nn : 0 ≤ ΔV := Nat.cast_nonneg _
    have hlogV_pos : 0 < Real.log (V₂ b : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < V₂ b by omega))
    have hlog_le : Real.log (V₂ b : ℝ) ≤ Real.log ((U₂ b * V₂ b : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_left (V₂ b) hU₂))
    have hlogUV_pos : 0 < Real.log ((U₂ b * V₂ b : ℕ) : ℝ) := lt_of_lt_of_le hlogV_pos hlog_le
    rcases Finset.mem_Icc.mp (hsub_Icc he_sm) with ⟨he1, heE₀⟩
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    let A : ℕ → ℝ := fun a =>
      ∑ u ∈ residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a, (vaughanAlpha V₀ u) ^ 2
    let Q : ℕ → ℝ := fun a =>
      fourthMomentProgressionOffDiag
        (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
        (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
    have hA_nn : ∀ a, 0 ≤ A a := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hQ_nn : ∀ a, 0 ≤ Q a := fun _ => fourthMomentProgressionOffDiag_nonneg _ _
    have hpt_a : ∀ a ∈ unitResiduesMod e,
        (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
          |bilinearCorrelation
            (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
            (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
          ((2 * ΔV) / (e : ℝ)) * Real.sqrt (A a) +
            Real.sqrt ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by
      intro a ha_mem
      let U_a := residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a
      let V_a := residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)
      let B_a : ℝ := ∑ v ∈ V_a, (vaughanBeta U₀ v) ^ 2
      have ha_cop : Nat.Coprime a e := (Finset.mem_filter.mp ha_mem).2
      have hp_lt : partnerModTwo e a < e := partnerModTwo_lt he1 ha_cop
      have hU_pos : ∀ u ∈ U_a, 1 ≤ u := fun u hu => by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1; omega
      have hdisp := abs_bilinearShiftedLiouville_le_l2_diag_add_fourthMoment
        U_a V_a (vaughanAlpha V₀) (vaughanBeta U₀) hU_pos
      have hB_le : B_a ≤ (Real.log (V₂ b : ℝ)) ^ 2 * (V_a.card : ℝ) := by
        calc
          B_a ≤ ∑ _v ∈ V_a, (Real.log (V₂ b : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun v hv => ?_
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1 with ⟨_, hv_hi⟩
            have habs : |vaughanBeta U₀ v| ≤ Real.log (V₂ b : ℝ) :=
              (abs_vaughanBeta_le_log U₀ v).trans
                (Real.log_le_log (by exact_mod_cast (show 0 < v by omega)) (Nat.cast_le.mpr hv_hi))
            have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rwa [sq_abs] at hsq
          _ = (Real.log (V₂ b : ℝ)) ^ 2 * (V_a.card : ℝ) := by simp [mul_comm]
      have hVa_le : (V_a.card : ℝ) ≤ (2 * ΔV) / (e : ℝ) := by
        have hcb := (card_residueFiber_Ioc_bounds (V₁ b) (V₂ b) he1 hp_lt).2
        have hdiv_le : (((V₂ b - V₁ b) / e : ℕ) : ℝ) ≤ ΔV / (e : ℝ) := by
          dsimp [ΔV]; rw [le_div_iff₀ he_pos]; exact_mod_cast Nat.div_mul_le_self (V₂ b - V₁ b) e
        have h1_le : (1 : ℝ) ≤ ΔV / (e : ℝ) := by
          dsimp [ΔV]; rw [le_div_iff₀ he_pos, one_mul]; exact Nat.cast_le.mpr (heE₀.trans hEV)
        have hcb_r : (V_a.card : ℝ) ≤ (((V₂ b - V₁ b) / e : ℕ) : ℝ) + 1 := by exact_mod_cast hcb
        linarith [show (2 * ΔV) / (e : ℝ) = ΔV / (e : ℝ) + ΔV / (e : ℝ) by ring]
      have hsqrt_AB :
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a) ≤
            Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ) := by
        have h1 : Real.sqrt (A a * B_a) ≤
            Real.log (V₂ b : ℝ) * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) := by
          calc
            Real.sqrt (A a * B_a)
                ≤ Real.sqrt (A a * ((Real.log (V₂ b : ℝ)) ^ 2 * (V_a.card : ℝ))) :=
                  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB_le (hA_nn a))
            _ = Real.sqrt ((Real.log (V₂ b : ℝ)) ^ 2 * (A a * (V_a.card : ℝ))) := by ring_nf
            _ = Real.log (V₂ b : ℝ) * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlogV_pos.le,
                    Real.sqrt_mul (hA_nn a)]
        have hrat : Real.log (V₂ b : ℝ) / Real.log ((U₂ b * V₂ b : ℕ) : ℝ) ≤ 1 :=
          (div_le_one hlogUV_pos).mpr hlog_le
        calc
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a)
              ≤ (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
                  (Real.log (V₂ b : ℝ) * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (Real.log (V₂ b : ℝ) / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
                (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) := by ring
          _ ≤ 1 * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ) := one_mul _
      have hdiag :
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a * (V_a.card : ℝ)) ≤
            ((2 * ΔV) / (e : ℝ)) * Real.sqrt (A a) := by
        rw [Real.sqrt_mul (mul_nonneg (hA_nn a) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
          ← mul_assoc]
        calc
          ((1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a)) *
              Real.sqrt (V_a.card : ℝ)
              ≤ (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) * Real.sqrt (V_a.card : ℝ) :=
                mul_le_mul_of_nonneg_right hsqrt_AB (Real.sqrt_nonneg _)
          _ = (V_a.card : ℝ) * Real.sqrt (A a) := by
                rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
          _ ≤ ((2 * ΔV) / (e : ℝ)) * Real.sqrt (A a) :=
                mul_le_mul_of_nonneg_right hVa_le (Real.sqrt_nonneg _)
      have hoff :
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
              (Real.sqrt (A a * B_a) * Real.sqrt (Real.sqrt (Q a))) ≤
            Real.sqrt ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by
        rw [← mul_assoc]
        calc
          ((1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a)) *
              Real.sqrt (Real.sqrt (Q a))
              ≤ (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) * Real.sqrt (Real.sqrt (Q a)) :=
                mul_le_mul_of_nonneg_right hsqrt_AB (Real.sqrt_nonneg _)
          _ = Real.sqrt (V_a.card : ℝ) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by ring
          _ ≤ Real.sqrt ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hVa_le) (by positivity)
      have hmul_disp := mul_le_mul_of_nonneg_left hdisp
        (by positivity : 0 ≤ (1 : ℝ) / Real.log ((U₂ b * V₂ b : ℕ) : ℝ))
      rw [mul_add] at hmul_disp
      exact hmul_disp.trans (add_le_add hdiag hoff)
    have hcard_le_e : ((unitResiduesMod e).card : ℝ) ≤ (e : ℝ) := by
      have hsub : unitResiduesMod e ⊆ Finset.range e := Finset.filter_subset _ _
      exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))
    have hsum_A_U₂ : (∑ a ∈ unitResiduesMod e, A a) ≤ (U₂ b : ℝ) * L3 :=
      sum_unitResiduesMod_vaughanAlpha_sq_le V₀ (U₁ b) (U₂ b) e hU₂
    have hsum_A_Ioc : (∑ a ∈ unitResiduesMod e, A a) ≤ Sα b :=
      sum_unitResiduesMod_vaughanAlpha_sq_le_Ioc' V₀ (U₁ b) (U₂ b) e
    have hcs_diag :
        (∑ a ∈ unitResiduesMod e, Real.sqrt (A a)) ≤
          Real.sqrt (e : ℝ) * Real.sqrt ((U₂ b : ℝ) * L3) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e)
        (fun _ => (1 : ℝ)) (fun a => Real.sqrt (A a))
      have hsqA : (∑ a ∈ unitResiduesMod e, (Real.sqrt (A a)) ^ 2) =
          ∑ a ∈ unitResiduesMod e, A a :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hA_nn a)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      rw [hsqA] at hcs
      exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hcard_le_e)
        (Real.sqrt_le_sqrt hsum_A_U₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hcs_Q1 :
        (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a)) ≤
          Real.sqrt (η_loc b e) * ((ΔU * ΔV) / (e : ℝ)) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e)
        (fun _ => (1 : ℝ)) (fun a => Real.sqrt (Q a))
      have hsqQ : (∑ a ∈ unitResiduesMod e, (Real.sqrt (Q a)) ^ 2) =
          ∑ a ∈ unitResiduesMod e, Q a :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hQ_nn a)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      rw [hsqQ] at hcs
      have hprod_Q :
          ((unitResiduesMod e).card : ℝ) * (∑ a ∈ unitResiduesMod e, Q a) ≤
            η_loc b e * ((ΔU * ΔV) / (e : ℝ)) ^ 2 := by
        calc
          ((unitResiduesMod e).card : ℝ) * (∑ a ∈ unitResiduesMod e, Q a)
              ≤ (e : ℝ) * (η_loc b e * (ΔU ^ 2 * ΔV ^ 2) / (e : ℝ) ^ 3) :=
                mul_le_mul hcard_le_e (havg b hb e he_sm)
                  (Finset.sum_nonneg fun a _ => hQ_nn a) he_pos.le
          _ = η_loc b e * ((ΔU * ΔV) / (e : ℝ)) ^ 2 := by
                field_simp [ne_of_gt he_pos]
      calc
        (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a))
            ≤ Real.sqrt ((unitResiduesMod e).card : ℝ) *
                Real.sqrt (∑ a ∈ unitResiduesMod e, Q a) := hcs
        _ = Real.sqrt (((unitResiduesMod e).card : ℝ) * (∑ a ∈ unitResiduesMod e, Q a)) :=
              (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
        _ ≤ Real.sqrt (η_loc b e * ((ΔU * ΔV) / (e : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_Q
        _ = Real.sqrt (η_loc b e) * ((ΔU * ΔV) / (e : ℝ)) := by
              rw [Real.sqrt_mul (hη_nn b hb e he_sm), Real.sqrt_sq (by positivity)]
    have hcs_off :
        (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) ≤
          Real.sqrt (Sα b) *
            (Real.sqrt (Real.sqrt (η_loc b e)) * Real.sqrt ((ΔU * ΔV) / (e : ℝ))) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e)
        (fun a => Real.sqrt (A a)) (fun a => Real.sqrt (Real.sqrt (Q a)))
      have hsqA : (∑ a ∈ unitResiduesMod e, (Real.sqrt (A a)) ^ 2) =
          ∑ a ∈ unitResiduesMod e, A a :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hA_nn a)
      have hsqQ : (∑ a ∈ unitResiduesMod e, (Real.sqrt (Real.sqrt (Q a))) ^ 2) =
          ∑ a ∈ unitResiduesMod e, Real.sqrt (Q a) :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [hsqA, hsqQ] at hcs
      have hsQ : Real.sqrt (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a)) ≤
          Real.sqrt (Real.sqrt (η_loc b e)) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)) := by
        calc
          Real.sqrt (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a))
              ≤ Real.sqrt (Real.sqrt (η_loc b e) * ((ΔU * ΔV) / (e : ℝ))) :=
                Real.sqrt_le_sqrt hcs_Q1
          _ = Real.sqrt (Real.sqrt (η_loc b e)) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)) :=
                Real.sqrt_mul (Real.sqrt_nonneg _) _
      exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hsum_A_Ioc) hsQ
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hsum_a :
        (∑ a ∈ unitResiduesMod e,
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
            |bilinearCorrelation
              (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
              (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
              (vaughanAlpha V₀) (vaughanBeta U₀)
              (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
          ((2 * ΔV) / (e : ℝ)) * (∑ a ∈ unitResiduesMod e, Real.sqrt (A a)) +
            Real.sqrt ((2 * ΔV) / (e : ℝ)) *
              (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by
      refine (Finset.sum_le_sum hpt_a).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hdiag_e :
        ((2 * ΔV) / (e : ℝ)) * (∑ a ∈ unitResiduesMod e, Real.sqrt (A a)) ≤
          (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) := by
      have hsq_e : Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ) = (e : ℝ) := Real.mul_self_sqrt he_pos.le
      have hne_se : Real.sqrt (e : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr he_pos)
      calc
        ((2 * ΔV) / (e : ℝ)) * (∑ a ∈ unitResiduesMod e, Real.sqrt (A a))
            ≤ ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (e : ℝ) * Real.sqrt ((U₂ b : ℝ) * L3)) :=
              mul_le_mul_of_nonneg_left hcs_diag (by positivity)
        _ = (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) := by
              nth_rw 1 [← hsq_e]; field_simp [hne_se]
    have hoff_e :
        Real.sqrt ((2 * ΔV) / (e : ℝ)) *
            (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) ≤
          2 * (Real.sqrt ((Sα b * ΔV) / (e : ℝ)) *
            (Real.sqrt (Real.sqrt (η_loc b e)) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)))) := by
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hsV : Real.sqrt ((2 * ΔV) / (e : ℝ)) ≤ 2 * Real.sqrt (ΔV / (e : ℝ)) := by
        rw [show (2 * ΔV) / (e : ℝ) = 2 * (ΔV / (e : ℝ)) by ring, Real.sqrt_mul zero_le_two]
        exact mul_le_mul_of_nonneg_right hsqrt2_le (Real.sqrt_nonneg _)
      have hsS : Real.sqrt (ΔV / (e : ℝ)) * Real.sqrt (Sα b) =
          Real.sqrt ((Sα b * ΔV) / (e : ℝ)) := by
        rw [← Real.sqrt_mul (div_nonneg hΔV_nn he_pos.le)]
        congr 1; ring
      calc
        Real.sqrt ((2 * ΔV) / (e : ℝ)) *
            (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a)))
            ≤ (2 * Real.sqrt (ΔV / (e : ℝ))) *
                (Real.sqrt (Sα b) *
                  (Real.sqrt (Real.sqrt (η_loc b e)) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)))) :=
              mul_le_mul hsV hcs_off (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * ((Real.sqrt (ΔV / (e : ℝ)) * Real.sqrt (Sα b)) *
              (Real.sqrt (Real.sqrt (η_loc b e)) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)))) := by ring
        _ = 2 * (Real.sqrt ((Sα b * ΔV) / (e : ℝ)) *
              (Real.sqrt (Real.sqrt (η_loc b e)) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)))) := by
              rw [hsS]
    exact hsum_a.trans (add_le_add hdiag_e hoff_e)
  -- Sum the diagonal part over `(b, e)`:
  have hdiag_tot :
      (∑ b ∈ B, ∑ e ∈ E_set,
        (2 * ((V₂ b - V₁ b : ℕ) : ℝ) * Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) *
          ((1 : ℝ) / Real.sqrt (e : ℝ))) ≤
      ∑ b ∈ B,
        4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
          Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3) := by
    refine Finset.sum_le_sum fun b _ => ?_
    calc
      (∑ e ∈ E_set,
        (2 * ((V₂ b - V₁ b : ℕ) : ℝ) * Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) *
          ((1 : ℝ) / Real.sqrt (e : ℝ)))
          ≤ ∑ e ∈ Finset.Icc 1 E₀,
              (2 * ((V₂ b - V₁ b : ℕ) : ℝ) *
                Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) *
                ((1 : ℝ) / Real.sqrt (e : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => by positivity)
      _ = (2 * ((V₂ b - V₁ b : ℕ) : ℝ) *
            Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) *
            ∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / Real.sqrt (e : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * ((V₂ b - V₁ b : ℕ) : ℝ) *
            Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) *
            (2 * Real.sqrt (E₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le_two_mul_sqrt E₀) (by positivity)
      _ = 4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
            Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3) := by ring
  -- Double Cauchy–Schwarz over `P = B ×ˢ E_set` for the off-diagonal part:
  let P := B ×ˢ E_set
  have hharm_E : (∑ e ∈ E_set, (1 : ℝ) / (e : ℝ)) ≤ 1 + Real.log (E₀ : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => by positivity).trans
      (harmonicSum_Icc_le_one_add_log hE₀)
  have h1logE_nn : (0 : ℝ) ≤ 1 + Real.log (E₀ : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀))
  have h1logN_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN))
  let F₁ : ℕ × ℕ → ℝ := fun p =>
    Real.sqrt ((Sα p.1 * ((V₂ p.1 - V₁ p.1 : ℕ) : ℝ)) / (p.2 : ℝ))
  let F₂ : ℕ × ℕ → ℝ := fun p =>
    Real.sqrt (Real.sqrt (η_loc p.1 p.2)) *
      Real.sqrt ((((U₂ p.1 - U₁ p.1 : ℕ) : ℝ) * ((V₂ p.1 - V₁ p.1 : ℕ) : ℝ)) / (p.2 : ℝ))
  have hF₁_sq :
      (∑ p ∈ P, (F₁ p) ^ 2) ≤
        (4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4) * (1 + Real.log (E₀ : ℝ)) := by
    have hsq_eq :
        (∑ p ∈ P, (F₁ p) ^ 2) =
          (∑ b ∈ B, Sα b * ((V₂ b - V₁ b : ℕ) : ℝ)) * (∑ e ∈ E_set, (1 : ℝ) / (e : ℝ)) := by
      dsimp [P, F₁]
      rw [Finset.sum_product, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (hSα_nn b) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))]
      ring
    rw [hsq_eq]
    have hV_ord : ∀ b ∈ B, V₁ b ≤ V₂ b := fun b hb => (hbox b hb).2.2.1
    have hdisj_sum := sum_disjoint_boxes_vaughanAlpha_sq_mul_width_le
      (U₀ := U₀) (V₀ := V₀) (D := D) hN B U₁ U₂ V₁ V₂ hV_ord hbox_sub hbox_disj
    exact mul_le_mul hdisj_sum hharm_E
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hF₂_sq :
      (∑ p ∈ P, (F₂ p) ^ 2) ≤
        Real.sqrt
          ((∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) *
            (1 + Real.log (E₀ : ℝ))) *
        Real.sqrt
          (∑ b ∈ B, ∑ e ∈ E_set,
            η_loc b e *
              ((((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) / (e : ℝ))) := by
    let G₁ : ℕ × ℕ → ℝ := fun p =>
      Real.sqrt ((((U₂ p.1 - U₁ p.1 : ℕ) : ℝ) * ((V₂ p.1 - V₁ p.1 : ℕ) : ℝ)) / (p.2 : ℝ))
    let G₂ : ℕ × ℕ → ℝ := fun p =>
      Real.sqrt (η_loc p.1 p.2) *
        Real.sqrt ((((U₂ p.1 - U₁ p.1 : ℕ) : ℝ) * ((V₂ p.1 - V₁ p.1 : ℕ) : ℝ)) / (p.2 : ℝ))
    have hF₂_eq : (∑ p ∈ P, (F₂ p) ^ 2) = ∑ p ∈ P, G₁ p * G₂ p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [F₂, G₁, G₂]
      have h1 : (Real.sqrt (Real.sqrt (η_loc p.1 p.2))) ^ 2 = Real.sqrt (η_loc p.1 p.2) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [mul_pow, h1]
      ring
    rw [hF₂_eq]
    have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt P G₁ G₂
    have hG₁_sq :
        (∑ p ∈ P, (G₁ p) ^ 2) ≤
          (∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) *
            (1 + Real.log (E₀ : ℝ)) := by
      have heq1 :
          (∑ p ∈ P, (G₁ p) ^ 2) =
            (∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) *
              (∑ e ∈ E_set, (1 : ℝ) / (e : ℝ)) := by
        dsimp [P, G₁]
        rw [Finset.sum_product, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
        rw [Real.sq_sqrt (by positivity)]
        ring
      rw [heq1]
      exact mul_le_mul_of_nonneg_left hharm_E (Finset.sum_nonneg fun _ _ => by positivity)
    have hG₂_sq :
        (∑ p ∈ P, (G₂ p) ^ 2) =
          ∑ b ∈ B, ∑ e ∈ E_set,
            η_loc b e *
              ((((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) / (e : ℝ)) := by
      dsimp [P, G₂]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun e he => ?_
      rw [mul_pow, Real.sq_sqrt (hη_nn b hb e he), Real.sq_sqrt (by positivity)]
    rw [hG₂_sq] at hcs2
    exact hcs2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hG₁_sq) (Real.sqrt_nonneg _))
  have hoff_tot :
      (∑ b ∈ B, ∑ e ∈ E_set, 2 * (F₁ (b, e) * F₂ (b, e))) ≤
        4 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
          Real.sqrt (1 + Real.log (E₀ : ℝ)) *
          Real.sqrt (Real.sqrt
            ((∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) *
              (1 + Real.log (E₀ : ℝ)))) *
          Real.sqrt (Real.sqrt
            (∑ b ∈ B, ∑ e ∈ E_set,
              η_loc b e *
                ((((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) / (e : ℝ)))) := by
    have hrew_prod :
        (∑ b ∈ B, ∑ e ∈ E_set, 2 * (F₁ (b, e) * F₂ (b, e))) =
          2 * ∑ p ∈ P, F₁ p * F₂ p := by
      dsimp [P]
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _ |>.symm
    rw [hrew_prod]
    have hcs1 := Real.sum_mul_le_sqrt_mul_sqrt P F₁ F₂
    have hs1 :
        Real.sqrt (∑ p ∈ P, (F₁ p) ^ 2) ≤
          2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
            Real.sqrt (1 + Real.log (E₀ : ℝ)) := by
      have hsqrt_4N :
          Real.sqrt ((4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4) * (1 + Real.log (E₀ : ℝ))) =
            2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
              Real.sqrt (1 + Real.log (E₀ : ℝ)) := by
        have hp4 : (1 + Real.log (N : ℝ)) ^ 4 = ((1 + Real.log (N : ℝ)) ^ 2) ^ 2 := by ring
        rw [Real.sqrt_mul (by positivity), hp4, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt (4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
          Real.sqrt_sq (pow_nonneg h1logN_nn 2)]
      exact (Real.sqrt_le_sqrt hF₁_sq).trans_eq hsqrt_4N
    have hs2 :
        Real.sqrt (∑ p ∈ P, (F₂ p) ^ 2) ≤
          Real.sqrt (Real.sqrt
            ((∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) *
              (1 + Real.log (E₀ : ℝ)))) *
          Real.sqrt (Real.sqrt
            (∑ b ∈ B, ∑ e ∈ E_set,
              η_loc b e *
                ((((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) / (e : ℝ)))) :=
      (Real.sqrt_le_sqrt hF₂_sq).trans_eq (Real.sqrt_mul (Real.sqrt_nonneg _) _)
    have hprod_s := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)
    calc
      2 * ∑ p ∈ P, F₁ p * F₂ p
          ≤ 2 * (Real.sqrt (∑ p ∈ P, (F₁ p) ^ 2) * Real.sqrt (∑ p ∈ P, (F₂ p) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs1 zero_le_two
      _ ≤ 2 * ((2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
            Real.sqrt (1 + Real.log (E₀ : ℝ))) *
            (Real.sqrt (Real.sqrt
              ((∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) *
                (1 + Real.log (E₀ : ℝ)))) *
            Real.sqrt (Real.sqrt
              (∑ b ∈ B, ∑ e ∈ E_set,
                η_loc b e *
                  ((((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) / (e : ℝ)))))) :=
            mul_le_mul_of_nonneg_left hprod_s zero_le_two
      _ = 4 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
            Real.sqrt (1 + Real.log (E₀ : ℝ)) *
            Real.sqrt (Real.sqrt
              ((∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) *
                (1 + Real.log (E₀ : ℝ)))) *
            Real.sqrt (Real.sqrt
              (∑ b ∈ B, ∑ e ∈ E_set,
                η_loc b e *
                  ((((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) / (e : ℝ)))) := by ring
  calc
    |vaughanTypeIISmoothBoxFiberSum z E₀ U₀ V₀ B U₁ U₂ V₁ V₂|
        ≤ ∑ b ∈ B, ∑ e ∈ E_set,
            ((2 * ((V₂ b - V₁ b : ℕ) : ℝ) *
                Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) *
              ((1 : ℝ) / Real.sqrt (e : ℝ)) +
            2 * (F₁ (b, e) * F₂ (b, e))) :=
          hstep_abs.trans (Finset.sum_le_sum fun b hb => Finset.sum_le_sum (hbe_bound b hb))
    _ = (∑ b ∈ B, ∑ e ∈ E_set,
          (2 * ((V₂ b - V₁ b : ℕ) : ℝ) *
              Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) *
            ((1 : ℝ) / Real.sqrt (e : ℝ))) +
        (∑ b ∈ B, ∑ e ∈ E_set, 2 * (F₁ (b, e) * F₂ (b, e))) := by
          simp_rw [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hdiag_tot hoff_tot

/-- `swapBoxIdx` is an involution (`swapBoxIdx (swapBoxIdx b) = b`) on every `b ∈ subBVFineBoxes N`. -/
theorem swapBoxIdx_invol_of_mem_subBVFineBoxes
    {N b : ℕ} (hb : b ∈ subBVFineBoxes N) :
    swapBoxIdx (swapBoxIdx b) = b := by
  rcases mem_subBVFineBoxes_unpack hb with ⟨ℓ_u, i_u, ℓ_v, i_v, rfl, _, _, _, _, _, _⟩
  simp

private noncomputable def subBVLocalTwoPtRatio (N b' e : ℕ) : ℝ :=
  (2 * (e : ℝ) ^ 2 *
    positiveShiftTwoPointAbsSum
      (concreteU₁ N b') (concreteU₂ N b') (concreteV₁ N b') (concreteV₂ N b') e) /
    (((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) ^ 2 *
      ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ))

open Classical in
private noncomputable def subBVLocalFourthRatio (N b e : ℕ) : ℝ :=
  (if concreteU₂ N b ≤ concreteV₂ N b then subBVLocalTwoPtRatio N b e else 0) +
    (if concreteV₂ N b ≤ concreteU₂ N b then subBVLocalTwoPtRatio N (swapBoxIdx b) e else 0) +
    2 / (1 + Real.log (N : ℝ)) ^ 59

private lemma subBVLocalTwoPtRatio_nonneg (N b' e : ℕ) :
    0 ≤ subBVLocalTwoPtRatio N b' e := by
  unfold subBVLocalTwoPtRatio
  refine div_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
  unfold positiveShiftTwoPointAbsSum
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma eventually_subBV_localFourthRatio_perBox :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      (∀ b ∈ subBVFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀,
        0 ≤ subBVLocalFourthRatio N b e) ∧
      (∀ b ∈ subBVFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀,
        (∑ a ∈ unitResiduesMod e,
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
            (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
          subBVLocalFourthRatio N b e *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_R_scale_10_le_min_subBV_width,
    eventually_four_mul_R_scale_10_mul_log59_le_min_subBV_width,
    eventually_subBV_positiveShiftRandomWalkDiag_le_inv_log59]
    with N hN3 hR_min h4_min hrw
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  set L := 1 + Real.log (N : ℝ)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hL_pos : (0 : ℝ) < L := by dsimp [L]; linarith [Real.log_nonneg hN1_r]
  have htwoPt_nn : ∀ b' e, 0 ≤ subBVLocalTwoPtRatio N b' e := subBVLocalTwoPtRatio_nonneg N
  refine ⟨?_, ?_⟩
  · intro b _ e _
    unfold subBVLocalFourthRatio
    have h1 : 0 ≤ if concreteU₂ N b ≤ concreteV₂ N b then subBVLocalTwoPtRatio N b e else 0 := by
      split_ifs <;> [exact htwoPt_nn _ _; exact le_rfl]
    have h2 : 0 ≤ if concreteV₂ N b ≤ concreteU₂ N b then
        subBVLocalTwoPtRatio N (swapBoxIdx b) e else 0 := by
      split_ifs <;> [exact htwoPt_nn _ _; exact le_rfl]
    have h3 : (0 : ℝ) ≤ 2 / (1 + Real.log (N : ℝ)) ^ 59 :=
      div_nonneg zero_le_two (pow_nonneg hL_pos.le 59)
    exact add_nonneg (add_nonneg h1 h2) h3
  · intro b hb e he
    have he_short := smoothShortOddModuli_subset_shortOddModuli z E₀ he
    rcases Finset.mem_filter.mp he_short with ⟨he_Icc, hodd⟩
    rcases Finset.mem_Icc.mp he_Icc with ⟨he1, he_hi⟩
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    rcases mem_subBVFineBoxes_unpack hb with ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, _, hℓv, _, _, _⟩
    have hk_lu : subBVCutoffExp N ≤ ℓ_u := (Finset.mem_Icc.mp hℓu).1
    have hk_lv : subBVCutoffExp N ≤ ℓ_v := (Finset.mem_Icc.mp hℓv).1
    have hU₁_pos : 1 ≤ concreteU₁ N b := by
      rw [hbeq]; unfold concreteU₁; rw [decodeBoxIdx_encodeBoxIdx]; exact one_le_dyadSubLo _ _ _
    have hV₁_pos : 1 ≤ concreteV₁ N b := by
      rw [hbeq]; unfold concreteV₁; rw [decodeBoxIdx_encodeBoxIdx]; exact one_le_dyadSubLo _ _ _
    have hΔU_ge : 2 ^ (subBVCutoffExp N - fineSubdivExp N) ≤ concreteU₂ N b - concreteU₁ N b := by
      rw [hbeq]; unfold concreteU₁ concreteU₂
      simp only [decodeBoxIdx_encodeBoxIdx, dyadSubHi_sub_dyadSubLo]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hk_lu _)
    have hΔV_ge : 2 ^ (subBVCutoffExp N - fineSubdivExp N) ≤ concreteV₂ N b - concreteV₁ N b := by
      rw [hbeq]; unfold concreteV₁ concreteV₂
      simp only [decodeBoxIdx_encodeBoxIdx, dyadSubHi_sub_dyadSubLo]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hk_lv _)
    have heU : e ≤ concreteU₂ N b - concreteU₁ N b := he_hi.trans (hR_min.trans hΔU_ge)
    have heV : e ≤ concreteV₂ N b - concreteV₁ N b := he_hi.trans (hR_min.trans hΔV_ge)
    have hΔU_pos : (0 : ℝ) < ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (le_trans he1 heU)
    have hΔV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (le_trans he1 heV)
    -- Bound `positiveShiftBoxFourthMoment` on any `b' ∈ subBVFineBoxes N` with `e ≤ ΔV_{b'}, ΔU_{b'} > 0`:
    have hpos_on : ∀ b' ∈ subBVFineBoxes N,
        0 < ((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) →
        e ≤ concreteV₂ N b' - concreteV₁ N b' →
        positiveShiftBoxFourthMoment
          (concreteU₁ N b') (concreteU₂ N b') (concreteV₁ N b') (concreteV₂ N b') e ≤
          (subBVLocalTwoPtRatio N b' e + 1 / L ^ 59) *
            (((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
      intro b' hb' hΔU'_pos heV'
      have hΔV'_pos : (0 : ℝ) < ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (le_trans he1 heV')
      rw [positiveShiftBoxFourthMoment_eq_diag_add_quadOffDiag _ _ _ _ hodd]
      have hd := hrw b' hb' e he
      have hq1 := positiveShiftQuadOffDiag_le_twoPointAbsSum
        (X₁ := concreteU₁ N b') (X₂ := concreteU₂ N b')
        (Y₁ := concreteV₁ N b') (Y₂ := concreteV₂ N b') hodd heV'
      have hq_eq :
          (2 * ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) / (e : ℝ)) *
            positiveShiftTwoPointAbsSum
              (concreteU₁ N b') (concreteU₂ N b') (concreteV₁ N b') (concreteV₂ N b') e =
          subBVLocalTwoPtRatio N b' e *
            (((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
        unfold subBVLocalTwoPtRatio
        field_simp [he_pos.ne', hΔU'_pos.ne', hΔV'_pos.ne']
      have hadd_div :
          (subBVLocalTwoPtRatio N b' e + 1 / L ^ 59) *
            (((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 =
          (1 / L ^ 59) *
            (((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 +
          subBVLocalTwoPtRatio N b' e *
            (((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by ring
      linarith only [hd, hq1, hq_eq, hadd_div]
    let η_base : ℝ :=
      (if concreteU₂ N b ≤ concreteV₂ N b then subBVLocalTwoPtRatio N b e else 0) +
        (if concreteV₂ N b ≤ concreteU₂ N b then subBVLocalTwoPtRatio N (swapBoxIdx b) e else 0) +
        1 / L ^ 59
    have hstep1 := residueAvg_le_of_longInnerSide_positiveShift
      (η_shift := η_base) hodd hU₁_pos hV₁_pos heU heV
      ⟨fun hUV => by
        have h1 := hpos_on b hb hΔU_pos heV
        have hle_c : subBVLocalTwoPtRatio N b e + 1 / L ^ 59 ≤ η_base := by
          dsimp [η_base]
          simp only [hUV, ↓reduceIte]
          have h2 : 0 ≤ if concreteV₂ N b ≤ concreteU₂ N b then
              subBVLocalTwoPtRatio N (swapBoxIdx b) e else 0 := by
            split_ifs <;> [exact htwoPt_nn _ _; exact le_rfl]
          linarith only [h2]
        exact h1.trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle_c (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
            (pow_nonneg he_pos.le 3)),
       fun hVU => by
        have hbs : swapBoxIdx b ∈ subBVFineBoxes N := swapBoxIdx_mem_subBVFineBoxes hb
        have hsw := hpos_on (swapBoxIdx b) hbs
          (by simpa only [concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx] using hΔV_pos)
          (by simpa only [concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx] using heU)
        have hsw' :
            positiveShiftBoxFourthMoment
              (concreteV₁ N b) (concreteV₂ N b) (concreteU₁ N b) (concreteU₂ N b) e ≤
              (subBVLocalTwoPtRatio N (swapBoxIdx b) e + 1 / L ^ 59) *
                (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
          simpa only [concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx,
            concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx] using hsw
        have hle_c : subBVLocalTwoPtRatio N (swapBoxIdx b) e + 1 / L ^ 59 ≤ η_base := by
          dsimp [η_base]
          simp only [hVU, ↓reduceIte]
          have h1 : 0 ≤ if concreteU₂ N b ≤ concreteV₂ N b then
              subBVLocalTwoPtRatio N b e else 0 := by
            split_ifs <;> [exact htwoPt_nn _ _; exact le_rfl]
          linarith only [h1]
        exact hsw'.trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle_c (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
            (pow_nonneg he_pos.le 3))⟩
    have hratio_le :
        (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ≤ 1 / L ^ 59 := by
      rw [div_le_div_iff₀ hΔV_pos (pow_pos hL_pos 59), one_mul]
      calc
        4 * (e : ℝ) * L ^ 59
            ≤ 4 * (E₀ : ℝ) * L ^ 59 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he_hi) (by norm_num))
                (pow_nonneg hL_pos.le 59)
        _ ≤ ((2 ^ (subBVCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) := h4_min
        _ ≤ ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := Nat.cast_le.mpr hΔV_ge
    have hmass_nn :
        (0 : ℝ) ≤ (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by positivity
    calc
      (∑ a ∈ unitResiduesMod e,
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
          (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a)))
          ≤ (η_base + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
            simpa only [mul_div_assoc] using hstep1
      _ ≤ subBVLocalFourthRatio N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_right ?_ hmass_nn
            have h2L : (2 : ℝ) / (1 + Real.log (N : ℝ)) ^ 59 = 1 / L ^ 59 + 1 / L ^ 59 := by
              dsimp [L]; ring
            unfold subBVLocalFourthRatio
            dsimp [η_base]; linarith only [hratio_le, h2L]
      _ = subBVLocalFourthRatio N b e *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 :=
            (mul_div_assoc _ _ _).symm

/-- **Unconditional Sub-BV Type-II Dispersion Bound Directly in Terms of `weightedLongInnerTwoPointSum`**:
Without any unproved analytic hypothesis on `liouvilleSign`, eventually for all `N`, the entire
Type-II short-modulus sum `|vaughanTypeIISmoothBoxFiberSum|` across all `subBVFineBoxes N` is
bounded by its `O(N^{1.05 - ...})` diagonal plus
`4 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + log N)^3 * (4 * weightedLongInnerTwoPointSum + 2 * N / (1 + log N)^21)^{1/4}`. -/
theorem eventually_subBV_typeIIBoxSum_le_of_weightedTwoPoint :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      let L := 1 + Real.log (N : ℝ)
      |vaughanTypeIISmoothBoxFiberSum z E₀ (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)| ≤
        (∑ b ∈ subBVFineBoxes N,
          4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
            Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)) +
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 *
          Real.sqrt (Real.sqrt
            (4 * weightedLongInnerTwoPointSum z E₀ N + 2 * (N : ℝ) / L ^ 21)) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_subBV_localFourthRatio_perBox,
    eventually_subBVFineBoxes_tiling,
    eventually_subBVFineBoxes_mass,
    eventually_subBVFineBoxes_fine]
    with N hN3 ⟨hη_nn, havg_loc⟩ ⟨hbox_sub, hbox_disj⟩ hmass hfine
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  set L := 1 + Real.log (N : ℝ)
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hE₀1 : 1 ≤ E₀ := one_le_R_scale (10 / 100) N
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1_r]
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have h1logE_le_L : 1 + Real.log (E₀ : ℝ) ≤ L := by
    have hE₀_le_N : (E₀ : ℝ) ≤ (N : ℝ) := by
      unfold E₀ R_scale
      have hfl : ((⌊(N : ℝ) ^ (10 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)).trans_eq (Real.rpow_one _))
      push_cast; exact max_le hN1_r hfl
    have := Real.log_le_log (Nat.cast_pos.mpr hE₀1) hE₀_le_N
    dsimp [L]; linarith
  have htwoPt_nn : ∀ b' e, 0 ≤ subBVLocalTwoPtRatio N b' e := subBVLocalTwoPtRatio_nonneg N
  have hbox_cond : ∀ b ∈ subBVFineBoxes N,
      1 ≤ concreteU₂ N b ∧ 2 ≤ concreteV₂ N b ∧
        concreteV₁ N b ≤ concreteV₂ N b ∧ E₀ ≤ concreteV₂ N b - concreteV₁ N b := by
    intro b hb
    rcases hfine b hb with ⟨h1, h12, _, _, _, hV2, hV12, _, _, hEV, _, _⟩
    exact ⟨h1.trans h12, hV2, hV12, hEV⟩
  have hmain_disp := abs_vaughanTypeIISmoothBoxFiberSum_le_of_weightedFourthMoment
    (subBVFineBoxes N) (z := z) (E₀ := E₀) (U₀ := subBVCutoff N) (V₀ := subBVCutoff N)
    (D := z) (N := N) hN1 hE₀1 (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)
    hbox_sub hbox_disj hbox_cond (subBVLocalFourthRatio N) hη_nn havg_loc
  -- Bound the global weighted sum of `subBVLocalFourthRatio N b e`:
  have hsum_η_le :
      (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
        subBVLocalFourthRatio N b e *
          ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
        4 * weightedLongInnerTwoPointSum z E₀ N + 2 * (N : ℝ) / L ^ 21 := by
    let B_long := subBVLongInnerFineBoxes N
    let B_rev := (subBVFineBoxes N).filter fun b => concreteV₂ N b ≤ concreteU₂ N b
    let term (b' : ℕ) : ℝ :=
      ∑ e ∈ smoothShortOddModuli z E₀,
        subBVLocalTwoPtRatio N b' e *
          ((((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) *
            ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ)) / (e : ℝ))
    have hterm_nn : ∀ b', 0 ≤ term b' := fun b' =>
      Finset.sum_nonneg fun e _ => mul_nonneg (htwoPt_nn b' e) (by positivity)
    have hsplit_sum :
        (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
          subBVLocalFourthRatio N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
        (∑ b ∈ B_long, term b) +
        (∑ b ∈ B_rev, term (swapBoxIdx b)) +
        (2 / L ^ 59) *
          (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) := by
      have hbox_pt : ∀ b ∈ subBVFineBoxes N,
          (∑ e ∈ smoothShortOddModuli z E₀,
            subBVLocalFourthRatio N b e *
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
          (if concreteU₂ N b ≤ concreteV₂ N b then term b else 0) +
          (if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0) +
          (2 / L ^ 59) *
            (∑ e ∈ smoothShortOddModuli z E₀,
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) := by
        intro b _
        unfold subBVLocalFourthRatio
        have hL_eq : 1 + Real.log (N : ℝ) = L := rfl
        rw [hL_eq]
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hleft :
            (∑ e ∈ smoothShortOddModuli z E₀,
              (if concreteU₂ N b ≤ concreteV₂ N b then subBVLocalTwoPtRatio N b e else 0) *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
            if concreteU₂ N b ≤ concreteV₂ N b then term b else 0 := by
          by_cases hUV : concreteU₂ N b ≤ concreteV₂ N b <;> simp [hUV, term]
        have hmid :
            (∑ e ∈ smoothShortOddModuli z E₀,
              (if concreteV₂ N b ≤ concreteU₂ N b then
                  subBVLocalTwoPtRatio N (swapBoxIdx b) e else 0) *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
            if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0 := by
          by_cases hVU : concreteV₂ N b ≤ concreteU₂ N b
          · simp only [hVU, ↓reduceIte, term]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp only [concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx,
              concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx]
            rw [mul_comm ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)]
          · simp [hVU]
        rw [hleft, hmid]
      rw [Finset.sum_congr rfl hbox_pt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hf1 :
          (∑ b ∈ subBVFineBoxes N,
            if concreteU₂ N b ≤ concreteV₂ N b then term b else 0) =
          ∑ b ∈ B_long, term b := by
        rw [← Finset.sum_filter]
        rfl
      have hf2 :
          (∑ b ∈ subBVFineBoxes N,
            if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0) =
          ∑ b ∈ B_rev, term (swapBoxIdx b) := by
        rw [← Finset.sum_filter]
      rw [hf1, hf2]
    rw [hsplit_sum]
    have hterm_eq : ∀ b' ∈ B_long,
        term b' =
          2 * ∑ e ∈ smoothShortOddModuli z E₀,
            ((e : ℝ) / ((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ)) *
              positiveShiftTwoPointAbsSum
                (concreteU₁ N b') (concreteU₂ N b') (concreteV₁ N b') (concreteV₂ N b') e := by
      intro b' hb'
      have hb_all : b' ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb').1
      have hR_le_V : E₀ ≤ concreteV₂ N b' - concreteV₁ N b' :=
        (hfine b' hb_all).2.2.2.2.2.2.2.2.2.1
      have hΔV_pos : (0 : ℝ) < ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (le_trans hE₀1 hR_le_V)
      dsimp [term]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_sh := smoothShortOddModuli_subset_shortOddModuli z E₀ he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he_sh).1).1
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
      by_cases hΔU0 : ((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) = 0
      · unfold subBVLocalTwoPtRatio; rw [hΔU0]; simp
      · unfold subBVLocalTwoPtRatio
        field_simp [he_pos.ne', hΔU0, hΔV_pos.ne']
    have hrev_le : (∑ b ∈ B_rev, term (swapBoxIdx b)) ≤ ∑ b' ∈ B_long, term b' := by
      have hinj_sw : Set.InjOn swapBoxIdx (B_rev : Set ℕ) := by
        intro b₁ hb₁ b₂ hb₂ heq
        have h1_all : b₁ ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb₁).1
        have h2_all : b₂ ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb₂).1
        have := congrArg swapBoxIdx heq
        rwa [swapBoxIdx_invol_of_mem_subBVFineBoxes h1_all,
          swapBoxIdx_invol_of_mem_subBVFineBoxes h2_all] at this
      rw [← Finset.sum_image hinj_sw]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b' _ _ => hterm_nn b')
      intro b' hb'
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp hb with ⟨hb_all, hVU⟩
      refine Finset.mem_filter.mpr ⟨swapBoxIdx_mem_subBVFineBoxes hb_all, ?_⟩
      simpa only [concreteU₂_swapBoxIdx, concreteV₂_swapBoxIdx] using hVU
    have hB_split : (∑ b ∈ B_long, term b) + (∑ b ∈ B_rev, term (swapBoxIdx b)) ≤
        2 * ∑ b' ∈ B_long, term b' := by
      linarith only [hrev_le]
    have hpart1_le :
        (2 * ∑ b' ∈ B_long, term b') = 4 * weightedLongInnerTwoPointSum z E₀ N := by
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
      unfold weightedLongInnerTwoPointSum
      dsimp [B_long]
      ring
    -- Second part: `(2 / L^59) * (area * harmonic) ≤ 2 * N / L^57 ≤ 2 * N / L^21`:
    have hsub_E : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ :=
      (smoothShortOddModuli_subset_shortOddModuli z E₀).trans (Finset.filter_subset _ _)
    have harea_harm :
        (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
          ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
        (N : ℝ) * L ^ 2 := by
      have hrew :
          (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
          (∑ b ∈ subBVFineBoxes N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => div_eq_mul_one_div _ _
      rw [hrew]
      have hharm : (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ)) ≤ L :=
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub_E fun _ _ _ => by positivity).trans
          (harmonicSum_Icc_le_one_add_log hE₀1)).trans h1logE_le_L
      have hm1 :
          (∑ b ∈ subBVFineBoxes N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤ (N : ℝ) * L := by
        have h1 : (1 : ℝ) * (N : ℝ) * L ^ 1 = (N : ℝ) * L := by ring
        dsimp [L] at h1
        linarith only [hmass, h1]
      calc
        _ ≤ ((N : ℝ) * L) * L :=
          mul_le_mul hm1 hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (N : ℝ) * L ^ 2 := by ring
    have hpart2_le :
        (2 / L ^ 59) *
          (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
        2 * (N : ℝ) / L ^ 21 := by
      have hpow_le : L ^ 21 ≤ L ^ 57 := pow_le_pow_right₀ hL_ge1 (by decide)
      calc
        (2 / L ^ 59) * _ ≤ (2 / L ^ 59) * ((N : ℝ) * L ^ 2) :=
          mul_le_mul_of_nonneg_left harea_harm (by positivity)
        _ = 2 * (N : ℝ) / L ^ 57 := by
          have : L ^ 59 = L ^ 57 * L ^ 2 := by ring
          rw [this]; field_simp [hL_pos.ne']
        _ ≤ 2 * (N : ℝ) / L ^ 21 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hL_pos 21) hpow_le
    linarith only [hB_split, hpart1_le, hpart2_le]
  -- Simplify outer prefactors in `hmain_disp` using `hmass` and `h1logE_le_L`:
  have hm1 :
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤ (N : ℝ) * L := by
    have h1 : (1 : ℝ) * (N : ℝ) * L ^ 1 = (N : ℝ) * L := by ring
    dsimp [L] at h1
    linarith only [hmass, h1]
  have h1logE_nn : (0 : ℝ) ≤ 1 + Real.log (E₀ : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀1))
  have hfourth_area :
      Real.sqrt (Real.sqrt
        ((∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (1 + Real.log (E₀ : ℝ)))) ≤
      Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L := by
    have hprod_le :
        (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (1 + Real.log (E₀ : ℝ)) ≤ (N : ℝ) * L ^ 2 := by
      calc _ ≤ ((N : ℝ) * L) * L :=
            mul_le_mul hm1 h1logE_le_L h1logE_nn (by positivity)
        _ = (N : ℝ) * L ^ 2 := by ring
    calc
      Real.sqrt (Real.sqrt _) ≤ Real.sqrt (Real.sqrt ((N : ℝ) * L ^ 2)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hprod_le)
      _ = Real.sqrt (Real.sqrt (N : ℝ) * L) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hL_pos.le]
      _ = Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L :=
        Real.sqrt_mul (Real.sqrt_nonneg _) _
  have hoff_simp :
      4 * Real.sqrt (N : ℝ) * L ^ 2 *
          Real.sqrt (1 + Real.log (E₀ : ℝ)) *
          Real.sqrt (Real.sqrt
            ((∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
              (1 + Real.log (E₀ : ℝ)))) *
          Real.sqrt (Real.sqrt
            (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
              subBVLocalFourthRatio N b e *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ)))) ≤
      4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 *
        Real.sqrt (Real.sqrt
          (4 * weightedLongInnerTwoPointSum z E₀ N + 2 * (N : ℝ) / L ^ 21)) := by
    have hsE : Real.sqrt (1 + Real.log (E₀ : ℝ)) ≤ Real.sqrt L := Real.sqrt_le_sqrt h1logE_le_L
    have hsη := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hsum_η_le)
    have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hpref :
        4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt (1 + Real.log (E₀ : ℝ)) *
            Real.sqrt (Real.sqrt
              ((∑ b ∈ subBVFineBoxes N,
                ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
                (1 + Real.log (E₀ : ℝ)))) ≤
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 := by
      calc
        _ ≤ 4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt L *
              (Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hsE (by positivity))
            hfourth_area (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 2 *
              (Real.sqrt L * Real.sqrt L) := by ring
        _ = 4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 := by
          rw [hsqL]; ring
    exact mul_le_mul hpref hsη (Real.sqrt_nonneg _) (by positivity)
  exact hmain_disp.trans (add_le_add le_rfl hoff_simp)

/-- **Convergence of the Global Weighted 2-Point Budget at `(1 + log N)^{-21}` (`(1 + log N)^{-23}`
Relative Saving Over `4 N (1 + log N)^2`)**:
Whenever a constant `C_avg ≥ 0` bounds `W₂ ≤ C_avg * N / (1 + log N)^21`, the off-diagonal Type-II
term `4 * √N * N^{1/4} * (1 + log N)^3 * (4 * W₂ + 2 * N / (1 + log N)^21)^{1/4}` is bounded by
`4 * (4 * C_avg + 2)^{1/4} * N / (1 + log N)^{9/4} < ε₀ * twinSieveScale C₂ N` eventually! -/
theorem eventually_weightedTwoPointBudget_lt
    {C₂ C_avg ε₀ : ℝ} (hC₂ : 0 < C₂) (_hCavg : 0 ≤ C_avg) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let L := 1 + Real.log (N : ℝ)
      4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 *
        Real.sqrt (Real.sqrt
          (4 * (C_avg * (N : ℝ) / L ^ 21) + 2 * (N : ℝ) / L ^ 21)) <
        ε₀ * twinSieveScale C₂ N := by
  let T_c : ℝ := 2 * C₂ * ε₀
  have hTc_pos : 0 < T_c := by dsimp [T_c]; positivity
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3,
    hlog_top.eventually_gt_atTop (max 1 ((256 * (4 * C_avg + 2) + 1) / T_c ^ 4))]
    with N hN3 hlog_big
  dsimp only
  set L := 1 + Real.log (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : 1 < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlog_big
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hlog_le_L : Real.log (N : ℝ) ≤ L := by dsimp [L]; linarith
  unfold twinSieveScale
  have hrew_rhs :
      ε₀ * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        (ε₀ * (2 * C₂ * (N : ℝ))) / (Real.log (N : ℝ)) ^ 2 := by ring
  rw [hrew_rhs, lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
  set A_lhs : ℝ :=
    4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 *
      Real.sqrt (Real.sqrt (4 * (C_avg * (N : ℝ) / L ^ 21) + 2 * (N : ℝ) / L ^ 21)) *
      (Real.log (N : ℝ)) ^ 2
  have hA_nn : 0 ≤ A_lhs := by
    dsimp [A_lhs]
    have h4C_nn : 0 ≤ 4 * (C_avg * (N : ℝ) / L ^ 21) + 2 * (N : ℝ) / L ^ 21 := by positivity
    positivity
  -- Bound `A_lhs` using `log N ≤ L`, then compare 4th powers!
  let B_lhs : ℝ :=
    4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 5 *
      Real.sqrt (Real.sqrt (((4 * C_avg + 2) * (N : ℝ)) / L ^ 21))
  have hAB : A_lhs ≤ B_lhs := by
    dsimp [A_lhs, B_lhs]
    have hcomb :
        4 * (C_avg * (N : ℝ) / L ^ 21) + 2 * (N : ℝ) / L ^ 21 =
          ((4 * C_avg + 2) * (N : ℝ)) / L ^ 21 := by ring
    rw [hcomb]
    have hlog2 : (Real.log (N : ℝ)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlog_pos.le hlog_le_L 2
    calc
      4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 *
          Real.sqrt (Real.sqrt (((4 * C_avg + 2) * (N : ℝ)) / L ^ 21)) *
          (Real.log (N : ℝ)) ^ 2
          ≤ 4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 *
              Real.sqrt (Real.sqrt (((4 * C_avg + 2) * (N : ℝ)) / L ^ 21)) * L ^ 2 :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = 4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 5 *
            Real.sqrt (Real.sqrt (((4 * C_avg + 2) * (N : ℝ)) / L ^ 21)) := by ring
  have hB4 :
      B_lhs ^ 4 = 256 * (4 * C_avg + 2) * (N : ℝ) ^ 4 / L := by
    dsimp [B_lhs]
    have hsq1 : (Real.sqrt (N : ℝ)) ^ 4 = (N : ℝ) ^ 2 := by
      have : (Real.sqrt (N : ℝ)) ^ 4 = (Real.sqrt (N : ℝ) ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt hN_pos.le]
    have hsq2 : (Real.sqrt (Real.sqrt (N : ℝ))) ^ 4 = (N : ℝ) := by
      have : (Real.sqrt (Real.sqrt (N : ℝ))) ^ 4 =
          ((Real.sqrt (Real.sqrt (N : ℝ))) ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hN_pos.le]
    have hsq3 :
        (Real.sqrt (Real.sqrt (((4 * C_avg + 2) * (N : ℝ)) / L ^ 21))) ^ 4 =
          ((4 * C_avg + 2) * (N : ℝ)) / L ^ 21 := by
      have : (Real.sqrt (Real.sqrt (((4 * C_avg + 2) * (N : ℝ)) / L ^ 21))) ^ 4 =
          ((Real.sqrt (Real.sqrt (((4 * C_avg + 2) * (N : ℝ)) / L ^ 21))) ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    calc
      (4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 5 *
          Real.sqrt (Real.sqrt (((4 * C_avg + 2) * (N : ℝ)) / L ^ 21))) ^ 4
          = 4 ^ 4 * (Real.sqrt (N : ℝ)) ^ 4 * (Real.sqrt (Real.sqrt (N : ℝ))) ^ 4 *
              (L ^ 5) ^ 4 *
              (Real.sqrt (Real.sqrt (((4 * C_avg + 2) * (N : ℝ)) / L ^ 21))) ^ 4 := by ring
      _ = 256 * (N : ℝ) ^ 2 * (N : ℝ) * L ^ 20 * (((4 * C_avg + 2) * (N : ℝ)) / L ^ 21) := by
            rw [hsq1, hsq2, hsq3]; ring
      _ = 256 * (4 * C_avg + 2) * (N : ℝ) ^ 4 / L := by
            have : L ^ 21 = L ^ 20 * L := by ring
            rw [this]; field_simp [hL_pos.ne']
  have hB4_lt : B_lhs ^ 4 < (ε₀ * (2 * C₂ * (N : ℝ))) ^ 4 := by
    rw [hB4, div_lt_iff₀ hL_pos]
    have hK_lt : 256 * (4 * C_avg + 2) < T_c ^ 4 * L := by
      have h1 : 256 * (4 * C_avg + 2) + 1 < T_c ^ 4 * Real.log (N : ℝ) := by
        have := (div_lt_iff₀ (pow_pos hTc_pos 4)).mp ((le_max_right _ _).trans_lt hlog_big)
        linarith
      have h2 : T_c ^ 4 * Real.log (N : ℝ) ≤ T_c ^ 4 * L :=
        mul_le_mul_of_nonneg_left hlog_le_L (by positivity)
      linarith only [h1, h2]
    calc
      256 * (4 * C_avg + 2) * (N : ℝ) ^ 4
          = (256 * (4 * C_avg + 2)) * (N : ℝ) ^ 4 := by ring
      _ < (T_c ^ 4 * L) * (N : ℝ) ^ 4 := mul_lt_mul_of_pos_right hK_lt (pow_pos hN_pos 4)
      _ = (ε₀ * (2 * C₂ * (N : ℝ))) ^ 4 * L := by dsimp [T_c]; ring
  have hA4_lt : A_lhs ^ 4 < (ε₀ * (2 * C₂ * (N : ℝ))) ^ 4 :=
    (pow_le_pow_left₀ hA_nn hAB 4).trans_lt hB4_lt
  by_contra hnot
  push Not at hnot
  have hge4 : (ε₀ * (2 * C₂ * (N : ℝ))) ^ 4 ≤ A_lhs ^ 4 :=
    pow_le_pow_left₀ (by positivity) hnot 4
  linarith only [hA4_lt, hge4]

/-! ### Part 4: Smooth-Part Cutoff Vanishing, Global 4-Slice Duality & Upgraded Master Reduction -/

private lemma prime_dvd_list_prod_mem {p : ℕ} (hp : Nat.Prime p) :
    ∀ {L : List ℕ}, p ∣ L.prod → ∃ a ∈ L, p ∣ a
  | [], hdvd => absurd hdvd hp.not_dvd_one
  | a :: t, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpt
    · exact ⟨a, List.mem_cons_self, hpa⟩
    · rcases prime_dvd_list_prod_mem hp hpt with ⟨b, hb, hpb⟩
      exact ⟨b, List.mem_cons_of_mem a hb, hpb⟩

/-- **Exact Smooth-Part Cutoff Vanishing of Regime II (`smoothPart z k ≤ E₀ → oddHyperbolaRegimeII = 0`)**:
For every nonzero `k : ℕ`, if `smoothPart z k ≤ E₀`, then `oddHyperbolaRegimeII z E₀ k = 0`
identically — proving that 100% of Regime II arises from integers with macroscopic `< z`-smooth
factor `smoothPart z k > E₀`. -/
theorem oddHyperbolaRegimeII_eq_zero_of_smoothPart_le
    {z E₀ k : ℕ} (hk : k ≠ 0) (hle : smoothPart z k ≤ E₀) :
    oddHyperbolaRegimeII z E₀ k = 0 := by
  classical
  unfold oddHyperbolaRegimeII
  refine Finset.sum_eq_zero fun m hm => ?_
  exfalso
  rcases Finset.mem_filter.mp hm with ⟨hm_div, hgt, _, _, hsm⟩
  have hmk : m ∣ k := Nat.dvd_of_mem_divisors hm_div
  set e := k / m
  have hmul_me : m * e = k := Nat.mul_div_cancel' hmk
  have he_dvd_k : e ∣ k := ⟨m, by rw [mul_comm]; exact hmul_me.symm⟩
  -- Show `e` is coprime to `roughPart z k`:
  have hcop : Nat.Coprime e (roughPart z k) := by
    refine Nat.coprime_of_dvd' fun p hp hpe hpr => ?_
    have hp_lt_z : p < z := hsm p hp hpe
    unfold roughPart at hpr
    rcases prime_dvd_list_prod_mem hp hpr with ⟨a, ha_mem, hpa⟩
    rcases List.mem_filter.mp ha_mem with ⟨ha_fac, ha_ge⟩
    have ha_pr : Nat.Prime a := Nat.prime_of_mem_primeFactorsList ha_fac
    have heq_pa : p = a := ((ha_pr.dvd_iff_eq hp.ne_one).mp hpa).symm
    have hz_le_a : z ≤ a := by simpa using ha_ge
    omega
  rw [← smoothPart_mul_roughPart z hk] at he_dvd_k
  have he_dvd_sm : e ∣ smoothPart z k := hcop.dvd_of_dvd_mul_right he_dvd_k
  have hsm_pos : 1 ≤ smoothPart z k := by
    have hprod := smoothPart_mul_roughPart z hk
    rcases Nat.eq_zero_or_pos (smoothPart z k) with h0 | hp
    · rw [h0, zero_mul] at hprod; exact absurd hprod.symm hk
    · exact hp
  have he_le : e ≤ smoothPart z k := Nat.le_of_dvd hsm_pos he_dvd_sm
  omega

/-- **Global 4-Slice Regime-I / Regime-II Duality Identity**:
For `2 ≤ z`, `1 ≤ E₀`, and `z ≤ D`, summing `crossingCollarRoughPartSlice_zero_duality`..`three_duality`
gives the exact finite-sum conservation law
`(R₀ + R₁ + R₂ + R₃) + (RegI₀ + RegI₁ + RegI₂ + RegI₃) + M₁ = -|𝒯| + |𝒮_{Ω=2}| - |𝒮_{Ω=3}|`. -/
theorem crossingCollarRoughPartSlices_global_duality
    {z E₀ D : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : z ≤ D) (N : ℕ) :
    (crossingCollarRoughPartSlice 0 z E₀ D N +
      crossingCollarRoughPartSlice 1 z E₀ D N +
      crossingCollarRoughPartSlice 2 z E₀ D N +
      crossingCollarRoughPartSlice 3 z E₀ D N) +
    (regimeIShiftedPrimeSlice 0 z E₀ D N +
      regimeIShiftedPrimeSlice 1 z E₀ D N +
      regimeIShiftedPrimeSlice 2 z E₀ D N +
      regimeIShiftedPrimeSlice 3 z E₀ D N) +
    crossingCollarMOnePrimeSum z E₀ D N =
    -((twinPrimesInWindow D N).card : ℝ) +
      ((siftedSemiprimeShifts z D N).card : ℝ) -
      ((siftedTriprimeShifts z D N).card : ℝ) := by
  have hD2 : 2 ≤ D := le_trans hz hD
  have h0 := crossingCollarRoughPartSlice_zero_duality z hE₀ hD2 N
  have h1 := crossingCollarRoughPartSlice_one_duality hz hE₀ hD N
  have h2 := crossingCollarRoughPartSlice_two_duality hz hE₀ hD2 N
  have h3 := crossingCollarRoughPartSlice_three_duality hz hE₀ hD2 N
  linarith only [h0, h1, h2, h3]

open Classical in
/-- **Upgraded Master Reduction to `TwinPrimeConjecture` ($H_1 = 2$) via Global Weighted 2-Point
Progression Dispersion, Local-Scale Top-Band Maynard II Triprime Sieve, and `J`-Piece Well-Factorable
Linear Sieve Weights**:
Advances `twinPrimeConjecture_of_twoPointProgShift_shortPrimeMaynardII_and_roughPartSlices` across
four structural fronts simultaneously:
1. **Top-band triprime restriction (`triprimeTopBandBoxes`, `x_b = Q₂ * L₂ > N^{99/100}`)**:
   applies the switched linear sieve exclusively to `triprimeTopBandBoxes` (where every box satisfies
   Maynard II Proposition 8.2 / BFI Theorem 1 double well-factorability in its actual local scale
   `x_b` via `eventually_triprimeTopBandBoxes_localScale_maynardII_doubleFactorable`), discharging
   all sub-top boxes unconditionally in `O(N^{99/100}) = o(W)`;
2. **Finite sum of `J` odd well-factorable weights (`IsOddWellFactorableSum J`)**:
   allows `lamPlus N` to be a finite sum of `J` odd well-factorable weights (`J` independent of `N`,
   as in Iwaniec 1980 Lemma 2; weakened further in
   `SplitWellFactorableAndReverseTwinLowerBound.lean` to `IsOddSplitWellFactorable J` with
   `∀ Q₁ Q₂` outside `∃ α β : Fin J → ℕ → ℝ` matching Maynard II Section 9) with explicit
   `(J : ℝ) * E_switch_rem N` transfer from single-weight `IsOddWellFactorable` equidistribution;
3. **Single global `(b, e)`-weighted 2-point correlation hypothesis (`weightedLongInnerTwoPointSum`)**:
   replaces the uniform `∀ b ∈ subBVLongInnerFineBoxes N, ∀ e ∈ smoothShortOddModuli` quantifier by
   the single global average `weightedLongInnerTwoPointSum ≤ C_avg * N / (1 + log N)^21` (a
   `(1 + log N)^{-23}` average saving over the unconditional `4 * N * (1 + log N)^2` trivial bound
   along sparse variable-step `x * (x + h * e)` progressions);
4. **Widened one-sided Regime-II + sieve-error budget (`≤ (1 / 500) * twinSieveScale C₂ N`)**:
   requires only the one-sided upper bound `R₀ + R₁ + R₂ + R₃ + E_disc + 2 * (E_switch_main + J * E_switch_rem) ≤ +0.002 W`
   (consistent with the conjectural Hardy–Littlewood–Buchstab heuristic prediction `-0.0888 W`,
   which is not assumed or deduced from duality). -/
theorem twinPrimeConjecture_of_weightedTwoPoint_topBandMaynardII_and_roughPartSlices
    {C₂ C_BV C_avg θ_switch ε : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCavg : 0 ≤ C_avg)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main E_switch_rem : ℕ → ℝ)
    (hrem_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ E_switch_rem N)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddWellFactorableSum J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ lam : ℕ → ℝ, IsOddWellFactorable ((N : ℝ) ^ θ_switch) lam →
        |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
          lam d *
            ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
                ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
          E_switch_rem N) ∧
      weightedLongInnerTwoPointSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N) N ≤
        C_avg * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_switch_rem N)) ≤
        (1 / 500 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hev_D2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ Dfn N := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hrpow.eventually_ge_atTop 2] with N hN
    exact Nat.le_floor hN
  -- Allocate each of the 8 unconditional/Type-I/Type-II `o(W)` terms cleanly so total budget = `7 / 1000 * W`:
  have hev_pp := oddRoughNonPrimeVonMangoldtSum_eventually_lt_twinSieveScale
    (C₂ := C₂) (ε := (1 / 2000 : ℝ)) hC₂ (by norm_num) Dfn Dfn (hev_D2.mono fun _ h => by omega)
  have hev_typeI := vaughanTypeIOddSmoothSum_eventually_lt_of_levelThird_liouville_bv
    (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 2000 : ℝ))
    hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv_liouville
  have hev_tri_unc := eventually_triprimeShortPrimeUncovered_card_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_tri_sub := eventually_triprimeSubTopBoxes_triples_card_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num) Dfn Dfn
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_lt
    (C₂ := C₂) (ε₀ := (1 / 2000 : ℝ)) hC₂ (by norm_num)
  have hev_np := eventually_abs_crossingCollarNonPrimeVonMangoldtSum_lt
    (C₂ := C₂) (ε₀ := (1 / 2000 : ℝ)) hC₂ (by norm_num)
  have hev_slices := eventually_subBV_shiftedPrimeSum_eq_roughPartSlices
  have hCd : (0 : ℝ) ≤ (2 : ℝ) ^ 19 := pow_nonneg zero_le_two 19
  have hCl : (0 : ℝ) ≤ 3 * (3 : ℝ) ^ 18 :=
    mul_nonneg zero_le_three (pow_nonneg zero_le_three 18)
  have hCunc : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ 18 :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg zero_le_three 18)
  have hbox_mass_zero : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_subBVFineBoxes_mass,
      eventually_subBVFineBoxes_fine] with N hN1 hmassN hfineN
    have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
    calc
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))
          ≤ ∑ b ∈ subBVFineBoxes N, ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hfineN b hb with ⟨_, _, _, _, _, _, _, _, _, _, hdy, _⟩
            simp only [Nat.sub_zero]
            calc (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)
                ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
                    ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
                    ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hdy (Nat.cast_nonneg _)
              _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
                    (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                      ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by ring
      _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ((1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1) :=
          mul_le_mul_of_nonneg_left hmassN (mul_nonneg hCd (pow_nonneg h1log_nn _))
      _ = ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
          rw [pow_add]; ring
  have hbox_u_zero : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        concreteU₂ N b ≤ N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
        (concreteU₂ N b : ℝ) ≤ (1 : ℝ) * ((concreteU₂ N b - 0 : ℕ) : ℝ) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨_, _, hUleN, hUlo, _, _, _, _, _, _, _, _⟩
      exact ⟨hUleN, hUlo, by simp⟩
  have hbox_fine_strip : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        1 ≤ concreteU₁ N b ∧ concreteU₁ N b ≤ concreteU₂ N b ∧ concreteU₂ N b ≤ N ∧
        1 ≤ concreteV₁ N b ∧ 2 ≤ concreteV₂ N b ∧ concreteV₁ N b ≤ concreteV₂ N b ∧
        concreteV₂ N b ≤ N ∧ 2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
        R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤
          (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
        Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
            (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨h1, h2, h3, _, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hU₀_geom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ subBVCutoff N ∧ subBVCutoff N ≤ N ∧ 1 ≤ subBVCutoff N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (subBVCutoff N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_subBVCutoff_UV₀]
      with N hN2 ⟨h1, hUD, hV1, _, _, hlo⟩
    have hDN : Dfn N ≤ N := by
      dsimp [Dfn]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ N)
      exact Nat.floor_le_of_le
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact ⟨h1, hUD.trans hDN, hV1, hlo⟩
  have hev_diag := unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale
    hC₂ (mul_nonneg hCd zero_le_one) zero_le_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (0 : ℝ) < 1 / 2000)
    (1 + 2 * 9) subBVFineBoxes (fun _ _ => 0) concreteU₂ concreteV₁ concreteV₂
    hbox_mass_zero hbox_u_zero
  have hev_logDisc := vaughanTypeIILogDiscSum_eventually_lt_twinSieveScale
    hC₂ zero_le_one hCd hCl (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2000)
    1 9 Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ eventually_subBVFineBoxes_mass hbox_fine_strip
  have hev_unc := vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale
    hC₂ hCunc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (10 / 100 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2000)
    Dfn Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    hU₀_geom eventually_subBVFineBoxes_cover
  have hev_wdisp := eventually_subBV_typeIIBoxSum_le_of_weightedTwoPoint
  have hev_wbud := eventually_weightedTwoPointBudget_lt
    (C₂ := C₂) (C_avg := C_avg) (ε₀ := (1 / 2000 : ℝ)) hC₂ hCavg (by norm_num)
  have hnet_pos : (13 / 1000 : ℝ) <
      pascadiBuchstabDensity (27 / 100) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) :=
    pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 2 / 1000) (C₂ := C₂) (by norm_num) (by norm_num) hC₂ ?_
  refine (hfreq.and_eventually
    (Filter.Eventually.and (Filter.eventually_ge_atTop 1)
      (Filter.Eventually.and hev_D2
        (Filter.Eventually.and hrem_nn
          (Filter.Eventually.and eventually_subBVCutoff_UV₀
            (Filter.Eventually.and eventually_subBVFineBoxes_tiling
              (Filter.Eventually.and hev_pp
                (Filter.Eventually.and hev_typeI
                  (Filter.Eventually.and hev_tri_unc
                    (Filter.Eventually.and hev_tri_sub
                      (Filter.Eventually.and hev_m1
                        (Filter.Eventually.and hev_np
                          (Filter.Eventually.and hev_slices
                            (Filter.Eventually.and hev_diag
                              (Filter.Eventually.and hev_logDisc
                                (Filter.Eventually.and hev_unc
                                  (Filter.Eventually.and hev_wdisp hev_wbud))))))))))))))))).mono ?_
  rintro N ⟨⟨hDs_lo, hDs_hi, hwf_sum, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hw2, hbud⟩,
    hN1_ge, hD2_N, hErem_nn, ⟨hU₀1, hU₀D, hV₀1, _, _, _⟩, ⟨hbox_sub, hbox_disj⟩,
    hpp_lt, htypeI_lt, htri_unc_lt, htri_sub_lt, ⟨_, hm1_lt⟩, hnp_lt, hslice_eq,
    hdiag_lt, hlog_lt, hunc_lt, hwdisp_le, hwbud_lt⟩
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1_ge
  have hDs1_r : (1 : ℝ) ≤ (D_switch N : ℝ) :=
    (Real.one_le_rpow hN1_r (by linarith only [hθ])).trans hDs_lo
  have hDs1 : 1 ≤ D_switch N := by exact_mod_cast hDs1_r
  have hDs_le_fl : D_switch N ≤ ⌊(N : ℝ) ^ θ_switch⌋₊ := Nat.le_floor hDs_hi
  have hwf_lift : IsOddWellFactorableSum J ((N : ℝ) ^ θ_switch) (lamPlus N) :=
    hwf_sum.mono hDs1_r hDs_hi
  have hrem_eq :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) =
      (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hDs_le_fl) fun d hd hnot => ?_
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    have hgt_nat : D_switch N < d := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩)
    have hzero : lamPlus N d = 0 := hwf_sum.support_zero d (Or.inr (Nat.cast_lt.mpr hgt_nat))
    rw [hzero, zero_mul]
  have hrem_hi :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) ≤
        (J : ℝ) * E_switch_rem N := by
    rw [hrem_eq]
    exact (le_abs_self _).trans
      (abs_sum_of_isOddWellFactorableSum hErem_nn _ _ hbfi hwf_lift)
  have hT_dec := siftedTriprimeShifts_card_le_topBandMain_add_discrepancy
    (z := Dfn N) (D := Dfn N) (N := N) (by omega : 1 ≤ Dfn N) hDs1 (lamPlus N) hlam_nn hlam_pr
  have hT_hi :
      ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
        (1 / 2000 : ℝ) * twinSieveScale C₂ N +
          (2 / (θ_switch - ε)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale C₂ N +
          E_switch_main N + (J : ℝ) * E_switch_rem N := by
    dsimp [Dfn] at htri_unc_lt htri_sub_lt hsw_main hrem_hi hT_dec ⊢
    linarith only [hT_dec, htri_unc_lt, htri_sub_lt, hsw_main, hrem_hi]
  -- Combine `hwdisp_le`, `hw2`, `hdiag_lt`, and `hwbud_lt`:
  have htypeII_box_hi :
      vaughanTypeIISmoothBoxFiberSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) ≤
        (1 / 1000 : ℝ) * twinSieveScale C₂ N := by
    dsimp only at hwdisp_le hwbud_lt
    have hmono_w :
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 3 *
            Real.sqrt (Real.sqrt
              (4 * weightedLongInnerTwoPointSum (Dfn N) (R_scale (10 / 100) N) N +
                2 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21)) ≤
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 3 *
            Real.sqrt (Real.sqrt
              (4 * (C_avg * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21) +
                2 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21)) := by
      have hL_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
        add_nonneg zero_le_one (Real.log_nonneg hN1_r)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
      dsimp [Dfn] at hw2 ⊢
      linarith only [hw2]
    have h1 := (le_abs_self _).trans hwdisp_le
    dsimp [Dfn] at h1 hmono_w hdiag_lt hwbud_lt ⊢
    linarith only [h1, hmono_w, hdiag_lt, hwbud_lt]
  have hexact := sum_siftedTwinCandidates_liouville_exact_vaughan_hyperbola
    (Dfn N) (R_scale (10 / 100) N) (subBVCutoff N) (subBVCutoff N) (Dfn N) N
    hD2_N hU₀1 hU₀D hV₀1 (subBVFineBoxes N)
    (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) hbox_sub hbox_disj
  have hcollar := oddRegimeIIVonMangoldtSum_eq_crossingCollarRegimeIISum
    (Dfn N) (Dfn N) N (one_le_R_scale (10 / 100) N)
  have hregII_split := crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime
    (Dfn N) N (one_le_R_scale (10 / 100) N) (by omega : 1 ≤ Dfn N)
  have hregII_hi :
      crossingCollarRegimeIISum (Dfn N) (R_scale (10 / 100) N) (Dfn N) N +
        E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_switch_rem N) ≤
      (3 / 1000 : ℝ) * twinSieveScale C₂ N := by
    rw [hregII_split]
    dsimp only at hslice_eq
    dsimp [Dfn] at hslice_eq hm1_lt hnp_lt hbud ⊢
    rw [hslice_eq]
    have hnp_hi := (le_abs_self _).trans hnp_lt.le
    linarith only [hbud, hm1_lt, hnp_hi]
  have htypeI_hi : vaughanTypeIOddSmoothSum (Dfn N) (R_scale (10 / 100) N)
      (subBVCutoff N) (subBVCutoff N) (Dfn N) N ≤ (1 / 2000 : ℝ) * twinSieveScale C₂ N :=
    (le_abs_self _).trans htypeI_lt.le
  have hlog_hi := (le_abs_self _).trans hlog_lt.le
  have hunc_hi := (le_abs_self _).trans hunc_lt.le
  have hpp_lo := (abs_lt.mp hpp_lt).1
  have hcast_sum :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) =
        ∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, (liouvilleSign (p + 2) : ℝ) := by
    push_cast; rfl
  have hliouv_upper :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) +
          E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_switch_rem N) ≤
        (6 / 1000 : ℝ) * twinSieveScale C₂ N := by
    rw [hcast_sum, hexact, hcollar]
    dsimp [Dfn] at htypeI_hi htypeII_box_hi hlog_hi hunc_hi hpp_lo hregII_hi ⊢
    linarith only [htypeI_hi, htypeII_box_hi, hlog_hi, hunc_hi, hpp_lo, hregII_hi]
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (1 / 1000 : ℝ) * twinSieveScale C₂ N +
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N +
        2 * (E_switch_main N + (J : ℝ) * E_switch_rem N) := by
    have hrew :
        2 * ((2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    dsimp [Dfn] at hT_hi ⊢
    linarith only [hT_hi, hrew]
  have hnet_eps : (9 / 1000 : ℝ) ≤
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
    linarith only [hnet_pos, hε_hi]
  have hmargin_W : (9 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_eps hW_nn
  dsimp [Dfn] at hcand_hi h2T hliouv_upper ⊢
  linarith only [hcand_hi, h2T, hliouv_upper, hmargin_W]

end TruthMines.TwinPrimeParityBarrier
