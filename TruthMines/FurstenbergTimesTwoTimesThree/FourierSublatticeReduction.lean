import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TruthMines.FurstenbergTimesTwoTimesThree.Basic

/-!
# Non-Weakening Fourier Sublattice Reductions and Rajchman Rigidity Collapse for Furstenberg `×2, ×3`

This module develops the Pontryagin–Fourier harmonic analysis of `(×p, ×q)`-invariant Borel
probability measures on `AddCircle (1 : ℝ)` (`measureFourierCoeff μ k = ∫ x, fourier k x ∂μ`) and
establishes three main theorems:

1. **Fourier Uniqueness & `×m`-Invariance of `haarAddCircle`**
   (`eq_haarAddCircle_iff_measureFourierCoeff_eq_zero`, `isTimesInvariant_haarAddCircle`):
   Using `span_fourier_closure_eq_top` on `C(AddCircle (1 : ℝ), ℂ)` and
   `ext_of_forall_integral_eq_of_IsFiniteMeasure`, two finite Borel measures on `AddCircle (1 : ℝ)`
   coincide iff all their Fourier coefficients agree; in particular a probability measure `μ`
   equals `AddCircle.haarAddCircle` iff `measureFourierCoeff μ k = 0` for all `k ≠ 0`, from which
   `IsTimesInvariant m AddCircle.haarAddCircle` follows for every `m ≥ 1`.

2. **Rajchman `×p`-Invariance Rigidity Collapse** (`eq_haarAddCircle_of_isTimesInvariant_of_rajchman`):
   Any `×p`-invariant (`p ≥ 2`) Borel probability measure `μ` on `AddCircle (1 : ℝ)` that is a
   **Rajchman measure** (`Tendsto (fun n : ℕ => measureFourierCoeff μ n) atTop (nhds 0)`) equals
   `AddCircle.haarAddCircle` unconditionally. Consequently, every putative counterexample to
   Furstenberg's `×2, ×3` Conjecture must be a singular **non-Rajchman** measure.

3. **Lacunary Van der Corput Amplification & Arbitrary-Modulus Sublattice Equivalence**
   (`norm_sq_measureFourierCoeff_le_lacunary_avg`, `eq_haarAddCircle_iff_sublattice_coprimeSix`,
   `furstenbergTimesTwoTimesThree_iff_arbitrarySublattice`):
   For any `×p`-invariant probability measure `μ`, any `t ≥ 1` (`B = p^t`), any `m : ℤ`, and any
   `R : ℕ`, expanding the `L²(μ)` variance of `∑_{i < R} fourier (m * B^(i+1))` yields
   $$R^2 \cdot \|\widehat{\mu}(m)\|^2 \le R + \sum_{i < R} \sum_{j < R,\, j \ne i} \|\widehat{\mu}(m(B^{i+1} - B^{j+1}))\|.$$
   Choosing `t = |(ZMod d_odd)ˣ|` (`2^t ≡ 1 (mod d_odd)`) ensures every off-diagonal difference
   `B^{i+1} - B^{j+1}` is divisible by the odd part `d_odd` of any prescribed modulus `D ≥ 1`.
   Combined with `{2, 3}`-smooth ray constancy, this proves a **strict, non-weakening reduction** of
   `FurstenbergTimesTwoTimesThreeConjecture`: to prove `μ = haarAddCircle`, it suffices that *there
   exists at least one* modulus `D ≥ 1` (allowed to depend on `μ`) such that
   `measureFourierCoeff μ (D * m) = 0` for every positive integer `m` coprime to `6`.
-/

set_option autoImplicit false

namespace TruthMines.FurstenbergTimesTwoTimesThree

open MeasureTheory MeasureTheory.Measure Filter Set Complex

/-- The `k`-th Fourier–Stieltjes coefficient `∫ x, e^{2π i k x} dμ(x)` of a Borel measure `μ` on
`AddCircle (1 : ℝ)`. -/
noncomputable def measureFourierCoeff (μ : Measure (AddCircle (1 : ℝ))) (k : ℤ) : ℂ :=
  ∫ x : AddCircle (1 : ℝ), fourier k x ∂μ

@[simp]
theorem measureFourierCoeff_zero (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ] :
    measureFourierCoeff μ 0 = 1 := by
  simp [measureFourierCoeff]

theorem measureFourierCoeff_neg (μ : Measure (AddCircle (1 : ℝ))) (k : ℤ) :
    measureFourierCoeff μ (-k) = starRingEnd ℂ (measureFourierCoeff μ k) := by
  unfold measureFourierCoeff
  simp_rw [fourier_neg]
  exact integral_conj

theorem norm_measureFourierCoeff_le_one (μ : Measure (AddCircle (1 : ℝ)))
    [IsProbabilityMeasure μ] (k : ℤ) :
    ‖measureFourierCoeff μ k‖ ≤ 1 := by
  unfold measureFourierCoeff
  calc
    ‖∫ x : AddCircle (1 : ℝ), fourier k x ∂μ‖
        ≤ ∫ x : AddCircle (1 : ℝ), ‖fourier k x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 1)
            (ae_of_all _ fun x => ?_)
          have h := ContinuousMap.norm_coe_le_norm (fourier (T := (1 : ℝ)) k) x
          rw [fourier_norm] at h
          exact h
    _ = 1 := by simp

theorem measureFourierCoeff_haarAddCircle_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    measureFourierCoeff (AddCircle.haarAddCircle (T := (1 : ℝ))) k = 0 := by
  unfold measureFourierCoeff
  exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
    (fourier_add_half_inv_index hk one_pos)

private theorem integrable_continuous_addCircle (μ : Measure (AddCircle (1 : ℝ)))
    [IsFiniteMeasure μ] (g : C(AddCircle (1 : ℝ), ℂ)) :
    Integrable g μ :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private theorem continuous_integral_continuousMap (μ : Measure (AddCircle (1 : ℝ)))
    [IsFiniteMeasure μ] :
    Continuous (fun g : C(AddCircle (1 : ℝ), ℂ) => ∫ x : AddCircle (1 : ℝ), g x ∂μ) := by
  refine Metric.continuous_iff.mpr fun g ε hε => ?_
  let M : ℝ := μ.real Set.univ + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    linarith
  refine ⟨ε / M, div_pos hε hM_pos, fun h hdist => ?_⟩
  rw [Complex.dist_eq, ← integral_sub (integrable_continuous_addCircle μ h)
    (integrable_continuous_addCircle μ g)]
  calc
    ‖∫ x : AddCircle (1 : ℝ), (h x - g x) ∂μ‖
        ≤ ∫ x : AddCircle (1 : ℝ), ‖h x - g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : AddCircle (1 : ℝ), ‖h - g‖ ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const ‖h - g‖) (ae_of_all _ fun x => ?_)
          exact ContinuousMap.norm_coe_le_norm (h - g) x
    _ = ‖h - g‖ * μ.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ ‖h - g‖ * M := by
          have : μ.real Set.univ ≤ M := by dsimp [M]; linarith
          exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ < (ε / M) * M := by
          rw [ ← dist_eq_norm ]
          exact mul_lt_mul_of_pos_right hdist hM_pos
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hM_pos)

/-- **Fourier Uniqueness Theorem on `AddCircle (1 : ℝ)`**:
Two finite Borel measures on `AddCircle (1 : ℝ)` with identical Fourier coefficients are equal. -/
theorem measure_eq_of_measureFourierCoeff_eq
    (μ ν : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k : ℤ, measureFourierCoeff μ k = measureFourierCoeff ν k) :
    μ = ν := by
  let S : Set C(AddCircle (1 : ℝ), ℂ) :=
    {g | ∫ x : AddCircle (1 : ℝ), g x ∂μ = ∫ x : AddCircle (1 : ℝ), g x ∂ν}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_integral_continuousMap μ) (continuous_integral_continuousMap ν)
  have h_span : (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) : Set C(AddCircle (1 : ℝ), ℂ)) ⊆ S := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨k, rfl⟩
      exact h k
    · simp [S]
    · intro g₁ g₂ _ _ hg₁ hg₂
      show ∫ x, (g₁ x + g₂ x) ∂μ = ∫ x, (g₁ x + g₂ x) ∂ν
      rw [integral_add (integrable_continuous_addCircle μ g₁) (integrable_continuous_addCircle μ g₂),
        integral_add (integrable_continuous_addCircle ν g₁) (integrable_continuous_addCircle ν g₂),
        hg₁, hg₂]
    · intro c g₁ _ hg₁
      show ∫ x, (c * g₁ x) ∂μ = ∫ x, (c * g₁ x) ∂ν
      rw [integral_const_mul, integral_const_mul, hg₁]
  have h_all : ∀ g : C(AddCircle (1 : ℝ), ℂ),
      ∫ x : AddCircle (1 : ℝ), g x ∂μ = ∫ x : AddCircle (1 : ℝ), g x ∂ν := by
    intro g
    have htop : g ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]
      trivial
    exact (closure_minimal h_span hS_closed) htop
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hg := congrArg Complex.re (h_all g)
  have hμ_int : (∫ x : AddCircle (1 : ℝ), (f x : ℂ) ∂μ) = ↑(∫ x : AddCircle (1 : ℝ), f x ∂μ) :=
    integral_ofReal
  have hν_int : (∫ x : AddCircle (1 : ℝ), (f x : ℂ) ∂ν) = ↑(∫ x : AddCircle (1 : ℝ), f x ∂ν) :=
    integral_ofReal
  change (∫ x : AddCircle (1 : ℝ), (f x : ℂ) ∂μ).re = (∫ x : AddCircle (1 : ℝ), (f x : ℂ) ∂ν).re at hg
  simpa [hμ_int, hν_int] using hg

/-- A Borel probability measure `μ` on `AddCircle (1 : ℝ)` equals `AddCircle.haarAddCircle`
if and only if all its nonzero Fourier coefficients vanish. -/
theorem eq_haarAddCircle_iff_measureFourierCoeff_eq_zero
    (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ] :
    μ = AddCircle.haarAddCircle ↔ ∀ k : ℤ, k ≠ 0 → measureFourierCoeff μ k = 0 := by
  constructor
  · rintro rfl k hk
    exact measureFourierCoeff_haarAddCircle_of_ne_zero hk
  · intro hk0
    apply measure_eq_of_measureFourierCoeff_eq
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · rw [hk0 k hk, measureFourierCoeff_haarAddCircle_of_ne_zero hk]

/-- Normalized Haar measure on `AddCircle (1 : ℝ)` is `×m`-invariant for every `m ≥ 1`. -/
theorem isTimesInvariant_haarAddCircle {m : ℕ} (hm : 1 ≤ m) :
    IsTimesInvariant m (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  unfold IsTimesInvariant
  have : IsProbabilityMeasure (Measure.map (circleMulMap m) (AddCircle.haarAddCircle (T := (1 : ℝ)))) :=
    ⟨by rw [Measure.map_apply (measurable_circleMulMap m) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [eq_haarAddCircle_iff_measureFourierCoeff_eq_zero]
  intro k hk
  unfold measureFourierCoeff
  rw [integral_map (measurable_circleMulMap m).aemeasurable (fourier k).continuous.aestronglyMeasurable]
  simp_rw [fourier_comp_circleMulMap]
  have hmk : (m : ℤ) * k ≠ 0 := mul_ne_zero (by omega) hk
  exact measureFourierCoeff_haarAddCircle_of_ne_zero hmk

/-! ### Multiplicative Ray Invariance and Rajchman Rigidity Collapse -/

/-- `×m`-invariance fixes Fourier coefficients along multiplication by `m`. -/
theorem measureFourierCoeff_mul_of_isTimesInvariant {m : ℕ} {μ : Measure (AddCircle (1 : ℝ))}
    (h : IsTimesInvariant m μ) (k : ℤ) :
    measureFourierCoeff μ ((m : ℤ) * k) = measureFourierCoeff μ k := by
  conv_rhs => rw [← h]
  unfold measureFourierCoeff
  rw [integral_map (measurable_circleMulMap m).aemeasurable (fourier k).continuous.aestronglyMeasurable]
  simp_rw [fourier_comp_circleMulMap]

/-- Joint `(×2, ×3)`-invariance forces Fourier coefficients to be constant on every `{2, 3}`-smooth
ray `{2^a * 3^b * k : a, b ∈ ℕ}`. -/
theorem measureFourierCoeff_smooth_ray {μ : Measure (AddCircle (1 : ℝ))}
    (h2 : IsTimesInvariant 2 μ) (h3 : IsTimesInvariant 3 μ) (a b : ℕ) (k : ℤ) :
    measureFourierCoeff μ ((2 : ℤ) ^ a * (3 : ℤ) ^ b * k) = measureFourierCoeff μ k := by
  have hpow : IsTimesInvariant (2 ^ a * 3 ^ b) μ := h2.pow_mul_pow h3 a b
  have hcast : ((2 ^ a * 3 ^ b : ℕ) : ℤ) = (2 : ℤ) ^ a * (3 : ℤ) ^ b := by push_cast; rfl
  rw [← hcast]
  exact measureFourierCoeff_mul_of_isTimesInvariant hpow k

/-- A Borel measure `μ` on `AddCircle (1 : ℝ)` is a **Rajchman measure** if its Fourier coefficients
decay to `0` at infinity (`lim_{n → ∞} \hat{μ}(n) = 0`). -/
def IsRajchmanMeasure (μ : Measure (AddCircle (1 : ℝ))) : Prop :=
  Tendsto (fun n : ℕ => measureFourierCoeff μ (n : ℤ)) atTop (nhds 0)

/-- **Rajchman `×p`-Invariance Rigidity Collapse** (cf. Lyons 1988 on Rajchman vs. singular
`(×p, ×q)` measures):
For any `p ≥ 2`, every `×p`-invariant Rajchman Borel probability measure on `AddCircle (1 : ℝ)`
equals `AddCircle.haarAddCircle`. -/
theorem eq_haarAddCircle_of_isTimesInvariant_of_rajchman {p : ℕ} (hp : 2 ≤ p)
    {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (hinv : IsTimesInvariant p μ) (hraj : IsRajchmanMeasure μ) :
    μ = AddCircle.haarAddCircle := by
  have hpos : ∀ n : ℕ, 0 < n → measureFourierCoeff μ (n : ℤ) = 0 := by
    intro n hn
    have hconst : ∀ a : ℕ, measureFourierCoeff μ ((p ^ a * n : ℕ) : ℤ) = measureFourierCoeff μ (n : ℤ) := by
      intro a
      rw [Nat.cast_mul]
      exact measureFourierCoeff_mul_of_isTimesInvariant (hinv.pow a) (n : ℤ)
    have hgrow : Tendsto (fun a : ℕ => p ^ a * n) atTop atTop :=
      tendsto_atTop_mono (fun a => Nat.le_mul_of_pos_right (p ^ a) hn)
        (tendsto_pow_atTop_atTop_of_one_lt hp)
    have hlim0 : Tendsto (fun a : ℕ => measureFourierCoeff μ ((p ^ a * n : ℕ) : ℤ)) atTop (nhds 0) :=
      hraj.comp hgrow
    have hlimc : Tendsto (fun a : ℕ => measureFourierCoeff μ ((p ^ a * n : ℕ) : ℤ)) atTop
        (nhds (measureFourierCoeff μ (n : ℤ))) := by
      simp_rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlimc hlim0
  rw [eq_haarAddCircle_iff_measureFourierCoeff_eq_zero]
  intro k hk
  rcases lt_trichotomy k 0 with hlt | rfl | hgt
  · have hpos_neg : 0 < (-k).toNat := Int.pos_iff_toNat_pos.mp (by omega)
    have hk_nat : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hk_eq : -((-k).toNat : ℤ) = k := by omega
    rw [← hk_eq, measureFourierCoeff_neg, hpos (-k).toNat hpos_neg, map_zero]
  · exact absurd rfl hk
  · have hpos_k : 0 < k.toNat := Int.pos_iff_toNat_pos.mp hgt
    have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hgt)
    rw [← hk_eq]
    exact hpos k.toNat hpos_k

/-! ### `{2, 3}`-Factorization and Coprime-to-`6` Equivalence -/

/-- Every positive integer `n > 0` factors as `2^a * 3^b * m` with `m > 0` and `Nat.Coprime m 6`. -/
theorem exists_two_three_coprimeSix_factorization :
    ∀ n : ℕ, 0 < n → ∃ a b m : ℕ, 0 < m ∧ Nat.Coprime m 6 ∧ n = 2 ^ a * 3 ^ b * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h2 : 2 ∣ n
    · rcases h2 with ⟨n', rfl⟩
      have hn'_pos : 0 < n' := by omega
      have hn'_lt : n' < 2 * n' := by omega
      rcases ih n' hn'_lt hn'_pos with ⟨a, b, m, hm_pos, hm_cop, h_eq⟩
      refine ⟨a + 1, b, m, hm_pos, hm_cop, ?_⟩
      rw [h_eq]; ring
    · by_cases h3 : 3 ∣ n
      · rcases h3 with ⟨n', rfl⟩
        have hn'_pos : 0 < n' := by omega
        have hn'_lt : n' < 3 * n' := by omega
        rcases ih n' hn'_lt hn'_pos with ⟨a, b, m, hm_pos, hm_cop, h_eq⟩
        refine ⟨a, b + 1, m, hm_pos, hm_cop, ?_⟩
        rw [h_eq]; ring
      · refine ⟨0, 0, n, hn, ?_, by simp⟩
        have hcop2 : Nat.Coprime n 2 :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
        have hcop3 : Nat.Coprime n 3 :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3 |>.symm
        exact hcop2.mul_right hcop3

/-- A jointly `(×2, ×3)`-invariant Borel probability measure `μ` equals `AddCircle.haarAddCircle`
if and only if `measureFourierCoeff μ m = 0` for all positive integers `m` coprime to `6`. -/
theorem eq_haarAddCircle_iff_coprimeSix_fourier_eq_zero
    {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (h2 : IsTimesInvariant 2 μ) (h3 : IsTimesInvariant 3 μ) :
    μ = AddCircle.haarAddCircle ↔
      ∀ m : ℕ, 0 < m → Nat.Coprime m 6 → measureFourierCoeff μ (m : ℤ) = 0 := by
  rw [eq_haarAddCircle_iff_measureFourierCoeff_eq_zero]
  constructor
  · intro hall m hm _
    exact hall (m : ℤ) (by omega)
  · intro hcop6 k hk
    have hpos_nat : ∀ n : ℕ, 0 < n → measureFourierCoeff μ (n : ℤ) = 0 := by
      intro n hn
      rcases exists_two_three_coprimeSix_factorization n hn with ⟨a, b, m, hm_pos, hm_cop, rfl⟩
      have hcast : ((2 ^ a * 3 ^ b * m : ℕ) : ℤ) = (2 : ℤ) ^ a * (3 : ℤ) ^ b * (m : ℤ) := by
        push_cast; rfl
      rw [hcast, measureFourierCoeff_smooth_ray h2 h3 a b (m : ℤ)]
      exact hcop6 m hm_pos hm_cop
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · have hpos_neg : 0 < (-k).toNat := Int.pos_iff_toNat_pos.mp (by omega)
      have hk_nat : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have hk_eq : -((-k).toNat : ℤ) = k := by omega
      rw [← hk_eq, measureFourierCoeff_neg, hpos_nat (-k).toNat hpos_neg, map_zero]
    · exact absurd rfl hk
    · have hpos_k : 0 < k.toNat := Int.pos_iff_toNat_pos.mp hgt
      have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hgt)
      rw [← hk_eq]
      exact hpos_nat k.toNat hpos_k

/-! ### Lacunary Van der Corput / Bessel Amplification and Arbitrary-Modulus Sublattice Equivalence -/

/-- General `L²(μ)` variance bound for any finite Fourier sum `∑_{i < R} fourier (freq i)` on a
probability space `(AddCircle (1 : ℝ), μ)`. -/
theorem norm_integral_fourier_sum_sq_le
    (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ]
    (freq : ℕ → ℤ) (R : ℕ) :
    ‖∑ i ∈ Finset.range R, measureFourierCoeff μ (freq i)‖ ^ 2 ≤
      (R : ℝ) + ∑ i ∈ Finset.range R, ∑ j ∈ (Finset.range R).erase i,
        ‖measureFourierCoeff μ (freq i - freq j)‖ := by
  let S : AddCircle (1 : ℝ) → ℂ :=
    fun x => ∑ i ∈ Finset.range R, fourier (freq i) x
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun i _ => (fourier (freq i)).continuous
  have hS_int : Integrable S μ :=
    hS_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace S)
  have hint_S : (∫ x, S x ∂μ) = ∑ i ∈ Finset.range R, measureFourierCoeff μ (freq i) := by
    unfold S measureFourierCoeff
    exact integral_finsetSum _ fun i _ => integrable_continuous_addCircle μ (fourier (freq i))
  have hnorm_lhs : ‖∑ i ∈ Finset.range R, measureFourierCoeff μ (freq i)‖ ≤ ∫ x, ‖S x‖ ∂μ := by
    rw [← hint_S]
    exact norm_integral_le_integral_norm S
  have hsq_lhs : ‖∑ i ∈ Finset.range R, measureFourierCoeff μ (freq i)‖ ^ 2 ≤ (∫ x, ‖S x‖ ∂μ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_lhs 2
  let a : ℝ := ∫ x, ‖S x‖ ∂μ
  have hS_norm_int : Integrable (fun x => ‖S x‖) μ := hS_int.norm
  have hS_sq_int : Integrable (fun x => ‖S x‖ ^ 2) μ :=
    (hS_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcauchy : a ^ 2 ≤ ∫ x, ‖S x‖ ^ 2 ∂μ := by
    have hvar : 0 ≤ ∫ x, (‖S x‖ - a) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hadd1 := integral_add (μ := μ)
      (f := fun x => ‖S x‖ ^ 2 - 2 * a * ‖S x‖) (g := fun _ => a ^ 2)
      (hS_sq_int.sub (hS_norm_int.const_mul (2 * a))) (integrable_const (a ^ 2))
    have hsub1 := integral_sub (μ := μ)
      (f := fun x => ‖S x‖ ^ 2) (g := fun x => 2 * a * ‖S x‖)
      hS_sq_int (hS_norm_int.const_mul (2 * a))
    have hexp : (∫ x, (‖S x‖ - a) ^ 2 ∂μ) =
        (∫ x, ((‖S x‖ ^ 2 - 2 * a * ‖S x‖) + a ^ 2) ∂μ) := by
      congr 1; ext x; ring
    have hconst_int : (∫ _ : AddCircle (1 : ℝ), a ^ 2 ∂μ) = a ^ 2 := by simp
    rw [hexp, hadd1, hsub1, integral_const_mul, hconst_int] at hvar
    dsimp [a] at hvar ⊢
    linarith
  have hpointwise_c :
      (fun x : AddCircle (1 : ℝ) => ((‖S x‖ ^ 2 : ℝ) : ℂ)) =
      fun x => ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R, fourier (freq i - freq j) x := by
    ext x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    change (∑ i ∈ Finset.range R, fourier (freq i) x) *
        (starRingEnd ℂ) (∑ j ∈ Finset.range R, fourier (freq j) x) = _
    rw [_root_.map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]
  have hint_c :
      ((∫ x, ‖S x‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R, measureFourierCoeff μ (freq i - freq j) := by
    have hofReal : ((∫ x, ‖S x‖ ^ 2 ∂μ : ℝ) : ℂ) = ∫ x, ((‖S x‖ ^ 2 : ℝ) : ℂ) ∂μ :=
      integral_ofReal.symm
    rw [hofReal, hpointwise_c]
    rw [integral_finsetSum _ fun i _ =>
      (continuous_finsetSum _ fun j _ => (fourier (freq i - freq j)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold measureFourierCoeff
    exact integral_finsetSum _ fun j _ =>
      integrable_continuous_addCircle μ (fourier (freq i - freq j))
  have hint_re :
      (∫ x, ‖S x‖ ^ 2 ∂μ) =
      ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R, (measureFourierCoeff μ (freq i - freq j)).re := by
    have hre := congrArg Complex.re hint_c
    simpa [Complex.re_sum] using hre
  rw [hint_re] at hcauchy
  have hsplit_sum :
      (∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
        (measureFourierCoeff μ (freq i - freq j)).re) ≤
      (R : ℝ) + ∑ i ∈ Finset.range R, ∑ j ∈ (Finset.range R).erase i,
        ‖measureFourierCoeff μ (freq i - freq j)‖ := by
    have hrow : ∀ i ∈ Finset.range R,
        (∑ j ∈ Finset.range R, (measureFourierCoeff μ (freq i - freq j)).re) ≤
        1 + ∑ j ∈ (Finset.range R).erase i, ‖measureFourierCoeff μ (freq i - freq j)‖ := by
      intro i hi
      rw [← Finset.add_sum_erase _ _ hi]
      have hdiag : (measureFourierCoeff μ (freq i - freq i)).re = 1 := by
        simp [measureFourierCoeff_zero]
      rw [hdiag]
      have hsum_re := Finset.sum_le_sum fun j (_ : j ∈ (Finset.range R).erase i) => Complex.re_le_norm (measureFourierCoeff μ (freq i - freq j))
      linarith
    calc
      (∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
          (measureFourierCoeff μ (freq i - freq j)).re)
          ≤ ∑ i ∈ Finset.range R,
              (1 + ∑ j ∈ (Finset.range R).erase i, ‖measureFourierCoeff μ (freq i - freq j)‖) :=
            Finset.sum_le_sum hrow
      _ = (R : ℝ) + ∑ i ∈ Finset.range R, ∑ j ∈ (Finset.range R).erase i,
            ‖measureFourierCoeff μ (freq i - freq j)‖ := by
            rw [Finset.sum_add_distrib]
            simp
  exact le_trans hsq_lhs (le_trans hcauchy hsplit_sum)

theorem norm_sq_measureFourierCoeff_le_lacunary_avg
    {p : ℕ} {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (hinv : IsTimesInvariant p μ) (t : ℕ) (m : ℤ) (R : ℕ) :
    ((R : ℝ) ^ 2) * ‖measureFourierCoeff μ m‖ ^ 2 ≤
      (R : ℝ) + ∑ i ∈ Finset.range R, ∑ j ∈ (Finset.range R).erase i,
        ‖measureFourierCoeff μ (m * (((p : ℤ) ^ t) ^ (i + 1) - ((p : ℤ) ^ t) ^ (j + 1)))‖ := by
  let B : ℤ := (p : ℤ) ^ t
  have hterm : ∀ i : ℕ, measureFourierCoeff μ (m * B ^ (i + 1)) = measureFourierCoeff μ m := by
    intro i
    have hBpow : m * B ^ (i + 1) = ((p ^ (t * (i + 1)) : ℕ) : ℤ) * m := by
      change m * ((p : ℤ) ^ t) ^ (i + 1) = ((p ^ (t * (i + 1)) : ℕ) : ℤ) * m
      rw [Nat.cast_pow, pow_mul, mul_comm]
    rw [hBpow]
    exact measureFourierCoeff_mul_of_isTimesInvariant (hinv.pow (t * (i + 1))) m
  have hlhs : ‖∑ i ∈ Finset.range R, measureFourierCoeff μ (m * B ^ (i + 1))‖ ^ 2 =
      ((R : ℝ) ^ 2) * ‖measureFourierCoeff μ m‖ ^ 2 := by
    simp [hterm, mul_pow]
  have hmain := norm_integral_fourier_sum_sq_le μ (fun i => m * B ^ (i + 1)) R
  rw [hlhs] at hmain
  simpa [B, mul_sub] using hmain

private theorem sub_one_dvd_pow_sub_one (B : ℤ) : ∀ k : ℕ, (B - 1) ∣ (B ^ k - 1)
  | 0 => by simp
  | k + 1 => by
      have h : B ^ (k + 1) - 1 = B * (B ^ k - 1) + (B - 1) := by ring
      rw [h]
      exact dvd_add (dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one B k) B) (dvd_refl _)

private theorem exists_pow_two_sub_one_dvd_of_odd {d : ℕ} (hd_pos : 0 < d) (hd_odd : d % 2 = 1) :
    ∃ t : ℕ, 1 ≤ t ∧ (d : ℤ) ∣ ((2 : ℤ) ^ t - 1) := by
  by_cases hd1 : d = 1
  · subst hd1
    exact ⟨1, le_rfl, one_dvd _⟩
  · have : NeZero d := ⟨by omega⟩
    have hcop : Nat.Coprime 2 d :=
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd_odd)).symm
    let u : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hcop
    let t : ℕ := Fintype.card (ZMod d)ˣ
    have ht_pos : 1 ≤ t := Fintype.card_pos
    have hu_pow : u ^ t = 1 := pow_card_eq_one
    have hzmod : ((2 : ZMod d) ^ t) = 1 := by
      have hval := congrArg (fun x : (ZMod d)ˣ => (x : ZMod d)) hu_pow
      simpa [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using hval
    refine ⟨t, ht_pos, ?_⟩
    have hnat_dvd : d ∣ (2 ^ t - 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h1le : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hzmod, sub_self]
    have h1le : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
    have hcast : (((2 ^ t - 1 : ℕ) : ℤ)) = (2 : ℤ) ^ t - 1 := by
      rw [Nat.cast_sub h1le]; push_cast; rfl
    rw [← hcast]
    exact Int.natCast_dvd_natCast.mpr hnat_dvd

/-- **Arbitrary-Modulus Sublattice Vanishing Criterion**:
For *any* positive integer `D ≥ 1`, a jointly `(×2, ×3)`-invariant Borel probability measure `μ` on
`AddCircle (1 : ℝ)` equals `AddCircle.haarAddCircle` if and only if `measureFourierCoeff μ (D * m) = 0`
for every positive integer `m` coprime to `6`. -/
theorem eq_haarAddCircle_iff_sublattice_coprimeSix
    {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (h2 : IsTimesInvariant 2 μ) (h3 : IsTimesInvariant 3 μ)
    {D : ℕ} (hD : 0 < D) :
    μ = AddCircle.haarAddCircle ↔
      ∀ m : ℕ, 0 < m → Nat.Coprime m 6 → measureFourierCoeff μ ((D : ℤ) * (m : ℤ)) = 0 := by
  constructor
  · rintro rfl m hm _
    exact measureFourierCoeff_haarAddCircle_of_ne_zero (by positivity)
  · intro hD_vanish
    -- Factor `D = 2^a * 3^b * d₀` with `Nat.Coprime d₀ 6`
    rcases exists_two_three_coprimeSix_factorization D hD with ⟨aD, bD, d₀, hd₀_pos, hd₀_cop, rfl⟩
    -- First show `measureFourierCoeff μ k = 0` for EVERY nonzero integer `k` divisible by `d₀`
    have hd₀_mult_zero : ∀ k : ℤ, k ≠ 0 → (d₀ : ℤ) ∣ k → measureFourierCoeff μ k = 0 := by
      intro k hk hdvd
      have hpos_mult : ∀ n : ℕ, 0 < n → d₀ ∣ n → measureFourierCoeff μ (n : ℤ) = 0 := by
        intro n hn hdn
        rcases hdn with ⟨q, rfl⟩
        have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hn
        rcases exists_two_three_coprimeSix_factorization q hq_pos with ⟨aq, bq, mq, hmq_pos, hmq_cop, rfl⟩
        have hstep2 : measureFourierCoeff μ ((d₀ * mq : ℕ) : ℤ) = 0 := by
          have heq : (((2 ^ aD * 3 ^ bD * d₀ : ℕ) : ℤ) * (mq : ℤ)) =
              (2 : ℤ) ^ aD * (3 : ℤ) ^ bD * ((d₀ * mq : ℕ) : ℤ) := by
            push_cast; ring
          have h0 := hD_vanish mq hmq_pos hmq_cop
          rw [heq, measureFourierCoeff_smooth_ray h2 h3 aD bD ((d₀ * mq : ℕ) : ℤ)] at h0
          exact h0
        have heq2 : ((d₀ * (2 ^ aq * 3 ^ bq * mq) : ℕ) : ℤ) =
            (2 : ℤ) ^ aq * (3 : ℤ) ^ bq * ((d₀ * mq : ℕ) : ℤ) := by
          push_cast; ring
        rw [heq2, measureFourierCoeff_smooth_ray h2 h3 aq bq ((d₀ * mq : ℕ) : ℤ)]
        exact hstep2
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · have hknat_pos : 0 < (-k).toNat := Int.pos_iff_toNat_pos.mp (by omega)
        have hk_neg : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        have hdvd_nat : d₀ ∣ (-k).toNat :=
          Int.natCast_dvd_natCast.mp (by rw [hk_neg]; exact dvd_neg.mpr hdvd)
        have hk_eq : -((-k).toNat : ℤ) = k := by omega
        rw [← hk_eq, measureFourierCoeff_neg, hpos_mult (-k).toNat hknat_pos hdvd_nat, map_zero]
      · exact absurd rfl hk
      · have hknat_pos : 0 < k.toNat := Int.pos_iff_toNat_pos.mp hgt
        have hdvd_nat : d₀ ∣ k.toNat := by
          have hk_pos : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hgt)
          exact Int.natCast_dvd_natCast.mp (by rwa [hk_pos])
        have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hgt)
        rw [← hk_eq]
        exact hpos_mult k.toNat hknat_pos hdvd_nat
    -- Now use `2^t ≡ 1 (mod d₀)` and `norm_sq_measureFourierCoeff_le_lacunary_avg` to deduce `\hat{μ}(m) = 0` for all `m > 0`
    have hd₀_odd : d₀ % 2 = 1 := by
      have hcop2 : Nat.Coprime d₀ 2 := (Nat.coprime_mul_iff_right.mp (show Nat.Coprime d₀ (2 * 3) from hd₀_cop)).1
      exact Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop2)
    obtain ⟨t, ht_pos, hd₀_dvd_Bt⟩ := exists_pow_two_sub_one_dvd_of_odd hd₀_pos hd₀_odd
    rw [eq_haarAddCircle_iff_coprimeSix_fourier_eq_zero h2 h3]
    intro m hm_pos _
    let B : ℤ := (2 : ℤ) ^ t
    have hoff_zero : ∀ R : ℕ, ∀ i ∈ Finset.range R, ∀ j ∈ (Finset.range R).erase i,
        measureFourierCoeff μ ((m : ℤ) * (B ^ (i + 1) - B ^ (j + 1))) = 0 := by
      intro R i _ j hj
      have hne_ij : j ≠ i := (Finset.mem_erase.mp hj).1
      have hBij_ne : B ^ (i + 1) - B ^ (j + 1) ≠ 0 := by
        intro hsub
        have heq_pow : ((2 : ℤ) ^ t) ^ (i + 1) = ((2 : ℤ) ^ t) ^ (j + 1) :=
          sub_eq_zero.mp hsub
        have hB_nat : (2 ^ t : ℕ) ^ (i + 1) = (2 ^ t : ℕ) ^ (j + 1) := by
          apply Nat.cast_injective (R := ℤ)
          push_cast
          exact heq_pow
        have hbase_gt1 : 1 < 2 ^ t := by
          have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht_pos
          omega
        have hij_eq : i + 1 = j + 1 := Nat.pow_right_injective hbase_gt1 hB_nat
        omega
      have hprod_ne : (m : ℤ) * (B ^ (i + 1) - B ^ (j + 1)) ≠ 0 :=
        mul_ne_zero (by omega) hBij_ne
      have hdvd_diff : (d₀ : ℤ) ∣ (B ^ (i + 1) - B ^ (j + 1)) := by
        have hB_sub1 : (d₀ : ℤ) ∣ (B - 1) := hd₀_dvd_Bt
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hfac : B ^ (i + 1) - B ^ (j + 1) = -(B ^ (i + 1) * (B ^ (j - i) - 1)) := by
            have hj_eq : j + 1 = (i + 1) + (j - i) := by omega
            rw [hj_eq, pow_add]; ring
          rw [hfac]
          exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_trans hB_sub1 (sub_one_dvd_pow_sub_one B (j - i))) _)
        · exact absurd rfl hne_ij
        · have hfac : B ^ (i + 1) - B ^ (j + 1) = B ^ (j + 1) * (B ^ (i - j) - 1) := by
            have hi_eq : i + 1 = (j + 1) + (i - j) := by omega
            rw [hi_eq, pow_add]; ring
          rw [hfac]
          exact dvd_mul_of_dvd_right (dvd_trans hB_sub1 (sub_one_dvd_pow_sub_one B (i - j))) _
      exact hd₀_mult_zero _ hprod_ne (dvd_mul_of_dvd_right hdvd_diff (m : ℤ))
    -- Apply `norm_sq_measureFourierCoeff_le_lacunary_avg` for every `R ≥ 1`
    by_contra hne0
    have hnorm_pos : 0 < ‖measureFourierCoeff μ (m : ℤ)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne0)
    obtain ⟨R, hR⟩ := exists_nat_gt (1 / (‖measureFourierCoeff μ (m : ℤ)‖ ^ 2))
    have hR_pos : (0 : ℝ) < (R : ℝ) := lt_trans (div_pos one_pos hnorm_pos) hR
    have hbound := norm_sq_measureFourierCoeff_le_lacunary_avg h2 t (m : ℤ) R
    have hsum_zero :
        (∑ i ∈ Finset.range R, ∑ j ∈ (Finset.range R).erase i,
          ‖measureFourierCoeff μ ((m : ℤ) * (B ^ (i + 1) - B ^ (j + 1)))‖) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [hoff_zero R i hi j hj, norm_zero]
    change ((R : ℝ) ^ 2) * ‖measureFourierCoeff μ (m : ℤ)‖ ^ 2 ≤
      (R : ℝ) + ∑ i ∈ Finset.range R, ∑ j ∈ (Finset.range R).erase i,
        ‖measureFourierCoeff μ ((m : ℤ) * (B ^ (i + 1) - B ^ (j + 1)))‖ at hbound
    rw [hsum_zero, add_zero] at hbound
    have hgt1 : (1 : ℝ) < (R : ℝ) * (‖measureFourierCoeff μ (m : ℤ)‖ ^ 2) :=
      (div_lt_iff₀ hnorm_pos).mp hR
    nlinarith

/-- **Non-Weakening Arbitrary-Sublattice Equivalence for `FurstenbergTimesTwoTimesThreeConjecture`**:
`FurstenbergTimesTwoTimesThreeConjecture` holds if and only if for every atomless jointly
`(×2, ×3)`-ergodic Borel probability measure `μ` on `AddCircle (1 : ℝ)`, *there exists at least one*
modulus `D ≥ 1` (allowed to depend on `μ`) such that `measureFourierCoeff μ (D * m) = 0` for all
positive integers `m` coprime to `6`. -/
theorem furstenbergTimesTwoTimesThree_iff_arbitrarySublattice :
    FurstenbergTimesTwoTimesThreeConjecture ↔
      ∀ (μ : Measure (AddCircle (1 : ℝ))),
        IsProbabilityMeasure μ →
        NullSingletonClass μ →
        IsJointlyTimesErgodic 2 3 μ →
        ∃ D : ℕ, 0 < D ∧
          ∀ m : ℕ, 0 < m → Nat.Coprime m 6 → measureFourierCoeff μ ((D : ℤ) * (m : ℤ)) = 0 := by
  constructor
  · intro hF μ hprob hatom herg
    have hμ := hF μ hprob hatom herg
    refine ⟨1, Nat.one_pos, fun m hm _ => ?_⟩
    rw [hμ]
    exact measureFourierCoeff_haarAddCircle_of_ne_zero (by positivity)
  · intro hSub μ hprob hatom herg
    have := hprob
    obtain ⟨D, hD_pos, hD_vanish⟩ := hSub μ hprob hatom herg
    exact (eq_haarAddCircle_iff_sublattice_coprimeSix herg.invariant_left herg.invariant_right hD_pos).mpr
      hD_vanish

end TruthMines.FurstenbergTimesTwoTimesThree
