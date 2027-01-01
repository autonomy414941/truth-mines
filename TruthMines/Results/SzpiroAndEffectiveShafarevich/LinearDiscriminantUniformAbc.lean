module

public import TruthMines.Core.NumberTheory.DedekindIdealAndDiscriminantBounds
public import TruthMines.Results.UniformAbcAndHyperbolicSiegelSubexponential.FieldUniformSubexponentialAbc
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits.AbcRadical
public import TruthMines.Core.Analysis.SubexponentialGrowth

/-!
# Load-Bearing `|discr F|^{1 + ε}` Refinement of Field-Uniform Sub-Exponential `abc`

This module refines the field-uniform sub-exponential `abc` theorem of
`TruthMines.UniformAbcAndHyperbolicSiegelSubexponential` (`FieldUniformSubexponentialAbc.lean`),
supplying the load-bearing `|discr F|^{1 + ε}` height-by-discriminant estimate needed to achieve
degree-independent, class-number-free universal exponents `6 + ε` and `5 + ε` in
`general_elliptic_polynomial_szpiro_and_effective_shafarevich`: across all algebraic number fields
`F` of bounded degree `[F : ℚ] ≤ d_max` and all `x ∈ F \ {0, 1}`,

$$[F : \mathbb{Q}] \, h_F(x) \;\le\; |\mathrm{discr}(F)|^{1 + \varepsilon} \cdot
  \exp\!\left(C(d_{\max}, \varepsilon) \, \frac{R_0 \log \log R_0}{\log R_0}\right),
  \qquad R_0 = \max\bigl(\mathrm{rad}_F(x),\, 16\bigr),$$

with zero dependence on class number `h_F` or unit regulator `R_F` (providing partial progress on
`SublinearLogDiscriminantUniformAbcQuestion` by lowering the `|discr F|` exponent on `[F : ℚ] h_F(x)`
in `FieldUniformSubexponentialAbc.lean` to `1 + ε` for every `ε > 0`).

Three refinements of the Blichfeldt–Minkowski pigeonhole argument in
`TruthMines.UniformAbcAndHyperbolicSiegelSubexponential` combine to reach the `1 + ε` exponent:
1. **Bounded-Norm Dedekind Ideal Count**
   (`TruthMines.Core.NumberTheory.card_nonzero_ideals_absNorm_le_mul_log_pow`): replaces `B_id ^ (n + 1)` by
   `B_id * (1 + log B_id) ^ (n - 1)` at `B_id = ⌊3^n √|discr F|⌋₊`, reducing the ideal-bucket
   contribution from `|discr F|^{(n + 1)/2}` to `|discr F|^{1/2 + o(1)}`.
2. **All-Infinite-Place Minkowski Slack Bucketing**: partitions `δ_arch(j, w) ∈ (0, 2n + Δ_F / 2)`
   into `B_δ = ⌈128 n / η⌉₊ + 1` bins at every infinite place (`B_δ ^ n` total bins, independent of
   `|discr F|`), reducing the `Δ_F` coefficient in `logHeight (pastenPsi ...)` and `G_net` from
   `4096 (n^2 + 1)` to `η / 4`.
3. **Sub-Power `log d ≤ (1 / η) d^η` Scale Absorption**: avoids squaring the pigeonhole bucket
   product via `log d ≤ √d`, preserving the total exponent `(1/2) + (1/2) + O(η) ≤ 1 + ε` on
   `|discr F|`.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.NumberTheory (logarithmicRadical logarithmicRadical_nonneg)
open TruthMines.Core.Analysis.SubexponentialGrowth (exp_half_le_two self_le_exp log_le_sqrt_of_one_le two_le_W_mul_log_log_div_log)

namespace TruthMines.SzpiroAndEffectiveShafarevich

open scoped Classical Finset BigOperators NumberField nonZeroDivisors
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Section 1: Elementary Sub-Exponential & Sub-Power Absorption Lemmas -/

/-- For any `α > 0` and `x ≥ 0`, `1 + x ≤ exp (1 + 1 / α + α * x)`. -/
lemma one_add_le_exp_linear {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    1 + x ≤ Real.exp (1 + 1 / α + α * x) := by
  have h1 : α * x ≤ Real.exp (α * x) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (α * x))
  have h2 : x ≤ (1 / α) * Real.exp (α * x) := by
    have hm := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one hα.le)
    have hrw : (1 / α) * (α * x) = x := by field_simp [hα.ne']
    rwa [hrw] at hm
  have hexp_ge1 : 1 ≤ Real.exp (α * x) := Real.one_le_exp (mul_nonneg hα.le hx)
  calc
    1 + x ≤ Real.exp (α * x) + (1 / α) * Real.exp (α * x) := add_le_add hexp_ge1 h2
    _ = (1 + 1 / α) * Real.exp (α * x) := by ring
    _ ≤ Real.exp (1 + 1 / α) * Real.exp (α * x) :=
        mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right zero_le_one).trans
            (by linarith [Real.add_one_le_exp (1 + 1 / α)]))
          (Real.exp_pos _).le
    _ = Real.exp (1 + 1 / α + α * x) := (Real.exp_add _ _).symm

/-- Sub-power logarithm bound: for every `η > 0` and `x ≥ 1`, `log x ≤ (1 / η) * x ^ η`. -/
lemma log_le_inv_mul_rpow {η x : ℝ} (hη : 0 < η) (hx1 : 1 ≤ x) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hrpow_log : Real.log (x ^ η) = η * Real.log x := Real.log_rpow hx_pos η
  have hle : Real.log (x ^ η) ≤ x ^ η := by
    have h := Real.add_one_le_exp (Real.log (x ^ η))
    rw [Real.exp_log (Real.rpow_pos_of_pos hx_pos η)] at h
    linarith
  rw [hrpow_log] at hle
  have hm := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one hη.le)
  have hrw : (1 / η) * (η * Real.log x) = Real.log x := by field_simp [hη.ne']
  rwa [hrw] at hm

/-! ## Section 2: Near-Linear Ideal-Bucket & Slack-Bucketed Adelic Shell Pigeonhole -/

set_option maxHeartbeats 800000 in
/-- **Near-Linear Ideal-Bucket & Slack-Bucketed Adelic Blichfeldt Shell Pigeonhole Theorem**:
Combines `exists_blichfeldt_integer_shell`, `TruthMines.Core.NumberTheory.card_nonzero_ideals_absNorm_le_mul_log_pow`
(`≤ B_id * (1 + log B_id)^{n - 1}` ideal buckets), all-infinite-place Minkowski slack bucketing
(`B_δ ^ n` bins independent of `|discr K|`), coprime denominator clearing, and the global Product
Formula to extract a collision fiber `Jset ⊆ [1, J]` with simultaneous `δ_fin`, `exp(-g_arch)`,
rounding-error `1 / μ`, and archimedean slack `D_slack / B_δ` agreement. -/
theorem exists_linear_discriminant_shell_pigeonhole {K : Type*} [Field K] [NumberField K]
    (P_y : Finset (FinitePlace K))
    (Γ : ℕ → K) (hΓ_ne : ∀ j : ℕ, Γ j ≠ 0)
    (𝔟 : ℕ → Ideal (𝓞 K)) {B_id : ℕ}
    (h𝔟_norm : ∀ j : ℕ, 1 ≤ Ideal.absNorm (𝔟 j) ∧ Ideal.absNorm (𝔟 j) ≤ B_id)
    (f : ℕ → FinitePlace K → ℤ) (p_err : ℕ → FinitePlace K → ℝ)
    (hp_err : ∀ j : ℕ, ∀ u ∈ P_y, -1 / 2 < p_err j u ∧ p_err j u ≤ 1 / 2)
    (δ_arch : ℕ → InfinitePlace K → ℝ)
    {D_slack : ℝ} (hD_slack_pos : 0 < D_slack)
    (hδ_range : ∀ (j : ℕ) (w : InfinitePlace K), 0 ≤ δ_arch j w ∧ δ_arch j w < D_slack)
    {B_δ : ℕ} (hB_δ : 1 ≤ B_δ)
    (hspan_ratio : ∀ j₁ j₂ : ℕ, 𝔟 j₁ = 𝔟 j₂ →
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j₁ / Γ j₂) =
        ((∏ u ∈ P_y, (primeUnitIdeal u) ^ (f j₁ u - f j₂ u) :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ∧
      (∀ v : FinitePlace K, v ∉ P_y → v (Γ j₁ / Γ j₂) = 1))
    {J μ : ℕ} (hJ : 1 ≤ J) (hμ : 1 ≤ μ)
    (S_fin : Finset (FinitePlace K)) (e_fin : FinitePlace K → ℕ)
    (hdisj : Disjoint S_fin P_y)
    (g_arch : InfinitePlace K → ℝ) (hg_nn : ∀ w : InfinitePlace K, 0 ≤ g_arch w)
    {L_rel : ℝ} (hL_one : 1 ≤ L_rel)
    (hL_log : ∀ j₁ ∈ Finset.Icc 1 J, ∀ j₂ ∈ Finset.Icc 1 J, 𝔟 j₁ = 𝔟 j₂ →
      ∀ w : InfinitePlace K, 0 < g_arch w → |Real.log (w (Γ j₁ / Γ j₂))| ≤ L_rel)
    {M_shell : ℕ} (hM_pos : 1 ≤ M_shell)
    {B_arch : ℝ} (hB1 : 1 ≤ B_arch)
    (hvol_shell :
      ((M_shell + 1 : ℕ) : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| <
        (B_arch / 2) ^ (Module.finrank ℚ K))
    (hG_gt :
      (Module.finrank ℚ K : ℝ) * Real.log (2 * B_arch) <
        (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) :
    let n : ℕ := Module.finrank ℚ K
    let δ_fin : FinitePlace K → ℝ :=
      fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
    let G_tot : ℝ :=
      (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w
    let L_tot : ℝ := ((n : ℝ) + 1) * Real.log B_arch + L_rel
    ∃ (Jset : Finset ℕ) (ρ_map : ℕ → 𝓞 K),
      Jset.Nonempty ∧
      Jset ⊆ Finset.Icc 1 J ∧
      (J : ℝ) * (M_shell : ℝ) ≤
        (Jset.card : ℝ) *
          (((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
            ((B_δ : ℝ) ^ n) *
            ((μ : ℝ) ^ P_y.card) *
            ((544 * L_tot) ^ n) * Real.exp G_tot) ∧
      (∀ j ∈ Jset, ρ_map j ≠ 0) ∧
      (∀ j ∈ Jset, ∀ w : InfinitePlace K,
        B_arch ^ (-(n : ℝ)) ≤ w ((ρ_map j : 𝓞 K) : K) ∧
          w ((ρ_map j : 𝓞 K) : K) ≤ B_arch) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, 𝔟 j₁ = 𝔟 j₂) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ u ∈ P_y,
        |p_err j₁ u - p_err j₂ u| ≤ 1 / (μ : ℝ)) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ w : InfinitePlace K,
        |δ_arch j₁ w - δ_arch j₂ w| ≤ D_slack / (B_δ : ℝ)) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ v ∈ S_fin,
        v (((ρ_map j₁ : 𝓞 K) : K) * (Γ j₁ / Γ j₂) - ((ρ_map j₂ : 𝓞 K) : K)) ≤ δ_fin v) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ w : InfinitePlace K,
        0 < g_arch w →
          w ((((ρ_map j₁ : 𝓞 K) : K) * (Γ j₁ / Γ j₂)) /
            ((ρ_map j₂ : 𝓞 K) : K) - 1) ≤ Real.exp (-g_arch w)) := by
  intro n δ_fin G_tot L_tot
  obtain ⟨B_shell, hcard_shell, hα_ne, hw_bounds⟩ :=
    exists_blichfeldt_integer_shell (K := K) hM_pos hB1 hvol_shell
  have hB_pos : 0 < B_arch := zero_lt_one.trans_le hB1
  have hL_tot_ge1 : 1 ≤ L_tot := by
    dsimp only [L_tot]
    have hlogB_nn : 0 ≤ Real.log B_arch := Real.log_nonneg hB1
    nlinarith
  -- 1. Near-linear Dedekind ideal count `≤ B_id * (1 + log B_id)^{n - 1}`
  have hB_id_ge1 : 1 ≤ B_id := (h𝔟_norm 0).1.trans (h𝔟_norm 0).2
  let IdealImages : Finset (Ideal (𝓞 K)) := (Finset.Icc 1 J).image 𝔟
  have hIdeal_card :
      (IdealImages.card : ℝ) ≤ (B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1) := by
    refine card_nonzero_ideals_absNorm_le_mul_log_pow hB_id_ge1 IdealImages fun I hI => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hI
    exact h𝔟_norm j
  have hId_ne : IdealImages.Nonempty := (Finset.nonempty_Icc.mpr hJ).image 𝔟
  have hId_pos : 0 < IdealImages.card := Finset.card_pos.mpr hId_ne
  let equiv_Id : IdealImages ≃ Fin IdealImages.card :=
    Fintype.card_coe IdealImages ▸ Fintype.equivFin IdealImages
  let j_base : Ideal (𝓞 K) → ℕ :=
    fun I => if h : ∃ j ∈ Finset.Icc 1 J, 𝔟 j = I then h.choose else 1
  have hj_base_spec :
      ∀ j ∈ Finset.Icc 1 J, j_base (𝔟 j) ∈ Finset.Icc 1 J ∧ 𝔟 (j_base (𝔟 j)) = 𝔟 j := by
    intro j hj
    have hex : ∃ k ∈ Finset.Icc 1 J, 𝔟 k = 𝔟 j := ⟨j, hj, rfl⟩
    dsimp only [j_base]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec
  let ξ_rel : ℕ → K := fun j => Γ j / Γ (j_base (𝔟 j))
  have hξ_rel_ne : ∀ j : ℕ, ξ_rel j ≠ 0 := fun j => div_ne_zero (hΓ_ne j) (hΓ_ne _)
  -- 2. Modulus `Q₀` and coprime integer representations
  let Q₀ : Ideal (𝓞 K) := ∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)
  have hQ₀_norm :
      Ideal.absNorm Q₀ =
        ∏ v ∈ S_fin, (Ideal.absNorm v.maximalIdeal.asIdeal) ^ (e_fin v) := by
    dsimp only [Q₀]; rw [map_prod]
    exact Finset.prod_congr rfl fun v _ => map_pow _ _ _
  have hQ₀_pos : 0 < Ideal.absNorm Q₀ := by
    rw [hQ₀_norm]
    refine Finset.prod_pos fun v _ => pow_pos ?_ _
    exact zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have hQ₀_fin : Finite (𝓞 K ⧸ Q₀) := (Ideal.absNorm_ne_zero_iff Q₀).mp hQ₀_pos.ne'
  have hcard_Q₀ : Nat.card (𝓞 K ⧸ Q₀) = Ideal.absNorm Q₀ := (Submodule.cardQuot_apply Q₀).symm
  let equiv_Q₀ : (𝓞 K ⧸ Q₀) ≃ Fin (Ideal.absNorm Q₀) := by
    let _ : Finite (𝓞 K ⧸ Q₀) := hQ₀_fin
    exact hcard_Q₀ ▸ Finite.equivFin (𝓞 K ⧸ Q₀)
  have hex_clear :
      ∀ j : ℕ, ∃ a b a' b' : 𝓞 K,
        (j ∈ Finset.Icc 1 J →
          (a : K) = (b : K) * ξ_rel j ∧
          (a' : K) = (b' : K) * (ξ_rel j)⁻¹ ∧
          Ideal.Quotient.mk Q₀ b = 1 ∧
          Ideal.Quotient.mk Q₀ b' = 1 ∧
          a * a' = b * b') := by
    intro j
    by_cases hj : j ∈ Finset.Icc 1 J
    · have hsame : 𝔟 j = 𝔟 (j_base (𝔟 j)) := (hj_base_spec j hj).2.symm
      obtain ⟨a, b, a', b', h1, h2, h3, h4, h5⟩ :=
        exists_coprime_clearing_of_span_primeUnitIdeal hdisj e_fin
          (fun u => f j u - f (j_base (𝔟 j)) u) (hξ_rel_ne j) (hspan_ratio _ _ hsame).1
      exact ⟨a, b, a', b', fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, 0, 0, 0, fun h => False.elim (hj h)⟩
  choose a_num b_den a_inv b_inv hclear using hex_clear
  -- 3. Polar, rounding, and all-infinite-place Minkowski slack buckets
  let κ : InfinitePlace K → ℝ := fun w => 4 * Real.exp (g_arch w)
  let I_mag : InfinitePlace K → Finset ℤ :=
    fun w => Finset.Icc ⌊-κ w * L_tot⌋ ⌊κ w * L_tot⌋
  let I_arg : InfinitePlace K → Finset ℤ :=
    fun w =>
      if w.IsReal then ({0, ⌊κ w * Real.pi⌋} : Finset ℤ)
      else Finset.Icc ⌊-4 * κ w⌋ ⌊4 * κ w⌋
  let polarBox : InfinitePlace K → Finset (ℤ × ℤ) :=
    fun w => if 0 < g_arch w then I_mag w ×ˢ I_arg w else ({(0, 0)} : Finset (ℤ × ℤ))
  let ξ_val : ℕ → 𝓞 K → K := fun j α => ((α : 𝓞 K) : K) * ξ_rel j
  have hξ_val_ne : ∀ j (α : 𝓞 K), α ≠ 0 → ξ_val j α ≠ 0 :=
    fun j α hα => mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hα) (hξ_rel_ne j)
  let P_idx := {u : FinitePlace K // u ∈ P_y}
  let Φ_id : ℕ × 𝓞 K → Fin IdealImages.card :=
    fun p => if h : 𝔟 p.1 ∈ IdealImages then equiv_Id ⟨𝔟 p.1, h⟩ else ⟨0, hId_pos⟩
  let Φ_res : ℕ × 𝓞 K → Fin (Ideal.absNorm Q₀) :=
    fun p => equiv_Q₀ (Ideal.Quotient.mk Q₀ (p.2 * a_num p.1))
  let Φ_arch : ℕ × 𝓞 K → (InfinitePlace K → ℤ × ℤ) :=
    fun p w =>
      if 0 < g_arch w then
        (⌊κ w * Real.log (w (ξ_val p.1 p.2))⌋,
         ⌊κ w * Complex.arg (w.embedding (ξ_val p.1 p.2))⌋)
      else (0, 0)
  let Φ_err : ℕ × 𝓞 K → (P_idx → ℤ) :=
    fun p u => ⌊(μ : ℝ) * (1 / 2 - p_err p.1 u.1)⌋
  let Φ_δ : ℕ × 𝓞 K → (InfinitePlace K → ℤ) :=
    fun p w => ⌊(B_δ : ℝ) * (δ_arch p.1 w / D_slack)⌋
  let BucketSet :=
    (Finset.univ : Finset (Fin IdealImages.card)) ×ˢ
      ((Finset.univ : Finset (Fin (Ideal.absNorm Q₀))) ×ˢ
        (Fintype.piFinset polarBox ×ˢ
          (Fintype.piFinset (fun (_ : P_idx) => Finset.Ico (0 : ℤ) (μ : ℤ)) ×ˢ
            Fintype.piFinset (fun (_ : InfinitePlace K) => Finset.Ico (0 : ℤ) (B_δ : ℤ)))))
  let Φ := fun p : ℕ × 𝓞 K => (Φ_id p, (Φ_res p, (Φ_arch p, (Φ_err p, Φ_δ p))))
  let Domain : Finset (ℕ × 𝓞 K) := Finset.Icc 1 J ×ˢ B_shell
  have hB_δ_pos : (0 : ℝ) < (B_δ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hB_δ)
  have hΦ_maps : ∀ p ∈ Domain, Φ p ∈ BucketSet := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hj_mem, hα_mem⟩
    refine Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩⟩
    · refine Fintype.mem_piFinset.mpr fun w => ?_
      dsimp only [Φ, Φ_arch, polarBox]
      by_cases hgw : 0 < g_arch w
      · simp only [hgw, ↓reduceIte, Finset.mem_product]
        have hκ_pos : 0 < κ w := by dsimp only [κ]; positivity
        constructor
        · dsimp only [I_mag]; rw [Finset.mem_Icc]
          have hwα := hw_bounds p.2 hα_mem w
          have hwα_pos : 0 < w ((p.2 : 𝓞 K) : K) :=
            InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr (hα_ne p.2 hα_mem))
          have hξr_pos : 0 < w (ξ_rel p.1) := InfinitePlace.pos_iff.mpr (hξ_rel_ne p.1)
          have hlog_ξ :
              Real.log (w (ξ_val p.1 p.2)) =
                Real.log (w ((p.2 : 𝓞 K) : K)) + Real.log (w (ξ_rel p.1)) := by
            dsimp only [ξ_val]; rw [map_mul, Real.log_mul hwα_pos.ne' hξr_pos.ne']
          have hlog_α_low : -(n : ℝ) * Real.log B_arch ≤ Real.log (w ((p.2 : 𝓞 K) : K)) := by
            have h1 := Real.log_le_log (Real.rpow_pos_of_pos hB_pos _) hwα.1
            rwa [Real.log_rpow hB_pos] at h1
          have hlog_α_up : Real.log (w ((p.2 : 𝓞 K) : K)) ≤ Real.log B_arch :=
            Real.log_le_log hwα_pos hwα.2
          have hj0_spec := hj_base_spec p.1 hj_mem
          have hlog_rel :
              -L_rel ≤ Real.log (w (ξ_rel p.1)) ∧ Real.log (w (ξ_rel p.1)) ≤ L_rel :=
            abs_le.mp (hL_log p.1 hj_mem (j_base (𝔟 p.1)) hj0_spec.1 hj0_spec.2.symm w hgw)
          have hlogB_nn : 0 ≤ Real.log B_arch := Real.log_nonneg hB1
          have hlow : -L_tot ≤ Real.log (w (ξ_val p.1 p.2)) := by dsimp only [L_tot]; linarith
          have hhigh : Real.log (w (ξ_val p.1 p.2)) ≤ L_tot := by dsimp only [L_tot]; nlinarith
          exact ⟨Int.floor_mono (by nlinarith),
            Int.floor_mono (mul_le_mul_of_nonneg_left hhigh hκ_pos.le)⟩
        · dsimp only [I_arg]
          by_cases hw_real : w.IsReal
          · simp only [hw_real, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            set r : ℝ := w.embedding_of_isReal hw_real (ξ_val p.1 p.2)
            have hr_eq : (r : ℂ) = w.embedding (ξ_val p.1 p.2) :=
              InfinitePlace.embedding_of_isReal_apply hw_real _
            rw [← hr_eq]
            by_cases hr_nn : 0 ≤ r
            · left; rw [Complex.arg_ofReal_of_nonneg hr_nn, mul_zero, Int.floor_zero]
            · right; rw [Complex.arg_ofReal_of_neg (lt_of_not_ge hr_nn)]
          · simp only [hw_real, ↓reduceIte, Finset.mem_Icc]
            have harg1 : -4 ≤ Complex.arg (w.embedding (ξ_val p.1 p.2)) := by
              have h1 := Complex.neg_pi_lt_arg (w.embedding (ξ_val p.1 p.2))
              linarith [Real.pi_lt_four]
            have harg2 : Complex.arg (w.embedding (ξ_val p.1 p.2)) ≤ 4 :=
              (Complex.arg_le_pi _).trans Real.pi_lt_four.le
            exact ⟨Int.floor_mono (by nlinarith [hκ_pos, harg1, harg2]),
              Int.floor_mono (by nlinarith [hκ_pos, harg1, harg2])⟩
      · simp only [hgw, ↓reduceIte, Finset.mem_singleton]
    · refine Fintype.mem_piFinset.mpr fun u => ?_
      dsimp only [Φ, Φ_err]; rw [Finset.mem_Ico]
      have hp := hp_err p.1 u.1 u.2
      have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
      refine ⟨Int.floor_nonneg.mpr (by nlinarith), ?_⟩
      rw [Int.floor_lt]; push_cast; nlinarith
    · refine Fintype.mem_piFinset.mpr fun w => ?_
      dsimp only [Φ, Φ_δ]; rw [Finset.mem_Ico]
      obtain ⟨hδ_nn, hδ_lt⟩ := hδ_range p.1 w
      have hdiv_nn : 0 ≤ δ_arch p.1 w / D_slack := div_nonneg hδ_nn hD_slack_pos.le
      have hdiv_lt : δ_arch p.1 w / D_slack < 1 := (div_lt_one hD_slack_pos).mpr hδ_lt
      refine ⟨Int.floor_nonneg.mpr (mul_nonneg hB_δ_pos.le hdiv_nn), ?_⟩
      rw [Int.floor_lt]; push_cast
      nlinarith
  have hcard_inf : Fintype.card (InfinitePlace K) ≤ n := by
    calc
      Fintype.card (InfinitePlace K)
        = ∑ _w : InfinitePlace K, 1 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ ≤ ∑ w : InfinitePlace K, w.mult := Finset.sum_le_sum fun _ _ => InfinitePlace.mult_pos
      _ = n := InfinitePlace.sum_mult_eq
  have hpolar_card :
      ∀ w : InfinitePlace K,
        ((polarBox w).card : ℝ) ≤ (544 * L_tot) * Real.exp ((w.mult : ℝ) * g_arch w) := by
    intro w; dsimp only [polarBox]
    by_cases hgw : 0 < g_arch w
    · simp only [hgw, ↓reduceIte, Finset.card_product, Nat.cast_mul]
      have hexp_ge1 : 1 ≤ Real.exp (g_arch w) := Real.one_le_exp (hg_nn w)
      have hκ_eq : κ w = 4 * Real.exp (g_arch w) := rfl
      have hmag_le : ((I_mag w).card : ℝ) ≤ 16 * L_tot * Real.exp (g_arch w) := by
        dsimp only [I_mag]
        have huv : -κ w * L_tot ≤ κ w * L_tot := by
          rw [hκ_eq]; nlinarith [Real.exp_pos (g_arch w)]
        have hc := card_Icc_floor_le huv; rw [hκ_eq] at hc; nlinarith
      dsimp only [I_arg]
      by_cases hw_real : w.IsReal
      · simp only [hw_real, ↓reduceIte]
        rw [hw_real.mult_eq_one, Nat.cast_one, one_mul]
        have harg_le : (({0, ⌊κ w * Real.pi⌋} : Finset ℤ).card : ℝ) ≤ 2 := by
          have hnat : ({0, ⌊κ w * Real.pi⌋} : Finset ℤ).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          exact_mod_cast hnat
        have hmul := mul_le_mul hmag_le harg_le (Nat.cast_nonneg _) (by positivity)
        nlinarith [Real.exp_pos (g_arch w)]
      · simp only [hw_real, ↓reduceIte]
        have hw_comp : w.IsComplex := (InfinitePlace.not_isReal_iff_isComplex).mp hw_real
        rw [hw_comp.mult_eq_two, Nat.cast_ofNat]
        have huv_arg : -4 * κ w ≤ 4 * κ w := by rw [hκ_eq]; linarith [Real.exp_pos (g_arch w)]
        have hc_arg := card_Icc_floor_le huv_arg; rw [hκ_eq] at hc_arg
        have harg_le : ((Finset.Icc ⌊-4 * κ w⌋ ⌊4 * κ w⌋).card : ℝ) ≤
            34 * Real.exp (g_arch w) := by rw [hκ_eq]; linarith
        have hmul := mul_le_mul hmag_le harg_le (Nat.cast_nonneg _) (by positivity)
        have hexp2 : Real.exp (g_arch w) * Real.exp (g_arch w) = Real.exp (2 * g_arch w) := by
          rw [← Real.exp_add]; ring_nf
        nlinarith [Real.exp_pos (2 * g_arch w)]
    · simp only [hgw, ↓reduceIte, Finset.card_singleton, Nat.cast_one]
      have hexp_ge1 : 1 ≤ Real.exp ((w.mult : ℝ) * g_arch w) :=
        Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hg_nn w))
      nlinarith
  have hBucket_le :
      (BucketSet.card : ℝ) ≤
        ((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
          ((B_δ : ℝ) ^ n) * ((μ : ℝ) ^ P_y.card) *
          ((544 * L_tot) ^ n) * Real.exp G_tot := by
    dsimp only [BucketSet]
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin,
      Fintype.card_piFinset, Fintype.card_piFinset, Fintype.card_piFinset,
      Finset.prod_const, Finset.prod_const]
    have hIco_μ : (Finset.Ico (0 : ℤ) (μ : ℤ)).card = μ := by
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
    have hIco_δ : (Finset.Ico (0 : ℤ) (B_δ : ℤ)).card = B_δ := by
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
    have hP_card : (Finset.univ : Finset P_idx).card = P_y.card := by
      rw [Finset.card_univ, Fintype.card_coe]
    have hInf_card : (Finset.univ : Finset (InfinitePlace K)).card =
        Fintype.card (InfinitePlace K) := Finset.card_univ
    rw [hIco_μ, hIco_δ, hP_card, hInf_card]
    push_cast
    have hB_δ_pow :
        (B_δ : ℝ) ^ (Fintype.card (InfinitePlace K)) ≤ (B_δ : ℝ) ^ n :=
      pow_le_pow_right₀ (by exact_mod_cast hB_δ) hcard_inf
    have hQ₀_exp :
        (Ideal.absNorm Q₀ : ℝ) =
          Real.exp (∑ v ∈ S_fin,
            (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      rw [hQ₀_norm, Real.exp_sum]; push_cast
      refine Finset.prod_congr rfl fun v _ => ?_
      have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast
          (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
      rw [mul_comm (e_fin v : ℝ), Real.exp_mul, Real.exp_log hN_pos, Real.rpow_natCast]
    have hpolar_prod :
        (∏ w : InfinitePlace K, ((polarBox w).card : ℝ)) ≤
          ((544 * L_tot) ^ n) *
            Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
      calc
        (∏ w : InfinitePlace K, ((polarBox w).card : ℝ))
          ≤ ∏ w : InfinitePlace K, ((544 * L_tot) * Real.exp ((w.mult : ℝ) * g_arch w)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun w _ => hpolar_card w
        _ = ((544 * L_tot) ^ (Fintype.card (InfinitePlace K))) *
              Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
        _ ≤ ((544 * L_tot) ^ n) *
              Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by linarith) hcard_inf) (Real.exp_pos _).le
    rw [hQ₀_exp]
    have hB_id_pos : (0 : ℝ) ≤ (B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1) := by
      have hb1 : (1 : ℝ) ≤ (B_id : ℝ) := by exact_mod_cast hB_id_ge1
      have hlog_nn : 0 ≤ Real.log (B_id : ℝ) := Real.log_nonneg hb1
      positivity
    calc
      (IdealImages.card : ℝ) *
          (Real.exp (∑ v ∈ S_fin,
              (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) *
            ((∏ w : InfinitePlace K, ((polarBox w).card : ℝ)) *
              (((μ : ℝ) ^ P_y.card) * ((B_δ : ℝ) ^ Fintype.card (InfinitePlace K)))))
        ≤ ((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
            (Real.exp (∑ v ∈ S_fin,
                (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) *
              ((((544 * L_tot) ^ n) *
                  Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w)) *
                (((μ : ℝ) ^ P_y.card) * ((B_δ : ℝ) ^ n)))) :=
          mul_le_mul hIdeal_card
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hpolar_prod
                (mul_le_mul_of_nonneg_left hB_δ_pow (pow_nonneg (Nat.cast_nonneg _) _))
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
                (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le))
              (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
                  (pow_nonneg (Nat.cast_nonneg _) _))))
            hB_id_pos
      _ = ((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
            ((B_δ : ℝ) ^ n) * ((μ : ℝ) ^ P_y.card) *
            ((544 * L_tot) ^ n) * Real.exp G_tot := by
          dsimp only [G_tot]; rw [Real.exp_add]; ring
  -- 4. Extract maximal collision fiber
  have hDom_card : Domain.card = J * M_shell := by
    dsimp only [Domain]; rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, hcard_shell]
  have hDom_ne : Domain.Nonempty := by rw [← Finset.card_pos, hDom_card]; exact Nat.mul_pos hJ hM_pos
  have hBucket_ne : BucketSet.Nonempty := by
    obtain ⟨p, hp⟩ := hDom_ne; exact ⟨Φ p, hΦ_maps p hp⟩
  obtain ⟨b_win, _, hb_max⟩ :=
    Finset.exists_max_image BucketSet (fun b => (Domain.filter fun p => Φ p = b).card) hBucket_ne
  let Fiber : Finset (ℕ × 𝓞 K) := Domain.filter fun p => Φ p = b_win
  have hDom_le_mul : Domain.card ≤ BucketSet.card * Fiber.card := by
    rw [Finset.card_eq_sum_card_fiberwise hΦ_maps]
    calc
      ∑ b ∈ BucketSet, (Domain.filter fun p => Φ p = b).card
        ≤ ∑ _b ∈ BucketSet, Fiber.card := Finset.sum_le_sum fun b hb => hb_max b hb
      _ = BucketSet.card * Fiber.card := by rw [Finset.sum_const, smul_eq_mul]
  have hFiber_ne : Fiber.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0; push Not at h0
    have hzero : Fiber.card = 0 := Nat.le_zero.mp h0
    rw [hzero, mul_zero] at hDom_le_mul
    exact (Nat.lt_of_lt_of_le (Finset.card_pos.mpr hDom_ne) hDom_le_mul).false
  have hpair_id : ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber → 𝔟 p₁.1 = 𝔟 p₂.1 := by
    intro p₁ p₂ hp₁ hp₂
    have h₁ : 𝔟 p₁.1 ∈ IdealImages :=
      Finset.mem_image_of_mem 𝔟 (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have h₂ : 𝔟 p₂.1 ∈ IdealImages :=
      Finset.mem_image_of_mem 𝔟 (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have hid_fin : Φ_id p₁ = Φ_id p₂ := (Prod.mk.inj hΦ_eq).1
    dsimp only [Φ_id] at hid_fin
    simp only [h₁, h₂, ↓reduceDIte] at hid_fin
    exact congrArg Subtype.val (equiv_Id.injective hid_fin)
  have hpair_res :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ v ∈ S_fin,
          v (((p₁.2 : 𝓞 K) : K) * (Γ p₁.1 / Γ p₂.1) - ((p₂.2 : 𝓞 K) : K)) ≤ δ_fin v := by
    intro p₁ p₂ hp₁ hp₂ v hv
    have hj₁_mem : p₁.1 ∈ Finset.Icc 1 J :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have hj₂_mem : p₂.1 ∈ Finset.Icc 1 J :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    have hid_eq : 𝔟 p₁.1 = 𝔟 p₂.1 := hpair_id hp₁ hp₂
    have hv_not_Py : v ∉ P_y := fun hvP => Finset.disjoint_left.mp hdisj hv hvP
    by_cases he0 : e_fin v = 0
    · dsimp only [δ_fin]; rw [he0, pow_zero, inv_one]
      have hv_ratio : v (Γ p₁.1 / Γ p₂.1) = 1 := (hspan_ratio p₁.1 p₂.1 hid_eq).2 v hv_not_Py
      have hv_α₁ : v ((p₁.2 : 𝓞 K) : K) ≤ 1 := by
        rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
        exact FinitePlace.norm_le_one K v.maximalIdeal p₁.2
      have hv_α₂ : v ((p₂.2 : 𝓞 K) : K) ≤ 1 := by
        rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
        exact FinitePlace.norm_le_one K v.maximalIdeal p₂.2
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · rw [map_mul, hv_ratio, mul_one]; exact hv_α₁
      · rw [map_neg_eq_map]; exact hv_α₂
    · have hΦ_eq : Φ p₁ = Φ p₂ := by
        rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
      have hres_eq : Ideal.Quotient.mk Q₀ (p₁.2 * a_num p₁.1) =
          Ideal.Quotient.mk Q₀ (p₂.2 * a_num p₂.1) :=
        equiv_Q₀.injective (Prod.mk.inj (Prod.mk.inj hΦ_eq).2).1
      obtain ⟨ha₁, _, hb₁_mod, _, _⟩ := hclear p₁.1 hj₁_mem
      obtain ⟨_, ha'₂, hb₂_mod, hb'₂_mod, haa₂⟩ := hclear p₂.1 hj₂_mem
      have hcongr_mul :
          Ideal.Quotient.mk Q₀ (p₁.2 * a_num p₁.1 * a_inv p₂.1) =
            Ideal.Quotient.mk Q₀ (p₂.2 * b_den p₁.1 * b_inv p₂.1) := by
        calc
          Ideal.Quotient.mk Q₀ (p₁.2 * a_num p₁.1 * a_inv p₂.1)
            = Ideal.Quotient.mk Q₀ (p₁.2 * a_num p₁.1) * Ideal.Quotient.mk Q₀ (a_inv p₂.1) :=
                map_mul _ _ _
          _ = Ideal.Quotient.mk Q₀ (p₂.2 * a_num p₂.1) * Ideal.Quotient.mk Q₀ (a_inv p₂.1) := by
                rw [hres_eq]
          _ = Ideal.Quotient.mk Q₀ p₂.2 * Ideal.Quotient.mk Q₀ (a_num p₂.1 * a_inv p₂.1) := by
                rw [← map_mul, ← map_mul, mul_assoc]
          _ = Ideal.Quotient.mk Q₀ p₂.2 *
                (Ideal.Quotient.mk Q₀ (b_den p₂.1) * Ideal.Quotient.mk Q₀ (b_inv p₂.1)) := by
                rw [haa₂, map_mul]
          _ = Ideal.Quotient.mk Q₀ p₂.2 := by rw [hb₂_mod, hb'₂_mod, mul_one, mul_one]
          _ = Ideal.Quotient.mk Q₀ p₂.2 *
                (Ideal.Quotient.mk Q₀ (b_den p₁.1) * Ideal.Quotient.mk Q₀ (b_inv p₂.1)) := by
                rw [hb₁_mod, hb'₂_mod, mul_one, mul_one]
          _ = Ideal.Quotient.mk Q₀ (p₂.2 * b_den p₁.1 * b_inv p₂.1) := by
                rw [← map_mul, ← map_mul, mul_assoc]
      let Δ_int : 𝓞 K := p₁.2 * a_num p₁.1 * a_inv p₂.1 - p₂.2 * b_den p₁.1 * b_inv p₂.1
      have hΔ_mem_Q₀ : Δ_int ∈ Q₀ := Ideal.Quotient.eq.mp hcongr_mul
      have hdvd_pow : v.maximalIdeal.asIdeal ^ (e_fin v) ∣ Q₀ :=
        Finset.dvd_prod_of_mem (fun u => u.maximalIdeal.asIdeal ^ (e_fin u)) hv
      have hv_Δ := finitePlace_le_of_mem_pow v (e_fin v) ((Ideal.dvd_iff_le.mp hdvd_pow) hΔ_mem_Q₀)
      let c_unit : 𝓞 K := b_den p₁.1 * b_inv p₂.1
      have hc_mod : Ideal.Quotient.mk Q₀ c_unit = 1 := by
        dsimp only [c_unit]; rw [map_mul, hb₁_mod, hb'₂_mod, mul_one]
      have hc_not_mem : c_unit ∉ v.maximalIdeal.asIdeal := by
        intro hc_in
        have hc1_Q₀ : c_unit - 1 ∈ Q₀ := by
          rw [← map_one (Ideal.Quotient.mk Q₀)] at hc_mod; exact Ideal.Quotient.eq.mp hc_mod
        have hdvd1 : v.maximalIdeal.asIdeal ∣ Q₀ :=
          (dvd_pow_self v.maximalIdeal.asIdeal he0).trans hdvd_pow
        have hc1_in : c_unit - 1 ∈ v.maximalIdeal.asIdeal := (Ideal.dvd_iff_le.mp hdvd1) hc1_Q₀
        have h1_in : (1 : 𝓞 K) ∈ v.maximalIdeal.asIdeal := by
          have heq : (1 : 𝓞 K) = c_unit - (c_unit - 1) := by ring
          rw [heq]; exact v.maximalIdeal.asIdeal.sub_mem hc_in hc1_in
        exact v.maximalIdeal.isMaximal.ne_top
          ((Ideal.eq_top_iff_one v.maximalIdeal.asIdeal).mpr h1_in)
      have hv_c_eq1 : v ((c_unit : 𝓞 K) : K) = 1 := by
        have hle1 : v ((c_unit : 𝓞 K) : K) ≤ 1 := by
          rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
          exact FinitePlace.norm_le_one K v.maximalIdeal c_unit
        have hnot_lt : ¬ (v ((c_unit : 𝓞 K) : K) < 1) := by
          rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap,
            FinitePlace.norm_lt_one_iff_mem]
          exact hc_not_mem
        linarith
      have hξ_ratio : ξ_rel p₁.1 * (ξ_rel p₂.1)⁻¹ = Γ p₁.1 / Γ p₂.1 := by
        dsimp only [ξ_rel]; rw [hid_eq]
        have hΓ₀_ne : Γ (j_base (𝔟 p₂.1)) ≠ 0 := hΓ_ne _
        have hΓ₂_ne : Γ p₂.1 ≠ 0 := hΓ_ne _
        field_simp [hΓ₀_ne, hΓ₂_ne]
      have hΔ_field :
          ((Δ_int : 𝓞 K) : K) =
            ((c_unit : 𝓞 K) : K) *
              (((p₁.2 : 𝓞 K) : K) * (Γ p₁.1 / Γ p₂.1) - ((p₂.2 : 𝓞 K) : K)) := by
        have ha₁' :
            algebraMap (𝓞 K) K (a_num p₁.1) =
              algebraMap (𝓞 K) K (b_den p₁.1) * ξ_rel p₁.1 := by
          simpa only [RingOfIntegers.coe_eq_algebraMap] using ha₁
        have ha'₂' :
            algebraMap (𝓞 K) K (a_inv p₂.1) =
              algebraMap (𝓞 K) K (b_inv p₂.1) * (ξ_rel p₂.1)⁻¹ := by
          simpa only [RingOfIntegers.coe_eq_algebraMap] using ha'₂
        simp only [RingOfIntegers.coe_eq_algebraMap]
        dsimp only [Δ_int, c_unit]; simp only [map_sub, map_mul]
        rw [ha₁', ha'₂', ← hξ_ratio]; ring
      rw [hΔ_field, map_mul, hv_c_eq1, one_mul] at hv_Δ
      exact hv_Δ
  have hpair_arch :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ w : InfinitePlace K, 0 < g_arch w →
          w ((((p₁.2 : 𝓞 K) : K) * (Γ p₁.1 / Γ p₂.1)) / ((p₂.2 : 𝓞 K) : K) - 1) ≤
            Real.exp (-g_arch w) := by
    intro p₁ p₂ hp₁ hp₂ w hgw
    have hα₁_mem : p₁.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
    have hα₂_mem : p₂.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
    have hξ₁_ne : ξ_val p₁.1 p₁.2 ≠ 0 := hξ_val_ne p₁.1 p₁.2 (hα_ne p₁.2 hα₁_mem)
    have hξ₂_ne : ξ_val p₂.1 p₂.2 ≠ 0 := hξ_val_ne p₂.1 p₂.2 (hα_ne p₂.2 hα₂_mem)
    have hid_eq : 𝔟 p₁.1 = 𝔟 p₂.1 := hpair_id hp₁ hp₂
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have harch_eq : Φ_arch p₁ w = Φ_arch p₂ w :=
      congr_fun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hΦ_eq).2).2).1 w
    dsimp only [Φ_arch] at harch_eq
    simp only [hgw, ↓reduceIte, Prod.mk.injEq] at harch_eq
    have hκ_pos : 0 < κ w := by dsimp only [κ]; positivity
    have hκ_inv : (κ w)⁻¹ = (1 / 4) * Real.exp (-g_arch w) := by
      dsimp only [κ]; rw [Real.exp_neg]; field_simp
    have hfloor_diff : ∀ {a b : ℝ}, ⌊a⌋ = ⌊b⌋ → |a - b| ≤ 1 := by
      intro a b hfl
      have ha1 := Int.floor_le a; have ha2 := (Int.lt_floor_add_one a).le
      have hb1 := Int.floor_le b; have hb2 := (Int.lt_floor_add_one b).le
      rw [hfl] at ha1 ha2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlog_close :
        |Real.log ‖w.embedding (ξ_val p₁.1 p₁.2)‖ -
          Real.log ‖w.embedding (ξ_val p₂.1 p₂.2)‖| ≤ (1 / 4) * Real.exp (-g_arch w) := by
      simp only [InfinitePlace.norm_embedding_eq]
      have hd := hfloor_diff harch_eq.1
      have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hκ_pos.le)
      rw [mul_one, hκ_inv] at hm
      have hlhs :
          (κ w)⁻¹ * |κ w * Real.log (w (ξ_val p₁.1 p₁.2)) -
            κ w * Real.log (w (ξ_val p₂.1 p₂.2))| =
          |Real.log (w (ξ_val p₁.1 p₁.2)) - Real.log (w (ξ_val p₂.1 p₂.2))| := by
        rw [← mul_sub, abs_mul, abs_of_pos hκ_pos, inv_mul_cancel_left₀ hκ_pos.ne']
      rw [hκ_inv] at hlhs; rwa [hlhs] at hm
    have harg_close :
        |Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
          Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| ≤ (1 / 4) * Real.exp (-g_arch w) := by
      have hd := hfloor_diff harch_eq.2
      have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hκ_pos.le)
      rw [mul_one, hκ_inv] at hm
      have hlhs :
          (κ w)⁻¹ * |κ w * Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
            κ w * Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| =
          |Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
            Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| := by
        rw [← mul_sub, abs_mul, abs_of_pos hκ_pos, inv_mul_cancel_left₀ hκ_pos.ne']
      rw [hκ_inv] at hlhs; rwa [hlhs] at hm
    have hemb₁_ne : w.embedding (ξ_val p₁.1 p₁.2) ≠ 0 := (map_ne_zero w.embedding).mpr hξ₁_ne
    have hemb₂_ne : w.embedding (ξ_val p₂.1 p₂.2) ≠ 0 := (map_ne_zero w.embedding).mpr hξ₂_ne
    have hpolar := complex_polar_ratio_sub_one_le hemb₁_ne hemb₂_ne (hg_nn w) hlog_close harg_close
    have hratio_eq :
        (((p₁.2 : 𝓞 K) : K) * (Γ p₁.1 / Γ p₂.1)) / ((p₂.2 : 𝓞 K) : K) =
          (ξ_val p₁.1 p₁.2) / (ξ_val p₂.1 p₂.2) := by
      dsimp only [ξ_val, ξ_rel]; rw [hid_eq]
      have hΓ₀_ne : Γ (j_base (𝔟 p₂.1)) ≠ 0 := hΓ_ne _
      have hΓ₂_ne : Γ p₂.1 ≠ 0 := hΓ_ne _
      have hα₂_ne : ((p₂.2 : 𝓞 K) : K) ≠ 0 :=
        RingOfIntegers.coe_ne_zero_iff.mpr (hα_ne p₂.2 hα₂_mem)
      field_simp [hΓ₀_ne, hΓ₂_ne, hα₂_ne]
    rw [hratio_eq, ← InfinitePlace.norm_embedding_eq, map_sub, map_div₀, map_one]
    exact hpolar
  have hpair_err :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ u ∈ P_y, |p_err p₁.1 u - p_err p₂.1 u| ≤ 1 / (μ : ℝ) := by
    intro p₁ p₂ hp₁ hp₂ u hu
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have herr_eq : Φ_err p₁ ⟨u, hu⟩ = Φ_err p₂ ⟨u, hu⟩ :=
      congr_fun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hΦ_eq).2).2).2).1 ⟨u, hu⟩
    dsimp only [Φ_err] at herr_eq
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
    have ha1 := Int.floor_le ((μ : ℝ) * (1 / 2 - p_err p₁.1 u))
    have ha2 := (Int.lt_floor_add_one ((μ : ℝ) * (1 / 2 - p_err p₁.1 u))).le
    have hb1 := Int.floor_le ((μ : ℝ) * (1 / 2 - p_err p₂.1 u))
    have hb2 := (Int.lt_floor_add_one ((μ : ℝ) * (1 / 2 - p_err p₂.1 u))).le
    rw [herr_eq] at ha1 ha2
    have hdiff : |(μ : ℝ) * (p_err p₁.1 u - p_err p₂.1 u)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hμ_pos] at hdiff
    rwa [le_div_iff₀' hμ_pos]
  have hpair_slack :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ w : InfinitePlace K, |δ_arch p₁.1 w - δ_arch p₂.1 w| ≤ D_slack / (B_δ : ℝ) := by
    intro p₁ p₂ hp₁ hp₂ w
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have hδ_eq : Φ_δ p₁ w = Φ_δ p₂ w :=
      congr_fun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hΦ_eq).2).2).2).2 w
    dsimp only [Φ_δ] at hδ_eq
    have ha1 := Int.floor_le ((B_δ : ℝ) * (δ_arch p₁.1 w / D_slack))
    have ha2 := (Int.lt_floor_add_one ((B_δ : ℝ) * (δ_arch p₁.1 w / D_slack))).le
    have hb1 := Int.floor_le ((B_δ : ℝ) * (δ_arch p₂.1 w / D_slack))
    have hb2 := (Int.lt_floor_add_one ((B_δ : ℝ) * (δ_arch p₂.1 w / D_slack))).le
    rw [hδ_eq] at ha1 ha2
    have h1 : |((B_δ : ℝ) / D_slack) * (δ_arch p₁.1 w - δ_arch p₂.1 w)| ≤ 1 := by
      have hrw :
          ((B_δ : ℝ) / D_slack) * (δ_arch p₁.1 w - δ_arch p₂.1 w) =
            (B_δ : ℝ) * (δ_arch p₁.1 w / D_slack) - (B_δ : ℝ) * (δ_arch p₂.1 w / D_slack) := by
        ring
      rw [hrw]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hratio_pos : 0 < (B_δ : ℝ) / D_slack := div_pos hB_δ_pos hD_slack_pos
    rw [abs_mul, abs_of_pos hratio_pos] at h1
    rw [le_div_iff₀ hB_δ_pos, mul_comm]
    have h2 : (B_δ : ℝ) * |δ_arch p₁.1 w - δ_arch p₂.1 w| / D_slack ≤ 1 := by
      rwa [div_mul_eq_mul_div] at h1
    exact (div_le_one hD_slack_pos).mp h2
  -- 5. Product-Formula injectivity of `Prod.fst` on `Fiber`
  have hfst_inj : Set.InjOn Prod.fst (Fiber : Set (ℕ × 𝓞 K)) := by
    intro p₁ hp₁ p₂ hp₂ hj_eq
    have hp₁F : p₁ ∈ Fiber := Finset.mem_coe.mp hp₁
    have hp₂F : p₂ ∈ Fiber := Finset.mem_coe.mp hp₂
    refine Prod.ext hj_eq ?_
    by_contra hα_diff
    set Δα : 𝓞 K := p₁.2 - p₂.2
    have hΔ_ne : ((Δα : 𝓞 K) : K) ≠ 0 :=
      RingOfIntegers.coe_ne_zero_iff.mpr (sub_ne_zero.mpr hα_diff)
    have hfin_le :
        (∏ᶠ v : FinitePlace K, v ((Δα : 𝓞 K) : K)) ≤ ∏ v ∈ S_fin, δ_fin v := by
      have hpt_S : ∀ v ∈ S_fin, v ((Δα : 𝓞 K) : K) ≤ δ_fin v := by
        intro v hv
        have hr := hpair_res hp₁F hp₂F v hv
        rw [hj_eq, div_self (hΓ_ne p₂.1), mul_one] at hr
        dsimp only [Δα]; push_cast; exact hr
      have hpt_all : ∀ v : FinitePlace K, v ((Δα : 𝓞 K) : K) ≤ 1 := by
        intro v
        rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
        exact FinitePlace.norm_le_one K v.maximalIdeal Δα
      let U := S_fin ∪ (FinitePlace.hasFiniteMulSupport hΔ_ne).toFinset
      have hfp :
          (∏ᶠ v : FinitePlace K, v ((Δα : 𝓞 K) : K)) = ∏ v ∈ U, v ((Δα : 𝓞 K) : K) := by
        refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hv))
      rw [hfp]
      calc
        (∏ v ∈ U, v ((Δα : 𝓞 K) : K))
          ≤ ∏ v ∈ S_fin, v ((Δα : 𝓞 K) : K) := by
            rw [← Finset.prod_sdiff (Finset.subset_union_left (s₁ := S_fin))]
            have hsdiff_le : (∏ v ∈ U \ S_fin, v ((Δα : 𝓞 K) : K)) ≤ 1 :=
              Finset.prod_le_one₀ (fun v _ => apply_nonneg v _) fun v _ => hpt_all v
            have hS_nn : 0 ≤ ∏ v ∈ S_fin, v ((Δα : 𝓞 K) : K) :=
              Finset.prod_nonneg fun v _ => apply_nonneg v _
            nlinarith
        _ ≤ ∏ v ∈ S_fin, δ_fin v := Finset.prod_le_prod₀ (fun v _ => apply_nonneg v _) hpt_S
    have hα₁_mem : p₁.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁F).1).2
    have hα₂_mem : p₂.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂F).1).2
    have harch_le :
        (∏ w : InfinitePlace K, w ((Δα : 𝓞 K) : K) ^ w.mult) ≤
          (2 * B_arch) ^ n *
            Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
      have hpt_w :
          ∀ w : InfinitePlace K,
            w ((Δα : 𝓞 K) : K) ≤ (2 * B_arch) * Real.exp (-g_arch w) := by
        intro w
        by_cases hgw : 0 < g_arch w
        · have ha := hpair_arch hp₁F hp₂F w hgw
          rw [hj_eq, div_self (hΓ_ne p₂.1), mul_one] at ha
          have hα₂_ne : ((p₂.2 : 𝓞 K) : K) ≠ 0 :=
            RingOfIntegers.coe_ne_zero_iff.mpr (hα_ne p₂.2 hα₂_mem)
          have hwα₂ : w ((p₂.2 : 𝓞 K) : K) ≤ B_arch := (hw_bounds p₂.2 hα₂_mem w).2
          have heq : ((Δα : 𝓞 K) : K) =
              (((p₁.2 : 𝓞 K) : K) / ((p₂.2 : 𝓞 K) : K) - 1) * ((p₂.2 : 𝓞 K) : K) := by
            dsimp only [Δα]; push_cast; field_simp [hα₂_ne]
          rw [heq, map_mul, mul_comm]
          calc
            w ((p₂.2 : 𝓞 K) : K) * w (((p₁.2 : 𝓞 K) : K) / ((p₂.2 : 𝓞 K) : K) - 1)
              ≤ B_arch * Real.exp (-g_arch w) :=
                mul_le_mul hwα₂ ha (apply_nonneg w _) (by positivity)
            _ ≤ (2 * B_arch) * Real.exp (-g_arch w) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        · have hgw0 : g_arch w = 0 := le_antisymm (le_of_not_gt hgw) (hg_nn w)
          rw [hgw0, neg_zero, Real.exp_zero, mul_one]
          have hw1 := (hw_bounds p₁.2 hα₁_mem w).2
          have hw2 := (hw_bounds p₂.2 hα₂_mem w).2
          have hsub : ((Δα : 𝓞 K) : K) = ((p₁.2 : 𝓞 K) : K) + (-((p₂.2 : 𝓞 K) : K)) := by
            dsimp only [Δα]; push_cast; ring
          rw [hsub]
          have htri :
              w (((p₁.2 : 𝓞 K) : K) + (-((p₂.2 : 𝓞 K) : K))) ≤
                w ((p₁.2 : 𝓞 K) : K) + w (-((p₂.2 : 𝓞 K) : K)) :=
            w.val.add_le _ _
          have hneg : w (-((p₂.2 : 𝓞 K) : K)) = w ((p₂.2 : 𝓞 K) : K) := w.val.map_neg _
          linarith
      calc
        (∏ w : InfinitePlace K, w ((Δα : 𝓞 K) : K) ^ w.mult)
          ≤ ∏ w : InfinitePlace K,
              ((2 * B_arch) ^ w.mult * Real.exp (-((w.mult : ℝ) * g_arch w))) := by
            refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ => ?_
            have hp := pow_le_pow_left₀ (apply_nonneg w _) (hpt_w w) w.mult
            rw [mul_pow, ← Real.exp_nat_mul] at hp
            simpa [mul_neg] using hp
        _ = (2 * B_arch) ^ n *
              Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              InfinitePlace.sum_mult_eq, ← Real.exp_sum, Finset.sum_neg_distrib]
    have hpf := NumberField.prod_abs_eq_one hΔ_ne
    have h1_le :
        (1 : ℝ) ≤
          (2 * B_arch) ^ n *
            Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) *
            ∏ v ∈ S_fin, δ_fin v := by
      have hm := mul_le_mul harch_le hfin_le
        (finprod_nonneg fun v => apply_nonneg v _)
        (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
      rwa [hpf] at hm
    have hδ_exp :
        (∏ v ∈ S_fin, δ_fin v) =
          Real.exp (-∑ v ∈ S_fin,
            (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [δ_fin]
      have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast
          (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
      rw [← neg_mul, mul_comm (-(e_fin v : ℝ)), Real.exp_mul, Real.exp_log hN_pos,
        Real.rpow_neg hN_pos.le, Real.rpow_natCast]
    rw [hδ_exp] at h1_le
    have h1_exp : (1 : ℝ) ≤ (2 * B_arch) ^ n * Real.exp (-G_tot) := by
      have hrw :
          (2 * B_arch) ^ n *
            Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) *
            Real.exp (-∑ v ∈ S_fin,
              (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          (2 * B_arch) ^ n * Real.exp (-G_tot) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [G_tot]; ring
      rwa [hrw] at h1_le
    have hlog1 := Real.log_nonneg h1_exp
    rw [Real.log_mul (pow_pos (by positivity) _).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at hlog1
    linarith [hG_gt]
  -- 6. Project `Fiber` onto `Jset`
  let Jset : Finset ℕ := Fiber.image Prod.fst
  have hJset_ne : Jset.Nonempty := hFiber_ne.image Prod.fst
  have hJset_sub : Jset ⊆ Finset.Icc 1 J := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hJset_card_eq : Jset.card = Fiber.card := Finset.card_image_of_injOn hfst_inj
  have hJset_card_bound :
      (J : ℝ) * (M_shell : ℝ) ≤
        (Jset.card : ℝ) *
          (((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
            ((B_δ : ℝ) ^ n) * ((μ : ℝ) ^ P_y.card) *
            ((544 * L_tot) ^ n) * Real.exp G_tot) := by
    have h1 : (Domain.card : ℝ) ≤ (BucketSet.card : ℝ) * (Fiber.card : ℝ) := by
      exact_mod_cast hDom_le_mul
    rw [hDom_card, ← hJset_card_eq] at h1; push_cast at h1
    calc
      (J : ℝ) * (M_shell : ℝ)
        ≤ (BucketSet.card : ℝ) * (Jset.card : ℝ) := h1
      _ = (Jset.card : ℝ) * (BucketSet.card : ℝ) := mul_comm _ _
      _ ≤ (Jset.card : ℝ) *
            (((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
              ((B_δ : ℝ) ^ n) * ((μ : ℝ) ^ P_y.card) *
              ((544 * L_tot) ^ n) * Real.exp G_tot) :=
          mul_le_mul_of_nonneg_left hBucket_le (Nat.cast_nonneg _)
  let ρ_map : ℕ → 𝓞 K :=
    fun j => if hj : j ∈ Jset then ((Finset.mem_image.mp hj).choose).2 else 0
  have hpair_mem : ∀ {j : ℕ} (hj : j ∈ Jset), (j, ρ_map j) ∈ Fiber := by
    intro j hj; dsimp only [ρ_map]; simp only [hj, ↓reduceDIte]
    have hspec := (Finset.mem_image.mp hj).choose_spec
    have heq : (j, ((Finset.mem_image.mp hj).choose).2) = (Finset.mem_image.mp hj).choose :=
      Prod.ext hspec.2.symm rfl
    rw [heq]; exact hspec.1
  refine ⟨Jset, ρ_map, hJset_ne, hJset_sub, hJset_card_bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hα_ne (ρ_map j) (Finset.mem_product.mp (Finset.mem_filter.mp (hpair_mem hj)).1).2
  · intro j hj w
    exact hw_bounds (ρ_map j) (Finset.mem_product.mp (Finset.mem_filter.mp (hpair_mem hj)).1).2 w
  · intro j₁ hj₁ j₂ hj₂; exact hpair_id (hpair_mem hj₁) (hpair_mem hj₂)
  · intro j₁ hj₁ j₂ hj₂ u hu; exact hpair_err (hpair_mem hj₁) (hpair_mem hj₂) u hu
  · intro j₁ hj₁ j₂ hj₂ w; exact hpair_slack (hpair_mem hj₁) (hpair_mem hj₂) w
  · intro j₁ hj₁ j₂ hj₂ v hv; exact hpair_res (hpair_mem hj₁) (hpair_mem hj₂) v hv
  · intro j₁ hj₁ j₂ hj₂ w hgw; exact hpair_arch (hpair_mem hj₁) (hpair_mem hj₂) w hgw

/-- **Slack-Bucketed Projective Tuple Height Upper Bound**:
When `|δ_arch (j_sel i) w - δ_arch j_star w| ≤ ε_slack` at every infinite place `w`, the
archimedean slack contribution in `Height.logHeight (pastenPsi m q v_vec y ϖ)` drops from
`(paramK m q) * n * (2 * n + Δ_K / 2)` to `(paramK m q) * n * ε_slack`. -/
theorem logHeight_pastenPsi_slack_bucketed_le {K : Type*} [Field K] [NumberField K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {A μ : ℕ} (_hA : 0 < A) (hμ : 1 ≤ μ)
    {y : K} (hy0 : y ≠ 0)
    {R_0 ε_slack : ℝ} (hR0_nn : 0 ≤ R_0) (hε_slack_nn : 0 ≤ ε_slack)
    (P_y : Finset (FinitePlace K)) (ord_y : FinitePlace K → ℤ)
    (hvy_not : ∀ v : FinitePlace K, v ∉ P_y → v y = 1)
    (hvy_in : ∀ v ∈ P_y, v y = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ord_y v))
    (hsum_Py : (∑ u ∈ P_y, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) * R_0)
    (htot_var :
      (∑ u ∈ P_y, ((ord_y u).natAbs : ℝ) *
          Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) +
        (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) =
          2 * Height.logHeight₁ y)
    (f : ℕ → FinitePlace K → ℤ) (p_err : ℕ → FinitePlace K → ℝ)
    (hfp : ∀ (j : ℕ), ∀ u ∈ P_y,
      (f j u : ℝ) = (ord_y u : ℝ) * ((j : ℝ) / (A : ℝ)) + p_err j u)
    (Γ : ℕ → K) (hΓ_ne : ∀ j : ℕ, Γ j ≠ 0)
    (δ_arch : ℕ → InfinitePlace K → ℝ)
    (hδ_spec : ∀ (j : ℕ) (w : InfinitePlace K),
      Real.log (w (Γ j)) =
        Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (Module.finrank ℚ K : ℝ)) +
          ((j : ℝ) / (A : ℝ)) * Real.log (w y) +
          (∑ u ∈ P_y, p_err j u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) /
            (Module.finrank ℚ K : ℝ) -
          δ_arch j w / (w.mult : ℝ))
    {j_star : ℕ} {j_sel : Fin m → ℕ}
    {ϖ : Fin m → K}
    (hϖ_eq : ∀ i : Fin m, ϖ i = Γ (j_sel i) / Γ j_star)
    (hv_ϖ_not : ∀ i : Fin m, ∀ v : FinitePlace K, v ∉ P_y → v (ϖ i) = 1)
    (hv_ϖ_in : ∀ i : Fin m, ∀ v ∈ P_y,
      v (ϖ i) =
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-(f (j_sel i) v - f j_star v)))
    (hp_diff : ∀ (i : Fin m), ∀ u ∈ P_y,
      |p_err (j_sel i) u - p_err j_star u| ≤ 1 / (μ : ℝ))
    (hδ_diff : ∀ (i : Fin m) (w : InfinitePlace K),
      |δ_arch (j_sel i) w - δ_arch j_star w| ≤ ε_slack)
    (hv_approx : ∀ i : Fin m,
      |(((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) -
          (v_vec i : ℝ) / ((m : ℝ) * (q : ℝ))| ≤
        1 / (4 * (m : ℝ) * (q : ℝ))) :
    let n : ℝ := (Module.finrank ℚ K : ℝ)
    Height.logHeight (pastenPsi m q v_vec y ϖ) ≤
      7 * Height.logHeight₁ y +
        (2 * (paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) +
        (paramK m q : ℝ) * n * ε_slack := by
  intro n
  have hn_pos : 0 < n := finrank_rat_cast_pos K
  have hmq_pos : (0 : ℝ) < (m : ℝ) * (q : ℝ) := by positivity
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
  let ι := PastenCol m q v_vec
  let s₀ : ι := ⟨(0, 0), Finset.mem_union_left _ (zero_mem_gridV hm hq hv)⟩
  have _ : Nonempty ι := ⟨s₀⟩
  let ψ : ι → K := pastenPsi m q v_vec y ϖ
  have hψ_s₀ : ψ s₀ = 1 := by dsimp only [ψ, pastenPsi, s₀]; simp
  have hψ_ne : ψ ≠ 0 := Function.ne_iff.mpr ⟨s₀, by rw [hψ_s₀]; exact one_ne_zero⟩
  have hϖ_ne : ∀ i : Fin m, ϖ i ≠ 0 :=
    fun i => by rw [hϖ_eq i]; exact div_ne_zero (hΓ_ne _) (hΓ_ne _)
  have hψ_pt_ne : ∀ s : ι, ψ s ≠ 0 := fun s =>
    mul_ne_zero (zpow_ne_zero _ hy0)
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hϖ_ne i))
  have hgrid_coeff :
      ∀ s : ι,
        (∑ i : Fin m, (s.1.2 i : ℝ)) ≤ (paramK m q : ℝ) ∧
        |(s.1.1 : ℝ) +
          ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))| ≤
            7 / 2 := by
    intro s
    have hy_sum_le : (∑ i : Fin m, (s.1.2 i : ℝ)) ≤ (paramK m q : ℝ) := by
      exact_mod_cast (gridS_bounds hm hq hv s.2).1
    have hV_w :
        ∀ p ∈ gridV m q v_vec,
          0 ≤ (p.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ∧
            (p.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ≤ 2 := by
      intro p hp
      obtain ⟨_, h0, hlt⟩ := (mem_gridV_iff hm hq hv).mp hp
      have h0_r : (0 : ℝ) ≤ (m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
          ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ) := by exact_mod_cast h0
      have hlt_r : (m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
          ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ) ≤ (paramK m q : ℝ) := by exact_mod_cast hlt.le
      have hK_le : (paramK m q : ℝ) ≤ 2 * ((m : ℝ) * (q : ℝ)) := by
        dsimp only [paramK, paramD]; push_cast
        have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hq_r : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith only [hm_r, hq_r]
      have hcomb :
          (p.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) =
            ((m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
              ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) := by
        field_simp [hmq_pos.ne']
      rw [hcomb]
      exact ⟨div_nonneg h0_r hmq_pos.le, (div_le_iff₀ hmq_pos).mpr (by linarith)⟩
    have hgrid_x :
        0 ≤ (s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ∧
          (s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ≤ 3 := by
      rcases Finset.mem_union.mp s.2 with hV | himg
      · obtain ⟨h1, h2⟩ := hV_w s.1 hV; exact ⟨h1, by linarith⟩
      · rcases Finset.mem_image.mp himg with ⟨p, hp, heq⟩
        obtain ⟨h1, h2⟩ := hV_w p hp; rw [← heq]; push_cast; exact ⟨by linarith, by linarith⟩
    let δ_arc : Fin m → ℝ :=
      fun i => (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) -
        (v_vec i : ℝ) / ((m : ℝ) * (q : ℝ))
    have harc_sum : |∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i| ≤ 1 / 2 := by
      calc
        |∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i|
          ≤ ∑ i : Fin m, |(s.1.2 i : ℝ) * δ_arc i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (1 / (4 * (m : ℝ) * (q : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hv_approx i) (Nat.cast_nonneg _)
        _ = (∑ i : Fin m, (s.1.2 i : ℝ)) * (1 / (4 * (m : ℝ) * (q : ℝ))) := by
            rw [← Finset.sum_mul]
        _ ≤ (paramK m q : ℝ) * (1 / (4 * (m : ℝ) * (q : ℝ))) :=
            mul_le_mul_of_nonneg_right hy_sum_le (by positivity)
        _ ≤ 1 / 2 := by
            have hK_le : (paramK m q : ℝ) ≤ 2 * ((m : ℝ) * (q : ℝ)) := by
              dsimp only [paramK, paramD]; push_cast
              have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hq_r : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
              nlinarith only [hm_r, hq_r]
            rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have hsplit :
        (s.1.1 : ℝ) + ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) =
          ((s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ))) +
            ∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i := by
      dsimp only [δ_arc]
      rw [Finset.sum_div, add_assoc, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨hy_sum_le, ?_⟩
    rw [hsplit]
    have htri := abs_add_le
      ((s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)))
      (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i)
    rw [abs_of_nonneg hgrid_x.1] at htri
    linarith [hgrid_x.2]
  have hsup_ge1 : ∀ (φ : AbsoluteValue K ℝ), 1 ≤ ⨆ s : ι, φ (ψ s) := by
    intro φ
    have h1 : φ (ψ s₀) = 1 := by rw [hψ_s₀, map_one]
    rw [← h1]; exact Finite.le_ciSup_of_le s₀ le_rfl
  have hfin_not_Py : ∀ v : FinitePlace K, v ∉ P_y → (⨆ s : ι, v (ψ s)) = 1 := by
    intro v hv_not
    have hpt : ∀ s : ι, v (ψ s) = 1 := by
      intro s; dsimp only [ψ, pastenPsi]
      rw [map_mul, map_zpow₀, hvy_not v hv_not, one_zpow, one_mul, map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [map_pow, hv_ϖ_not i v hv_not, one_pow]
    simp_rw [hpt]; exact ciSup_const
  have hfinprod_Py :
      (∏ᶠ v : FinitePlace K, ⨆ s : ι, v (ψ s)) = ∏ v ∈ P_y, ⨆ s : ι, v (ψ s) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot; exact hv (hfin_not_Py v hnot)
  have hlogH_eq :
      Height.logHeight ψ =
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ s : ι, w (ψ s))) +
          (∑ v ∈ P_y, Real.log (⨆ s : ι, v (ψ s))) := by
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hψ_ne, hfinprod_Py,
      Real.log_mul
        (Finset.prod_pos fun w _ => pow_pos (zero_lt_one.trans_le (hsup_ge1 w.val)) _).ne'
        (Finset.prod_pos fun v _ => zero_lt_one.trans_le (hsup_ge1 v.val)).ne',
      Real.log_prod (fun w _ => (pow_pos (zero_lt_one.trans_le (hsup_ge1 w.val)) _).ne'),
      Real.log_prod (fun v _ => (zero_lt_one.trans_le (hsup_ge1 v.val)).ne')]
    congr 1; exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _
  have hinf_bound :
      ∀ w : InfinitePlace K,
        Real.log (⨆ s : ι, w (ψ s)) ≤
          (7 / 2) * |Real.log (w y)| +
            ((paramK m q : ℝ) / (μ : ℝ)) * R_0 +
            (paramK m q : ℝ) * (ε_slack / (w.mult : ℝ)) := by
    intro w
    set M_w : ℝ :=
      (7 / 2) * |Real.log (w y)| +
        ((paramK m q : ℝ) / (μ : ℝ)) * R_0 +
        (paramK m q : ℝ) * (ε_slack / (w.mult : ℝ))
    have hsup_le : (⨆ s : ι, w (ψ s)) ≤ Real.exp M_w := by
      refine ciSup_le fun s => ?_
      have hwψ_pos : 0 < w (ψ s) := InfinitePlace.pos_iff.mpr (hψ_pt_ne s)
      rw [← Real.exp_log hwψ_pos]; apply Real.exp_le_exp.mpr
      have hlog_ψ :
          Real.log (w (ψ s)) =
            (s.1.1 : ℝ) * Real.log (w y) +
              ∑ i : Fin m, (s.1.2 i : ℝ) * Real.log (w (ϖ i)) := by
        dsimp only [ψ, pastenPsi]
        rw [map_mul, Real.log_mul
          (InfinitePlace.pos_iff.mpr (zpow_ne_zero _ hy0)).ne'
          (InfinitePlace.pos_iff.mpr
            (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hϖ_ne i))).ne',
          map_zpow₀, Real.log_zpow, map_prod,
          Real.log_prod (fun i _ => (InfinitePlace.pos_iff.mpr (pow_ne_zero _ (hϖ_ne i))).ne')]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [map_pow, Real.log_pow]
      have hlog_ϖ :
          ∀ i : Fin m,
            Real.log (w (ϖ i)) =
              (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) * Real.log (w y) +
                (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                  Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
                (δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ) := by
        intro i
        rw [hϖ_eq i, map_div₀,
          Real.log_div (InfinitePlace.pos_iff.mpr (hΓ_ne _)).ne'
            (InfinitePlace.pos_iff.mpr (hΓ_ne _)).ne',
          hδ_spec (j_sel i) w, hδ_spec j_star w]
        have hs :
            (∑ u ∈ P_y, p_err (j_sel i) u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) -
              (∑ u ∈ P_y, p_err j_star u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) =
            ∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
              Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hdiv_s :
            (∑ u ∈ P_y, p_err (j_sel i) u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
              (∑ u ∈ P_y, p_err j_star u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n =
            (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
              Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n := by
          dsimp only [n]; rw [← sub_div, hs]
        change
          (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * n) +
              ((j_sel i : ℝ) / (A : ℝ)) * Real.log (w y) +
              (∑ u ∈ P_y, p_err (j_sel i) u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
              δ_arch (j_sel i) w / (w.mult : ℝ)) -
            (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * n) +
              ((j_star : ℝ) / (A : ℝ)) * Real.log (w y) +
              (∑ u ∈ P_y, p_err j_star u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
              δ_arch j_star w / (w.mult : ℝ)) = _
        rw [← hdiv_s]; ring
      simp_rw [hlog_ϖ] at hlog_ψ
      have hrearrange :
          (s.1.1 : ℝ) * Real.log (w y) +
            ∑ i : Fin m, (s.1.2 i : ℝ) *
              ((((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) * Real.log (w y) +
                (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                  Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
                (δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ)) =
          ((s.1.1 : ℝ) +
            ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) *
            Real.log (w y) +
          (∑ i : Fin m, (s.1.2 i : ℝ) *
            ((∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
              Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n)) +
          (∑ i : Fin m, (s.1.2 i : ℝ) *
            (-(δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ))) := by
        rw [add_mul, Finset.sum_mul]
        have hpt :
            ∀ i : Fin m,
              (s.1.2 i : ℝ) *
                ((((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) * Real.log (w y) +
                  (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                    Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
                  (δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ)) =
              (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) * Real.log (w y) +
                ((s.1.2 i : ℝ) *
                  ((∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                    Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n) +
                (s.1.2 i : ℝ) *
                  (-(δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ))) :=
          fun _ => by ring
        simp_rw [hpt]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
      rw [hlog_ψ, hrearrange]
      obtain ⟨hy_sum, hcoeff_le⟩ := hgrid_coeff s
      have hb1 :
          ((s.1.1 : ℝ) +
            ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) *
            Real.log (w y) ≤ (7 / 2) * |Real.log (w y)| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
      have hb2 :
          (∑ i : Fin m, (s.1.2 i : ℝ) *
            ((∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
              Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n)) ≤
            ((paramK m q : ℝ) / (μ : ℝ)) * R_0 := by
        have hσ_le :
            ∀ i : Fin m,
              (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n ≤ R_0 / (μ : ℝ) := by
          intro i; rw [div_le_iff₀' hn_pos]
          have h1 :
              (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) ≤
                (1 / (μ : ℝ)) * (n * R_0) := by
            calc
              (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                  Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ))
                ≤ ∑ u ∈ P_y, (1 / (μ : ℝ)) *
                    Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
                  refine Finset.sum_le_sum fun u hu => ?_
                  have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) :=
                    Real.log_nonneg (by
                      exact_mod_cast
                        (NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal).le)
                  exact mul_le_mul_of_nonneg_right
                    ((le_abs_self _).trans (hp_diff i u hu)) hlogN_nn
              _ = (1 / (μ : ℝ)) *
                    (∑ u ∈ P_y, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) := by
                  rw [← Finset.mul_sum]
              _ ≤ (1 / (μ : ℝ)) * (n * R_0) :=
                  mul_le_mul_of_nonneg_left hsum_Py (by positivity)
          linarith [show (1 / (μ : ℝ)) * (n * R_0) = n * (R_0 / (μ : ℝ)) by ring]
        calc
          (∑ i : Fin m, (s.1.2 i : ℝ) *
              ((∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n))
            ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (R_0 / (μ : ℝ)) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hσ_le i) (Nat.cast_nonneg _)
          _ = (∑ i : Fin m, (s.1.2 i : ℝ)) * (R_0 / (μ : ℝ)) := by rw [← Finset.sum_mul]
          _ ≤ (paramK m q : ℝ) * (R_0 / (μ : ℝ)) :=
              mul_le_mul_of_nonneg_right hy_sum (div_nonneg hR0_nn hμ_pos.le)
          _ = ((paramK m q : ℝ) / (μ : ℝ)) * R_0 := by ring
      have hb3 :
          (∑ i : Fin m, (s.1.2 i : ℝ) *
            (-(δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ))) ≤
            (paramK m q : ℝ) * (ε_slack / (w.mult : ℝ)) := by
        have hmult_pos : (0 : ℝ) < (w.mult : ℝ) := Nat.cast_pos.mpr InfinitePlace.mult_pos
        calc
          (∑ i : Fin m, (s.1.2 i : ℝ) *
              (-(δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ)))
            ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (ε_slack / (w.mult : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              refine div_le_div_of_nonneg_right ?_ hmult_pos.le
              exact (neg_le_abs _).trans (hδ_diff i w)
          _ = (∑ i : Fin m, (s.1.2 i : ℝ)) * (ε_slack / (w.mult : ℝ)) := by
              rw [← Finset.sum_mul]
          _ ≤ (paramK m q : ℝ) * (ε_slack / (w.mult : ℝ)) :=
              mul_le_mul_of_nonneg_right hy_sum (div_nonneg hε_slack_nn hmult_pos.le)
      dsimp only [M_w]; linarith
    have hlog_le := Real.log_le_log (zero_lt_one.trans_le (hsup_ge1 w.val)) hsup_le
    rwa [Real.log_exp] at hlog_le
  have hfin_bound :
      ∀ v ∈ P_y,
        Real.log (⨆ s : ι, v (ψ s)) ≤
          ((7 / 2) * ((ord_y v).natAbs : ℝ) + (paramK m q : ℝ) / (μ : ℝ)) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    intro v hv_in
    have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg hgt.le
    set M_v : ℝ :=
      ((7 / 2) * ((ord_y v).natAbs : ℝ) + (paramK m q : ℝ) / (μ : ℝ)) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
    have hsup_le : (⨆ s : ι, v (ψ s)) ≤ Real.exp M_v := by
      refine ciSup_le fun s => ?_
      have hvψ_pos : 0 < v (ψ s) := FinitePlace.pos_iff.mpr (hψ_pt_ne s)
      rw [← Real.exp_log hvψ_pos]; apply Real.exp_le_exp.mpr
      have hlog_ψ :
          Real.log (v (ψ s)) =
            -(ord_y v * s.1.1 +
                ∑ i : Fin m, (s.1.2 i : ℤ) * (f (j_sel i) v - f j_star v) : ℤ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        dsimp only [ψ, pastenPsi]
        rw [map_mul,
          Real.log_mul (FinitePlace.pos_iff.mpr (zpow_ne_zero _ hy0)).ne'
            (FinitePlace.pos_iff.mpr
              (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hϖ_ne i))).ne',
          map_zpow₀, hvy_in v hv_in, ← zpow_mul, Real.log_zpow,
          map_prod,
          Real.log_prod (fun i _ => (FinitePlace.pos_iff.mpr (pow_ne_zero _ (hϖ_ne i))).ne')]
        have hsum_i :
            (∑ i : Fin m, Real.log (v ((ϖ i) ^ (s.1.2 i)))) =
              ∑ i : Fin m,
                (-((s.1.2 i : ℤ) * (f (j_sel i) v - f j_star v)) : ℝ) *
                  Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_pow, hv_ϖ_in i v hv_in, ← zpow_natCast _ (s.1.2 i), ← zpow_mul, Real.log_zpow]
          push_cast; ring
        rw [hsum_i, ← Finset.sum_mul]; push_cast; rw [Finset.sum_neg_distrib]; ring
      rw [hlog_ψ]; refine mul_le_mul_of_nonneg_right ?_ hlogN_nn
      obtain ⟨hy_sum, hcoeff_le⟩ := hgrid_coeff s
      have hdecomp :
          -((ord_y v * s.1.1 +
              ∑ i : Fin m, (s.1.2 i : ℤ) * (f (j_sel i) v - f j_star v) : ℤ) : ℝ) =
            -(ord_y v : ℝ) *
              ((s.1.1 : ℝ) +
                ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) -
            ∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) v - p_err j_star v) := by
        push_cast
        have hdiff_i :
            ∀ i : Fin m,
              (f (j_sel i) v : ℝ) - (f j_star v : ℝ) =
                (ord_y v : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) +
                  (p_err (j_sel i) v - p_err j_star v) := by
          intro i; rw [hfp (j_sel i) v hv_in, hfp j_star v hv_in]; ring
        simp_rw [hdiff_i]
        have hlin :
            ∀ i : Fin m,
              (s.1.2 i : ℝ) *
                ((ord_y v : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) +
                  (p_err (j_sel i) v - p_err j_star v)) =
              (ord_y v : ℝ) *
                ((s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) +
                (s.1.2 i : ℝ) * (p_err (j_sel i) v - p_err j_star v) := fun _ => by ring
        simp_rw [hlin]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hdecomp]
      have ho_abs : |(ord_y v : ℝ)| = ((ord_y v).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have ha1 :
          -(ord_y v : ℝ) *
            ((s.1.1 : ℝ) +
              ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) ≤
            (7 / 2) * ((ord_y v).natAbs : ℝ) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg, ho_abs]
        nlinarith [abs_nonneg
          ((s.1.1 : ℝ) +
            ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)))]
      have ha2 :
          -(∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) v - p_err j_star v)) ≤
            (paramK m q : ℝ) / (μ : ℝ) := by
        refine (neg_le_abs _).trans ?_
        calc
          |∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) v - p_err j_star v)|
            ≤ ∑ i : Fin m, |(s.1.2 i : ℝ) * (p_err (j_sel i) v - p_err j_star v)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (1 / (μ : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hp_diff i v hv_in) (Nat.cast_nonneg _)
          _ = (∑ i : Fin m, (s.1.2 i : ℝ)) / (μ : ℝ) := by rw [← Finset.sum_mul, mul_one_div]
          _ ≤ (paramK m q : ℝ) / (μ : ℝ) := div_le_div_of_nonneg_right hy_sum hμ_pos.le
      linarith
    have hlog_le := Real.log_le_log (zero_lt_one.trans_le (hsup_ge1 v.val)) hsup_le
    rwa [Real.log_exp] at hlog_le
  have hsum_inf :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ s : ι, w (ψ s))) ≤
        (7 / 2) * (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) +
          ((paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) +
          (paramK m q : ℝ) * n * ε_slack := by
    have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = n := by
      dsimp only [n]; exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
    have hcard_inf : (Fintype.card (InfinitePlace K) : ℝ) ≤ n := by
      have h1 : Fintype.card (InfinitePlace K) ≤ Module.finrank ℚ K := by
        calc
          Fintype.card (InfinitePlace K)
            = ∑ _w : InfinitePlace K, 1 := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          _ ≤ ∑ w : InfinitePlace K, w.mult := Finset.sum_le_sum fun _ _ => InfinitePlace.mult_pos
          _ = Module.finrank ℚ K := InfinitePlace.sum_mult_eq
      dsimp only [n]; exact_mod_cast h1
    calc
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ s : ι, w (ψ s)))
        ≤ ∑ w : InfinitePlace K,
            (w.mult : ℝ) *
              ((7 / 2) * |Real.log (w y)| +
                ((paramK m q : ℝ) / (μ : ℝ)) * R_0 +
                (paramK m q : ℝ) * (ε_slack / (w.mult : ℝ))) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hinf_bound w) (Nat.cast_nonneg _)
      _ = (7 / 2) * (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) +
            ((paramK m q : ℝ) / (μ : ℝ)) * ((∑ w : InfinitePlace K, (w.mult : ℝ)) * R_0) +
            (paramK m q : ℝ) * ((Fintype.card (InfinitePlace K) : ℝ) * ε_slack) := by
          have hpt :
              ∀ w : InfinitePlace K,
                (w.mult : ℝ) *
                  ((7 / 2) * |Real.log (w y)| +
                    ((paramK m q : ℝ) / (μ : ℝ)) * R_0 +
                    (paramK m q : ℝ) * (ε_slack / (w.mult : ℝ))) =
                (7 / 2) * ((w.mult : ℝ) * |Real.log (w y)|) +
                  (((paramK m q : ℝ) / (μ : ℝ)) * ((w.mult : ℝ) * R_0) +
                  (paramK m q : ℝ) * ε_slack) := by
            intro w
            have hm_ne : (w.mult : ℝ) ≠ 0 := (Nat.cast_pos.mpr InfinitePlace.mult_pos).ne'
            field_simp [hm_ne]; ring
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ (7 / 2) * (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) +
            ((paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) +
            (paramK m q : ℝ) * n * ε_slack := by
          rw [hsum_mult, mul_assoc (paramK m q : ℝ) n ε_slack]
          have hm := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard_inf hε_slack_nn)
            (Nat.cast_nonneg (paramK m q))
          linarith
  have hsum_fin :
      (∑ v ∈ P_y, Real.log (⨆ s : ι, v (ψ s))) ≤
        (7 / 2) *
          (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          ((paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) := by
    calc
      (∑ v ∈ P_y, Real.log (⨆ s : ι, v (ψ s)))
        ≤ ∑ v ∈ P_y,
            (((7 / 2) * ((ord_y v).natAbs : ℝ) + (paramK m q : ℝ) / (μ : ℝ)) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
          Finset.sum_le_sum fun v hv => hfin_bound v hv
      _ = (7 / 2) *
            (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            ((paramK m q : ℝ) / (μ : ℝ)) *
              (∑ v ∈ P_y, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
          have hlin :
              ∀ v : FinitePlace K,
                ((7 / 2) * ((ord_y v).natAbs : ℝ) + (paramK m q : ℝ) / (μ : ℝ)) *
                  Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
                (7 / 2) *
                  (((ord_y v).natAbs : ℝ) *
                    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
                ((paramK m q : ℝ) / (μ : ℝ)) *
                  Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun _ => by ring
          simp_rw [hlin]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (7 / 2) *
            (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            ((paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) := by
          have hm := mul_le_mul_of_nonneg_left hsum_Py (by positivity : 0 ≤ (paramK m q : ℝ) / (μ : ℝ))
          linarith
  rw [hlogH_eq]
  have h2K :
      (2 * (paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) =
        2 * (((paramK m q : ℝ) / (μ : ℝ)) * (n * R_0)) := by ring
  linarith [hsum_inf, hsum_fin, htot_var, h2K]


/-! ## Section 3: Degree-Independent `|discr F|^{1 + ε}` Field-Uniform Sub-Exponential `abc` -/

/-- Normalized slack parameter `η = min (max ε 0) 1 / 16` (`0 < η ≤ 1 / 16` whenever `0 < ε`). -/
noncomputable def linearEta (ε : ℝ) : ℝ :=
  min (max ε 0) 1 / 16

/-- Logarithmic radical cutoff `1024 * uniformNetC n + 32768 / linearEta ε`. -/
noncomputable def linearLogFloor (n : ℕ) (ε : ℝ) : ℝ :=
  1024 * uniformNetC n + 32768 / linearEta ε

/-- Radical floor `exp (linearLogFloor n ε)`. -/
noncomputable def linearRadFloor (n : ℕ) (ε : ℝ) : ℝ :=
  Real.exp (linearLogFloor n ε)

/-- Number of Minkowski slack bins per infinite place `⌈128 n / linearEta ε⌉₊ + 1`. -/
noncomputable def linearSlackBins (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (128 * (n : ℝ) / linearEta ε) + 1

/-- Sub-exponential radical coefficient dominating all ideal-log, slack-bin, polar-box, rounding,
and Fejér-arc prefactors. -/
noncomputable def linearStarC (n : ℕ) (ε : ℝ) : ℝ :=
  200000000 * ((n : ℝ) ^ 2 + 1) * uniformNetC n / linearEta ε

/-- Large-`W` sub-exponential radical coefficient `linearStarC n ε + 100000 * uniformNetC n / η`. -/
noncomputable def linearExpC (n : ℕ) (ε : ℝ) : ℝ :=
  linearStarC n ε + 100000 * uniformNetC n / linearEta ε

/-- Single-degree sub-exponential radical constant at `R_0 = max (logarithmicRadical x) 16`,
preserving the `1 + ε` exponent on `|discr K|` untouched. -/
noncomputable def linearDegreeConst (n : ℕ) (ε : ℝ) : ℝ :=
  linearExpC n ε *
    (1 + linearRadFloor n ε * Real.log (Real.log (linearRadFloor n ε)) /
          Real.log (linearRadFloor n ε))

/-- Field-uniform sub-exponential radical constant across all `[F : ℚ] ≤ d_max`. -/
noncomputable def linearUniformAbcConst (d_max : ℕ) (ε : ℝ) : ℝ :=
  1 + ∑ n ∈ Finset.Icc 1 d_max, linearDegreeConst n ε

lemma linearEta_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < linearEta ε ∧ linearEta ε ≤ 1 / 16 ∧ 16 * linearEta ε ≤ ε := by
  have hmax : max ε 0 = ε := max_eq_left hε.le
  have hmin_pos : 0 < min (max ε 0) 1 := lt_min (by linarith) zero_lt_one
  have hmin_le1 : min (max ε 0) 1 ≤ 1 := min_le_right _ _
  have hmin_leε : min (max ε 0) 1 ≤ ε := (min_le_left _ _).trans_eq hmax
  dsimp only [linearEta]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma linear_large_W_bounds {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {W : ℝ} (hW_floor : linearRadFloor n ε ≤ W) :
    0 < W ∧
    16 ≤ W ∧
    1 ≤ W ∧
    1024 * uniformNetC n ≤ Real.log W ∧
    32768 / linearEta ε ≤ Real.log W ∧
    64 ≤ Real.log W ∧
    1 ≤ Real.log (Real.log W) ∧
    W / Real.log W ≤ W * Real.log (Real.log W) / Real.log W ∧
    Real.log W ≤ W * Real.log (Real.log W) / Real.log W ∧
    64 ≤ W * Real.log (Real.log W) / Real.log W ∧
    W ≤ Real.exp (W * Real.log (Real.log W) / Real.log W) := by
  obtain ⟨hη_pos, hη_le, _⟩ := linearEta_bounds hε
  obtain ⟨_, hCnet, _, _, _⟩ := uniformNetC_bounds hn
  have hLF_pos : 64 ≤ linearLogFloor n ε := by
    dsimp only [linearLogFloor]
    have h1 : (0 : ℝ) ≤ 32768 / linearEta ε := by positivity
    nlinarith
  have hW_pos : 0 < W := (Real.exp_pos (linearLogFloor n ε)).trans_le hW_floor
  have hlogW_ge_LF : linearLogFloor n ε ≤ Real.log W := by
    have h := Real.log_le_log (Real.exp_pos (linearLogFloor n ε)) hW_floor
    rwa [Real.log_exp] at h
  have h1024 : 1024 * uniformNetC n ≤ Real.log W := by
    dsimp only [linearLogFloor] at hlogW_ge_LF
    have h1 : (0 : ℝ) ≤ 32768 / linearEta ε := by positivity
    linarith
  have h32768 : 32768 / linearEta ε ≤ Real.log W := by
    dsimp only [linearLogFloor] at hlogW_ge_LF
    nlinarith
  have hlogW_ge64 : 64 ≤ Real.log W := hLF_pos.trans hlogW_ge_LF
  have hW_ge16 : 16 ≤ W := by
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero); linarith
    have h16 : (16 : ℝ) ≤ Real.exp (linearLogFloor n ε) := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (linearLogFloor n ε) := Real.exp_le_exp.mpr (by linarith)
    exact h16.trans hW_floor
  have hW1 : 1 ≤ W := by linarith
  have hloglogW_ge1 : 1 ≤ Real.log (Real.log W) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      have h2 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [exp_half_le_two, Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hlogW_le_div : Real.log W ≤ W / Real.log W := by
    rw [le_div_iff₀ (by linarith)]
    have h1 := log_le_sqrt_of_one_le hW1
    calc
      Real.log W * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
        mul_self_le_mul_self (by linarith) h1
      _ = W := Real.mul_self_sqrt hW_pos.le
  have hdiv_le_Ψ : W / Real.log W ≤ W * Real.log (Real.log W) / Real.log W := by
    rw [mul_comm W, mul_div_assoc]
    calc
      W / Real.log W = 1 * (W / Real.log W) := (one_mul _).symm
      _ ≤ Real.log (Real.log W) * (W / Real.log W) :=
          mul_le_mul_of_nonneg_right hloglogW_ge1 (div_nonneg hW_pos.le (by linarith))
  have hlogW_le_Ψ : Real.log W ≤ W * Real.log (Real.log W) / Real.log W :=
    hlogW_le_div.trans hdiv_le_Ψ
  have hΨ_ge64 : 64 ≤ W * Real.log (Real.log W) / Real.log W := hlogW_ge64.trans hlogW_le_Ψ
  have hW_le_expΨ : W ≤ Real.exp (W * Real.log (Real.log W) / Real.log W) := by
    calc
      W = Real.exp (Real.log W) := (Real.exp_log hW_pos).symm
      _ ≤ Real.exp (W * Real.log (Real.log W) / Real.log W) := Real.exp_le_exp.mpr hlogW_le_Ψ
  exact ⟨hW_pos, hW_ge16, hW1, h1024, h32768, hlogW_ge64, hloglogW_ge1,
    hdiv_le_Ψ, hlogW_le_Ψ, hΨ_ge64, hW_le_expΨ⟩

private lemma linear_blichfeldt_shell_bounds
    {n : ℕ} {ε W D_abs Δ_K G_tot : ℝ}
    (hn_pos : 1 ≤ n)
    (hε : 0 < ε)
    (hW_floor : linearRadFloor n ε ≤ W)
    (hdiscr_ge1 : 1 ≤ D_abs)
    (hΔ_def : Δ_K = Real.log D_abs)
    (hG_lo : (4 * (n : ℝ) * W + 4 * Δ_K) - (n : ℝ) * W - (n : ℝ) * Real.log 8 ≤ G_tot) :
    let η : ℝ := linearEta ε
    let G_net : ℝ := uniformNetC n * (W / Real.log W) + (η / 4) * Δ_K
    ∃ (B_arch : ℝ) (M_shell : ℕ),
      1 ≤ B_arch ∧
      (n : ℝ) * Real.log B_arch = G_tot - G_net ∧
      (n : ℝ) * Real.log (2 * B_arch) < G_tot ∧
      1 ≤ M_shell ∧
      ((M_shell + 1 : ℕ) : ℝ) * Real.sqrt D_abs < (B_arch / 2) ^ n ∧
      Real.exp G_tot / (M_shell : ℝ) ≤
        4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K + G_net) ∧
      Real.sqrt D_abs = Real.exp ((1 / 2) * Δ_K) := by
  intro η G_net
  obtain ⟨hη_pos, hη_le, _⟩ := linearEta_bounds hε
  obtain ⟨hn_ge1, hCnet_ge8192, _, hn_le_Cnet, _⟩ := uniformNetC_bounds hn_pos
  obtain ⟨hW_pos, hW_ge16, hW1, hlogW_ge1024, _, hlogW_ge64, _, _, _, _, _⟩ :=
    linear_large_W_bounds hn_pos hε hW_floor
  have hn_rpos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
  have hdiscr_pos : 0 < D_abs := zero_lt_one.trans_le hdiscr_ge1
  have hΔ_nn : 0 ≤ Δ_K := by rw [hΔ_def]; exact Real.log_nonneg hdiscr_ge1
  set C_net : ℝ := uniformNetC n
  have hCnet_pos : 0 < C_net := by linarith only [hCnet_ge8192]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog8_le3 : Real.log 8 ≤ 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]; push_cast; linarith only [hlog2_le1]
  have hG_diff_ge : (n : ℝ) * W + 3 * Δ_K ≤ G_tot - G_net := by
    have h2 : (n : ℝ) * Real.log 8 ≤ 3 * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog8_le3 hn_rpos.le).trans_eq (mul_comm _ _)
    have h3 : 3 * (n : ℝ) ≤ (n : ℝ) * W := by
      calc
        3 * (n : ℝ) = (n : ℝ) * 3 := by ring
        _ ≤ (n : ℝ) * W := mul_le_mul_of_nonneg_left (by linarith only [hW_ge16]) hn_rpos.le
    have hCnetW : C_net * (W / Real.log W) ≤ (n : ℝ) * W := by
      have hdiv : C_net / Real.log W ≤ 1 := by
        rw [div_le_one (by linarith only [hlogW_ge64])]
        linarith only [hlogW_ge1024, hCnet_pos]
      calc
        C_net * (W / Real.log W) = (C_net / Real.log W) * W := by ring
        _ ≤ 1 * W := mul_le_mul_of_nonneg_right hdiv hW_pos.le
        _ ≤ (n : ℝ) * W := mul_le_mul_of_nonneg_right hn_ge1 hW_pos.le
    have hηΔ : (η / 4) * Δ_K ≤ Δ_K := by nlinarith only [hη_le, hΔ_nn]
    have hGn_def : G_net = C_net * (W / Real.log W) + (η / 4) * Δ_K := rfl
    linarith only [hG_lo, h2, h3, hCnetW, hηΔ, hGn_def]
  let B_arch : ℝ := Real.exp ((G_tot - G_net) / (n : ℝ))
  have hG_diff_nn : 0 ≤ G_tot - G_net := by
    have h1 : 0 ≤ (n : ℝ) * W := mul_nonneg hn_rpos.le hW_pos.le
    linarith only [h1, hΔ_nn, hG_diff_ge]
  have hB1 : 1 ≤ B_arch := Real.one_le_exp (div_nonneg hG_diff_nn hn_rpos.le)
  have hn_logB : (n : ℝ) * Real.log B_arch = G_tot - G_net := by
    dsimp only [B_arch]; rw [Real.log_exp, mul_div_cancel₀ _ hn_rpos.ne']
  have hG_gt_shell : (n : ℝ) * Real.log (2 * B_arch) < G_tot := by
    have hlog2B :
        (n : ℝ) * Real.log (2 * B_arch) = (n : ℝ) * Real.log 2 + (G_tot - G_net) := by
      rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hB1).ne', mul_add, hn_logB]
    have hW_div_ge64 : 64 ≤ W / Real.log W := hlogW_ge64.trans (by
      rw [le_div_iff₀ (by linarith only [hlogW_ge64])]
      have h1 := log_le_sqrt_of_one_le hW1
      calc
        Real.log W * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
          mul_self_le_mul_self (by linarith only [hlogW_ge64]) h1
        _ = W := Real.mul_self_sqrt hW_pos.le)
    have hGn_gt : (n : ℝ) * Real.log 2 < G_net := by
      have hηΔ_nn : 0 ≤ (η / 4) * Δ_K := by positivity
      have hGn_def : G_net = C_net * (W / Real.log W) + (η / 4) * Δ_K := rfl
      nlinarith only [hn_ge1, hn_le_Cnet, hlog2_le1, hW_div_ge64, hCnet_pos, hηΔ_nn, hGn_def]
    linarith only [hlog2B, hGn_gt]
  let V_shell : ℝ := (B_arch / 2) ^ n / Real.sqrt D_abs
  have hsqrt_discr_exp : Real.sqrt D_abs = Real.exp ((1 / 2) * Δ_K) := by
    rw [hΔ_def, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiscr_pos]; ring_nf
  have hB_pow_eq : (B_arch / 2) ^ n = Real.exp (G_tot - G_net) / (2 : ℝ) ^ n := by
    rw [div_pow]; congr 1; dsimp only [B_arch]
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_rpos.ne']
  have hV_ge16 : 16 ≤ V_shell := by
    dsimp only [V_shell]
    rw [hB_pow_eq, div_div,
      le_div_iff₀ (mul_pos (pow_pos (by norm_num) n) (Real.sqrt_pos.mpr hdiscr_pos))]
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      have hh := Real.add_one_lt_exp (one_ne_zero); linarith only [hh]
    have h16_exp : (16 : ℝ) ≤ Real.exp 4 := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le_e 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2n_exp : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      calc
        (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2_le_e n
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    calc
      16 * ((2 : ℝ) ^ n * Real.sqrt D_abs)
        ≤ Real.exp 4 * (Real.exp (n : ℝ) * Real.exp ((1 / 2) * Δ_K)) := by
          rw [hsqrt_discr_exp]
          exact mul_le_mul h16_exp
            (mul_le_mul_of_nonneg_right h2n_exp (Real.exp_pos _).le)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp (4 + (n : ℝ) + (1 / 2) * Δ_K) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (G_tot - G_net) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [hn_ge1, hW_ge16, hΔ_nn, hG_diff_ge]
  let M_shell : ℕ := Nat.floor (V_shell / 2)
  have hM_ge8 : 8 ≤ M_shell := Nat.le_floor (by linarith only [hV_ge16])
  have hM_pos : 1 ≤ M_shell := by omega
  have hvol_shell : ((M_shell + 1 : ℕ) : ℝ) * Real.sqrt D_abs < (B_arch / 2) ^ n := by
    have hM_le : (M_shell : ℝ) ≤ V_shell / 2 := Nat.floor_le (by linarith only [hV_ge16])
    have hlt_V : ((M_shell + 1 : ℕ) : ℝ) < V_shell := by push_cast; linarith only [hM_le, hV_ge16]
    have hm := mul_lt_mul_of_pos_right hlt_V (Real.sqrt_pos.mpr hdiscr_pos)
    have hV_mul : V_shell * Real.sqrt D_abs = (B_arch / 2) ^ n :=
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hdiscr_pos).ne'
    rwa [hV_mul] at hm
  have hM_ge_quarter : V_shell / 4 ≤ (M_shell : ℝ) := by
    have hlt : V_shell / 2 < (M_shell : ℝ) + 1 := Nat.lt_floor_add_one (V_shell / 2)
    linarith only [hlt, hV_ge16]
  have hexpG_div_M :
      Real.exp G_tot / (M_shell : ℝ) ≤
        4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K + G_net) := by
    have hM_rpos : (0 : ℝ) < (M_shell : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM_pos)
    rw [div_le_iff₀ hM_rpos]
    have h1 : V_shell / 4 =
        Real.exp (G_tot - G_net) / (4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K)) := by
      dsimp only [V_shell]; rw [hB_pow_eq, hsqrt_discr_exp]; field_simp
    have h2 :
        Real.exp G_tot =
          (4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K + G_net)) * (V_shell / 4) := by
      rw [h1, Real.exp_add]
      have hden_ne : (4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K)) ≠ 0 := by positivity
      field_simp [hden_ne]; rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left hM_ge_quarter (by positivity)
  exact ⟨B_arch, M_shell, hB1, hn_logB, hG_gt_shell, hM_pos, hvol_shell,
    hexpG_div_M, hsqrt_discr_exp⟩

private lemma linear_adelic_contradiction
    {n d q : ℕ} {ε W Δ_K H_x H_y G_tot B_arch psi_height : ℝ}
    (hn : 1 ≤ n)
    (hε : 0 < ε)
    (hW_floor : linearRadFloor n ε ≤ W)
    (hΔ_nn : 0 ≤ Δ_K)
    (hd_ge1 : 1 ≤ d)
    (hq_gt : d / 2 < q)
    (hHy_le_two : H_y ≤ 2 * H_x)
    (hHxd_hi : H_x / (d : ℝ) ≤ 2 * (4 * (n : ℝ) * W + 4 * Δ_K))
    (hG_le_2X0 : G_tot ≤ 2 * (4 * (n : ℝ) * W + 4 * Δ_K))
    (hn_logB : (n : ℝ) * Real.log B_arch =
      G_tot - (uniformNetC n * (W / Real.log W) + (linearEta ε / 4) * Δ_K))
    (hadelic :
      (G_tot - (n : ℝ) * Real.log B_arch) / 2 ≤
        psi_height / (paramD (Nat.floor ((1 / 4) * Real.log W)) q : ℝ) +
          (n : ℝ) * Real.log B_arch / ((Nat.floor ((1 / 4) * Real.log W) : ℝ) + 1) +
          30 * (n : ℝ) * ((Nat.floor ((1 / 4) * Real.log W) : ℝ) + 2) *
            (2 : ℝ) ^ (Nat.floor ((1 / 4) * Real.log W)))
    (hupper :
      psi_height ≤
        7 * H_y +
          (2 * (paramK (Nat.floor ((1 / 4) * Real.log W)) q : ℝ) /
              (Nat.floor ((1 / 4) * Real.log W) : ℝ)) * ((n : ℝ) * W) +
          (paramK (Nat.floor ((1 / 4) * Real.log W)) q : ℝ) * (n : ℝ) *
            ((2 * (n : ℝ) + (1 / 2) * Δ_K) / (linearSlackBins n ε : ℝ))) :
    False := by
  obtain ⟨hη_pos, hη_le, _⟩ := linearEta_bounds hε
  obtain ⟨hn_ge1, hCnet_ge8192, _, _, _⟩ := uniformNetC_bounds hn
  obtain ⟨hW_pos, _, hW1, hlogW_ge1024, hlogW_ge_η, hlogW_ge64, _, _, _, _, _⟩ :=
    linear_large_W_bounds hn hε hW_floor
  let η : ℝ := linearEta ε
  let C_net : ℝ := uniformNetC n
  let X_0 : ℝ := 4 * (n : ℝ) * W + 4 * Δ_K
  let G_net : ℝ := C_net * (W / Real.log W) + (η / 4) * Δ_K
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  have hCnet_pos : 0 < C_net := by linarith only [hCnet_ge8192]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hX0_pos : 0 < X_0 := by
    dsimp only [X_0]
    have : 0 < (n : ℝ) * W := mul_pos (zero_lt_one.trans_le hn_ge1) hW_pos
    linarith
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_le : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
  have hm1_ge : (1 / 4) * Real.log W ≤ (m : ℝ) + 1 :=
    (Nat.lt_floor_add_one ((1 / 4) * Real.log W)).le
  have hm_ge_eighth : (1 / 8) * Real.log W ≤ (m : ℝ) := by
    have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge16
    linarith only [hm1_ge, this, hlogW_ge64]
  have hq_pos : 0 < q := (Nat.zero_le (d / 2)).trans_lt hq_gt
  have hq_ge_half : (d : ℝ) / 2 ≤ (q : ℝ) := by
    have hnat : d < 2 * q := by omega
    have hc : (d : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hnat
    linarith only [hc]
  have hD_pos : (0 : ℝ) < (paramD m q : ℝ) := by dsimp only [paramD]; positivity
  have hD_lo : ((1 / 4) * Real.log W) * ((d : ℝ) / 2) ≤ (paramD m q : ℝ) := by
    have hD_ge : ((m : ℝ) + 1) * ((d : ℝ) / 2) ≤ (paramD m q : ℝ) := by
      dsimp only [paramD]; push_cast
      exact mul_le_mul_of_nonneg_left hq_ge_half (by positivity)
    exact (mul_le_mul_of_nonneg_right hm1_ge (by positivity)).trans hD_ge
  have hKD : (paramK m q : ℝ) ≤ 2 * (paramD m q : ℝ) := by
    dsimp only [paramK, paramD]; push_cast
    have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith only [hm2_r, hq0]
  have hW_div_ge64 : 64 ≤ W / Real.log W := by
    refine hlogW_ge64.trans ?_
    rw [le_div_iff₀ (by linarith only [hlogW_ge64])]
    have h1 := log_le_sqrt_of_one_le hW1
    calc
      Real.log W * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
        mul_self_le_mul_self (by linarith only [hlogW_ge64]) h1
      _ = W := Real.mul_self_sqrt hW_pos.le
  have ht1a :
      (7 * H_y) / (paramD m q : ℝ) ≤
        896 * (n : ℝ) * (W / Real.log W) + (η / 32) * Δ_K := by
    have hHy_d : H_y ≤ 4 * X_0 * (d : ℝ) := by
      have hh : H_x ≤ 2 * X_0 * (d : ℝ) := (div_le_iff₀ hd_pos).mp hHxd_hi
      linarith only [hHy_le_two, hh]
    have hstep : (7 * H_y) / (paramD m q : ℝ) ≤ 224 * (X_0 / Real.log W) := by
      rw [div_le_iff₀ hD_pos]
      have hm := mul_le_mul_of_nonneg_left hD_lo
        (by positivity : 0 ≤ 224 * (X_0 / Real.log W))
      have hsimp :
          (224 * (X_0 / Real.log W)) * (((1 / 4) * Real.log W) * ((d : ℝ) / 2)) =
            7 * (4 * X_0 * (d : ℝ)) := by
        field_simp [(by linarith only [hlogW_ge64] : Real.log W ≠ 0)]; ring
      rw [hsimp] at hm
      linarith only [hHy_d, hm]
    have hsplit_X0 :
        224 * (X_0 / Real.log W) =
          896 * (n : ℝ) * (W / Real.log W) + (896 / Real.log W) * Δ_K := by
      dsimp only [X_0]; field_simp [(by linarith only [hlogW_ge64] : Real.log W ≠ 0)]; ring
    have h896 : 896 / Real.log W ≤ η / 32 := by
      rw [div_le_iff₀ (by linarith only [hlogW_ge64])]
      have hm := (div_le_iff₀ hη_pos).mp (show 32768 / η ≤ Real.log W from hlogW_ge_η)
      nlinarith only [hm]
    have hm_Δ := mul_le_mul_of_nonneg_right h896 hΔ_nn
    linarith only [hstep, hsplit_X0, hm_Δ]
  have ht1b :
      ((2 * (paramK m q : ℝ) / (m : ℝ)) * ((n : ℝ) * W)) / (paramD m q : ℝ) ≤
        32 * (n : ℝ) * (W / Real.log W) := by
    have hrew :
        ((2 * (paramK m q : ℝ) / (m : ℝ)) * ((n : ℝ) * W)) / (paramD m q : ℝ) =
          ((2 / (m : ℝ)) * ((paramK m q : ℝ) / (paramD m q : ℝ))) * ((n : ℝ) * W) := by
      field_simp [hD_pos.ne', hm_pos.ne']
    rw [hrew]
    have ha : (paramK m q : ℝ) / (paramD m q : ℝ) ≤ 2 := (div_le_iff₀ hD_pos).mpr hKD
    have hb : 2 / (m : ℝ) ≤ 16 / Real.log W := by
      rw [div_le_div_iff₀ hm_pos (by linarith only [hlogW_ge64])]
      linarith only [hm_ge_eighth]
    calc
      ((2 / (m : ℝ)) * ((paramK m q : ℝ) / (paramD m q : ℝ))) * ((n : ℝ) * W)
        ≤ ((16 / Real.log W) * 2) * ((n : ℝ) * W) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hb ha (by positivity) (by positivity))
            (mul_nonneg (zero_le_one.trans hn_ge1) hW_pos.le)
      _ = 32 * (n : ℝ) * (W / Real.log W) := by ring
  have ht1c :
      ((paramK m q : ℝ) * (n : ℝ) * ((2 * (n : ℝ) + (1 / 2) * Δ_K) / (linearSlackBins n ε : ℝ))) /
          (paramD m q : ℝ) ≤
        4 * (n : ℝ) ^ 2 * (W / Real.log W) + (η / 128) * Δ_K := by
    have hB_δ_ge : 128 * (n : ℝ) / η ≤ (linearSlackBins n ε : ℝ) := by
      dsimp only [linearSlackBins]; push_cast
      linarith [Nat.le_ceil (128 * (n : ℝ) / η)]
    have hB_δ_ge1 : (1 : ℝ) ≤ (linearSlackBins n ε : ℝ) := by
      dsimp only [linearSlackBins]; push_cast; linarith
    have hn_div_B : (n : ℝ) / (linearSlackBins n ε : ℝ) ≤ η / 128 := by
      rw [div_le_iff₀ (zero_lt_one.trans_le hB_δ_ge1)]
      have hm := (div_le_iff₀ hη_pos).mp hB_δ_ge
      nlinarith only [hm]
    have hn_div_le1 : (n : ℝ) / (linearSlackBins n ε : ℝ) ≤ (n : ℝ) :=
      div_le_self (zero_le_one.trans hn_ge1) hB_δ_ge1
    have hrew :
        ((paramK m q : ℝ) * (n : ℝ) * ((2 * (n : ℝ) + (1 / 2) * Δ_K) / (linearSlackBins n ε : ℝ))) /
            (paramD m q : ℝ) =
          ((paramK m q : ℝ) / (paramD m q : ℝ)) *
            (((n : ℝ) / (linearSlackBins n ε : ℝ)) * (2 * (n : ℝ) + (1 / 2) * Δ_K)) := by
      field_simp [hD_pos.ne', (zero_lt_one.trans_le hB_δ_ge1).ne']
    rw [hrew]
    have ha : (paramK m q : ℝ) / (paramD m q : ℝ) ≤ 2 := (div_le_iff₀ hD_pos).mpr hKD
    have h1 :
        ((paramK m q : ℝ) / (paramD m q : ℝ)) *
            (((n : ℝ) / (linearSlackBins n ε : ℝ)) * (2 * (n : ℝ) + (1 / 2) * Δ_K)) ≤
          4 * (n : ℝ) * ((n : ℝ) / (linearSlackBins n ε : ℝ)) +
            ((n : ℝ) / (linearSlackBins n ε : ℝ)) * Δ_K := by
      have hm := mul_le_mul_of_nonneg_right ha
        (by positivity : 0 ≤ ((n : ℝ) / (linearSlackBins n ε : ℝ)) * (2 * (n : ℝ) + (1 / 2) * Δ_K))
      linarith only [hm]
    have h2 : 4 * (n : ℝ) * ((n : ℝ) / (linearSlackBins n ε : ℝ)) ≤
        4 * (n : ℝ) ^ 2 * (W / Real.log W) := by
      have ha' : 4 * (n : ℝ) * ((n : ℝ) / (linearSlackBins n ε : ℝ)) ≤ 4 * (n : ℝ) ^ 2 := by
        nlinarith only [hn_ge1, hn_div_le1]
      have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [ha', hsq, hW_div_ge64]
    have h3 : ((n : ℝ) / (linearSlackBins n ε : ℝ)) * Δ_K ≤ (η / 128) * Δ_K :=
      mul_le_mul_of_nonneg_right hn_div_B hΔ_nn
    linarith only [h1, h2, h3]
  have hrhs1 :
      psi_height / (paramD m q : ℝ) ≤
        (928 * (n : ℝ) + 4 * (n : ℝ) ^ 2) * (W / Real.log W) +
          (5 / 128) * η * Δ_K := by
    have hdiv := div_le_div_of_nonneg_right hupper hD_pos.le
    rw [add_div, add_div] at hdiv
    linarith only [hdiv, ht1a, ht1b, ht1c]
  have hrhs2 :
      (n : ℝ) * Real.log B_arch / ((m : ℝ) + 1) ≤
        32 * (n : ℝ) * (W / Real.log W) + (1 / 128) * η * Δ_K := by
    have hlogB_le : (n : ℝ) * Real.log B_arch ≤ 2 * X_0 := by
      have hGn_nn : 0 ≤ G_net := by dsimp only [G_net]; positivity
      have hGn_def : G_net = uniformNetC n * (W / Real.log W) + (linearEta ε / 4) * Δ_K := rfl
      have hX0_def : X_0 = 4 * (n : ℝ) * W + 4 * Δ_K := rfl
      linarith only [hn_logB, hG_le_2X0, hGn_nn, hGn_def, hX0_def]
    have h1 :
        (n : ℝ) * Real.log B_arch / ((m : ℝ) + 1) ≤ (2 * X_0) / ((1 / 4) * Real.log W) :=
      div_le_div₀ (by positivity) hlogB_le (by linarith only [hlogW_ge64]) hm1_ge
    have h2 :
        (2 * X_0) / ((1 / 4) * Real.log W) =
          32 * (n : ℝ) * (W / Real.log W) + (32 / Real.log W) * Δ_K := by
      dsimp only [X_0]; field_simp [(by linarith only [hlogW_ge64] : Real.log W ≠ 0)]; ring
    have h32 : 32 / Real.log W ≤ (1 / 128) * η := by
      rw [div_le_iff₀ (by linarith only [hlogW_ge64])]
      have hm := (div_le_iff₀ hη_pos).mp (show 32768 / η ≤ Real.log W from hlogW_ge_η)
      nlinarith only [hm]
    have hm_Δ := mul_le_mul_of_nonneg_right h32 hΔ_nn
    linarith only [h1, h2, hm_Δ]
  have hrhs3 :
      30 * (n : ℝ) * ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤ 30 * (n : ℝ) * (W / Real.log W) := by
    have hm_pow := m_add_two_mul_two_pow_le_div_log hW1 hlogW_ge64 hm_le
    calc
      30 * (n : ℝ) * ((m : ℝ) + 2) * (2 : ℝ) ^ m
        = (30 * (n : ℝ)) * (((m : ℝ) + 2) * (2 : ℝ) ^ m) := by ring
      _ ≤ (30 * (n : ℝ)) * (W / Real.log W) :=
          mul_le_mul_of_nonneg_left hm_pow (by linarith only [hn_ge1])
      _ = 30 * (n : ℝ) * (W / Real.log W) := by ring
  have hlhs_eq : (G_tot - (n : ℝ) * Real.log B_arch) / 2 = (1 / 2) * G_net := by
    dsimp only [G_net, C_net, η]; linarith only [hn_logB]
  have hrhs_le_quarter :
      psi_height / (paramD m q : ℝ) +
          (n : ℝ) * Real.log B_arch / ((m : ℝ) + 1) +
          30 * (n : ℝ) * ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤
        (1 / 4) * G_net := by
    have hcoefW : 990 * (n : ℝ) + 4 * (n : ℝ) ^ 2 ≤ (1 / 4) * C_net := by
      have hd : C_net = 4096 * ((n : ℝ) ^ 2 + 1) := rfl
      nlinarith only [hd, hn_ge1]
    have hmW := mul_le_mul_of_nonneg_right hcoefW (by linarith only [hW_div_ge64] : 0 ≤ W / Real.log W)
    have hcoefΔ : (6 / 128) * η * Δ_K ≤ (1 / 4) * ((η / 4) * Δ_K) := by nlinarith only [hη_pos, hΔ_nn]
    have hGn_def : G_net = C_net * (W / Real.log W) + (η / 4) * Δ_K := rfl
    linarith only [hrhs1, hrhs2, hrhs3, hmW, hcoefΔ, hGn_def]
  have hGn_pos : 0 < G_net := by
    dsimp only [G_net]; positivity
  linarith only [hadelic, hlhs_eq, hrhs_le_quarter, hGn_pos]

private lemma linear_pigeonhole_card_ge_arc_threshold
    {n d A M_shell B_id card_Py card_Jset : ℕ} {ε W Δ_K G_tot B_arch : ℝ}
    (hn_pos : 1 ≤ n)
    (hε : 0 < ε)
    (hW_floor : linearRadFloor n ε ≤ W)
    (hΔ_nn : 0 ≤ Δ_K)
    (hd_ge1 : 1 ≤ d)
    (hM_pos : 1 ≤ M_shell)
    (hBid_ge1_nat : 1 ≤ B_id)
    (hBid_real_le : (B_id : ℝ) ≤ (3 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K))
    (hJ_ge_d4 : (d : ℝ) / 4 ≤ ((A / 4 : ℕ) : ℝ))
    (hAd_le : 1 + (A : ℝ) / (d : ℝ) ≤ 21 * (4 * (n : ℝ) * W + 4 * Δ_K))
    (hd_ge_exp :
      Real.exp (linearStarC n ε * (W * Real.log (Real.log W) / Real.log W) +
        (1 + 4 * linearEta ε) * Δ_K) ≤ (d : ℝ))
    (hcard_Py : (card_Py : ℝ) ≤ 3 * (n : ℝ) * W / Real.log W)
    (hB1 : 1 ≤ B_arch)
    (hG_le_2X0 : G_tot ≤ 2 * (4 * (n : ℝ) * W + 4 * Δ_K))
    (hn_logB : (n : ℝ) * Real.log B_arch =
      G_tot - (uniformNetC n * (W / Real.log W) + (linearEta ε / 4) * Δ_K))
    (hexpG_div_M :
      Real.exp G_tot / (M_shell : ℝ) ≤
        4 * (2 : ℝ) ^ n *
          Real.exp ((1 / 2) * Δ_K +
            (uniformNetC n * (W / Real.log W) + (linearEta ε / 4) * Δ_K)))
    (hJset_card_raw :
      ((A / 4 : ℕ) : ℝ) * (M_shell : ℝ) ≤
        (card_Jset : ℝ) *
          (((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
            ((linearSlackBins n ε : ℝ) ^ n) *
            (((Nat.floor ((1 / 4) * Real.log W) : ℕ) : ℝ) ^ card_Py) *
            ((544 * (((n : ℝ) + 1) * Real.log B_arch +
              (1 + W + 2 * (n : ℝ) + (1 / 2) * Δ_K))) ^ n) *
            Real.exp G_tot)) :
    let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
    131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) * Real.log (d : ℝ) ≤ (card_Jset : ℝ) := by
  intro m
  obtain ⟨hη_pos, hη_le, _⟩ := linearEta_bounds hε
  obtain ⟨hn_ge1, hCnet_ge8192, _, hn_le_Cnet, _⟩ := uniformNetC_bounds hn_pos
  obtain ⟨hW_pos, hW_ge16, hW1, _, _, hlogW_ge64, _, hdiv_le_Ψ, _, hΨ_ge64, hW_le_expΨ⟩ :=
    linear_large_W_bounds hn_pos hε hW_floor
  set η : ℝ := linearEta ε
  set C_net : ℝ := uniformNetC n
  set C_star : ℝ := linearStarC n ε
  set Ψ_W : ℝ := W * Real.log (Real.log W) / Real.log W
  let X_0 : ℝ := 4 * (n : ℝ) * W + 4 * Δ_K
  let G_net : ℝ := C_net * (W / Real.log W) + (η / 4) * Δ_K
  let L_rel : ℝ := 1 + W + 2 * (n : ℝ) + (1 / 2) * Δ_K
  let L_tot : ℝ := ((n : ℝ) + 1) * Real.log B_arch + L_rel
  have hn_rpos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
  have hCnet_pos : 0 < C_net := by linarith only [hCnet_ge8192]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hμ_ge1 : 1 ≤ m := by omega
  have h1_div_η_ge16 : 16 ≤ 1 / η := by
    rw [le_div_iff₀ hη_pos]; linarith only [hη_le]
  have hM_rpos : (0 : ℝ) < (M_shell : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM_pos)
  set P_buck : ℝ :=
    ((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
      ((linearSlackBins n ε : ℝ) ^ n) * ((m : ℝ) ^ card_Py) *
      ((544 * L_tot) ^ n) * (Real.exp G_tot / (M_shell : ℝ))
  have hJset_div : (d : ℝ) / 4 ≤ (card_Jset : ℝ) * P_buck := by
    have h1 := (le_div_iff₀ hM_rpos).mpr hJset_card_raw
    have hrw :
        (card_Jset : ℝ) *
          (((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
            ((linearSlackBins n ε : ℝ) ^ n) * ((m : ℝ) ^ card_Py) *
            ((544 * L_tot) ^ n) * Real.exp G_tot) / (M_shell : ℝ) =
        (card_Jset : ℝ) * P_buck := by
      dsimp only [P_buck]; ring
    rw [hrw] at h1
    exact hJ_ge_d4.trans h1
  -- Factor 1: `1 / η ≤ exp ((1 / η) * Ψ_W)`
  have hinv_η_exp : 1 / η ≤ Real.exp ((1 / η) * Ψ_W) := by
    calc
      1 / η ≤ Real.exp (1 / η) := self_le_exp _
      _ ≤ Real.exp ((1 / η) * Ψ_W) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [h1_div_η_ge16, hΨ_ge64]
  -- Factor 2: `4 * (131072 * m^6 * (1 + A / d))`
  have hm_le_W : (m : ℝ) ≤ W := by
    have h1 : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
    have h2 : Real.log W ≤ W := (log_le_sqrt_of_one_le hW1).trans (by
      have hm' : 1 * Real.sqrt W ≤ Real.sqrt W * Real.sqrt W :=
        mul_le_mul_of_nonneg_right
          (by have := Real.sqrt_le_sqrt hW1; rwa [Real.sqrt_one] at this)
          (Real.sqrt_nonneg W)
      rwa [one_mul, Real.mul_self_sqrt hW_pos.le] at hm')
    linarith only [h1, h2, hlogW_ge64]
  have hArc_pre :
      4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ))) ≤
        Real.exp ((60000000 * C_net / η) * Ψ_W + (η / 4) * Δ_K) := by
    have hX0_prod : X_0 ≤ (4 * C_net * W) * (1 + Δ_K) := by
      dsimp only [X_0]
      have hnW : (n : ℝ) * W ≤ C_net * W := mul_le_mul_of_nonneg_right hn_le_Cnet hW_pos.le
      have hCW1 : (1 : ℝ) ≤ C_net * W := by nlinarith only [hCnet_ge8192, hW1]
      have hΔ_CW : Δ_K ≤ (C_net * W) * Δ_K := by
        simpa using mul_le_mul_of_nonneg_right hCW1 hΔ_nn
      linarith only [hnW, hΔ_CW]
    have h1_add_Δ := one_add_le_exp_linear (show 0 < η / 4 by linarith) hΔ_nn
    have hdiv_rw : 1 / (η / 4) = 4 / η := by field_simp [hη_pos.ne']
    rw [hdiv_rw] at h1_add_Δ
    have hW6 : (m : ℝ) ^ 6 ≤ Real.exp (6 * Ψ_W) := by
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) (hm_le_W.trans hW_le_expΨ) 6
      rwa [← Real.exp_nat_mul] at hp
    calc
      4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))
        ≤ (4 * 131072 * 21 * (4 * C_net)) * W * (1 + Δ_K) * (m : ℝ) ^ 6 := by
          have hm6_nn : 0 ≤ (m : ℝ) ^ 6 := by positivity
          have hX0_def : X_0 = 4 * (n : ℝ) * W + 4 * Δ_K := rfl
          have hAd_X0 : 1 + (A : ℝ) / (d : ℝ) ≤ 21 * ((4 * C_net * W) * (1 + Δ_K)) := by
            linarith only [hAd_le, hX0_def, hX0_prod]
          have hm_mul := mul_le_mul_of_nonneg_left hAd_X0
            (by positivity : 0 ≤ 4 * 131072 * (m : ℝ) ^ 6)
          linarith only [hm_mul]
      _ ≤ ((Real.exp (45000000 * C_net) * Real.exp Ψ_W) *
            Real.exp (1 + 4 / η + (η / 4) * Δ_K)) * Real.exp (6 * Ψ_W) := by
          have ha : 4 * 131072 * 21 * (4 * C_net) ≤ Real.exp (45000000 * C_net) :=
            (by linarith only [hCnet_pos] : 4 * 131072 * 21 * (4 * C_net) ≤ 45000000 * C_net).trans
              (self_le_exp _)
          have hab : (4 * 131072 * 21 * (4 * C_net)) * W ≤
              Real.exp (45000000 * C_net) * Real.exp Ψ_W :=
            mul_le_mul ha hW_le_expΨ hW_pos.le (Real.exp_pos _).le
          have habc := mul_le_mul hab h1_add_Δ (by linarith only [hΔ_nn]) (by positivity)
          exact mul_le_mul habc hW6 (by positivity) (by positivity)
      _ = Real.exp ((45000000 * C_net + 1 + 4 / η + 7 * Ψ_W) + (η / 4) * Δ_K) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((60000000 * C_net / η) * Ψ_W + (η / 4) * Δ_K) := by
          apply Real.exp_le_exp.mpr
          have hCη : 8192 ≤ C_net / η := by
            rw [le_div_iff₀ hη_pos]; nlinarith only [hCnet_ge8192, hη_le]
          have h1 : 45000000 * C_net ≤ (45000000 * (C_net / η)) * Ψ_W := by
            have ha : C_net ≤ C_net / η := by
              rw [le_div_iff₀ hη_pos]; nlinarith only [hCnet_pos, hη_le]
            have hb : C_net / η ≤ (C_net / η) * Ψ_W := by nlinarith only [hCη, hΨ_ge64]
            linarith only [ha, hb]
          have h2 : 1 + 4 / η + 7 * Ψ_W ≤ (15000000 * (C_net / η)) * Ψ_W := by
            have ha : 1 / η ≤ C_net / η :=
              div_le_div_of_nonneg_right (by linarith only [hCnet_ge8192]) hη_pos.le
            have hb : C_net / η ≤ (C_net / η) * Ψ_W := by nlinarith only [hCη, hΨ_ge64]
            have hc : Ψ_W ≤ (C_net / η) * Ψ_W := by nlinarith only [hCη, hΨ_ge64]
            have hd : 4 / η = 4 * (1 / η) := by ring
            linarith only [ha, hb, hc, hd, hΨ_ge64]
          have hrw : (60000000 * C_net / η) * Ψ_W = (60000000 * (C_net / η)) * Ψ_W := by ring
          linarith only [h1, h2, hrw]
  -- Factor 3: `B_id * (1 + log B_id)^{n - 1}`
  have hBid_ge1 : (1 : ℝ) ≤ (B_id : ℝ) := by exact_mod_cast hBid_ge1_nat
  have hBid_near_linear :
      (B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1) ≤
        Real.exp ((C_net / η) * Ψ_W + (1 / 2 + η / 4) * Δ_K) := by
    have h3_exp : (3 : ℝ) ≤ Real.exp 2 := by
      have hh := Real.add_one_le_exp (2 : ℝ); linarith only [hh]
    have hBid_exp : (B_id : ℝ) ≤ Real.exp (2 * (n : ℝ) + (1 / 2) * Δ_K) := by
      calc
        (B_id : ℝ) ≤ (3 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K) := hBid_real_le
        _ ≤ (Real.exp 2) ^ n * Real.exp ((1 / 2) * Δ_K) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h3_exp n) (Real.exp_pos _).le
        _ = Real.exp (2 * (n : ℝ) + (1 / 2) * Δ_K) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hlogBid_le : Real.log (B_id : ℝ) ≤ 2 * (n : ℝ) + (1 / 2) * Δ_K := by
      have h := Real.log_le_log (zero_lt_one.trans_le hBid_ge1) hBid_exp
      rwa [Real.log_exp] at h
    have h1_add_log :
        1 + Real.log (B_id : ℝ) ≤
          Real.exp ((2 + 2 * (n : ℝ) + 4 * (n : ℝ) / η) + (η / (4 * (n : ℝ))) * Δ_K) := by
      have hprod : 1 + Real.log (B_id : ℝ) ≤ (1 + 2 * (n : ℝ)) * (1 + Δ_K) := by
        nlinarith only [hlogBid_le, hn_ge1, hΔ_nn]
      have hα_pos : 0 < η / (4 * (n : ℝ)) := div_pos hη_pos (by positivity)
      have hexp_Δ := one_add_le_exp_linear hα_pos hΔ_nn
      have hdiv_α : 1 / (η / (4 * (n : ℝ))) = 4 * (n : ℝ) / η := by
        field_simp [hη_pos.ne', hn_rpos.ne']
      rw [hdiv_α] at hexp_Δ
      calc
        1 + Real.log (B_id : ℝ) ≤ (1 + 2 * (n : ℝ)) * (1 + Δ_K) := hprod
        _ ≤ Real.exp (1 + 2 * (n : ℝ)) *
              Real.exp (1 + 4 * (n : ℝ) / η + (η / (4 * (n : ℝ))) * Δ_K) :=
            mul_le_mul (self_le_exp _) hexp_Δ (by linarith only [hΔ_nn]) (Real.exp_pos _).le
        _ = Real.exp ((2 + 2 * (n : ℝ) + 4 * (n : ℝ) / η) + (η / (4 * (n : ℝ))) * Δ_K) := by
            rw [← Real.exp_add]; congr 1; ring
    have hpow_log :
        (1 + Real.log (B_id : ℝ)) ^ (n - 1) ≤
          Real.exp ((n : ℝ) * (2 + 2 * (n : ℝ) + 4 * (n : ℝ) / η) + (η / 4) * Δ_K) := by
      have hbase_ge1 : 1 ≤ 1 + Real.log (B_id : ℝ) := by
        linarith [Real.log_nonneg hBid_ge1]
      calc
        (1 + Real.log (B_id : ℝ)) ^ (n - 1)
          ≤ (1 + Real.log (B_id : ℝ)) ^ n := pow_le_pow_right₀ hbase_ge1 (Nat.sub_le n 1)
        _ ≤ (Real.exp ((2 + 2 * (n : ℝ) + 4 * (n : ℝ) / η) + (η / (4 * (n : ℝ))) * Δ_K)) ^ n :=
            pow_le_pow_left₀ (by linarith) h1_add_log n
        _ = Real.exp ((n : ℝ) * (2 + 2 * (n : ℝ) + 4 * (n : ℝ) / η) + (η / 4) * Δ_K) := by
            rw [← Real.exp_nat_mul]; congr 1
            field_simp [hn_rpos.ne']
    calc
      (B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)
        ≤ Real.exp (2 * (n : ℝ) + (1 / 2) * Δ_K) *
            Real.exp ((n : ℝ) * (2 + 2 * (n : ℝ) + 4 * (n : ℝ) / η) + (η / 4) * Δ_K) :=
          mul_le_mul hBid_exp hpow_log (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((2 * (n : ℝ) + (n : ℝ) * (2 + 2 * (n : ℝ) + 4 * (n : ℝ) / η)) +
            (1 / 2 + η / 4) * Δ_K) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((C_net / η) * Ψ_W + (1 / 2 + η / 4) * Δ_K) := by
          apply Real.exp_le_exp.mpr
          have hd : C_net = 4096 * ((n : ℝ) ^ 2 + 1) := rfl
          have hcoef :
              2 * (n : ℝ) + (n : ℝ) * (2 + 2 * (n : ℝ) + 4 * (n : ℝ) / η) ≤ C_net / η := by
            rw [le_div_iff₀ hη_pos]
            have hdiv_mul : (n : ℝ) * (4 * (n : ℝ) / η) * η = 4 * (n : ℝ) ^ 2 := by
              field_simp [hη_pos.ne']
            nlinarith only [hd, hn_ge1, hη_pos, hη_le, hdiv_mul]
          have hc_pos : 0 ≤ C_net / η := by positivity
          nlinarith only [hcoef, hc_pos, hΨ_ge64]
  -- Factor 4: `B_δ ^ n`
  have hSlack_pow : ((linearSlackBins n ε : ℝ) ^ n) ≤ Real.exp ((C_net / η) * Ψ_W) := by
    have hB_le : (linearSlackBins n ε : ℝ) ≤ 128 * (n : ℝ) / η + 2 := by
      dsimp only [linearSlackBins]; push_cast
      have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 128 * (n : ℝ) / η)).le
      linarith
    calc
      ((linearSlackBins n ε : ℝ) ^ n)
        ≤ (Real.exp (128 * (n : ℝ) / η + 2)) ^ n :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hB_le.trans (self_le_exp _)) n
      _ = Real.exp ((n : ℝ) * (128 * (n : ℝ) / η + 2)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((C_net / η) * Ψ_W) := by
          apply Real.exp_le_exp.mpr
          have hd : C_net = 4096 * ((n : ℝ) ^ 2 + 1) := rfl
          have hcoef : (n : ℝ) * (128 * (n : ℝ) / η + 2) ≤ C_net / η := by
            rw [le_div_iff₀ hη_pos]
            have hm : (n : ℝ) * (128 * (n : ℝ) / η) * η = 128 * (n : ℝ) ^ 2 := by
              field_simp [hη_pos.ne']
            nlinarith only [hd, hn_ge1, hη_pos, hη_le, hm]
          have hc_pos : 0 ≤ C_net / η := by positivity
          nlinarith only [hcoef, hc_pos, hΨ_ge64]
  -- Factor 5: `m ^ card_Py`
  have hm_Py : ((m : ℝ) ^ card_Py) ≤ Real.exp (C_net * Ψ_W) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ_ge1)
    have hm_le_logW : (m : ℝ) ≤ Real.log W := by
      have h1 : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
      linarith only [h1, hlogW_ge64]
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hμ_ge1)
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (Real.log W) := Real.log_le_log hm_pos hm_le_logW
    calc
      ((m : ℝ) ^ card_Py) = (Real.exp (Real.log (m : ℝ))) ^ card_Py := by rw [Real.exp_log hm_pos]
      _ = Real.exp ((card_Py : ℝ) * Real.log (m : ℝ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((3 * (n : ℝ) * W / Real.log W) * Real.log (Real.log W)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul hcard_Py hlogm_le hlogm_nn (by positivity)
      _ ≤ Real.exp (C_net * Ψ_W) := by
        apply Real.exp_le_exp.mpr
        have hrw : (3 * (n : ℝ) * W / Real.log W) * Real.log (Real.log W) = 3 * (n : ℝ) * Ψ_W := by
          ring
        rw [hrw]
        have hd : C_net = 4096 * ((n : ℝ) ^ 2 + 1) := rfl
        have h3n : 3 * (n : ℝ) ≤ C_net := by nlinarith only [hd, hn_ge1]
        exact mul_le_mul_of_nonneg_right h3n (by linarith only [hΨ_ge64])
  -- Factor 6: `(544 * L_tot) ^ n`
  have hLtot_pow :
      ((544 * L_tot) ^ n) ≤
        Real.exp (((30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W + (η / 4) * Δ_K) := by
    have hlogB_le : Real.log B_arch ≤ 2 * X_0 := by
      have hlogB_nn : 0 ≤ Real.log B_arch := Real.log_nonneg hB1
      have h1 : Real.log B_arch ≤ (n : ℝ) * Real.log B_arch := by nlinarith only [hn_ge1, hlogB_nn]
      have hGn_nn : 0 ≤ G_net := by dsimp only [G_net]; positivity
      have hGn_def : G_net = C_net * (W / Real.log W) + (η / 4) * Δ_K := rfl
      have hX0_def : X_0 = 4 * (n : ℝ) * W + 4 * Δ_K := rfl
      linarith only [h1, hGn_nn, hn_logB, hG_le_2X0, hGn_def, hX0_def]
    have h544_prod : 544 * L_tot ≤ (7000 * ((n : ℝ) + 1) * C_net) * W * (1 + Δ_K) := by
      dsimp only [L_tot, L_rel, X_0] at hlogB_le ⊢
      have hm1 := mul_le_mul_of_nonneg_left hlogB_le (by linarith only [hn_ge1] : 0 ≤ (n : ℝ) + 1)
      set K_n : ℝ := ((n : ℝ) + 1) * C_net
      have hKn_ge : 8192 * ((n : ℝ) + 1) ≤ K_n := by dsimp only [K_n]; nlinarith only [hn_ge1, hCnet_ge8192]
      have hKn_nn : 0 ≤ K_n := by linarith only [hn_ge1, hKn_ge]
      have hKnW_nn : 0 ≤ K_n * W := mul_nonneg hKn_nn hW_pos.le
      have hKnΔ_nn : 0 ≤ K_n * Δ_K := mul_nonneg hKn_nn hΔ_nn
      have ha : ((n : ℝ) + 1) * Real.log B_arch ≤ 8 * (K_n * W) + 8 * (K_n * Δ_K) := by
        dsimp only [K_n]
        have hnc : ((n : ℝ) + 1) * (8 * (n : ℝ) * W + 8 * Δ_K) ≤
            8 * ((((n : ℝ) + 1) * C_net) * W) + 8 * ((((n : ℝ) + 1) * C_net) * Δ_K) := by
          have hmW := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hn_le_Cnet hW_pos.le)
            (by linarith only [hn_ge1] : 0 ≤ 8 * ((n : ℝ) + 1))
          have hmΔ := mul_le_mul_of_nonneg_left
            (by linarith only [hCnet_ge8192] : (1 : ℝ) ≤ C_net)
            (by positivity : 0 ≤ 8 * ((n : ℝ) + 1) * Δ_K)
          linarith only [hmW, hmΔ]
        linarith only [hm1, hnc]
      have hb : 1 + W + 2 * (n : ℝ) + (1 / 2) * Δ_K ≤ 4 * (K_n * W) + 4 * (K_n * Δ_K) := by
        nlinarith only [hn_ge1, hW1, hΔ_nn, hKn_ge]
      have hc : 544 * (((n : ℝ) + 1) * Real.log B_arch + (1 + W + 2 * (n : ℝ) + (1 / 2) * Δ_K)) ≤
          7000 * (K_n * W) + 7000 * (K_n * Δ_K) := by
        linarith only [ha, hb, hKnW_nn, hKnΔ_nn]
      have hd' : 7000 * (K_n * W) + 7000 * (K_n * Δ_K) ≤ (7000 * K_n * W) * (1 + Δ_K) := by
        have hWΔ : K_n * Δ_K ≤ (K_n * W) * Δ_K := by
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hW1 hKn_nn) hΔ_nn
          simpa [mul_one] using hm
        linarith only [hWΔ]
      have hrwK : (7000 * K_n * W) * (1 + Δ_K) = (7000 * ((n : ℝ) + 1) * C_net) * W * (1 + Δ_K) := by
        dsimp only [K_n]; ring
      exact (hc.trans hd').trans_eq hrwK
    have hα_pos : 0 < η / (4 * (n : ℝ)) := div_pos hη_pos (by positivity)
    have hexp_Δ := one_add_le_exp_linear hα_pos hΔ_nn
    have hdiv_α : 1 / (η / (4 * (n : ℝ))) = 4 * (n : ℝ) / η := by
      field_simp [hη_pos.ne', hn_rpos.ne']
    rw [hdiv_α] at hexp_Δ
    have h544_exp :
        544 * L_tot ≤
          Real.exp ((7000 * ((n : ℝ) + 1) * C_net + Ψ_W + 1 + 4 * (n : ℝ) / η) +
            (η / (4 * (n : ℝ))) * Δ_K) := by
      calc
        544 * L_tot ≤ ((7000 * ((n : ℝ) + 1) * C_net) * W) * (1 + Δ_K) := h544_prod
        _ ≤ (Real.exp (7000 * ((n : ℝ) + 1) * C_net) * Real.exp Ψ_W) *
              Real.exp (1 + 4 * (n : ℝ) / η + (η / (4 * (n : ℝ))) * Δ_K) :=
            mul_le_mul
              (mul_le_mul (self_le_exp _) hW_le_expΨ hW_pos.le (Real.exp_pos _).le)
              hexp_Δ (by linarith only [hΔ_nn]) (by positivity)
        _ = Real.exp ((7000 * ((n : ℝ) + 1) * C_net + Ψ_W + 1 + 4 * (n : ℝ) / η) +
              (η / (4 * (n : ℝ))) * Δ_K) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hLtot_nn : 0 ≤ 544 * L_tot := by
      dsimp only [L_tot, L_rel]
      have hlogB_nn : 0 ≤ Real.log B_arch := Real.log_nonneg hB1
      positivity
    calc
      ((544 * L_tot) ^ n)
        ≤ (Real.exp ((7000 * ((n : ℝ) + 1) * C_net + Ψ_W + 1 + 4 * (n : ℝ) / η) +
            (η / (4 * (n : ℝ))) * Δ_K)) ^ n :=
          pow_le_pow_left₀ hLtot_nn h544_exp n
      _ = Real.exp ((n : ℝ) * (7000 * ((n : ℝ) + 1) * C_net + Ψ_W + 1 + 4 * (n : ℝ) / η) +
            (η / 4) * Δ_K) := by
          rw [← Real.exp_nat_mul]; congr 1
          field_simp [hn_rpos.ne']
      _ ≤ Real.exp (((30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W + (η / 4) * Δ_K) := by
          apply Real.exp_le_exp.mpr
          have hcoef :
              (n : ℝ) * (7000 * ((n : ℝ) + 1) * C_net + Ψ_W + 1 + 4 * (n : ℝ) / η) ≤
                ((30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W := by
            have h2n : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) ^ 2 + 1) := by nlinarith only [hn_ge1]
            have hm1 : (n : ℝ) * (7000 * ((n : ℝ) + 1) * C_net) ≤
                14000 * ((n : ℝ) ^ 2 + 1) * C_net := by
              have hm := mul_le_mul_of_nonneg_right h2n (by positivity : 0 ≤ 7000 * C_net)
              linarith only [hm]
            have h1 : 14000 * ((n : ℝ) ^ 2 + 1) * C_net ≤
                ((14000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W := by
              have ha : (1 : ℝ) ≤ (1 / η) * Ψ_W := by nlinarith only [h1_div_η_ge16, hΨ_ge64]
              have hm := mul_le_mul_of_nonneg_left ha
                (by positivity : 0 ≤ 14000 * ((n : ℝ) ^ 2 + 1) * C_net)
              have hrw : (14000 * ((n : ℝ) ^ 2 + 1) * C_net) * ((1 / η) * Ψ_W) =
                  ((14000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W := by ring
              linarith only [hm, hrw]
            have h2 : (n : ℝ) * (Ψ_W + 1 + 4 * (n : ℝ) / η) ≤
                ((16000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hη_pos]
              have hm_div : (n : ℝ) * (Ψ_W + 1 + 4 * (n : ℝ) / η) * η =
                  (n : ℝ) * η * Ψ_W + (n : ℝ) * η + 4 * (n : ℝ) ^ 2 := by
                field_simp [hη_pos.ne']
              rw [hm_div]
              have ha : (n : ℝ) * η * Ψ_W + (n : ℝ) * η + 4 * (n : ℝ) ^ 2 ≤
                  6 * ((n : ℝ) ^ 2 + 1) * Ψ_W := by
                have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by nlinarith only [hn_ge1]
                have hηΨ : (n : ℝ) * η * Ψ_W ≤ ((n : ℝ) ^ 2 + 1) * Ψ_W := by
                  have hc : (n : ℝ) * η ≤ (n : ℝ) ^ 2 + 1 := by nlinarith only [hn_ge1, hη_le, hn_sq]
                  exact mul_le_mul_of_nonneg_right hc (by linarith only [hΨ_ge64])
                have hrem : (n : ℝ) * η + 4 * (n : ℝ) ^ 2 ≤ 5 * ((n : ℝ) ^ 2 + 1) * Ψ_W := by
                  have hc : (n : ℝ) * η + 4 * (n : ℝ) ^ 2 ≤ 5 * ((n : ℝ) ^ 2 + 1) := by
                    nlinarith only [hn_ge1, hη_le]
                  have hd : 5 * ((n : ℝ) ^ 2 + 1) ≤ 5 * ((n : ℝ) ^ 2 + 1) * Ψ_W := by
                    have hnn : 0 ≤ 5 * ((n : ℝ) ^ 2 + 1) := by positivity
                    nlinarith only [hnn, hΨ_ge64]
                  exact hc.trans hd
                linarith only [hηΨ, hrem]
              have hb : 6 * ((n : ℝ) ^ 2 + 1) * Ψ_W ≤
                  16000 * ((n : ℝ) ^ 2 + 1) * C_net * Ψ_W := by
                have hc : 6 ≤ 16000 * C_net := by linarith only [hCnet_ge8192]
                have hm := mul_le_mul_of_nonneg_right hc
                  (by positivity : 0 ≤ ((n : ℝ) ^ 2 + 1) * Ψ_W)
                linarith only [hm]
              exact ha.trans hb
            have hsplit_lhs :
                (n : ℝ) * (7000 * ((n : ℝ) + 1) * C_net + Ψ_W + 1 + 4 * (n : ℝ) / η) =
                  (n : ℝ) * (7000 * ((n : ℝ) + 1) * C_net) +
                    (n : ℝ) * (Ψ_W + 1 + 4 * (n : ℝ) / η) := by ring
            have hsplit_rhs :
                ((30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W =
                  ((14000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W +
                    ((16000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W := by ring
            linarith only [hsplit_lhs, hsplit_rhs, hm1, h1, h2]
          linarith only [hcoef]
  -- Factor 7: `exp G_tot / M_shell`
  have hexp_M :
      Real.exp G_tot / (M_shell : ℝ) ≤
        Real.exp ((2 * C_net) * Ψ_W + (1 / 2 + η / 4) * Δ_K) := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      have hh := Real.add_one_lt_exp (one_ne_zero); linarith only [hh]
    have h4_2n : 4 * (2 : ℝ) ^ n ≤ Real.exp (2 + (n : ℝ)) := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2_le_e 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h2n : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
        calc
          (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2_le_e n
          _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      calc
        4 * (2 : ℝ) ^ n ≤ Real.exp 2 * Real.exp (n : ℝ) :=
          mul_le_mul h4 h2n (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 + (n : ℝ)) := (Real.exp_add _ _).symm
    have hCW : C_net * (W / Real.log W) ≤ C_net * Ψ_W :=
      mul_le_mul_of_nonneg_left hdiv_le_Ψ hCnet_pos.le
    calc
      Real.exp G_tot / (M_shell : ℝ)
        ≤ 4 * (2 : ℝ) ^ n *
            Real.exp ((1 / 2) * Δ_K + (C_net * (W / Real.log W) + (η / 4) * Δ_K)) := hexpG_div_M
      _ ≤ Real.exp (2 + (n : ℝ)) *
            Real.exp ((1 / 2) * Δ_K + (C_net * Ψ_W + (η / 4) * Δ_K)) :=
          mul_le_mul h4_2n (Real.exp_le_exp.mpr (by linarith only [hCW]))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((2 + (n : ℝ) + C_net * Ψ_W) + (1 / 2 + η / 4) * Δ_K) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((2 * C_net) * Ψ_W + (1 / 2 + η / 4) * Δ_K) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [hn_le_Cnet, hCnet_ge8192, hΨ_ge64]
  -- Combine Factors 1–7 into `(1 / η) * (4 * Arc) * P_buck ≤ (d : ℝ) ^ (1 - η)`
  have hLtot_pos : 0 < L_tot := by
    dsimp only [L_tot, L_rel]
    have hlogB_nn : 0 ≤ Real.log B_arch := Real.log_nonneg hB1
    linarith only [hn_rpos, hlogB_nn, hW_pos, hΔ_nn, mul_nonneg (by linarith only [hn_rpos] : (0 : ℝ) ≤ (n : ℝ) + 1) hlogB_nn]
  have hPbuck_pos : 0 < P_buck := by
    dsimp only [P_buck]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ_ge1)
    have hlogBid_nn : 0 ≤ Real.log (B_id : ℝ) := Real.log_nonneg hBid_ge1
    have hBδ_pos : (0 : ℝ) < (linearSlackBins n ε : ℝ) := by
      dsimp only [linearSlackBins]; positivity
    have hdivM_pos : 0 < Real.exp G_tot / (M_shell : ℝ) := div_pos (Real.exp_pos _) hM_rpos
    positivity
  have hPbuck_le :
      P_buck ≤
        Real.exp (((35000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W + (1 + 3 * η / 4) * Δ_K) := by
    have h34 :
        ((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) * ((linearSlackBins n ε : ℝ) ^ n) ≤
          Real.exp ((2 * C_net / η) * Ψ_W + (1 / 2 + η / 4) * Δ_K) := by
      calc
        ((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) * ((linearSlackBins n ε : ℝ) ^ n)
          ≤ Real.exp ((C_net / η) * Ψ_W + (1 / 2 + η / 4) * Δ_K) *
              Real.exp ((C_net / η) * Ψ_W) :=
            mul_le_mul hBid_near_linear hSlack_pow
              (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
        _ = Real.exp ((2 * C_net / η) * Ψ_W + (1 / 2 + η / 4) * Δ_K) := by
            rw [← Real.exp_add]; congr 1; ring
    have h345 :
        ((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
            ((linearSlackBins n ε : ℝ) ^ n) * ((m : ℝ) ^ card_Py) ≤
          Real.exp ((2 * C_net / η + C_net) * Ψ_W + (1 / 2 + η / 4) * Δ_K) := by
      calc
        ((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
            ((linearSlackBins n ε : ℝ) ^ n) * ((m : ℝ) ^ card_Py)
          ≤ Real.exp ((2 * C_net / η) * Ψ_W + (1 / 2 + η / 4) * Δ_K) *
              Real.exp (C_net * Ψ_W) :=
            mul_le_mul h34 hm_Py (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
        _ = Real.exp ((2 * C_net / η + C_net) * Ψ_W + (1 / 2 + η / 4) * Δ_K) := by
            rw [← Real.exp_add]; congr 1; ring
    have h3456 :
        ((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
            ((linearSlackBins n ε : ℝ) ^ n) * ((m : ℝ) ^ card_Py) * ((544 * L_tot) ^ n) ≤
          Real.exp ((2 * C_net / η + C_net + (30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W +
            (1 / 2 + η / 2) * Δ_K) := by
      calc
        ((B_id : ℝ) * (1 + Real.log (B_id : ℝ)) ^ (n - 1)) *
            ((linearSlackBins n ε : ℝ) ^ n) * ((m : ℝ) ^ card_Py) * ((544 * L_tot) ^ n)
          ≤ Real.exp ((2 * C_net / η + C_net) * Ψ_W + (1 / 2 + η / 4) * Δ_K) *
              Real.exp (((30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W + (η / 4) * Δ_K) :=
            mul_le_mul h345 hLtot_pow
              (pow_nonneg (mul_nonneg (by norm_num) hLtot_pos.le) _) (Real.exp_pos _).le
        _ = Real.exp ((2 * C_net / η + C_net + (30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W +
              (1 / 2 + η / 2) * Δ_K) := by
            rw [← Real.exp_add]; congr 1; ring
    calc
      P_buck
        ≤ Real.exp ((2 * C_net / η + C_net + (30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W +
            (1 / 2 + η / 2) * Δ_K) *
            Real.exp ((2 * C_net) * Ψ_W + (1 / 2 + η / 4) * Δ_K) :=
          mul_le_mul h3456 hexp_M
            (div_nonneg (Real.exp_pos _).le hM_rpos.le) (Real.exp_pos _).le
      _ = Real.exp ((2 * C_net / η + 3 * C_net + (30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W +
            (1 + 3 * η / 4) * Δ_K) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (((35000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W + (1 + 3 * η / 4) * Δ_K) := by
          apply Real.exp_le_exp.mpr
          have hcoef :
              2 * C_net / η + 3 * C_net + (30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η ≤
                (35000 * ((n : ℝ) ^ 2 + 1) * C_net) / η := by
            rw [le_div_iff₀ hη_pos]
            have h1 : (2 * C_net / η) * η = 2 * C_net := div_mul_cancel₀ _ hη_pos.ne'
            have h2 : ((30000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * η =
                30000 * ((n : ℝ) ^ 2 + 1) * C_net := div_mul_cancel₀ _ hη_pos.ne'
            have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by nlinarith only [hn_ge1]
            nlinarith only [h1, h2, hsq, hCnet_pos, hη_pos, hη_le]
          have hm := mul_le_mul_of_nonneg_right hcoef (by linarith only [hΨ_ge64] : 0 ≤ Ψ_W)
          linarith only [hm]
  have hprod_rpow :
      (1 / η) * ((4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) * P_buck) ≤
        (d : ℝ) ^ (1 - η) := by
    have h12 :
        (1 / η) * (4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) ≤
          Real.exp ((1 / η + 60000000 * C_net / η) * Ψ_W + (η / 4) * Δ_K) := by
      calc
        (1 / η) * (4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ))))
          ≤ Real.exp ((1 / η) * Ψ_W) *
              Real.exp ((60000000 * C_net / η) * Ψ_W + (η / 4) * Δ_K) :=
            mul_le_mul hinv_η_exp hArc_pre (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((1 / η + 60000000 * C_net / η) * Ψ_W + (η / 4) * Δ_K) := by
            rw [← Real.exp_add]; congr 1; ring
    have hall :
        (1 / η) * ((4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) * P_buck) ≤
          Real.exp ((1 - η) * (C_star * Ψ_W + (1 + 4 * η) * Δ_K)) := by
      rw [← mul_assoc]
      calc
        ((1 / η) * (4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ))))) * P_buck
          ≤ Real.exp ((1 / η + 60000000 * C_net / η) * Ψ_W + (η / 4) * Δ_K) *
              Real.exp (((35000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W + (1 + 3 * η / 4) * Δ_K) :=
            mul_le_mul h12 hPbuck_le hPbuck_pos.le (Real.exp_pos _).le
        _ = Real.exp (((1 + 60000000 * C_net + 35000 * ((n : ℝ) ^ 2 + 1) * C_net) / η) * Ψ_W +
              (1 + η) * Δ_K) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((1 - η) * (C_star * Ψ_W + (1 + 4 * η) * Δ_K)) := by
            apply Real.exp_le_exp.mpr
            have hc1 :
                (1 + 60000000 * C_net + 35000 * ((n : ℝ) ^ 2 + 1) * C_net) / η ≤
                  (1 - η) * C_star := by
              have hd : C_star = 200000000 * ((n : ℝ) ^ 2 + 1) * C_net / η := rfl
              rw [hd, mul_div_assoc', div_le_div_iff_of_pos_right hη_pos]
              have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by nlinarith only [hn_ge1]
              have h1mη : (1 / 2 : ℝ) ≤ 1 - η := by linarith only [hη_le]
              have hm := mul_le_mul_of_nonneg_right h1mη
                (by positivity : 0 ≤ 200000000 * ((n : ℝ) ^ 2 + 1) * C_net)
              nlinarith only [hsq1, hCnet_ge8192, hm]
            have hc2 : (1 + η) * Δ_K ≤ (1 - η) * (1 + 4 * η) * Δ_K := by
              have hpoly : 1 + η ≤ (1 - η) * (1 + 4 * η) := by nlinarith only [hη_pos, hη_le]
              exact mul_le_mul_of_nonneg_right hpoly hΔ_nn
            have hm1 := mul_le_mul_of_nonneg_right hc1 (by linarith only [hΨ_ge64] : 0 ≤ Ψ_W)
            linarith only [hm1, hc2]
    have hrpow_exp :
        Real.exp ((1 - η) * (C_star * Ψ_W + (1 + 4 * η) * Δ_K)) =
          (Real.exp (C_star * Ψ_W + (1 + 4 * η) * Δ_K)) ^ (1 - η) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hrpow_exp] at hall
    exact hall.trans (Real.rpow_le_rpow (Real.exp_pos _).le hd_ge_exp (by linarith only [hη_le]))
  -- Multiply by `log d ≤ (1 / η) * d ^ η` and use `d ^ (1 - η) * d ^ η = d`
  have hlog_d_le : Real.log (d : ℝ) ≤ (1 / η) * (d : ℝ) ^ η :=
    log_le_inv_mul_rpow hη_pos (Nat.one_le_cast.mpr hd_ge1)
  have hmul_log :
      (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) * Real.log (d : ℝ)) * (4 * P_buck) ≤
        (card_Jset : ℝ) * (4 * P_buck) := by
    have h1 :
        ((4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) * P_buck) * Real.log (d : ℝ) ≤
          ((4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) * P_buck) *
            ((1 / η) * (d : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hlog_d_le (by positivity)
    have h2 :
        ((4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) * P_buck) *
            ((1 / η) * (d : ℝ) ^ η) ≤
          (d : ℝ) ^ (1 - η) * (d : ℝ) ^ η := by
      have hrw :
          ((4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) * P_buck) *
              ((1 / η) * (d : ℝ) ^ η) =
            ((1 / η) * ((4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) * P_buck)) *
              (d : ℝ) ^ η := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right hprod_rpow (Real.rpow_nonneg hd_pos.le η)
    have hd_rpow : (d : ℝ) ^ (1 - η) * (d : ℝ) ^ η = (d : ℝ) := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    have h3 : (d : ℝ) ≤ (card_Jset : ℝ) * (4 * P_buck) := by linarith only [hJset_div]
    linarith only [h1, h2, hd_rpow, h3]
  exact le_of_mul_le_mul_right hmul_log (by positivity)

set_option maxHeartbeats 800000 in
/-- Core large-`W` contradiction theorem establishing the `|discr K|^{1 + ε}` exponent on
`Height.logHeight₁ x = [K : ℚ] * absoluteLogHeight x`. -/
theorem logHeight₁_le_linear_discriminant_at_large_W {K : Type*} [Field K] [NumberField K]
    {ε : ℝ} (hε : 0 < ε)
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let n : ℕ := Module.finrank ℚ K
    let W : ℝ := max (logarithmicRadical x) (linearRadFloor n ε)
    Height.logHeight₁ x ≤
      |(NumberField.discr K : ℝ)| ^ (1 + ε) *
        Real.exp (linearExpC n ε * (W * Real.log (Real.log W) / Real.log W)) := by
  intro n W
  by_contra h_gt
  push Not at h_gt
  have hn_pos : 1 ≤ n := finrank_rat_pos K
  obtain ⟨hη_pos, hη_le, h16η_le⟩ := linearEta_bounds hε
  obtain ⟨hn_ge1, hCnet_ge8192, _, hn_le_Cnet, _⟩ := uniformNetC_bounds hn_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
  have hW_rad : logarithmicRadical x ≤ W := le_max_left _ _
  have hW_floor : linearRadFloor n ε ≤ W := le_max_right _ _
  obtain ⟨hW_pos, hW_ge16, hW1, _, _, hlogW_ge64, _, _, _, hΨ_ge64, hW_le_expΨ⟩ :=
    linear_large_W_bounds hn_pos hε hW_floor
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| := zero_lt_one.trans_le hdiscr_ge1
  set Δ_K : ℝ := Real.log |(NumberField.discr K : ℝ)|
  have hΔ_nn : 0 ≤ Δ_K := Real.log_nonneg hdiscr_ge1
  set η : ℝ := linearEta ε
  set C_net : ℝ := uniformNetC n
  set C_star : ℝ := linearStarC n ε
  set Ψ_W : ℝ := W * Real.log (Real.log W) / Real.log W
  set H_x : ℝ := Height.logHeight₁ x
  set y : K := abcInvolution x
  set H_y : ℝ := Height.logHeight₁ y
  set X_0 : ℝ := 4 * (n : ℝ) * W + 4 * Δ_K
  have hCnet_pos : 0 < C_net := by linarith
  have hCstar_pos : 0 < C_star := by
    dsimp only [C_star, linearStarC]; positivity
  have hX0_ge : 4 * (n : ℝ) * W ≤ X_0 := by dsimp only [X_0]; linarith
  have hX0_pos : 0 < X_0 := by nlinarith
  have h1_div_η_ge16 : 16 ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith only [hη_le]
  -- 1. Dyadic scale `d = ⌊H_x / X_0⌋₊`
  have h20000X0_exp :
      20000 * X_0 ≤ Real.exp ((100000 * C_net / η) * Ψ_W + η * Δ_K) := by
    have hprod : 20000 * X_0 ≤ (80000 * C_net * W) * (1 + Δ_K) := by
      dsimp only [X_0]
      have hnW : (n : ℝ) * W ≤ C_net * W := mul_le_mul_of_nonneg_right hn_le_Cnet hW_pos.le
      have hCW1 : (1 : ℝ) ≤ C_net * W := by nlinarith only [hCnet_ge8192, hW1]
      have hΔ_CW : Δ_K ≤ (C_net * W) * Δ_K := by
        simpa using mul_le_mul_of_nonneg_right hCW1 hΔ_nn
      linarith only [hnW, hΔ_CW]
    have hexp_Δ := one_add_le_exp_linear hη_pos hΔ_nn
    calc
      20000 * X_0 ≤ (80000 * C_net * W) * (1 + Δ_K) := hprod
      _ ≤ (Real.exp (80000 * C_net) * Real.exp Ψ_W) * Real.exp (1 + 1 / η + η * Δ_K) :=
          mul_le_mul
            (mul_le_mul (self_le_exp _) hW_le_expΨ hW_pos.le (Real.exp_pos _).le)
            hexp_Δ (by linarith only [hΔ_nn]) (by positivity)
      _ = Real.exp ((80000 * C_net + Ψ_W + 1 + 1 / η) + η * Δ_K) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((100000 * C_net / η) * Ψ_W + η * Δ_K) := by
          apply Real.exp_le_exp.mpr
          have hCη : 8192 ≤ C_net / η := by
            rw [le_div_iff₀ hη_pos]; nlinarith only [hCnet_ge8192, hη_le]
          have h1 : 80000 * C_net ≤ (80000 * (C_net / η)) * Ψ_W := by
            have ha : C_net ≤ C_net / η := by
              rw [le_div_iff₀ hη_pos]; nlinarith only [hCnet_pos, hη_le]
            have hb : C_net / η ≤ (C_net / η) * Ψ_W := by nlinarith only [hCη, hΨ_ge64]
            linarith only [ha, hb]
          have h2 : Ψ_W + 1 + 1 / η ≤ (20000 * (C_net / η)) * Ψ_W := by
            have ha : 1 / η ≤ C_net / η :=
              div_le_div_of_nonneg_right (by linarith only [hCnet_ge8192]) hη_pos.le
            nlinarith only [ha, h1_div_η_ge16, hCη, hΨ_ge64]
          have hrw : (100000 * C_net / η) * Ψ_W = (100000 * (C_net / η)) * Ψ_W := by ring
          linarith only [h1, h2, hrw]
  have hHx_split :
      Real.exp (C_star * Ψ_W + (1 + 4 * η) * Δ_K) * (20000 * X_0) < H_x := by
    have h1 :
        Real.exp (C_star * Ψ_W + (1 + 4 * η) * Δ_K) * (20000 * X_0) ≤
          |(NumberField.discr K : ℝ)| ^ (1 + ε) * Real.exp (linearExpC n ε * Ψ_W) := by
      have hrpow_eq :
          |(NumberField.discr K : ℝ)| ^ (1 + ε) = Real.exp ((1 + ε) * Δ_K) := by
        dsimp only [Δ_K]
        rw [Real.rpow_def_of_pos hdiscr_pos, mul_comm]
      rw [hrpow_eq, ← Real.exp_add]
      calc
        Real.exp (C_star * Ψ_W + (1 + 4 * η) * Δ_K) * (20000 * X_0)
          ≤ Real.exp (C_star * Ψ_W + (1 + 4 * η) * Δ_K) *
              Real.exp ((100000 * C_net / η) * Ψ_W + η * Δ_K) :=
            mul_le_mul_of_nonneg_left h20000X0_exp (Real.exp_pos _).le
        _ = Real.exp (linearExpC n ε * Ψ_W + (1 + 5 * η) * Δ_K) := by
            rw [← Real.exp_add]; congr 1
            have hd : linearExpC n ε = C_star + 100000 * C_net / η := rfl
            rw [hd]; ring
        _ ≤ Real.exp ((1 + ε) * Δ_K + linearExpC n ε * Ψ_W) := by
            apply Real.exp_le_exp.mpr
            have h5η_le : 5 * η ≤ ε := by linarith only [hη_pos, h16η_le]
            nlinarith only [h5η_le, hΔ_nn]
    exact h1.trans_lt h_gt
  have hHx_ge_20000X0 : 20000 * X_0 ≤ H_x := by
    have hΨ_nn : 0 ≤ Ψ_W := by linarith only [hΨ_ge64]
    have h1 : (1 : ℝ) ≤ Real.exp (C_star * Ψ_W + (1 + 4 * η) * Δ_K) :=
      Real.one_le_exp (add_nonneg (mul_nonneg hCstar_pos.le hΨ_nn)
        (mul_nonneg (by linarith only [hη_pos]) hΔ_nn))
    nlinarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hHy_ge_half : H_x / 2 ≤ H_y := by
    have h := logHeight₁_le_abcInvolution_add hx0 hx1
    change H_x ≤ H_y + (n : ℝ) * Real.log 2 at h
    nlinarith [hX0_ge, hW_ge16, hn_ge1, hlog2_le1, hHx_ge_20000X0, h]
  have hHy_le_two : H_y ≤ 2 * H_x := by
    have h := logHeight₁_abcInvolution_le hx0
    change H_y ≤ H_x + (n : ℝ) * Real.log 2 at h
    have hnn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg hn_rpos.le (Real.log_nonneg (by norm_num))
    nlinarith [hX0_ge, hW_ge16, hn_ge1, hlog2_le1, hHx_ge_20000X0, h, hnn]
  have hHy1 : 1 ≤ H_y := by nlinarith [hX0_ge, hW_ge16, hn_ge1, hHx_ge_20000X0, hHy_ge_half]
  have hy0 : y ≠ 0 := abcInvolution_ne_zero hx0 hx1
  have hy1 : y ≠ 1 := abcInvolution_ne_one hx1
  let d : ℕ := Nat.floor (H_x / X_0)
  have hd_ge20000 : 20000 ≤ d := Nat.le_floor ((le_div_iff₀ hX0_pos).mpr hHx_ge_20000X0)
  have hd_ge16384 : 16384 ≤ d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hd_le_ratio : (d : ℝ) ≤ H_x / X_0 :=
    Nat.floor_le (div_nonneg (by nlinarith only [hHx_ge_20000X0, hX0_pos]) hX0_pos.le)
  have hratio_le_2d : (H_x / X_0) / 2 ≤ (d : ℝ) := by
    have hlt : H_x / X_0 < (d : ℝ) + 1 := Nat.lt_floor_add_one (H_x / X_0)
    have hrat_ge : (20000 : ℝ) ≤ H_x / X_0 := (le_div_iff₀ hX0_pos).mpr hHx_ge_20000X0
    linarith
  have hHxd_lo : X_0 ≤ H_x / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos, mul_comm]; exact (le_div_iff₀ hX0_pos).mp hd_le_ratio
  have hHxd_hi : H_x / (d : ℝ) ≤ 2 * X_0 := by
    rw [div_le_iff₀ hd_pos]
    have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hratio_le_2d
    have h2 := (div_le_iff₀ hX0_pos).mp h1
    linarith
  have hd_ge_exp : Real.exp (C_star * Ψ_W + (1 + 4 * η) * Δ_K) ≤ (d : ℝ) := by
    have hprod : Real.exp (C_star * Ψ_W + (1 + 4 * η) * Δ_K) * (2 * X_0) ≤ H_x :=
      (mul_le_mul_of_nonneg_left (by linarith [hX0_pos] : 2 * X_0 ≤ 20000 * X_0)
        (Real.exp_pos _).le).trans hHx_split.le
    have hdiv : Real.exp (C_star * Ψ_W + (1 + 4 * η) * Δ_K) ≤ (H_x / X_0) / 2 := by
      rw [div_div, le_div_iff₀ (mul_pos hX0_pos two_pos), mul_comm X_0 2]; exact hprod
    exact hdiv.trans hratio_le_2d
  -- 2. Fractional-power Minkowski lattice approximation on `y`
  obtain ⟨P_y, ord_y, A, f, p_err, Γ, 𝔟, δ_arch,
      hA_pos, hvx_not_mem, hvy_not, hvy_in, hcard_Py, hsum_Py, htot_var, hA_lower, hA_upper,
      hfp_spec, hΓ_ne, h𝔟_norm, hδ_spec, hratio_spec⟩ :=
    exists_fractional_power_lattice_approx hx0 hx1 hHy1 hW_ge16 hW_rad
  have h4W_le_X0 : 4 * W ≤ X_0 := by dsimp only [X_0]; nlinarith only [hn_ge1, hW_pos, hΔ_nn]
  have hX0_ge1 : 1 ≤ X_0 := by linarith only [h4W_le_X0, hW_ge16]
  have hA_ge_2d : 2 * (d : ℝ) ≤ (A : ℝ) := by
    have h1 : (d : ℝ) * X_0 ≤ H_x := (le_div_iff₀ hX0_pos).mp hd_le_ratio
    have h2 : 4 * (d : ℝ) * W ≤ (d : ℝ) * X_0 := by
      calc
        4 * (d : ℝ) * W = (d : ℝ) * (4 * W) := by ring
        _ ≤ (d : ℝ) * X_0 := mul_le_mul_of_nonneg_left h4W_le_X0 hd_pos.le
    have h3 : 4 * (d : ℝ) * W ≤ 2 * ((A : ℝ) * W) := by linarith only [h1, h2, hHy_ge_half, hA_lower]
    have h4 : (2 * (d : ℝ)) * (2 * W) ≤ (A : ℝ) * (2 * W) := by linarith only [h3]
    exact le_of_mul_le_mul_right h4 (mul_pos two_pos hW_pos)
  have hJ_ge1 : 1 ≤ A / 4 := by
    have h40000 : (40000 : ℝ) ≤ (A : ℝ) := by
      have hd2 : (20000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge20000
      linarith only [hd2, hA_ge_2d]
    have hA_nat : 40000 ≤ A := by exact_mod_cast h40000
    omega
  have hJ_ge_d4 : (d : ℝ) / 4 ≤ ((A / 4 : ℕ) : ℝ) := by
    have h4J : (A : ℝ) - 4 ≤ 4 * ((A / 4 : ℕ) : ℝ) := by
      have hnat : A ≤ 4 * (A / 4) + 4 := by
        have h1 := Nat.div_add_mod A 4; have h2 := Nat.mod_lt A (by decide : 0 < 4); omega
      have hr : (A : ℝ) ≤ 4 * ((A / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast hnat
      linarith only [hr]
    have hd20000 : (20000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge20000
    linarith only [hA_ge_2d, h4J, hd20000]
  have hAd_le : 1 + (A : ℝ) / (d : ℝ) ≤ 21 * X_0 := by
    have hA_d : (A : ℝ) / (d : ℝ) ≤ 20 * X_0 := by
      rw [div_le_iff₀ hd_pos]
      have hHx_le : H_x ≤ 2 * X_0 * (d : ℝ) := (div_le_iff₀ hd_pos).mp hHxd_hi
      linarith only [hHx_le, hA_upper, hHy_le_two]
    linarith only [hA_d, hX0_ge1]
  -- 3. Exponent-1 proximity extraction at scale `d`
  obtain ⟨S_fin, e_fin, g_arch, hS_vx, _, hδ_bounds, hδ_log_eq,
      hv_prox_y, hg_nn, hw_active_y, hG_lo, hG_hi⟩ :=
    extract_exponent_one_proximity_data hx0 hx1 hW_rad hd_ge1
  have hdisj : Disjoint S_fin P_y :=
    Finset.disjoint_left.mpr fun v hvS => hvx_not_mem v (hS_vx v hvS)
  let δ_fin : FinitePlace K → ℝ :=
    fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
  let G_tot : ℝ :=
    (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w
  have hG_le_2X0 : G_tot ≤ 2 * X_0 := hG_hi.trans hHxd_hi
  have hG_lo' : X_0 - (n : ℝ) * W - (n : ℝ) * Real.log 8 ≤ G_tot := by linarith only [hHxd_lo, hG_lo]
  -- 4. Continuous Blichfeldt shell radius `B_arch` and multiplicity `M_shell`
  obtain ⟨B_arch, M_shell, hB1, hn_logB, hG_gt_shell, hM_pos, hvol_shell,
      hexpG_div_M, hsqrt_discr_exp⟩ :=
    linear_blichfeldt_shell_bounds hn_pos hε hW_floor hdiscr_ge1 rfl hG_lo'
  -- 5. Near-linear ideal-bucket & slack-bucketed simultaneous pigeonhole
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge2 : 2 ≤ m := by omega
  have hμ_ge1 : 1 ≤ m := by omega
  let L_rel : ℝ := 1 + W + 2 * (n : ℝ) + (1 / 2) * Δ_K
  have hL_one : 1 ≤ L_rel := by dsimp only [L_rel]; nlinarith only [hW_ge16, hn_ge1, hΔ_nn]
  have hL_log :
      ∀ j₁ ∈ Finset.Icc 1 (A / 4), ∀ j₂ ∈ Finset.Icc 1 (A / 4), 𝔟 j₁ = 𝔟 j₂ →
        ∀ w : InfinitePlace K, 0 < g_arch w → |Real.log (w (Γ j₁ / Γ j₂))| ≤ L_rel := by
    intro j₁ hj₁ j₂ hj₂ _ w hgw
    obtain ⟨hw_lo, hw_hi, _⟩ := hw_active_y w hgw
    exact active_log_ratio_le hsum_Py hA_pos p_err
      (fun j u hu => ⟨(hfp_spec j u hu).2.1, (hfp_spec j u hu).2.2⟩)
      Γ hΓ_ne δ_arch hδ_spec hj₁ hj₂ hw_lo hw_hi
  let D_slack : ℝ := 2 * (n : ℝ) + (1 / 2) * Δ_K
  have hD_slack_pos : 0 < D_slack := by dsimp only [D_slack]; positivity
  have hδ_range : ∀ (j : ℕ) (w : InfinitePlace K), 0 ≤ δ_arch j w ∧ δ_arch j w < D_slack := by
    intro j w
    have hsp := hδ_spec j w
    have hlog3 : Real.log 3 < 2 := log_three_lt_two
    refine ⟨hsp.1.le, ?_⟩
    dsimp only [D_slack]
    have hle : δ_arch j w ≤ (n : ℝ) * Real.log 3 + (1 / 2) * Δ_K := hsp.2.1
    nlinarith only [hle, hn_ge1, hlog3]
  have hB_δ_ge1 : 1 ≤ linearSlackBins n ε := by dsimp only [linearSlackBins]; omega
  let B_id : ℕ := Nat.floor ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)|)
  obtain ⟨Jset, ρ_map, hJset_ne, hJset_sub, hJset_card_raw,
      hρ_ne, hw_ρ_bounds, h𝔟_pair, hp_diff_pair, hδ_diff_pair, hv_res_pair, hw_arch_pair⟩ :=
    exists_linear_discriminant_shell_pigeonhole P_y Γ hΓ_ne 𝔟 h𝔟_norm f p_err
      (fun j u hu => ⟨(hfp_spec j u hu).2.1, (hfp_spec j u hu).2.2⟩)
      δ_arch hD_slack_pos hδ_range hB_δ_ge1
      (fun j₁ j₂ hsame => ⟨(hratio_spec j₁ j₂ hsame).1, (hratio_spec j₁ j₂ hsame).2.1⟩)
      hJ_ge1 hμ_ge1 S_fin e_fin hdisj g_arch hg_nn hL_one hL_log hM_pos hB1 hvol_shell hG_gt_shell
  have hBid_ge1 : 1 ≤ B_id := (h𝔟_norm 0).1.trans (h𝔟_norm 0).2
  have hBid_real_le : (B_id : ℝ) ≤ (3 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K) := by
    have hf : (B_id : ℝ) ≤ (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| :=
      Nat.floor_le (by positivity)
    rwa [hsqrt_discr_exp] at hf
  have hN_large :
      131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) * Real.log (d : ℝ) ≤ (Jset.card : ℝ) :=
    linear_pigeonhole_card_ge_arc_threshold hn_pos hε hW_floor hΔ_nn hd_ge1 hM_pos hBid_ge1
      hBid_real_le hJ_ge_d4 hAd_le hd_ge_exp hcard_Py hB1 hG_le_2X0 hn_logB hexpG_div_M
      hJset_card_raw
  -- 6. Good prime `q ∈ (d / 2, d]`, Fejér arc points, and slack-bucketed height contradiction
  obtain ⟨j_star, hj_star⟩ := hJset_ne
  have hJ_range : ∀ j ∈ Jset, 1 ≤ j ∧ j ≤ A / 4 :=
    fun j hj => Finset.mem_Icc.mp (hJset_sub hj)
  obtain ⟨q, j_sel, v_vec, hq_prime, hq_gt, hq_le, hj_mem, hv_mod, hv_approx, hv_le_real⟩ :=
    exists_good_prime_and_arc_points hA_pos hm_ge2 hd_ge16384 hj_star hJ_range hN_large
  have hv_le_int : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ) := by
    intro i; have hr := hv_le_real i; rw [← Int.cast_abs] at hr; exact_mod_cast hr
  let ρ_star : K := ((ρ_map j_star : 𝓞 K) : K)
  let ρ : Fin m → K := fun i => ((ρ_map (j_sel i) : 𝓞 K) : K)
  let ϖ : Fin m → K := fun i => Γ (j_sel i) / Γ j_star
  have hρ_star_ne : ρ_star ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hρ_ne j_star hj_star)
  have hρ_i_ne : ∀ i : Fin m, ρ i ≠ 0 :=
    fun i => RingOfIntegers.coe_ne_zero_iff.mpr (hρ_ne (j_sel i) (hj_mem i))
  have hϖ_ne : ∀ i : Fin m, ϖ i ≠ 0 := fun i => div_ne_zero (hΓ_ne (j_sel i)) (hΓ_ne j_star)
  have hv_int_star : ∀ v : FinitePlace K, v ρ_star ≤ 1 := by
    intro v; dsimp only [ρ_star]
    rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
    exact FinitePlace.norm_le_one K v.maximalIdeal (ρ_map j_star)
  have hv_int_ρ : ∀ (v : FinitePlace K) (i : Fin m), v (ρ i) ≤ 1 := by
    intro v i; dsimp only [ρ]
    rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
    exact FinitePlace.norm_le_one K v.maximalIdeal (ρ_map (j_sel i))
  have hv_unit_y : ∀ v ∈ S_fin, v y = 1 := fun v hv => (hv_prox_y v hv).1
  have hv_ϖ_not : ∀ i : Fin m, ∀ v : FinitePlace K, v ∉ P_y → v (ϖ i) = 1 :=
    fun i v hv_not =>
      (hratio_spec (j_sel i) j_star (h𝔟_pair (j_sel i) (hj_mem i) j_star hj_star)).2.1 v hv_not
  have hv_ϖ_in : ∀ i : Fin m, ∀ v ∈ P_y,
      v (ϖ i) = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-(f (j_sel i) v - f j_star v)) :=
    fun i v hv_in =>
      (hratio_spec (j_sel i) j_star (h𝔟_pair (j_sel i) (hj_mem i) j_star hj_star)).2.2 v hv_in
  have hv_unit_ϖ : ∀ v ∈ S_fin, ∀ i : Fin m, v (ϖ i) = 1 :=
    fun v hv i => hv_ϖ_not i v (Finset.disjoint_left.mp hdisj hv)
  have hv_prox_yq : ∀ v ∈ S_fin, v (y - 1) ≤ (δ_fin v) ^ q :=
    fun v hv => (hv_prox_y v hv).2 q hq_le
  have hv_prox_f : ∀ v ∈ S_fin, ∀ i : Fin m, v (ρ i * ϖ i - ρ_star) ≤ δ_fin v :=
    fun v hv i => hv_res_pair (j_sel i) (hj_mem i) j_star hj_star v hv
  have hw_ρs : ∀ w : InfinitePlace K, w ρ_star ≤ B_arch :=
    fun w => (hw_ρ_bounds j_star hj_star w).2
  have hw_ρ : ∀ (w : InfinitePlace K) (i : Fin m), w (ρ i) ≤ B_arch :=
    fun w i => (hw_ρ_bounds (j_sel i) (hj_mem i) w).2
  have hw_active : ∀ w : InfinitePlace K, 0 < g_arch w →
      1 / 2 ≤ w y ∧
      w (y - 1) ≤ Real.exp (-(q : ℝ) * g_arch w) ∧
      ∀ i : Fin m, w (ρ i * ϖ i / ρ_star - 1) ≤ Real.exp (-g_arch w) := by
    intro w hgw
    obtain ⟨hlo, _, hsub⟩ := hw_active_y w hgw
    exact ⟨hlo, hsub q hq_le, fun i => hw_arch_pair (j_sel i) (hj_mem i) j_star hj_star w hgw⟩
  have hadelic := adelic_height_determinant_bound
    hm_ge2 hq_prime hv_le_int hv_mod hy0 hy1 hϖ_ne hρ_star_ne hρ_i_ne
    hv_int_star hv_int_ρ S_fin δ_fin
    (fun v hv => (hδ_bounds v hv).1) (fun v hv => (hδ_bounds v hv).2)
    hv_unit_y hv_unit_ϖ hv_prox_yq hv_prox_f hB1 hw_ρs hw_ρ g_arch hg_nn hw_active
  dsimp only at hadelic
  have hδ_inv_log :
      ∑ v ∈ S_fin, Real.log (δ_fin v)⁻¹ =
        ∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    simp_rw [Real.log_inv]; exact hδ_log_eq
  rw [hδ_inv_log] at hadelic
  have hε_slack_nn : 0 ≤ D_slack / (linearSlackBins n ε : ℝ) :=
    div_nonneg hD_slack_pos.le (Nat.cast_nonneg _)
  have hupper := logHeight_pastenPsi_slack_bucketed_le
    hm_ge2 hq_prime.two_le hv_le_int hA_pos hμ_ge1 hy0 hW_pos.le hε_slack_nn
    P_y ord_y hvy_not hvy_in hsum_Py htot_var
    f p_err (fun j u hu => (hfp_spec j u hu).1)
    Γ hΓ_ne δ_arch (fun j w => (hδ_spec j w).2.2) (fun _ => rfl) hv_ϖ_not hv_ϖ_in
    (fun i u hu => hp_diff_pair (j_sel i) (hj_mem i) j_star hj_star u hu)
    (fun i w => hδ_diff_pair (j_sel i) (hj_mem i) j_star hj_star w)
    hv_approx
  dsimp only at hupper
  exact linear_adelic_contradiction hn_pos hε hW_floor hΔ_nn hd_ge1 hq_gt
    hHy_le_two hHxd_hi hG_le_2X0 hn_logB hadelic hupper

lemma linearDegreeConst_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    0 < linearDegreeConst n ε := by
  obtain ⟨hη_pos, _, _⟩ := linearEta_bounds hε
  obtain ⟨_, hCnet, _, _, _⟩ := uniformNetC_bounds hn
  have hCstar : 0 < linearStarC n ε := by unfold linearStarC; positivity
  have hCexp : 0 < linearExpC n ε := by unfold linearExpC; positivity
  obtain ⟨_, hW16, _, _, _, _, _, _, _, _, _⟩ :=
    linear_large_W_bounds hn hε (le_refl (linearRadFloor n ε))
  have hΨ_ge2 :
      2 ≤ linearRadFloor n ε * Real.log (Real.log (linearRadFloor n ε)) /
            Real.log (linearRadFloor n ε) :=
    two_le_W_mul_log_log_div_log hW16
  unfold linearDegreeConst; positivity

lemma linearUniformAbcConst_pos (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < linearUniformAbcConst d_max ε := by
  unfold linearUniformAbcConst
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 d_max, linearDegreeConst n ε :=
    Finset.sum_nonneg fun n hn => (linearDegreeConst_pos (Finset.mem_Icc.mp hn).1 hε).le
  linarith

lemma linearDegreeConst_le_linearUniformAbcConst {n d_max : ℕ}
    (hn : 1 ≤ n) (hnd : n ≤ d_max) {ε : ℝ} (hε : 0 < ε) :
    linearDegreeConst n ε ≤ linearUniformAbcConst d_max ε := by
  unfold linearUniformAbcConst
  have hsingle :
      linearDegreeConst n ε ≤ ∑ k ∈ Finset.Icc 1 d_max, linearDegreeConst k ε :=
    Finset.single_le_sum
      (fun k hk => (linearDegreeConst_pos (Finset.mem_Icc.mp hk).1 hε).le)
      (Finset.mem_Icc.mpr ⟨hn, hnd⟩)
  linarith

/-- **Degree-Independent `|discr F|^{1 + ε}` Field-Uniform Sub-Exponential `abc` Theorem**:
For every degree bound `d_max : ℕ`, every `ε > 0`, every algebraic number field `F` with
`Module.finrank ℚ F ≤ d_max`, and every `x ∈ F \ {0, 1}` (`R_0 = max (logarithmicRadical x) 16`),
`[F : ℚ] * h_F(x) ≤ |discr F|^{1 + ε} * exp (linearUniformAbcConst d_max ε * (R_0 * log (log R_0) / log R_0))`,
where `linearUniformAbcConst d_max ε > 0` depends **only on `d_max` and `ε`**. -/
theorem linear_discriminant_uniform_abc_bound (d_max : ℕ) {ε : ℝ} (hε : 0 < ε)
    {F : Type*} [Field F] [NumberField F] (hdeg : Module.finrank ℚ F ≤ d_max)
    {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let R_0 : ℝ := max (logarithmicRadical x) 16
    (Module.finrank ℚ F : ℝ) * absoluteLogHeight x ≤
      |(NumberField.discr F : ℝ)| ^ (1 + ε) *
        Real.exp (linearUniformAbcConst d_max ε *
          (R_0 * Real.log (Real.log R_0) / Real.log R_0)) := by
  intro R_0
  let n : ℕ := Module.finrank ℚ F
  have hn_pos : 1 ≤ n := finrank_rat_pos F
  have hn_rpos : (0 : ℝ) < (n : ℝ) := finrank_rat_cast_pos F
  have hmul_eq : (n : ℝ) * absoluteLogHeight x = Height.logHeight₁ x := by
    unfold absoluteLogHeight
    exact mul_div_cancel₀ _ hn_rpos.ne'
  rw [hmul_eq]
  have hlarge := logHeight₁_le_linear_discriminant_at_large_W hε hx0 hx1
  dsimp only at hlarge
  let W_n : ℝ := linearRadFloor n ε
  obtain ⟨_, hWn_ge16, _, _, _, _, _, _, _, _, _⟩ :=
    linear_large_W_bounds hn_pos hε (le_refl W_n)
  have hΨ_Wn_ge2 : 2 ≤ W_n * Real.log (Real.log W_n) / Real.log W_n :=
    two_le_W_mul_log_log_div_log hWn_ge16
  have hΨ_R0_ge2 : 2 ≤ R_0 * Real.log (Real.log R_0) / Real.log R_0 :=
    two_le_W_mul_log_log_div_log (le_max_right _ _)
  set W : ℝ := max (logarithmicRadical x) W_n
  set Ψ_Wn : ℝ := W_n * Real.log (Real.log W_n) / Real.log W_n
  set Ψ_R0 : ℝ := R_0 * Real.log (Real.log R_0) / Real.log R_0
  have hΨW_le : W * Real.log (Real.log W) / Real.log W ≤ (1 + Ψ_Wn) * Ψ_R0 := by
    rcases le_or_gt (logarithmicRadical x) W_n with hsmall | hgt
    · have hW_eq : W = W_n := max_eq_right hsmall
      rw [hW_eq]; change Ψ_Wn ≤ (1 + Ψ_Wn) * Ψ_R0
      nlinarith [hΨ_Wn_ge2, hΨ_R0_ge2]
    · have hW_eq : W = logarithmicRadical x := max_eq_left hgt.le
      have hR0_eq : R_0 = logarithmicRadical x := max_eq_left (hWn_ge16.trans hgt.le)
      have hsame : W * Real.log (Real.log W) / Real.log W = Ψ_R0 := by
        dsimp only [Ψ_R0]; rw [hW_eq, hR0_eq]
      rw [hsame]; nlinarith [hΨ_Wn_ge2, hΨ_R0_ge2]
  have hCexp_pos : 0 < linearExpC n ε := by
    obtain ⟨hη_pos, _, _⟩ := linearEta_bounds hε
    obtain ⟨_, hCnet, _, _, _⟩ := uniformNetC_bounds hn_pos
    unfold linearExpC linearStarC; positivity
  have hC_le : linearDegreeConst n ε ≤ linearUniformAbcConst d_max ε :=
    linearDegreeConst_le_linearUniformAbcConst hn_pos hdeg hε
  have hexp_le :
      Real.exp (linearExpC n ε * (W * Real.log (Real.log W) / Real.log W)) ≤
        Real.exp (linearUniformAbcConst d_max ε * Ψ_R0) := by
    apply Real.exp_le_exp.mpr
    calc
      linearExpC n ε * (W * Real.log (Real.log W) / Real.log W)
        ≤ linearExpC n ε * ((1 + Ψ_Wn) * Ψ_R0) :=
          mul_le_mul_of_nonneg_left hΨW_le hCexp_pos.le
      _ = linearDegreeConst n ε * Ψ_R0 := by
          unfold linearDegreeConst; dsimp only [Ψ_Wn, W_n]; ring
      _ ≤ linearUniformAbcConst d_max ε * Ψ_R0 :=
          mul_le_mul_of_nonneg_right hC_le (by linarith [hΨ_R0_ge2])
  have hdiscr_nn : 0 ≤ |(NumberField.discr F : ℝ)| ^ (1 + ε) :=
    Real.rpow_nonneg (abs_nonneg _) _
  exact hlarge.trans (mul_le_mul_of_nonneg_left hexp_le hdiscr_nn)

/-- **Two-Parameter `(1 + ε₁, ε₂)` Field-Uniform Sub-Exponential `abc` Theorem**:
For every `d_max : ℕ`, `ε₁ > 0`, and `ε₂ > 0`, there exists an explicit constant `C > 0`
(depending **only on `d_max`, `ε₁`, `ε₂`**) such that for every number field `F` with
`Module.finrank ℚ F ≤ d_max` and every `x ∈ F \ {0, 1}`,
`[F : ℚ] * h_F(x) ≤ C * |discr F|^{1 + ε₁} * exp (ε₂ * logarithmicRadical x)`. -/
theorem linear_discriminant_uniform_abc_eps_subexponential (d_max : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type*) [Field F] [NumberField F],
        Module.finrank ℚ F ≤ d_max →
        ∀ x : F, x ≠ 0 → x ≠ 1 →
          (Module.finrank ℚ F : ℝ) * absoluteLogHeight x ≤
            C * |(NumberField.discr F : ℝ)| ^ (1 + ε₁) *
              Real.exp (ε₂ * logarithmicRadical x) := by
  let κ : ℝ := linearUniformAbcConst d_max ε₁
  have hκ_pos : 0 < κ := linearUniformAbcConst_pos d_max hε₁
  let W_ε : ℝ := max 16 (Real.exp ((2 * κ / ε₂) ^ 2 + 1))
  have hWε_ge16 : 16 ≤ W_ε := le_max_left _ _
  let C : ℝ := Real.exp (κ * W_ε)
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro F _ _ hdeg x hx0 hx1
  have hpoly := linear_discriminant_uniform_abc_bound d_max hε₁ hdeg hx0 hx1
  dsimp only at hpoly
  set R_0 : ℝ := max (logarithmicRadical x) 16
  have hrad_nn : 0 ≤ logarithmicRadical x := logarithmicRadical_nonneg x
  have hpow_nn : 0 ≤ |(NumberField.discr F : ℝ)| ^ (1 + ε₁) :=
    Real.rpow_nonneg (abs_nonneg _) _
  rcases le_or_gt (logarithmicRadical x) W_ε with hsmall | hlarge
  · have hR0_le : R_0 ≤ W_ε := max_le hsmall hWε_ge16
    have hR0_ge16 : 16 ≤ R_0 := le_max_right _ _
    have hlogR0_ge2 : 2 ≤ Real.log R_0 := by
      have hexp2_le16 : Real.exp 2 ≤ 16 := by
        have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4).trans (by norm_num)
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact hexp2_le16.trans hR0_ge16
    have hratio_le1 : Real.log (Real.log R_0) / Real.log R_0 ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h := self_le_exp (Real.log (Real.log R_0))
      rwa [Real.exp_log (by linarith)] at h
    have hΨ_le_Wε : R_0 * Real.log (Real.log R_0) / Real.log R_0 ≤ W_ε := by
      rw [mul_div_assoc]
      calc
        R_0 * (Real.log (Real.log R_0) / Real.log R_0)
          ≤ R_0 * 1 := mul_le_mul_of_nonneg_left hratio_le1 (by linarith)
        _ = R_0 := mul_one R_0
        _ ≤ W_ε := hR0_le
    have hexp_le_C :
        Real.exp (κ * (R_0 * Real.log (Real.log R_0) / Real.log R_0)) ≤ C :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΨ_le_Wε hκ_pos.le)
    calc
      (Module.finrank ℚ F : ℝ) * absoluteLogHeight x
        ≤ |(NumberField.discr F : ℝ)| ^ (1 + ε₁) * C :=
          hpoly.trans (mul_le_mul_of_nonneg_left hexp_le_C hpow_nn)
      _ = C * |(NumberField.discr F : ℝ)| ^ (1 + ε₁) * 1 := by ring
      _ ≤ C * |(NumberField.discr F : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical x) :=
          mul_le_mul_of_nonneg_left
            (Real.one_le_exp (mul_nonneg hε₂.le hrad_nn))
            (mul_nonneg (Real.exp_pos _).le hpow_nn)
  · have hR0_eq : R_0 = logarithmicRadical x := max_eq_left (hWε_ge16.trans hlarge.le)
    have hexp_le_rad : Real.exp ((2 * κ / ε₂) ^ 2 + 1) ≤ R_0 := by
      rw [hR0_eq]; exact (le_max_right 16 _).trans hlarge.le
    have hlogR0_ge : (2 * κ / ε₂) ^ 2 + 1 ≤ Real.log R_0 := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le_rad
      rwa [Real.log_exp] at h
    have hlogR0_ge1 : 1 ≤ Real.log R_0 := by
      have : 0 ≤ (2 * κ / ε₂) ^ 2 := sq_nonneg _
      linarith
    have hsqrt_log_ge : 2 * κ / ε₂ ≤ Real.sqrt (Real.log R_0) := by
      have h1 : (2 * κ / ε₂) ^ 2 ≤ Real.log R_0 := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hloglog_div : Real.log (Real.log R_0) / Real.log R_0 ≤ 1 / Real.sqrt (Real.log R_0) := by
      have hsq := log_le_sqrt_of_one_le hlogR0_ge1
      have hsr_pos : 0 < Real.sqrt (Real.log R_0) := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_div_iff₀ (by linarith) hsr_pos, one_mul]
      calc
        Real.log (Real.log R_0) * Real.sqrt (Real.log R_0)
          ≤ Real.sqrt (Real.log R_0) * Real.sqrt (Real.log R_0) :=
            mul_le_mul_of_nonneg_right hsq hsr_pos.le
        _ = Real.log R_0 := Real.mul_self_sqrt (by linarith)
    have hκ_ratio_le : κ * (Real.log (Real.log R_0) / Real.log R_0) ≤ ε₂ := by
      have hsr_pos : 0 < Real.sqrt (Real.log R_0) := Real.sqrt_pos.mpr (by linarith)
      have h1 : 1 / Real.sqrt (Real.log R_0) ≤ ε₂ / (2 * κ) := by
        rw [div_le_div_iff₀ hsr_pos (by positivity), one_mul]
        have h2 := (div_le_iff₀ hε₂).mp hsqrt_log_ge
        linarith
      calc
        κ * (Real.log (Real.log R_0) / Real.log R_0)
          ≤ κ * (1 / Real.sqrt (Real.log R_0)) := mul_le_mul_of_nonneg_left hloglog_div hκ_pos.le
        _ ≤ κ * (ε₂ / (2 * κ)) := mul_le_mul_of_nonneg_left h1 hκ_pos.le
        _ = ε₂ / 2 := by field_simp [hκ_pos.ne']
        _ ≤ ε₂ := by linarith
    have hexp_le_ε :
        Real.exp (κ * (R_0 * Real.log (Real.log R_0) / Real.log R_0)) ≤
          Real.exp (ε₂ * logarithmicRadical x) := by
      apply Real.exp_le_exp.mpr
      have hrw :
          κ * (R_0 * Real.log (Real.log R_0) / Real.log R_0) =
            (κ * (Real.log (Real.log R_0) / Real.log R_0)) * logarithmicRadical x := by
        rw [hR0_eq]; ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right hκ_ratio_le hrad_nn
    have hC_ge1 : 1 ≤ C := Real.one_le_exp (mul_nonneg hκ_pos.le (by linarith))
    calc
      (Module.finrank ℚ F : ℝ) * absoluteLogHeight x
        ≤ |(NumberField.discr F : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical x) :=
          hpoly.trans (mul_le_mul_of_nonneg_left hexp_le_ε hpow_nn)
      _ = 1 * |(NumberField.discr F : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical x) := by ring
      _ ≤ C * |(NumberField.discr F : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge1 hpow_nn)
            (Real.exp_pos _).le

end TruthMines.SzpiroAndEffectiveShafarevich
