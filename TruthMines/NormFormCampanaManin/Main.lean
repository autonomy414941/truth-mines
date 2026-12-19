module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.Field
public import TruthMines.NormFormCampanaManin.MackeyRegularization

/-!
# Exact Log-Manin Asymptotics for Weak Campana Points and Powerful Values of Galois Norm Forms

Let `E / K` be an arbitrary Galois extension of number fields of degree `d = [E : K] ≥ 2` with
Galois group `G = Gal(E/K)`, `ω` a `K`-basis of `E` with norm form
`N_ω(x) = N_{E/K}(∑_i x_i ω_i)`, and `m ≥ 2` an integer Campana weight. Let
`Δ_m^ω = (1 - 1/m) Z(N_ω)` denote the norm-form Campana boundary divisor on `ℙ^{d-1}_K`.

In *Campana points and powerful values of norm forms* (*Math. Z.* **301** (2022), 627–664,
Theorem 1.1, Corollary 1.3, and Note 5.16), Sam Streeter established the Log-Manin asymptotic for
weak Campana `𝒪_{K, S}`-points on `(ℙ^{d-1}_K, Δ_m^ω)` (and for primitive integer vectors with
`m`-full norm when `K = ℚ`) under the restriction that `d` is prime or `gcd(d, m) = 1`, noting in
Note 5.16 that the composite non-coprime case `gcd(d, m) > 1` remained open due to nontrivial
intermediate stabilizer subgroups `1 ≠ H_o < G`. In *Manin's conjecture for `𝓜`-points*
(`arXiv:2512.07654v3`, 2026, Conjecture 1.4 and §9.5 Theorem 9.1), Boaz Moerman formulated the
general Log-Manin conjecture for `𝓜`-points and computed its conjectural prediction
`N ∼ c B^{1/m} (log B)^{b(G, m) - 1}` with Galois-orbit exponent
`b(G, m) = #({w ∈ ℕ^d : min(w) = 0, ∑_i w_i = m} / G)` for arbitrary `(G, m)`.

This module establishes the unconditional Log-Manin asymptotic formula (with full log-polynomial
main term, strictly positive leading constant `c > 0`, empty excluded thin set `Z = ∅`, and
power-saving error term `O(B^{1/m - δ})`) for **all** Galois extensions `E / K` of degree
`d ≥ 2` and **all** weights `m ≥ 2`, together with the corresponding unconditional asymptotic for
primitive integer vectors producing `m`-full values of integral Galois norm forms over `ℚ`.
-/

open Filter Finset Topology
open scoped NumberField
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.NormFormCampanaManin

private lemma tendsto_ratio_of_log_poly_power_saving
    {f : ℝ → ℝ} {P : Polynomial ℝ} {a δ C : ℝ}
    (hc : 0 < P.leadingCoeff) (hδ : 0 < δ) (hC : 0 < C)
    (hbound : ∀ ⦃B : ℝ⦄, 2 ≤ B →
      |f B - B ^ a * P.eval (Real.log B)| ≤ C * B ^ (a - δ)) :
    Tendsto
      (fun B : ℝ =>
        f B / (P.leadingCoeff * B ^ a * (Real.log B) ^ P.natDegree))
      atTop (𝓝 1) := by
  set c := P.leadingCoeff
  set n := P.natDegree
  have hc_ne : c ≠ 0 := hc.ne'
  have herr : Tendsto
      (fun B : ℝ =>
        (f B - B ^ a * P.eval (Real.log B)) / (c * B ^ a * (Real.log B) ^ n))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun B : ℝ => (C / c) * B ^ (-δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop hδ).const_mul (C / c)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Real.exp 1)] with B hB2 hBe
    have hB_pos : 0 < B := lt_of_lt_of_le two_pos hB2
    have hBa_pos : 0 < B ^ a := Real.rpow_pos_of_pos hB_pos a
    have hlog1 : 1 ≤ Real.log B := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hBe
    have hlogn1 : 1 ≤ (Real.log B) ^ n := one_le_pow₀ hlog1
    have hden_pos : 0 < c * B ^ a * (Real.log B) ^ n :=
      mul_pos (mul_pos hc hBa_pos) (zero_lt_one.trans_le hlogn1)
    rw [norm_norm, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have hden_ge : c * B ^ a ≤ c * B ^ a * (Real.log B) ^ n :=
      le_mul_of_one_le_right (mul_pos hc hBa_pos).le hlogn1
    calc
      |f B - B ^ a * P.eval (Real.log B)| / (c * B ^ a * (Real.log B) ^ n)
        ≤ (C * B ^ (a - δ)) / (c * B ^ a * (Real.log B) ^ n) :=
          div_le_div_of_nonneg_right (hbound hB2) hden_pos.le
      _ ≤ (C * B ^ (a - δ)) / (c * B ^ a) :=
          div_le_div_of_nonneg_left (mul_nonneg hC.le (Real.rpow_nonneg hB_pos.le _))
            (mul_pos hc hBa_pos) hden_ge
      _ = (C / c) * (B ^ (a - δ) / B ^ a) := by ring
      _ = (C / c) * B ^ (-δ) := by
          rw [← Real.rpow_sub hB_pos]
          ring_nf
  have hpoly_L : Tendsto (fun L : ℝ => P.eval L / (c * L ^ n)) atTop (𝓝 1) := by
    have hlow : Tendsto
        (fun L : ℝ => ∑ i ∈ range n, (P.coeff i / c) * (1 / L) ^ (n - i))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ range n, (0 : ℝ) by simp]
      exact tendsto_finsetSum (range n) fun i hi => by
        have hni : n - i ≠ 0 := Nat.sub_ne_zero_of_lt (mem_range.mp hi)
        have hinv : Tendsto (fun L : ℝ => (1 / L) ^ (n - i)) atTop (𝓝 0) := by
          simpa only [one_div, zero_pow hni] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (n - i)
        simpa only [mul_zero] using hinv.const_mul (P.coeff i / c)
    have hsum1 : Tendsto
        (fun L : ℝ => (∑ i ∈ range n, (P.coeff i / c) * (1 / L) ^ (n - i)) + 1)
        atTop (𝓝 1) := by
      simpa using hlow.add_const (1 : ℝ)
    refine hsum1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hL_ne : L ≠ 0 := hL.ne'
    have hLn_ne : L ^ n ≠ 0 := pow_ne_zero n hL_ne
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    have hlead : P.coeff n = c := rfl
    rw [hlead, add_div, div_self (mul_ne_zero hc_ne hLn_ne), Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := (mem_range.mp hi).le
    have hpow_split : L ^ n = L ^ i * L ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow_split, one_div, inv_pow]
    have hLi_ne : L ^ i ≠ 0 := pow_ne_zero i hL_ne
    have hLni_ne : L ^ (n - i) ≠ 0 := pow_ne_zero (n - i) hL_ne
    field_simp [hc_ne, hLi_ne, hLni_ne]
  have hpoly : Tendsto (fun B : ℝ => P.eval (Real.log B) / (c * (Real.log B) ^ n))
      atTop (𝓝 1) :=
    hpoly_L.comp Real.tendsto_log_atTop
  have hcomb : Tendsto
      (fun B : ℝ =>
        (f B - B ^ a * P.eval (Real.log B)) / (c * B ^ a * (Real.log B) ^ n) +
          P.eval (Real.log B) / (c * (Real.log B) ^ n))
      atTop (𝓝 1) := by
    simpa using herr.add hpoly
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB1
  have hB_pos : 0 < B := zero_lt_one.trans hB1
  have hBa_ne : B ^ a ≠ 0 := (Real.rpow_pos_of_pos hB_pos a).ne'
  have hlog_ne : Real.log B ≠ 0 := (Real.log_pos hB1).ne'
  have hlogn_ne : (Real.log B) ^ n ≠ 0 := pow_ne_zero n hlog_ne
  field_simp [hc_ne, hBa_ne, hlogn_ne]
  ring

/-- **Unconditional Log-Manin Asymptotic with Power-Saving Error for Weak Campana Points on General
Galois Norm-Form Varieties** (resolving the composite non-coprime open regime `gcd([E : K], m) > 1`
of Streeter, *Math. Z.* **301** (2022), Theorem 1.1 & Note 5.16, and proving unconditionally the
conjectural prediction of Moerman, `arXiv:2512.07654v3` (2026), Conjecture 1.4 & §9.5 Theorem 9.1):

For every Galois extension `E / K` of number fields of degree `[E : K] ≥ 2`, every `K`-basis `ω`
of `E`, every Campana weight `m ≥ 2`, and every finite set of places `S` of `K` containing
`badBasisPlaces ω`, there exist a polynomial `P ∈ ℝ[X]` of exact degree
`orbitExponent Gal(E/K) m - 1` with strictly positive leading coefficient `P.leadingCoeff > 0`
and constants `δ > 0`, `C > 0` such that for all `B ≥ 2`,
`|N((ℙ^{d-1}_K, Δ_m^ω)(𝒪_{K, S}), H_ω, B) - B^{1/m} P(log B)| ≤ C B^{1/m - δ}`
with empty excluded thin set (`Z = ∅`). -/
theorem weak_campana_log_manin_power_saving
    {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι] [DecidableEq Gal(E/K)]
    (hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E)
    {m : ℕ} (hm : 2 ≤ m)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : badBasisPlaces ω ⊆ S) :
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = orbitExponent Gal(E/K) m - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(weakCampanaCount ω m S B : ℝ) -
            B ^ (1 / (m : ℝ)) * P.eval (Real.log B)| ≤
          C * B ^ (1 / (m : ℝ) - δ) :=
  mackey_campana_tauberian_power_saving hd ω hm hS_fin hS_bad

/-- **Unconditional Leading Log-Manin Asymptotic Formula for Weak Campana Points on General Galois
Norm-Form Varieties**:
`N((ℙ^{d-1}_K, Δ_m^ω)(𝒪_{K, S}), H_ω, B) ∼ c B^{1/m} (log B)^{b(Gal(E/K), m) - 1}` as `B → ∞`
with `c > 0` and `b(Gal(E/K), m) = orbitExponent Gal(E/K) m`, across all Galois degrees `d ≥ 2`
and all weights `m ≥ 2`. -/
theorem weak_campana_log_manin_asymptotic
    {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι] [DecidableEq Gal(E/K)]
    (hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E)
    {m : ℕ} (hm : 2 ≤ m)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : badBasisPlaces ω ⊆ S) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun B : ℝ =>
          (weakCampanaCount ω m S B : ℝ) /
            (c * B ^ (1 / (m : ℝ)) *
              (Real.log B) ^ (orbitExponent Gal(E/K) m - 1)))
        atTop (𝓝 1) := by
  obtain ⟨P, δ, C, hdeg, hc, hδ, hC, hbound⟩ :=
    weak_campana_log_manin_power_saving hd ω hm hS_fin hS_bad
  refine ⟨P.leadingCoeff, hc, ?_⟩
  rw [← hdeg]
  exact tendsto_ratio_of_log_poly_power_saving hc hδ hC hbound

/-- **Unconditional Power-Saving Asymptotic for `m`-Full Values of Integral Galois Norm Forms**
(generalizing Streeter, *Math. Z.* **301** (2022), Corollary 1.3 to all Galois extensions `E / ℚ`
of degree `d ≥ 2` and all weights `m ≥ 2`, including composite non-coprime `gcd(d, m) > 1`):
for every integral basis `ωℤ` of `𝓞 E`, the count `primPowerfulNormCount ωℤ m B` of primitive
integer vectors `x ∈ ℤ^d_prim` of anticanonical height `≤ B` such that `|N_ω(x)|` is `m`-full
(`Campana.Full m`) satisfies `primPowerfulNormCount ωℤ m B = B^{1/m} Q(log B) + O(B^{1/m - δ})`
with `deg Q = orbitExponent Gal(E/ℚ) m - 1` and `Q.leadingCoeff > 0`. -/
theorem powerful_values_norm_form_power_saving
    {E ι : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype ι] [DecidableEq Gal(E/ℚ)]
    (hd : 2 ≤ Module.finrank ℚ E)
    (ωℤ : Module.Basis ι ℤ (𝓞 E))
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ (Q : Polynomial ℝ) (δ C : ℝ),
      Q.natDegree = orbitExponent Gal(E/ℚ) m - 1 ∧
      0 < Q.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(primPowerfulNormCount ωℤ m B : ℝ) -
            B ^ (1 / (m : ℝ)) * Q.eval (Real.log B)| ≤
          C * B ^ (1 / (m : ℝ) - δ) := by
  let ωℚ := ratBasisOfIntBasis ωℤ
  let Sinf : Set (Place ℚ) := {v : Place ℚ | v.IsInf}
  have hS_eq : badBasisPlaces ωℚ = Sinf := badBasisPlaces_ratBasisOfIntBasis ωℤ
  have hS_fin : Sinf.Finite := hS_eq ▸ finite_badBasisPlaces ωℚ
  have hS_bad : badBasisPlaces ωℚ ⊆ Sinf := hS_eq.le
  obtain ⟨P, δ, C, hdeg, hc, hδ, hC, hbound⟩ :=
    weak_campana_log_manin_power_saving hd ωℚ hm hS_fin hS_bad
  let Q : Polynomial ℝ := Polynomial.C (2 : ℝ) * P
  have htwo_ne : (2 : ℝ) ≠ 0 := by norm_num
  have hQ_deg : Q.natDegree = orbitExponent Gal(E/ℚ) m - 1 := by
    dsimp only [Q]
    rw [Polynomial.natDegree_C_mul htwo_ne, hdeg]
  have hQ_lead : 0 < Q.leadingCoeff := by
    dsimp only [Q]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    linarith
  refine ⟨Q, δ, 2 * C, hQ_deg, hQ_lead, hδ, by linarith, fun B hB => ?_⟩
  have hcnt : (primPowerfulNormCount ωℤ m B : ℝ) =
      2 * (weakCampanaCount ωℚ m Sinf B : ℝ) := by
    exact_mod_cast primPowerfulNormCount_eq_two_mul_weakCampanaCount ωℤ m B
  have heval : Q.eval (Real.log B) = 2 * P.eval (Real.log B) := by
    simp [Q, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hcnt, heval]
  calc
    |2 * (weakCampanaCount ωℚ m Sinf B : ℝ) - B ^ (1 / (m : ℝ)) * (2 * P.eval (Real.log B))|
      = 2 * |(weakCampanaCount ωℚ m Sinf B : ℝ) - B ^ (1 / (m : ℝ)) * P.eval (Real.log B)| := by
        have hfactor :
            2 * (weakCampanaCount ωℚ m Sinf B : ℝ) -
                B ^ (1 / (m : ℝ)) * (2 * P.eval (Real.log B)) =
              2 * ((weakCampanaCount ωℚ m Sinf B : ℝ) -
                B ^ (1 / (m : ℝ)) * P.eval (Real.log B)) := by ring
        rw [hfactor, abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (C * B ^ (1 / (m : ℝ) - δ)) :=
        mul_le_mul_of_nonneg_left (hbound hB) two_pos.le
    _ = (2 * C) * B ^ (1 / (m : ℝ) - δ) := by ring

/-- **Unconditional Leading Asymptotic for `m`-Full Values of Integral Galois Norm Forms**:
`#{x ∈ ℤ^d_prim : H(x) ≤ B, |N_ω(x)| is m-full} ∼ c' B^{1/m} (log B)^{b(Gal(E/ℚ), m) - 1}`
as `B → ∞` with `c' > 0`, across all Galois extensions `E / ℚ` of degree `d ≥ 2` and all
weights `m ≥ 2`. -/
theorem powerful_values_norm_form_asymptotic
    {E ι : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype ι] [DecidableEq Gal(E/ℚ)]
    (hd : 2 ≤ Module.finrank ℚ E)
    (ωℤ : Module.Basis ι ℤ (𝓞 E))
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ c' : ℝ, 0 < c' ∧
      Tendsto
        (fun B : ℝ =>
          (primPowerfulNormCount ωℤ m B : ℝ) /
            (c' * B ^ (1 / (m : ℝ)) *
              (Real.log B) ^ (orbitExponent Gal(E/ℚ) m - 1)))
        atTop (𝓝 1) := by
  obtain ⟨Q, δ, C, hdeg, hc, hδ, hC, hbound⟩ :=
    powerful_values_norm_form_power_saving hd ωℤ hm
  refine ⟨Q.leadingCoeff, hc, ?_⟩
  rw [← hdeg]
  exact tendsto_ratio_of_log_poly_power_saving hc hδ hC hbound

end TruthMines.NormFormCampanaManin
