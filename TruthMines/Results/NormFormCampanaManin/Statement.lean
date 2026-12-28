module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Results.NormFormCampanaManin.Statement.OrbitExponent
public import TruthMines.Results.NormFormCampanaManin.Statement.NormTorusHeight
public import TruthMines.Results.NormFormCampanaManin.Statement.SphericalGrossenchar

/-!
# Exact Log-Manin Asymptotics for Weak Campana Points and Powerful Values of Galois Norm Forms

Formal statement specification for `TruthMines.Results.NormFormCampanaManin`.
-/

open Filter Finset Topology
open scoped NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Results.NormFormCampanaManin

@[expose] public section

namespace TruthMines.Results.NormFormCampanaManin.Claim

/-- **Unconditional Log-Manin Asymptotic with Power-Saving Error for Weak Campana Points on General
Galois Norm-Form Varieties** (covering all Galois degrees `[E : K] ≥ 2` and weights `m ≥ 2`,
including the previously open composite non-coprime regime where `[E : K]` is composite and
`gcd([E : K], m) > 1` highlighted in Streeter, *Math. Z.* **301** (2022), Note 5.16, for the
Batyrev–Tschinkel anticanonical toric height—distinct at archimedean and ramified places from the
literal local height formula in Streeter's Definitions 2.13 and 4.5—and proving unconditionally the
Log-Manin growth rate and Galois-orbit log-power exponent predicted by Moerman,
`arXiv:2512.07654v3` (2026), Conjecture 1.4 & §9.5 Theorem 9.1):

For every Galois extension `E / K` of number fields of degree `[E : K] ≥ 2`, every `K`-basis `ω`
of `E`, every Campana weight `m ≥ 2`, and every finite set of places `S` of `K` containing
`badBasisPlaces ω`:
1. The Batyrev–Tschinkel anticanonical toric height `projToricHeight ω` stays within positive
   constant factors `0 < C₁, C₂` of the projective Weil anticanonical height
   `projWeilAnticanonicalHeight` (`∏_v max_i |x_i|_v^{d · deg v}`) across all `P ∈ ℙ^{d-1}(K)`.
2. There exist a polynomial `P ∈ ℝ[X]` of exact degree `orbitExponent Gal(E/K) m - 1` with strictly
   positive leading coefficient `P.leadingCoeff > 0` and constants `δ > 0`, `C > 0` such that for
   all `B ≥ 2`,
   `|N((ℙ^{d-1}_K, Δ_m^ω)(𝒪_{K, S}), H_ω, B) - B^{1/m} P(log B)| ≤ C B^{1/m - δ}`,
   with empty excluded thin set (`Z = ∅`). Both `P.leadingCoeff > 0` and `δ > 0` are existential. -/
def weak_campana_log_manin_power_saving : Prop :=
  ∀ {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι] [DecidableEq Gal(E/K)]
    (_hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E)
    {m : ℕ} (_hm : 2 ≤ m)
    {S : Set (Place K)} (_hS_fin : S.Finite) (_hS_bad : badBasisPlaces ω ⊆ S),
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ P : ProjPoint K ι,
        C₁ * projWeilAnticanonicalHeight P ≤ projToricHeight ω P ∧
        projToricHeight ω P ≤ C₂ * projWeilAnticanonicalHeight P) ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = orbitExponent Gal(E/K) m - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(weakCampanaCount ω m S B : ℝ) -
            B ^ (1 / (m : ℝ)) * P.eval (Real.log B)| ≤
          C * B ^ (1 / (m : ℝ) - δ)

/-- **Leading-Term Log-Manin Asymptotic Corollary for Weak Campana Points on General Galois
Norm-Form Varieties**:
`N((ℙ^{d-1}_K, Δ_m^ω)(𝒪_{K, S}), H_ω, B) ∼ c B^{1/m} (log B)^{b(Gal(E/K), m) - 1}` as `B → ∞`
for some existential constant `c > 0`, with `b(Gal(E/K), m) = orbitExponent Gal(E/K) m` and the
Batyrev–Tschinkel anticanonical toric height `H_ω` (`projToricHeight ω`), across all Galois degrees
`d ≥ 2` and all weights `m ≥ 2`. -/
def weak_campana_log_manin_asymptotic : Prop :=
  ∀ {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι] [DecidableEq Gal(E/K)]
    (_hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E)
    {m : ℕ} (_hm : 2 ≤ m)
    {S : Set (Place K)} (_hS_fin : S.Finite) (_hS_bad : badBasisPlaces ω ⊆ S),
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun B : ℝ =>
          (weakCampanaCount ω m S B : ℝ) /
            (c * B ^ (1 / (m : ℝ)) *
              (Real.log B) ^ (orbitExponent Gal(E/K) m - 1)))
        atTop (𝓝 1)

/-- **Unconditional Power-Saving Asymptotic for `m`-Full Values of Integral Galois Norm Forms**
(establishing the `m`-full norm-form asymptotic across all Galois extensions `E / ℚ` of degree
`d ≥ 2` and all weights `m ≥ 2`, including composite non-coprime `gcd(d, m) > 1`, for the
Batyrev–Tschinkel anticanonical toric height—distinct at archimedean and ramified places from the
literal local height formula in Streeter, *Math. Z.* **301** (2022), Definitions 2.13 & 4.5 and
Corollary 1.3):
for every integral basis `ωℤ` of `𝓞 E`:
1. The Batyrev–Tschinkel anticanonical toric height
   `H(x) = projToricHeight (ratBasisOfIntBasis ωℤ) (primToProj hx)` stays within positive constant
   factors `0 < C₁, C₂` of `(max_i |x_i|)^{|ι|}` across all primitive integer vectors
   `x ∈ ℤ^ι_prim` (`hx : IsPrimIntVec x`).
2. The count `primPowerfulNormCount ωℤ m B` of primitive integer vectors `x ∈ ℤ^ι_prim` with
   `H(x) ≤ B` and `m`-full norm `|N_ω(x)|` (`Campana.Full m`) satisfies
   `primPowerfulNormCount ωℤ m B = B^{1/m} Q(log B) + O(B^{1/m - δ})` for an existential polynomial
   `Q` of exact degree `orbitExponent Gal(E/ℚ) m - 1` with `Q.leadingCoeff > 0` and existential
   `δ > 0`. -/
def powerful_values_norm_form_power_saving : Prop :=
  ∀ {E ι : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype ι] [DecidableEq Gal(E/ℚ)]
    (_hd : 2 ≤ Module.finrank ℚ E)
    (ωℤ : Module.Basis ι ℤ (𝓞 E))
    {m : ℕ} (_hm : 2 ≤ m),
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {x : ι → ℤ} (hx : IsPrimIntVec x),
        C₁ * ((univ.sup' (basis_univ_nonempty (ratBasisOfIntBasis ωℤ))
            fun i : ι => ((x i).natAbs : ℝ)) ^ Fintype.card ι) ≤
          projToricHeight (ratBasisOfIntBasis ωℤ) (primToProj hx) ∧
        projToricHeight (ratBasisOfIntBasis ωℤ) (primToProj hx) ≤
          C₂ * ((univ.sup' (basis_univ_nonempty (ratBasisOfIntBasis ωℤ))
            fun i : ι => ((x i).natAbs : ℝ)) ^ Fintype.card ι)) ∧
    ∃ (Q : Polynomial ℝ) (δ C : ℝ),
      Q.natDegree = orbitExponent Gal(E/ℚ) m - 1 ∧
      0 < Q.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(primPowerfulNormCount ωℤ m B : ℝ) -
            B ^ (1 / (m : ℝ)) * Q.eval (Real.log B)| ≤
          C * B ^ (1 / (m : ℝ) - δ)

/-- **Leading-Term Asymptotic Corollary for `m`-Full Values of Integral Galois Norm Forms**:
`#{x ∈ ℤ^d_prim : H(x) ≤ B, |N_ω(x)| is m-full} ∼ c' B^{1/m} (log B)^{b(Gal(E/ℚ), m) - 1}`
as `B → ∞` for some existential constant `c' > 0`, where
`H(x) = projToricHeight (ratBasisOfIntBasis ωℤ) (primToProj hx)` is the Batyrev–Tschinkel
anticanonical toric height (`≍ (max_i |x_i|)^d`), across all Galois extensions `E / ℚ` of degree
`d ≥ 2` and all weights `m ≥ 2`. -/
def powerful_values_norm_form_asymptotic : Prop :=
  ∀ {E ι : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype ι] [DecidableEq Gal(E/ℚ)]
    (_hd : 2 ≤ Module.finrank ℚ E)
    (ωℤ : Module.Basis ι ℤ (𝓞 E))
    {m : ℕ} (_hm : 2 ≤ m),
    ∃ c' : ℝ, 0 < c' ∧
      Tendsto
        (fun B : ℝ =>
          (primPowerfulNormCount ωℤ m B : ℝ) /
            (c' * B ^ (1 / (m : ℝ)) *
              (Real.log B) ^ (orbitExponent Gal(E/ℚ) m - 1)))
        atTop (𝓝 1)

end TruthMines.Results.NormFormCampanaManin.Claim
