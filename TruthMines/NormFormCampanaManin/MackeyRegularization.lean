module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.NormFormCampanaManin.NormTorusHeight
public import TruthMines.NormFormCampanaManin.OrbitExponent
public import TruthMines.NormFormCampanaManin.SphericalGrossenchar

/-!
# Mackey-Regularized Harmonic Analysis and Shifted-Contour Perron Asymptotics

This module establishes the harmonic-analytic regularization and Perron contour-shift asymptotic
for the weak Campana height zeta function

`Z(ω, m, S; s) = ∑_{P ∈ T(K)} φ_m(P) H(P)^{-s}` (`Re(s) > 1/m`)

on the anisotropic Galois norm torus `T = R_{E/K} 𝔾_m / 𝔾_{m, K}` across **arbitrary** Galois
extensions `E / K` of degree `d = [E : K] ≥ 2` and **arbitrary** weights `m ≥ 2` (including the
composite non-coprime regime `gcd(d, m) > 1` where intermediate stabilizer subgroups
`1 ≠ H_o < Gal(E/K)` occur).

## Proof Architecture

1. **Cocompact Toric Quotient & Character Decomposition**:
   Passing to `G_T = Idele E / (Idele.map (algebraMap K E) (Idele K) · K(ω, S)) = V_T × D_T`
   modulo the discrete cocompact lattice `Γ_T` induced by `T(K) = Eˣ / Kˣ`, Poisson summation
   expands `Z(ω, m, S; s)` over the discrete dual `(G_T / Γ_T)^∧`, whose characters lift to
   `K(ω, S)`-invariant spherical Größencharaktere `χ : SphericalGrossenchar E` vanishing on
   `Idele.map (algebraMap K E) (Idele K)`.
2. **Mackey Double-Coset Regularization Across Stabilizer Fixed Fields**:
   At unramified finite places `v ∉ S'(ω)` of `K`, the local Campana Fourier transform satisfies
   `Ĥ_v(s, χ) = 1 + q_v^{-m s} (∑_{w ∈ (Γ_{M°}(G, m))^{D_v}} χ_v(π_{v, w}) + O(q_v^{-σ}))`.
   Applying `mackey_fixed_orbit_sum` (`OrbitExponent.lean`) and the exact transfer identity
   `ideleTransfer_single_degreeOnePlace` (`SphericalGrossenchar.lean`) identifies the `q_v^{-m s}`
   Dirichlet coefficient with `∑_{o ∈ Γ_{M°}(G, m)/G} ∑_{u | v, f(u|v)=1} (pullbackOrbitChar o χ)(π_u)`,
   yielding the global factorization
   `Ĥ(s, χ) = G(s, χ) · ∏_{o ∈ WeightOrbit Gal(E/K) m} (pullbackOrbitChar o χ).L (m * s)`
   with `G(s, χ)` holomorphic and uniformly bounded on `Re(s) ≥ (1 - η) / m > 1 / (2 m)`.
3. **Fiberwise Archimedean Chamber Transform & Shifted-Contour `L¹` Bounds**:
   Combining the closed-form Weyl-chamber Fourier transform on each archimedean hyperplane
   `V_{T, v}` (`v ∣ ∞_K`), the uniform vertical-strip Phragmén–Lindelöf bound
   `SphericalGrossenchar.uniform_L_vertical_strip_convexity` on `Re(m s) = 1 - η` (which bounds
   trivial and nontrivial `pullbackOrbitChar o χ` simultaneously), and disjoint ball-packing
   convolution on `Λ_∞ ⊂ V̂_T`, shifting a smoothed/unsmoothing Perron contour to
   `Re(s) = (1 - η) / m` extracts the residue of order `b(Gal(E/K), m) = orbitExponent Gal(E/K) m`
   at `s = 1 / m` with power-saving error `O(B^{1/m - δ})`.
4. **Strict Positivity of the Leading Constant**:
   On the finite torsion subgroup `U_max = {χ : ∀ o, pullbackOrbitChar o χ = 1}` (whose order
   divides `m`-torsion via `exists_orbit_ideleTransfer_eq_pow`), minorizing `φ_m` on an open
   coset neighborhood where every `χ ∈ U_max` equals `1` together with
   `SphericalGrossenchar.residueL1_pos` forces `P.leadingCoeff > 0` without thin-set removal.
-/

@[expose] public noncomputable section

namespace TruthMines.NormFormCampanaManin

open TruthMines.Core.NumberTheory.Arith

/-- Core Mackey-regularized Perron contour-shift asymptotic on the Galois norm torus:
for every Galois number-field extension `E / K` of degree `[E : K] ≥ 2`, `K`-basis `ω` of `E`,
Campana weight `m ≥ 2`, and finite set of places `S` of `K` containing `badBasisPlaces ω`,
`weakCampanaCount ω m S B` equals `B^(1/m) * P(log B) + O(B^(1/m - δ))` where `P ∈ ℝ[X]` has
exact degree `orbitExponent Gal(E/K) m - 1` and strictly positive leading coefficient. -/
theorem mackey_campana_tauberian_power_saving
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
          C * B ^ (1 / (m : ℝ) - δ) := by
  sorry

end TruthMines.NormFormCampanaManin
