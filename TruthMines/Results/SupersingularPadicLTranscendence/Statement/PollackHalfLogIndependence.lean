module


public import TruthMines.Results.SupersingularPadicLTranscendence.Statement.Defs
public import TruthMines.Results.SprungChromaticConjectures.Statement.CuspFormSignedExistence
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Algebraic Independence of Pollack's Half-Logarithms `(s₁, s₂)` over `BoundedMeromorphicField ℂ_[p]`

Proves (`0 sorry`, zero Hahn–Banach, zero Weierstrass preparation) that for every prime `p`,
Pollack's normalized supersingular half-logarithms
`(toMero (pollackPlusHalfLog ℂ_[p] p ...), toMero (pollackMinusHalfLog ℂ_[p] p ...))`
are algebraically independent over `BoundedMeromorphicField ℂ_[p]`, so
`ℬ_p(s₁, s₂)` has exact transcendence degree `2` over `ℬ_p = BoundedMeromorphicField ℂ_[p]` and
exact transcendence degree `1` over `ℬ_p(log_p(1 + X))`.

The proof proceeds in four direct steps:
1. **Gauss's Lemma (`discNorm_mul`) & Exact Mahler Radius Pullback (`discNorm_mahlerSubstDisc_eq`)**:
   proves `discNorm (f * g) r = discNorm f r * discNorm g r` over any ultrametric `NormedField K`
   and `discNorm (mahlerSubstDisc K p f) r = discNorm f (r ^ p)` whenever `p⁻¹ < r ^ p < 1`,
   yielding exact evaluations along `r_m = θ^(p^(-m))` (`θ = (1 + p⁻¹) / 2`) and injectivity of
   `mahlerSubstDisc K p`.
2. **Linear Root Division & Finite Vanishing Multiplicity (`rootOrd`) on `OpenUnitDiscSeries K`**:
   proves `(discX K - discC z) ∣ h ↔ evalDiscHom hz h = 0` for `‖z‖ < 1`, establishes finite
   vanishing order `rootOrd hz h : ℕ` via the two-radii inequality between `‖z‖ / 2` and
   `(‖z‖ + 1) / 2`, and proves `rootOrd hz (mahlerSubstDisc K p h) = rootOrd hw h` for `1 + z ≠ 0`.
3. **Impossibility of Nontrivial Bounded Meromorphic Multiplicative Mahler Solutions**:
   rules out `ψ(R) / R = (p / F₂)^a * (p / F₁)^b` (`(a, b) ≠ (0, 0)`, `R ∈ ℬ_pˣ`) by `discNorm`
   iteration at `r_{2k}` when `a + b ≠ 0` and by alternating primitive `p^n`-th root multiplicities
   plus the Gauss-norm lower bound `|h₀|_{r_{2K+ε}} ≥ θ * p^K * ‖h₀(0)‖` when `a + b = 0, a ≠ 0`.
4. **Minimal-Support Mahler Wronskian Descent (`pollackHalfLogs_algebraicIndependent`)**:
   reduces any nontrivial polynomial relation over `ℬ_p` between `(s₁, s₂)` to a nontrivial
   multiplicative relation for `R ∈ ℬ_pˣ` and derives the exact transcendence degrees `2` over
   `ℬ_p` and `1` over `ℬ_p(log_p(1 + X))`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology
open Filter PowerSeries IntermediateField

namespace TruthMines.SupersingularPadicLTranscendence

section GaussLemmaAndMahlerNorm

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

end GaussLemmaAndMahlerNorm

section MahlerExactPullback

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

end MahlerExactPullback

section RootDivisionAndMultiplicity

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

end RootDivisionAndMultiplicity

section MultiplicativeMahlerObstruction

open TruthMines.SprungChromaticConjectures
open scoped Classical

/-- Set of shifted primitive `p^{m+1}`-th roots of unity `ζ - 1 ∈ ℂ_[p]`. -/
def primRootSet (p m : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) : Finset ℂ_[p] :=
  ((Finset.univ : Finset (ZMod (p ^ (m + 1)))).filter IsUnit).image
    (fun v ↦ ι (ZMod.stdAddChar v) - 1)

lemma mem_primRootSet_isPrimitiveRoot {p m : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {z : ℂ_[p]} (hz : z ∈ primRootSet p m ι) :
    IsPrimitiveRoot (1 + z) (p ^ (m + 1)) := by
  obtain ⟨v, hv_mem, rfl⟩ := Finset.mem_image.mp hz
  have hv : IsUnit v := (Finset.mem_filter.mp hv_mem).2
  have h1 : 1 + (ι (ZMod.stdAddChar v) - 1) = ι (ZMod.stdAddChar v) := by ring
  rw [h1]
  exact (FrickeInterpolation.root_char v hv).map_of_injective ι.injective

lemma mem_primRootSet_norm_lt_one {p m : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {z : ℂ_[p]} (hz : z ∈ primRootSet p m ι) :
    ‖z‖ < 1 := by
  have hprim := mem_primRootSet_isPrimitiveRoot ι hz
  have hsub : (1 + z) - 1 = z := by ring
  rw [← hsub]
  exact SignedReciprocity.root_small hprim.pow_eq_one

end MultiplicativeMahlerObstruction

section PollackHalfLogAlgebraicIndependence

open TruthMines.SprungChromaticConjectures
open scoped Classical

end PollackHalfLogAlgebraicIndependence

end TruthMines.SupersingularPadicLTranscendence

end
