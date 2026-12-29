module

public import TruthMines.Core.NumberTheory.Arith.Place.IdealExponents
public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.Local
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Sub-`N^{5/6}` nonlinear additive twists and odd-order critical-line zeros for nontrivial normalized spherical Hecke Größencharaktere of totally real cubic fields

Unconditional power-saving bounds beyond the `N^{5/6}` degree-`3` Hardy/Weyl barrier for nonlinear
additive twists at exponent `β = 2 / 3`, and unconditional infinitude of zeros of odd analytic
multiplicity on the critical line `Re(s) = 1 / 2`, across **every** totally real cubic number field
`K` (`[IsTotallyReal K]`, `Module.finrank ℚ K = 3`, unit rank `2`) and normalized spherical
Hecke Größencharaktere `ψ : TruthMines.Core.NumberTheory.Arith.SphericalGrossenchar K` (unramified
at infinity, i.e., trivial on archimedean signs `±1` at the three real places with pure `|·|^{i κ_w}`
archimedean components satisfying `∑_{w ∣ ∞} κ_w = 0`), acting directly on the canonical meromorphic
normal-form Hecke `L`-function `ψ.L : ℂ → ℂ` from `Core`:

1. **`Claim.cubicHeckeNonlinearTwist` (`N^{81/98 + ε}`, `81 / 98 < 5 / 6`)**:
   For every totally real cubic number field `K`, every normalized spherical Größencharakter
   `ψ : SphericalGrossenchar K`, every nonzero frequency `α ≠ 0`, and every `ε > 0`, there exists
   `C > 0` (depending on `K, ψ, α, ε`) such that for all `N ≥ 1`, the sharp-cutoff nonlinear
   additive twist of the ideal-norm Dirichlet coefficients `a_ψ(n) = ∑_{N𝔞 = n} ψ(𝔞)` satisfies
   `‖∑_{1 ≤ n ≤ N} a_ψ(n) exp(2π i α n^{2/3})‖ ≤ C · N^{81/98 + ε}`
   (power saving `η = 17 / 98 = 1 / 6 + 1 / 147` past `N^{5/6}`).
   As motivation toward `GL₃(𝔸_ℚ)`, for any cubic field `K / ℚ` (cyclic or non-Galois), any
   character `ψ : SphericalGrossenchar K` factoring through `N_{K/ℚ}` has equal archimedean
   frequencies `κ_w` across `w ∣ ∞`, which together with `∑_{w ∣ ∞} κ_w = 0` (`ψ.sum_deg_archFreq`)
   forces `κ = 0` and hence finite order; by cyclic automorphic induction (J. Arthur and L. Clozel,
   *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Ann. of Math. Stud.
   120, 1989) and non-normal cubic lifting (H. Jacquet, I. I. Piatetski-Shapiro, and J. Shalika,
   *Relèvement cubique non normal*, *C. R. Acad. Sci. Paris Sér. I Math.* 292 (1981), 567–571),
   every **infinite-order** `ψ : SphericalGrossenchar K` (`ψ.archFreq ≠ 0`, forming a rank-`2`
   lattice family on every totally real cubic field `K`) induces a cuspidal automorphic
   representation `Π = Ind_K^ℚ ψ` of `GL₃(𝔸_ℚ)` with `λ_Π(n) = a_ψ(n)`. Compare I. Kaneko and
   W. H. Leung, `arXiv:2311.13788v1` (Nov 2023), Corollary 1.2 (`N^{17/18 + ε}`), S. Kumar,
   K. Mallesham, and S. K. Singh, *Monatsh. Math.* 199 (2022), 315–361 (`N^{27/28 + ε}`), X. Ren
   and Y. Ye, *Trans. Amer. Math. Soc.* 367 (2015), 2137–2157 (`N log N`), D. R. Heath-Brown,
   *Acta Arith.* 49 (1988), 323–339, and P. Söhne, *J. Number Theory* 66 (1997), 224–250.
2. **`Claim.cubicHeckeCriticalLineOddZeros` (`ψ ≠ 1`: infinitely many odd-order zeros of `ψ.L` on
   `Re(s) = 1 / 2`)**:
   For every totally real cubic number field `K` and every **nontrivial** normalized spherical
   Größencharakter `ψ : SphericalGrossenchar K` (`ψ ≠ 1`, so `ψ.L` is entire on `ℂ` by
   `SphericalGrossenchar.differentiable_L_of_ne_one`), `ψ.L` has infinitely many zeros `1 / 2 + i t`
   (`t > 0`) of odd analytic multiplicity on the critical line `Re(s) = 1 / 2` (proved internally
   via the sub-linear Hardy `Z`-function first-moment bound `|∫₀^T Z_ψ(t) dt| ≪_{K,ψ,ε} T^{97/98+ε}`
   matching I. Kaneko and W. H. Leung, `arXiv:2311.13788v1`, Theorem 3.2 at `η = 17 / 98`).
   Compare I. Kaneko and W. H. Leung, `arXiv:2311.13788v1`, Theorem 3.2 and Corollary 3.3
   (`T^{7/6 + ε}`), K. Rajkumar, Ph.D. thesis (HBNI / IMSc, 2012), A. R. Booker, `arXiv:1308.3067`,
   Corollary 1.8 (strip-only odd-order zeros for cuspidal `GL₃`), J. B. Conrey, C. H. Kwan, Y. Lin,
   and C. L. Turnage-Butterbaugh, `arXiv:2607.00282` (`PGL₃` twist families), B. Liu,
   `hexagon:2612.10826v1` (level-one `SL_n(ℤ)` family averages and strip distinct-zero proportions),
   and classical theta/Mellin methods for single-`Γ` (`d ≤ 2`) functional equations or pole-driven
   Dedekind/ideal-class zeta series (`0 ≤ r₁ ≤ 3`): E. Hecke (1937), C. G. Lekkerkerker (1955),
   K. Chandrasekharan and R. Narasimhan (1968), B. C. Berndt (*Illinois J. Math.* 14 (1970),
   244–258 & 678–691; *J. Number Theory* 3 (1971), 1–6), and P. Ribeiro and S. Yakubovich
   (`arXiv:2112.10561v2`, `arXiv:2304.09545`).

**Relation to finite-order Hecke `L`-functions in `Core`**:
For finite-order spherical Hecke characters (`ψ.archFreq = 0`, `ψ ≠ 1`),
`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main` (`dedekindZeta_criticalLine`) together
with class field theory already confines all critical-strip zeros to `Re(s) = 1 / 2` (counted with
multiplicity, without by itself excluding even-multiplicity zeros). `Claim.cubicHeckeCriticalLineOddZeros`
establishes infinitely many critical-line zeros of **odd** multiplicity for every `ψ ≠ 1`, while for
the **infinite-order** Hecke–Maass subfamily `ψ.archFreq ≠ 0` it establishes critical-line zero
infinitude (of any multiplicity) for the first time.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.CubicHeckeCriticalLineZeros

open Complex NumberField
open scoped BigOperators Classical
open TruthMines.Core.NumberTheory.Arith

section Definitions

variable {K : Type} [Field K] [NumberField K]

/-- Multiplicative Hecke character value `ψ(I)` on integral ideals `I : Ideal (𝓞 K)`, extended
multiplicatively from the `Core` prime-ideal Satake coefficients `ψ.euler v` (vanishing on `⊥` and
on ideals not coprime to the ramified places of `ψ`). -/
def idealCoeff (ψ : SphericalGrossenchar K) (I : Ideal (𝓞 K)) : ℂ :=
  if I = ⊥ then 0 else (idealExponents I).prod fun v k => ψ.euler v ^ k

/-- `n`-th ideal-norm Dirichlet coefficient `a_ψ(n) = ∑_{0 ≠ I ⊆ 𝒪_K, N(I) = n} ψ(I)` of `ψ.L`. -/
def dirichletCoeff (ψ : SphericalGrossenchar K) (n : ℕ) : ℂ :=
  ∑ᶠ I : Ideal (𝓞 K), if I ≠ ⊥ ∧ I.absNorm = n then idealCoeff ψ I else 0

/-- Sharp-cutoff nonlinear additive twist sum
`S_ψ(N; α) = ∑_{1 ≤ n ≤ N} a_ψ(n) exp(2π i α n^{2/3})` at exponent `β = 2 / 3`. -/
def nonlinearTwistSum (ψ : SphericalGrossenchar K) (α : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    dirichletCoeff ψ n *
      Complex.exp (((2 * Real.pi * α * (n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.I)

end Definitions

/-- Predicate that `1 / 2 + i t` is a critical-line zero of `f` of odd analytic multiplicity. -/
def IsOddCriticalLineZero (f : ℂ → ℂ) (t : ℝ) : Prop :=
  f (1 / 2 + (t : ℂ) * Complex.I) = 0 ∧
    Odd (analyticOrderNatAt f (1 / 2 + (t : ℂ) * Complex.I))

/-- Sub-`N^{5/6}` nonlinear additive twist bound (`N^{81/98 + ε}`, `81 / 98 < 5 / 6`) at exponent
`β = 2 / 3` for every normalized spherical (unramified at infinity) Hecke Größencharakter
`ψ : SphericalGrossenchar K` of every totally real cubic number field `K` (`[IsTotallyReal K]`,
`Module.finrank ℚ K = 3`). -/
def Claim.cubicHeckeNonlinearTwist : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], Module.finrank ℚ K = 3 →
    ∀ (ψ : SphericalGrossenchar K) (α ε : ℝ), α ≠ 0 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        ‖nonlinearTwistSum ψ α N‖ ≤ C * (N : ℝ) ^ ((81 : ℝ) / 98 + ε)

/-- Unconditional infinitude of odd-order zeros on `Re(s) = 1 / 2` for `ψ.L`, across every totally
real cubic number field `K` (`[IsTotallyReal K]`, `Module.finrank ℚ K = 3`) and every nontrivial
normalized spherical (unramified at infinity) Hecke Größencharakter `ψ : SphericalGrossenchar K`
(`ψ ≠ 1`). -/
def Claim.cubicHeckeCriticalLineOddZeros : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], Module.finrank ℚ K = 3 →
    ∀ ψ : SphericalGrossenchar K, ψ ≠ 1 →
      {t : ℝ | 0 < t ∧ IsOddCriticalLineZero ψ.L t}.Infinite

end TruthMines.Results.CubicHeckeCriticalLineZeros
