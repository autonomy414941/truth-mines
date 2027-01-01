module

public import Mathlib.Data.ZMod.Basic
public import TruthMines.Core.Probability.ProbabilisticPolynomials

/-!
# Statement: Full-Binary-Basis (`B₂`) Formula Probabilistic Degree and Super-Quadratic Depth-3 Reductions
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.FullBasisFormulaDegree

open MvPolynomial Finset Classical
open TruthMines.Core.Probability.ProbabilisticPolynomials

/-- A Boolean formula on `n` variables over the full binary basis `B₂` of all `16` binary
operations `Bool → Bool → Bool`. -/
inductive B2Formula (n : ℕ) : Type
  | lit (i : Fin n) (pos : Bool)
  | const (b : Bool)
  | gate (op : Bool → Bool → Bool) (F G : B2Formula n)

namespace B2Formula

variable {n : ℕ}

/-- Evaluation of a `B₂`-formula at an assignment `x : Fin n → Bool`. -/
def eval : B2Formula n → (Fin n → Bool) → Bool
  | lit i pos, x => if pos then x i else !(x i)
  | const b, _ => b
  | gate op F G, x => op (F.eval x) (G.eval x)

/-- Formula size: total number of leaves. -/
def size : B2Formula n → ℕ
  | lit _ _ => 1
  | const _ => 1
  | gate _ F G => F.size + G.size

end B2Formula

/-- Real `{±1}` character encoding of `Bool`: `false ↦ +1`, `true ↦ -1`, i.e. `(-1)^b`. -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

/-- Real `{±1}` additive character of `ZMod 2`: `0 ↦ +1`, `1 ↦ -1`. -/
def zmod2Sign (z : ZMod 2) : ℝ := if z.val = 0 then 1 else -1

/-- A weighted sum of `m` parity functions of low-degree `𝔽₂`-polynomials:
`x ↦ ∑_k weight_k · (-1)^{poly_k(x)}`, where each term is a `MOD₂ ∘ AND` subcircuit computing
`x ↦ (-1)^{q_k(x)}` over `ZMod 2` (a depth-3 `SUM ∘ MOD₂ ∘ AND` representation). -/
structure ParitySumApprox (n : ℕ) where
  m : ℕ
  weight : Fin m → ℝ
  poly : Fin m → MvPolynomial (Fin n) (ZMod 2)

namespace ParitySumApprox

variable {n : ℕ}

/-- Real `{±1}`-scale evaluation `∑_k weight_k · (-1)^{poly_k(x)}`. -/
noncomputable def eval (A : ParitySumApprox n) (x : Fin n → Bool) : ℝ :=
  ∑ k : Fin A.m, A.weight k *
    zmod2Sign (MvPolynomial.eval (fun i => bit (ZMod 2) (x i)) (A.poly k))

/-- Maximum bottom `𝔽₂`-polynomial total degree (`AND` fan-in) across all `m` terms. -/
noncomputable def maxDegree (A : ParitySumApprox n) : ℕ :=
  Finset.univ.sup fun k => (A.poly k).totalDegree

/-- Total `ℓ₁` weight `∑_k |weight_k|` of the top `SUM` gate. -/
noncomputable def l1Weight (A : ParitySumApprox n) : ℝ :=
  ∑ k : Fin A.m, |A.weight k|

/-- Uniform `{±1}`-scale approximation error at most `ε` across all `x ∈ {0, 1}^n`. -/
def Approximates (A : ParitySumApprox n) (f : (Fin n → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ x : Fin n → Bool, |A.eval x - boolSign (f x)| ≤ ε

end ParitySumApprox

/-- Normalized Walsh correlation `|𝔼_{x ∈ {0, 1}^n}[(-1)^{f(x)} (-1)^{q(x)}]|` between a Boolean
function `f` and an `𝔽₂`-polynomial `q`. -/
noncomputable def f2PolyCorrelation {n : ℕ} (f : (Fin n → Bool) → Bool)
    (q : MvPolynomial (Fin n) (ZMod 2)) : ℝ :=
  |(∑ x : Fin n → Bool,
      boolSign (f x) * zmod2Sign (MvPolynomial.eval (fun i => bit (ZMod 2) (x i)) q)) /
    (2 ^ n : ℝ)|

/-- Explicit sublinear saving exponent `γ(α) = (1 / 79 - α) / 200` for `0 ≤ α < 1 / 79`. -/
noncomputable def superquadSaving (α : ℝ) : ℝ :=
  (1 / 79 - α) / 200

/-- Explicit variable threshold `N₀(α)` above which all sublinear power savings hold. -/
noncomputable def superquadThreshold (α : ℝ) : ℕ :=
  let γ := superquadSaving α
  10 ^ 6 + ⌈(10000 / γ) ^ (1 / (90 * γ))⌉₊

/-- General-ring `2 · s^(14/15)` probabilistic degree for full-binary-basis (`B₂`) formulas. -/
def Claim.fullBasisFormulaFourteenFifteenthsProbabilisticDegree : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (F : B2Formula n),
    ∃ P : ProbPoly R n, P.Computes F.eval (1 / 1024) ∧
      (P.degree : ℝ) ≤ 2 * (F.size : ℝ) ^ (14 / 15 : ℝ)

/-- Sublinear probabilistic degree of full-binary-basis (`B₂`) formulas over every commutative
ring (`79 / 80` and unit-constant `99 / 100` baselines). -/
def Claim.fullBasisFormulaSublinearProbabilisticDegree : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (F : B2Formula n),
    (∃ P : ProbPoly R n, P.Computes F.eval (1 / 8) ∧
      (P.degree : ℝ) ≤ 2 ^ (1 / 8 : ℝ) * (F.size : ℝ) ^ (79 / 80 : ℝ)) ∧
    (∃ Q : ProbPoly R n, Q.Computes F.eval (1 / 3) ∧
      (Q.degree : ℝ) ≤ (F.size : ℝ) ^ (99 / 100 : ℝ))

/-- Unconditional super-quadratic `B₂`-formula depth-3 (`SUM ∘ MOD₂ ∘ AND`) reduction and
low-degree `𝔽₂`-polynomial Walsh correlation theorem (`0 ≤ α < 1 / 79`). -/
def Claim.superQuadraticFullBasisFormulaDepth3AndCorrelation : Prop :=
  ∀ (α : ℝ), 0 ≤ α → α < 1 / 79 →
    ∀ (n : ℕ), superquadThreshold α ≤ n →
      ∀ (F : B2Formula n), (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α) →
        let γ := superquadSaving α
        (∃ A : ParitySumApprox n,
          A.Approximates F.eval (1 / 3) ∧
          (A.m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
          (A.maxDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
          A.l1Weight ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ))) ∧
        (∃ q : MvPolynomial (Fin n) (ZMod 2),
          (q.totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
          (2 : ℝ) ^ (-((n : ℝ) ^ (1 - γ))) ≤ f2PolyCorrelation F.eval q)

end TruthMines.Results.FullBasisFormulaDegree
