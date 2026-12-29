module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TruthMines.Results.KrzyzUniformBound.Statement

/-!
# Statements for Krzyż's Eighth Coefficient (`n = 8`)

Declares the Taylor-coefficient, Laguerre/polynomial-completion, unit-root product, and dyadic
subdivision-tree vocabulary together with the four settled pure-kernel claims for `n = 8`.
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace TruthMines.Results.KrzyzEighthExact

open TruthMines.Results.KrzyzUniformBound (AtomicConfig atomicInner)

/-- Normalized `k`-th Taylor coefficient `g^{(k)}(0) / k!` of `g : ℂ → ℂ` at the origin. -/
noncomputable def taylorCoeff (g : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k g 0 / (k.factorial : ℂ)

def sqDiffCoeff {d r : ℕ} (L M : Fin r → Fin (d + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ s : Fin r, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
    if (i : ℕ) + (j : ℕ) = k then L s i * L s j - M s i * M s j else 0

noncomputable def pPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => -2 * x
  | k + 2, x =>
      ((2 * ((k + 1 : ℕ) : ℝ) - 2 * x) * pPoly (k + 1) x -
        (k : ℝ) * pPoly k x) / ((k + 2 : ℕ) : ℝ)

noncomputable def dPoly : ℕ → ℕ → ℝ → ℝ
  | 0, k, x => pPoly k x
  | l + 1, k, x => -dPoly l k x - 2 * ∑ j ∈ Finset.range k, dPoly l j x

/-- The degree-`n` unit-root product `B(z) = ∏_{j : Fin n} (1 - α_j z)`. -/
def bFun {n : ℕ} (α : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∏ j : Fin n, (1 - α j * z)

/-- The `k`-th Taylor coefficient `b_k` of `bFun α`. -/
noncomputable def bCoeff {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ :=
  taylorCoeff (bFun α) k

def KrzyzEighthBoundProp : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
      ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ ≤ 2 / Real.exp 1

noncomputable def genAtomicHerglotz {N : ℕ} (lam : Fin N → ℝ) (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin N, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z))

/-- General `N`-atom exponential `exp(-genAtomicHerglotz lam α z)`. -/
noncomputable def genAtomicInner {N : ℕ} (lam : Fin N → ℝ) (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-genAtomicHerglotz lam α z)

noncomputable def uToLam {N : ℕ} (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  (1 / 8 : ℝ) +
    ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ j), u k / ((N - k.1 : ℕ) : ℝ)

/-- Value of the rank-`rk` polynomial-completion majorant for `B_2(x)`. -/
noncomputable def b2PolyCompVal (x : ℝ) {rk : ℕ} (L M : Fin rk → Fin 9 → ℝ) : ℝ :=
  (∑ idx : Fin rk, ∑ i : Fin 9, ((L idx i) ^ 2 + (M idx i) ^ 2)) +
    Real.sqrt (∑ k ∈ Finset.range 9, (Real.exp (-x) * dPoly 2 k x - sqDiffCoeff L M k) ^ 2)

/-- Predicate asserting that `M` is a certified polynomial-completion upper bound on `B_2(x)`. -/
def B2UpperAt (x M : ℝ) : Prop :=
  ∃ (rk : ℕ) (L K : Fin rk → Fin 9 → ℝ), b2PolyCompVal x L K ≤ M

noncomputable def tOp (a b c : ℝ) : ℝ :=
  if c ≤ 0 ∨ c ≤ |a - b| then max a b
  else (a + b) / 2 + c / 4 + (a - b) ^ 2 / (4 * c)

noncomputable def elimCoords : ∀ (k : ℕ), ((Fin k → Bool) → ℝ) → (Fin k → ℝ) → ℝ
  | 0, val, _ => val Fin.elim0
  | k + 1, val, cs =>
      elimCoords k
        (fun η : Fin k → Bool =>
          tOp (val (Fin.cons false η)) (val (Fin.cons true η)) (cs 0))
        (fun i : Fin k => cs i.succ)

/-- Recursive midpoint-bisection tree over `[0, 7 / 2 - N / 8]^N`. -/
inductive SubdivTree (N : ℕ) where
  | split (j : Fin N) (left right : SubdivTree N)
  | empty
  | tail
  | interp (b : (Fin N → Bool) → ℝ) (M : Fin N → ℝ) (ρ : ℝ) (σ : Equiv.Perm (Fin N))

/-- Validity predicate for a `SubdivTree N` rooted at closed box `[a, a + w]` with target `< β`. -/
def SubdivTreeValid {N : ℕ} (a w : Fin N → ℝ) (β : ℝ) : SubdivTree N → Prop
  | .split j left right =>
      let hw := w j / 2
      SubdivTreeValid a (Function.update w j hw) β left ∧
        SubdivTreeValid (Function.update a j (a j + hw)) (Function.update w j hw) β right
  | .empty =>
      (N : ℝ) / 8 + (∑ j : Fin N, (a j + w j)) < (8 : ℝ) / N
  | .tail =>
      (7 / 2 : ℝ) ≤ (N : ℝ) / 8 + (∑ j : Fin N, a j)
  | .interp b M ρ σ =>
      (∀ j : Fin N, 0 ≤ M j) ∧
      (∀ (ε : Fin N → Bool) (α : Fin N → ℂ),
        (∀ r : Fin N, ‖α r‖ = 1) →
          ‖taylorCoeff (genAtomicInner (uToLam (fun j => a j + if ε j then w j else 0)) α) 8‖ ≤ b ε) ∧
      (∀ (j : Fin N) (x : ℝ),
        ((N - j.1 : ℕ) : ℝ) * uToLam a j ≤ x →
        x ≤ ((N - j.1 : ℕ) : ℝ) * uToLam (fun r => a r + w r) j →
          B2UpperAt x (M j)) ∧
      (let t0 : ℝ := (N : ℝ) / 8 + ∑ j : Fin N, a j
       let c : Fin N → ℝ := fun j => M j * (w j) ^ 2 / 2
       ρ * (if 0 ≤ ρ then (7 / 2 - t0) else ((8 : ℝ) / N - t0)) +
         elimCoords N
           (fun mask => b (mask ∘ σ.symm) - ρ * ∑ i : Fin N, if mask i then w (σ i) else 0)
           (c ∘ σ) < β)

/-- **Pure-Kernel Reduction of Krzyż's Eighth Coefficient (`n = 8`) to `4 ≤ N ≤ 7` Deficient
Atoms**: either `‖iteratedDeriv 8 f 0 / 8!‖ ≤ 2 / e` holds for every nonvanishing holomorphic
`f : 𝔻 → 𝔻`, or there exists a finite atomic Herglotz configuration with `4 ≤ N ≤ 7` distinct
unit-circle atoms, individual masses `m_j ≥ 1/8`, and total mass `8 / N ≤ ∑ m_j < 7 / 2` whose
eighth Taylor coefficient strictly exceeds `2 / e`. -/
def KrzyzEighthFourToSevenSupportDichotomy : Prop :=
  KrzyzEighthBoundProp ∨
    ∃ cfg : AtomicConfig,
      4 ≤ cfg.N ∧
      cfg.N ≤ 7 ∧
      (∀ j : Fin cfg.N, (1 / 8 : ℝ) ≤ cfg.mass j) ∧
      (8 : ℝ) / cfg.N ≤ (∑ j : Fin cfg.N, cfg.mass j) ∧
      (∑ j : Fin cfg.N, cfg.mass j) < 7 / 2 ∧
      2 / Real.exp 1 < ‖taylorCoeff (atomicInner cfg) 8‖

/-- Claim asserting `KrzyzEighthFourToSevenSupportDichotomy`. -/
def Claim.krzyzEighthFourToSevenSupportDichotomy_proved : Prop :=
  KrzyzEighthFourToSevenSupportDichotomy

/-- **Pure-Kernel Soundness of `4 ≤ N ≤ 7` Dyadic Laurent-SOS Subdivision Trees for Krzyż's
Eighth Coefficient**: existence of valid dyadic subdivision trees `SubdivTreeValid` at rational
threshold `7357 / 10000 < 2 / e` on `[0, 7/2 - N/8]^N` for `4 ≤ N ≤ 7` establishes
`‖iteratedDeriv 8 f 0 / 8!‖ ≤ 2 / e` for all nonvanishing holomorphic `f : 𝔻 → 𝔻`. -/
def KrzyzEighthFromFourToSevenSubdivTrees : Prop :=
  (∀ (N : ℕ), 4 ≤ N → N ≤ 7 →
    ∃ tree : SubdivTree N,
      SubdivTreeValid (fun _ : Fin N => 0)
        (fun _ : Fin N => (7 / 2 : ℝ) - (N : ℝ) / 8) (7357 / 10000) tree) →
    KrzyzEighthBoundProp

/-- Claim asserting `KrzyzEighthFromFourToSevenSubdivTrees`. -/
def Claim.krzyzEighthFromFourToSevenSubdivTrees_proved : Prop :=
  KrzyzEighthFromFourToSevenSubdivTrees

/-- **Agler–McCarthy Simple-Root Polynomial Entropy Bound at Degree Eight (`N = 8`)**:
every degree-8 polynomial `bFun α` with eight distinct unit-circle roots (`‖α j‖ = 1`,
`bCoeff α 8 = 1`) whose square `e^{-t} (bFun α)^2` matches the Taylor coefficients up to degree 8
of an 8-atom singular inner function satisfies `|a_8| ≤ 2 / e`. -/
def KrzyzEighthSimpleRootEntropyBound : Prop :=
  ∀ (α : Fin 8 → ℂ),
    Function.Injective α →
    (∀ j : Fin 8, ‖α j‖ = 1) →
    bCoeff α 8 = 1 →
    ∀ (lam : Fin 8 → ℝ),
      (∀ j : Fin 8, 0 ≤ lam j) →
      (∀ k ≤ 8,
        taylorCoeff
            (fun z => Complex.exp (-(∑ j : Fin 8, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z))))) k =
          taylorCoeff
            (fun z => ((Real.exp (-(∑ j : Fin 8, lam j)) : ℝ) : ℂ) * (bFun α z) ^ 2) k) →
      ‖taylorCoeff
          (fun z => Complex.exp (-(∑ j : Fin 8, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z))))) 8‖ ≤
        2 / Real.exp 1

/-- Claim asserting `KrzyzEighthSimpleRootEntropyBound`. -/
def Claim.krzyzEighthSimpleRootEntropyBound_proved : Prop :=
  KrzyzEighthSimpleRootEntropyBound

/-- **Pure-Kernel Exclusion of Three-Atom Stationary Configurations (`N = 3`) for `n = 8`**:
every three-atom Herglotz configuration (`cfg.N = 3`) satisfying the stationary mass bounds
`∀ j, 1/8 ≤ cfg.mass j` and `8/3 ≤ ∑ j, cfg.mass j` satisfies
`‖taylorCoeff (atomicInner cfg) 8‖ < 2 / e`. -/
def KrzyzEighthThreeAtomDeficientSupportBound : Prop :=
  ∀ (cfg : AtomicConfig),
    cfg.N = 3 →
    (∀ j : Fin cfg.N, (1 / 8 : ℝ) ≤ cfg.mass j) →
    (8 : ℝ) / cfg.N ≤ (∑ j : Fin cfg.N, cfg.mass j) →
      ‖taylorCoeff (atomicInner cfg) 8‖ < 2 / Real.exp 1

/-- Claim asserting `KrzyzEighthThreeAtomDeficientSupportBound`. -/
def Claim.krzyzEighthThreeAtomDeficientSupportBound_proved : Prop :=
  KrzyzEighthThreeAtomDeficientSupportBound

end TruthMines.Results.KrzyzEighthExact
