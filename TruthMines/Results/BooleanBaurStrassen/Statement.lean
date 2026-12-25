module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Statements for the Complexity Classification of the Boolean Baur–Strassen Problem Over `𝔽₂`

Baur and Strassen (1983) proved that for formal polynomials computed by arithmetic circuits over
any field `K`, the gradient `∇F = (∂F/∂z₁, …, ∂F/∂zₙ)` requires at most `3×` as many nonscalar
multiplications and `5×` total circuit gates as `F`. Over the Boolean domain `𝔽₂ⁿ`, where circuits
exploit Frobenius idempotence `w² = w` and the discrete Boolean gradient is
`(∇F(z))ᵢ = F(z + eᵢ) + F(z)` (`= ∂F_ANF / ∂zᵢ`), this module states the complexity classification
of the Boolean Baur–Strassen problem across multiplicative `{∧, ⊕, 1}`-circuits (`XorAndCircuit`),
unrestricted fan-in-two full-basis `B₂`-circuits (`FullBinaryCircuit`), semantically linear-`y`
split circuits, and symmetric matrix-vector diagonal extraction (`SymDiag`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.BooleanBaurStrassen

/-! ## Circuit Models and Discrete Boolean Gradient Over `𝔽₂` -/

/-- An affine form over `𝔽₂` on `w` wires, representing an unbounded-fan-in `XOR` plus constant. -/
structure AffineForm (w : ℕ) where
  coeffs : Fin w → ZMod 2
  const : ZMod 2

/-- Evaluate an `AffineForm` on wire values `vals : Fin w → ZMod 2`. -/
def AffineForm.eval {w : ℕ} (a : AffineForm w) (vals : Fin w → ZMod 2) : ZMod 2 :=
  (∑ i : Fin w, a.coeffs i * vals i) + a.const

/-- Unrestricted acyclic `{∧, ⊕, 1}`-circuit on `n` inputs and `m` outputs with `numGates`
fan-in-two `AND` gates and free unbounded-fan-in `XOR`/constant combinations. -/
structure XorAndCircuit (n m : ℕ) where
  numGates : ℕ
  left : (idx : Fin numGates) → AffineForm (n + idx.val)
  right : (idx : Fin numGates) → AffineForm (n + idx.val)
  outputs : Fin m → AffineForm (n + numGates)

namespace XorAndCircuit

/-- Prefix wire evaluation through the first `t ≤ C.numGates` `AND` gates. -/
def prefixEval {n m : ℕ} (C : XorAndCircuit n m) (x : Fin n → ZMod 2) :
    (t : ℕ) → t ≤ C.numGates → Fin (n + t) → ZMod 2
  | 0, _, w => x ⟨w.val, by omega⟩
  | t + 1, ht, w =>
      let prev := C.prefixEval x t (Nat.le_of_succ_le ht)
      if hw : w.val < n + t then
        prev ⟨w.val, hw⟩
      else
        let idx : Fin C.numGates := ⟨t, ht⟩
        (C.left idx).eval prev * (C.right idx).eval prev

/-- Wire evaluation across all `n + C.numGates` wires. -/
def wireEval {n m : ℕ} (C : XorAndCircuit n m) (x : Fin n → ZMod 2) :
    Fin (n + C.numGates) → ZMod 2 :=
  C.prefixEval x C.numGates le_rfl

/-- Multi-output Boolean map `(Fin n → ZMod 2) → Fin m → ZMod 2` computed by `C`. -/
def eval {n m : ℕ} (C : XorAndCircuit n m) (x : Fin n → ZMod 2) (j : Fin m) : ZMod 2 :=
  (C.outputs j).eval (C.wireEval x)

end XorAndCircuit

/-- `MCLe G s` holds when `G : 𝔽₂ⁿ → 𝔽₂ᵐ` is computed by an `{∧, ⊕, 1}`-circuit with `≤ s`
fan-in-two `AND` gates. -/
def MCLe {n m : ℕ} (G : (Fin n → ZMod 2) → Fin m → ZMod 2) (s : ℕ) : Prop :=
  ∃ C : XorAndCircuit n m, C.numGates ≤ s ∧ ∀ x, C.eval x = G x

/-- Single-output multiplicative complexity bound `C_∧(f) ≤ s`. -/
def MCLe1 {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (s : ℕ) : Prop :=
  MCLe (fun x (_ : Fin 1) => f x) s

/-- Exact multi-output multiplicative complexity `C_∧(G) = s`. -/
def HasExactMC {n m : ℕ} (G : (Fin n → ZMod 2) → Fin m → ZMod 2) (s : ℕ) : Prop :=
  MCLe G s ∧ ∀ s' < s, ¬ MCLe G s'

/-- Exact single-output multiplicative complexity `C_∧(f) = s`. -/
def HasExactMC1 {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (s : ℕ) : Prop :=
  HasExactMC (fun x (_ : Fin 1) => f x) s

/-- A fan-in-two binary Boolean gate over the full sixteen-operation basis `B₂` at topological
index `idx`, reading two earlier wires in `Fin (n + idx)`. -/
structure FullBinaryGate (n idx : ℕ) where
  op : ZMod 2 → ZMod 2 → ZMod 2
  left : Fin (n + idx)
  right : Fin (n + idx)

/-- An output pin of a `B₂`-circuit on `wCount` wires: either a constant bit or a wire reference. -/
inductive OutputPin (wCount : ℕ) : Type
  | constBit (b : ZMod 2) : OutputPin wCount
  | wire (w : Fin wCount) : OutputPin wCount

/-- Unrestricted fan-in-two Boolean circuit over the full binary basis `B₂` on `n` inputs and
`m` outputs with `numGates` binary gates. -/
structure FullBinaryCircuit (n m : ℕ) where
  numGates : ℕ
  gates : (idx : Fin numGates) → FullBinaryGate n idx.val
  outputs : Fin m → OutputPin (n + numGates)

namespace FullBinaryCircuit

/-- Prefix wire evaluation through the first `t ≤ C.numGates` binary gates. -/
def prefixEval {n m : ℕ} (C : FullBinaryCircuit n m) (x : Fin n → ZMod 2) :
    (t : ℕ) → t ≤ C.numGates → Fin (n + t) → ZMod 2
  | 0, _, w => x ⟨w.val, by omega⟩
  | t + 1, ht, w =>
      let prev := C.prefixEval x t (Nat.le_of_succ_le ht)
      if hw : w.val < n + t then
        prev ⟨w.val, hw⟩
      else
        let g := C.gates ⟨t, ht⟩
        g.op (prev g.left) (prev g.right)

/-- Wire evaluation across all `n + C.numGates` wires. -/
def wireEval {n m : ℕ} (C : FullBinaryCircuit n m) (x : Fin n → ZMod 2) :
    Fin (n + C.numGates) → ZMod 2 :=
  C.prefixEval x C.numGates le_rfl

/-- Multi-output Boolean map `(Fin n → ZMod 2) → Fin m → ZMod 2` computed by `C`. -/
def eval {n m : ℕ} (C : FullBinaryCircuit n m) (x : Fin n → ZMod 2) (j : Fin m) : ZMod 2 :=
  match C.outputs j with
  | OutputPin.constBit b => b
  | OutputPin.wire w => C.wireEval x w

end FullBinaryCircuit

/-- `B2Le G s` holds when `G : 𝔽₂ⁿ → 𝔽₂ᵐ` is computed by an unrestricted fan-in-two `B₂`-circuit
with `≤ s` binary gates. -/
def B2Le {n m : ℕ} (G : (Fin n → ZMod 2) → Fin m → ZMod 2) (s : ℕ) : Prop :=
  ∃ C : FullBinaryCircuit n m, C.numGates ≤ s ∧ ∀ x, C.eval x = G x

/-- Single-output full-basis `B₂` circuit complexity bound `C_{B₂}(f) ≤ s`. -/
def B2Le1 {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (s : ℕ) : Prop :=
  B2Le (fun x (_ : Fin 1) => f x) s

/-- Discrete Boolean gradient `(∇f(z))ᵢ = f(z + eᵢ) + f(z)` (`= ∂f_ANF / ∂zᵢ` over `𝔽₂`). -/
def boolGrad {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin n → ZMod 2) (i : Fin n) : ZMod 2 :=
  f (z + Pi.single i 1) + f z

/-! ## Explicit Witness Families and Split-Input / Formal-`y` Structure -/

/-- `j`-th binary bit of `i + 1` in `𝔽₂`, enumerating all `2^{s+1} - 1` nonzero vectors of
`𝔽₂^{s+1}` as `i` ranges over `Fin (2 ^ (s + 1) - 1)`. -/
def simplexBit (i j : ℕ) : ZMod 2 :=
  if Nat.testBit (i + 1) j then 1 else 0

/-- Explicit Simplex-`AND` Boolean function `F_s : 𝔽₂^{2^{s+1}-1} → 𝔽₂` defined as the conjunction
of all `s + 1` coordinate hyperplanes over the `2^{s+1} - 1` nonzero vectors of `𝔽₂^{s+1}`. -/
def simplexAnd (s : ℕ) (z : Fin (2 ^ (s + 1) - 1) → ZMod 2) : ZMod 2 :=
  ∏ j : Fin (s + 1), ∑ i : Fin (2 ^ (s + 1) - 1), simplexBit i.val j.val * z i

/-- Polynomial-input-length (`N = 2k + k²`) biclique Boolean function
`F_k(x, x', y) = (∑_a x_a (∑_b y_{a,b})) · (∑_b x'_b (∑_a y_{a,b}))`. -/
def bicliqueQuartic (k : ℕ) (z : Fin (k + k + k * k) → ZMod 2) : ZMod 2 :=
  (∑ a : Fin k, z ⟨a.val, by omega⟩ *
      ∑ b : Fin k, z ⟨k + k + a.val * k + b.val, by nlinarith [a.isLt, b.isLt]⟩) *
  (∑ b : Fin k, z ⟨k + b.val, by omega⟩ *
      ∑ a : Fin k, z ⟨k + k + a.val * k + b.val, by nlinarith [a.isLt, b.isLt]⟩)

/-- `q × q` Boolean matrix multiplication over `𝔽₂`, `(A, B) ↦ A · B`, encoded on `2q²` inputs
and `q²` outputs via `finProdFinEquiv : Fin q × Fin q ≃ Fin (q * q)`. -/
def boolMatMul (q : ℕ) (z : Fin (q * q + q * q) → ZMod 2) : Fin (q * q) → ZMod 2 :=
  let A : Matrix (Fin q) (Fin q) (ZMod 2) :=
    fun i k => z (Fin.castAdd (q * q) (finProdFinEquiv (i, k)))
  let B : Matrix (Fin q) (Fin q) (ZMod 2) :=
    fun k j => z (Fin.natAdd (q * q) (finProdFinEquiv (k, j)))
  fun ij =>
    let p := finProdFinEquiv.symm ij
    (A * B) p.1 p.2

/-- Left projection `Fin (n + m) → ZMod 2` onto `x : Fin n → ZMod 2`. -/
def splitLeft {n m : ℕ} (z : Fin (n + m) → ZMod 2) (i : Fin n) : ZMod 2 :=
  z (Fin.castAdd m i)

/-- Right projection `Fin (n + m) → ZMod 2` onto `y : Fin m → ZMod 2`. -/
def splitRight {n m : ℕ} (z : Fin (n + m) → ZMod 2) (j : Fin m) : ZMod 2 :=
  z (Fin.natAdd n j)

namespace XorAndCircuit

/-- Prefix wire evaluation of `C : XorAndCircuit (n + m) k` in `MvPolynomial (Fin m) (ZMod 2)`
before reducing `yⱼ² ↦ yⱼ`, fixing `x : Fin n → ZMod 2` and treating `y : Fin m` as formal
indeterminates `X j`. -/
noncomputable def formalYPrefixEval {n m k : ℕ} (C : XorAndCircuit (n + m) k)
    (x : Fin n → ZMod 2) :
    (t : ℕ) → t ≤ C.numGates → Fin (n + m + t) → MvPolynomial (Fin m) (ZMod 2)
  | 0, _, w =>
      if hw : w.val < n then
        MvPolynomial.C (x ⟨w.val, hw⟩)
      else
        MvPolynomial.X ⟨w.val - n, by omega⟩
  | t + 1, ht, w =>
      let prev := C.formalYPrefixEval x t (Nat.le_of_succ_le ht)
      if hw : w.val < n + m + t then
        prev ⟨w.val, hw⟩
      else
        let idx : Fin C.numGates := ⟨t, ht⟩
        ((∑ i : Fin (n + m + t), MvPolynomial.C ((C.left idx).coeffs i) * prev i) +
          MvPolynomial.C (C.left idx).const) *
        ((∑ i : Fin (n + m + t), MvPolynomial.C ((C.right idx).coeffs i) * prev i) +
          MvPolynomial.C (C.right idx).const)

/-- Formal polynomial in `𝔽₂[y₁, …, yₘ]` computed at output `j : Fin k` of `C` for fixed `x`. -/
noncomputable def formalYPoly {n m k : ℕ} (C : XorAndCircuit (n + m) k)
    (x : Fin n → ZMod 2) (j : Fin k) : MvPolynomial (Fin m) (ZMod 2) :=
  let wires := C.formalYPrefixEval x C.numGates le_rfl
  (∑ i : Fin (n + m + C.numGates), MvPolynomial.C ((C.outputs j).coeffs i) * wires i) +
    MvPolynomial.C (C.outputs j).const

/-- `C` has formal `y`-degree `≤ d` when its formal output polynomials in `𝔽₂[y₁, …, yₘ]`
before Boolean reduction `yⱼ² = yⱼ` have total degree `≤ d` for every `x ∈ 𝔽₂ⁿ`. -/
def HasFormalYDegreeLe {n m k : ℕ} (C : XorAndCircuit (n + m) k) (d : ℕ) : Prop :=
  ∀ (x : Fin n → ZMod 2) (j : Fin k), (C.formalYPoly x j).totalDegree ≤ d

end XorAndCircuit

/-- Semantically linear-`y` Boolean Baur–Strassen principle: `C_∧(G₁, …, Gₘ) ≤ c · C_∧(F)` for
every `F(x, y) = G₀(x) + ∑ⱼ yⱼ Gⱼ(x)`. -/
def LinearYBaurStrassen : Prop :=
  ∃ c : ℕ, ∀ (n m s : ℕ)
    (G0 : (Fin n → ZMod 2) → ZMod 2)
    (G : (Fin n → ZMod 2) → Fin m → ZMod 2),
    MCLe1 (fun z => G0 (splitLeft z) + ∑ j : Fin m, splitRight z j * G (splitLeft z) j) s →
    MCLe G (c * s)

/-- Boolean Transposition Principle: `C_∧(G₁, …, Gₘ) ≤ c · C_∧(∑ⱼ yⱼ Gⱼ(x))`. -/
def BooleanTranspositionPrinciple : Prop :=
  ∃ c : ℕ, ∀ (n m s : ℕ)
    (G : (Fin n → ZMod 2) → Fin m → ZMod 2),
    MCLe1 (fun z => ∑ j : Fin m, splitRight z j * G (splitLeft z) j) s →
    MCLe G (c * s)

/-- Semantic symmetric matrix-vector diagonal extraction (`SymDiag`): `C_∧(diag(W(x))) ≤ c · s`
for every `s`-`AND` circuit computing `(x, y) ↦ W(x) y` with `W(x) ∈ Symₘ(𝔽₂)` (`m` unrestricted). -/
def SemanticSymDiagPrinciple : Prop :=
  ∃ c : ℕ, ∀ (n m s : ℕ)
    (W : (Fin n → ZMod 2) → Matrix (Fin m) (Fin m) (ZMod 2)),
    (∀ x, (W x).IsSymm) →
    MCLe (fun z => (W (splitLeft z)).mulVec (splitRight z)) s →
    MCLe (fun x => Matrix.diag (W x)) (c * s)

/-- Bilinear symmetric matrix-vector diagonal extraction (`SymDiag`): `C_∧(diag(W(x))) ≤ c · s`
for every `s`-`AND` circuit formally of `y`-degree `≤ 1` computing `(x, y) ↦ W(x) y` with
`W(x) ∈ Symₘ(𝔽₂)` (`m` unrestricted). -/
def BilinearSymDiagPrinciple : Prop :=
  ∃ c : ℕ, ∀ (n m : ℕ)
    (W : (Fin n → ZMod 2) → Matrix (Fin m) (Fin m) (ZMod 2))
    (C : XorAndCircuit (n + m) m),
    (∀ x, (W x).IsSymm) →
    C.HasFormalYDegreeLe 1 →
    (∀ x y, C.eval (Fin.addCases x y) = (W x).mulVec y) →
    MCLe (fun x => Matrix.diag (W x)) (c * C.numGates)

/-- Formal-`y`-degree-`≤ d` semantically linear-`y` Boolean Baur–Strassen principle. -/
def FormalDegLinearYBaurStrassen (d : ℕ) : Prop :=
  ∃ c : ℕ, ∀ (n m : ℕ)
    (G0 : (Fin n → ZMod 2) → ZMod 2)
    (G : (Fin n → ZMod 2) → Fin m → ZMod 2)
    (C : XorAndCircuit (n + m) 1),
    C.HasFormalYDegreeLe d →
    (∀ x y, C.eval (Fin.addCases x y) 0 = G0 x + ∑ j : Fin m, y j * G x j) →
    MCLe G (c * C.numGates)

/-- A `k`-query adaptive black-box matrix-vector probing tree querying `y ↦ W y` on `W ∈ 𝔽₂^{m×m}`
and outputting a candidate diagonal in `𝔽₂ᵐ`. -/
inductive MatVecQueryTree (m : ℕ) : ℕ → Type
  | leaf (guess : Fin m → ZMod 2) : MatVecQueryTree m 0
  | query {k : ℕ} (probe : Fin m → ZMod 2)
      (next : (Fin m → ZMod 2) → MatVecQueryTree m k) : MatVecQueryTree m (k + 1)

/-- Execute a `k`-query adaptive matrix-vector probing tree against `W : Matrix (Fin m) (Fin m) 𝔽₂`. -/
def MatVecQueryTree.run {m : ℕ} : {k : ℕ} → MatVecQueryTree m k →
    Matrix (Fin m) (Fin m) (ZMod 2) → (Fin m → ZMod 2)
  | 0, MatVecQueryTree.leaf guess, _ => guess
  | _ + 1, MatVecQueryTree.query probe next, W => (next (W.mulVec probe)).run W

/-! ## Claims -/

/-- **Universal Exponential Upper Bound for Multiplicative Boolean Gradients**:
Every `f : 𝔽₂ⁿ → 𝔽₂` with `C_∧(f) ≤ s` satisfies `C_∧(∇f) ≤ 2^{2s} - 2s - 1`. -/
def Claim.grad_mc_universal_upper : Prop :=
  ∀ (n s : ℕ) (f : (Fin n → ZMod 2) → ZMod 2),
    MCLe1 f s → MCLe (boolGrad f) (2 ^ (2 * s) - 2 * s - 1)

/-- **Pinpoint Exponential Refutation of Multiplicative Boolean Baur–Strassen**:
For every `s ≥ 1`, `simplexAnd s : 𝔽₂^{2^{s+1}-1} → 𝔽₂` has exact multiplicative complexity
`C_∧(F_s) = s`, whereas its discrete gradient has exact multiplicative complexity
`C_∧(∇F_s) = 2^{s+1} - s - 3 = Θ(2^s)`. -/
def Claim.simplex_and_pinpoint_exponential_separation : Prop :=
  ∀ s : ℕ, 1 ≤ s →
    HasExactMC1 (simplexAnd s) s ∧
    HasExactMC (boolGrad (simplexAnd s)) (2 ^ (s + 1) - s - 3)

/-- **Polynomial-Input-Length Quadratic Separation for Multiplicative Boolean Gradients**:
For every `k ≥ 1`, on `N = 2k + k²` inputs, `bicliqueQuartic k` satisfies `C_∧(F_k) ≤ 2k + 1`
while `C_∧(∇F_k) ≥ k²`. -/
def Claim.poly_input_quadratic_grad_separation : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    MCLe1 (bicliqueQuartic k) (2 * k + 1) ∧
    ∀ s : ℕ, MCLe (boolGrad (bicliqueQuartic k)) s → k ^ 2 ≤ s

/-- **Quadratic Boolean Matrix Multiplication (`O(q²)`) Barrier for Full-Basis `B₂` Baur–Strassen**:
If `C_{B₂}(∇f) ≤ c · C_{B₂}(f)` holds for all Boolean functions `f`, then `q × q` Boolean matrix
multiplication over `𝔽₂` has quadratic full-basis circuit complexity `C_{B₂}(A · B) = O(q²)`. -/
def Claim.b2_baur_strassen_implies_quadratic_matmul : Prop :=
  ∀ c : ℕ,
    (∀ (n s : ℕ) (f : (Fin n → ZMod 2) → ZMod 2),
      B2Le1 f s → B2Le (boolGrad f) (c * s)) →
    ∃ C0 : ℕ, ∀ q : ℕ, 1 ≤ q → B2Le (boolMatMul q) (C0 * q ^ 2)

/-- **Quadratic Boolean Matrix Multiplication (`O(q²)`) Barrier for Additive-`N` Multiplicative
Baur–Strassen**: If `C_∧(∇f) ≤ c · (C_∧(f) + n)` holds for all `f : 𝔽₂ⁿ → 𝔽₂`, then `q × q`
Boolean matrix multiplication over `𝔽₂` satisfies `C_∧(A · B) = O(q²)`. -/
def Claim.mc_additive_baur_strassen_implies_quadratic_matmul : Prop :=
  ∀ c : ℕ,
    (∀ (n s : ℕ) (f : (Fin n → ZMod 2) → ZMod 2),
      MCLe1 f s → MCLe (boolGrad f) (c * (s + n))) →
    ∃ C0 : ℕ, ∀ q : ℕ, 1 ≤ q → MCLe (boolMatMul q) (C0 * q ^ 2)

/-- **Unconditional Formal-Linear-`y` Boolean Baur–Strassen (`3×` Multiplicative Bound)**:
Every circuit of formal `y`-degree `≤ 1` computing `G₀(x) + ∑ⱼ yⱼ Gⱼ(x)` admits extraction of
`(G₁, …, Gₘ)` in `≤ 3 · s` `AND` gates (`FormalDegLinearYBaurStrassen 1`). -/
def Claim.formal_linear_y_baur_strassen_unconditional : Prop :=
  FormalDegLinearYBaurStrassen 1

/-- **Semantically Linear-`y` Boolean Baur–Strassen & `SymDiag` Equivalence Hierarchy**:
1. `LinearYBaurStrassen ↔ BooleanTranspositionPrinciple`;
2. `BilinearSymDiagPrinciple ↔ FormalDegLinearYBaurStrassen 2` (`m`-free via output-rank
   palindrome compression);
3. `LinearYBaurStrassen → SemanticSymDiagPrinciple`,
   `SemanticSymDiagPrinciple → FormalDegLinearYBaurStrassen 3` (Lucas formal-cubic reduction),
   and `FormalDegLinearYBaurStrassen 3 → BilinearSymDiagPrinciple`. -/
def Claim.linear_y_baur_strassen_symDiag_hierarchy : Prop :=
  (LinearYBaurStrassen ↔ BooleanTranspositionPrinciple) ∧
  (BilinearSymDiagPrinciple ↔ FormalDegLinearYBaurStrassen 2) ∧
  (LinearYBaurStrassen → SemanticSymDiagPrinciple) ∧
  (SemanticSymDiagPrinciple → FormalDegLinearYBaurStrassen 3) ∧
  (FormalDegLinearYBaurStrassen 3 → BilinearSymDiagPrinciple)

/-- **Adaptive Black-Box Matrix-Vector Query Exponential Barrier & Hutchinson `1/4`-Blindness**:
1. Every `k`-query (`k ≤ m`) adaptive matrix-vector tree `T` querying `y ↦ W y` recovers
   `diag(W)` on at most a `2^{-(m-k)}` fraction of `W ∈ Symₘ(𝔽₂)`;
2. Every `< m`-query deterministic adaptive tree fails even under the rank-`≤ 1` promise;
3. For uniform `y ∈ 𝔽₂ᵐ`, the Hutchinson coordinate `yᵢ (W y)ᵢ` equals `1` with probability
   exact `1/4` (independent of `Wᵢᵢ`) whenever row `i` of `W ∈ Symₘ(𝔽₂)` has a nonzero
   off-diagonal entry. -/
def Claim.symDiag_adaptive_query_exponential_barrier : Prop :=
  (∀ (m k : ℕ), k ≤ m → ∀ T : MatVecQueryTree m k,
    2 ^ (m - k) *
      (Finset.univ.filter fun W : Matrix (Fin m) (Fin m) (ZMod 2) =>
        W.IsSymm ∧ T.run W = Matrix.diag W).card ≤
      (Finset.univ.filter fun W : Matrix (Fin m) (Fin m) (ZMod 2) => W.IsSymm).card) ∧
  (∀ (m k : ℕ), k < m → ∀ T : MatVecQueryTree m k,
    ∃ W : Matrix (Fin m) (Fin m) (ZMod 2),
      W.IsSymm ∧ W.rank ≤ 1 ∧ T.run W ≠ Matrix.diag W) ∧
  (∀ (m : ℕ) (W : Matrix (Fin m) (Fin m) (ZMod 2)) (i : Fin m),
    W.IsSymm → (∃ j : Fin m, j ≠ i ∧ W i j ≠ 0) →
    4 * (Finset.univ.filter fun y : Fin m → ZMod 2 => y i * W.mulVec y i = 1).card = 2 ^ m)

/-- **Characteristic-2 Nyström–Frobenius Identity & `m`-Free Bounded-Rank `SymDiag` Compilation**:
1. Whenever `W ∈ Symₘ(𝔽₂)` and `Y ∈ 𝔽₂^{m×k}` satisfy `rk(Yᵀ W Y) = rk(W)`, `G := Yᵀ W Y` admits
   a symmetric reflexive generalized inverse `G⁺ ∈ Symₖ(𝔽₂)` such that
   `W = (W Y) G⁺ (W Y)ᵀ` and `diag(W) = (W Y) · diag(G⁺)`;
2. For `rk(W) ≤ r` and `t ≥ 1`, fewer than a `2^{-t}` fraction of `Y ∈ 𝔽₂^{m×(r+t)}` fail
   `rk(Yᵀ W Y) = rk(W)`;
3. Every `s`-`AND` symmetric family `W : 𝔽₂ⁿ → Symₘ(𝔽₂)` with `max_x rk(W(x)) ≤ r` compiles
   independently of `m` to `(a)` an `{∧, ⊕, 1}`-circuit of `≤ 2(2r + t)s + (2r + t + 3)³` `AND`
   gates failing on `< 2^{-t}` of inputs (`t ≥ 1`), and `(b)` an exact deterministic circuit with
   `C_∧(diag(W(x))) ≤ 2(2r + n + 1)s + (2r + n + 4)³`. -/
def Claim.nystrom_frobenius_symDiag_compilation : Prop :=
  (∀ (m k : ℕ) (W : Matrix (Fin m) (Fin m) (ZMod 2)) (Y : Matrix (Fin m) (Fin k) (ZMod 2)),
    W.IsSymm → (Y.transpose * W * Y).rank = W.rank →
    ∃ Gplus : Matrix (Fin k) (Fin k) (ZMod 2),
      Gplus.IsSymm ∧
      (Y.transpose * W * Y) * Gplus * (Y.transpose * W * Y) = (Y.transpose * W * Y) ∧
      Gplus * (Y.transpose * W * Y) * Gplus = Gplus ∧
      W = (W * Y) * Gplus * (W * Y).transpose ∧
      Matrix.diag W = (W * Y).mulVec (Matrix.diag Gplus)) ∧
  (∀ (m r t : ℕ), 1 ≤ t → ∀ W : Matrix (Fin m) (Fin m) (ZMod 2),
    W.IsSymm → W.rank ≤ r →
    2 ^ t *
      (Finset.univ.filter fun Y : Matrix (Fin m) (Fin (r + t)) (ZMod 2) =>
        (Y.transpose * W * Y).rank ≠ W.rank).card <
      Fintype.card (Matrix (Fin m) (Fin (r + t)) (ZMod 2))) ∧
  (∀ (n m r s : ℕ) (W : (Fin n → ZMod 2) → Matrix (Fin m) (Fin m) (ZMod 2)),
    (∀ x, (W x).IsSymm) → (∀ x, (W x).rank ≤ r) →
    MCLe (fun z => (W (splitLeft z)).mulVec (splitRight z)) s →
    (∀ t : ℕ, 1 ≤ t →
      ∃ Cdiag : XorAndCircuit n m,
        Cdiag.numGates ≤ 2 * (2 * r + t) * s + (2 * r + t + 3) ^ 3 ∧
        2 ^ t *
          (Finset.univ.filter fun x : Fin n → ZMod 2 =>
            Cdiag.eval x ≠ Matrix.diag (W x)).card < 2 ^ n) ∧
    MCLe (fun x => Matrix.diag (W x))
      (2 * (2 * r + n + 1) * s + (2 * r + n + 4) ^ 3))

end TruthMines.Results.BooleanBaurStrassen
