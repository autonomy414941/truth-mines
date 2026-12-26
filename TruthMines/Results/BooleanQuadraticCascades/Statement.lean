/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Boolean Quadratic-Cascade Depth, Gate-Perturbation Duality, and Cubic-Root Lupanov–Dickson Scaling

Over `𝔽₂`, degree-`≤ 2` Boolean polynomials (`BoolQuadPoly`) admit Dickson's canonical symplectic
classification (1901): as formalized for circuit complexity by Mirwald and Schnorr (*Theor. Comput.
Sci.* 1992), the multiplicative complexity (`AND`-gate count over `{∧, ⊕, 1}`) of any quadratic
Boolean function `Q : 𝔽₂ⁿ → 𝔽₂` equals half the `𝔽₂`-rank of its alternating polarization matrix
`Ω₂(Q)` (`≤ ⌊n / 2⌋`). Across all Boolean functions `f : 𝔽₂ⁿ → 𝔽₂`, Boyar, Peralta, and Pochuev
(*Theor. Comput. Sci.* **235** (2000), 43–57) proved that worst-case multiplicative complexity
scales as `max_f C_∧(f) = Θ(2^{n / 2})`.

This module introduces **Boolean quadratic-cascade depth** — where `HasQuadCascadeLe f d` holds when
`f : 𝔽₂ⁿ → 𝔽₂` is computed by a `(d + 1)`-step cascade of quadratic Boolean polynomials
`Q^{(0)} ∈ 𝒫_{≤2}(𝔽₂ⁿ), …, Q^{(d)} ∈ 𝒫_{≤2}(𝔽₂^{n + d})` (`d = 0` recovering `𝒫_{≤2}(𝔽₂ⁿ)`) — and
states four unconditional theorems connecting quadratic cascades to unrestricted `{∧, ⊕, 1}`-DAGs:

1. **Exact Gate-Perturbation Duality, Symplectic-Rank Duality, and Diamond Incomparability**
   (`Claim.quadratic_cascade_perturbation_duality_and_incomparability`):
   Across all unrestricted `{∧, ⊕, 1}`-DAGs `C` of arbitrary gate count and depth computing `f`,
   `HasQuadCascadeLe f d` is unconditionally equivalent to achieving `≤ d` in each of three
   gate-perturbation codimensions — the zero-basepoint isotropic fault-fiber codimension
   `C.fiberIsoCodim`, the projective stabilizer isotropic codimension `C.projIsoCodim`, and the
   signed-period codimension `C.periodCodim` — whereas weighting cascade steps by their Dickson
   half-symplectic ranks recovers exact unrestricted multiplicative complexity `MCLe f s`, every
   `(d + 1)`-step cascade compiles size-independently into
   `≤ min(∑_{r=0}^d ⌊(n + r)/2⌋, n(n - 1)/2 + (d + 1)d/2)` `AND` gates, and `C.fiberIsoCodim` and
   the unpolarized projective stabilizer codimension `C.projCodim` have arbitrarily large strict
   separation gaps in both directions.
2. **Universal Cubic-Root Lupanov–Dickson Scaling `Θ(2^{n / 3})`**
   (`Claim.universal_cubic_root_lupanov_dickson_cascade_scaling`):
   Three-block `(a, b, c)` bilinear quadratic-cascade synthesis computes *every* `f : 𝔽₂ⁿ → 𝔽₂`
   (`n ≥ 3`) in `d ≤ 2^a + 2^b + 2^{c + 1} - n - 4 ≤ 4 · 2^{n / 3} - n - 4` intermediate quadratic
   steps, matching the canonical quadratic-cascade counting lower bound
   `|{f | HasQuadCascadeLe f d}| ≤ 2^{C(n + d + 2, 3) - C(n + 1, 3) + d + 1}` (`d ≥ (6^{1/3} - o(1)) 2^{n/3}`)
   within a constant factor `< 2.21` and polynomially separating worst-case quadratic-cascade depth
   `Θ(2^{n / 3})` from Boyar–Peralta–Pochuev's `Θ(2^{n / 2})` multiplicative complexity.
3. **Boolean Idempotence Subset-Product Degree Collapse and Balanced `𝔽_{2ⁿ}`-Inversion Trace**
   (`Claim.idempotence_degree_collapse_and_inversion_trace_bound`):
   Frobenius idempotence `g² = g` collapses the Algebraic Normal Form degree of every nonempty
   subset product `∏_{r ∈ S} g_r` in any quadratic cascade to `≤ max(S) + 1 + |S|` (yielding the
   sharp linear bound `anfDegree f ≤ d + 2`), and for every `n ≥ 3` and every nonzero `𝔽₂`-linear
   functional `φ` on an `n`-dimensional finite field extension `L / 𝔽₂`, the inversion-trace
   function `x ↦ φ((e x)^{2ⁿ - 2})` is balanced (`2^{n - 1}` ones), has `anfDegree = n - 1`, and
   requires `d ≥ n - 3` cascade steps (forcing `C.fiberIsoCodim ≥ n - 3` across all `{∧, ⊕, 1}`-DAGs
   of arbitrary size computing it).
4. **General-`k` Nonlinear Fiber-Entropy Bound and `Θ(N)` vs. `Θ(√N)` Multiplexer Separation**
   (`Claim.nonlinear_fiber_entropy_and_multiplexer_separation`):
   Every `(k + 1)`-step cascade on `𝔽₂ⁿ × 𝔽₂ᵐ` realizes at most `2^0` (`k = 0`), `2ⁿ` (`k = 1`),
   or `2^{k n + k(k + 3)/2 - 1}` (`k ≥ 2`) pairwise non-affine `x`-fibers; this pinpoints the
   constant-degree-`3` sub-`N`-gate universal quadratic evaluator `univQuadEval n` (`N = n + C(n, 2)`)
   at `Θ(√N)` cascade depth and proves an explicit polynomial separation on the `N = 2ⁿ - 1`-input
   Reed–Muller nonlinear multiplexer `nlMux n` between linear multiplicative complexity
   `⌈(2ⁿ - n - 1)/2⌉ ≤ C_∧(nlMux n) ≤ 2ⁿ - 2 = N - 1` (`Θ(N)`) and sublinear quadratic-cascade
   depth `d_casc(nlMux n) = Θ(√N)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.BooleanQuadraticCascades

/-! ## Unbounded-Fan-In `{∧, ⊕, 1}`-Circuits and Gate-Perturbation Codimensions -/

/-- An affine form over `𝔽₂` on `w` wires, representing an unbounded-fan-in `XOR` plus constant. -/
structure AffineForm (w : ℕ) where
  coeffs : Fin w → ZMod 2
  const : ZMod 2

/-- Evaluate an `AffineForm` on wire assignment `vals : Fin w → ZMod 2`. -/
def AffineForm.eval {w : ℕ} (a : AffineForm w) (vals : Fin w → ZMod 2) : ZMod 2 :=
  (∑ i : Fin w, a.coeffs i * vals i) + a.const

/-- Single-output unrestricted acyclic `{∧, ⊕, 1}`-circuit on `n` Boolean inputs with `numGates`
fan-in-two `AND` gates and free unbounded-fan-in `XOR`/constant combinations. -/
structure XorAndCircuit (n : ℕ) where
  numGates : ℕ
  left : (idx : Fin numGates) → AffineForm (n + idx.val)
  right : (idx : Fin numGates) → AffineForm (n + idx.val)
  output : AffineForm (n + numGates)

/-- Projective equivalence of Boolean functions modulo constant global bit flips `{0, 1}`. -/
def ProjEquiv {n : ℕ} (g h : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ b : ZMod 2, ∀ x : Fin n → ZMod 2, g x = h x + b

namespace XorAndCircuit

/-- Prefix wire evaluation through the first `t ≤ C.numGates` `AND` gates under additive gate-output
fault vector `w : Fin C.numGates → ZMod 2` (`g_{t, w} = (u_t ∧ v_t) ⊕ w_t`). -/
def prefixPerturbed {n : ℕ} (C : XorAndCircuit n)
    (w : Fin C.numGates → ZMod 2) (x : Fin n → ZMod 2) :
    (t : ℕ) → t ≤ C.numGates → Fin (n + t) → ZMod 2
  | 0, _, i => x ⟨i.val, by omega⟩
  | t + 1, ht, i =>
      let prev := C.prefixPerturbed w x t (Nat.le_of_succ_le ht)
      if hi : i.val < n + t then
        prev ⟨i.val, hi⟩
      else
        let idx : Fin C.numGates := ⟨t, ht⟩
        (C.left idx).eval prev * (C.right idx).eval prev + w idx

/-- Full wire evaluation on all `n + C.numGates` wires under gate perturbation `w`. -/
def wirePerturbed {n : ℕ} (C : XorAndCircuit n)
    (w : Fin C.numGates → ZMod 2) (x : Fin n → ZMod 2) :
    Fin (n + C.numGates) → ZMod 2 :=
  C.prefixPerturbed w x C.numGates le_rfl

/-- Perturbed Boolean function `F_w : 𝔽₂ⁿ → 𝔽₂` computed by `C` under gate fault vector `w`. -/
def evalPerturbed {n : ℕ} (C : XorAndCircuit n)
    (w : Fin C.numGates → ZMod 2) (x : Fin n → ZMod 2) : ZMod 2 :=
  C.output.eval (C.wirePerturbed w x)

/-- Unperturbed wire evaluation (`w = 0`). -/
def wireEval {n : ℕ} (C : XorAndCircuit n) (x : Fin n → ZMod 2) :
    Fin (n + C.numGates) → ZMod 2 :=
  C.wirePerturbed 0 x

/-- Boolean function `F : 𝔽₂ⁿ → 𝔽₂` computed by `C` (`w = 0`). -/
def eval {n : ℕ} (C : XorAndCircuit n) (x : Fin n → ZMod 2) : ZMod 2 :=
  C.evalPerturbed 0 x

/-- Zero-basepoint constant shift `c(u) = F_u(0) + F(0)` induced by gate perturbation `u`. -/
def constOffset {n : ℕ} (C : XorAndCircuit n) (u : Fin C.numGates → ZMod 2) : ZMod 2 :=
  C.evalPerturbed u 0 + C.eval 0

/-- `W` lies in the zero-basepoint projective fault fiber `{u | [F_u] = [F]}` and `C.constOffset`
is `𝔽₂`-linear on `W`. -/
def IsZeroFiberIsoSubspace {n : ℕ} (C : XorAndCircuit n)
    (W : Submodule (ZMod 2) (Fin C.numGates → ZMod 2)) : Prop :=
  (∀ u ∈ W, ProjEquiv (C.evalPerturbed u) C.eval) ∧
    (∀ u ∈ W, ∀ v ∈ W, C.constOffset (u + v) = C.constOffset u + C.constOffset v)

/-- `W` lies in the pointwise-`w` projective fault stabilizer `{u | ∀ w, [F_{w + u}] = [F_w]}`. -/
def IsProjStabSubspace {n : ℕ} (C : XorAndCircuit n)
    (W : Submodule (ZMod 2) (Fin C.numGates → ZMod 2)) : Prop :=
  ∀ u ∈ W, ∀ w : Fin C.numGates → ZMod 2,
    ProjEquiv (C.evalPerturbed (w + u)) (C.evalPerturbed w)

/-- `W` lies in the pointwise-`w` projective fault stabilizer and `C.constOffset` is `𝔽₂`-linear
on `W`. -/
def IsProjIsoSubspace {n : ℕ} (C : XorAndCircuit n)
    (W : Submodule (ZMod 2) (Fin C.numGates → ZMod 2)) : Prop :=
  C.IsProjStabSubspace W ∧
    (∀ u ∈ W, ∀ v ∈ W, C.constOffset (u + v) = C.constOffset u + C.constOffset v)

/-- `W` consists of global signed-period shifts `{u | ∃ b, ∀ w x, F_{w + u}(x) = F_w(x) + b}`. -/
def IsPeriodSubspace {n : ℕ} (C : XorAndCircuit n)
    (W : Submodule (ZMod 2) (Fin C.numGates → ZMod 2)) : Prop :=
  ∀ u ∈ W, ∃ b : ZMod 2, ∀ (w : Fin C.numGates → ZMod 2) (x : Fin n → ZMod 2),
    C.evalPerturbed (w + u) x = C.evalPerturbed w x + b

/-- Zero-basepoint isotropic fault-fiber codimension `d_fib(C)`. -/
noncomputable def fiberIsoCodim {n : ℕ} (C : XorAndCircuit n) : ℕ :=
  sInf {d : ℕ | ∃ W, C.IsZeroFiberIsoSubspace W ∧ C.numGates - Module.finrank (ZMod 2) W = d}

/-- Pointwise-`w` projective fault-stabilizer codimension `d_proj(C)`. -/
noncomputable def projCodim {n : ℕ} (C : XorAndCircuit n) : ℕ :=
  sInf {d : ℕ | ∃ W, C.IsProjStabSubspace W ∧ C.numGates - Module.finrank (ZMod 2) W = d}

/-- Pointwise-`w` projective isotropic codimension `d_iso(C)`. -/
noncomputable def projIsoCodim {n : ℕ} (C : XorAndCircuit n) : ℕ :=
  sInf {d : ℕ | ∃ W, C.IsProjIsoSubspace W ∧ C.numGates - Module.finrank (ZMod 2) W = d}

/-- Global signed-period fault codimension `d_fault(C)`. -/
noncomputable def periodCodim {n : ℕ} (C : XorAndCircuit n) : ℕ :=
  sInf {d : ℕ | ∃ W, C.IsPeriodSubspace W ∧ C.numGates - Module.finrank (ZMod 2) W = d}

end XorAndCircuit

/-- `MCLe f s` holds when `f : 𝔽₂ⁿ → 𝔽₂` is computed by an `{∧, ⊕, 1}`-circuit with `≤ s`
fan-in-two `AND` gates. -/
def MCLe {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (s : ℕ) : Prop :=
  ∃ C : XorAndCircuit n, C.numGates ≤ s ∧ ∀ x, C.eval x = f x

/-! ## Degree-`≤ 2` Boolean Polynomials, Symplectic Polarization, and Quadratic Cascades -/

/-- A degree-`≤ 2` Boolean polynomial on `m` variables over `𝔽₂`. -/
structure BoolQuadPoly (m : ℕ) where
  const : ZMod 2
  lin : Fin m → ZMod 2
  quad : Matrix (Fin m) (Fin m) (ZMod 2)

namespace BoolQuadPoly

/-- Evaluate a `BoolQuadPoly` on `z : Fin m → ZMod 2`. -/
def eval {m : ℕ} (Q : BoolQuadPoly m) (z : Fin m → ZMod 2) : ZMod 2 :=
  Q.const + (∑ i : Fin m, Q.lin i * z i) +
    ∑ i : Fin m, ∑ j : Fin m, Q.quad i j * z i * z j

/-- Intrinsic alternating polarization matrix `Ω₂(Q) ∈ Altₘ(𝔽₂)` defined by discrete second
differences `(Ω₂(Q))_{i, j} = Q(eᵢ + eⱼ) + Q(eᵢ) + Q(eⱼ) + Q(0)`. -/
def polarMat {m : ℕ} (Q : BoolQuadPoly m) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  fun i j =>
    Q.eval (Pi.single i 1 + Pi.single j 1) + Q.eval (Pi.single i 1) +
      Q.eval (Pi.single j 1) + Q.eval 0

end BoolQuadPoly

/-- A `(d + 1)`-step Boolean quadratic cascade on `n` inputs: step `r : Fin (d + 1)` applies a
degree-`≤ 2` Boolean polynomial `steps r : BoolQuadPoly (n + r.val)` to the `n` inputs and the `r`
preceding cascade step outputs, with step `d` producing the cascade output (`d = 0` is a single
degree-`≤ 2` polynomial). -/
structure QuadCascade (n d : ℕ) where
  steps : (r : Fin (d + 1)) → BoolQuadPoly (n + r.val)

namespace QuadCascade

/-- Prefix wire evaluation through the first `t ≤ d + 1` quadratic cascade steps. -/
def prefixEval {n d : ℕ} (K : QuadCascade n d) (x : Fin n → ZMod 2) :
    (t : ℕ) → t ≤ d + 1 → Fin (n + t) → ZMod 2
  | 0, _, i => x ⟨i.val, by omega⟩
  | t + 1, ht, i =>
      let prev := K.prefixEval x t (Nat.le_of_succ_le ht)
      if hi : i.val < n + t then
        prev ⟨i.val, hi⟩
      else
        (K.steps ⟨t, ht⟩).eval prev

/-- Boolean function computed at cascade step `r : Fin (d + 1)`. -/
def stepVal {n d : ℕ} (K : QuadCascade n d) (x : Fin n → ZMod 2) (r : Fin (d + 1)) : ZMod 2 :=
  (K.steps r).eval (K.prefixEval x r.val (Nat.le_of_lt r.isLt))

/-- Final output Boolean function `𝔽₂ⁿ → 𝔽₂` computed by `K` (step `d`). -/
def eval {n d : ℕ} (K : QuadCascade n d) (x : Fin n → ZMod 2) : ZMod 2 :=
  K.stepVal x ⟨d, Nat.lt_succ_self d⟩

/-- Cumulative Dickson half-symplectic rank `∑_{r=0}^d rank(Ω₂(Q^{(r)})) / 2` across all `d + 1`
steps of `K`. -/
noncomputable def symplecticCost {n d : ℕ} (K : QuadCascade n d) : ℕ :=
  ∑ r : Fin (d + 1), (K.steps r).polarMat.rank / 2

end QuadCascade

/-- `HasQuadCascadeLe f d` (`d_casc(f) ≤ d`) holds when `f : 𝔽₂ⁿ → 𝔽₂` is computed by a
`(d + 1)`-step Boolean quadratic cascade. -/
def HasQuadCascadeLe {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (d : ℕ) : Prop :=
  ∃ K : QuadCascade n d, ∀ x, K.eval x = f x

/-! ## Algebraic Normal Form Degree and Explicit Split-Input Evaluators -/

/-- Characteristic vector `1_J : Fin n → ZMod 2` of `J : Finset (Fin n)`. -/
def subsetVec {n : ℕ} (J : Finset (Fin n)) (i : Fin n) : ZMod 2 :=
  if i ∈ J then 1 else 0

/-- Algebraic Normal Form (ANF) Möbius coefficient of monomial `∏_{i ∈ I} xᵢ` in `f : 𝔽₂ⁿ → 𝔽₂`. -/
def anfCoeff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (I : Finset (Fin n)) : ZMod 2 :=
  ∑ J ∈ I.powerset, f (subsetVec J)

/-- Algebraic Normal Form (ANF) degree of `f : 𝔽₂ⁿ → 𝔽₂` (`0` on constant functions). -/
def anfDegree {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun I : Finset (Fin n) => anfCoeff f I ≠ 0)).sup Finset.card

/-- Left projection `(x, y) ↦ x` from `Fin (n + m) → ZMod 2` onto `Fin n → ZMod 2`. -/
def splitLeft {n m : ℕ} (z : Fin (n + m) → ZMod 2) (i : Fin n) : ZMod 2 :=
  z (Fin.castAdd m i)

/-- Right projection `(x, y) ↦ y` from `Fin (n + m) → ZMod 2` onto `Fin m → ZMod 2`. -/
def splitRight {n m : ℕ} (z : Fin (n + m) → ZMod 2) (j : Fin m) : ZMod 2 :=
  z (Fin.natAdd n j)

/-- Maximum base-`2` logarithm of the number of pairwise non-affine `x`-fibers on `𝔽₂ⁿ`
realizable by any `(k + 1)`-step Boolean quadratic cascade on `𝔽₂ⁿ × 𝔽₂ᵐ`. -/
def fiberEntropyCap (n k : ℕ) : ℕ :=
  if k = 0 then 0
  else if k = 1 then n
  else k * n + k * (k + 3) / 2 - 1

/-- Colexicographic index `j(j - 1)/2 + i ∈ Fin (n(n - 1)/2)` of a strict pair `i < j` in `Fin n`. -/
def upperPairIdx {n : ℕ} (i j : Fin n) (hij : i < j) : Fin (n * (n - 1) / 2) :=
  ⟨j.val * (j.val - 1) / 2 + i.val, by
    have htri : (j.val + 1) * j.val / 2 = j.val * (j.val - 1) / 2 + j.val := by
      cases hk : j.val with
      | zero => rfl
      | succ m =>
          have h : (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
          rw [Nat.add_sub_cancel, h, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
    have h1 : j.val * (j.val - 1) / 2 + i.val < (j.val + 1) * j.val / 2 := by
      rw [htri]
      exact Nat.add_lt_add_left hij _
    have h2 : (j.val + 1) * j.val / 2 ≤ n * (n - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul j.isLt (Nat.le_sub_one_of_lt j.isLt))
    exact lt_of_lt_of_le h1 h2⟩

/-- Universal homogeneous bilinear-quadratic evaluator
`F_{univ-quad, n}(x, Y) = ∑_{0 ≤ i < j < n} Y_{i, j} xᵢ xⱼ` on `N = n + n(n - 1)/2` inputs. -/
def univQuadEval (n : ℕ) (z : Fin (n + n * (n - 1) / 2) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n,
    if hij : i < j then
      splitRight z (upperPairIdx i j hij) * splitLeft z i * splitLeft z j
    else 0

/-- Canonical bitmask index `(∑_{i ∈ S} 2^i) - (max(S) + 2) ∈ Fin (2ⁿ - n - 1)` of a subset
`S ⊆ Fin n` of cardinality `|S| ≥ 2`. -/
def nlSubsetIdx {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) : Fin (2 ^ n - n - 1) :=
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  ⟨(∑ i ∈ S, 2 ^ i.val) - ((S.max' hne).val + 2), by
    set imax := S.max' hne
    have hm_lt : imax.val < n := imax.isLt
    have hm_pos : 1 ≤ imax.val := by
      by_contra h0
      have hsub : S ⊆ {imax} := by
        intro i hi
        have hle : i.val ≤ imax.val := Finset.le_max' S i hi
        exact Finset.mem_singleton.mpr (Fin.ext (by omega))
      have hcard : S.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
      omega
    have hgeom : ∀ r : ℕ, (∑ k ∈ Finset.range r, 2 ^ k) + 1 = 2 ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
          rw [Finset.sum_range_succ, pow_succ]
          omega
    have hmap_sub : S.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range (imax.val + 1) := by
      intro k hk
      rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
      have hle : i.val ≤ imax.val := Finset.le_max' S i hi
      refine Finset.mem_range.mpr ?_
      change i.val < imax.val + 1
      omega
    have hsum_le : (∑ i ∈ S, 2 ^ i.val) ≤ 2 ^ (imax.val + 1) - 1 := by
      have h1 : (∑ i ∈ S, 2 ^ i.val) = ∑ k ∈ S.map ⟨Fin.val, Fin.val_injective⟩, 2 ^ k := by
        rw [Finset.sum_map]; rfl
      have h2 : (∑ k ∈ S.map ⟨Fin.val, Fin.val_injective⟩, 2 ^ k) ≤
          ∑ k ∈ Finset.range (imax.val + 1), 2 ^ k :=
        Finset.sum_le_sum_of_subset hmap_sub
      have h3 := hgeom (imax.val + 1)
      omega
    have hpow_ge : imax.val + 3 ≤ 2 ^ (imax.val + 1) := by
      have haux : ∀ t : ℕ, 1 ≤ t → t + 3 ≤ 2 ^ (t + 1) := by
        intro t ht
        induction ht with
        | refl => decide
        | @step k hk ih =>
            rw [pow_succ]
            omega
      exact haux imax.val hm_pos
    have hstep1 : (∑ i ∈ S, 2 ^ i.val) - (imax.val + 2) <
        2 ^ (imax.val + 1) - (imax.val + 1) - 1 := by
      omega
    have hmono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → 2 ^ a - a - 1 ≤ 2 ^ b - b - 1 := by
      intro a b ha hab
      induction hab with
      | refl => exact le_rfl
      | @step m ham ih =>
          have hpow : m + 1 ≤ 2 ^ m := by
            clear ih ham ha
            induction m with
            | zero => decide
            | succ k ihk =>
                rw [pow_succ]
                omega
          rw [pow_succ]
          omega
    exact lt_of_lt_of_le hstep1 (hmono (by omega) hm_lt)⟩

/-- Reed–Muller nonlinear multiplexer
`F_{NL-mux, n}(x, y) = ∑_{S ⊆ Fin n, |S| ≥ 2} y_S ∏_{i ∈ S} xᵢ` on `N = n + (2ⁿ - n - 1) = 2ⁿ - 1`
Boolean inputs (`n ≥ 1`). -/
def nlMux (n : ℕ) (z : Fin (n + (2 ^ n - n - 1)) → ZMod 2) : ZMod 2 :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))),
    if hS : 2 ≤ S.card then
      splitRight z (nlSubsetIdx S hS) * ∏ i ∈ S, splitLeft z i
    else 0

/-! ## Main Claims -/

/-- **Exact Gate-Perturbation Duality, Symplectic-Rank Duality, and Diamond Incomparability**:
1. Across all unrestricted `{∧, ⊕, 1}`-DAGs `C` of arbitrary size and depth computing `f`,
   `HasQuadCascadeLe f d` is equivalent to achieving `≤ d` in each of `C.fiberIsoCodim`,
   `C.projIsoCodim`, and `C.periodCodim`;
2. Weighting quadratic-cascade steps by their Dickson half-symplectic ranks `rank(Ω₂(Q^{(r)})) / 2`
   recovers exact unrestricted multiplicative complexity `MCLe f s`, and every `(d + 1)`-step
   quadratic cascade compiles size-independently into
   `≤ min(∑_{r=0}^d ⌊(n + r)/2⌋, n(n - 1)/2 + (d + 1)d/2)` `AND` gates;
3. `C.fiberIsoCodim` and `C.projCodim` are strictly mutually incomparable with arbitrarily large
   additive gaps `≥ m` in both directions. -/
def Claim.quadratic_cascade_perturbation_duality_and_incomparability : Prop :=
  (∀ (n d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2),
      (HasQuadCascadeLe f d ↔
        ∃ C : XorAndCircuit n, (∀ x, C.eval x = f x) ∧ C.fiberIsoCodim ≤ d) ∧
      (HasQuadCascadeLe f d ↔
        ∃ C : XorAndCircuit n, (∀ x, C.eval x = f x) ∧ C.projIsoCodim ≤ d) ∧
      (HasQuadCascadeLe f d ↔
        ∃ C : XorAndCircuit n, (∀ x, C.eval x = f x) ∧ C.periodCodim ≤ d)) ∧
    (∀ (n s : ℕ) (f : (Fin n → ZMod 2) → ZMod 2),
      MCLe f s ↔ ∃ (d : ℕ) (K : QuadCascade n d), K.symplecticCost ≤ s ∧ ∀ x, K.eval x = f x) ∧
    (∀ (n d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2),
      HasQuadCascadeLe f d →
        MCLe f (min (∑ r ∈ Finset.range (d + 1), (n + r) / 2)
          (n * (n - 1) / 2 + (d + 1) * d / 2))) ∧
    (∀ m : ℕ, 1 ≤ m →
      (∃ (n₁ : ℕ) (C₁ : XorAndCircuit n₁), C₁.projCodim + m ≤ C₁.fiberIsoCodim) ∧
      (∃ (n₂ : ℕ) (C₂ : XorAndCircuit n₂), C₂.fiberIsoCodim + m ≤ C₂.projCodim))

/-- **Universal Cubic-Root Lupanov–Dickson Scaling of Boolean Quadratic Cascades (`Θ(2^{n / 3})`)**:
1. Three-block `(a, b, c)` bilinear cascade synthesis computes every `f : 𝔽₂ⁿ → 𝔽₂` (`n ≥ 3`,
   `c = ⌊(n - 1)/3⌋`, `a = ⌊(n + 1)/3⌋`, `b = n - a - c`) in `≤ 2^a + 2^b + 2^{c + 1} - n - 4`
   intermediate quadratic steps (`≤ 4 · 2^{n / 3} - n - 4`);
2. For all `n, d ∈ ℕ`, at most `2^{C(n + d + 2, 3) - C(n + 1, 3) + d + 1}` Boolean functions on
   `𝔽₂ⁿ` satisfy `HasQuadCascadeLe f d`, so a function with `¬ HasQuadCascadeLe f d` exists
   whenever `C(n + d + 2, 3) - C(n + 1, 3) + d + 1 < 2ⁿ`. -/
def Claim.universal_cubic_root_lupanov_dickson_cascade_scaling : Prop :=
  (∀ n : ℕ, 3 ≤ n → ∀ f : (Fin n → ZMod 2) → ZMod 2,
      let c := (n - 1) / 3
      let a := (n + 1) / 3
      let b := n - a - c
      HasQuadCascadeLe f (2 ^ a + 2 ^ b + 2 ^ (c + 1) - n - 4)) ∧
    (∀ n d : ℕ,
      (Finset.univ.filter (fun f : (Fin n → ZMod 2) → ZMod 2 => HasQuadCascadeLe f d)).card ≤
        2 ^ (Nat.choose (n + d + 2) 3 - Nat.choose (n + 1) 3 + d + 1) ∧
      (Nat.choose (n + d + 2) 3 - Nat.choose (n + 1) 3 + d + 1 < 2 ^ n →
        ∃ f : (Fin n → ZMod 2) → ZMod 2, ¬ HasQuadCascadeLe f d))

/-- **Boolean Idempotence Subset-Product Degree Collapse and Balanced `𝔽_{2ⁿ}`-Inversion Trace**:
1. Every nonempty subset product `∏_{r ∈ S} K.stepVal x r` in any `K : QuadCascade n d` has
   `anfDegree ≤ max(S) + 1 + |S|`, forcing `anfDegree f ≤ d + 2` whenever `HasQuadCascadeLe f d`
   (attained for all `n ≥ d + 2`);
2. For every `n ≥ 3`, an `n`-dimensional finite field extension `L / 𝔽₂` with nonzero `𝔽₂`-linear
   functional `φ : L →ₗ[ZMod 2] ZMod 2` exists, and for *every* such `(L, e, φ)`, the inversion
   trace `f(x) = φ((e x)^{2ⁿ - 2})` is balanced (`2^{n - 1}` ones), has `anfDegree f = n - 1`,
   satisfies `¬ HasQuadCascadeLe f d` for all `d < n - 3`, and forces `n - 3 ≤ C.fiberIsoCodim` for
   every unrestricted `{∧, ⊕, 1}`-DAG `C` of arbitrary size computing `f`. -/
def Claim.idempotence_degree_collapse_and_inversion_trace_bound : Prop :=
  (∀ (n d : ℕ) (K : QuadCascade n d) (S : Finset (Fin (d + 1))) (hS : S.Nonempty),
      anfDegree (fun x => ∏ r ∈ S, K.stepVal x r) ≤ (S.max' hS).val + 1 + S.card) ∧
    (∀ (n d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2), HasQuadCascadeLe f d → anfDegree f ≤ d + 2) ∧
    (∀ n d : ℕ, d + 2 ≤ n →
      ∃ f : (Fin n → ZMod 2) → ZMod 2, HasQuadCascadeLe f d ∧ anfDegree f = d + 2) ∧
    (∀ n : ℕ, 3 ≤ n →
      (∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra (ZMod 2) L)
        (_ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] L) (φ : L →ₗ[ZMod 2] ZMod 2), φ ≠ 0) ∧
      (∀ (L : Type) [Field L] [Fintype L] [Algebra (ZMod 2) L]
        (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] L) (φ : L →ₗ[ZMod 2] ZMod 2), φ ≠ 0 →
        let f : (Fin n → ZMod 2) → ZMod 2 := fun x => φ ((e x) ^ (2 ^ n - 2))
        (Finset.univ.filter (fun x : Fin n → ZMod 2 => f x = 1)).card = 2 ^ (n - 1) ∧
        anfDegree f = n - 1 ∧
        (∀ d < n - 3, ¬ HasQuadCascadeLe f d) ∧
        (∀ C : XorAndCircuit n, (∀ x, C.eval x = f x) → n - 3 ≤ C.fiberIsoCodim)))

/-- **General-`k` Nonlinear Fiber-Entropy Bound and `Θ(N)` vs. `Θ(√N)` Multiplexer Separation**:
1. For every `f : 𝔽₂^{n + m} → 𝔽₂` with `HasQuadCascadeLe f k`, any `S ⊆ 𝔽₂ᵐ` whose distinct pairs
   `y₁ ≠ y₂` yield non-affine `x`-fiber differences `x ↦ f(x, y₁) + f(x, y₂)` (`anfDegree > 1`)
   satisfies `|S| ≤ 2^{fiberEntropyCap n k}`;
2. For `n ≥ 4` (`N = n + n(n - 1)/2`), the constant-degree-`3` universal quadratic evaluator
   `univQuadEval n` satisfies `anfDegree = 3`, `MCLe (univQuadEval n) (N - 1)`,
   `HasQuadCascadeLe (univQuadEval n) (n - 1)`, and `2 ≤ k ∧ n(n - 1)/2 ≤ k n + k(k + 3)/2 - 1`
   whenever `HasQuadCascadeLe (univQuadEval n) k` (`Θ(√N)` pinpoint);
3. For `n ≥ 3` (`N = 2ⁿ - 1`), the Reed–Muller nonlinear multiplexer `nlMux n` has linear
   multiplicative complexity `(2ⁿ - n)/2 ≤ C_∧(nlMux n) ≤ 2ⁿ - 2 = N - 1` (`Θ(N)`) yet sublinear
   quadratic-cascade depth `d_casc(nlMux n) ≤ 2^{⌊n/2⌋} + 2^{⌈n/2⌉} - ⌊n/2⌋ - 2` with matching
   lower bound `2 ≤ k ∧ 2ⁿ - n - 1 ≤ k n + k(k + 3)/2 - 1` (`Θ(√N)`). -/
def Claim.nonlinear_fiber_entropy_and_multiplexer_separation : Prop :=
  (∀ (n m k : ℕ) (f : (Fin (n + m) → ZMod 2) → ZMod 2) (S : Finset (Fin m → ZMod 2)),
      HasQuadCascadeLe f k →
      (∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ →
        1 < anfDegree (fun x => f (Fin.addCases x y₁) + f (Fin.addCases x y₂))) →
      S.card ≤ 2 ^ fiberEntropyCap n k) ∧
    (∀ n : ℕ, 4 ≤ n →
      anfDegree (univQuadEval n) = 3 ∧
      MCLe (univQuadEval n) (n + n * (n - 1) / 2 - 1) ∧
      HasQuadCascadeLe (univQuadEval n) (n - 1) ∧
      (∀ k : ℕ, HasQuadCascadeLe (univQuadEval n) k →
        2 ≤ k ∧ n * (n - 1) / 2 ≤ k * n + k * (k + 3) / 2 - 1)) ∧
    (∀ n : ℕ, 3 ≤ n →
      MCLe (nlMux n) (2 ^ n - 2) ∧
      (∀ s : ℕ, MCLe (nlMux n) s → (2 ^ n - n) / 2 ≤ s) ∧
      HasQuadCascadeLe (nlMux n) (2 ^ (n / 2) + 2 ^ ((n + 1) / 2) - n / 2 - 2) ∧
      (∀ k : ℕ, HasQuadCascadeLe (nlMux n) k →
        2 ≤ k ∧ 2 ^ n - n - 1 ≤ k * n + k * (k + 3) / 2 - 1))

end TruthMines.Results.BooleanQuadraticCascades
