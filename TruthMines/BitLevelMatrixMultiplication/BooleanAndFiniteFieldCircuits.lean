import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import SixVsSeven.Defs
import TruthMines.TetrahedronCircuitExponent.Circuit
import TruthMines.BitLevelMatrixMultiplication.TriRectangularRank

/-!
# Boolean, XOR–AND, and Finite-Field Functional Circuits for Matrix Multiplication

This module establishes the boundary where formal arithmetic-circuit matrix multiplication lower
bounds (`ω_F = 9 / 4`) survive in functional finite-field and Boolean circuit models, and proves
sharp phase transitions where Frobenius degree aliasing collapses local/2-jet lower bounds:

1. **Division-Free Nilpotent Dual-Jet Bilinearization
   (`formal_multiCircuit_powerRank_le_twice_mulGates`)**:
   Over every field `K` (including characteristic `2`, without dividing by `2`), every
   division-free `{+, -, ×}` circuit `C` formally computing `⟨P, Q, R⟩` satisfies
   `powerRank (triMatMulTensor K P Q R) 1 ≤ 2 * C.dag.mulCount`, counting only multiplication
   gates (`+` and `-` are completely free).

2. **Finite-Field Functional Survival vs. Frobenius Collapse at `2 ^ d ≤ |F|`
   (`functional_multiCircuit_powerRank_le_twice_mulGates_of_mulDepth_le`,
   `depthTwo_oneHot_multiCircuit`, `depthThree_oneHot_sixVsSevenCircuit`)**:
   Over any finite field `F`, if a circuit `C` of wire multiplicative depth `≤ d` satisfies
   `2 ^ d ≤ Fintype.card F` and agrees with matrix multiplication merely on `≤ 1`-hot scalar-axis
   inputs `(s • E_{a,b}, t • E_{c,d})`, root counting on the cross-difference polynomial forces its
   formal `(1, 1)`-bihomogeneous jet to match `⟨P, Q, R⟩`, so Strassen's bound
   `powerRank (triMatMulTensor F P Q R) 1 ≤ 2 * C.dag.mulCount` survives in full (including
   multiplicative depth `d = 1` over `𝔽₂`). At `d = 2` over `𝔽₂` (`2 ^ 2 = 4 > |𝔽₂|`), an explicit
   multiplicative-depth-`2` circuit with `2 * n ^ 2 + n` multiplications—and in depth `3`, an
   explicit `SixVsSeven.Circuit` with `n ^ 2 + 2 * n` AND gates—agrees with `n × n` `𝔽₂`-matrix
   multiplication on all `≤ 1`-hot matrix pairs, proving that `2 ^ d ≤ |F|` is integer-sharp and
   that any `> n ^ 2 + 2 * n` lower bound for unrestricted XOR–AND circuits must inspect inputs of
   Hamming weight `≥ 2`.

3. **Exact `(2 ^ d - 2)` Fan-In Phase Transition for Depth-3 `Σ_⊕ Π_∧^{[d]} Σ_⊕` Circuits
   (`sigmaPiSigma_oneHot_powerRank_le`, `sixVsSeven_isQuadratic_powerRank_le`,
   `xorAndXor_single_gate_rank_sharp`, `xorAndXor_oneHot_n_sq`)**:
   Every depth-3 `Σ Π^{[d]} Σ` circuit with `M` fan-in-`d` product/AND gates agreeing with
   `⟨P, Q, R⟩` on `≤ 1`-hot binary matrix pairs satisfies
   `powerRank (triMatMulTensor K P Q R) 1 ≤ (2 ^ d - 2) * M` (yielding `2 * C.size` at `d = 2` for
   quadratic `SixVsSeven.Circuit`). Over `𝔽₂`, the per-gate constant `2 ^ d - 2` is integer-exact
   for every `d ≥ 1` (attained by the binary-address equality gate, whose discrete 2-jet on nonzero
   addresses is `I_{2^d - 1} + J_{2^d - 1}` of rank `2 ^ d - 2`), while at fan-in `d = k + 2`
   (`n ≤ 2 ^ k`) an explicit depth-3 XOR–AND–XOR circuit with `M = n ^ 2` AND gates computes
   `𝔽₂`-matrix multiplication on all `≤ 1`-hot matrix pairs.

4. **Zero-Overhead `𝔽₂`-Algebra Bit-Slicing Transfer
   (`sixVsSevenCircuit_extension_algebra_transfer`)**:
   For every finite-dimensional `𝔽₂`-algebra `A` with an `𝔽₂`-basis of dimension `d`, left-regular
   matrix representation and identity-trace readout are purely `𝔽₂`-linear (free XORs), converting
   any `SixVsSeven.Circuit` of size `S` for `(P * d) × (Q * d)` by `(Q * d) × (R * d)` `𝔽₂`-matrix
   multiplication into a `SixVsSeven.Circuit` of size `S` (zero extra AND gates, preserving
   `IsQuadratic`) for bit-sliced `P × Q` by `Q × R` `A`-matrix multiplication.
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators Classical
open TruthMines.Core.NumberTheory.Transcendence
open TensorRate
open TruthMines.OddTensorRank
open TruthMines.TetrahedronCircuitExponent

/-! ## Bilinear decomposition bridge to `powerRank (triMatMulTensor K P Q R) 1` -/

/-- Variable alphabet `(Fin P × Fin Q) ⊕ (Fin Q × Fin R)` for `(P × Q) × (Q × R)` matrix inputs. -/
abbrev MatMulVar (P Q R : ℕ) : Type := (Fin P × Fin Q) ⊕ (Fin Q × Fin R)

/-- Single-coordinate indicator vector `e_{idx}` over `K`. -/
def singleVec {K α : Type*} [Zero K] [One K] [DecidableEq α] (idx : α) (x : α) : K :=
  if x = idx then 1 else 0

/-- Formal bilinear polynomial `∑ j : Fin Q, X_{i,j} Y_{j,k}` for output `(i, k)` of `⟨P, Q, R⟩`. -/
noncomputable def formalMatMulPoly (K : Type*) [CommRing K] (P Q R : ℕ)
    (ik : Fin P × Fin R) : MvPolynomial (MatMulVar P Q R) K :=
  ∑ j : Fin Q, MvPolynomial.X (.inl (ik.1, j)) * MvPolynomial.X (.inr (j, ik.2))

/-- Any explicit `Idx`-indexed bilinear decomposition of `⟨P, Q, R⟩` bounds
`powerRank (triMatMulTensor K P Q R) 1` by `Fintype.card Idx`. -/
theorem triMatMulTensor_powerRank_one_le_of_bilinear (K : Type) [Field K]
    {P Q R : ℕ} {Idx : Type} [Fintype Idx]
    (u : Idx → Fin P × Fin Q → K)
    (v : Idx → Fin Q × Fin R → K)
    (w : Idx → Fin P × Fin R → K)
    (hident : ∀ (ab : Fin P × Fin Q) (cd : Fin Q × Fin R) (ik : Fin P × Fin R),
      (∑ idx : Idx, u idx ab * v idx cd * w idx ik) =
        if ik.1 = ab.1 ∧ ab.2 = cd.1 ∧ cd.2 = ik.2 then 1 else 0) :
    powerRank (triMatMulTensor K P Q R) 1 ≤ Fintype.card Idx := by
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  refine (powerRank_le_iff (triMatMulTensor K P Q R) 1 (Fintype.card Idx)).mpr ?_
  refine ⟨fun l s f =>
    match s with
    | 0 => u (e.symm l) (f 0)
    | 1 => v (e.symm l) (f 0)
    | 2 => w (e.symm l) ((f 0).2, (f 0).1), ?_⟩
  intro x
  rw [Fin.prod_univ_one]
  symm
  calc
    (∑ l : Fin (Fintype.card Idx),
        ∏ s : Fin 3,
          (match s with
          | 0 => u (e.symm l) (x 0 0)
          | 1 => v (e.symm l) (x 0 1)
          | 2 => w (e.symm l) ((x 0 2).2, (x 0 2).1)))
      = ∑ idx : Idx, u idx (x 0 0) * v idx (x 0 1) * w idx ((x 0 2).2, (x 0 2).1) := by
        refine Fintype.sum_equiv e.symm _ _ fun l => ?_
        rw [Fin.prod_univ_three, mul_assoc]
    _ = if (x 0 2).2 = (x 0 0).1 ∧ (x 0 0).2 = (x 0 1).1 ∧ (x 0 1).2 = (x 0 2).1 then 1 else 0 :=
        hident (x 0 0) (x 0 1) ((x 0 2).2, (x 0 2).1)
    _ = triMatMulTensor K P Q R (x 0) := by
        unfold triMatMulTensor
        by_cases h1 : (x 0 0).2 = (x 0 1).1 <;>
          by_cases h2 : (x 0 1).2 = (x 0 2).1 <;>
          by_cases h3 : (x 0 2).2 = (x 0 0).1 <;>
          simp [h1, h2, h3]

/-! ## Section 1: Division-Free Nilpotent Dual-Jet Bilinearization -/

/-- Number of multiplication (`.mul`) gates in a `CircuitDag` (`+` and `-` gates contribute `0`). -/
def mulCountDag {K V : Type*} : {m : ℕ} → CircuitDag K V m → ℕ
  | 0, .nil => 0
  | _ + 1, .snoc prev .mul _ _ => mulCountDag prev + 1
  | _ + 1, .snoc prev .add _ _ => mulCountDag prev
  | _ + 1, .snoc prev .sub _ _ => mulCountDag prev

/-- Truncated `(≤ 1, ≤ 1)`-bihomogeneous jet ring `K[X, Y] / ((X)², (Y)²)` tracking constant,
`X`-linear, `Y`-linear, and `(X, Y)`-bilinear components without division by `2`. -/
@[ext]
structure BiJet (K A B : Type*) where
  c00 : K
  c10 : A → K
  c01 : B → K
  c11 : A → B → K

namespace BiJet

section CommRing

variable {K A B : Type*} [CommRing K]

instance : Zero (BiJet K A B) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (BiJet K A B) := ⟨⟨1, 0, 0, 0⟩⟩

instance : Add (BiJet K A B) :=
  ⟨fun p q => ⟨p.c00 + q.c00, p.c10 + q.c10, p.c01 + q.c01, p.c11 + q.c11⟩⟩

instance : Neg (BiJet K A B) :=
  ⟨fun p => ⟨-p.c00, -p.c10, -p.c01, -p.c11⟩⟩

instance : Sub (BiJet K A B) :=
  ⟨fun p q => ⟨p.c00 - q.c00, p.c10 - q.c10, p.c01 - q.c01, p.c11 - q.c11⟩⟩

instance : Mul (BiJet K A B) :=
  ⟨fun p q =>
    { c00 := p.c00 * q.c00
      c10 := fun a => p.c00 * q.c10 a + p.c10 a * q.c00
      c01 := fun b => p.c00 * q.c01 b + p.c01 b * q.c00
      c11 := fun a b =>
        p.c00 * q.c11 a b + p.c11 a b * q.c00 +
          p.c10 a * q.c01 b + p.c01 b * q.c10 a }⟩

instance : NatCast (BiJet K A B) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast (BiJet K A B) := ⟨fun z => ⟨z, 0, 0, 0⟩⟩

@[simp] lemma c00_zero : (0 : BiJet K A B).c00 = 0 := rfl
@[simp] lemma c10_zero (a : A) : (0 : BiJet K A B).c10 a = 0 := rfl
@[simp] lemma c01_zero (b : B) : (0 : BiJet K A B).c01 b = 0 := rfl
@[simp] lemma c11_zero (a : A) (b : B) : (0 : BiJet K A B).c11 a b = 0 := rfl

@[simp] lemma c00_one : (1 : BiJet K A B).c00 = 1 := rfl
@[simp] lemma c10_one (a : A) : (1 : BiJet K A B).c10 a = 0 := rfl
@[simp] lemma c01_one (b : B) : (1 : BiJet K A B).c01 b = 0 := rfl
@[simp] lemma c11_one (a : A) (b : B) : (1 : BiJet K A B).c11 a b = 0 := rfl

@[simp] lemma c00_add (p q : BiJet K A B) : (p + q).c00 = p.c00 + q.c00 := rfl
@[simp] lemma c10_add (p q : BiJet K A B) (a : A) : (p + q).c10 a = p.c10 a + q.c10 a := rfl
@[simp] lemma c01_add (p q : BiJet K A B) (b : B) : (p + q).c01 b = p.c01 b + q.c01 b := rfl
@[simp] lemma c11_add (p q : BiJet K A B) (a : A) (b : B) :
    (p + q).c11 a b = p.c11 a b + q.c11 a b := rfl

@[simp] lemma c00_neg (p : BiJet K A B) : (-p).c00 = -p.c00 := rfl
@[simp] lemma c10_neg (p : BiJet K A B) (a : A) : (-p).c10 a = -p.c10 a := rfl
@[simp] lemma c01_neg (p : BiJet K A B) (b : B) : (-p).c01 b = -p.c01 b := rfl
@[simp] lemma c11_neg (p : BiJet K A B) (a : A) (b : B) : (-p).c11 a b = -p.c11 a b := rfl

@[simp] lemma c00_sub (p q : BiJet K A B) : (p - q).c00 = p.c00 - q.c00 := rfl
@[simp] lemma c10_sub (p q : BiJet K A B) (a : A) : (p - q).c10 a = p.c10 a - q.c10 a := rfl
@[simp] lemma c01_sub (p q : BiJet K A B) (b : B) : (p - q).c01 b = p.c01 b - q.c01 b := rfl
@[simp] lemma c11_sub (p q : BiJet K A B) (a : A) (b : B) :
    (p - q).c11 a b = p.c11 a b - q.c11 a b := rfl

@[simp] lemma c00_mul (p q : BiJet K A B) : (p * q).c00 = p.c00 * q.c00 := rfl
@[simp] lemma c10_mul (p q : BiJet K A B) (a : A) :
    (p * q).c10 a = p.c00 * q.c10 a + p.c10 a * q.c00 := rfl
@[simp] lemma c01_mul (p q : BiJet K A B) (b : B) :
    (p * q).c01 b = p.c00 * q.c01 b + p.c01 b * q.c00 := rfl
@[simp] lemma c11_mul (p q : BiJet K A B) (a : A) (b : B) :
    (p * q).c11 a b =
      p.c00 * q.c11 a b + p.c11 a b * q.c00 +
        p.c10 a * q.c01 b + p.c01 b * q.c10 a := rfl

@[simp] lemma c00_natCast (n : ℕ) : (n : BiJet K A B).c00 = n := rfl
@[simp] lemma c10_natCast (n : ℕ) (a : A) : (n : BiJet K A B).c10 a = 0 := rfl
@[simp] lemma c01_natCast (n : ℕ) (b : B) : (n : BiJet K A B).c01 b = 0 := rfl
@[simp] lemma c11_natCast (n : ℕ) (a : A) (b : B) : (n : BiJet K A B).c11 a b = 0 := rfl

@[simp] lemma c00_intCast (z : ℤ) : (z : BiJet K A B).c00 = z := rfl
@[simp] lemma c10_intCast (z : ℤ) (a : A) : (z : BiJet K A B).c10 a = 0 := rfl
@[simp] lemma c01_intCast (z : ℤ) (b : B) : (z : BiJet K A B).c01 b = 0 := rfl
@[simp] lemma c11_intCast (z : ℤ) (a : A) (b : B) : (z : BiJet K A B).c11 a b = 0 := rfl

private def nsmulJet (n : ℕ) (p : BiJet K A B) : BiJet K A B :=
  ⟨n • p.c00, n • p.c10, n • p.c01, n • p.c11⟩

private def zsmulJet (z : ℤ) (p : BiJet K A B) : BiJet K A B :=
  ⟨z • p.c00, z • p.c10, z • p.c01, z • p.c11⟩

private def npowJet : ℕ → BiJet K A B → BiJet K A B
  | 0, _ => 1
  | n + 1, p => npowJet n p * p

instance : CommRing (BiJet K A B) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulJet
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ n
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul := zsmulJet
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  add_comm a b := by ext <;> exact add_comm _ _
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp
  npow n a := npowJet n a
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_comm a b := by ext <;> simp <;> ring

/-- Scalar embedding `K →+* BiJet K A B`. -/
def constHom (K A B : Type*) [CommRing K] : K →+* BiJet K A B where
  toFun c := ⟨c, 0, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Generator assignment `A ⊕ B → BiJet K A B` sending `.inl a` to `(0, e_a, 0, 0)` and
`.inr b` to `(0, 0, e_b, 0)`. -/
def varJet [DecidableEq A] [DecidableEq B] : A ⊕ B → BiJet K A B
  | .inl a => ⟨0, singleVec a, 0, 0⟩
  | .inr b => ⟨0, 0, singleVec b, 0⟩

/-- Formal `(≤ 1, ≤ 1)`-bihomogeneous jet evaluation homomorphism. -/
noncomputable def evalPoly [DecidableEq A] [DecidableEq B] :
    MvPolynomial (A ⊕ B) K →+* BiJet K A B :=
  MvPolynomial.eval₂Hom (constHom K A B) varJet

lemma evalPoly_formalMatMul_c11 (P Q R : ℕ) (ik : Fin P × Fin R)
    (ab : Fin P × Fin Q) (cd : Fin Q × Fin R) :
    (evalPoly (formalMatMulPoly K P Q R ik)).c11 ab cd =
      if ik.1 = ab.1 ∧ ab.2 = cd.1 ∧ cd.2 = ik.2 then 1 else 0 := by
  unfold formalMatMulPoly
  rw [map_sum]
  have hsum_c11 :
      ∀ (s : Finset (Fin Q)) (f : Fin Q → BiJet K (Fin P × Fin Q) (Fin Q × Fin R)),
        (∑ j ∈ s, f j).c11 ab cd = ∑ j ∈ s, (f j).c11 ab cd := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert j s hj ih => rw [Finset.sum_insert hj, c11_add, ih, Finset.sum_insert hj]
  rw [hsum_c11]
  have hterm : ∀ j : Fin Q,
      (evalPoly (MvPolynomial.X (.inl (ik.1, j) : MatMulVar P Q R) *
        MvPolynomial.X (.inr (j, ik.2)))).c11 ab cd =
        if j = ab.2 ∧ ik.1 = ab.1 ∧ cd.1 = j ∧ cd.2 = ik.2 then (1 : K) else 0 := by
    intro j
    rw [map_mul]
    simp only [evalPoly, MvPolynomial.eval₂Hom_X', varJet, c11_mul, singleVec,
      Pi.zero_apply, mul_zero, add_zero, zero_add]
    rcases ab with ⟨a, b⟩
    rcases cd with ⟨c, d⟩
    split_ifs <;> simp_all [Prod.ext_iff]
  simp_rw [hterm]
  by_cases h : ik.1 = ab.1 ∧ ab.2 = cd.1 ∧ cd.2 = ik.2
  · rcases h with ⟨h1, h2, h3⟩
    rw [Finset.sum_eq_single ab.2]
    · simp [h1, h2, h3]
    · intro j _ hj
      rw [ite_eq_right_iff]
      rintro ⟨rfl, _⟩
      exact absurd rfl hj
    · intro habs
      exact absurd (Finset.mem_univ ab.2) habs
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨rfl, h1, hcd1, h3⟩
    exact False.elim (h ⟨h1, hcd1.symm, h3⟩)

end CommRing

end BiJet

/-- Structural Strassen bilinearization of any division-free `CircuitDag`: the `(1, 1)`-bihomogeneous
components of all wires in `d` lie in the `K`-span of a common family of `2 * mulCountDag d`
rank-`1` bilinear forms. -/
theorem circuitDag_c11_span {K A B : Type*} [CommRing K] [DecidableEq A] [DecidableEq B] :
    ∀ {m : ℕ} (d : CircuitDag K (A ⊕ B) m),
      ∃ (u : Fin (mulCountDag d) × Bool → A → K)
        (v : Fin (mulCountDag d) × Bool → B → K)
        (coeff : WireRef K (A ⊕ B) m → Fin (mulCountDag d) × Bool → K),
        ∀ (w : WireRef K (A ⊕ B) m) (a : A) (b : B),
          (BiJet.evalPoly (evalWire d w)).c11 a b =
            ∑ idx : Fin (mulCountDag d) × Bool, coeff w idx * u idx a * v idx b
  | 0, .nil => by
    have : IsEmpty (Fin (mulCountDag (.nil : CircuitDag K (A ⊕ B) 0)) × Bool) :=
      ⟨fun x => x.1.elim0⟩
    refine ⟨fun i => i.1.elim0, fun i => i.1.elim0, fun _ i => i.1.elim0, ?_⟩
    intro w a b
    rw [Fintype.sum_empty]
    rcases w with (x | y) | (c | i)
    · simp [BiJet.evalPoly, BiJet.varJet]
    · simp [BiJet.evalPoly, BiJet.varJet]
    · simp [BiJet.evalPoly, BiJet.constHom]
    · exact i.elim0
  | m + 1, .snoc prev .add lhs rhs => by
    obtain ⟨u, v, coeff, hprev⟩ := circuitDag_c11_span prev
    refine ⟨u, v, fun w idx =>
      match w with
      | .inl x => coeff (.inl x) idx
      | .inr (.inl c) => coeff (.inr (.inl c)) idx
      | .inr (.inr i) =>
          Fin.lastCases (coeff lhs idx + coeff rhs idx)
            (fun j => coeff (.inr (.inr j)) idx) i, ?_⟩
    intro w a b
    rcases w with x | (c | i)
    · exact hprev (.inl x) a b
    · exact hprev (.inr (.inl c)) a b
    · refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.lastCases_last, evalWire_last, GateOp.applyPoly, map_add, BiJet.c11_add,
          hprev lhs a b, hprev rhs a b, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        ring
      · intro j
        simp only [Fin.lastCases_castSucc]
        exact (congrArg (fun p => (BiJet.evalPoly p).c11 a b)
          (evalWire_weaken prev .add lhs rhs (.inr (.inr j)))).trans (hprev (.inr (.inr j)) a b)
  | m + 1, .snoc prev .sub lhs rhs => by
    obtain ⟨u, v, coeff, hprev⟩ := circuitDag_c11_span prev
    refine ⟨u, v, fun w idx =>
      match w with
      | .inl x => coeff (.inl x) idx
      | .inr (.inl c) => coeff (.inr (.inl c)) idx
      | .inr (.inr i) =>
          Fin.lastCases (coeff lhs idx - coeff rhs idx)
            (fun j => coeff (.inr (.inr j)) idx) i, ?_⟩
    intro w a b
    rcases w with x | (c | i)
    · exact hprev (.inl x) a b
    · exact hprev (.inr (.inl c)) a b
    · refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.lastCases_last, evalWire_last, GateOp.applyPoly, map_sub, BiJet.c11_sub,
          hprev lhs a b, hprev rhs a b, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        ring
      · intro j
        simp only [Fin.lastCases_castSucc]
        exact (congrArg (fun p => (BiJet.evalPoly p).c11 a b)
          (evalWire_weaken prev .sub lhs rhs (.inr (.inr j)))).trans (hprev (.inr (.inr j)) a b)
  | m + 1, .snoc prev .mul lhs rhs => by
    obtain ⟨u, v, coeff, hprev⟩ := circuitDag_c11_span prev
    let jL := BiJet.evalPoly (evalWire prev lhs)
    let jR := BiJet.evalPoly (evalWire prev rhs)
    let u' : Fin (mulCountDag prev + 1) × Bool → A → K := fun idx =>
      Fin.lastCases (fun a => if idx.2 then jR.c10 a else jL.c10 a)
        (fun g => u (g, idx.2)) idx.1
    let v' : Fin (mulCountDag prev + 1) × Bool → B → K := fun idx =>
      Fin.lastCases (fun b => if idx.2 then jL.c01 b else jR.c01 b)
        (fun g => v (g, idx.2)) idx.1
    let liftCoeff (f : Fin (mulCountDag prev) × Bool → K) :
        Fin (mulCountDag prev + 1) × Bool → K := fun idx =>
      Fin.lastCases 0 (fun g => f (g, idx.2)) idx.1
    have hlift : ∀ (f : Fin (mulCountDag prev) × Bool → K) (a : A) (b : B),
        (∑ idx : Fin (mulCountDag prev + 1) × Bool, liftCoeff f idx * u' idx a * v' idx b) =
          ∑ idx : Fin (mulCountDag prev) × Bool, f idx * u idx a * v idx b := by
      intro f a b
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      simp [liftCoeff, u', v']
    let lastCoeff : Fin (mulCountDag prev + 1) × Bool → K := fun idx =>
      Fin.lastCases 1
        (fun g => jL.c00 * coeff rhs (g, idx.2) + jR.c00 * coeff lhs (g, idx.2)) idx.1
    change ∃ (u : Fin (mulCountDag prev + 1) × Bool → A → K)
        (v : Fin (mulCountDag prev + 1) × Bool → B → K)
        (coeff : WireRef K (A ⊕ B) (m + 1) → Fin (mulCountDag prev + 1) × Bool → K),
        ∀ (w : WireRef K (A ⊕ B) (m + 1)) (a : A) (b : B),
          (BiJet.evalPoly (evalWire (.snoc prev .mul lhs rhs) w)).c11 a b =
            ∑ idx : Fin (mulCountDag prev + 1) × Bool, coeff w idx * u idx a * v idx b
    refine ⟨u', v', fun w =>
      match w with
      | .inl x => liftCoeff (coeff (.inl x))
      | .inr (.inl c) => liftCoeff (coeff (.inr (.inl c)))
      | .inr (.inr i) =>
          Fin.lastCases lastCoeff (fun j => liftCoeff (coeff (.inr (.inr j)))) i, ?_⟩
    intro w a b
    rcases w with x | (c | i)
    · dsimp only
      rw [hlift]
      exact hprev (.inl x) a b
    · dsimp only
      rw [hlift]
      exact hprev (.inr (.inl c)) a b
    · refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.lastCases_last, evalWire_last, GateOp.applyPoly, map_mul, BiJet.c11_mul]
        change jL.c00 * jR.c11 a b + jL.c11 a b * jR.c00 +
            jL.c10 a * jR.c01 b + jL.c01 b * jR.c10 a = _
        rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
        simp only [lastCoeff, u', v', Fin.lastCases_castSucc, Fin.lastCases_last,
          Fintype.sum_bool, one_mul]
        have hsum :
            (∑ g : Fin (mulCountDag prev),
              ((jL.c00 * coeff rhs (g, true) + jR.c00 * coeff lhs (g, true)) *
                  u (g, true) a * v (g, true) b +
                (jL.c00 * coeff rhs (g, false) + jR.c00 * coeff lhs (g, false)) *
                  u (g, false) a * v (g, false) b)) =
              jL.c00 * jR.c11 a b + jL.c11 a b * jR.c00 := by
          have hL := hprev lhs a b
          have hR := hprev rhs a b
          change jL.c11 a b = _ at hL
          change jR.c11 a b = _ at hR
          rw [hL, hR, Fintype.sum_prod_type, Fintype.sum_prod_type,
            Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [Fintype.sum_bool]
          ring
        rw [hsum]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      · intro j
        simp only [Fin.lastCases_castSucc]
        rw [hlift]
        exact (congrArg (fun p => (BiJet.evalPoly p).c11 a b)
          (evalWire_weaken prev .mul lhs rhs (.inr (.inr j)))).trans (hprev (.inr (.inr j)) a b)

/-- Every circuit whose formal `(1, 1)`-bihomogeneous jet matches `formalMatMulPoly` satisfies
`powerRank (triMatMulTensor K P Q R) 1 ≤ 2 * mulCountDag C.dag`. -/
theorem multiCircuit_powerRank_le_twice_mulGates_of_c11_eq (K : Type) [Field K]
    {P Q R : ℕ} (C : MultiCircuit K (MatMulVar P Q R) (Fin P × Fin R))
    (hc11 : ∀ (ik : Fin P × Fin R) (ab : Fin P × Fin Q) (cd : Fin Q × Fin R),
      (BiJet.evalPoly (C.eval ik)).c11 ab cd =
        (BiJet.evalPoly (formalMatMulPoly K P Q R ik)).c11 ab cd) :
    powerRank (triMatMulTensor K P Q R) 1 ≤ 2 * mulCountDag C.dag := by
  obtain ⟨u, v, coeff, hspan⟩ := circuitDag_c11_span C.dag
  have hbound := triMatMulTensor_powerRank_one_le_of_bilinear K u v
    (fun idx ik => coeff (C.outs ik) idx)
    (fun ab cd ik => by
      have hcomm :
          (∑ idx : Fin (mulCountDag C.dag) × Bool, u idx ab * v idx cd * coeff (C.outs ik) idx) =
            ∑ idx : Fin (mulCountDag C.dag) × Bool, coeff (C.outs ik) idx * u idx ab * v idx cd :=
        Finset.sum_congr rfl fun idx _ => by ring
      rw [hcomm, ← hspan (C.outs ik) ab cd]
      change (BiJet.evalPoly (C.eval ik)).c11 ab cd = _
      rw [hc11 ik ab cd, BiJet.evalPoly_formalMatMul_c11])
  simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] using hbound

/-- **Division-Free Formal Circuit Strassen Bilinearization**:
Over every field `K` (including characteristic `2`), any division-free `{+, -, ×}` circuit `C`
formally computing `⟨P, Q, R⟩` satisfies
`powerRank (triMatMulTensor K P Q R) 1 ≤ 2 * mulCountDag C.dag`. -/
theorem formal_multiCircuit_powerRank_le_twice_mulGates (K : Type) [Field K]
    {P Q R : ℕ} (C : MultiCircuit K (MatMulVar P Q R) (Fin P × Fin R))
    (hformal : ∀ ik : Fin P × Fin R, C.eval ik = formalMatMulPoly K P Q R ik) :
    powerRank (triMatMulTensor K P Q R) 1 ≤ 2 * mulCountDag C.dag :=
  multiCircuit_powerRank_le_twice_mulGates_of_c11_eq K C fun ik ab cd => by rw [hformal ik]

/-! ## Section 2: Finite-Field Functional Survival (`2 ^ d ≤ |F|`) vs. Frobenius Collapse -/

/-- Per-wire multiplicative depth of a `CircuitDag`: input leaves and constants have depth `0`,
`+`/`-` gates take `max`, and `×` gates take `max + 1`. -/
def wireMulDepth {K V : Type*} : {m : ℕ} → CircuitDag K V m → WireRef K V m → ℕ
  | 0, .nil, _ => 0
  | _ + 1, .snoc prev op lhs rhs, w =>
      match w with
      | .inl _ => 0
      | .inr (.inl _) => 0
      | .inr (.inr i) =>
          Fin.lastCases
            (match op with
            | .mul => max (wireMulDepth prev lhs) (wireMulDepth prev rhs) + 1
            | .add | .sub => max (wireMulDepth prev lhs) (wireMulDepth prev rhs))
            (fun j => wireMulDepth prev (.inr (.inr j))) i

@[simp]
lemma wireMulDepth_inl {K V : Type*} {m : ℕ} (d : CircuitDag K V m) (v : V) :
    wireMulDepth d (.inl v) = 0 := by
  cases d <;> rfl

@[simp]
lemma wireMulDepth_const {K V : Type*} {m : ℕ} (d : CircuitDag K V m) (c : K) :
    wireMulDepth d (.inr (.inl c)) = 0 := by
  cases d <;> rfl

@[simp]
lemma wireMulDepth_weaken {K V : Type*} {m : ℕ} (d : CircuitDag K V m)
    (op : GateOp) (lhs rhs w : WireRef K V m) :
    wireMulDepth (.snoc d op lhs rhs) (WireRef.weaken w) = wireMulDepth d w := by
  rcases w with v | (c | j) <;> cases op <;> simp [WireRef.weaken, wireMulDepth]

@[simp]
lemma wireMulDepth_last_add {K V : Type*} {m : ℕ} (d : CircuitDag K V m)
    (lhs rhs : WireRef K V m) :
    wireMulDepth (.snoc d .add lhs rhs) (.inr (.inr (Fin.last m))) =
      max (wireMulDepth d lhs) (wireMulDepth d rhs) := by
  simp [wireMulDepth]

@[simp]
lemma wireMulDepth_last_sub {K V : Type*} {m : ℕ} (d : CircuitDag K V m)
    (lhs rhs : WireRef K V m) :
    wireMulDepth (.snoc d .sub lhs rhs) (.inr (.inr (Fin.last m))) =
      max (wireMulDepth d lhs) (wireMulDepth d rhs) := by
  simp [wireMulDepth]

@[simp]
lemma wireMulDepth_last_mul {K V : Type*} {m : ℕ} (d : CircuitDag K V m)
    (lhs rhs : WireRef K V m) :
    wireMulDepth (.snoc d .mul lhs rhs) (.inr (.inr (Fin.last m))) =
      max (wireMulDepth d lhs) (wireMulDepth d rhs) + 1 := by
  simp [wireMulDepth]

/-- Two-parameter axis assignment `(s • e_a, t • e_b)` on `A ⊕ B`. -/
def axisAssign {K A B : Type*} [Zero K] [DecidableEq A] [DecidableEq B]
    (a : A) (b : B) (s t : K) : A ⊕ B → K
  | .inl a' => if a' = a then s else 0
  | .inr b' => if b' = b then t else 0

/-- Restrict `MvPolynomial (A ⊕ B) K` to the two-variable polynomial ring `(K[s])[t]` along
`(s • e_a, t • e_b)`. -/
noncomputable def slicePoly {K A B : Type*} [CommRing K] [DecidableEq A] [DecidableEq B]
    (a : A) (b : B) : MvPolynomial (A ⊕ B) K →+* Polynomial (Polynomial K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) fun v =>
    match v with
    | .inl a' => if a' = a then Polynomial.C Polynomial.X else 0
    | .inr b' => if b' = b then Polynomial.X else 0

/-- Evaluate `f ∈ (K[s])[t]` at `(s, t) ∈ K × K`. -/
noncomputable def eval2Slice {K : Type*} [CommRing K] (s t : K) :
    Polynomial (Polynomial K) →+* K :=
  (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (Polynomial.evalRingHom s))

lemma eval2Slice_slicePoly {K A B : Type*} [CommRing K] [DecidableEq A] [DecidableEq B]
    (a : A) (b : B) (s t : K) (q : MvPolynomial (A ⊕ B) K) :
    eval2Slice s t (slicePoly a b q) = MvPolynomial.eval (axisAssign a b s t) q := by
  have hhom : (eval2Slice s t).comp (slicePoly a b) =
      MvPolynomial.eval (axisAssign a b s t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [eval2Slice, slicePoly]
    · rintro (a' | b')
      · by_cases h : a' = a <;> simp [eval2Slice, slicePoly, axisAssign, h]
      · by_cases h : b' = b <;> simp [eval2Slice, slicePoly, axisAssign, h]
  exact RingHom.congr_fun hhom q

private lemma poly_mul_coeff_one {R : Type*} [CommRing R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp

private noncomputable def polyToUnitJet (K : Type*) [CommRing K] :
    Polynomial (Polynomial K) →+* BiJet K Unit Unit where
  toFun f :=
    { c00 := (f.coeff 0).coeff 0
      c10 := fun _ => (f.coeff 0).coeff 1
      c01 := fun _ => (f.coeff 1).coeff 0
      c11 := fun _ _ => (f.coeff 1).coeff 1 }
  map_one' := by
    ext <;> simp [Polynomial.coeff_one]
  map_zero' := by
    ext <;> simp
  map_add' f g := by
    ext <;> simp
  map_mul' f g := by
    refine BiJet.ext ?_ (funext fun _ => ?_) (funext fun _ => ?_) (funext fun _ => funext fun _ => ?_)
    · change ((f * g).coeff 0).coeff 0 = (f.coeff 0).coeff 0 * (g.coeff 0).coeff 0
      rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero]
    · change ((f * g).coeff 0).coeff 1 =
        (f.coeff 0).coeff 0 * (g.coeff 0).coeff 1 + (f.coeff 0).coeff 1 * (g.coeff 0).coeff 0
      rw [Polynomial.mul_coeff_zero, poly_mul_coeff_one]
    · change ((f * g).coeff 1).coeff 0 =
        (f.coeff 0).coeff 0 * (g.coeff 1).coeff 0 + (f.coeff 1).coeff 0 * (g.coeff 0).coeff 0
      rw [poly_mul_coeff_one, Polynomial.coeff_add, Polynomial.mul_coeff_zero,
        Polynomial.mul_coeff_zero]
    · change ((f * g).coeff 1).coeff 1 =
        (f.coeff 0).coeff 0 * (g.coeff 1).coeff 1 + (f.coeff 1).coeff 1 * (g.coeff 0).coeff 0 +
          (f.coeff 0).coeff 1 * (g.coeff 1).coeff 0 + (f.coeff 1).coeff 0 * (g.coeff 0).coeff 1
      rw [poly_mul_coeff_one, Polynomial.coeff_add, poly_mul_coeff_one, poly_mul_coeff_one]
      ring

private def projUnitJet {K A B : Type*} [CommRing K] (a : A) (b : B) :
    BiJet K A B →+* BiJet K Unit Unit where
  toFun j :=
    { c00 := j.c00
      c10 := fun _ => j.c10 a
      c01 := fun _ => j.c01 b
      c11 := fun _ _ => j.c11 a b }
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma slicePoly_coeff_one_one {K A B : Type*} [CommRing K] [DecidableEq A] [DecidableEq B]
    (a : A) (b : B) (q : MvPolynomial (A ⊕ B) K) :
    ((slicePoly a b q).coeff 1).coeff 1 = (BiJet.evalPoly q).c11 a b := by
  have hhom : (polyToUnitJet K).comp (slicePoly a b) =
      (projUnitJet a b).comp (BiJet.evalPoly (K := K) (A := A) (B := B)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      ext <;> simp [polyToUnitJet, projUnitJet, slicePoly, BiJet.evalPoly, BiJet.constHom]
    · rintro (a' | b')
      · by_cases h : a' = a
        · subst h
          ext <;> simp [polyToUnitJet, projUnitJet, slicePoly, BiJet.evalPoly, BiJet.varJet,
            singleVec]
        · have h' : a ≠ a' := Ne.symm h
          ext <;> simp [polyToUnitJet, projUnitJet, slicePoly, BiJet.evalPoly, BiJet.varJet,
            singleVec, h, h']
      · by_cases h : b' = b
        · subst h
          ext <;> simp [polyToUnitJet, projUnitJet, slicePoly, BiJet.evalPoly, BiJet.varJet,
            singleVec, Polynomial.coeff_one]
        · have h' : b ≠ b' := Ne.symm h
          ext <;> simp [polyToUnitJet, projUnitJet, slicePoly, BiJet.evalPoly, BiJet.varJet,
            singleVec, h, h']
  exact congrArg (fun z : BiJet K Unit Unit => z.c11 () ()) (RingHom.congr_fun hhom q)

/-- Every monomial `s^k t^l` occurring in `slicePoly a b (evalWire d w)` satisfies
`k + l ≤ 2 ^ wireMulDepth d w`. -/
lemma slicePoly_totalDegree_le_two_pow {K A B : Type*} [CommRing K]
    [DecidableEq A] [DecidableEq B] (a : A) (b : B) :
    ∀ {m : ℕ} (d : CircuitDag K (A ⊕ B) m) (w : WireRef K (A ⊕ B) m) {k l : ℕ},
      ((slicePoly a b (evalWire d w)).coeff l).coeff k ≠ 0 →
        k + l ≤ 2 ^ wireMulDepth d w
  | 0, .nil, w, k, l, hne => by
    rcases w with (a' | b') | (c | i)
    · simp only [evalWire_inl, slicePoly, MvPolynomial.eval₂Hom_X', wireMulDepth, pow_zero] at hne ⊢
      by_cases ha : a' = a
      · simp only [ha, ↓reduceIte] at hne
        by_cases hl : l = 0
        · subst hl
          rw [Polynomial.coeff_C_zero] at hne
          by_cases hk : k = 1
          · omega
          · have hk' : 1 ≠ k := Ne.symm hk
            simp [Polynomial.coeff_X, hk'] at hne
        · rw [Polynomial.coeff_C_of_ne_zero hl, Polynomial.coeff_zero] at hne
          exact absurd rfl hne
      · simp [ha] at hne
    · simp only [evalWire_inl, slicePoly, MvPolynomial.eval₂Hom_X', wireMulDepth, pow_zero] at hne ⊢
      by_cases hb : b' = b
      · simp only [hb, ↓reduceIte] at hne
        by_cases hl : l = 1
        · subst hl
          rw [Polynomial.coeff_X_one] at hne
          by_cases hk : k = 0
          · omega
          · simp [Polynomial.coeff_one, hk] at hne
        · have hl' : 1 ≠ l := Ne.symm hl
          simp [Polynomial.coeff_X, hl'] at hne
      · simp [hb] at hne
    · simp only [evalWire_const, slicePoly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        wireMulDepth, pow_zero] at hne ⊢
      by_cases hl : l = 0
      · subst hl
        rw [Polynomial.coeff_C_zero] at hne
        by_cases hk : k = 0
        · omega
        · rw [Polynomial.coeff_C_of_ne_zero hk] at hne
          exact absurd rfl hne
      · rw [Polynomial.coeff_C_of_ne_zero hl, Polynomial.coeff_zero] at hne
        exact absurd rfl hne
    · exact i.elim0
  | m + 1, .snoc prev op lhs rhs, w, k, l, hne => by
    rcases w with v | (c | i)
    · simpa [wireMulDepth_inl] using slicePoly_totalDegree_le_two_pow a b prev (.inl v) hne
    · simpa [wireMulDepth_const] using slicePoly_totalDegree_le_two_pow a b prev (.inr (.inl c)) hne
    · revert hne
      refine Fin.lastCases ?_ ?_ i
      · intro hne_last
        rw [evalWire_last] at hne_last
        rcases op with _ | _ | _
        · simp only [GateOp.applyPoly, map_add, Polynomial.coeff_add,
            wireMulDepth_last_add] at hne_last ⊢
          have hor : ((slicePoly a b (evalWire prev lhs)).coeff l).coeff k ≠ 0 ∨
              ((slicePoly a b (evalWire prev rhs)).coeff l).coeff k ≠ 0 := by
            by_contra! hboth
            rw [hboth.1, hboth.2, add_zero] at hne_last
            exact hne_last rfl
          rcases hor with hL | hR
          · exact (slicePoly_totalDegree_le_two_pow a b prev lhs hL).trans
              (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
          · exact (slicePoly_totalDegree_le_two_pow a b prev rhs hR).trans
              (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
        · simp only [GateOp.applyPoly, map_sub, Polynomial.coeff_sub,
            wireMulDepth_last_sub] at hne_last ⊢
          have hor : ((slicePoly a b (evalWire prev lhs)).coeff l).coeff k ≠ 0 ∨
              ((slicePoly a b (evalWire prev rhs)).coeff l).coeff k ≠ 0 := by
            by_contra! hboth
            rw [hboth.1, hboth.2, sub_zero] at hne_last
            exact hne_last rfl
          rcases hor with hL | hR
          · exact (slicePoly_totalDegree_le_two_pow a b prev lhs hL).trans
              (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
          · exact (slicePoly_totalDegree_le_two_pow a b prev rhs hR).trans
              (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
        · simp only [GateOp.applyPoly, map_mul, wireMulDepth_last_mul] at hne_last ⊢
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Polynomial.finsetSum_coeff] at hne_last
          obtain ⟨p1, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_last
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hp_ne
          obtain ⟨q1, hq, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp_ne
          have hL := slicePoly_totalDegree_le_two_pow a b prev lhs
            (left_ne_zero_of_mul hq_ne)
          have hR := slicePoly_totalDegree_le_two_pow a b prev rhs
            (right_ne_zero_of_mul hq_ne)
          have hp_lt : p1 < l + 1 := Finset.mem_range.mp hp
          have hq_lt : q1 < k + 1 := Finset.mem_range.mp hq
          have h1 : 2 ^ wireMulDepth prev lhs ≤
              2 ^ max (wireMulDepth prev lhs) (wireMulDepth prev rhs) :=
            Nat.pow_le_pow_right (by omega) (le_max_left _ _)
          have h2 : 2 ^ wireMulDepth prev rhs ≤
              2 ^ max (wireMulDepth prev lhs) (wireMulDepth prev rhs) :=
            Nat.pow_le_pow_right (by omega) (le_max_right _ _)
          rw [Nat.pow_succ]
          omega
      · intro j hne_cast
        have hcast : evalWire (.snoc prev op lhs rhs) (.inr (.inr j.castSucc)) =
            evalWire prev (.inr (.inr j)) :=
          evalWire_weaken prev op lhs rhs (.inr (.inr j))
        rw [hcast] at hne_cast
        change k + l ≤ 2 ^ wireMulDepth (.snoc prev op lhs rhs) (WireRef.weaken (.inr (.inr j)))
        rw [wireMulDepth_weaken]
        exact slicePoly_totalDegree_le_two_pow a b prev (.inr (.inr j)) hne_cast

private lemma slicePoly_formalMatMul_totalDegree {K : Type*} [CommRing K]
    (P Q R : ℕ) (ik : Fin P × Fin R) (ab : Fin P × Fin Q) (cd : Fin Q × Fin R)
    {k l : ℕ} (hne : ((slicePoly ab cd (formalMatMulPoly K P Q R ik)).coeff l).coeff k ≠ 0) :
    k + l ≤ 2 := by
  unfold formalMatMulPoly at hne
  rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.finsetSum_coeff] at hj
  obtain ⟨p1, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hp_ne
  obtain ⟨q1, hq, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp_ne
  have hX : q1 + p1 ≤ 1 := by
    have hL := left_ne_zero_of_mul hq_ne
    simp only [slicePoly, MvPolynomial.eval₂Hom_X'] at hL
    by_cases h1 : (ik.1, j) = ab
    · simp only [h1, ↓reduceIte] at hL
      by_cases hp1 : p1 = 0
      · subst hp1
        rw [Polynomial.coeff_C_zero] at hL
        by_cases hq1 : q1 = 1
        · omega
        · have hq1' : 1 ≠ q1 := Ne.symm hq1
          simp [Polynomial.coeff_X, hq1'] at hL
      · rw [Polynomial.coeff_C_of_ne_zero hp1, Polynomial.coeff_zero] at hL
        exact absurd rfl hL
    · simp [h1] at hL
  have hY : (k - q1) + (l - p1) ≤ 1 := by
    have hR := right_ne_zero_of_mul hq_ne
    simp only [slicePoly, MvPolynomial.eval₂Hom_X'] at hR
    by_cases h2 : (j, ik.2) = cd
    · simp only [h2, ↓reduceIte] at hR
      by_cases hp2 : l - p1 = 1
      · rw [hp2, Polynomial.coeff_X_one] at hR
        by_cases hq2 : k - q1 = 0
        · omega
        · simp [Polynomial.coeff_one, hq2] at hR
      · have hp2' : 1 ≠ l - p1 := Ne.symm hp2
        simp [Polynomial.coeff_X, hp2'] at hR
    · simp [h2] at hR
  have hp_lt : p1 < l + 1 := Finset.mem_range.mp hp
  have hq_lt : q1 < k + 1 := Finset.mem_range.mp hq
  omega

/-- Cross-difference operator `f(s, t) - f(s, 0) - f(0, t) + f(0, 0)` on `(K[s])[t]`, killing all
pure-`s` (`l = 0`) and pure-`t` (`k = 0`) terms while preserving every `k ≥ 1, l ≥ 1` coefficient. -/
noncomputable def crossPoly {K : Type*} [CommRing K]
    (f : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  let evS0 : Polynomial K →+* Polynomial K := Polynomial.C.comp Polynomial.constantCoeff
  let evT0 : Polynomial (Polynomial K) →+* Polynomial (Polynomial K) :=
    Polynomial.C.comp Polynomial.constantCoeff
  f - evT0 f - f.map evS0 + evT0 (f.map evS0)

lemma eval2Slice_crossPoly {K : Type*} [CommRing K] (s t : K)
    (f : Polynomial (Polynomial K)) :
    eval2Slice s t (crossPoly f) =
      eval2Slice s t f - eval2Slice s 0 f - eval2Slice 0 t f + eval2Slice 0 0 f := by
  have hcomp :
      (Polynomial.evalRingHom s).comp
        (Polynomial.C.comp (Polynomial.constantCoeff (R := K))) =
        Polynomial.evalRingHom (0 : K) := by
    ext p <;> simp
  unfold crossPoly eval2Slice
  simp only [map_add, map_sub, RingHom.comp_apply, Polynomial.coe_evalRingHom,
    Polynomial.coe_mapRingHom, Polynomial.map_map, hcomp, Polynomial.map_C,
    Polynomial.eval_C, Polynomial.constantCoeff_apply, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_map]

lemma crossPoly_coeff_zero {K : Type*} [CommRing K] (f : Polynomial (Polynomial K)) :
    (crossPoly f).coeff 0 = 0 := by
  unfold crossPoly
  simp

lemma crossPoly_coeff_coeff_zero {K : Type*} [CommRing K] (f : Polynomial (Polynomial K))
    (l : ℕ) : ((crossPoly f).coeff l).coeff 0 = 0 := by
  by_cases hl : l = 0
  · subst hl
    rw [crossPoly_coeff_zero, Polynomial.coeff_zero]
  · unfold crossPoly
    simp [Polynomial.coeff_C_of_ne_zero hl]

lemma crossPoly_coeff_pos_pos {K : Type*} [CommRing K] (f : Polynomial (Polynomial K))
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ((crossPoly f).coeff l).coeff k = (f.coeff l).coeff k := by
  have hk0 : k ≠ 0 := by omega
  have hl0 : l ≠ 0 := by omega
  unfold crossPoly
  simp [Polynomial.coeff_C_of_ne_zero hl0, Polynomial.coeff_C_of_ne_zero hk0]

lemma crossPoly_natDegree_le {K : Type*} [CommRing K] {f : Polynomial (Polynomial K)}
    {M : ℕ} (hdeg : ∀ {k l : ℕ}, ((f.coeff l).coeff k ≠ 0) → k + l ≤ M) :
    (crossPoly f).natDegree ≤ M - 1 ∧ ∀ l : ℕ, ((crossPoly f).coeff l).natDegree ≤ M - 1 := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun l hl => ?_,
    fun l => Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_⟩
  · have hl_pos : 0 < l := by omega
    by_contra hne
    obtain ⟨k, hk_ne⟩ : ∃ k, ((crossPoly f).coeff l).coeff k ≠ 0 := by
      by_contra! hall
      apply hne
      ext k
      simpa using hall k
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      exact hk_ne (crossPoly_coeff_coeff_zero f l)
    rw [crossPoly_coeff_pos_pos f hk_pos hl_pos] at hk_ne
    have hsum := hdeg hk_ne
    omega
  · by_cases hl0 : l = 0
    · subst hl0
      rw [crossPoly_coeff_zero, Polynomial.coeff_zero]
    · have hl_pos : 0 < l := by omega
      have hk_pos : 0 < k := by omega
      rw [crossPoly_coeff_pos_pos f hk_pos hl_pos]
      by_contra hne
      have hsum := hdeg hne
      omega

private lemma poly_eq_zero_of_natDegree_lt_card {F : Type*} [Field F] [Fintype F]
    {p : Polynomial F} (hdeg : p.natDegree < Fintype.card F)
    (heval : ∀ x : F, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hsub : (Finset.univ : Finset F) ⊆ p.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    exact heval x
  have hcard : Fintype.card F ≤ p.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))
  omega

/-- **Finite-Field Functional Survival Below the Frobenius Threshold (`2 ^ d ≤ |F|`)**:
Over any finite field `F`, if a division-free `{+, -, ×}` circuit `C` has wire multiplicative
depth at most `d` with `2 ^ d ≤ Fintype.card F` and agrees with `⟨P, Q, R⟩` merely on `≤ 1`-hot
scalar-axis matrix pairs `(s • E_{a,b}, t • E_{c,d})`, then Strassen's bound survives in full:
`powerRank (triMatMulTensor F P Q R) 1 ≤ 2 * mulCountDag C.dag`. -/
theorem functional_multiCircuit_powerRank_le_twice_mulGates_of_mulDepth_le
    (F : Type) [Field F] [Fintype F] {P Q R d : ℕ}
    (C : MultiCircuit F (MatMulVar P Q R) (Fin P × Fin R))
    (hdepth : ∀ ik : Fin P × Fin R, wireMulDepth C.dag (C.outs ik) ≤ d)
    (hcard : 2 ^ d ≤ Fintype.card F)
    (haxis : ∀ (ab : Fin P × Fin Q) (cd : Fin Q × Fin R) (s t : F) (ik : Fin P × Fin R),
      MvPolynomial.eval (axisAssign ab cd s t) (C.eval ik) =
        MvPolynomial.eval (axisAssign ab cd s t) (formalMatMulPoly F P Q R ik)) :
    powerRank (triMatMulTensor F P Q R) 1 ≤ 2 * mulCountDag C.dag := by
  have hcard_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  refine multiCircuit_powerRank_le_twice_mulGates_of_c11_eq F C fun ik ab cd => ?_
  let fC := slicePoly ab cd (C.eval ik)
  let fM := slicePoly ab cd (formalMatMulPoly F P Q R ik)
  let Δ := crossPoly fC - crossPoly fM
  have hfC_deg := crossPoly_natDegree_le (M := 2 ^ d) fun {k l} hne =>
    (slicePoly_totalDegree_le_two_pow ab cd C.dag (C.outs ik) hne).trans
      (Nat.pow_le_pow_right (by omega) (hdepth ik))
  have hfM_deg := crossPoly_natDegree_le (M := 2)
    (slicePoly_formalMatMul_totalDegree (K := F) P Q R ik ab cd)
  have hmax_lt : max (2 ^ d - 1) 1 < Fintype.card F := by
    have hpos : 0 < 2 ^ d := Nat.pos_of_ne_zero (by positivity)
    exact max_lt (by omega) hcard_gt1
  have hΔ_t : Δ.natDegree < Fintype.card F := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt ?_
    exact (max_le_max hfC_deg.1 (by simpa using hfM_deg.1)).trans_lt hmax_lt
  have hΔ_s : ∀ l : ℕ, (Δ.coeff l).natDegree < Fintype.card F := fun l => by
    rw [Polynomial.coeff_sub]
    refine (Polynomial.natDegree_sub_le _ _).trans_lt ?_
    exact (max_le_max (hfC_deg.2 l) (by simpa using hfM_deg.2 l)).trans_lt hmax_lt
  have hΔ_eval : ∀ s t : F, ((Δ.map (Polynomial.evalRingHom s)).eval t) = 0 := by
    intro s t
    change eval2Slice s t Δ = 0
    simp only [Δ, map_sub, eval2Slice_crossPoly, fC, fM, eval2Slice_slicePoly, haxis]
    ring
  have hcoeff1_eval : ∀ s : F, (Δ.coeff 1).eval s = 0 := by
    intro s
    have hmap_deg : (Δ.map (Polynomial.evalRingHom s)).natDegree < Fintype.card F :=
      (Polynomial.natDegree_map_le).trans_lt hΔ_t
    have hmap_zero : Δ.map (Polynomial.evalRingHom s) = 0 :=
      poly_eq_zero_of_natDegree_lt_card hmap_deg (hΔ_eval s)
    have hc := congrArg (fun p : Polynomial F => p.coeff 1) hmap_zero
    simpa [Polynomial.coeff_map] using hc
  have hcoeff1_zero : Δ.coeff 1 = 0 :=
    poly_eq_zero_of_natDegree_lt_card (hΔ_s 1) hcoeff1_eval
  have h11 : (Δ.coeff 1).coeff 1 = 0 := by simp [hcoeff1_zero]
  simp only [Δ, Polynomial.coeff_sub, sub_eq_zero] at h11
  rw [crossPoly_coeff_pos_pos fC zero_lt_one zero_lt_one,
    crossPoly_coeff_pos_pos fM zero_lt_one zero_lt_one] at h11
  simpa only [fC, fM, slicePoly_coeff_one_one] using h11

/-! ### Explicit Frobenius collapse above `2 ^ d = |F|`: depth-2 (`2 n² + n`) and depth-3 (`n² + 2 n`) -/

private structure BoundedDag {K V : Type*} [CommRing K] {m₀ : ℕ} (d₀ : CircuitDag K V m₀) where
  size : ℕ
  dag : CircuitDag K V size
  lift : WireRef K V m₀ → WireRef K V size
  lift_eval : ∀ w, evalWire dag (lift w) = evalWire d₀ w
  lift_depth : ∀ w, wireMulDepth dag (lift w) = wireMulDepth d₀ w
  mulCount_eq : mulCountDag dag = mulCountDag d₀

private def BoundedDag.refl {K V : Type*} [CommRing K] {m₀ : ℕ}
    (d₀ : CircuitDag K V m₀) : BoundedDag d₀ where
  size := m₀
  dag := d₀
  lift := id
  lift_eval _ := rfl
  lift_depth _ := rfl
  mulCount_eq := rfl

private def BoundedDag.addWires {K V : Type*} [CommRing K] {m₀ : ℕ}
    {d₀ : CircuitDag K V m₀} (B : BoundedDag d₀) (lhs rhs : WireRef K V B.size) :
    BoundedDag d₀ × WireRef K V (B.size + 1) :=
  ({ size := B.size + 1
     dag := .snoc B.dag .add lhs rhs
     lift := fun w => WireRef.weaken (B.lift w)
     lift_eval := fun w => (evalWire_weaken B.dag .add lhs rhs (B.lift w)).trans (B.lift_eval w)
     lift_depth := fun w =>
       (wireMulDepth_weaken B.dag .add lhs rhs (B.lift w)).trans (B.lift_depth w)
     mulCount_eq := B.mulCount_eq },
   .inr (.inr (Fin.last B.size)))

private def dagSumList {K V : Type*} [CommRing K] :
    ∀ {m₀ : ℕ} (d₀ : CircuitDag K V m₀) (ws : List (WireRef K V m₀)),
      Σ (B : BoundedDag d₀),
        { out : WireRef K V B.size //
          evalWire B.dag out = (ws.map (evalWire d₀)).sum ∧
          wireMulDepth B.dag out ≤ (ws.map (wireMulDepth d₀)).foldr max 0 }
  | _, d₀, [] =>
    ⟨BoundedDag.refl d₀, ⟨.inr (.inl 0), by simp [BoundedDag.refl],
      by cases d₀ <;> rfl⟩⟩
  | _, d₀, w :: ws =>
    let ⟨B, ⟨acc, hacc_eval, hacc_depth⟩⟩ := dagSumList d₀ ws
    let hw_eval : evalWire B.dag (B.lift w) = evalWire d₀ w := B.lift_eval w
    let hw_depth : wireMulDepth B.dag (B.lift w) = wireMulDepth d₀ w := B.lift_depth w
    let p := B.addWires (B.lift w) acc
    ⟨p.1, ⟨p.2, by
      dsimp [p, BoundedDag.addWires]
      rw [evalWire_last, GateOp.applyPoly, hw_eval, hacc_eval, List.map_cons, List.sum_cons],
      by
      dsimp [p, BoundedDag.addWires]
      rw [wireMulDepth_last_add, hw_depth, List.map_cons, List.foldr_cons]
      exact max_le_max le_rfl hacc_depth⟩⟩

private lemma foldr_max_le : ∀ {l : List ℕ} {B : ℕ}, (∀ x ∈ l, x ≤ B) → l.foldr max 0 ≤ B
  | [], _, _ => Nat.zero_le _
  | a :: _tl, _, h =>
    max_le (h a List.mem_cons_self)
      (foldr_max_le fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma zmod2_sq (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

/-- **Sharpness of the `2 ^ d ≤ |F|` Threshold at Multiplicative Depth `d = 2` over `𝔽₂`**:
For every `n : ℕ`, there exists an explicit division-free `MultiCircuit` over `𝔽₂ = ZMod 2` with
at most `2 * n ^ 2 + n` multiplication gates and wire multiplicative depth at most `2` that agrees
with `n × n` `𝔽₂`-matrix multiplication on **all `≤ 1`-hot matrix pairs `(s • E_{a,b}, t • E_{c,d})`**
(collapsing Strassen's depth-`1` superquadratic rank barrier down to `O(n²)` right at `d = 2`,
where `2 ^ 2 = 4 > |𝔽₂| = 2`). -/
theorem exists_depthTwo_oneHot_multiCircuit (n : ℕ) :
    ∃ C : MultiCircuit (ZMod 2) (MatMulVar n n n) (Fin n × Fin n),
      mulCountDag C.dag = 2 * n ^ 2 + n ∧
      (∀ ij : Fin n × Fin n, wireMulDepth C.dag (C.outs ij) ≤ 2) ∧
      (∀ (ab cd : Fin n × Fin n) (s t : ZMod 2) (ij : Fin n × Fin n),
        MvPolynomial.eval (axisAssign ab cd s t) (C.eval ij) =
          MvPolynomial.eval (axisAssign ab cd s t)
            (formalMatMulPoly (ZMod 2) n n n ij)) := by
  -- Step 1: build `e_k = (∑_p X_{p,k}) * (∑_q Y_{k,q})` for `k : Fin n` (`n` multiplications, depth 1).
  let buildInner : ∀ (r : ℕ) (hr : r ≤ n),
      Σ (m : ℕ) (d : CircuitDag (ZMod 2) (MatMulVar n n n) m),
        { ws : Fin r → WireRef (ZMod 2) (MatMulVar n n n) m //
          mulCountDag d = r ∧
          (∀ idx : Fin r,
            evalWire d (ws idx) =
              (∑ p : Fin n, MvPolynomial.X (.inl (p, ⟨idx.1, idx.2.trans_le hr⟩))) *
              (∑ q : Fin n, MvPolynomial.X (.inr (⟨idx.1, idx.2.trans_le hr⟩, q))) ∧
            wireMulDepth d (ws idx) ≤ 1) } := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨0, .nil, ⟨fun i => i.elim0, rfl, fun i => i.elim0⟩⟩
    | succ r ih =>
      intro hr
      have hr' : r ≤ n := Nat.le_of_succ_le hr
      obtain ⟨m₀, d₀, ⟨ws₀, hmul₀, hws₀⟩⟩ := ih hr'
      let k : Fin n := ⟨r, hr⟩
      let ⟨B₁, ⟨colX, hcol_eval, hcol_depth⟩⟩ :=
        dagSumList d₀ ((List.finRange n).map fun p =>
          (.inl (.inl (p, k)) : WireRef (ZMod 2) (MatMulVar n n n) m₀))
      let ⟨B₂, ⟨rowY, hrow_eval, hrow_depth⟩⟩ :=
        dagSumList B₁.dag ((List.finRange n).map fun q =>
          (.inl (.inr (k, q)) : WireRef (ZMod 2) (MatMulVar n n n) B₁.size))
      let d_new := CircuitDag.snoc B₂.dag .mul (B₂.lift colX) rowY
      let ws_new : Fin (r + 1) → WireRef (ZMod 2) (MatMulVar n n n) (B₂.size + 1) :=
        Fin.lastCases (.inr (.inr (Fin.last B₂.size)))
          (fun j => WireRef.weaken (B₂.lift (B₁.lift (ws₀ j))))
      refine ⟨B₂.size + 1, d_new, ⟨ws_new, ?_, ?_⟩⟩
      · change mulCountDag B₂.dag + 1 = r + 1
        rw [B₂.mulCount_eq, B₁.mulCount_eq, hmul₀]
      · intro idx
        refine Fin.lastCases ?_ ?_ idx
        · constructor
          · dsimp [ws_new, d_new]
            rw [Fin.lastCases_last, evalWire_last, GateOp.applyPoly, B₂.lift_eval,
              hcol_eval, hrow_eval]
            have h1 : (((List.finRange n).map fun p : Fin n =>
                (.inl (.inl (p, k)) : WireRef (ZMod 2) (MatMulVar n n n) m₀)).map
                  (evalWire d₀)).sum =
                ∑ p : Fin n, MvPolynomial.X (.inl (p, k)) := by
              simp [Function.comp_def, Fin.sum_univ_def]
            have h2 : (((List.finRange n).map fun q : Fin n =>
                (.inl (.inr (k, q)) : WireRef (ZMod 2) (MatMulVar n n n) B₁.size)).map
                  (evalWire B₁.dag)).sum =
                ∑ q : Fin n, MvPolynomial.X (.inr (k, q)) := by
              simp [Function.comp_def, Fin.sum_univ_def]
            rw [h1, h2]
          · dsimp [ws_new, d_new]
            rw [Fin.lastCases_last, wireMulDepth_last_mul, B₂.lift_depth]
            have hcol0 : wireMulDepth B₁.dag colX ≤ 0 :=
              hcol_depth.trans (foldr_max_le fun x hx => by
                rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
                rcases List.mem_map.mp hw with ⟨_, _, rfl⟩
                simp)
            have hrow0 : wireMulDepth B₂.dag rowY ≤ 0 :=
              hrow_depth.trans (foldr_max_le fun x hx => by
                rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
                rcases List.mem_map.mp hw with ⟨_, _, rfl⟩
                simp)
            omega
        · intro j
          dsimp [ws_new, d_new]
          rw [Fin.lastCases_castSucc, evalWire_weaken, B₂.lift_eval, B₁.lift_eval,
            wireMulDepth_weaken, B₂.lift_depth, B₁.lift_depth]
          exact hws₀ j
  obtain ⟨m₁, d₁, ⟨wsE, hmul₁, hwsE⟩⟩ := buildInner n le_rfl
  -- Sum `E = ∑_{k : Fin n} e_k` (`0` extra multiplications, depth ≤ 1).
  let ⟨BE, ⟨wE, hwE_eval, hwE_depth⟩⟩ :=
    dagSumList d₁ ((List.finRange n).map wsE)
  have hwE_eval' : evalWire BE.dag wE =
      ∑ k : Fin n,
        (∑ p : Fin n, MvPolynomial.X (.inl (p, k))) *
        (∑ q : Fin n, MvPolynomial.X (.inr (k, q))) := by
    rw [hwE_eval]
    simp only [List.map_map, Function.comp_def, Fin.sum_univ_def]
    congr 1
    exact List.map_congr_left fun k _ => (hwsE k).1
  have hwE_depth' : wireMulDepth BE.dag wE ≤ 1 :=
    hwE_depth.trans (foldr_max_le fun x hx => by
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      rcases List.mem_map.mp hw with ⟨k, _, rfl⟩
      exact (hwsE k).2)
  -- Step 2: for each `idx < n * n` (`(i, j) = finProdFinEquiv.symm idx`), build
  -- `p_{i,j} = (∑_q X_{i,q}) * (∑_q Y_{q,j})` (depth ≤ 1) and `z_{i,j} = p_{i,j} * E` (depth ≤ 2).
  let eqv : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let buildOut : ∀ (r : ℕ) (hr : r ≤ n * n),
      Σ (m : ℕ) (d : CircuitDag (ZMod 2) (MatMulVar n n n) m),
        { state : WireRef (ZMod 2) (MatMulVar n n n) m ×
            (Fin r → WireRef (ZMod 2) (MatMulVar n n n) m) //
          mulCountDag d = 2 * r + n ∧
          evalWire d state.1 = evalWire BE.dag wE ∧
          wireMulDepth d state.1 ≤ 1 ∧
          (∀ idx : Fin r,
            let ij := eqv.symm ⟨idx.1, idx.2.trans_le hr⟩
            evalWire d (state.2 idx) =
              ((∑ q : Fin n, MvPolynomial.X (.inl (ij.1, q))) *
                (∑ q : Fin n, MvPolynomial.X (.inr (q, ij.2)))) *
              evalWire BE.dag wE ∧
            wireMulDepth d (state.2 idx) ≤ 2) } := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨BE.size, BE.dag, ⟨(wE, fun i => i.elim0), ?_, rfl, hwE_depth', fun i => i.elim0⟩⟩
      rw [BE.mulCount_eq, hmul₁]
      omega
    | succ r ih =>
      intro hr
      have hr' : r ≤ n * n := Nat.le_of_succ_le hr
      obtain ⟨m₀, d₀, ⟨⟨curE, outs₀⟩, hmul₀, hcurE_eval, hcurE_depth, houts₀⟩⟩ := ih hr'
      let ij : Fin n × Fin n := eqv.symm ⟨r, hr⟩
      let ⟨B₁, ⟨rowX, hrow_eval, hrow_depth⟩⟩ :=
        dagSumList d₀ ((List.finRange n).map fun q =>
          (.inl (.inl (ij.1, q)) : WireRef (ZMod 2) (MatMulVar n n n) m₀))
      let ⟨B₂, ⟨colY, hcol_eval, hcol_depth⟩⟩ :=
        dagSumList B₁.dag ((List.finRange n).map fun q =>
          (.inl (.inr (q, ij.2)) : WireRef (ZMod 2) (MatMulVar n n n) B₁.size))
      let d_p := CircuitDag.snoc B₂.dag .mul (B₂.lift rowX) colY
      let w_p : WireRef (ZMod 2) (MatMulVar n n n) (B₂.size + 1) := .inr (.inr (Fin.last B₂.size))
      let wE_p : WireRef (ZMod 2) (MatMulVar n n n) (B₂.size + 1) :=
        WireRef.weaken (B₂.lift (B₁.lift curE))
      let d_z := CircuitDag.snoc d_p .mul w_p wE_p
      let wE_z : WireRef (ZMod 2) (MatMulVar n n n) (B₂.size + 2) := WireRef.weaken wE_p
      let outs_z : Fin (r + 1) → WireRef (ZMod 2) (MatMulVar n n n) (B₂.size + 2) :=
        Fin.lastCases (.inr (.inr (Fin.last (B₂.size + 1))))
          (fun j => WireRef.weaken (WireRef.weaken (B₂.lift (B₁.lift (outs₀ j)))))
      refine ⟨B₂.size + 2, d_z, ⟨(wE_z, outs_z), ?_, ?_, ?_, ?_⟩⟩
      · change mulCountDag B₂.dag + 1 + 1 = 2 * (r + 1) + n
        rw [B₂.mulCount_eq, B₁.mulCount_eq, hmul₀]
        omega
      · dsimp [wE_z, wE_p, d_z, d_p]
        rw [evalWire_weaken, evalWire_weaken, B₂.lift_eval, B₁.lift_eval, hcurE_eval]
      · dsimp [wE_z, wE_p, d_z, d_p]
        rw [wireMulDepth_weaken, wireMulDepth_weaken, B₂.lift_depth, B₁.lift_depth]
        exact hcurE_depth
      · intro idx
        refine Fin.lastCases ?_ ?_ idx
        · constructor
          · dsimp [outs_z, d_z, d_p, w_p, wE_p]
            rw [Fin.lastCases_last, evalWire_last, GateOp.applyPoly, evalWire_last,
              GateOp.applyPoly, evalWire_weaken, B₂.lift_eval, B₂.lift_eval, B₁.lift_eval,
              hcurE_eval, hrow_eval, hcol_eval]
            have h1 : (((List.finRange n).map fun q : Fin n =>
                (.inl (.inl (ij.1, q)) : WireRef (ZMod 2) (MatMulVar n n n) m₀)).map
                  (evalWire d₀)).sum =
                ∑ q : Fin n, MvPolynomial.X (.inl (ij.1, q)) := by
              simp [Function.comp_def, Fin.sum_univ_def]
            have h2 : (((List.finRange n).map fun q : Fin n =>
                (.inl (.inr (q, ij.2)) : WireRef (ZMod 2) (MatMulVar n n n) B₁.size)).map
                  (evalWire B₁.dag)).sum =
                ∑ q : Fin n, MvPolynomial.X (.inr (q, ij.2)) := by
              simp [Function.comp_def, Fin.sum_univ_def]
            rw [h1, h2]
          · dsimp [outs_z, d_z, d_p, w_p, wE_p]
            rw [Fin.lastCases_last, wireMulDepth_last_mul, wireMulDepth_last_mul,
              wireMulDepth_weaken, B₂.lift_depth, B₂.lift_depth, B₁.lift_depth]
            have hrow0 : wireMulDepth B₁.dag rowX ≤ 0 :=
              hrow_depth.trans (foldr_max_le fun x hx => by
                rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
                rcases List.mem_map.mp hw with ⟨_, _, rfl⟩
                simp)
            have hcol0 : wireMulDepth B₂.dag colY ≤ 0 :=
              hcol_depth.trans (foldr_max_le fun x hx => by
                rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
                rcases List.mem_map.mp hw with ⟨_, _, rfl⟩
                simp)
            have hcurE' : wireMulDepth d₀ curE ≤ 1 := hcurE_depth
            omega
        · intro j
          dsimp [outs_z, d_z, d_p]
          rw [Fin.lastCases_castSucc, evalWire_weaken, evalWire_weaken, B₂.lift_eval, B₁.lift_eval,
            wireMulDepth_weaken, wireMulDepth_weaken, B₂.lift_depth, B₁.lift_depth]
          exact houts₀ j
  obtain ⟨mF, dF, ⟨⟨_, outsF⟩, hmulF, _, _, houtsF⟩⟩ := buildOut (n * n) le_rfl
  let C : MultiCircuit (ZMod 2) (MatMulVar n n n) (Fin n × Fin n) :=
    { size := mF
      dag := dF
      outs := fun ij => outsF (eqv ij) }
  refine ⟨C, ?_, ?_, ?_⟩
  · change mulCountDag dF = 2 * n ^ 2 + n
    rw [hmulF, sq]
  · intro ij
    exact (houtsF (eqv ij)).2
  · rintro ⟨a, b⟩ ⟨c, d⟩ s t ⟨i, l⟩
    have hev := (houtsF (eqv (i, l))).1
    have hij : eqv.symm ⟨(eqv (i, l)).1, (eqv (i, l)).2.trans_le le_rfl⟩ = (i, l) :=
      eqv.symm_apply_apply (i, l)
    dsimp only at hev
    rw [hij, hwE_eval'] at hev
    change MvPolynomial.eval (axisAssign (a, b) (c, d) s t) (evalWire dF (outsF (eqv (i, l)))) = _
    rw [hev]
    unfold formalMatMulPoly
    simp only [map_mul, map_sum, MvPolynomial.eval_X, axisAssign]
    have hrow : (∑ q : Fin n, if (i, q) = (a, b) then s else 0) =
        if i = a then s else 0 := by
      by_cases h1 : i = a
      · subst h1
        rw [Finset.sum_eq_single b]
        · simp
        · intro q _ hq; simp [hq]
        · intro habs; exact absurd (Finset.mem_univ b) habs
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [h1]
    have hcol : (∑ q : Fin n, if (q, l) = (c, d) then t else 0) =
        if d = l then t else 0 := by
      by_cases h2 : d = l
      · subst h2
        rw [Finset.sum_eq_single c]
        · simp
        · intro q _ hq; simp [hq]
        · intro habs; exact absurd (Finset.mem_univ c) habs
      · simp only [h2, ↓reduceIte]
        have h2' : l ≠ d := Ne.symm h2
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [h2']
    have hE : (∑ k : Fin n,
        (∑ p : Fin n, if (p, k) = (a, b) then s else 0) *
        (∑ q : Fin n, if (k, q) = (c, d) then t else 0)) =
        if b = c then s * t else 0 := by
      have hp : ∀ k : Fin n, (∑ p : Fin n, if (p, k) = (a, b) then s else 0) =
          if k = b then s else 0 := fun k => by
        by_cases hk : k = b
        · subst hk
          rw [Finset.sum_eq_single a]
          · simp
          · intro p _ hp'; simp [hp']
          · intro habs; exact absurd (Finset.mem_univ a) habs
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun p _ => ?_
          simp [hk]
      have hq : ∀ k : Fin n, (∑ q : Fin n, if (k, q) = (c, d) then t else 0) =
          if k = c then t else 0 := fun k => by
        by_cases hk : k = c
        · subst hk
          rw [Finset.sum_eq_single d]
          · simp
          · intro q _ hq'; simp [hq']
          · intro habs; exact absurd (Finset.mem_univ d) habs
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun q _ => ?_
          simp [hk]
      simp_rw [hp, hq]
      by_cases hbc : b = c
      · subst hbc
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hk; simp [hk]
        · intro habs; exact absurd (Finset.mem_univ b) habs
      · simp only [hbc, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = b <;> simp [hk, hbc]
    have hR : (∑ j : Fin n,
        (if (i, j) = (a, b) then s else 0) * (if (j, l) = (c, d) then t else 0)) =
        if i = a ∧ b = c ∧ d = l then s * t else 0 := by
      by_cases h : i = a ∧ b = c ∧ d = l
      · rcases h with ⟨rfl, rfl, rfl⟩
        rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hj; simp [hj]
        · intro habs; exact absurd (Finset.mem_univ b) habs
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs <;> simp_all [Prod.ext_iff]
    rw [hrow, hcol, hE, hR]
    by_cases h1 : i = a <;> by_cases h2 : b = c <;> by_cases h3 : d = l <;>
      simp [h1, h2, h3]
    calc
      s * t * (s * t) = (s * s) * (t * t) := by ring
      _ = s * t := by rw [zmod2_sq, zmod2_sq]

/-- Declarative AND-depth bound `≤ d` on `C : SixVsSeven.Circuit I O`: there exists a topological
level assignment `lvl : Fin C.size → ℕ` with `1 ≤ lvl r ≤ d` such that every earlier gate `g < r`
with a nonzero coefficient in `C.left r` or `C.right r` has strictly smaller level `lvl g < lvl r`. -/
def sixVsSevenAndDepthLe {I O : Type} (C : SixVsSeven.Circuit I O) (d : ℕ) : Prop :=
  ∃ lvl : Fin C.size → ℕ,
    (∀ r : Fin C.size, 1 ≤ lvl r ∧ lvl r ≤ d) ∧
    (∀ (r g : Fin C.size), g.val < r.val →
      ((C.left r).gat g ≠ 0 ∨ (C.right r).gat g ≠ 0) → lvl g < lvl r)

/-- Every quadratic `SixVsSeven.Circuit` has AND-depth `≤ 1`. -/
lemma isQuadratic_sixVsSevenAndDepthLe_one {I O : Type}
    (C : SixVsSeven.Circuit I O) (hQ : C.IsQuadratic) :
    sixVsSevenAndDepthLe C 1 :=
  ⟨fun _ => 1, fun _ => ⟨le_rfl, le_rfl⟩, fun r g _ hne =>
    hne.elim (fun hL => (hL (hQ r g).1).elim) (fun hR => (hR (hQ r g).2).elim)⟩

/-- Conversely, `sixVsSevenAndDepthLe C 1` forbids every active earlier-gate dependency `g < r`. -/
lemma sixVsSevenAndDepthLe_one_no_gate_deps {I O : Type}
    (C : SixVsSeven.Circuit I O) (hd : sixVsSevenAndDepthLe C 1) :
    ∀ (r g : Fin C.size), g.val < r.val → (C.left r).gat g = 0 ∧ (C.right r).gat g = 0 := by
  rcases hd with ⟨lvl, hlvl, hstep⟩
  intro r g hlt
  have hgr : ¬ (lvl g < lvl r) := by
    have := hlvl g; have := hlvl r; omega
  exact ⟨by by_contra hL; exact hgr (hstep r g hlt (Or.inl hL)),
         by by_contra hR; exact hgr (hstep r g hlt (Or.inr hR))⟩

/-- **Depth-3 `n² + 2 n` Collapse in `SixVsSeven.Circuit` on All `≤ 1`-Hot Matrix Pairs**:
For every `n : ℕ`, there is an explicit `SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n)` of
size `n ^ 2 + 2 * n` AND gates and explicit AND-depth `≤ 3` (`sixVsSevenAndDepthLe C 3`: `n` layer-1
gates for `E = ∑_k Col_k(X) · Row_k(Y)`, `n` layer-2 gates for `Col_j(Y) · E`, and `n²` layer-3
gates for `Row_i(X) · (Col_j(Y) · E)`) that agrees with `n × n` `𝔽₂`-matrix multiplication on all
`≤ 1`-hot matrix pairs `(s • E_{a,b}, t • E_{c,d})` (establishing that any `> n² + 2 n` unrestricted
XOR–AND lower bound, such as Obuchi's full-cube `2 n² + n / 100 + 1`, must query inputs of Hamming
weight `≥ 2`). -/
theorem exists_depthThree_oneHot_sixVsSevenCircuit (n : ℕ) :
    ∃ C : SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n),
      C.size = n ^ 2 + 2 * n ∧
      sixVsSevenAndDepthLe C 3 ∧
      ∀ (ab cd : Fin n × Fin n) (s t : ZMod 2) (ij : Fin n × Fin n),
        C.outVal (axisAssign ab cd s t) ij =
          ∑ k : Fin n,
            axisAssign ab cd s t (.inl (ij.1, k)) *
            axisAssign ab cd s t (.inr (k, ij.2)) := by
  let S := n + n + n * n
  let eqv : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let C : SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n) :=
    { size := S
      left := fun r =>
        if h1 : r.val < n then
          let k : Fin n := ⟨r.val, h1⟩
          { const := 0
            lin := fun v => match v with
              | .inl (_, q) => if q = k then 1 else 0
              | .inr _ => 0
            gat := fun _ => 0 }
        else if h2 : r.val < n + n then
          let j : Fin n := ⟨r.val - n, by omega⟩
          { const := 0
            lin := fun v => match v with
              | .inl _ => 0
              | .inr (_, q) => if q = j then 1 else 0
            gat := fun _ => 0 }
        else
          let ij : Fin n × Fin n := eqv.symm ⟨r.val - (n + n), by dsimp [S] at r; omega⟩
          { const := 0
            lin := fun v => match v with
              | .inl (p, _) => if p = ij.1 then 1 else 0
              | .inr _ => 0
            gat := fun _ => 0 }
      right := fun r =>
        if h1 : r.val < n then
          let k : Fin n := ⟨r.val, h1⟩
          { const := 0
            lin := fun v => match v with
              | .inl _ => 0
              | .inr (q, _) => if q = k then 1 else 0
            gat := fun _ => 0 }
        else if h2 : r.val < n + n then
          { const := 0
            lin := fun _ => 0
            gat := fun g => if g.val < n then 1 else 0 }
        else
          let ij : Fin n × Fin n := eqv.symm ⟨r.val - (n + n), by dsimp [S] at r; omega⟩
          { const := 0
            lin := fun _ => 0
            gat := fun g => if g.val = n + ij.2.val then 1 else 0 }
      out := fun ij =>
        let idx := n + n + (eqv ij).val
        { const := 0
          lin := fun _ => 0
          gat := fun g => if g.val = idx then 1 else 0 } }
  refine ⟨C, by dsimp [C, S]; ring, ?_, ?_⟩
  · refine ⟨fun r => if r.val < n then 1 else if r.val < n + n then 2 else 3, ?_, ?_⟩
    · intro r
      dsimp only
      split_ifs <;> omega
    · intro r g _ hne
      dsimp only
      have hL0 : (C.left r).gat g = 0 := by
        dsimp [C]
        split_ifs <;> rfl
      rcases hne with hL | hR
      · exact (hL hL0).elim
      · by_cases hr1 : r.val < n
        · exfalso; apply hR; simp [C, hr1]
        · by_cases hr2 : r.val < n + n
          · have hgn : g.val < n := by
              by_contra hgn
              apply hR
              simp [C, hr1, hr2, hgn]
            simp [hr1, hr2, hgn]
          · have hg_mid : g.val < n + n ∧ ¬ (g.val < n) := by
              by_contra hbad
              apply hR
              dsimp [C]
              simp only [hr1, hr2, ↓reduceDIte, ite_eq_right_iff]
              intro heq
              have hr_lt : r.val < n + n + n * n := r.isLt
              set ij : Fin n × Fin n := eqv.symm ⟨r.val - (n + n), by omega⟩
              have hj_lt : ij.2.val < n := ij.2.isLt
              exact (hbad ⟨by omega, by omega⟩).elim
            simp [hr1, hr2, hg_mid.1, hg_mid.2]
  rintro ⟨a, b⟩ ⟨c, d⟩ s t ⟨i, l⟩
  let ab : Fin n × Fin n := (a, b)
  let cd : Fin n × Fin n := (c, d)
  let ij : Fin n × Fin n := (i, l)
  let z := axisAssign ab cd s t
  -- Layer 1 (`r.val < n`): `gateVal z r = (if k = b then s else 0) * (if k = c then t else 0)`.
  have hL1 : ∀ (r : Fin S) (hr : r.val < n),
      C.gateVal z r =
        (if (⟨r.val, hr⟩ : Fin n) = b then s else 0) *
        (if (⟨r.val, hr⟩ : Fin n) = c then t else 0) := by
    intro r hr
    rw [SixVsSeven.Circuit.gateVal]
    simp only [C, hr, ↓reduceDIte, SixVsSeven.Affine.evalBelow, zero_add, zero_mul,
      dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero]
    congr 1
    · rw [Fintype.sum_sum_type]
      simp only [zero_mul, Finset.sum_const_zero, add_zero, z, axisAssign, ab]
      by_cases hk : (⟨r.val, hr⟩ : Fin n) = b
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single (a, b)]
        · simp
        · intro pq _ hpq; simp [hpq]
        · intro habs; exact absurd (Finset.mem_univ (a, b)) habs
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun pq _ => ?_
        by_cases hpq : pq = (a, b)
        · subst hpq; simp [Ne.symm hk]
        · simp [hpq]
    · rw [Fintype.sum_sum_type]
      simp only [zero_mul, Finset.sum_const_zero, zero_add, z, axisAssign, cd]
      by_cases hk : (⟨r.val, hr⟩ : Fin n) = c
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single (c, d)]
        · simp
        · intro qr _ hqr; simp [hqr]
        · intro habs; exact absurd (Finset.mem_univ (c, d)) habs
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun qr _ => ?_
        by_cases hqr : qr = (c, d)
        · subst hqr; simp [Ne.symm hk]
        · simp [hqr]
  -- Layer 2 (`n ≤ r.val < n + n`): `gateVal z r = (if j = d then t else 0) * (if b = c then s * t else 0)`.
  have hL2 : ∀ (r : Fin S) (hr1 : ¬ r.val < n) (hr2 : r.val < n + n),
      C.gateVal z r =
        (if (⟨r.val - n, by omega⟩ : Fin n) = d then t else 0) *
        (if b = c then s * t else 0) := by
    intro r hr1 hr2
    rw [SixVsSeven.Circuit.gateVal]
    simp only [C, hr1, hr2, ↓reduceDIte, SixVsSeven.Affine.evalBelow, zero_add]
    congr 1
    · simp only [zero_mul, dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_sum_type]
      simp only [zero_mul, Finset.sum_const_zero, zero_add, z, axisAssign, cd]
      by_cases hj : (⟨r.val - n, by omega⟩ : Fin n) = d
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single (c, d)]
        · simp
        · intro qr _ hqr; simp [hqr]
        · intro habs; exact absurd (Finset.mem_univ (c, d)) habs
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun qr _ => ?_
        by_cases hqr : qr = (c, d)
        · subst hqr; simp [Ne.symm hj]
        · simp [hqr]
    · simp only [zero_mul, Finset.sum_const_zero, zero_add]
      have hgate_sum :
          (∑ g : Fin S, if h : g.val < r.val then
              (if g.val < n then (1 : ZMod 2) else 0) * C.gateVal z g else 0) =
            ∑ k : Fin n,
              (if k = b then s else 0) * (if k = c then t else 0) := by
        let emb : Fin n ↪ Fin S :=
          ⟨fun k => ⟨k.val, by dsimp [S]; omega⟩,
            fun u v h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hkr : (emb k).val < r.val := by change k.val < r.val; omega
          have hkn : (emb k).val < n := k.isLt
          simp only [hkr, ↓reduceDIte, hkn, ↓reduceIte, one_mul]
          rw [hL1 (emb k) hkn]
          rfl
        · intro g _ hnot
          by_cases hgn : g.val < n
          · exfalso
            apply hnot
            rw [Finset.mem_map]
            exact ⟨⟨g.val, hgn⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · by_cases hgr : g.val < r.val <;> simp [hgr, hgn]
      rw [hgate_sum]
      by_cases hbc : b = c
      · subst hbc
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hk; simp [hk]
        · intro habs; exact absurd (Finset.mem_univ b) habs
      · simp only [hbc, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = b <;> simp [hk, hbc]
  -- Layer 3 (`n + n ≤ r.val`): gate `2n + eqv ij` computes `(if i = a then s else 0) * gate_{n + l}`.
  let rOut : Fin S := ⟨n + n + (eqv ij).val, by dsimp [S]; omega⟩
  have hrOut1 : ¬ rOut.val < n := by dsimp [rOut]; omega
  have hrOut2 : ¬ rOut.val < n + n := by dsimp [rOut]; omega
  have hL3 : C.gateVal z rOut =
      (if i = a then s else 0) *
      ((if l = d then t else 0) * (if b = c then s * t else 0)) := by
    rw [SixVsSeven.Circuit.gateVal]
    simp only [C, hrOut1, hrOut2, ↓reduceDIte, SixVsSeven.Affine.evalBelow, zero_add]
    have hij : eqv.symm ⟨rOut.val - (n + n), by dsimp [rOut, S]; omega⟩ = ij := by
      have hsub : (⟨rOut.val - (n + n), by dsimp [rOut, S]; omega⟩ : Fin (n * n)) = eqv ij := by
        ext; dsimp [rOut]; omega
      rw [hsub, eqv.symm_apply_apply]
    rw [hij]
    congr 1
    · simp only [zero_mul, dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_sum_type]
      simp only [zero_mul, Finset.sum_const_zero, add_zero, z, axisAssign, ab, ij]
      by_cases hi : i = a
      · subst hi
        rw [Finset.sum_eq_single (i, b)]
        · simp
        · intro pq _ hpq; simp [hpq]
        · intro habs; exact absurd (Finset.mem_univ (i, b)) habs
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun pq _ => ?_
        by_cases hpq : pq = (a, b)
        · subst hpq; simp [Ne.symm hi]
        · simp [hpq]
    · simp only [zero_mul, Finset.sum_const_zero, zero_add]
      let gMid : Fin S := ⟨n + l.val, by dsimp [S]; omega⟩
      have hgMid_lt : gMid.val < rOut.val := by dsimp [gMid, rOut]; omega
      have hgMid1 : ¬ gMid.val < n := by dsimp [gMid]; omega
      have hgMid2 : gMid.val < n + n := by dsimp [gMid]; omega
      rw [Finset.sum_eq_single gMid]
      · have hg_eq : gMid.val = n + ij.2.val := rfl
        have hgMid_lt' : n + l.val < rOut.val := hgMid_lt
        simp only [hgMid_lt', ↓reduceDIte, hg_eq, ↓reduceIte, one_mul, ij]
        rw [hL2 gMid hgMid1 hgMid2]
        have hj_eq : (⟨gMid.val - n, by omega⟩ : Fin n) = l := by
          ext; dsimp [gMid]; omega
        rw [hj_eq]
      · intro g _ hg
        have hval_ne : g.val ≠ n + ij.2.val := fun hv => hg (Fin.ext hv)
        by_cases hlt : g.val < rOut.val <;> simp [hlt, hval_ne]
      · intro habs; exact absurd (Finset.mem_univ gMid) habs
  -- Output `ij` reads `rOut`.
  change C.outVal z ij = ∑ k : Fin n, z (.inl (i, k)) * z (.inr (k, l))
  unfold SixVsSeven.Circuit.outVal SixVsSeven.Affine.evalBelow
  simp only [C, zero_add, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_eq_single rOut]
  · have hr_lt' : n + n + (eqv ij).val < S := rOut.isLt
    have hr_idx : rOut.val = n + n + (eqv ij).val := rfl
    simp only [hr_lt', ↓reduceDIte, hr_idx, ↓reduceIte, one_mul]
    rw [hL3]
    have hR : (∑ k : Fin n, z (.inl (i, k)) * z (.inr (k, l))) =
        if i = a ∧ b = c ∧ d = l then s * t else 0 := by
      simp only [z, axisAssign, ab, cd]
      by_cases h : i = a ∧ b = c ∧ d = l
      · rcases h with ⟨rfl, rfl, rfl⟩
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hk; simp [hk]
        · intro habs; exact absurd (Finset.mem_univ b) habs
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs <;> simp_all [Prod.ext_iff]
    rw [hR]
    by_cases h1 : i = a <;> by_cases h2 : b = c <;> by_cases h3 : d = l
    · subst h3
      simp only [h1, h2, ↓reduceIte, and_self]
      calc
        s * (t * (s * t)) = (s * s) * (t * t) := by ring
        _ = s * t := by rw [zmod2_sq, zmod2_sq]
    · have h3' : l ≠ d := Ne.symm h3
      simp [h1, h2, h3, h3']
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
  · intro g _ hg
    have hv : g.val ≠ n + n + (eqv ij).val := fun h => hg (Fin.ext h)
    by_cases hlt : g.val < S <;> simp [hlt, hv]
  · intro habs; exact absurd (Finset.mem_univ rOut) habs

/-! ## Section 3: Exact `(2 ^ d - 2)` Fan-In Phase Transition for Depth-3 `Σ Π^{[d]} Σ` Circuits -/

/-- General depth-3 `Σ Π^{[d]} Σ` circuit over `K` with `numGates` middle fan-in-`d` product/AND
gates, unrestricted top/bottom linear fan-in, affine constants, and direct linear input-to-output
bypass wires. Over `K = ZMod 2`, this is the exact unbounded-XOR-fan-in depth-3
`Σ_⊕ Π_∧^{[d]} Σ_⊕` Boolean circuit model with middle AND fan-in `≤ d`. -/
structure SigmaPiSigmaCircuit (K : Type*) (d : ℕ) (A B O : Type*) where
  numGates : ℕ
  const : Fin numGates → Fin d → K
  linX : Fin numGates → Fin d → A → K
  linY : Fin numGates → Fin d → B → K
  outConst : O → K
  outLinX : O → A → K
  outLinY : O → B → K
  outWeight : O → Fin numGates → K

namespace SigmaPiSigmaCircuit

section Eval

variable {K : Type*} [CommRing K] {d : ℕ} {A B O : Type*} [Fintype A] [Fintype B]

/-- Value of wire `r : Fin d` feeding middle gate `g : Fin C.numGates` on `(X, Y)`. -/
def wireVal (C : SigmaPiSigmaCircuit K d A B O) (g : Fin C.numGates) (r : Fin d)
    (X : A → K) (Y : B → K) : K :=
  C.const g r + (∑ a : A, C.linX g r a * X a) + (∑ b : B, C.linY g r b * Y b)

/-- Value of middle fan-in-`d` gate `g : Fin C.numGates` on `(X, Y)`. -/
def gateVal (C : SigmaPiSigmaCircuit K d A B O) (g : Fin C.numGates)
    (X : A → K) (Y : B → K) : K :=
  ∏ r : Fin d, C.wireVal g r X Y

/-- Value of output `o : O` on `(X, Y)`. -/
def eval (C : SigmaPiSigmaCircuit K d A B O) (X : A → K) (Y : B → K) (o : O) : K :=
  C.outConst o + (∑ a : A, C.outLinX o a * X a) + (∑ b : B, C.outLinY o b * Y b) +
    ∑ g : Fin C.numGates, C.outWeight o g * C.gateVal g X Y

end Eval

end SigmaPiSigmaCircuit

/-- Discrete 2-jet `Δ_X Δ_Y F(0, 0)(e_a, e_b)` of a map `F : (A → K) → (B → K) → O → K`. -/
def discrete2Jet {K A B O : Type*} [CommRing K] [DecidableEq A] [DecidableEq B]
    (F_map : (A → K) → (B → K) → O → K) (a : A) (b : B) (o : O) : K :=
  F_map (singleVec a) (singleVec b) o - F_map (singleVec a) 0 o -
    F_map 0 (singleVec b) o + F_map 0 0 o

/-- Proper nonempty subsets of `Fin d` (`S ≠ ∅` and `S ≠ Finset.univ`), indexing the `2 ^ d - 2`
mixed `(X, Y)` expansion terms of a single fan-in-`d` product/AND gate. -/
abbrev ProperSubsets (d : ℕ) : Type :=
  { S : Finset (Fin d) // S ≠ ∅ ∧ S ≠ Finset.univ }

lemma card_properSubsets (d : ℕ) : Fintype.card (ProperSubsets d) = 2 ^ d - 2 := by
  cases d with
  | zero =>
    have : IsEmpty (ProperSubsets 0) := ⟨fun ⟨S, hne, _⟩ => hne (by ext i; exact i.elim0)⟩
    simp
  | succ n =>
    let U : Finset (Finset (Fin (n + 1))) :=
      ((Finset.univ : Finset (Finset (Fin (n + 1)))).erase ∅).erase Finset.univ
    have heqv : ProperSubsets (n + 1) ≃ { S : Finset (Fin (n + 1)) // S ∈ U } :=
      { toFun := fun ⟨S, h1, h2⟩ =>
          ⟨S, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ S⟩⟩⟩
        invFun := fun ⟨S, hS⟩ =>
          ⟨S, (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1, (Finset.mem_erase.mp hS).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqv, Fintype.card_coe]
    have h0_ne_univ : (Finset.univ : Finset (Fin (n + 1))) ≠ ∅ :=
      Finset.univ_nonempty.ne_empty
    have hmem : (Finset.univ : Finset (Fin (n + 1))) ∈
        (Finset.univ : Finset (Finset (Fin (n + 1)))).erase ∅ :=
      Finset.mem_erase.mpr ⟨h0_ne_univ, Finset.mem_univ _⟩
    dsimp [U]
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Fintype.card_finset, Fintype.card_fin]
    omega

private lemma prod_add_sub_prod {K ι : Type*} [CommRing K] [DecidableEq ι]
    (s : Finset ι) (x β : ι → K) :
    (∏ r ∈ s, (x r + β r)) - (∏ r ∈ s, β r) =
      ∑ t ∈ s.powerset.erase ∅, (∏ r ∈ t, x r) * (∏ r ∈ s \ t, β r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit :
        (x a + β a) * (∏ r ∈ s, (x r + β r)) - β a * (∏ r ∈ s, β r) =
          x a * ((∏ r ∈ s, β r) + ((∏ r ∈ s, (x r + β r)) - (∏ r ∈ s, β r))) +
            β a * ((∏ r ∈ s, (x r + β r)) - (∏ r ∈ s, β r)) := by
      ring
    rw [hsplit, ih]
    have hdisj : Disjoint (s.powerset.erase ∅) (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      have ha_mem : a ∈ insert a u := Finset.mem_insert_self a u
      have ht_sub : insert a u ⊆ s := Finset.mem_powerset.mp (Finset.mem_erase.mp ht1).2
      exact ha (ht_sub ha_mem)
    have hpow : (insert a s).powerset.erase ∅ =
        (s.powerset.erase ∅) ∪ (s.powerset.image (insert a)) := by
      ext t
      simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hne, hsub⟩
        by_cases hat : a ∈ t
        · right
          refine ⟨t.erase a, ?_, Finset.insert_erase hat⟩
          intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hy_ne, hy_t⟩
          rcases Finset.mem_insert.mp (hsub hy_t) with rfl | hys
          · exact absurd rfl hy_ne
          · exact hys
        · left
          refine ⟨hne, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp (hsub hy) with rfl | hys
          · exact absurd hy hat
          · exact hys
      · rintro (⟨hne, hsub⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨hne, Finset.Subset.trans hsub (Finset.subset_insert a s)⟩
        · exact ⟨Finset.insert_ne_empty a u, Finset.insert_subset_insert a hu⟩
    rw [hpow, Finset.sum_union hdisj]
    have hsum1 :
        (∑ t ∈ s.powerset.erase ∅, (∏ r ∈ t, x r) * (∏ r ∈ insert a s \ t, β r)) =
          β a * ∑ t ∈ s.powerset.erase ∅, (∏ r ∈ t, x r) * (∏ r ∈ s \ t, β r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2 h)
      have hsdiff : insert a s \ t = insert a (s \ t) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hya : y = a
        · subst hya; simp [hat]
        · simp [hya]
      rw [hsdiff, Finset.prod_insert (by simp [ha])]
      ring
    have hsum2 :
        (∑ t ∈ s.powerset.image (insert a), (∏ r ∈ t, x r) * (∏ r ∈ insert a s \ t, β r)) =
          x a * ((∏ r ∈ s, β r) +
            ∑ t ∈ s.powerset.erase ∅, (∏ r ∈ t, x r) * (∏ r ∈ s \ t, β r)) := by
      rw [Finset.sum_image]
      · have h0mem : (∅ : Finset ι) ∈ s.powerset := Finset.empty_mem_powerset s
        rw [← Finset.insert_erase h0mem, Finset.sum_insert (Finset.notMem_erase ∅ _),
          Finset.erase_insert (Finset.notMem_erase ∅ _)]
        have hempty :
            (∏ r ∈ insert a (∅ : Finset ι), x r) * (∏ r ∈ insert a s \ insert a ∅, β r) =
              x a * ∏ r ∈ s, β r := by
          have hs0 : insert a s \ insert a ∅ = s := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty, or_false]
            exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun hy => ⟨Or.inr hy, fun h => ha (h ▸ hy)⟩⟩
          rw [Finset.prod_insert (Finset.notMem_empty a), Finset.prod_empty, mul_one, hs0]
        rw [hempty, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp (Finset.mem_erase.mp hu).2 h)
        have hsdiff : insert a s \ insert a u = s \ u := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left fun h => h2 (Or.inl h),
              fun h => h2 (Or.inr h)⟩,
            fun ⟨h1, h2⟩ => ⟨Or.inr h1, fun h => h.elim (fun hy => ha (hy ▸ h1)) h2⟩⟩
        rw [Finset.prod_insert hau, hsdiff, mul_assoc]
      · intro u₁ hu₁ u₂ hu₂ heq
        have ha₁ : a ∉ u₁ := fun h => ha (Finset.mem_powerset.mp hu₁ h)
        have ha₂ : a ∉ u₂ := fun h => ha (Finset.mem_powerset.mp hu₂ h)
        have h1 : (insert a u₁).erase a = u₁ := Finset.erase_insert ha₁
        have h2 : (insert a u₂).erase a = u₂ := Finset.erase_insert ha₂
        rw [← h1, ← h2, heq]
    rw [hsum1, hsum2]
    ring

/-- Exact `(2 ^ d - 2)`-term rank-1 bilinear decomposition of `discrete2Jet C.eval` for any
`C : SigmaPiSigmaCircuit K d A B O` over any commutative ring `K`. -/
theorem sigmaPiSigma_discrete2Jet_decomp {K A B O : Type*} [CommRing K]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {d : ℕ}
    (C : SigmaPiSigmaCircuit K d A B O) (a : A) (b : B) (o : O) :
    discrete2Jet C.eval a b o =
      ∑ idx : Fin C.numGates × ProperSubsets d,
        (∏ r ∈ idx.2.1, C.linX idx.1 r a) *
        ((∏ r ∈ Finset.univ \ idx.2.1, (C.const idx.1 r + C.linY idx.1 r b)) -
          (∏ r ∈ Finset.univ \ idx.2.1, C.const idx.1 r)) *
        C.outWeight o idx.1 := by
  unfold discrete2Jet SigmaPiSigmaCircuit.eval
  have hlinA : (∑ a' : A, C.outLinX o a' * singleVec a a') = C.outLinX o a := by
    rw [Finset.sum_eq_single a]
    · simp [singleVec]
    · intro a' _ ha'; simp [singleVec, ha']
    · intro habs; exact absurd (Finset.mem_univ a) habs
  have hlinB : (∑ b' : B, C.outLinY o b' * singleVec b b') = C.outLinY o b := by
    rw [Finset.sum_eq_single b]
    · simp [singleVec]
    · intro b' _ hb'; simp [singleVec, hb']
    · intro habs; exact absurd (Finset.mem_univ b) habs
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, hlinA, hlinB]
  have hcancel :
      ∀ (S₁₁ S₁₀ S₀₁ S₀₀ : K),
        (C.outConst o + C.outLinX o a + C.outLinY o b + S₁₁) -
          (C.outConst o + C.outLinX o a + 0 + S₁₀) -
          (C.outConst o + 0 + C.outLinY o b + S₀₁) +
          (C.outConst o + 0 + 0 + S₀₀) =
        S₁₁ - S₁₀ - S₀₁ + S₀₀ := by
    intros; ring
  rw [hcancel]
  have hgate_comb :
      (∑ g : Fin C.numGates, C.outWeight o g * C.gateVal g (singleVec a) (singleVec b)) -
        (∑ g : Fin C.numGates, C.outWeight o g * C.gateVal g (singleVec a) 0) -
        (∑ g : Fin C.numGates, C.outWeight o g * C.gateVal g 0 (singleVec b)) +
        (∑ g : Fin C.numGates, C.outWeight o g * C.gateVal g 0 0) =
      ∑ g : Fin C.numGates,
        C.outWeight o g *
          (C.gateVal g (singleVec a) (singleVec b) - C.gateVal g (singleVec a) 0 -
            C.gateVal g 0 (singleVec b) + C.gateVal g 0 0) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hgate_comb, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hw11 : ∀ r : Fin d, C.wireVal g r (singleVec a) (singleVec b) =
      C.linX g r a + (C.const g r + C.linY g r b) := fun r => by
    unfold SigmaPiSigmaCircuit.wireVal
    have hA : (∑ a' : A, C.linX g r a' * singleVec a a') = C.linX g r a := by
      rw [Finset.sum_eq_single a]; · simp [singleVec]
      · intro a' _ ha'; simp [singleVec, ha']
      · intro habs; exact absurd (Finset.mem_univ a) habs
    have hB : (∑ b' : B, C.linY g r b' * singleVec b b') = C.linY g r b := by
      rw [Finset.sum_eq_single b]; · simp [singleVec]
      · intro b' _ hb'; simp [singleVec, hb']
      · intro habs; exact absurd (Finset.mem_univ b) habs
    rw [hA, hB]; ring
  have hw10 : ∀ r : Fin d, C.wireVal g r (singleVec a) 0 = C.linX g r a + C.const g r := fun r => by
    unfold SigmaPiSigmaCircuit.wireVal
    have hA : (∑ a' : A, C.linX g r a' * singleVec a a') = C.linX g r a := by
      rw [Finset.sum_eq_single a]; · simp [singleVec]
      · intro a' _ ha'; simp [singleVec, ha']
      · intro habs; exact absurd (Finset.mem_univ a) habs
    simp [hA, add_comm]
  have hw01 : ∀ r : Fin d, C.wireVal g r 0 (singleVec b) = C.const g r + C.linY g r b := fun r => by
    unfold SigmaPiSigmaCircuit.wireVal
    have hB : (∑ b' : B, C.linY g r b' * singleVec b b') = C.linY g r b := by
      rw [Finset.sum_eq_single b]; · simp [singleVec]
      · intro b' _ hb'; simp [singleVec, hb']
      · intro habs; exact absurd (Finset.mem_univ b) habs
    simp [hB]
  have hw00 : ∀ r : Fin d, C.wireVal g r 0 0 = C.const g r := fun r => by
    unfold SigmaPiSigmaCircuit.wireVal
    simp
  unfold SigmaPiSigmaCircuit.gateVal
  simp_rw [hw11, hw10, hw01, hw00]
  have h4 :
      (∏ r : Fin d, (C.linX g r a + (C.const g r + C.linY g r b))) -
        (∏ r : Fin d, (C.linX g r a + C.const g r)) -
        (∏ r : Fin d, (C.const g r + C.linY g r b)) +
        (∏ r : Fin d, C.const g r) =
      ((∏ r : Fin d, (C.linX g r a + (C.const g r + C.linY g r b))) -
        (∏ r : Fin d, (C.const g r + C.linY g r b))) -
      ((∏ r : Fin d, (C.linX g r a + C.const g r)) -
        (∏ r : Fin d, C.const g r)) := by
    ring
  rw [h4, prod_add_sub_prod, prod_add_sub_prod, ← Finset.sum_sub_distrib]
  have hsub_term :
      (∑ t ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        ((∏ r ∈ t, C.linX g r a) * (∏ r ∈ Finset.univ \ t, (C.const g r + C.linY g r b)) -
          (∏ r ∈ t, C.linX g r a) * (∏ r ∈ Finset.univ \ t, C.const g r))) =
      ∑ S : ProperSubsets d,
        (∏ r ∈ S.1, C.linX g r a) *
        ((∏ r ∈ Finset.univ \ S.1, (C.const g r + C.linY g r b)) -
          (∏ r ∈ Finset.univ \ S.1, C.const g r)) := by
    cases d with
    | zero =>
      have hempty : ((Finset.univ : Finset (Fin 0)).powerset.erase ∅) = ∅ := by
        ext t
        simp only [Finset.mem_erase, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
        intro hne _
        apply hne
        ext i; exact i.elim0
      have : IsEmpty (ProperSubsets 0) :=
        ⟨fun ⟨S, hne, _⟩ => hne (by ext i; exact i.elim0)⟩
      rw [hempty]
      simp
    | succ n =>
      have h0_ne_univ : (Finset.univ : Finset (Fin (n + 1))) ≠ ∅ :=
        Finset.univ_nonempty.ne_empty
      have huniv_mem : (Finset.univ : Finset (Fin (n + 1))) ∈
          (Finset.univ : Finset (Fin (n + 1))).powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨h0_ne_univ, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      rw [← Finset.insert_erase huniv_mem,
        Finset.sum_insert (Finset.notMem_erase _ _)]
      have huniv_zero :
          (∏ r ∈ (Finset.univ : Finset (Fin (n + 1))), C.linX g r a) *
              (∏ r ∈ (Finset.univ : Finset (Fin (n + 1))) \ Finset.univ,
                (C.const g r + C.linY g r b)) -
            (∏ r ∈ (Finset.univ : Finset (Fin (n + 1))), C.linX g r a) *
              (∏ r ∈ (Finset.univ : Finset (Fin (n + 1))) \ Finset.univ, C.const g r) = 0 := by
        simp
      rw [huniv_zero, zero_add]
      let U := ((Finset.univ : Finset (Fin (n + 1))).powerset.erase ∅).erase Finset.univ
      change (∑ t ∈ U, _) = _
      rw [← Finset.sum_attach (s := U)]
      let eqv : { t // t ∈ U } ≃ ProperSubsets (n + 1) :=
        { toFun := fun ⟨t, ht⟩ =>
            ⟨t, (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1, (Finset.mem_erase.mp ht).1⟩
          invFun := fun ⟨t, h1, h2⟩ =>
            ⟨t, Finset.mem_erase.mpr
              ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_powerset.mpr (Finset.subset_univ t)⟩⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv eqv _ _ fun x => ?_
      dsimp [eqv]
      ring
  rw [hsub_term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- **Depth-3 `Σ Π^{[d]} Σ` Matrix-Multiplication Rank Bound (`(2 ^ d - 2) * M`)**:
Over every field `K`, every depth-3 `Σ Π^{[d]} Σ` circuit `C` with `C.numGates` fan-in-`d` middle
product/AND gates that agrees with `⟨P, Q, R⟩` even merely on `≤ 1`-hot `{0, 1}` matrix pairs
`{(e_{a,b}, e_{c,d}), (e_{a,b}, 0), (0, e_{c,d}), (0, 0)}` satisfies
`powerRank (triMatMulTensor K P Q R) 1 ≤ (2 ^ d - 2) * C.numGates`. -/
theorem sigmaPiSigma_oneHot_powerRank_le (K : Type) [Field K] {P Q R d : ℕ}
    (C : SigmaPiSigmaCircuit K d (Fin P × Fin Q) (Fin Q × Fin R) (Fin P × Fin R))
    (h11 : ∀ (ab : Fin P × Fin Q) (cd : Fin Q × Fin R) (ik : Fin P × Fin R),
      C.eval (singleVec ab) (singleVec cd) ik =
        if ik.1 = ab.1 ∧ ab.2 = cd.1 ∧ cd.2 = ik.2 then 1 else 0)
    (h10 : ∀ (ab : Fin P × Fin Q) (ik : Fin P × Fin R), C.eval (singleVec ab) 0 ik = 0)
    (h01 : ∀ (cd : Fin Q × Fin R) (ik : Fin P × Fin R), C.eval 0 (singleVec cd) ik = 0)
    (h00 : ∀ ik : Fin P × Fin R, C.eval 0 0 ik = 0) :
    powerRank (triMatMulTensor K P Q R) 1 ≤ (2 ^ d - 2) * C.numGates := by
  have hbound := triMatMulTensor_powerRank_one_le_of_bilinear K
    (Idx := Fin C.numGates × ProperSubsets d)
    (fun idx ab => ∏ r ∈ idx.2.1, C.linX idx.1 r ab)
    (fun idx cd =>
      (∏ r ∈ Finset.univ \ idx.2.1, (C.const idx.1 r + C.linY idx.1 r cd)) -
        (∏ r ∈ Finset.univ \ idx.2.1, C.const idx.1 r))
    (fun idx ik => C.outWeight ik idx.1)
    (fun ab cd ik => by
      rw [← sigmaPiSigma_discrete2Jet_decomp C ab cd ik]
      unfold discrete2Jet
      rw [h11 ab cd ik, h10 ab ik, h01 cd ik, h00 ik]
      ring)
  simpa [Fintype.card_prod, Fintype.card_fin, card_properSubsets, Nat.mul_comm] using hbound

/-- Isomorphic embedding of any quadratic `SixVsSeven.Circuit` (`C.IsQuadratic`, AND-depth `1`)
into `SigmaPiSigmaCircuit (ZMod 2) 2` with identical gate count `numGates = C.size`. -/
def SixVsSeven.Circuit.toSigmaPiSigma {A B O : Type}
    (C : SixVsSeven.Circuit (A ⊕ B) O) : SigmaPiSigmaCircuit (ZMod 2) 2 A B O where
  numGates := C.size
  const g r := Fin.cases (C.left g).const (fun _ => (C.right g).const) r
  linX g r a := Fin.cases ((C.left g).lin (.inl a)) (fun _ => (C.right g).lin (.inl a)) r
  linY g r b := Fin.cases ((C.left g).lin (.inr b)) (fun _ => (C.right g).lin (.inr b)) r
  outConst o := (C.out o).const
  outLinX o a := (C.out o).lin (.inl a)
  outLinY o b := (C.out o).lin (.inr b)
  outWeight o g := (C.out o).gat g

lemma SixVsSeven.Circuit.toSigmaPiSigma_eval {A B O : Type} [Fintype A] [Fintype B]
    (C : SixVsSeven.Circuit (A ⊕ B) O) (hQ : C.IsQuadratic)
    (X : A → ZMod 2) (Y : B → ZMod 2) (o : O) :
    (SixVsSeven.Circuit.toSigmaPiSigma C).eval X Y o = C.outVal (Sum.elim X Y) o := by
  have hgate : ∀ g : Fin C.size,
      (SixVsSeven.Circuit.toSigmaPiSigma C).gateVal g X Y = C.gateVal (Sum.elim X Y) g := by
    intro g
    rw [SixVsSeven.Circuit.gateVal]
    unfold SigmaPiSigmaCircuit.gateVal SigmaPiSigmaCircuit.wireVal
      SixVsSeven.Circuit.toSigmaPiSigma SixVsSeven.Affine.evalBelow
    rw [Fin.prod_univ_two]
    have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
    rw [h1]
    have hL0 : ∀ j : Fin C.size, (C.left g).gat j = 0 := fun j => (hQ g j).1
    have hR0 : ∀ j : Fin C.size, (C.right g).gat j = 0 := fun j => (hQ g j).2
    simp only [Fin.cases_zero, Fin.cases_succ, hL0, hR0, zero_mul, dite_eq_ite, ite_self,
      Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
  unfold SigmaPiSigmaCircuit.eval SixVsSeven.Circuit.outVal
  rw [show (SixVsSeven.Circuit.toSigmaPiSigma C).outConst o = (C.out o).const from rfl,
      show (SixVsSeven.Circuit.toSigmaPiSigma C).outLinX o = fun a => (C.out o).lin (.inl a) from rfl,
      show (SixVsSeven.Circuit.toSigmaPiSigma C).outLinY o = fun b => (C.out o).lin (.inr b) from rfl]
  unfold SixVsSeven.Affine.evalBelow
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, add_assoc]
  congr 3
  refine Finset.sum_congr rfl fun g _ => ?_
  have hlt : g.val < C.size := g.isLt
  simp only [hlt, ↓reduceDIte]
  rw [← hgate g]
  rfl

/-- **Quadratic XOR–AND (`SixVsSeven.Circuit.IsQuadratic`) Rank Bound over `𝔽₂`**:
Every quadratic XOR–AND circuit `C` computing `(P × Q) × (Q × R)` `𝔽₂`-matrix multiplication
(even merely on `≤ 1`-hot `{0, 1}` matrix pairs) satisfies
`powerRank (triMatMulTensor (ZMod 2) P Q R) 1 ≤ 2 * C.size`. -/
theorem sixVsSeven_isQuadratic_powerRank_le {P Q R : ℕ}
    (C : SixVsSeven.Circuit (MatMulVar P Q R) (Fin P × Fin R))
    (hQ : C.IsQuadratic)
    (hcomp : ∀ (X : Fin P × Fin Q → ZMod 2) (Y : Fin Q × Fin R → ZMod 2) (ik : Fin P × Fin R),
      C.outVal (Sum.elim X Y) ik = ∑ j : Fin Q, X (ik.1, j) * Y (j, ik.2)) :
    powerRank (triMatMulTensor (ZMod 2) P Q R) 1 ≤ 2 * C.size := by
  have h := sigmaPiSigma_oneHot_powerRank_le (ZMod 2) (d := 2)
    (SixVsSeven.Circuit.toSigmaPiSigma C)
    (fun ab cd ik => by
      rcases ab with ⟨a, b⟩
      rcases cd with ⟨c, d⟩
      rcases ik with ⟨i, k⟩
      rw [SixVsSeven.Circuit.toSigmaPiSigma_eval C hQ, hcomp]
      dsimp only
      by_cases hcond : i = a ∧ b = c ∧ d = k
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single b]
        · simp [singleVec]
        · intro j _ hj
          simp [singleVec, hj]
        · intro habs; exact absurd (Finset.mem_univ b) habs
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h1 : (i, j) = (a, b) <;> by_cases h2 : (j, k) = (c, d)
        · exfalso
          exact hcond ⟨congrArg Prod.fst h1,
            (congrArg Prod.snd h1).symm.trans (congrArg Prod.fst h2),
            (congrArg Prod.snd h2).symm⟩
        · simp [singleVec, h1, h2]
        · simp [singleVec, h1, h2]
        · simp [singleVec, h1, h2])
    (fun ab ik => by rw [SixVsSeven.Circuit.toSigmaPiSigma_eval C hQ, hcomp]; simp)
    (fun cd ik => by rw [SixVsSeven.Circuit.toSigmaPiSigma_eval C hQ, hcomp]; simp)
    (fun ik => by rw [SixVsSeven.Circuit.toSigmaPiSigma_eval C hQ, hcomp]; simp)
  simpa [SixVsSeven.Circuit.toSigmaPiSigma] using h

/-! ### Exact integer sharpness of `2 ^ d - 2` per gate and `M = n²` collapse at fan-in `⌈log₂ n⌉ + 2` -/

/-- `r`-th binary bit `((m / 2 ^ r) % 2 : ZMod 2)` of a natural number `m`. -/
def natBitZMod2 (r m : ℕ) : ZMod 2 := (((m / 2 ^ r) % 2 : ℕ) : ZMod 2)

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 :=
  (zmod2_cases x).resolve_left hx

private lemma nat_mod2_eq_of_zmod2_eq {x y : ℕ} (hx : x < 2) (hy : y < 2)
    (h : (x : ZMod 2) = (y : ZMod 2)) : x = y := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
  · rfl
  · simp at h
  · simp at h
  · rfl

private lemma zmod2_xnor_bit_eq_one {x y : ℕ} (hx : x < 2) (hy : y < 2) :
    (1 + (x : ZMod 2) + (y : ZMod 2) = 1) ↔ x = y := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
  · simp
  · constructor
    · intro h; exact absurd (h ▸ rfl : (1 : ZMod 2) + 0 + 1 = 1) (zero_ne_one (α := ZMod 2))
    · intro h; omega
  · constructor
    · intro h; exact absurd (h ▸ rfl : (1 : ZMod 2) + 1 + 0 = 1) (zero_ne_one (α := ZMod 2))
    · intro h; omega
  · constructor
    · intro _; rfl
    · intro _
      change (1 : ZMod 2) + 1 + 1 = 1
      rfl

private lemma nat_eq_of_lt_two_pow_bits :
    ∀ {k a b : ℕ}, a < 2 ^ k → b < 2 ^ k →
      (∀ r : Fin k, natBitZMod2 r.val a = natBitZMod2 r.val b) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, hbits => by
    have h0 := nat_mod2_eq_of_zmod2_eq (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega))
      (by simpa [natBitZMod2] using hbits ⟨0, Nat.succ_pos k⟩)
    have ha' : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
    have hdiv : a / 2 = b / 2 := nat_eq_of_lt_two_pow_bits ha' hb' fun r => by
      have hr := hbits ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
      simpa [natBitZMod2, Nat.pow_succ, Nat.mul_comm (2 ^ r.val) 2,
        ← Nat.div_div_eq_div_mul] using hr
    omega

/-- Single fan-in-`d` XOR–AND–XOR circuit (`numGates = 1`) testing bitwise address equality of
`1`-hot vectors in `Fin (2 ^ d)`. -/
def addrEqSingleGateCircuit (d : ℕ) :
    SigmaPiSigmaCircuit (ZMod 2) d (Fin (2 ^ d)) (Fin (2 ^ d)) Unit where
  numGates := 1
  const _ _ := 1
  linX _ r a := natBitZMod2 r.val a.val
  linY _ r b := natBitZMod2 r.val b.val
  outConst _ := 0
  outLinX _ _ := 0
  outLinY _ _ := 0
  outWeight _ _ := 1

/-- **Integer-Exact Sharpness of the `2 ^ d - 2` Per-Gate Discrete 2-Jet Rank Bound**:
For every `d ≥ 1`, the single fan-in-`d` XOR–AND–XOR circuit `addrEqSingleGateCircuit d`
(`numGates = 1`) has discrete 2-jet matrix rank **exactly `2 ^ d - 2`** over `𝔽₂`:
1. it admits an explicit `(2 ^ d - 2)`-term rank-`1` factorization, and
2. every rank-`r` factorization `discrete2Jet (addrEqSingleGateCircuit d).eval a b () = ∑ l : Fin r, α l a * β l b`
   satisfies `2 ^ d - 2 ≤ r`. -/
theorem xorAndXor_single_gate_rank_sharp {d : ℕ} (hd : 1 ≤ d) :
    (∃ (α : Fin (2 ^ d - 2) → Fin (2 ^ d) → ZMod 2)
       (β : Fin (2 ^ d - 2) → Fin (2 ^ d) → ZMod 2),
      ∀ a b : Fin (2 ^ d),
        discrete2Jet (addrEqSingleGateCircuit d).eval a b () =
          ∑ l : Fin (2 ^ d - 2), α l a * β l b) ∧
    (∀ {r : ℕ} (α : Fin r → Fin (2 ^ d) → ZMod 2) (β : Fin r → Fin (2 ^ d) → ZMod 2),
      (∀ a b : Fin (2 ^ d),
        discrete2Jet (addrEqSingleGateCircuit d).eval a b () =
          ∑ l : Fin r, α l a * β l b) →
      2 ^ d - 2 ≤ r) := by
  let C := addrEqSingleGateCircuit d
  constructor
  · let eqv : (Fin 1 × ProperSubsets d) ≃ Fin (2 ^ d - 2) :=
      Fintype.equivOfCardEq (by simp [card_properSubsets])
    refine ⟨fun l a => ∏ x ∈ (eqv.symm l).2.1, C.linX (eqv.symm l).1 x a,
      fun l b =>
        ((∏ x ∈ Finset.univ \ (eqv.symm l).2.1,
            (C.const (eqv.symm l).1 x + C.linY (eqv.symm l).1 x b)) -
          (∏ x ∈ Finset.univ \ (eqv.symm l).2.1, C.const (eqv.symm l).1 x)) *
          C.outWeight () (eqv.symm l).1, ?_⟩
    intro a b
    rw [sigmaPiSigma_discrete2Jet_decomp C a b ()]
    refine Fintype.sum_equiv eqv _ _ fun idx => ?_
    simp [mul_assoc]
  · intro r α β hfac
    -- Compute `discrete2Jet C.eval a b () = (if a = b then 1 else 0) + 1` for nonzero `a, b`.
    let Nz := { a : Fin (2 ^ d) // a.val ≠ 0 }
    have h2d : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    have hcard_Nz : Fintype.card Nz = 2 ^ d - 1 := by
      let z0 : Fin (2 ^ d) := ⟨0, by omega⟩
      let S_nz : Finset (Fin (2 ^ d)) := (Finset.univ : Finset (Fin (2 ^ d))).erase z0
      have heqv : Nz ≃ { a : Fin (2 ^ d) // a ∈ S_nz } :=
        { toFun := fun ⟨a, ha⟩ =>
            ⟨a, Finset.mem_erase.mpr ⟨fun h => ha (congrArg Fin.val h), Finset.mem_univ a⟩⟩
          invFun := fun ⟨a, ha⟩ =>
            ⟨a, fun hv => (Finset.mem_erase.mp ha).1 (Fin.ext hv)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heqv, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
    have hjet_nz : ∀ a b : Nz,
        discrete2Jet C.eval a.1 b.1 () = (if a = b then (1 : ZMod 2) else 0) + 1 := by
      intro a b
      unfold discrete2Jet
      have hev : ∀ X Y : Fin (2 ^ d) → ZMod 2,
          C.eval X Y () =
            ∏ j : Fin d,
              (1 + (∑ u : Fin (2 ^ d), natBitZMod2 j.val u.val * X u) +
                (∑ v : Fin (2 ^ d), natBitZMod2 j.val v.val * Y v)) := by
        intro X Y
        unfold SigmaPiSigmaCircuit.eval SigmaPiSigmaCircuit.gateVal SigmaPiSigmaCircuit.wireVal
        dsimp only [C, addrEqSingleGateCircuit]
        simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_mul]
        exact Fin.sum_univ_one _
      rw [hev, hev, hev, hev]
      have hsingle : ∀ (u : Fin (2 ^ d)) (j : Fin d),
          (∑ x : Fin (2 ^ d), natBitZMod2 j.val x.val * singleVec u x) =
            natBitZMod2 j.val u.val := fun u j => by
        rw [Finset.sum_eq_single u]
        · simp [singleVec]
        · intro x _ hx; simp [singleVec, hx]
        · intro habs; exact absurd (Finset.mem_univ u) habs
      simp_rw [hsingle, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      have h00 : (∏ _j : Fin d, (1 : ZMod 2)) = 1 := Finset.prod_const_one
      have h10 : (∏ j : Fin d, (1 + natBitZMod2 j.val a.1.val)) = 0 := by
        by_contra hne
        have hall : ∀ j : Fin d, natBitZMod2 j.val a.1.val = natBitZMod2 j.val 0 := by
          intro j
          have hj_ne : 1 + natBitZMod2 j.val a.1.val ≠ 0 := fun hz =>
            hne (Finset.prod_eq_zero (Finset.mem_univ j) hz)
          have hj_one : 1 + natBitZMod2 j.val a.1.val + ((0 : ℕ) : ZMod 2) = 1 := by
            simpa using zmod2_eq_one_of_ne_zero hj_ne
          have hmod := (zmod2_xnor_bit_eq_one (Nat.mod_lt _ (by omega)) (by omega)).mp hj_one
          simp [natBitZMod2, hmod]
        exact a.2 (nat_eq_of_lt_two_pow_bits a.1.isLt (by omega) hall)
      have h01 : (∏ j : Fin d, (1 + natBitZMod2 j.val b.1.val)) = 0 := by
        by_contra hne
        have hall : ∀ j : Fin d, natBitZMod2 j.val b.1.val = natBitZMod2 j.val 0 := by
          intro j
          have hj_ne : 1 + natBitZMod2 j.val b.1.val ≠ 0 := fun hz =>
            hne (Finset.prod_eq_zero (Finset.mem_univ j) hz)
          have hj_one : 1 + natBitZMod2 j.val b.1.val + ((0 : ℕ) : ZMod 2) = 1 := by
            simpa using zmod2_eq_one_of_ne_zero hj_ne
          have hmod := (zmod2_xnor_bit_eq_one (Nat.mod_lt _ (by omega)) (by omega)).mp hj_one
          simp [natBitZMod2, hmod]
        exact b.2 (nat_eq_of_lt_two_pow_bits b.1.isLt (by omega) hall)
      have h11 : (∏ j : Fin d, (1 + natBitZMod2 j.val a.1.val + natBitZMod2 j.val b.1.val)) =
          if a = b then 1 else 0 := by
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          refine Finset.prod_eq_one fun j _ => ?_
          exact (zmod2_xnor_bit_eq_one (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))).mpr rfl
        · simp only [hab, ↓reduceIte]
          have hval_ne : a.1.val ≠ b.1.val := fun hv => hab (Subtype.ext (Fin.ext hv))
          have hex : ∃ j : Fin d, natBitZMod2 j.val a.1.val ≠ natBitZMod2 j.val b.1.val := by
            by_contra! hall
            exact hval_ne (nat_eq_of_lt_two_pow_bits a.1.isLt b.1.isLt hall)
          rcases hex with ⟨j, hj⟩
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          by_contra hj_nz
          have hj1 := zmod2_eq_one_of_ne_zero hj_nz
          have hmod := (zmod2_xnor_bit_eq_one (Nat.mod_lt _ (by omega))
            (Nat.mod_lt _ (by omega))).mp hj1
          exact hj (by simp [natBitZMod2, hmod])
      rw [h11, h10, h01, h00]
      ring
    -- Zero-sum hyperplane `H = ker (∑_{b : Nz})` on `Nz → ZMod 2` has dimension `(2^d - 1) - 1 = 2^d - 2`
    -- and is fixed pointwise by `I + J`, injecting `H` into `Fin r → ZMod 2`.
    let sumMap : (Nz → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun f => ∑ b : Nz, f b
        map_add' := fun f g => Finset.sum_add_distrib
        map_smul' := fun c f => by simp [Finset.mul_sum] }
    let H : Submodule (ZMod 2) (Nz → ZMod 2) := LinearMap.ker sumMap
    have hrange_top : LinearMap.range sumMap = ⊤ := by
      rw [eq_top_iff]
      intro c _
      let a₁ : Nz := ⟨⟨1, h2d⟩, Nat.one_ne_zero⟩
      refine ⟨fun x => if x = a₁ then c else 0, ?_⟩
      change (∑ b : Nz, if b = a₁ then c else 0) = c
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro b _ hb; simp [hb]
      · intro habs; exact absurd (Finset.mem_univ a₁) habs
    have hfinrank_H : Module.finrank (ZMod 2) H = 2 ^ d - 2 := by
      have hpi : Module.finrank (ZMod 2) (Nz → ZMod 2) = Fintype.card Nz :=
        Module.finrank_pi (R := ZMod 2)
      have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
      rw [hrange_top, finrank_top, Module.finrank_self, hpi, hcard_Nz] at hrn
      change 1 + Module.finrank (ZMod 2) H = 2 ^ d - 1 at hrn
      omega
    let Ψ : H →ₗ[ZMod 2] (Fin r → ZMod 2) :=
      { toFun := fun f l => ∑ b : Nz, β l b.1 * f.1 b
        map_add' := fun f g => by
          funext l; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c f => by
          funext l; simp [Finset.mul_sum, mul_left_comm] }
    have hΨ_inj : Function.Injective Ψ := by
      intro f g hfg
      apply Subtype.ext
      funext a
      have hfac_ab : ∀ b : Nz, (∑ l : Fin r, α l a.1 * β l b.1) =
          (if a = b then (1 : ZMod 2) else 0) + 1 :=
        fun b => (hfac a.1 b.1).symm.trans (hjet_nz a b)
      have hact : ∀ u : H, (∑ l : Fin r, α l a.1 * Ψ u l) = u.1 a := by
        intro u
        dsimp [Ψ]
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hfac_ab, add_mul, one_mul]
        rw [Finset.sum_add_distrib]
        have hdiag : (∑ x : Nz, (if a = x then (1 : ZMod 2) else 0) * u.1 x) = u.1 a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro habs; exact absurd (Finset.mem_univ a) habs
        have hker : (∑ x : Nz, u.1 x) = 0 := LinearMap.mem_ker.mp u.2
        rw [hdiag, hker, add_zero]
      rw [← hact f, ← hact g, hfg]
    have hle := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    rw [hfinrank_H, Module.finrank_pi (R := ZMod 2), Fintype.card_fin] at hle
    exact hle

/-- **Above-Threshold `M = n²` Collapse for Depth-3 `Σ_⊕ Π_∧^{[k + 2]} Σ_⊕` Circuits (`n ≤ 2 ^ k`)**:
Whenever `n ≤ 2 ^ k`, an explicit depth-3 XOR–AND–XOR circuit with **only `n²` middle AND gates**
of fan-in `k + 2` (`Row_i(X) ∧ Col_j(Y) ∧ ⋀_{r < k} (1 ⊕ bit_r(col(X)) ⊕ bit_r(row(Y)))`) agrees
with `n × n` `𝔽₂`-matrix multiplication on **all `≤ 1`-hot matrix pairs `(s • E_{a,b}, t • E_{c,d})`**
(demonstrating that the `(2 ^ d - 2) * M` rank bound collapses sharply from superquadratic to `n²`
at fan-in `d = ⌈log₂ n⌉ + 2`). -/
theorem exists_xorAndXor_oneHot_n_sq {n k : ℕ} (hn : n ≤ 2 ^ k) :
    ∃ C : SigmaPiSigmaCircuit (ZMod 2) (k + 2) (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n),
      C.numGates = n ^ 2 ∧
      ∀ (ab cd : Fin n × Fin n) (s t : ZMod 2) (ij : Fin n × Fin n),
        C.eval (fun pq => if pq = ab then s else 0) (fun qr => if qr = cd then t else 0) ij =
          ∑ q : Fin n,
            (if (ij.1, q) = ab then s else 0) * (if (q, ij.2) = cd then t else 0) := by
  let eqv : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let C : SigmaPiSigmaCircuit (ZMod 2) (k + 2) (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n) :=
    { numGates := n * n
      const := fun _ r => if r.val < 2 then 0 else 1
      linX := fun g r pq =>
        let ij := eqv.symm g
        if r.val = 0 then (if pq.1 = ij.1 then 1 else 0)
        else if r.val = 1 then 0
        else natBitZMod2 (r.val - 2) pq.2.val
      linY := fun g r qr =>
        let ij := eqv.symm g
        if r.val = 0 then 0
        else if r.val = 1 then (if qr.2 = ij.2 then 1 else 0)
        else natBitZMod2 (r.val - 2) qr.1.val
      outConst := fun _ => 0
      outLinX := fun _ _ => 0
      outLinY := fun _ _ => 0
      outWeight := fun ij g => if g = eqv ij then 1 else 0 }
  refine ⟨C, sq n |>.symm, ?_⟩
  intro ab cd s t ij
  let X : Fin n × Fin n → ZMod 2 := fun pq => if pq = ab then s else 0
  let Y : Fin n × Fin n → ZMod 2 := fun qr => if qr = cd then t else 0
  change C.eval X Y ij = ∑ q : Fin n, X (ij.1, q) * Y (q, ij.2)
  unfold SigmaPiSigmaCircuit.eval
  simp only [C, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single (eqv ij)]
  · simp only [↓reduceIte, one_mul]
    unfold SigmaPiSigmaCircuit.gateVal
    have hsplit :
        (∏ r : Fin (k + 2), C.wireVal (eqv ij) r X Y) =
          C.wireVal (eqv ij) ⟨0, by omega⟩ X Y *
            C.wireVal (eqv ij) ⟨1, by omega⟩ X Y *
            ∏ r : Fin k, C.wireVal (eqv ij) ⟨r.val + 2, by omega⟩ X Y := by
      have hstep : ∀ (m : ℕ) (f : Fin (m + 2) → ZMod 2),
          (∏ r : Fin (m + 2), f r) =
            f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * ∏ r : Fin m, f ⟨r.val + 2, by omega⟩ := by
        intro m f
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
        rfl
      exact hstep k _
    rw [hsplit]
    have hw0 : C.wireVal (eqv ij) ⟨0, by omega⟩ X Y = if ab.1 = ij.1 then s else 0 := by
      unfold SigmaPiSigmaCircuit.wireVal
      simp only [C, eqv.symm_apply_apply, Nat.zero_lt_succ, ↓reduceIte, zero_add, zero_mul,
        Finset.sum_const_zero, add_zero, X]
      rw [Finset.sum_eq_single ab]
      · simp
      · intro pq _ hpq; simp [hpq]
      · intro habs; exact absurd (Finset.mem_univ ab) habs
    have hw1 : C.wireVal (eqv ij) ⟨1, by omega⟩ X Y = if cd.2 = ij.2 then t else 0 := by
      unfold SigmaPiSigmaCircuit.wireVal
      have h1lt2 : (1 : ℕ) < 2 := by omega
      have h1ne0 : (1 : ℕ) ≠ 0 := by omega
      simp only [C, eqv.symm_apply_apply, h1lt2, h1ne0, ↓reduceIte, zero_add, zero_mul,
        Finset.sum_const_zero, Y]
      rw [Finset.sum_eq_single cd]
      · simp
      · intro qr _ hqr; simp [hqr]
      · intro habs; exact absurd (Finset.mem_univ cd) habs
    have hwk : ∀ r : Fin k,
        C.wireVal (eqv ij) ⟨r.val + 2, by omega⟩ X Y =
          1 + natBitZMod2 r.val ab.2.val * s + natBitZMod2 r.val cd.1.val * t := fun r => by
      unfold SigmaPiSigmaCircuit.wireVal
      have hlt : ¬ (r.val + 2 < 2) := by omega
      have hne0 : r.val + 2 ≠ 0 := by omega
      have hne1 : r.val + 2 ≠ 1 := by omega
      have hsub : r.val + 2 - 2 = r.val := by omega
      simp only [C, hlt, hne0, hne1, hsub, ↓reduceIte, X, Y]
      congr 2
      · rw [Finset.sum_eq_single ab]
        · simp
        · intro pq _ hpq; simp [hpq]
        · intro habs; exact absurd (Finset.mem_univ ab) habs
      · rw [Finset.sum_eq_single cd]
        · simp
        · intro qr _ hqr; simp [hqr]
        · intro habs; exact absurd (Finset.mem_univ cd) habs
    simp_rw [hw0, hw1, hwk]
    have hRHS : (∑ q : Fin n, X (ij.1, q) * Y (q, ij.2)) =
        if ab.1 = ij.1 ∧ ab.2 = cd.1 ∧ cd.2 = ij.2 then s * t else 0 := by
      simp only [X, Y]
      by_cases hcond : ab.1 = ij.1 ∧ ab.2 = cd.1 ∧ cd.2 = ij.2
      · rcases hcond with ⟨h1, h2, h3⟩
        have hpos : ab.1 = ij.1 ∧ ab.2 = cd.1 ∧ cd.2 = ij.2 := ⟨h1, h2, h3⟩
        simp only [hpos]
        rw [Finset.sum_eq_single ab.2]
        · rcases ab with ⟨a, b⟩; rcases cd with ⟨c, d⟩
          dsimp at h1 h2 h3; subst h1; subst h2; subst h3; simp
        · intro q _ hq; rcases ab with ⟨a, b⟩; simp [hq]
        · intro habs; exact absurd (Finset.mem_univ ab.2) habs
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases h1 : (ij.1, q) = ab <;> by_cases h2 : (q, ij.2) = cd
        · exfalso
          exact hcond ⟨(congrArg Prod.fst h1).symm,
            (congrArg Prod.snd h1).symm.trans (congrArg Prod.fst h2),
            (congrArg Prod.snd h2).symm⟩
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
    rw [hRHS]
    rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl
    · simp
    · simp
    · simp
    · simp only [mul_one]
      by_cases h1 : ab.1 = ij.1 <;> by_cases h3 : cd.2 = ij.2
      · simp only [h1, h3, ↓reduceIte, one_mul, true_and, and_true]
        by_cases h2 : ab.2 = cd.1
        · simp only [h2, ↓reduceIte]
          refine Finset.prod_eq_one fun r _ => ?_
          exact (zmod2_xnor_bit_eq_one (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))).mpr rfl
        · simp only [h2, ↓reduceIte]
          have hex : ∃ r : Fin k, natBitZMod2 r.val ab.2.val ≠ natBitZMod2 r.val cd.1.val := by
            by_contra! hall
            exact h2 (Fin.ext (nat_eq_of_lt_two_pow_bits (ab.2.isLt.trans_le hn)
              (cd.1.isLt.trans_le hn) hall))
          rcases hex with ⟨r, hr⟩
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          by_contra hr_nz
          have hr1 := zmod2_eq_one_of_ne_zero hr_nz
          have hmod := (zmod2_xnor_bit_eq_one (Nat.mod_lt _ (by omega))
            (Nat.mod_lt _ (by omega))).mp hr1
          exact hr (by simp [natBitZMod2, hmod])
      · simp [h1, h3]
      · simp [h1, h3]
      · simp [h1, h3]
  · intro g _ hg
    simp [hg]
  · intro habs; exact absurd (Finset.mem_univ (eqv ij)) habs

/-! ## Section 4: Zero-Overhead `𝔽₂`-Algebra Bit-Slicing Transfer in `SixVsSeven.Circuit` -/

/-- Pre-compose a `SixVsSeven.Affine` form with an `𝔽₂`-linear input map `M_in : I → I' → ZMod 2`. -/
def SixVsSeven.Affine.pullLin {I I' : Type} [Fintype I] {g : ℕ}
    (A : SixVsSeven.Affine I g) (M_in : I → I' → ZMod 2) : SixVsSeven.Affine I' g where
  const := A.const
  lin i' := ∑ i : I, A.lin i * M_in i i'
  gat := A.gat

/-- `𝔽₂`-linear combination of a family of `SixVsSeven.Affine` forms. -/
def SixVsSeven.Affine.sumSmul {I' O : Type} [Fintype O] {g : ℕ}
    (w : O → ZMod 2) (As : O → SixVsSeven.Affine I' g) : SixVsSeven.Affine I' g where
  const := ∑ o : O, w o * (As o).const
  lin i' := ∑ o : O, w o * (As o).lin i'
  gat j := ∑ o : O, w o * (As o).gat j

/-- Zero-overhead `𝔽₂`-linear input pullback and output pushforward on a `SixVsSeven.Circuit`
(`size` unchanged, zero extra AND gates, and `IsQuadratic` preserved). -/
def SixVsSeven.Circuit.pullPush {I I' O O' : Type} [Fintype I] [Fintype O]
    (C : SixVsSeven.Circuit I O) (M_in : I → I' → ZMod 2) (M_out : O' → O → ZMod 2) :
    SixVsSeven.Circuit I' O' where
  size := C.size
  left r := SixVsSeven.Affine.pullLin (C.left r) M_in
  right r := SixVsSeven.Affine.pullLin (C.right r) M_in
  out o' := SixVsSeven.Affine.sumSmul (M_out o') (fun o => SixVsSeven.Affine.pullLin (C.out o) M_in)

@[simp]
lemma SixVsSeven.Circuit.size_pullPush {I I' O O' : Type} [Fintype I] [Fintype O]
    (C : SixVsSeven.Circuit I O) (M_in : I → I' → ZMod 2) (M_out : O' → O → ZMod 2) :
    (SixVsSeven.Circuit.pullPush C M_in M_out).size = C.size := rfl

lemma SixVsSeven.Circuit.isQuadratic_pullPush {I I' O O' : Type} [Fintype I] [Fintype O]
    (C : SixVsSeven.Circuit I O) (M_in : I → I' → ZMod 2) (M_out : O' → O → ZMod 2)
    (hQ : C.IsQuadratic) :
    (SixVsSeven.Circuit.pullPush C M_in M_out).IsQuadratic := by
  intro r j
  exact hQ r j

lemma SixVsSeven.Circuit.outVal_pullPush {I I' O O' : Type} [Fintype I] [Fintype I'] [Fintype O]
    (C : SixVsSeven.Circuit I O) (M_in : I → I' → ZMod 2) (M_out : O' → O → ZMod 2)
    (x : I' → ZMod 2) (o' : O') :
    (SixVsSeven.Circuit.pullPush C M_in M_out).outVal x o' =
      ∑ o : O, M_out o' o * C.outVal (fun i => ∑ i' : I', M_in i i' * x i') o := by
  let C' : SixVsSeven.Circuit I' O' := SixVsSeven.Circuit.pullPush C M_in M_out
  have hsz : C.size = C'.size := rfl
  have hpull_eval : ∀ {g : ℕ} (A : SixVsSeven.Affine I g) (bound : ℕ)
      (v : (j : Fin g) → j.val < bound → ZMod 2),
      (SixVsSeven.Affine.pullLin A M_in).evalBelow x bound v =
        A.evalBelow (fun i => ∑ i' : I', M_in i i' * x i') bound v := by
    intro g A bound v
    unfold SixVsSeven.Affine.evalBelow SixVsSeven.Affine.pullLin
    congr 2
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hgate : ∀ n : ℕ, ∀ r' : Fin C'.size, r'.val < n →
      C'.gateVal x r' =
        C.gateVal (fun i => ∑ i' : I', M_in i i' * x i') (Fin.cast hsz.symm r') := by
    intro n
    induction n with
    | zero => intro r' hr; omega
    | succ n ih =>
      intro r' hr
      conv_lhs => rw [SixVsSeven.Circuit.gateVal]
      conv_rhs => rw [SixVsSeven.Circuit.gateVal]
      have hL : C'.left r' = SixVsSeven.Affine.pullLin (C.left (Fin.cast hsz.symm r')) M_in := rfl
      have hR : C'.right r' = SixVsSeven.Affine.pullLin (C.right (Fin.cast hsz.symm r')) M_in := rfl
      have hsub :
          (C'.left r').evalBelow x r'.val (fun j' _ => C'.gateVal x j') =
            (C.left (Fin.cast hsz.symm r')).evalBelow (fun i => ∑ i' : I', M_in i i' * x i')
              (Fin.cast hsz.symm r').val
              (fun j _ => C.gateVal (fun i => ∑ i' : I', M_in i i' * x i') j) := by
        change (SixVsSeven.Affine.pullLin (C.left (Fin.cast hsz.symm r')) M_in).evalBelow x r'.val
            (fun j : Fin C.size => fun _ => C'.gateVal x (Fin.cast hsz j)) = _
        rw [hpull_eval]
        unfold SixVsSeven.Affine.evalBelow
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hval : (Fin.cast hsz.symm r').val = r'.val := rfl
        rw [hval]
        by_cases hj : j.val < r'.val
        · have hj' : (Fin.cast hsz j).val < n :=
            (show j.val < r'.val from hj).trans_le (Nat.le_of_lt_succ hr)
          have hih := ih (Fin.cast hsz j) hj'
          have hcast_id : Fin.cast hsz.symm (Fin.cast hsz j) = j := by ext; rfl
          rw [hcast_id] at hih
          simp only [hj, ↓reduceDIte, hih]
        · simp only [hj, ↓reduceDIte]
      have hsubR :
          (C'.right r').evalBelow x r'.val (fun j' _ => C'.gateVal x j') =
            (C.right (Fin.cast hsz.symm r')).evalBelow (fun i => ∑ i' : I', M_in i i' * x i')
              (Fin.cast hsz.symm r').val
              (fun j _ => C.gateVal (fun i => ∑ i' : I', M_in i i' * x i') j) := by
        change (SixVsSeven.Affine.pullLin (C.right (Fin.cast hsz.symm r')) M_in).evalBelow x r'.val
            (fun j : Fin C.size => fun _ => C'.gateVal x (Fin.cast hsz j)) = _
        rw [hpull_eval]
        unfold SixVsSeven.Affine.evalBelow
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hval : (Fin.cast hsz.symm r').val = r'.val := rfl
        rw [hval]
        by_cases hj : j.val < r'.val
        · have hj' : (Fin.cast hsz j).val < n :=
            (show j.val < r'.val from hj).trans_le (Nat.le_of_lt_succ hr)
          have hih := ih (Fin.cast hsz j) hj'
          have hcast_id : Fin.cast hsz.symm (Fin.cast hsz j) = j := by ext; rfl
          rw [hcast_id] at hih
          simp only [hj, ↓reduceDIte, hih]
        · simp only [hj, ↓reduceDIte]
      rw [hsub, hsubR]
  change (SixVsSeven.Affine.sumSmul (M_out o')
      (fun o => SixVsSeven.Affine.pullLin (C.out o) M_in)).evalBelow x C.size
      (fun (j : Fin C.size) _ => C'.gateVal x (Fin.cast hsz j)) = _
  unfold SixVsSeven.Affine.evalBelow SixVsSeven.Affine.sumSmul
  have h1 : (∑ i' : I', (∑ o : O, M_out o' o * (SixVsSeven.Affine.pullLin (C.out o) M_in).lin i') * x i') =
      ∑ o : O, M_out o' o * ∑ i' : I', (SixVsSeven.Affine.pullLin (C.out o) M_in).lin i' * x i' := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have h2 : (∑ j : Fin C.size,
      if h : j.val < C.size then
        (∑ o : O, M_out o' o * (SixVsSeven.Affine.pullLin (C.out o) M_in).gat j) *
          C'.gateVal x (Fin.cast hsz j)
      else 0) =
      ∑ o : O, M_out o' o * ∑ j : Fin C.size,
        (if h : j.val < C.size then
          (C.out o).gat j * C.gateVal (fun i => ∑ i' : I', M_in i i' * x i') j else 0) := by
    have hstep : (∑ j : Fin C.size,
        if h : j.val < C.size then
          (∑ o : O, M_out o' o * (SixVsSeven.Affine.pullLin (C.out o) M_in).gat j) *
            C'.gateVal x (Fin.cast hsz j)
        else 0) =
        ∑ j : Fin C.size, ∑ o : O,
          M_out o' o * ((C.out o).gat j *
            C.gateVal (fun i => ∑ i' : I', M_in i i' * x i') j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_lt : j.val < C.size := j.isLt
      have hgj : C'.gateVal x (Fin.cast hsz j) =
          C.gateVal (fun i => ∑ i' : I', M_in i i' * x i') j := by
        have hg := hgate C.size (Fin.cast hsz j) hj_lt
        have hcast_id : Fin.cast hsz.symm (Fin.cast hsz j) = j := by ext; rfl
        rwa [hcast_id] at hg
      simp only [hj_lt, ↓reduceDIte, hgj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun o _ => ?_
      dsimp [SixVsSeven.Affine.pullLin]
      ring
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_lt : j.val < C.size := j.isLt
    simp only [hj_lt, ↓reduceDIte]
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← mul_add, ← mul_add]
  change M_out o' o * (SixVsSeven.Affine.pullLin (C.out o) M_in).evalBelow x C.size
      (fun j _ => C.gateVal (fun i => ∑ i' : I', M_in i i' * x i') j) = _
  rw [hpull_eval]
  rfl

/-- **Zero-Overhead Left-Regular Bit-Slicing Transfer for Finite `𝔽₂`-Algebras**:
Let `A` be any finite-dimensional `𝔽₂`-algebra (`[Ring A] [Algebra (ZMod 2) A]`) equipped with an
`𝔽₂`-linear coordinate isomorphism `φ : A ≃ₗ[ZMod 2] (Fin d → ZMod 2)`. Then any
`SixVsSeven.Circuit` of size `S` computing `(P * d) × (Q * d)` by `(Q * d) × (R * d)` `𝔽₂`-matrix
multiplication transfers with **zero additional AND gates (`size = S`, preserving `IsQuadratic`)**
into a `SixVsSeven.Circuit` computing bit-sliced `P × Q` by `Q × R` `A`-matrix multiplication. -/
theorem sixVsSevenCircuit_extension_algebra_transfer
    {A : Type} [Ring A] [Algebra (ZMod 2) A] {P Q R d : ℕ}
    (φ : A ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (C : SixVsSeven.Circuit (MatMulVar (P * d) (Q * d) (R * d)) (Fin (P * d) × Fin (R * d)))
    (hC : ∀ (X : Fin (P * d) × Fin (Q * d) → ZMod 2)
            (Y : Fin (Q * d) × Fin (R * d) → ZMod 2)
            (ik : Fin (P * d) × Fin (R * d)),
      C.outVal (Sum.elim X Y) ik = ∑ j : Fin (Q * d), X (ik.1, j) * Y (j, ik.2)) :
    ∃ C_A : SixVsSeven.Circuit
        ((Fin P × Fin Q × Fin d) ⊕ (Fin Q × Fin R × Fin d))
        (Fin P × Fin R × Fin d),
      C_A.size = C.size ∧
      (C.IsQuadratic → C_A.IsQuadratic) ∧
      ∀ (X : Fin P → Fin Q → A) (Y : Fin Q → Fin R → A)
        (i : Fin P) (k : Fin R) (u : Fin d),
        C_A.outVal
          (Sum.elim (fun pqs => φ (X pqs.1 pqs.2.1) pqs.2.2)
                    (fun qrs => φ (Y qrs.1 qrs.2.1) qrs.2.2))
          (i, k, u) =
          φ (∑ q : Fin Q, X i q * Y q k) u := by
  let eP : Fin P × Fin d ≃ Fin (P * d) := finProdFinEquiv
  let eQ : Fin Q × Fin d ≃ Fin (Q * d) := finProdFinEquiv
  let eR : Fin R × Fin d ≃ Fin (R * d) := finProdFinEquiv
  let basis (s : Fin d) : A := φ.symm (singleVec s)
  have hdecomp : ∀ a : A, a = ∑ s : Fin d, (φ a s) • basis s := fun a => by
    apply φ.injective
    rw [map_sum]
    funext t
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, LinearEquiv.apply_symm_apply,
      smul_eq_mul, basis]
    rw [Finset.sum_eq_single t]
    · simp [singleVec]
    · intro s _ hs; simp [singleVec, Ne.symm hs]
    · intro habs; exact absurd (Finset.mem_univ t) habs
  -- Purely `𝔽₂`-linear left-regular input embedding and `1_A`-readout pushforward.
  let M_in : MatMulVar (P * d) (Q * d) (R * d) →
      ((Fin P × Fin Q × Fin d) ⊕ (Fin Q × Fin R × Fin d)) → ZMod 2 :=
    fun v inp =>
      match v, inp with
      | .inl pd_qd, .inl (p, q, s) =>
          let (p', u) := eP.symm pd_qd.1
          let (q', v') := eQ.symm pd_qd.2
          if p = p' ∧ q = q' then φ (basis s * basis v') u else 0
      | .inr qd_rd, .inr (q, r, t) =>
          let (q', v') := eQ.symm qd_rd.1
          let (r', w) := eR.symm qd_rd.2
          if q = q' ∧ r = r' then φ (basis t * basis w) v' else 0
      | _, _ => 0
  let M_out : (Fin P × Fin R × Fin d) → (Fin (P * d) × Fin (R * d)) → ZMod 2 :=
    fun (i, k, u) (pd, rd) =>
      let (i', u') := eP.symm pd
      let (k', w) := eR.symm rd
      if i' = i ∧ u' = u ∧ k' = k then φ 1 w else 0
  let C_A := SixVsSeven.Circuit.pullPush C M_in M_out
  refine ⟨C_A, rfl, SixVsSeven.Circuit.isQuadratic_pullPush C M_in M_out, ?_⟩
  intro X Y i k u
  rw [SixVsSeven.Circuit.outVal_pullPush]
  let x_bits : (Fin P × Fin Q × Fin d) ⊕ (Fin Q × Fin R × Fin d) → ZMod 2 :=
    Sum.elim (fun pqs => φ (X pqs.1 pqs.2.1) pqs.2.2)
             (fun qrs => φ (Y qrs.1 qrs.2.1) qrs.2.2)
  let X_mat : Fin (P * d) × Fin (Q * d) → ZMod 2 := fun (pd, qd) =>
    let (p', u') := eP.symm pd
    let (q', v') := eQ.symm qd
    φ (X p' q' * basis v') u'
  let Y_mat : Fin (Q * d) × Fin (R * d) → ZMod 2 := fun (qd, rd) =>
    let (q', v') := eQ.symm qd
    let (r', w') := eR.symm rd
    φ (Y q' r' * basis w') v'
  have hinp_eq :
      (fun v => ∑ i' : (Fin P × Fin Q × Fin d) ⊕ (Fin Q × Fin R × Fin d), M_in v i' * x_bits i') =
        Sum.elim X_mat Y_mat := by
    funext v
    rcases v with ⟨pd, qd⟩ | ⟨qd, rd⟩
    · rw [Fintype.sum_sum_type]
      simp only [M_in, zero_mul, Finset.sum_const_zero, add_zero, x_bits, Sum.elim_inl,
        Sum.elim_inr, X_mat]
      rcases hP : eP.symm pd with ⟨p', u'⟩
      rcases hQ : eQ.symm qd with ⟨q', v'⟩
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p', Finset.sum_eq_single q']
      · simp only [true_and, ↓reduceIte]
        have hlin : X p' q' * basis v' = ∑ s : Fin d, (φ (X p' q') s) • (basis s * basis v') := by
          conv_lhs => rw [hdecomp (X p' q')]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => smul_mul_assoc _ _ _
        rw [hlin, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      · intro q _ hq; simp [hq]
      · intro habs; exact absurd (Finset.mem_univ q') habs
      · intro p _ hp; simp [hp]
      · intro habs; exact absurd (Finset.mem_univ p') habs
    · rw [Fintype.sum_sum_type]
      simp only [M_in, zero_mul, Finset.sum_const_zero, zero_add, x_bits, Sum.elim_inl,
        Sum.elim_inr, Y_mat]
      rcases hQ : eQ.symm qd with ⟨q', v'⟩
      rcases hR : eR.symm rd with ⟨r', w'⟩
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single q', Finset.sum_eq_single r']
      · simp only [true_and, ↓reduceIte]
        have hlin : Y q' r' * basis w' = ∑ t : Fin d, (φ (Y q' r') t) • (basis t * basis w') := by
          conv_lhs => rw [hdecomp (Y q' r')]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => smul_mul_assoc _ _ _
        rw [hlin, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      · intro r _ hr; simp [hr]
      · intro habs; exact absurd (Finset.mem_univ r') habs
      · intro q _ hq; simp [hq]
      · intro habs; exact absurd (Finset.mem_univ q') habs
  change (∑ o : Fin (P * d) × Fin (R * d),
      M_out (i, k, u) o * C.outVal (fun v => ∑ i', M_in v i' * x_bits i') o) = _
  rw [hinp_eq]
  simp_rw [hC X_mat Y_mat]
  -- Collapse the outer sum over `o = (eP (i, u), eR (k, w))` (`w : Fin d`).
  have hout :
      (∑ o : Fin (P * d) × Fin (R * d),
          M_out (i, k, u) o * ∑ j : Fin (Q * d), X_mat (o.1, j) * Y_mat (j, o.2)) =
        ∑ w : Fin d, φ 1 w *
          ∑ q : Fin Q, ∑ v : Fin d,
            φ (X i q * basis v) u * φ (Y q k * basis w) v := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (eP (i, u))]
    · rw [ ← eR.sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun w _ => ?_
        simp only [M_out, eP.symm_apply_apply, eR.symm_apply_apply, true_and, ↓reduceIte]
        congr 1
        rw [← eQ.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [X_mat, Y_mat]
      · intro k' _ hk'; simp [M_out, eP.symm_apply_apply, eR.symm_apply_apply, hk']
      · intro habs; exact absurd (Finset.mem_univ k) habs
    · intro pd _ hpd
      refine Finset.sum_eq_zero fun rd _ => ?_
      have hne : ¬ ((eP.symm pd).1 = i ∧ (eP.symm pd).2 = u) := by
        rintro ⟨h1, h2⟩
        apply hpd
        rw [← eP.apply_symm_apply pd]
        exact congrArg eP (Prod.ext h1 h2)
      dsimp [M_out]
      by_cases h1 : (eP.symm pd).1 = i <;> by_cases h2 : (eP.symm pd).2 = u
      · exact False.elim (hne ⟨h1, h2⟩)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · intro habs; exact absurd (Finset.mem_univ (eP (i, u))) habs
  rw [hout]
  -- Recognize the inner `v : Fin d` sum as `φ (X i q * (Y q k * basis w)) u = φ ((X i q * Y q k) * basis w) u`,
  -- and the outer `w : Fin d` sum as `φ ((∑ q, X i q * Y q k) * 1) u`.
  have hmul_assoc_φ : ∀ (a₁ a₂ : A) (w : Fin d),
      (∑ v : Fin d, φ (a₁ * basis v) u * φ (a₂ * basis w) v) = φ ((a₁ * a₂) * basis w) u := by
    intro a₁ a₂ w
    have hexp : a₁ * (a₂ * basis w) = ∑ v : Fin d, (φ (a₂ * basis w) v) • (a₁ * basis v) := by
      conv_lhs => rw [hdecomp (a₂ * basis w)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => mul_smul_comm _ _ _
    rw [mul_assoc, hexp, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hinner : ∀ w : Fin d,
      (∑ q : Fin Q, ∑ v : Fin d, φ (X i q * basis v) u * φ (Y q k * basis w) v) =
        φ ((∑ q : Fin Q, X i q * Y q k) * basis w) u := by
    intro w
    simp_rw [hmul_assoc_φ _ _ w]
    rw [Finset.sum_mul, map_sum]
    simp [Finset.sum_apply]
  simp_rw [hinner]
  have h1_exp : (∑ q : Fin Q, X i q * Y q k) =
      ∑ w : Fin d, (φ 1 w) • ((∑ q : Fin Q, X i q * Y q k) * basis w) := by
    conv_lhs => rw [← mul_one (∑ q : Fin Q, X i q * Y q k), hdecomp 1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => mul_smul_comm _ _ _
  conv_rhs => rw [h1_exp, map_sum]
  simp [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

private lemma eval_list_sum_X {K V : Type*} [CommRing K] (φ : V → K) :
    ∀ vs : List V,
      MvPolynomial.eval φ ((vs.map (MvPolynomial.X (R := K))).sum) = (vs.map φ).sum
  | [] => by simp
  | v :: tl => by simp [eval_list_sum_X φ tl]

/-- **Strict Depth-`2` Counterexample Breaking `powerRank ≤ 2 * mulCountDag` over `𝔽₂` (`⟨1, 7, 1⟩`)**:
For the inner-product tensor `⟨1, 7, 1⟩` over `𝔽₂ = ZMod 2` at wire multiplicative depth `2`
(`2 ^ 2 = 4 > 2 = |𝔽₂|`), an explicit division-free `MultiCircuit` computing
`(1 + D₀)(1 + D₁)(1 + D₂) + (1 + S_X)(1 + S_Y)` uses only `3` multiplication gates while agreeing
with `formalMatMulPoly (ZMod 2) 1 7 1` on **every** `≤ 1`-hot axis assignment `axisAssign ab cd s t`,
strictly violating Strassen's inequality `powerRank ≤ 2 * mulCountDag`
(`2 * 3 = 6 < 7 ≤ powerRank (triMatMulTensor (ZMod 2) 1 7 1) 1`). -/
theorem exists_depthTwo_oneHot_f2_171_rank_gt_twice_mul :
    ∃ C : MultiCircuit (ZMod 2) (MatMulVar 1 7 1) (Fin 1 × Fin 1),
      mulCountDag C.dag = 3 ∧
      (∀ ik : Fin 1 × Fin 1, wireMulDepth C.dag (C.outs ik) ≤ 2) ∧
      (∀ (ab : Fin 1 × Fin 7) (cd : Fin 7 × Fin 1) (s t : ZMod 2) (ik : Fin 1 × Fin 1),
        MvPolynomial.eval (axisAssign ab cd s t) (C.eval ik) =
          MvPolynomial.eval (axisAssign ab cd s t)
            (formalMatMulPoly (ZMod 2) 1 7 1 ik)) ∧
      2 * mulCountDag C.dag < powerRank (triMatMulTensor (ZMod 2) 1 7 1) 1 := by
  let varsBit (b : ℕ) : List (MatMulVar 1 7 1) :=
    (((List.finRange 7).filter fun q => ((q.1 + 1) / 2 ^ b) % 2 == 1).map fun q => .inl (0, q)) ++
    (((List.finRange 7).filter fun q => ((q.1 + 1) / 2 ^ b) % 2 == 1).map fun q => .inr (q, 0))
  let varsX : List (MatMulVar 1 7 1) := (List.finRange 7).map fun q => .inl (0, q)
  let varsY : List (MatMulVar 1 7 1) := (List.finRange 7).map fun q => .inr (q, 0)
  let mkOnePlus : ∀ {m : ℕ} (d : CircuitDag (ZMod 2) (MatMulVar 1 7 1) m)
      (vs : List (MatMulVar 1 7 1)),
      Σ (B : BoundedDag d),
        { out : WireRef (ZMod 2) (MatMulVar 1 7 1) B.size //
          evalWire B.dag out = 1 + (vs.map (MvPolynomial.X (R := ZMod 2))).sum ∧
          wireMulDepth B.dag out ≤ 0 } := by
    intro m d vs
    let ⟨B, ⟨out, hev, hdep⟩⟩ :=
      dagSumList d ((.inr (.inl 1) : WireRef (ZMod 2) (MatMulVar 1 7 1) m) ::
        vs.map fun v => .inl v)
    refine ⟨B, ⟨out, ?_, ?_⟩⟩
    · rw [hev]
      simp [List.map_map, Function.comp_def]
    · refine hdep.trans (foldr_max_le fun x hx => ?_)
      simp only [List.map_cons, List.mem_cons, List.map_map] at hx
      rcases hx with rfl | hx'
      · simp
      · rcases List.mem_map.mp hx' with ⟨v, _, rfl⟩
        simp
  let d₀ : CircuitDag (ZMod 2) (MatMulVar 1 7 1) 0 := .nil
  let ⟨B0, ⟨w0, hw0_ev, hw0_dep⟩⟩ := mkOnePlus d₀ (varsBit 0)
  let ⟨B1, ⟨w1, hw1_ev, hw1_dep⟩⟩ := mkOnePlus B0.dag (varsBit 1)
  let ⟨B2, ⟨w2, hw2_ev, hw2_dep⟩⟩ := mkOnePlus B1.dag (varsBit 2)
  let ⟨BX, ⟨wX, hwX_ev, hwX_dep⟩⟩ := mkOnePlus B2.dag varsX
  let ⟨BY, ⟨wY, hwY_ev, hwY_dep⟩⟩ := mkOnePlus BX.dag varsY
  let u0 := BY.lift (BX.lift (B2.lift (B1.lift w0)))
  let u1 := BY.lift (BX.lift (B2.lift w1))
  let u2 := BY.lift (BX.lift w2)
  let uX := BY.lift wX
  let uY := wY
  let d6 := CircuitDag.snoc BY.dag .mul u0 u1
  let m1 : WireRef (ZMod 2) (MatMulVar 1 7 1) (BY.size + 1) := .inr (.inr (Fin.last BY.size))
  let d7 := CircuitDag.snoc d6 .mul m1 (WireRef.weaken u2)
  let m2 : WireRef (ZMod 2) (MatMulVar 1 7 1) (BY.size + 2) :=
    .inr (.inr (Fin.last (BY.size + 1)))
  let d8 := CircuitDag.snoc d7 .mul
    (WireRef.weaken (WireRef.weaken uX)) (WireRef.weaken (WireRef.weaken uY))
  let m3 : WireRef (ZMod 2) (MatMulVar 1 7 1) (BY.size + 3) :=
    .inr (.inr (Fin.last (BY.size + 2)))
  let d9 := CircuitDag.snoc d8 .add (WireRef.weaken m2) m3
  let wOut : WireRef (ZMod 2) (MatMulVar 1 7 1) (BY.size + 4) :=
    .inr (.inr (Fin.last (BY.size + 3)))
  let C : MultiCircuit (ZMod 2) (MatMulVar 1 7 1) (Fin 1 × Fin 1) :=
    { size := BY.size + 4
      dag := d9
      outs := fun _ => wOut }
  have hmul3 : mulCountDag C.dag = 3 := by
    change mulCountDag BY.dag + 1 + 1 + 1 = 3
    rw [BY.mulCount_eq, BX.mulCount_eq, B2.mulCount_eq, B1.mulCount_eq, B0.mulCount_eq]
    rfl
  refine ⟨C, hmul3, ?_, ?_, ?_⟩
  · intro _
    dsimp [C, wOut, d9, d8, d7, d6, m3, m2, m1, u0, u1, u2, uX, uY]
    simp only [wireMulDepth_last_add, wireMulDepth_weaken, wireMulDepth_last_mul,
      BY.lift_depth, BX.lift_depth, B2.lift_depth, B1.lift_depth]
    omega
  · rintro ⟨a, b⟩ ⟨c, d⟩ s t ⟨i, k⟩
    change MvPolynomial.eval (axisAssign (a, b) (c, d) s t) (evalWire d9 wOut) = _
    have hevOut : evalWire d9 wOut =
        ((evalWire BY.dag u0 * evalWire BY.dag u1) * evalWire BY.dag u2) +
        (evalWire BY.dag uX * evalWire BY.dag uY) := by
      dsimp [wOut, d9, d8, d7, d6, m3, m2, m1]
      simp [evalWire_last, evalWire_weaken, GateOp.applyPoly]
    have hu0 : evalWire BY.dag u0 = 1 + ((varsBit 0).map (MvPolynomial.X (R := ZMod 2))).sum := by
      dsimp [u0]; rw [BY.lift_eval, BX.lift_eval, B2.lift_eval, B1.lift_eval, hw0_ev]
    have hu1 : evalWire BY.dag u1 = 1 + ((varsBit 1).map (MvPolynomial.X (R := ZMod 2))).sum := by
      dsimp [u1]; rw [BY.lift_eval, BX.lift_eval, B2.lift_eval, hw1_ev]
    have hu2 : evalWire BY.dag u2 = 1 + ((varsBit 2).map (MvPolynomial.X (R := ZMod 2))).sum := by
      dsimp [u2]; rw [BY.lift_eval, BX.lift_eval, hw2_ev]
    have huX : evalWire BY.dag uX = 1 + (varsX.map (MvPolynomial.X (R := ZMod 2))).sum := by
      dsimp [uX]; rw [BY.lift_eval, hwX_ev]
    have huY : evalWire BY.dag uY = 1 + (varsY.map (MvPolynomial.X (R := ZMod 2))).sum := hwY_ev
    rw [hevOut, hu0, hu1, hu2, huX, huY]
    unfold formalMatMulPoly
    simp only [map_add, map_mul, map_one, eval_list_sum_X, map_sum, MvPolynomial.eval_X]
    dsimp only [varsBit, varsX, varsY]
    fin_cases a; fin_cases d; fin_cases i; fin_cases k
    revert b c s t
    decide
  · have hsub := triMatMulTensor_powerRank_one_ge_substitution (ZMod 2)
      (P := 1) (Q := 7) (R := 1) (by decide) (by decide) (by decide)
    rw [hmul3]
    omega

end TruthMines.BitLevelMatrixMultiplication
