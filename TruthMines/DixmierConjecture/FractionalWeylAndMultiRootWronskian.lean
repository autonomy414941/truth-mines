import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TruthMines.DixmierConjecture.WeylAlgebraFoundation
import TruthMines.JacobianConjecture.JosephCentralTheorem

/-!
# Fractional Weyl Algebras, Moyal Top-Weight Symbols, Multi-Root Wronskian Residue Partitions, and Nonvanishing-Bracket Obstructions

Develops the quantum differential-operator representation of the fractional Weyl algebra
`A_1^{(l)}(K)` (`FractionalWeyl l K`, `l ≥ 1`), the exact Moyal top-weight symbol bridge to the
scaled Poisson-Laurent algebra `L^{(l)} = K[x^{±1/l}, y]`, fractional homogeneous Joseph
divisibility and starting-`Y` rigidity, the multi-root Wronskian separability and logarithmic-
derivative residue partition theorem (`d ≥ 1`), and the quantum nonvanishing-bracket Diophantine
obstruction (`[Q_1, P_1] = 1` with nonzero top commutator symbol):

1. **Fractional Weyl Algebra `FractionalWeyl l K` and Normal-Ordered Symbol Equivalence**:
   Realizes `A_1^{(l)}(K)` concretely on univariate Laurent polynomials `AddMonoidAlgebra K ℤ`
   (`t = x^{1/l}`) via `fracT` (`t`), `fracTInv` (`t⁻¹`), and `fracD` (`(1/l) t^{1-l} ∂_t`), proves
   `[fracD, fracXFull] = 1` (`fracXFull = fracT ^ l`), embeds `WeylAlgebra 1 K` injectively into
   `FractionalWeyl l K`, and constructs the normal-ordered symbol `K`-linear equivalence
   `fracDiffOpEquiv : LaurentPolyY K ≃ₗ[K] FractionalWeyl l K`.

2. **Exact Moyal Top-Weight Symbol Law, Fractional Joseph Lemma, and Starting-`Y` Rigidity**:
   Establishes second-order Moyal asymptotic normal ordering under scaled weights `(ρ, l * σ)`
   (`0 < ρ + σ`, `1 ≤ l`), proving that `A * B - B * A` has scaled weight at most
   `v(A) + v(B) - l * (ρ + σ)` with top symbol `fracCommSymbol l (ℓ(A)) (ℓ(B))`. Proves the
   fractional homogeneous Joseph divisibility theorem for all `1 ≤ l` and `gcd(ρ, σ) = 1`, together
   with the unconditional starting-`Y` rigidity theorem (`fracCommSymbol l F B = B → minY(F) ≤ 1`)
   eliminating all `y(st(F)) ≥ 2` edge-cut transitions.

3. **Multi-Root Wronskian Residue Partition Law (`d ≥ 1`) & Quantum Nonvanishing-Bracket Criterion**:
   Proves squarefreeness of `hTilde`, prime-factor inclusion `π ∣ gBar → π ∣ hTilde`, the exact
   logarithmic-derivative root-residue formula, the global residue sum `∑ α_j = -1`, the three-root
   double-`(-1)` residue impossibility, and the exact operator-level Diophantine equation
   `k_int * ((m + n) * v - 1) = m * c_num` (or `n * c_num`) forcing `v < c_num` whenever
   `Q_1 * P_1 - P_1 * Q_1 = 1` has nonvanishing `(ρ', l * σ')`-top commutator symbol.
-/

set_option autoImplicit false

namespace TruthMines.DixmierConjecture

open scoped Classical
open TruthMines.JacobianConjecture
open TruthMines.JacobianConjecture.LaurentPolyY

/-! ### 1. Fractional Weyl Algebra `A_1^{(l)}(K)` and Normal-Ordered Symbol Equivalence -/

section FractionalWeylOperatorsAndSymbolEquivalence

/-- Univariate Laurent polynomial space `K[t^{±1}]` (`t = x^{1/l}`), modeled as
`AddMonoidAlgebra K ℤ`. -/
abbrev LaurentVar (K : Type*) [CommRing K] := AddMonoidAlgebra K ℤ

/-- Monomial `c · t^a` in `LaurentVar K`. -/
noncomputable def laurentSingle {K : Type*} [CommRing K] (a : ℤ) (c : K) : LaurentVar K :=
  AddMonoidAlgebra.single a c

/-- Multiplication operator `f ↦ t^a · f` on `LaurentVar K`. -/
noncomputable def fracTMonomOp {K : Type*} [CommRing K] (a : ℤ) :
    Module.End K (LaurentVar K) where
  toFun f := laurentSingle a 1 * f
  map_add' f g := mul_add _ f g
  map_smul' c f := mul_smul_comm c (laurentSingle a 1) f

@[simp]
theorem fracTMonomOp_apply_single {K : Type*} [CommRing K] (a b : ℤ) (c : K) :
    fracTMonomOp a (laurentSingle b c) = laurentSingle (a + b) c := by
  change AddMonoidAlgebra.single a (1 : K) * AddMonoidAlgebra.single b c =
    AddMonoidAlgebra.single (a + b) c
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

@[simp]
theorem fracTMonomOp_zero {K : Type*} [CommRing K] :
    fracTMonomOp (K := K) 0 = 1 := by
  apply LinearMap.ext; intro f
  change laurentSingle 0 (1 : K) * f = f
  have h1 : laurentSingle 0 (1 : K) = 1 := rfl
  rw [h1, one_mul]

theorem fracTMonomOp_add {K : Type*} [CommRing K] (a b : ℤ) :
    fracTMonomOp (K := K) (a + b) = fracTMonomOp a * fracTMonomOp b := by
  apply LinearMap.ext; intro f
  change laurentSingle (a + b) (1 : K) * f = laurentSingle a 1 * (laurentSingle b 1 * f)
  rw [← mul_assoc]
  congr 1
  change laurentSingle (a + b) (1 : K) = fracTMonomOp a (laurentSingle b 1)
  rw [fracTMonomOp_apply_single]

/-- Fractional differential operator `D = ∂_x = (1 / l) t^{1 - l} ∂_t` acting on `LaurentVar K` by
`t^a ↦ (a / l) t^{a - l}`. -/
noncomputable def fracDerivOp {K : Type*} [Field K] (l : ℕ) :
    Module.End K (LaurentVar K) :=
  (Finsupp.lsum K fun a : ℤ =>
    (LinearMap.id : K →ₗ[K] K).smulRight
      (laurentSingle (a - (l : ℤ)) ((a : K) / (l : K)))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp]
theorem fracDerivOp_apply_single {K : Type*} [Field K] (l : ℕ) (a : ℤ) (c : K) :
    fracDerivOp l (laurentSingle a c) =
      laurentSingle (a - (l : ℤ)) (((a : K) / (l : K)) * c) := by
  change (AddMonoidAlgebra.single a c).coeff.sum
    (fun b r => r • laurentSingle (b - (l : ℤ)) ((b : K) / (l : K))) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · unfold laurentSingle
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_comm]
  · simp

/-- Linear extension principle on `LaurentVar K`: two `K`-linear endomorphisms agreeing on all
monomials `laurentSingle b 1` are equal. -/
private theorem laurentVar_end_ext {K : Type*} [CommRing K]
    {S T : Module.End K (LaurentVar K)}
    (h : ∀ b : ℤ, S (laurentSingle b 1) = T (laurentSingle b 1)) :
    S = T := by
  refine AddMonoidAlgebra.lhom_ext' fun b => LinearMap.ext fun c => ?_
  change S (AddMonoidAlgebra.single b c) = T (AddMonoidAlgebra.single b c)
  have hsingle : AddMonoidAlgebra.single b c = c • laurentSingle b (1 : K) := by
    unfold laurentSingle
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, map_smul, h b]

/-- Fractional Heisenberg-Weyl commutator `[D, t^a] = (a / l) t^{a - l}` on `LaurentVar K`. -/
theorem fracDerivOp_comm_fracTMonomOp {K : Type*} [Field K] (l : ℕ) (a : ℤ) :
    fracDerivOp (K := K) l * fracTMonomOp a - fracTMonomOp a * fracDerivOp l =
      ((a : K) / (l : K)) • fracTMonomOp (a - (l : ℤ)) := by
  apply laurentVar_end_ext
  intro b
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    fracTMonomOp_apply_single, fracDerivOp_apply_single, mul_one]
  unfold laurentSingle
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hexp : a + (b - (l : ℤ)) = a + b - (l : ℤ) := by omega
  have hexp' : a - (l : ℤ) + b = a + b - (l : ℤ) := by omega
  rw [hexp, hexp']
  have hsub :
      AddMonoidAlgebra.single (a + b - (l : ℤ)) (((a + b : ℤ) : K) / (l : K)) -
        AddMonoidAlgebra.single (a + b - (l : ℤ)) ((b : K) / (l : K)) =
        AddMonoidAlgebra.single (a + b - (l : ℤ))
          ((((a + b : ℤ) : K) / (l : K)) - ((b : K) / (l : K))) := by
    rw [sub_eq_add_neg, ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_add,
      ← sub_eq_add_neg]
  rw [hsub]
  congr 1
  push_cast
  ring

theorem fracDerivOp_mul_fracTMonomOp {K : Type*} [Field K] (l : ℕ) (a : ℤ) :
    fracDerivOp (K := K) l * fracTMonomOp a =
      fracTMonomOp a * fracDerivOp l + ((a : K) / (l : K)) • fracTMonomOp (a - (l : ℤ)) := by
  rw [← fracDerivOp_comm_fracTMonomOp]
  abel

/-- For `1 ≤ l` in characteristic zero, `[D, X] = [D, t^l] = 1` on `LaurentVar K`. -/
theorem fracDerivOp_comm_fullX {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l) :
    fracDerivOp (K := K) l * fracTMonomOp (l : ℤ) -
      fracTMonomOp (l : ℤ) * fracDerivOp l = 1 := by
  rw [fracDerivOp_comm_fracTMonomOp, sub_self, fracTMonomOp_zero]
  have hl_ne : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (((l : ℤ) : K) / (l : K)) = 1 := by
    rw [Int.cast_natCast, div_self hl_ne]
  rw [hdiv, one_smul]

/-- Underlying `K`-subalgebra of `Module.End K (LaurentVar K)` generated by `t = x^{1/l}`,
`t⁻¹ = x^{-1/l}`, and `D = (1/l) t^{1-l} ∂_t`. -/
noncomputable def FractionalWeylSubalgebra (l : ℕ) (K : Type*) [Field K] :
    Subalgebra K (Module.End K (LaurentVar K)) :=
  Algebra.adjoin K
    ({fracTMonomOp (K := K) 1, fracTMonomOp (K := K) (-1), fracDerivOp (K := K) l} :
      Set (Module.End K (LaurentVar K)))

/-- The **Fractional Weyl Algebra** `A_1^{(l)}(K)` (`l : ℕ`), defined as a semireducible `def`
(`whnf`-safe) over `FractionalWeylSubalgebra l K`. -/
def FractionalWeyl (l : ℕ) (K : Type*) [Field K] : Type _ :=
  FractionalWeylSubalgebra l K

namespace FractionalWeyl

noncomputable instance instRing (l : ℕ) (K : Type*) [Field K] :
    Ring (FractionalWeyl l K) :=
  inferInstanceAs (Ring (FractionalWeylSubalgebra l K))

noncomputable instance instAlgebra (l : ℕ) (K : Type*) [Field K] :
    Algebra K (FractionalWeyl l K) :=
  inferInstanceAs (Algebra K (FractionalWeylSubalgebra l K))

noncomputable instance instModule (l : ℕ) (K : Type*) [Field K] :
    Module K (FractionalWeyl l K) :=
  inferInstanceAs (Module K (FractionalWeylSubalgebra l K))

@[ext]
theorem ext_val {l : ℕ} {K : Type*} [Field K] {A B : FractionalWeyl l K}
    (h : (show FractionalWeylSubalgebra l K from A).1 =
      (show FractionalWeylSubalgebra l K from B).1) : A = B :=
  Subtype.ext h

end FractionalWeyl

/-- Fractional coordinate generator `t = x^{1/l}` in `FractionalWeyl l K`. -/
noncomputable def fracT {K : Type*} [Field K] (l : ℕ) : FractionalWeyl l K :=
  ⟨fracTMonomOp 1, Algebra.subset_adjoin (by simp)⟩

/-- Inverse fractional coordinate generator `t⁻¹ = x^{-1/l}` in `FractionalWeyl l K`. -/
noncomputable def fracTInv {K : Type*} [Field K] (l : ℕ) : FractionalWeyl l K :=
  ⟨fracTMonomOp (-1), Algebra.subset_adjoin (by simp)⟩

/-- Differential generator `D = ∂_x` in `FractionalWeyl l K`. -/
noncomputable def fracD {K : Type*} [Field K] (l : ℕ) : FractionalWeyl l K :=
  ⟨fracDerivOp l, Algebra.subset_adjoin (by simp)⟩

/-- Integer power `t^a` (`a : ℤ`) in `FractionalWeyl l K`. -/
noncomputable def fracTMonom {K : Type*} [Field K] (l : ℕ) (a : ℤ) : FractionalWeyl l K :=
  if 0 ≤ a then fracT l ^ a.toNat else fracTInv l ^ (-a).toNat

theorem fracTMonom_val {K : Type*} [Field K] (l : ℕ) (a : ℤ) :
    (fracTMonom (K := K) l a).1 = fracTMonomOp a := by
  have hpos : ∀ n : ℕ, (fracT (K := K) l ^ n).1 = fracTMonomOp (n : ℤ) := by
    intro n
    induction n with
    | zero =>
      change (1 : Module.End K (LaurentVar K)) = fracTMonomOp 0
      exact fracTMonomOp_zero.symm
    | succ m ih =>
      change (fracT l ^ m).1 * fracTMonomOp 1 = fracTMonomOp ((m + 1 : ℕ) : ℤ)
      rw [ih, ← fracTMonomOp_add]
      push_cast; rfl
  have hneg : ∀ n : ℕ, (fracTInv (K := K) l ^ n).1 = fracTMonomOp (-(n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      change (1 : Module.End K (LaurentVar K)) = fracTMonomOp 0
      exact fracTMonomOp_zero.symm
    | succ m ih =>
      change (fracTInv l ^ m).1 * fracTMonomOp (-1) = fracTMonomOp (-((m + 1 : ℕ) : ℤ))
      rw [ih, ← fracTMonomOp_add]
      have heq : -(m : ℤ) + -1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq]
  unfold fracTMonom
  split_ifs with ha
  · rw [hpos]
    congr 1; omega
  · rw [hneg]
    congr 1; omega

@[simp]
theorem fracTMonom_zero {K : Type*} [Field K] (l : ℕ) :
    fracTMonom (K := K) l 0 = 1 := by
  apply FractionalWeyl.ext_val
  rw [fracTMonom_val, fracTMonomOp_zero]
  rfl

theorem fracTMonom_add {K : Type*} [Field K] (l : ℕ) (a b : ℤ) :
    fracTMonom (K := K) l (a + b) = fracTMonom l a * fracTMonom l b := by
  apply FractionalWeyl.ext_val
  change (fracTMonom l (a + b)).1 = (fracTMonom l a).1 * (fracTMonom l b).1
  rw [fracTMonom_val, fracTMonom_val, fracTMonom_val, fracTMonomOp_add]

/-- Full coordinate `X = t^l` in `FractionalWeyl l K`. -/
noncomputable def fracXFull {K : Type*} [Field K] (l : ℕ) : FractionalWeyl l K :=
  fracTMonom l (l : ℤ)

theorem fracD_mul_fracTMonom {K : Type*} [Field K] (l : ℕ) (a : ℤ) :
    fracD (K := K) l * fracTMonom l a =
      fracTMonom l a * fracD l + ((a : K) / (l : K)) • fracTMonom l (a - (l : ℤ)) := by
  apply FractionalWeyl.ext_val
  change fracDerivOp l * (fracTMonom l a).1 =
    (fracTMonom l a).1 * fracDerivOp l +
      ((a : K) / (l : K)) • (fracTMonom l (a - (l : ℤ))).1
  rw [fracTMonom_val, fracTMonom_val, fracDerivOp_mul_fracTMonomOp]

theorem fracD_comm_fracXFull {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l) :
    fracD (K := K) l * fracXFull l - fracXFull l * fracD l = 1 := by
  apply FractionalWeyl.ext_val
  change fracDerivOp l * (fracTMonom l (l : ℤ)).1 -
    (fracTMonom l (l : ℤ)).1 * fracDerivOp l = 1
  rw [fracTMonom_val, fracDerivOp_comm_fullX hl]

/-- Canonical `K`-algebra embedding `WeylAlgebra 1 K →ₐ[K] FractionalWeyl l K` (`l ≥ 1`) sending
`weylX 0 ↦ X = t^l` and `weylD 0 ↦ D`. -/
noncomputable def weylToFractional {K : Type*} [Field K] [CharZero K] (l : ℕ) (hl : 1 ≤ l) :
    WeylAlgebra 1 K →ₐ[K] FractionalWeyl l K :=
  weylAlgebraLift
    (fun _ => fracXFull l)
    (fun _ => fracD l)
    (fun i j => by fin_cases i; fin_cases j; rfl)
    (fun i j => by fin_cases i; fin_cases j; rfl)
    (fun i => by fin_cases i; exact fracD_comm_fracXFull hl)
    (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)

@[simp]
theorem weylToFractional_weylX {K : Type*} [Field K] [CharZero K] (l : ℕ) (hl : 1 ≤ l) :
    weylToFractional (K := K) l hl (weylX 0) = fracXFull l :=
  weylAlgebraLift_weylX _ _ _ _ _ _ 0

@[simp]
theorem weylToFractional_weylD {K : Type*} [Field K] [CharZero K] (l : ℕ) (hl : 1 ≤ l) :
    weylToFractional (K := K) l hl (weylD 0) = fracD l :=
  weylAlgebraLift_weylD _ _ _ _ _ _ 0

/-- Injectivity of `weylToFractional : WeylAlgebra 1 K →ₐ[K] FractionalWeyl l K`, deduced from
two-sided simplicity of `WeylAlgebra 1 K`. -/
theorem weylToFractional_injective {K : Type*} [Field K] [CharZero K] (l : ℕ) (hl : 1 ≤ l) :
    Function.Injective (weylToFractional (K := K) l hl) := by
  let φ : WeylAlgebra 1 K →+* FractionalWeyl l K := (weylToFractional l hl).toRingHom
  have hker := weylAlgebra_ideal_eq_bot_or_top (RingHom.ker φ)
  rcases hker with hbot | htop
  · exact (RingHom.injective_iff_ker_eq_bot φ).mpr hbot
  · exfalso
    have hone : (1 : WeylAlgebra 1 K) ∈ RingHom.ker φ := by rw [htop]; trivial
    rw [RingHom.mem_ker, map_one] at hone
    have hone_val : (1 : Module.End K (LaurentVar K)) (laurentSingle 0 (1 : K)) =
        (0 : Module.End K (LaurentVar K)) (laurentSingle 0 (1 : K)) :=
      congrArg (fun T : FractionalWeyl l K => T.1 (laurentSingle 0 (1 : K))) hone
    have hcoeff := congrArg (fun f : LaurentVar K => f.coeff 0) hone_val
    simp [laurentSingle] at hcoeff

/-- Any `K`-subalgebra of `FractionalWeyl l K` containing `fracT`, `fracTInv`, and `fracD` is `⊤`. -/
theorem fractionalWeyl_subalgebra_eq_top {K : Type*} [Field K] (l : ℕ)
    (T : Subalgebra K (FractionalWeyl l K))
    (hT : fracT l ∈ T) (hTInv : fracTInv l ∈ T) (hD : fracD l ∈ T) :
    T = ⊤ := by
  rw [eq_top_iff]
  intro a _
  let S : Subalgebra K (Module.End K (LaurentVar K)) :=
    Algebra.adjoin K
      ({fracTMonomOp (K := K) 1, fracTMonomOp (K := K) (-1), fracDerivOp (K := K) l} :
        Set (Module.End K (LaurentVar K)))
  let Tsub : Subalgebra K S := T
  have hle : S ≤ Tsub.map S.val := by
    dsimp [S]
    rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨fracT l, hT, rfl⟩
    · exact ⟨fracTInv l, hTInv, rfl⟩
    · exact ⟨fracD l, hD, rfl⟩
  rcases hle (show S from a).2 with ⟨t, ht, hteq⟩
  have hta : (t : FractionalWeyl l K) = a := Subtype.ext hteq
  exact hta ▸ ht

/-- Normal-ordered differential-operator evaluation `LaurentPolyY K →ₗ[K] FractionalWeyl l K`,
sending `monom a b c ↦ c • (t^a * D^b)`. -/
noncomputable def fracDiffOpEval {K : Type*} [Field K] (l : ℕ) :
    LaurentPolyY K →ₗ[K] FractionalWeyl l K :=
  (Finsupp.lsum K fun p : ℤ × ℕ =>
    (LinearMap.id : K →ₗ[K] K).smulRight (fracTMonom l p.1 * fracD l ^ p.2)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp]
theorem fracDiffOpEval_monom {K : Type*} [Field K] (l : ℕ) (a : ℤ) (b : ℕ) (c : K) :
    fracDiffOpEval l (monom a b c) = c • (fracTMonom l a * fracD l ^ b) := by
  change (AddMonoidAlgebra.single (a, b) c).coeff.sum
    (fun p r => r • (fracTMonom (K := K) l p.1 * fracD l ^ p.2)) = _
  rw [AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_smul K (fracTMonom (K := K) l a * fracD l ^ b))]

private theorem fracTMonom_mul_mem_range {K : Type*} [Field K] (l : ℕ) (k : ℤ)
    {v : FractionalWeyl l K} (hv : v ∈ LinearMap.range (fracDiffOpEval (K := K) l)) :
    fracTMonom l k * v ∈ LinearMap.range (fracDiffOpEval (K := K) l) := by
  rcases hv with ⟨P, rfl⟩
  induction P using LaurentPolyY.induction_linear with
  | h0 =>
    rw [map_zero, mul_zero]
    exact Submodule.zero_mem _
  | hadd P Q hP hQ =>
    rw [map_add, mul_add]
    exact Submodule.add_mem _ hP hQ
  | hmonom a b c =>
    refine ⟨monom (k + a) b c, ?_⟩
    rw [fracDiffOpEval_monom, fracDiffOpEval_monom, mul_smul_comm, ← mul_assoc,
      ← fracTMonom_add]

private theorem fracD_mul_mem_range {K : Type*} [Field K] (l : ℕ)
    {v : FractionalWeyl l K} (hv : v ∈ LinearMap.range (fracDiffOpEval (K := K) l)) :
    fracD l * v ∈ LinearMap.range (fracDiffOpEval (K := K) l) := by
  rcases hv with ⟨P, rfl⟩
  induction P using LaurentPolyY.induction_linear with
  | h0 =>
    rw [map_zero, mul_zero]
    exact Submodule.zero_mem _
  | hadd P Q hP hQ =>
    rw [map_add, mul_add]
    exact Submodule.add_mem _ hP hQ
  | hmonom a b c =>
    refine ⟨monom a (b + 1) c + monom (a - (l : ℤ)) b (c * ((a : K) / (l : K))), ?_⟩
    rw [map_add, fracDiffOpEval_monom, fracDiffOpEval_monom, fracDiffOpEval_monom,
      mul_smul_comm, ← mul_assoc, fracD_mul_fracTMonom, add_mul, mul_assoc, ← pow_succ',
      smul_mul_assoc, smul_add, smul_smul]

/-- Surjectivity of `fracDiffOpEval l : LaurentPolyY K →ₗ[K] FractionalWeyl l K`. -/
theorem fracDiffOpEval_surjective {K : Type*} [Field K] (l : ℕ) :
    Function.Surjective (fracDiffOpEval (K := K) l) := by
  let V := LinearMap.range (fracDiffOpEval (K := K) l)
  let T : Subalgebra K (FractionalWeyl l K) :=
    { carrier := {a | ∀ v ∈ V, a * v ∈ V}
      mul_mem' := fun {a b} ha hb v hv => by
        rw [mul_assoc]; exact ha (b * v) (hb v hv)
      one_mem' := fun v hv => by simpa using hv
      add_mem' := fun {a b} ha hb v hv => by
        rw [add_mul]; exact V.add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ => by
        rw [zero_mul]; exact V.zero_mem
      algebraMap_mem' := fun r v hv => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact V.smul_mem r hv }
  have hT_mem : fracT l ∈ T := by
    intro v hv
    have heq : fracT (K := K) l = fracTMonom l 1 := by
      unfold fracTMonom; simp
    rw [heq]
    exact fracTMonom_mul_mem_range l 1 hv
  have hTInv_mem : fracTInv l ∈ T := by
    intro v hv
    have heq : fracTInv (K := K) l = fracTMonom l (-1) := by
      unfold fracTMonom; simp
    rw [heq]
    exact fracTMonom_mul_mem_range l (-1) hv
  have hD_mem : fracD l ∈ T := fun _ hv => fracD_mul_mem_range l hv
  have htop : T = ⊤ := fractionalWeyl_subalgebra_eq_top l T hT_mem hTInv_mem hD_mem
  intro a
  have hone : (1 : FractionalWeyl l K) ∈ V :=
    ⟨monom 0 0 1, by rw [fracDiffOpEval_monom, fracTMonom_zero, pow_zero, one_mul, one_smul]⟩
  have haT : a ∈ T := by rw [htop]; trivial
  have haV : a ∈ V := by simpa using haT 1 hone
  exact LinearMap.mem_range.mp haV

/-- Falling integer product `m * (m - 1) * ⋯ * (m - (b - 1))` as a natural number when `b ≤ m`,
or `0` when `m < b` (`∏_{j = 0}^{b - 1} (m - j)` in `K`). -/
private def fallingIntProd : ℕ → ℤ → ℤ
  | 0, _ => 1
  | b + 1, m => (m - (b : ℤ)) * fallingIntProd b m

private theorem fallingIntProd_pos_of_le : ∀ (b : ℕ) {m : ℤ}, (b : ℤ) ≤ m →
    0 < fallingIntProd b m
  | 0, _, _ => by unfold fallingIntProd; exact Int.zero_lt_one
  | b + 1, m, h => by
    unfold fallingIntProd
    exact mul_pos (by omega) (fallingIntProd_pos_of_le b (by omega))

private theorem fallingIntProd_self_pos (b : ℕ) : 0 < fallingIntProd b (b : ℤ) :=
  fallingIntProd_pos_of_le b le_rfl

private theorem fallingIntProd_eq_zero_of_lt : ∀ (b m : ℕ), m < b → fallingIntProd b (m : ℤ) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | b + 1, m, h => by
    unfold fallingIntProd
    by_cases hmb : m = b
    · subst hmb; simp
    · have hlt : m < b := by omega
      rw [fallingIntProd_eq_zero_of_lt b m hlt, mul_zero]

private theorem fracDPow_act_multiple {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l)
    (b : ℕ) (m : ℤ) :
    ((fracD (K := K) l ^ b).1) (laurentSingle (m * (l : ℤ)) 1) =
      laurentSingle ((m - (b : ℤ)) * (l : ℤ)) ((fallingIntProd b m : ℤ) : K) := by
  have hl_ne : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction b with
  | zero =>
    change laurentSingle (m * (l : ℤ)) 1 = laurentSingle ((m - 0) * (l : ℤ)) ((1 : ℤ) : K)
    simp
  | succ k ih =>
    have hpow : (fracD (K := K) l ^ (k + 1)).1 = fracDerivOp l * (fracD l ^ k).1 := by
      rw [pow_succ']
      rfl
    rw [hpow, Module.End.mul_apply, ih, fracDerivOp_apply_single]
    have hexp : (m - (k : ℤ)) * (l : ℤ) - (l : ℤ) = (m - ((k + 1 : ℕ) : ℤ)) * (l : ℤ) := by
      push_cast; ring
    have hcoeff :
        ((((m - (k : ℤ)) * (l : ℤ) : ℤ) : K) / (l : K)) * ((fallingIntProd k m : ℤ) : K) =
          ((fallingIntProd (k + 1) m : ℤ) : K) := by
      change ((((m - (k : ℤ)) * (l : ℤ) : ℤ) : K) / (l : K)) * ((fallingIntProd k m : ℤ) : K) =
        (((m - (k : ℤ)) * fallingIntProd k m : ℤ) : K)
      push_cast
      rw [mul_div_cancel_right₀ _ hl_ne]
    rw [hexp, hcoeff]

/-- Injectivity of `fracDiffOpEval l : LaurentPolyY K →ₗ[K] FractionalWeyl l K` for `1 ≤ l` over
any characteristic-zero field `K`. -/
theorem fracDiffOpEval_injective {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l) :
    Function.Injective (fracDiffOpEval (K := K) l) := by
  intro P₁ P₂ hPQ
  rw [← sub_eq_zero]
  let P : LaurentPolyY K := P₁ - P₂
  have hP : fracDiffOpEval l P = 0 := by
    dsimp [P]; rw [map_sub, hPQ, sub_self]
  change P = 0
  by_contra hP_ne
  have hsupp_ne : P.coeff.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hP_ne
    rw [LaurentPolyY.eq_sum_support P, hempty, Finset.sum_empty]
  obtain ⟨pMin, hpMin, hmin_b⟩ := Finset.exists_min_image P.coeff.support Prod.snd hsupp_ne
  let bMin : ℕ := pMin.2
  have hact_zero :
      ((fracDiffOpEval l P).1) (laurentSingle ((bMin : ℤ) * (l : ℤ)) 1) = 0 := by
    rw [hP]; rfl
  have hexpand :
      ((fracDiffOpEval l P).1) (laurentSingle ((bMin : ℤ) * (l : ℤ)) 1) =
        ∑ p ∈ P.coeff.support,
          P.coeff p • laurentSingle (p.1 + ((bMin : ℤ) - (p.2 : ℤ)) * (l : ℤ))
            ((fallingIntProd p.2 (bMin : ℤ) : ℤ) : K) := by
    conv_lhs => rw [LaurentPolyY.eq_sum_support P]
    rw [map_sum]
    have hsub_sum :
        ∀ s : Finset (ℤ × ℕ),
          ((∑ p ∈ s, fracDiffOpEval l (monom p.1 p.2 (P.coeff p))).1)
              (laurentSingle ((bMin : ℤ) * (l : ℤ)) 1) =
            ∑ p ∈ s,
              P.coeff p • laurentSingle (p.1 + ((bMin : ℤ) - (p.2 : ℤ)) * (l : ℤ))
                ((fallingIntProd p.2 (bMin : ℤ) : ℤ) : K) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert q t hqt ih =>
        rw [Finset.sum_insert hqt, Finset.sum_insert hqt]
        change ((fracDiffOpEval l (monom q.1 q.2 (P.coeff q))).1 +
            (∑ p ∈ t, fracDiffOpEval l (monom p.1 p.2 (P.coeff p))).1)
            (laurentSingle ((bMin : ℤ) * (l : ℤ)) 1) = _
        rw [LinearMap.add_apply, ih]
        congr 1
        rw [fracDiffOpEval_monom]
        change ((P.coeff q • ((fracTMonom (K := K) l q.1).1 * (fracD (K := K) l ^ q.2).1) :
            Module.End K (LaurentVar K)))
            (laurentSingle ((bMin : ℤ) * (l : ℤ)) 1) = _
        rw [LinearMap.smul_apply, Module.End.mul_apply, fracDPow_act_multiple hl,
          fracTMonom_val, fracTMonomOp_apply_single]
    exact hsub_sum P.coeff.support
  rw [hexpand] at hact_zero
  have hcoeff := congrArg (fun f : LaurentVar K => f.coeff pMin.1) hact_zero
  have hcoeff_sum :
      ∀ s : Finset (ℤ × ℕ),
        (∑ p ∈ s,
          P.coeff p • laurentSingle (p.1 + ((bMin : ℤ) - (p.2 : ℤ)) * (l : ℤ))
            ((fallingIntProd p.2 (bMin : ℤ) : ℤ) : K)).coeff pMin.1 =
        ∑ p ∈ s,
          (P.coeff p • laurentSingle (p.1 + ((bMin : ℤ) - (p.2 : ℤ)) * (l : ℤ))
            ((fallingIntProd p.2 (bMin : ℤ) : ℤ) : K)).coeff pMin.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert q t hqt ih =>
      rw [Finset.sum_insert hqt, Finset.sum_insert hqt, ← ih]
      rfl
  rw [hcoeff_sum P.coeff.support] at hcoeff
  change (∑ p ∈ P.coeff.support,
    (P.coeff p • laurentSingle (p.1 + ((bMin : ℤ) - (p.2 : ℤ)) * (l : ℤ))
      ((fallingIntProd p.2 (bMin : ℤ) : ℤ) : K)).coeff pMin.1) = 0 at hcoeff
  rw [Finset.sum_eq_single pMin] at hcoeff
  · have hself : pMin.1 + ((bMin : ℤ) - (pMin.2 : ℤ)) * (l : ℤ) = pMin.1 := by
      dsimp [bMin]; ring
    rw [hself] at hcoeff
    change (P.coeff pMin • AddMonoidAlgebra.single pMin.1
      ((fallingIntProd bMin (bMin : ℤ) : ℤ) : K)).coeff pMin.1 = 0 at hcoeff
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hcoeff
    have hfall_ne : ((fallingIntProd bMin (bMin : ℤ) : ℤ) : K) ≠ 0 := by
      have hpos := fallingIntProd_self_pos bMin
      exact Int.cast_ne_zero.mpr (by omega)
    exact (Finsupp.mem_support_iff.mp hpMin) ((mul_eq_zero.mp hcoeff).resolve_right hfall_ne)
  · intro p hp hp_ne
    have hge : bMin ≤ p.2 := hmin_b p hp
    by_cases hpeq : p.2 = bMin
    · have hp1_ne : p.1 + ((bMin : ℤ) - (p.2 : ℤ)) * (l : ℤ) ≠ pMin.1 := by
        rw [hpeq, sub_self, zero_mul, add_zero]
        intro h1
        exact hp_ne (Prod.ext h1 hpeq)
      unfold laurentSingle
      rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (Ne.symm hp1_ne)]
    · have hlt : bMin < p.2 := by omega
      have hzero_fall : fallingIntProd p.2 (bMin : ℤ) = 0 :=
        fallingIntProd_eq_zero_of_lt p.2 bMin hlt
      rw [hzero_fall, Int.cast_zero]
      unfold laurentSingle
      rw [AddMonoidAlgebra.single_zero, smul_zero]
      rfl
  · intro hn; exact absurd hpMin hn

/-- Normal-ordered symbol `K`-linear equivalence `LaurentPolyY K ≃ₗ[K] FractionalWeyl l K`. -/
noncomputable def fracDiffOpEquiv {K : Type*} [Field K] [CharZero K] (l : ℕ) (hl : 1 ≤ l) :
    LaurentPolyY K ≃ₗ[K] FractionalWeyl l K :=
  LinearEquiv.ofBijective (fracDiffOpEval l)
    ⟨fracDiffOpEval_injective hl, fracDiffOpEval_surjective l⟩

/-- Inverse symbol map `FractionalWeyl l K →ₗ[K] LaurentPolyY K` (`Ψ^{(l)}` in Guccione–Guccione–
Valqui `arXiv:1111.6100`, §1). -/
noncomputable def fracSymbol {K : Type*} [Field K] [CharZero K] (l : ℕ) (hl : 1 ≤ l) :
    FractionalWeyl l K →ₗ[K] LaurentPolyY K :=
  (fracDiffOpEquiv l hl).symm.toLinearMap

@[simp]
theorem fracSymbol_fracDiffOpEval {K : Type*} [Field K] [CharZero K] (l : ℕ) (hl : 1 ≤ l)
    (P : LaurentPolyY K) :
    fracSymbol l hl (fracDiffOpEval l P) = P :=
  (fracDiffOpEquiv l hl).symm_apply_apply P

@[simp]
theorem fracDiffOpEval_fracSymbol {K : Type*} [Field K] [CharZero K] (l : ℕ) (hl : 1 ≤ l)
    (A : FractionalWeyl l K) :
    fracDiffOpEval l (fracSymbol l hl A) = A :=
  (fracDiffOpEquiv l hl).apply_symm_apply A

@[simp]
theorem fracSymbol_one {K : Type*} [Field K] [CharZero K] (l : ℕ) (hl : 1 ≤ l) :
    fracSymbol (K := K) l hl 1 = monom 0 0 1 := by
  have h1 : fracDiffOpEval (K := K) l (monom 0 0 1) = 1 := by
    rw [fracDiffOpEval_monom, fracTMonom_zero, pow_zero, one_mul, one_smul]
  rw [← h1, fracSymbol_fracDiffOpEval]

end FractionalWeylOperatorsAndSymbolEquivalence

/-! ### 2. Exact Moyal Top-Weight Symbol Law, Fractional Joseph Lemma, and Starting-`Y` Rigidity -/

section QuantumMoyalTopSymbolAndFractionalJoseph

/-- Scaled top commutator symbol `-(1 / l) t^{1 - l} {f, g}_{t, y}` on `LaurentPolyY K`
governing `[A, B] = A * B - B * A` in `FractionalWeyl l K`. -/
noncomputable def fracCommSymbol {K : Type*} [Field K] (l : ℕ)
    (f g : LaurentPolyY K) : LaurentPolyY K :=
  (-(l : K)⁻¹) • (monom (1 - (l : ℤ)) 0 1 * laurentBracket f g)

@[simp]
theorem fracCommSymbol_zero_left {K : Type*} [Field K] (l : ℕ) (g : LaurentPolyY K) :
    fracCommSymbol l 0 g = 0 := by
  unfold fracCommSymbol
  rw [laurentBracket_zero_left, mul_zero, smul_zero]

@[simp]
theorem fracCommSymbol_zero_right {K : Type*} [Field K] (l : ℕ) (f : LaurentPolyY K) :
    fracCommSymbol l f 0 = 0 := by
  unfold fracCommSymbol
  rw [laurentBracket_zero_right, mul_zero, smul_zero]

theorem fracCommSymbol_add_left {K : Type*} [Field K] (l : ℕ)
    (f₁ f₂ g : LaurentPolyY K) :
    fracCommSymbol l (f₁ + f₂) g = fracCommSymbol l f₁ g + fracCommSymbol l f₂ g := by
  unfold fracCommSymbol
  rw [laurentBracket_add_left, mul_add, smul_add]

theorem fracCommSymbol_add_right {K : Type*} [Field K] (l : ℕ)
    (f g₁ g₂ : LaurentPolyY K) :
    fracCommSymbol l f (g₁ + g₂) = fracCommSymbol l f g₁ + fracCommSymbol l f g₂ := by
  unfold fracCommSymbol
  rw [laurentBracket_add_right, mul_add, smul_add]

theorem fracCommSymbol_skew {K : Type*} [Field K] (l : ℕ)
    (f g : LaurentPolyY K) :
    fracCommSymbol l f g = -fracCommSymbol l g f := by
  unfold fracCommSymbol
  rw [laurentBracket_skew f g, mul_neg, smul_neg]

theorem fracCommSymbol_eq_zero_iff {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l)
    (f g : LaurentPolyY K) :
    fracCommSymbol l f g = 0 ↔ laurentBracket f g = 0 := by
  constructor
  · intro h
    unfold fracCommSymbol at h
    have hl_ne : -((l : K)⁻¹) ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    have hmul : monom (1 - (l : ℤ)) 0 (1 : K) * laurentBracket f g = 0 :=
      (smul_eq_zero.mp h).resolve_left hl_ne
    have hinv : monom ((l : ℤ) - 1) 0 (1 : K) * monom (1 - (l : ℤ)) 0 1 = 1 := by
      rw [monom_mul_monom, one_eq_monom]
      have hexp : (l : ℤ) - 1 + (1 - (l : ℤ)) = 0 := by omega
      rw [hexp, mul_one]
    calc
      laurentBracket f g
        = 1 * laurentBracket f g := (one_mul _).symm
      _ = (monom ((l : ℤ) - 1) 0 1 * monom (1 - (l : ℤ)) 0 1) * laurentBracket f g := by
          rw [hinv]
      _ = monom ((l : ℤ) - 1) 0 1 * (monom (1 - (l : ℤ)) 0 1 * laurentBracket f g) :=
          mul_assoc _ _ _
      _ = 0 := by rw [hmul, mul_zero]
  · intro h
    unfold fracCommSymbol
    rw [h, mul_zero, smul_zero]

theorem isWeightedHomog_fracCommSymbol {K : Type*} [Field K] (l : ℕ)
    {ρ σ d₁ d₂ : ℤ} {f g : LaurentPolyY K}
    (hf : IsWeightedHomog ρ ((l : ℤ) * σ) d₁ f)
    (hg : IsWeightedHomog ρ ((l : ℤ) * σ) d₂ g) :
    IsWeightedHomog ρ ((l : ℤ) * σ) (d₁ + d₂ - (l : ℤ) * (ρ + σ))
      (fracCommSymbol l f g) := by
  have hbr : IsWeightedHomog ρ ((l : ℤ) * σ) (d₁ + d₂ - (ρ + (l : ℤ) * σ))
      (laurentBracket f g) :=
    isWeightedHomog_laurentBracket hf hg
  have hmon : IsWeightedHomog ρ ((l : ℤ) * σ) (ρ * (1 - (l : ℤ)))
      (monom (1 - (l : ℤ)) 0 (1 : K)) := by
    intro p hp
    have hpc := Finsupp.mem_support_iff.mp hp
    rw [coeff_monom] at hpc
    have heq : (1 - (l : ℤ), (0 : ℕ)) = p := by
      by_contra hne; simp [hne] at hpc
    rw [← heq]
    unfold weight; dsimp; ring
  have hprod := isWeightedHomog_mul hmon hbr
  have hexp : ρ * (1 - (l : ℤ)) + (d₁ + d₂ - (ρ + (l : ℤ) * σ)) =
      d₁ + d₂ - (l : ℤ) * (ρ + σ) := by ring
  rw [hexp] at hprod
  unfold fracCommSymbol
  rw [← C_mul_eq_smul]
  exact isWeightedHomog_C_mul _ hprod

/-- Second-order Moyal normal-ordering asymptotic formula for `D^b * (t^a * D^e)` in
`FractionalWeyl l K`: the leading term is `t^a D^{b + e}`, the first quantum subleading term is
`((b * a) / l) t^{a - l} D^{b + e - 1}`, and every term in the remainder `R` has `(ρ, l * σ)`-weight
at most `weight(a, b + e) - 2 * l * (ρ + σ)` whenever `0 < ρ + σ` and `1 ≤ l`. -/
private theorem moyal_dpow_mul_monom {K : Type*} [Field K] {l : ℕ} (hl : 1 ≤ l)
    {ρ σ : ℤ} (hsum : 0 < ρ + σ) (b : ℕ) :
    ∀ (a : ℤ) (e : ℕ),
      ∃ R : LaurentPolyY K,
        fracD (K := K) l ^ b * (fracTMonom l a * fracD l ^ e) =
          fracDiffOpEval l
            (monom a (b + e) 1 +
              (if b = 0 then 0
               else monom (a - (l : ℤ)) (b + e - 1) (((b : K) * (a : K)) / (l : K))) +
              R) ∧
        ∀ r ∈ R.coeff.support,
          weight ρ ((l : ℤ) * σ) r ≤
            weight ρ ((l : ℤ) * σ) (a, b + e) - 2 * (l : ℤ) * (ρ + σ) := by
  have hl_pos : (0 : ℤ) < (l : ℤ) := by omega
  have hdrop_pos : 0 < (l : ℤ) * (ρ + σ) := mul_pos hl_pos hsum
  induction b with
  | zero =>
    intro a e
    refine ⟨0, ?_, by simp⟩
    simp [fracDiffOpEval_monom]
  | succ k ih =>
    intro a e
    obtain ⟨R₁, hR₁, hwR₁⟩ := ih a (e + 1)
    obtain ⟨R₂, hR₂, hwR₂⟩ := ih (a - (l : ℤ)) e
    let sub₂ : LaurentPolyY K :=
      if k = 0 then 0
      else monom (a - (l : ℤ) - (l : ℤ)) (k + e - 1)
        (((k : K) * ((a - (l : ℤ) : ℤ) : K)) / (l : K))
    let R : LaurentPolyY K := R₁ + ((a : K) / (l : K)) • (sub₂ + R₂)
    refine ⟨R, ?_, ?_⟩
    · have hstep :
          fracD (K := K) l ^ (k + 1) * (fracTMonom l a * fracD l ^ e) =
            fracD l ^ k * (fracTMonom l a * fracD l ^ (e + 1)) +
              ((a : K) / (l : K)) •
                (fracD l ^ k * (fracTMonom l (a - (l : ℤ)) * fracD l ^ e)) := by
        calc
          fracD (K := K) l ^ (k + 1) * (fracTMonom l a * fracD l ^ e)
            = fracD l ^ k * ((fracD l * fracTMonom l a) * fracD l ^ e) := by
              rw [pow_succ]; simp only [mul_assoc]
          _ = fracD l ^ k * (fracTMonom l a * fracD l ^ (e + 1)) +
                ((a : K) / (l : K)) •
                  (fracD l ^ k * (fracTMonom l (a - (l : ℤ)) * fracD l ^ e)) := by
              rw [fracD_mul_fracTMonom, add_mul, mul_assoc (fracTMonom l a), ← pow_succ',
                smul_mul_assoc, mul_add, mul_smul_comm]
      rw [hstep, hR₁, hR₂, ← map_smul, ← map_add]
      congr 1
      dsimp [R, sub₂]
      have hke : k + (e + 1) = k + 1 + e := by omega
      have hke_sub : k + 1 + e - 1 = k + e := by omega
      rw [hke, hke_sub]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, zero_add]
        rw [smul_add, smul_add, smul_zero, smul_monom, mul_one, Nat.cast_one, one_mul]
        abel
      · simp only [hk0, ↓reduceIte]
        rw [smul_add, smul_add, smul_add, smul_monom, mul_one]
        have hcoeff :
            ((k : K) * (a : K)) / (l : K) + (a : K) / (l : K) =
              (((k + 1 : ℕ) : K) * (a : K)) / (l : K) := by
          push_cast; ring
        have hcomb :
            monom (a - (l : ℤ)) (k + e) (((k : K) * (a : K)) / (l : K)) +
              monom (a - (l : ℤ)) (k + e) ((a : K) / (l : K)) =
            monom (a - (l : ℤ)) (k + e) ((((k + 1 : ℕ) : K) * (a : K)) / (l : K)) := by
          rw [← monom_add, hcoeff]
        rw [← hcomb]
        abel
    · intro r hr
      have hsupp : r ∈ R₁.coeff.support ∨
          r ∈ (((a : K) / (l : K)) • (sub₂ + R₂)).coeff.support := by
        have hrc : (R₁ + ((a : K) / (l : K)) • (sub₂ + R₂)).coeff r ≠ 0 :=
          Finsupp.mem_support_iff.mp hr
        change R₁.coeff r + (((a : K) / (l : K)) • (sub₂ + R₂)).coeff r ≠ 0 at hrc
        by_cases h1 : R₁.coeff r = 0
        · right; exact Finsupp.mem_support_iff.mpr fun h2 => hrc (by rw [h1, h2, add_zero])
        · left; exact Finsupp.mem_support_iff.mpr h1
      rcases hsupp with hr₁ | hr₂
      · have hw := hwR₁ r hr₁
        have heq : weight ρ ((l : ℤ) * σ) (a, k + (e + 1)) =
            weight ρ ((l : ℤ) * σ) (a, k + 1 + e) := by
          congr 2; omega
        linarith
      · have hrc := Finsupp.mem_support_iff.mp hr₂
        change ((a : K) / (l : K)) * (sub₂.coeff r + R₂.coeff r) ≠ 0 at hrc
        have hsum_ne : sub₂.coeff r + R₂.coeff r ≠ 0 :=
          fun h0 => hrc (by rw [h0, mul_zero])
        by_cases hs : sub₂.coeff r ≠ 0
        · dsimp [sub₂] at hs
          split_ifs at hs with hk0
          · simp at hs
          · rw [coeff_monom] at hs
            have heq : (a - (l : ℤ) - (l : ℤ), k + e - 1) = r := by
              by_contra hne; simp [hne] at hs
            rw [← heq]
            unfold weight
            dsimp
            have hk_pos : 1 ≤ k := by omega
            have hcast : ((k + e - 1 : ℕ) : ℤ) = (k : ℤ) + (e : ℤ) - 1 := by omega
            rw [hcast]
            have hring :
                ρ * (a - (l : ℤ) - (l : ℤ)) + (l : ℤ) * σ * ((k : ℤ) + (e : ℤ) - 1) =
                  ρ * a + (l : ℤ) * σ * ((k : ℤ) + 1 + (e : ℤ)) - 2 * (l : ℤ) * (ρ + σ) := by
              ring
            linarith
        · push Not at hs
          rw [hs, zero_add] at hsum_ne
          have hw := hwR₂ r (Finsupp.mem_support_iff.mpr hsum_ne)
          unfold weight at hw ⊢
          dsimp at hw ⊢
          have hring :
              ρ * (a - (l : ℤ)) + (l : ℤ) * σ * ((k : ℤ) + (e : ℤ)) =
                ρ * a + (l : ℤ) * σ * ((k : ℤ) + 1 + (e : ℤ)) - (l : ℤ) * (ρ + σ) := by
            ring
          linarith

/-- Full monomial Moyal product decomposition in `LaurentPolyY K` via `fracSymbol`. -/
private theorem moyal_monom_second_order {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l)
    {ρ σ : ℤ} (hsum : 0 < ρ + σ) (a₁ : ℤ) (b₁ : ℕ) (c₁ : K) (a₂ : ℤ) (b₂ : ℕ) (c₂ : K) :
    ∃ R : LaurentPolyY K,
      fracSymbol l hl (fracDiffOpEval l (monom a₁ b₁ c₁) * fracDiffOpEval l (monom a₂ b₂ c₂)) =
        monom (a₁ + a₂) (b₁ + b₂) (c₁ * c₂) +
          (if b₁ = 0 then 0
           else monom (a₁ + a₂ - (l : ℤ)) (b₁ + b₂ - 1)
             (c₁ * c₂ * (((b₁ : K) * (a₂ : K)) / (l : K)))) +
          R ∧
      ∀ r ∈ R.coeff.support,
        weight ρ ((l : ℤ) * σ) r ≤
          weight ρ ((l : ℤ) * σ) (a₁, b₁) + weight ρ ((l : ℤ) * σ) (a₂, b₂) -
            2 * (l : ℤ) * (ρ + σ) := by
  obtain ⟨R₀, hR₀, hwR₀⟩ := moyal_dpow_mul_monom (K := K) hl hsum b₁ a₂ b₂
  let R : LaurentPolyY K := (c₁ * c₂) • (monom a₁ 0 1 * R₀)
  refine ⟨R, ?_, ?_⟩
  · have hprod :
        fracDiffOpEval l (monom a₁ b₁ c₁) * fracDiffOpEval l (monom a₂ b₂ c₂) =
          (c₁ * c₂) • (fracTMonom l a₁ * (fracD l ^ b₁ * (fracTMonom l a₂ * fracD l ^ b₂))) := by
      rw [fracDiffOpEval_monom, fracDiffOpEval_monom, smul_mul_assoc, mul_smul_comm, smul_smul]
      simp only [mul_assoc]
    have hmul_eval : ∀ P : LaurentPolyY K,
        fracTMonom l a₁ * fracDiffOpEval l P = fracDiffOpEval l (monom a₁ 0 1 * P) := by
      intro P
      induction P using LaurentPolyY.induction_linear with
      | h0 => simp
      | hadd U V hU hV => rw [map_add, mul_add, mul_add, map_add, hU, hV]
      | hmonom i j c =>
        rw [monom_mul_monom, zero_add, one_mul, fracDiffOpEval_monom, fracDiffOpEval_monom,
          mul_smul_comm, ← mul_assoc, ← fracTMonom_add]
    rw [hprod, hR₀, hmul_eval, ← map_smul, fracSymbol_fracDiffOpEval]
    dsimp [R]
    rw [mul_add, mul_add, smul_add, smul_add, monom_mul_monom, zero_add, one_mul, smul_monom,
      mul_one]
    congr 2
    by_cases hb0 : b₁ = 0
    · simp [hb0]
    · simp only [hb0, ↓reduceIte, monom_mul_monom, zero_add, one_mul, smul_monom]
      have ha : a₁ + (a₂ - (l : ℤ)) = a₁ + a₂ - (l : ℤ) := by omega
      rw [ha]
  · intro r hr
    have hrc : (c₁ * c₂) * (monom a₁ 0 (1 : K) * R₀).coeff r ≠ 0 :=
      Finsupp.mem_support_iff.mp hr
    have hrmul : r ∈ (monom a₁ 0 (1 : K) * R₀).coeff.support :=
      Finsupp.mem_support_iff.mpr fun h0 => hrc (by rw [h0, mul_zero])
    obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hrmul
    have hpc := Finsupp.mem_support_iff.mp hp
    rw [coeff_monom] at hpc
    have hp_eq : (a₁, (0 : ℕ)) = p := by
      by_contra hne; simp [hne] at hpc
    rw [← hp_eq, weight_add]
    have hwq := hwR₀ q hq
    unfold weight at hwq ⊢
    dsimp at hwq ⊢
    linarith

/-- Every exponent in `fracSymbol l hl (A * B)` has `(ρ, l * σ)`-weight at most
`vWeight(A) + vWeight(B)`, and the top homogeneous part at `vWeight(A) + vWeight(B)` equals
`leadForm(A) * leadForm(B)`. -/
theorem fracSymbol_mul_top {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l)
    {ρ σ : ℤ} (hsum : 0 < ρ + σ) (A B : FractionalWeyl l K) :
    (∀ r ∈ (fracSymbol l hl (A * B)).coeff.support,
      weight ρ ((l : ℤ) * σ) r ≤
        vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl A) +
          vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl B)) ∧
    homogPart ρ ((l : ℤ) * σ)
        (vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl A) +
          vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl B))
        (fracSymbol l hl (A * B)) =
      leadForm ρ ((l : ℤ) * σ) (fracSymbol l hl A) *
        leadForm ρ ((l : ℤ) * σ) (fracSymbol l hl B) := by
  let PA := fracSymbol l hl A
  let PB := fracSymbol l hl B
  have hdrop_pos : 0 < (l : ℤ) * (ρ + σ) := mul_pos (by omega) hsum
  -- Prove for arbitrary `PA PB : LaurentPolyY K` that `fracSymbol (eval PA * eval PB) - PA * PB`
  -- has all weights strictly below `vWeight PA + vWeight PB` (when `PA ≠ 0` and `PB ≠ 0`, or is `0`).
  have hdiff_lt :
      ∀ r ∈ (fracSymbol l hl (fracDiffOpEval l PA * fracDiffOpEval l PB) - PA * PB).coeff.support,
        weight ρ ((l : ℤ) * σ) r ≤
          vWeight ρ ((l : ℤ) * σ) PA + vWeight ρ ((l : ℤ) * σ) PB - (l : ℤ) * (ρ + σ) := by
    intro r hr
    have hexpA := LaurentPolyY.eq_sum_support PA
    have hexpB := LaurentPolyY.eq_sum_support PB
    have hsum_diff :
        fracSymbol l hl (fracDiffOpEval l PA * fracDiffOpEval l PB) - PA * PB =
          ∑ p ∈ PA.coeff.support, ∑ q ∈ PB.coeff.support,
            (fracSymbol l hl
              (fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) *
                fracDiffOpEval l (monom q.1 q.2 (PB.coeff q))) -
              monom p.1 p.2 (PA.coeff p) * monom q.1 q.2 (PB.coeff q)) := by
      have h1 :
          fracSymbol l hl (fracDiffOpEval l PA * fracDiffOpEval l PB) =
            ∑ p ∈ PA.coeff.support, ∑ q ∈ PB.coeff.support,
              fracSymbol l hl
                (fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) *
                  fracDiffOpEval l (monom q.1 q.2 (PB.coeff q))) := by
        conv_lhs => rw [hexpA, hexpB, map_sum, map_sum]
        rw [Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, map_sum]
      have h2 :
          PA * PB =
            ∑ p ∈ PA.coeff.support, ∑ q ∈ PB.coeff.support,
              monom p.1 p.2 (PA.coeff p) * monom q.1 q.2 (PB.coeff q) := by
        conv_lhs => rw [hexpA, hexpB]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => (Finset.sum_sub_distrib _ _).symm
    have hrc := Finsupp.mem_support_iff.mp hr
    rw [hsum_diff, coeff_sum] at hrc
    obtain ⟨p, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrc
    rw [coeff_sum] at hp_ne
    obtain ⟨q, hq, hpq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp_ne
    obtain ⟨R, hR, hwR⟩ :=
      moyal_monom_second_order (K := K) hl hsum p.1 p.2 (PA.coeff p) q.1 q.2 (PB.coeff q)
    rw [hR, monom_mul_monom] at hpq_ne
    have hsub_eq :
        monom (p.1 + q.1) (p.2 + q.2) (PA.coeff p * PB.coeff q) +
          (if p.2 = 0 then 0
           else monom (p.1 + q.1 - (l : ℤ)) (p.2 + q.2 - 1)
             (PA.coeff p * PB.coeff q * (((p.2 : K) * (q.1 : K)) / (l : K)))) + R -
          monom (p.1 + q.1) (p.2 + q.2) (PA.coeff p * PB.coeff q) =
        (if p.2 = 0 then 0
         else monom (p.1 + q.1 - (l : ℤ)) (p.2 + q.2 - 1)
           (PA.coeff p * PB.coeff q * (((p.2 : K) * (q.1 : K)) / (l : K)))) + R := by abel
    rw [hsub_eq, coeff_add] at hpq_ne
    have hwp : weight ρ ((l : ℤ) * σ) p ≤ vWeight ρ ((l : ℤ) * σ) PA := weight_le_vWeight hp
    have hwq : weight ρ ((l : ℤ) * σ) q ≤ vWeight ρ ((l : ℤ) * σ) PB := weight_le_vWeight hq
    by_cases hR_ne : R.coeff r ≠ 0
    · have hwr := hwR r (Finsupp.mem_support_iff.mpr hR_ne)
      linarith
    · push Not at hR_ne
      rw [hR_ne, add_zero] at hpq_ne
      split_ifs at hpq_ne with hp20
      · simp at hpq_ne
      · rw [coeff_monom] at hpq_ne
        have heq : (p.1 + q.1 - (l : ℤ), p.2 + q.2 - 1) = r := by
          by_contra hne; simp [hne] at hpq_ne
        rw [← heq]
        unfold weight at hwp hwq ⊢
        dsimp at hwp hwq ⊢
        have hcast : ((p.2 + q.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) + (q.2 : ℤ) - 1 := by omega
        rw [hcast]
        have hring :
            ρ * (p.1 + q.1 - (l : ℤ)) + (l : ℤ) * σ * ((p.2 : ℤ) + (q.2 : ℤ) - 1) =
              (ρ * p.1 + (l : ℤ) * σ * (p.2 : ℤ)) + (ρ * q.1 + (l : ℤ) * σ * (q.2 : ℤ)) -
                (l : ℤ) * (ρ + σ) := by ring
        linarith
  have hAB_eq : fracDiffOpEval l PA * fracDiffOpEval l PB = A * B := by
    dsimp [PA, PB]; rw [fracDiffOpEval_fracSymbol, fracDiffOpEval_fracSymbol]
  rw [hAB_eq] at hdiff_lt
  let D := fracSymbol l hl (A * B) - PA * PB
  have hdecomp : fracSymbol l hl (A * B) = PA * PB + D := by dsimp [D]; abel
  refine ⟨?_, ?_⟩
  · intro r hr
    have hrc := Finsupp.mem_support_iff.mp hr
    rw [hdecomp, coeff_add] at hrc
    by_cases h1 : (PA * PB).coeff r ≠ 0
    · exact weight_mem_support_mul_le (Finsupp.mem_support_iff.mpr h1)
    · push Not at h1
      rw [h1, zero_add] at hrc
      have hw := hdiff_lt r (Finsupp.mem_support_iff.mpr hrc)
      linarith
  · rw [hdecomp, homogPart_add, homogPart_mul_top]
    have hD0 : homogPart ρ ((l : ℤ) * σ)
        (vWeight ρ ((l : ℤ) * σ) PA + vWeight ρ ((l : ℤ) * σ) PB) D = 0 := by
      refine homogPart_eq_zero_of_lt fun r hr => ?_
      have hw := hdiff_lt r hr
      linarith
    rw [hD0, add_zero]

/-- **Exact Moyal Top-Weight Commutator Symbol Theorem (`fracSymbol_comm_top`)**:
for any `1 ≤ l`, `(ρ, σ)` with `0 < ρ + σ`, and `A, B : FractionalWeyl l K`, every exponent in
`fracSymbol l hl (A * B - B * A)` has `(ρ, l * σ)`-weight at most
`vWeight(A) + vWeight(B) - l * (ρ + σ)`, and its homogeneous part at that top commutator weight is
`fracCommSymbol l (leadForm(A)) (leadForm(B))`. -/
theorem fracSymbol_comm_top {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l)
    {ρ σ : ℤ} (hsum : 0 < ρ + σ) (A B : FractionalWeyl l K) :
    (∀ r ∈ (fracSymbol l hl (A * B - B * A)).coeff.support,
      weight ρ ((l : ℤ) * σ) r ≤
        vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl A) +
          vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl B) -
          (l : ℤ) * (ρ + σ)) ∧
    homogPart ρ ((l : ℤ) * σ)
        (vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl A) +
          vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl B) -
          (l : ℤ) * (ρ + σ))
        (fracSymbol l hl (A * B - B * A)) =
      fracCommSymbol l
        (leadForm ρ ((l : ℤ) * σ) (fracSymbol l hl A))
        (leadForm ρ ((l : ℤ) * σ) (fracSymbol l hl B)) := by
  let PA := fracSymbol l hl A
  let PB := fracSymbol l hl B
  have hdrop_pos : 0 < (l : ℤ) * (ρ + σ) := mul_pos (by omega) hsum
  -- Compare `fracSymbol (A * B - B * A)` against `fracCommSymbol l PA PB`: their difference has
  -- every term of `(ρ, l * σ)`-weight `≤ vWeight PA + vWeight PB - 2 * l * (ρ + σ)`.
  have hrem_le :
      ∀ r ∈ (fracSymbol l hl (A * B - B * A) - fracCommSymbol l PA PB).coeff.support,
        weight ρ ((l : ℤ) * σ) r ≤
          vWeight ρ ((l : ℤ) * σ) PA + vWeight ρ ((l : ℤ) * σ) PB -
            2 * (l : ℤ) * (ρ + σ) := by
    intro r hr
    have hAB_eval : A = fracDiffOpEval l PA := (fracDiffOpEval_fracSymbol l hl A).symm
    have hBA_eval : B = fracDiffOpEval l PB := (fracDiffOpEval_fracSymbol l hl B).symm
    have hexpA := LaurentPolyY.eq_sum_support PA
    have hexpB := LaurentPolyY.eq_sum_support PB
    have hbilin :
        fracSymbol l hl (A * B - B * A) - fracCommSymbol l PA PB =
          ∑ p ∈ PA.coeff.support, ∑ q ∈ PB.coeff.support,
            (fracSymbol l hl
              (fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) *
                fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) -
               fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) *
                fracDiffOpEval l (monom p.1 p.2 (PA.coeff p))) -
              fracCommSymbol l (monom p.1 p.2 (PA.coeff p)) (monom q.1 q.2 (PB.coeff q))) := by
      have hcomm_sum :
          fracCommSymbol l PA PB =
            ∑ p ∈ PA.coeff.support, ∑ q ∈ PB.coeff.support,
              fracCommSymbol l (monom p.1 p.2 (PA.coeff p)) (monom q.1 q.2 (PB.coeff q)) := by
        conv_lhs => rw [hexpA, hexpB]
        unfold fracCommSymbol
        rw [laurentBracket_sum_left, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [laurentBracket_sum_right, Finset.mul_sum, Finset.smul_sum]
      have hop_sum :
          fracSymbol l hl (A * B - B * A) =
            ∑ p ∈ PA.coeff.support, ∑ q ∈ PB.coeff.support,
              fracSymbol l hl
                (fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) *
                  fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) -
                 fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) *
                  fracDiffOpEval l (monom p.1 p.2 (PA.coeff p))) := by
        have h1 :
            A * B =
              ∑ p ∈ PA.coeff.support, ∑ q ∈ PB.coeff.support,
                fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) *
                  fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) := by
          rw [hAB_eval, hBA_eval]
          conv_lhs => rw [hexpA, hexpB, map_sum, map_sum]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
        have h2 :
            B * A =
              ∑ p ∈ PA.coeff.support, ∑ q ∈ PB.coeff.support,
                fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) *
                  fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) := by
          rw [hAB_eval, hBA_eval]
          conv_lhs => rw [hexpB, hexpA, map_sum, map_sum]
          rw [Finset.sum_mul]
          calc
            (∑ q ∈ PB.coeff.support,
                fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) *
                  ∑ p ∈ PA.coeff.support, fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)))
              = ∑ q ∈ PB.coeff.support, ∑ p ∈ PA.coeff.support,
                  fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) *
                    fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) :=
                Finset.sum_congr rfl fun q _ => Finset.mul_sum _ _ _
            _ = ∑ p ∈ PA.coeff.support, ∑ q ∈ PB.coeff.support,
                  fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) *
                    fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) :=
                Finset.sum_comm
        rw [h1, h2, ← Finset.sum_sub_distrib, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_sub_distrib, map_sum]
      rw [hop_sum, hcomm_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => (Finset.sum_sub_distrib _ _).symm
    have hrc := Finsupp.mem_support_iff.mp hr
    rw [hbilin, coeff_sum] at hrc
    obtain ⟨p, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrc
    rw [coeff_sum] at hp_ne
    obtain ⟨q, hq, hpq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp_ne
    obtain ⟨R₁, hR₁, hwR₁⟩ :=
      moyal_monom_second_order (K := K) hl hsum p.1 p.2 (PA.coeff p) q.1 q.2 (PB.coeff q)
    obtain ⟨R₂, hR₂, hwR₂⟩ :=
      moyal_monom_second_order (K := K) hl hsum q.1 q.2 (PB.coeff q) p.1 p.2 (PA.coeff p)
    have hmon_comm :
        (if p.2 = 0 then (0 : LaurentPolyY K)
         else monom (p.1 + q.1 - (l : ℤ)) (p.2 + q.2 - 1)
           (PA.coeff p * PB.coeff q * (((p.2 : K) * (q.1 : K)) / (l : K)))) -
        (if q.2 = 0 then 0
         else monom (q.1 + p.1 - (l : ℤ)) (q.2 + p.2 - 1)
           (PB.coeff q * PA.coeff p * (((q.2 : K) * (p.1 : K)) / (l : K)))) =
        fracCommSymbol l (monom p.1 p.2 (PA.coeff p)) (monom q.1 q.2 (PB.coeff q)) := by
      unfold fracCommSymbol
      rw [laurentBracket_monom]
      have ha_comm : q.1 + p.1 - (l : ℤ) = p.1 + q.1 - (l : ℤ) := by omega
      have hb_comm : q.2 + p.2 - 1 = p.2 + q.2 - 1 := by omega
      have hexp_br : 1 - (l : ℤ) + (p.1 + q.1 - 1) = p.1 + q.1 - (l : ℤ) := by omega
      by_cases hp0 : p.2 = 0 <;> by_cases hq0 : q.2 = 0
      · simp [hp0, hq0]
      · simp only [hp0, hq0, and_false, ↓reduceIte, monom_mul_monom, zero_add, add_zero, one_mul,
          smul_monom, ha_comm, hexp_br, zero_sub]
        apply ext_coeff; intro i j
        rw [coeff_neg, coeff_monom, coeff_monom]
        split_ifs
        · push_cast; ring
        · ring
      · simp only [hp0, hq0, false_and, ↓reduceIte, monom_mul_monom, zero_add, one_mul,
          smul_monom, hexp_br, sub_zero]
        congr 1; push_cast; ring
      · simp only [hp0, hq0, false_and, ↓reduceIte, monom_mul_monom, zero_add, one_mul,
          smul_monom, ha_comm, hb_comm, hexp_br]
        apply ext_coeff; intro i j
        rw [coeff_sub, coeff_monom, coeff_monom, coeff_monom]
        split_ifs
        · push_cast; ring
        · ring
    have hdiff_pq :
        fracSymbol l hl
          (fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) *
            fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) -
           fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) *
            fracDiffOpEval l (monom p.1 p.2 (PA.coeff p))) -
          fracCommSymbol l (monom p.1 p.2 (PA.coeff p)) (monom q.1 q.2 (PB.coeff q)) =
        R₁ - R₂ := by
      rw [map_sub, hR₁, hR₂]
      have hm_eq :
          monom (q.1 + p.1) (q.2 + p.2) (PB.coeff q * PA.coeff p) =
            monom (p.1 + q.1) (p.2 + q.2) (PA.coeff p * PB.coeff q) := by
        rw [add_comm q.1 p.1, add_comm q.2 p.2, mul_comm (PB.coeff q)]
      rw [hm_eq, ← hmon_comm]
      abel
    rw [hdiff_pq, coeff_sub] at hpq_ne
    have hwp : weight ρ ((l : ℤ) * σ) p ≤ vWeight ρ ((l : ℤ) * σ) PA := weight_le_vWeight hp
    have hwq : weight ρ ((l : ℤ) * σ) q ≤ vWeight ρ ((l : ℤ) * σ) PB := weight_le_vWeight hq
    by_cases h1 : R₁.coeff r ≠ 0
    · have hw := hwR₁ r (Finsupp.mem_support_iff.mpr h1)
      linarith
    · push Not at h1
      rw [h1, zero_sub, neg_ne_zero] at hpq_ne
      have hw := hwR₂ r (Finsupp.mem_support_iff.mpr hpq_ne)
      linarith
  -- Deduce both the support weight bound and the `homogPart` identity!
  have hcomm_wt :
      ∀ r ∈ (fracCommSymbol l PA PB).coeff.support,
        weight ρ ((l : ℤ) * σ) r ≤
          vWeight ρ ((l : ℤ) * σ) PA + vWeight ρ ((l : ℤ) * σ) PB - (l : ℤ) * (ρ + σ) := by
    intro r hr
    have hrc := Finsupp.mem_support_iff.mp hr
    unfold fracCommSymbol at hrc
    rw [coeff_smul] at hrc
    have hmul : r ∈ (monom (1 - (l : ℤ)) 0 (1 : K) * laurentBracket PA PB).coeff.support :=
      Finsupp.mem_support_iff.mpr fun h0 => hrc (by rw [h0, mul_zero])
    obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hmul
    have hpc := Finsupp.mem_support_iff.mp hp
    rw [coeff_monom] at hpc
    have hp_eq : (1 - (l : ℤ), (0 : ℕ)) = p := by
      by_contra hne; simp [hne] at hpc
    rw [← hp_eq, weight_add]
    have hwq := weight_mem_support_laurentBracket_le (ρ := ρ) (σ := (l : ℤ) * σ) hq
    unfold weight at hwq ⊢; dsimp at hwq ⊢
    have hring : ρ * (1 - (l : ℤ)) + (l : ℤ) * (ρ + σ) = ρ + (l : ℤ) * σ := by ring
    linarith
  have hcomm_top :
      homogPart ρ ((l : ℤ) * σ)
        (vWeight ρ ((l : ℤ) * σ) PA + vWeight ρ ((l : ℤ) * σ) PB - (l : ℤ) * (ρ + σ))
        (fracCommSymbol l PA PB) =
      fracCommSymbol l (leadForm ρ ((l : ℤ) * σ) PA) (leadForm ρ ((l : ℤ) * σ) PB) := by
    let PA₁ := leadForm ρ ((l : ℤ) * σ) PA
    let PA₂ := PA - PA₁
    let PB₁ := leadForm ρ ((l : ℤ) * σ) PB
    let PB₂ := PB - PB₁
    have hPA : PA = PA₁ + PA₂ := by dsimp [PA₁, PA₂]; abel
    have hPB : PB = PB₁ + PB₂ := by dsimp [PB₁, PB₂]; abel
    have hsplit :
        fracCommSymbol l PA PB =
          fracCommSymbol l PA₁ PB₁ +
            (fracCommSymbol l PA₁ PB₂ + fracCommSymbol l PA₂ PB) := by
      conv_lhs => rw [hPA, hPB]
      rw [fracCommSymbol_add_left, fracCommSymbol_add_right, ← hPB, add_assoc]
    rw [hsplit, homogPart_add, homogPart_add]
    have hmain :
        homogPart ρ ((l : ℤ) * σ)
          (vWeight ρ ((l : ℤ) * σ) PA + vWeight ρ ((l : ℤ) * σ) PB - (l : ℤ) * (ρ + σ))
          (fracCommSymbol l PA₁ PB₁) = fracCommSymbol l PA₁ PB₁ :=
      homogPart_eq_self_of_isWeightedHomog
        (isWeightedHomog_fracCommSymbol l
          (leadForm_isWeightedHomog ρ ((l : ℤ) * σ) PA)
          (leadForm_isWeightedHomog ρ ((l : ℤ) * σ) PB))
    have hsub₁ :
        homogPart ρ ((l : ℤ) * σ)
          (vWeight ρ ((l : ℤ) * σ) PA + vWeight ρ ((l : ℤ) * σ) PB - (l : ℤ) * (ρ + σ))
          (fracCommSymbol l PA₁ PB₂) = 0 := by
      refine homogPart_eq_zero_of_lt fun r hr => ?_
      have hrc := Finsupp.mem_support_iff.mp hr
      unfold fracCommSymbol at hrc
      rw [coeff_smul] at hrc
      have hmul : r ∈ (monom (1 - (l : ℤ)) 0 (1 : K) * laurentBracket PA₁ PB₂).coeff.support :=
        Finsupp.mem_support_iff.mpr fun h0 => hrc (by rw [h0, mul_zero])
      obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hmul
      have hpc := Finsupp.mem_support_iff.mp hp
      rw [coeff_monom] at hpc
      have hp_eq : (1 - (l : ℤ), (0 : ℕ)) = p := by by_contra hne; simp [hne] at hpc
      rw [← hp_eq, weight_add]
      obtain ⟨u, hu, v, hv, _, rfl, -⟩ := exists_pair_of_mem_support_laurentBracket hq
      have hwu := leadForm_isWeightedHomog ρ ((l : ℤ) * σ) PA u hu
      have hwv : weight ρ ((l : ℤ) * σ) v < vWeight ρ ((l : ℤ) * σ) PB :=
        weight_sub_leadForm_lt hv
      unfold weight at hwu hwv ⊢
      have hcast : ((u.2 + v.2 - 1 : ℕ) : ℤ) = (u.2 : ℤ) + (v.2 : ℤ) - 1 := by omega
      dsimp; rw [hcast]
      have hring :
          ρ * (1 - (l : ℤ)) + (l : ℤ) * σ * 0 +
            (ρ * (u.1 + v.1 - 1) + (l : ℤ) * σ * ((u.2 : ℤ) + (v.2 : ℤ) - 1)) =
          (ρ * u.1 + (l : ℤ) * σ * (u.2 : ℤ)) + (ρ * v.1 + (l : ℤ) * σ * (v.2 : ℤ)) -
            (l : ℤ) * (ρ + σ) := by ring
      linarith
    have hsub₂ :
        homogPart ρ ((l : ℤ) * σ)
          (vWeight ρ ((l : ℤ) * σ) PA + vWeight ρ ((l : ℤ) * σ) PB - (l : ℤ) * (ρ + σ))
          (fracCommSymbol l PA₂ PB) = 0 := by
      refine homogPart_eq_zero_of_lt fun r hr => ?_
      have hrc := Finsupp.mem_support_iff.mp hr
      unfold fracCommSymbol at hrc
      rw [coeff_smul] at hrc
      have hmul : r ∈ (monom (1 - (l : ℤ)) 0 (1 : K) * laurentBracket PA₂ PB).coeff.support :=
        Finsupp.mem_support_iff.mpr fun h0 => hrc (by rw [h0, mul_zero])
      obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hmul
      have hpc := Finsupp.mem_support_iff.mp hp
      rw [coeff_monom] at hpc
      have hp_eq : (1 - (l : ℤ), (0 : ℕ)) = p := by by_contra hne; simp [hne] at hpc
      rw [← hp_eq, weight_add]
      obtain ⟨u, hu, v, hv, _, rfl, -⟩ := exists_pair_of_mem_support_laurentBracket hq
      have hwu : weight ρ ((l : ℤ) * σ) u < vWeight ρ ((l : ℤ) * σ) PA :=
        weight_sub_leadForm_lt hu
      have hwv : weight ρ ((l : ℤ) * σ) v ≤ vWeight ρ ((l : ℤ) * σ) PB :=
        weight_le_vWeight hv
      unfold weight at hwu hwv ⊢
      have hcast : ((u.2 + v.2 - 1 : ℕ) : ℤ) = (u.2 : ℤ) + (v.2 : ℤ) - 1 := by omega
      dsimp; rw [hcast]
      have hring :
          ρ * (1 - (l : ℤ)) + (l : ℤ) * σ * 0 +
            (ρ * (u.1 + v.1 - 1) + (l : ℤ) * σ * ((u.2 : ℤ) + (v.2 : ℤ) - 1)) =
          (ρ * u.1 + (l : ℤ) * σ * (u.2 : ℤ)) + (ρ * v.1 + (l : ℤ) * σ * (v.2 : ℤ)) -
            (l : ℤ) * (ρ + σ) := by ring
      linarith
    rw [hmain, hsub₁, hsub₂, add_zero, add_zero]
  let D := fracSymbol l hl (A * B - B * A) - fracCommSymbol l PA PB
  have hdecomp : fracSymbol l hl (A * B - B * A) = fracCommSymbol l PA PB + D := by
    dsimp [D]; abel
  refine ⟨?_, ?_⟩
  · intro r hr
    have hrc := Finsupp.mem_support_iff.mp hr
    rw [hdecomp, coeff_add] at hrc
    by_cases h1 : (fracCommSymbol l PA PB).coeff r ≠ 0
    · exact hcomm_wt r (Finsupp.mem_support_iff.mpr h1)
    · push Not at h1
      rw [h1, zero_add] at hrc
      have hw := hrem_le r (Finsupp.mem_support_iff.mpr hrc)
      linarith
  · rw [hdecomp, homogPart_add, hcomm_top]
    have hD0 : homogPart ρ ((l : ℤ) * σ)
        (vWeight ρ ((l : ℤ) * σ) PA + vWeight ρ ((l : ℤ) * σ) PB - (l : ℤ) * (ρ + σ)) D = 0 := by
      refine homogPart_eq_zero_of_lt fun r hr => ?_
      have hw := hrem_le r hr
      linarith
    rw [hD0, add_zero]

/-- **Unconditional Starting-`Y` Rigidity (`fracCommSymbol_self_startY_le_one`)**:
in `LaurentPolyY K`, whenever `fracCommSymbol l F B = B` (or `fracCommSymbol l B F = B`) for a
nonzero `B`, `F` must contain at least one monomial with `y`-exponent `≤ 1`. Consequently, when `F`
is `(ρ, l * σ)`-homogeneous with `0 < ρ`, its face starting point `st_{ρ, l * σ}(F)` has
`y`-coordinate `0` or `1` (never `≥ 2`). -/
theorem fracCommSymbol_self_startY_le_one {K : Type*} [Field K] {l : ℕ}
    {F B : LaurentPolyY K} (hB : B ≠ 0)
    (hself : fracCommSymbol l F B = B) :
    ∃ p ∈ F.coeff.support, p.2 ≤ 1 := by
  have hsupp_ne : B.coeff.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hB
    rw [LaurentPolyY.eq_sum_support B, hempty, Finset.sum_empty]
  obtain ⟨qMin, hqMin, hmin_b⟩ := Finset.exists_min_image B.coeff.support Prod.snd hsupp_ne
  have hmem_comm : qMin ∈ (fracCommSymbol l F B).coeff.support := by
    rwa [hself]
  have hrc := Finsupp.mem_support_iff.mp hmem_comm
  unfold fracCommSymbol at hrc
  rw [coeff_smul] at hrc
  have hmul : qMin ∈ (monom (1 - (l : ℤ)) 0 (1 : K) * laurentBracket F B).coeff.support :=
    Finsupp.mem_support_iff.mpr fun h0 => hrc (by rw [h0, mul_zero])
  obtain ⟨m, hm, r, hr, hsum_eq, -⟩ := exists_add_of_mem_support_mul hmul
  have hmc := Finsupp.mem_support_iff.mp hm
  rw [coeff_monom] at hmc
  have hm_eq : (1 - (l : ℤ), (0 : ℕ)) = m := by by_contra hne; simp [hne] at hmc
  obtain ⟨p, hp, q, hq, hj, hr_eq, -⟩ := exists_pair_of_mem_support_laurentBracket hr
  have hqMin_y : qMin.2 = p.2 + q.2 - 1 := by
    have h2 := congrArg Prod.snd hsum_eq
    rw [← hm_eq, ← hr_eq] at h2
    simpa using h2.symm
  have hq_ge : qMin.2 ≤ q.2 := hmin_b q hq
  refine ⟨p, hp, ?_⟩
  omega

/-- **Fractional Homogeneous Joseph Divisibility Theorem (`fractional_homogeneous_joseph_lemma`)**:
for any `1 ≤ l`, `(ρ, σ)` with `0 < ρ` and `0 < ρ + σ`, `0 < dB`, and nonzero
`(ρ, l * σ)`-homogeneous `A, B : LaurentPolyY K` of weights `dA, dB` satisfying
`fracCommSymbol l A B ≠ 0` and `fracCommSymbol l (fracCommSymbol l A B) B = 0`, there exists a
nonzero `(ρ, l * σ)`-homogeneous `F : LaurentPolyY K` of weight `l * (ρ + σ)` such that
`fracCommSymbol l A B * F = A * B`, `fracCommSymbol l F B = B`, and `∃ p ∈ F.coeff.support, p.2 ≤ 1`. -/
theorem fractional_homogeneous_joseph_lemma {K : Type*} [Field K] [CharZero K]
    {l : ℕ} (hl : 1 ≤ l) {ρ σ dA dB : ℤ}
    (hρ : 0 < ρ) (hsum : 0 < ρ + σ) (hdB : 0 < dB)
    {A B : LaurentPolyY K} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hA : IsWeightedHomog ρ ((l : ℤ) * σ) dA A)
    (hB : IsWeightedHomog ρ ((l : ℤ) * σ) dB B)
    (hC0 : fracCommSymbol l A B ≠ 0)
    (hCB : fracCommSymbol l (fracCommSymbol l A B) B = 0) :
    ∃ F : LaurentPolyY K,
      F ≠ 0 ∧
      IsWeightedHomog ρ ((l : ℤ) * σ) ((l : ℤ) * (ρ + σ)) F ∧
      fracCommSymbol l A B * F = A * B ∧
      fracCommSymbol l F B = B ∧
      ∃ p ∈ F.coeff.support, p.2 ≤ 1 := by
  let σL : ℤ := (l : ℤ) * σ
  let δ : ℤ := (l : ℤ) * (ρ + σ)
  have hδ : 0 < δ := mul_pos (by omega) hsum
  have hρ_ne : ρ ≠ 0 := by omega
  let D : LaurentPolyY K := fracCommSymbol l A B
  have hD0 : D ≠ 0 := hC0
  have hD_hom : IsWeightedHomog ρ σL (dA + dB - δ) D :=
    isWeightedHomog_fracCommSymbol l hA hB
  have hDB_br : laurentBracket D B = 0 := (fracCommSymbol_eq_zero_iff hl D B).mp hCB
  let a : Polynomial K := dehomX A
  let b : Polynomial K := dehomX B
  let c : Polynomial K := dehomX D
  have ha : a ≠ 0 := fun h0 => hA0
    (dehomX_injective_of_isWeightedHomog hρ_ne hA (isWeightedHomog_zero ρ σL dA)
      (by simpa [a] using h0))
  have hb : b ≠ 0 := fun h0 => hB0
    (dehomX_injective_of_isWeightedHomog hρ_ne hB (isWeightedHomog_zero ρ σL dB)
      (by simpa [b] using h0))
  have hc : c ≠ 0 := fun h0 => hD0
    (dehomX_injective_of_isWeightedHomog hρ_ne hD_hom (isWeightedHomog_zero ρ σL (dA + dB - δ))
      (by simpa [c] using h0))
  have hdehom_comm : ∀ {U V : LaurentPolyY K} {dU dV : ℤ},
      IsWeightedHomog ρ σL dU U → IsWeightedHomog ρ σL dV V →
      Polynomial.C (-((l : K) * (ρ : K))) * dehomX (fracCommSymbol l U V) =
        Polynomial.C (dU : K) * dehomX U * (dehomX V).derivative -
          Polynomial.C (dV : K) * (dehomX U).derivative * dehomX V := by
    intro U V dU dV hU hV
    have hbr := dehomX_laurentBracket_of_isWeightedHomog hU hV
    have hcs : dehomX (fracCommSymbol l U V) =
        Polynomial.C (-(l : K)⁻¹) * dehomX (laurentBracket U V) := by
      unfold fracCommSymbol
      rw [← C_mul_eq_smul, map_mul, map_mul, dehomX_C, dehomX_monom,
        Polynomial.monomial_zero_left, Polynomial.C_1, one_mul]
    rw [hcs, ← mul_assoc, ← Polynomial.C_mul]
    have hl_ne : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmulK : -((l : K) * (ρ : K)) * -(l : K)⁻¹ = (ρ : K) := by
      rw [neg_mul_neg, mul_comm (l : K) (ρ : K), mul_assoc, mul_inv_cancel₀ hl_ne, mul_one]
    rw [hmulK, hbr]
  have hcomm_dehom : Polynomial.C ((dA + dB - δ : ℤ) : K) * c * b.derivative =
      Polynomial.C (dB : K) * c.derivative * b := by
    have h := dehomX_laurentBracket_of_isWeightedHomog hD_hom hB
    rw [hDB_br, map_zero, mul_zero] at h
    exact sub_eq_zero.mp h.symm
  have heuler_dehom : (1 : Polynomial K) *
      (Polynomial.C (dA : K) * a * b.derivative -
        Polynomial.C (dB : K) * a.derivative * b) +
      Polynomial.C ((0 : ℤ) : K) * (a * b) =
      Polynomial.C (-((l : K) * (ρ : K))) * c := by
    have h := hdehom_comm hA hB
    simp only [one_mul, Int.cast_zero, map_zero, zero_mul, add_zero]
    exact h.symm
  have hdvd : c ∣ a * b := dvd_mul_of_euler_wronskian ha hb hc hdB hδ
    (fun π hπ h1 =>
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor π hπ).not_isUnit
        (isUnit_of_dvd_one h1))
    hcomm_dehom heuler_dehom
  rcases hdvd with ⟨q, hq_eq⟩
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq_eq ▸ mul_ne_zero ha hb)
  have hsupp_div : ∀ {H : LaurentPolyY K} {d : ℤ}, IsWeightedHomog ρ σL d H →
      ∀ k ∈ (dehomX H).support, ρ ∣ (d - σL * (k : ℤ)) := by
    intro H d hH k hk
    have hkne : (dehomX H).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
    by_contra hndvd
    apply hkne
    refine coeff_dehomX_eq_zero_of_no_point hH k fun i hwi => ?_
    exfalso; apply hndvd
    refine ⟨i, ?_⟩
    unfold weight at hwi; linarith
  have hAB_hom : IsWeightedHomog ρ σL (dA + dB) (A * B) := isWeightedHomog_mul hA hB
  have hq_div : ∀ j ∈ q.support, ρ ∣ (δ - σL * (j : ℤ)) := by
    by_contra hbad
    push Not at hbad
    let badSet : Finset ℕ := q.support.filter (fun j => ¬ (ρ ∣ (δ - σL * (j : ℤ))))
    have hbad_ne : badSet.Nonempty := by
      rcases hbad with ⟨j, hj, hnd⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hnd⟩⟩
    let jZero : ℕ := badSet.min' hbad_ne
    have hjZero_mem : jZero ∈ badSet := Finset.min'_mem badSet hbad_ne
    have hjZero_supp : jZero ∈ q.support := (Finset.mem_filter.mp hjZero_mem).1
    have hjZero_ndvd : ¬ (ρ ∣ (δ - σL * (jZero : ℤ))) := (Finset.mem_filter.mp hjZero_mem).2
    have hc_supp_ne : c.support.Nonempty := Polynomial.support_nonempty.mpr hc
    let jTwo : ℕ := c.support.min' hc_supp_ne
    have hjTwo_supp : jTwo ∈ c.support := Finset.min'_mem c.support hc_supp_ne
    have hjTwo_dvd : ρ ∣ ((dA + dB - δ) - σL * (jTwo : ℤ)) :=
      hsupp_div hD_hom jTwo hjTwo_supp
    have hsum_not_supp : jTwo + jZero ∉ (dehomX (A * B)).support := by
      intro hmem
      have hd1 := hsupp_div hAB_hom (jTwo + jZero) hmem
      have hd2 : ρ ∣ ((dA + dB) - σL * ((jTwo + jZero : ℕ) : ℤ) -
          ((dA + dB - δ) - σL * (jTwo : ℤ))) := dvd_sub hd1 hjTwo_dvd
      have heq : (dA + dB) - σL * ((jTwo + jZero : ℕ) : ℤ) -
          ((dA + dB - δ) - σL * (jTwo : ℤ)) = δ - σL * (jZero : ℤ) := by
        push_cast; ring
      rw [heq] at hd2
      exact hjZero_ndvd hd2
    have hlhs0 : (c * q).coeff (jTwo + jZero) = 0 := by
      have hab_dehom : a * b = dehomX (A * B) := by dsimp [a, b]; rw [map_mul]
      rw [← hq_eq, hab_dehom]
      exact Polynomial.notMem_support_iff.mp hsum_not_supp
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (jTwo, jZero)] at hlhs0
    · exact mul_ne_zero (Polynomial.mem_support_iff.mp hjTwo_supp)
        (Polynomial.mem_support_iff.mp hjZero_supp) hlhs0
    · intro x hx hne
      have hanti : x.1 + x.2 = jTwo + jZero := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 ∈ c.support
      · by_cases hx2 : x.2 ∈ q.support
        · have hge2 : jTwo ≤ x.1 := Finset.min'_le c.support x.1 hx1
          have hlt0 : x.2 < jZero := by
            have : x.2 ≠ jZero := fun h => hne (Prod.ext (by omega) h)
            omega
          have hx2_not_bad : x.2 ∉ badSet := fun hm =>
            not_le_of_gt hlt0 (Finset.min'_le badSet x.2 hm)
          have hx2_dvd : ρ ∣ (δ - σL * (x.2 : ℤ)) := by
            by_contra hnd
            exact hx2_not_bad (Finset.mem_filter.mpr ⟨hx2, hnd⟩)
          have hx1_dvd : ρ ∣ ((dA + dB - δ) - σL * (x.1 : ℤ)) :=
            hsupp_div hD_hom x.1 hx1
          have htot_dvd : ρ ∣ (((dA + dB - δ) - σL * (x.1 : ℤ)) +
              (δ - σL * (x.2 : ℤ)) - ((dA + dB - δ) - σL * (jTwo : ℤ))) :=
            dvd_sub (dvd_add hx1_dvd hx2_dvd) hjTwo_dvd
          have heq : ((dA + dB - δ) - σL * (x.1 : ℤ)) + (δ - σL * (x.2 : ℤ)) -
              ((dA + dB - δ) - σL * (jTwo : ℤ)) = δ - σL * (jZero : ℤ) := by
            have hantiZ : (x.1 : ℤ) + (x.2 : ℤ) = (jTwo : ℤ) + (jZero : ℤ) := by
              exact_mod_cast hanti
            linear_combination -σL * hantiZ
          rw [heq] at htot_dvd
          exact absurd htot_dvd hjZero_ndvd
        · rw [Polynomial.notMem_support_iff.mp hx2, mul_zero]
      · rw [Polynomial.notMem_support_iff.mp hx1, zero_mul]
    · intro hn
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : jTwo + jZero = jTwo + jZero)) hn
  let F : LaurentPolyY K :=
    ∑ j ∈ q.support, monom ((δ - σL * (j : ℤ)) / ρ) j (q.coeff j)
  have hF_hom : IsWeightedHomog ρ σL δ F := by
    intro p hp
    have hpc := Finsupp.mem_support_iff.mp hp
    dsimp [F] at hpc
    rw [coeff_sum] at hpc
    obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpc
    rw [coeff_monom] at hjne
    have heq : (((δ - σL * (j : ℤ)) / ρ), j) = p := by
      by_contra hne; simp [hne] at hjne
    rw [← heq]
    unfold weight; dsimp
    have hmul := Int.mul_ediv_cancel' (hq_div j hj)
    linarith
  have hdehom_F : dehomX F = q := by
    dsimp [F]
    rw [map_sum]
    conv_rhs => rw [q.as_sum_support]
    refine Finset.sum_congr rfl fun j _ => dehomX_monom _ _ _
  have hF_ne : F ≠ 0 := fun h0 => hq_ne (by rw [← hdehom_F, h0, map_zero])
  have hDF_hom : IsWeightedHomog ρ σL (dA + dB) (D * F) := by
    have h := isWeightedHomog_mul hD_hom hF_hom
    rwa [show (dA + dB - δ) + δ = dA + dB by ring] at h
  have hDF : D * F = A * B := by
    apply dehomX_injective_of_isWeightedHomog hρ_ne hDF_hom hAB_hom
    rw [map_mul, map_mul, hdehom_F]
    exact hq_eq.symm
  -- Verify `fracCommSymbol l F B = B` by dehomogenization!
  have hFB_hom : IsWeightedHomog ρ σL dB (fracCommSymbol l F B) := by
    have h := isWeightedHomog_fracCommSymbol l hF_hom hB
    rwa [show δ + dB - (l : ℤ) * (ρ + σ) = dB by dsimp [δ]; ring] at h
  have hFB : fracCommSymbol l F B = B := by
    apply dehomX_injective_of_isWeightedHomog hρ_ne hFB_hom hB
    have hl_ne : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hρK_ne : (ρ : K) ≠ 0 := Int.cast_ne_zero.mpr hρ_ne
    have hcoef_ne : Polynomial.C (-((l : K) * (ρ : K))) ≠ (0 : Polynomial K) :=
      Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hl_ne hρK_ne))
    apply mul_left_cancel₀ hcoef_ne
    rw [hdehom_comm hF_hom hB, hdehom_F]
    -- Multiply by `c` (`c ≠ 0`) and use `c * q = a * b`, `c * q' + c' * q = a' * b + a * b'`, and `hcomm_dehom`!
    apply mul_left_cancel₀ hc
    have hprod_deriv : c * q.derivative + c.derivative * q =
        a.derivative * b + a * b.derivative := by
      have h := congrArg Polynomial.derivative hq_eq
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at h
      linear_combination -h
    have heul := hdehom_comm hA hB
    change Polynomial.C (-((l : K) * (ρ : K))) * c =
      Polynomial.C (dA : K) * a * b.derivative -
        Polynomial.C (dB : K) * a.derivative * b at heul
    have hcast_δ : Polynomial.C ((dA + dB - δ : ℤ) : K) =
        Polynomial.C (dA : K) + Polynomial.C (dB : K) - Polynomial.C (δ : K) := by
      push_cast; simp [map_sub, map_add]
    rw [hcast_δ] at hcomm_dehom
    change c * (Polynomial.C (δ : K) * q * b.derivative -
        Polynomial.C (dB : K) * q.derivative * b) =
      c * (Polynomial.C (-((l : K) * (ρ : K))) * b)
    have hkey :
        c * (Polynomial.C (δ : K) * q * b.derivative -
          Polynomial.C (dB : K) * q.derivative * b -
          Polynomial.C (-((l : K) * (ρ : K))) * b) = 0 := by
      linear_combination
        -(Polynomial.C (dA : K) + Polynomial.C (dB : K)) * b.derivative * hq_eq -
        q * hcomm_dehom -
        Polynomial.C (dB : K) * b * hprod_deriv -
        b * heul
    linear_combination hkey
  exact ⟨F, hF_ne, hF_hom, hDF, hFB, fracCommSymbol_self_startY_le_one hB0 hFB⟩

end QuantumMoyalTopSymbolAndFractionalJoseph

/-! ### 3. Multi-Root Wronskian Residue Partition Law (`d ≥ 1`) & Quantum Nonvanishing-Bracket Criterion -/

section MultiRootWronskianAndNonvanishingObstruction

/-- Reduced dehomogenized Wronskian pair `(gBar, hTilde)` in `Polynomial K` arising from
`[GGV1]` Proposition 5.2 (`preparatoria`) / Proposition 5.4 (`lema general`) after cancelling the
common multiplicity `m` and minimal `Y`-power `sPrime`:
`(r' - s') gBar (hTilde - 1) = X ((ρ + σ) gBar' hTilde - (ρ r' + σ s') hTilde' gBar)`
with `0 < ρ + σ`, `sPrime < rPrime`, `gBar(0) ≠ 0`, and `hTilde(0) = 1`. -/
structure IsReducedWronskianPair {K : Type*} [Field K]
    (ρ σ rPrime sPrime : ℤ) (gBar hTilde : Polynomial K) : Prop where
  sum_pos : 0 < ρ + σ
  diff_pos : sPrime < rPrime
  gBar_eval_zero_ne : gBar.eval 0 ≠ 0
  hTilde_eval_zero : hTilde.eval 0 = 1
  wronskian_eq :
    Polynomial.C ((rPrime - sPrime : ℤ) : K) * gBar * (hTilde - 1) =
      Polynomial.X *
        (Polynomial.C ((ρ + σ : ℤ) : K) * gBar.derivative * hTilde -
          Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) * hTilde.derivative * gBar)

theorem IsReducedWronskianPair.gBar_ne_zero {K : Type*} [Field K]
    {ρ σ rPrime sPrime : ℤ} {gBar hTilde : Polynomial K}
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime gBar hTilde) :
    gBar ≠ 0 :=
  fun h0 => hW.gBar_eval_zero_ne (by rw [h0, Polynomial.eval_zero])

theorem IsReducedWronskianPair.hTilde_ne_zero {K : Type*} [Field K]
    {ρ σ rPrime sPrime : ℤ} {gBar hTilde : Polynomial K}
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime gBar hTilde) :
    hTilde ≠ 0 := by
  intro h0
  have hev := hW.hTilde_eval_zero
  rw [h0, Polynomial.eval_zero] at hev
  exact zero_ne_one hev

/-- Every root `η ∈ K` of `hTilde` is nonzero (`hTilde(0) = 1`). -/
theorem reducedWronskian_root_ne_zero {K : Type*} [Field K]
    {ρ σ rPrime sPrime : ℤ} {gBar hTilde : Polynomial K}
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime gBar hTilde)
    {η : K} (hroot : hTilde.eval η = 0) :
    η ≠ 0 := by
  intro h0
  subst h0
  rw [hW.hTilde_eval_zero] at hroot
  exact one_ne_zero hroot

private theorem natDegree_pos_of_irred {K : Type*} [Field K] {p : Polynomial K}
    (hp : Irreducible p) : 1 ≤ p.natDegree := by
  by_contra h0
  have hdeg0 : p.natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hp
  have hc_ne : p.coeff 0 ≠ 0 := by
    intro hc0
    rw [hc0, Polynomial.C_0] at hp
    exact hp.ne_zero rfl
  exact hp.not_isUnit (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc_ne))

private theorem not_dvd_deriv_of_irred {K : Type*} [Field K] [CharZero K] {p : Polynomial K}
    (hp : Irreducible p) : ¬ (p ∣ p.derivative) := by
  have hdeg : 1 ≤ p.natDegree := natDegree_pos_of_irred hp
  have hderiv_ne : p.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial K => f.coeff (p.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
    rw [h1] at hc
    have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by exact_mod_cast h1
    rw [hcast] at hc
    have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
    have hnat : (p.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hlead hnat hc
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
  have hlt := Polynomial.natDegree_derivative_lt (show p.natDegree ≠ 0 by omega)
  omega

private theorem extract_irred_pow {K : Type*} [Field K] {p : Polynomial K}
    (hp : Irreducible p) {f : Polynomial K} (hf : f ≠ 0) :
    ∃ (k : ℕ) (fBase : Polynomial K), fBase ≠ 0 ∧ f = p ^ k * fBase ∧ ¬ (p ∣ fBase) := by
  have hdeg_p : 1 ≤ p.natDegree := natDegree_pos_of_irred hp
  suffices ∀ n : ℕ, ∀ g : Polynomial K, g.natDegree ≤ n → g ≠ 0 →
      ∃ (k : ℕ) (gBase : Polynomial K), gBase ≠ 0 ∧ g = p ^ k * gBase ∧ ¬ (p ∣ gBase) by
    exact this f.natDegree f le_rfl hf
  intro n
  induction n with
  | zero =>
    intro g hg0 hgne
    refine ⟨0, g, hgne, by rw [pow_zero, one_mul], ?_⟩
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hgne
    omega
  | succ n ih =>
    intro g hgle hgne
    by_cases hdvd : p ∣ g
    · rcases hdvd with ⟨q, rfl⟩
      have hqne : q ≠ 0 := right_ne_zero_of_mul hgne
      have hqdeg : q.natDegree ≤ n := by
        have hm := Polynomial.natDegree_mul hp.ne_zero hqne
        omega
      obtain ⟨k, qBase, hqne', rfl, hnot⟩ := ih q hqdeg hqne
      refine ⟨k + 1, qBase, hqne', ?_, hnot⟩
      rw [pow_succ']; ring
    · exact ⟨0, g, hgne, by rw [pow_zero, one_mul], hdvd⟩

/-- **Multi-Root Wronskian Separability Theorem (`reducedWronskian_irreducible_not_sq_dvd`)**:
in characteristic zero, `hTilde` is squarefree — no irreducible polynomial `π ∈ K[X]` satisfies
`π ^ 2 ∣ hTilde`. -/
theorem reducedWronskian_irreducible_not_sq_dvd {K : Type*} [Field K] [CharZero K]
    {ρ σ rPrime sPrime : ℤ} {gBar hTilde : Polynomial K}
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime gBar hTilde)
    {π : Polynomial K} (hπ : Irreducible π) :
    ¬ (π ^ 2 ∣ hTilde) := by
  intro hdvd_sq
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
  obtain ⟨e, hBase, _, hh_eq, hh_nd⟩ := extract_irred_pow hπ hW.hTilde_ne_zero
  obtain ⟨kap, gBase, _, hg_eq, hg_nd⟩ := extract_irred_pow hπ hW.gBar_ne_zero
  have he_ge : 2 ≤ e := by
    by_contra hlt
    have hcases : e = 0 ∨ e = 1 := by omega
    rcases hcases with rfl | rfl
    · simp only [pow_zero, one_mul] at hh_eq
      rw [hh_eq, pow_two] at hdvd_sq
      exact hh_nd (dvd_of_mul_left_dvd hdvd_sq)
    · simp only [pow_one] at hh_eq
      rw [hh_eq, pow_two] at hdvd_sq
      rcases hdvd_sq with ⟨u, hu⟩
      have hcanc : hBase = π * u :=
        mul_left_cancel₀ hπ.ne_zero (by linear_combination hu)
      exact hh_nd ⟨u, hcanc⟩
  -- `π ^ (kap + e - 1)` divides both `gBar.derivative * hTilde` and `hTilde.derivative * gBar`.
  have hdvd_g'h : π ^ (kap + e - 1) ∣ gBar.derivative * hTilde := by
    by_cases hkap0 : kap = 0
    · subst hkap0
      simp only [zero_add]
      have hpow : π ^ e = π ^ (e - 1) * π := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      refine ⟨gBar.derivative * π * hBase, ?_⟩
      rw [hh_eq, hpow]; ring
    · have hpow_g : π ^ kap = π ^ (kap - 1) * π := by
        conv_lhs => rw [show kap = (kap - 1) + 1 by omega, pow_succ]
      have hdg : ∃ rg : Polynomial K, gBar.derivative = π ^ (kap - 1) * rg := by
        rcases Nat.exists_eq_succ_of_ne_zero hkap0 with ⟨m, rfl⟩
        refine ⟨Polynomial.C ((m + 1 : ℕ) : K) * π.derivative * gBase + π * gBase.derivative, ?_⟩
        rw [hg_eq, Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ']
        push_cast; simp only [map_add, map_one]; ring
      rcases hdg with ⟨rg, hrg⟩
      refine ⟨rg * hBase, ?_⟩
      rw [hrg, hh_eq]
      have hexp : π ^ (kap - 1) * π ^ e = π ^ (kap + e - 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        (π ^ (kap - 1) * rg) * (π ^ e * hBase)
          = (π ^ (kap - 1) * π ^ e) * (rg * hBase) := by ring
        _ = π ^ (kap + e - 1) * (rg * hBase) := by rw [hexp]
  have hdvd_h'g : π ^ (kap + e - 1) ∣ hTilde.derivative * gBar := by
    rcases Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega) with ⟨m, hm_eq⟩
    have hdh : ∃ rh : Polynomial K, hTilde.derivative = π ^ (e - 1) * rh := by
      refine ⟨Polynomial.C ((m + 1 : ℕ) : K) * π.derivative * hBase + π * hBase.derivative, ?_⟩
      rw [hh_eq, hm_eq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ']
      push_cast; simp only [map_add, map_one]; ring
    rcases hdh with ⟨rh, hrh⟩
    refine ⟨rh * gBase, ?_⟩
    rw [hrh, hg_eq]
    have hexp : π ^ (e - 1) * π ^ kap = π ^ (kap + e - 1) := by
      rw [← pow_add]; congr 1; omega
    calc
      (π ^ (e - 1) * rh) * (π ^ kap * gBase)
        = (π ^ (e - 1) * π ^ kap) * (rh * gBase) := by ring
      _ = π ^ (kap + e - 1) * (rh * gBase) := by rw [hexp]
  have hdvd_rhs :
      π ^ (kap + e - 1) ∣
        Polynomial.X *
          (Polynomial.C ((ρ + σ : ℤ) : K) * gBar.derivative * hTilde -
            Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) * hTilde.derivative * gBar) := by
    refine dvd_mul_of_dvd_right (dvd_sub ?_ ?_) Polynomial.X
    · rw [mul_assoc]; exact dvd_mul_of_dvd_right hdvd_g'h _
    · rw [mul_assoc]; exact dvd_mul_of_dvd_right hdvd_h'g _
  rw [← hW.wronskian_eq] at hdvd_rhs
  rcases hdvd_rhs with ⟨q, hq⟩
  have hexp_split : π ^ (kap + e - 1) = π ^ kap * (π * π ^ (e - 2)) := by
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have hdiv_lhs :
      π ^ kap * (Polynomial.C ((rPrime - sPrime : ℤ) : K) * gBase * (hTilde - 1)) =
        π ^ kap * (π * (π ^ (e - 2) * q)) := by
    calc
      π ^ kap * (Polynomial.C ((rPrime - sPrime : ℤ) : K) * gBase * (hTilde - 1))
        = Polynomial.C ((rPrime - sPrime : ℤ) : K) * gBar * (hTilde - 1) := by
          rw [hg_eq]; ring
      _ = π ^ (kap + e - 1) * q := hq
      _ = π ^ kap * (π * (π ^ (e - 2) * q)) := by rw [hexp_split]; ring
  have hcanc := mul_left_cancel₀ (pow_ne_zero kap hπ.ne_zero) hdiv_lhs
  have hdvd_prod :
      π ∣ Polynomial.C ((rPrime - sPrime : ℤ) : K) * gBase * (hTilde - 1) :=
    ⟨π ^ (e - 2) * q, hcanc⟩
  have hdiff_ne : ((rPrime - sPrime : ℤ) : K) ≠ 0 := by
    have : rPrime - sPrime ≠ 0 := by have := hW.diff_pos; omega
    exact Int.cast_ne_zero.mpr this
  rcases hπ_prime.dvd_or_dvd hdvd_prod with hd1 | hd2
  · rcases hπ_prime.dvd_or_dvd hd1 with hdC | hdg
    · exact hπ.not_isUnit (isUnit_of_dvd_unit hdC
        (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hdiff_ne)))
    · exact hg_nd hdg
  · have hdvd_h : π ∣ hTilde := by
      rw [hh_eq]
      have hpow_h : π ^ e = π * π ^ (e - 1) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
      rw [hpow_h, mul_assoc]
      exact dvd_mul_right π _
    have hdvd_one : π ∣ (1 : Polynomial K) := by
      have hsub : (1 : Polynomial K) = hTilde - (hTilde - 1) := by ring
      rw [hsub]
      exact dvd_sub hdvd_h hd2
    exact hπ.not_isUnit (isUnit_of_dvd_one hdvd_one)

/-- Every root `η ∈ K` of `hTilde` is simple (`hTilde'(η) ≠ 0`). -/
theorem reducedWronskian_root_deriv_ne_zero {K : Type*} [Field K] [CharZero K]
    {ρ σ rPrime sPrime : ℤ} {gBar hTilde : Polynomial K}
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime gBar hTilde)
    {η : K} (hroot : hTilde.eval η = 0) :
    hTilde.derivative.eval η ≠ 0 := by
  intro hd0
  have hdvd1 : Polynomial.X - Polynomial.C η ∣ hTilde :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd1 with ⟨q, hq⟩
  have hd_eq : hTilde.derivative = q + (Polynomial.X - Polynomial.C η) * q.derivative := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hq_root : q.eval η = 0 := by
    have hev := congrArg (Polynomial.eval η) hd_eq
    simpa [hd0] using hev.symm
  have hdvd2 : Polynomial.X - Polynomial.C η ∣ q :=
    Polynomial.dvd_iff_isRoot.mpr hq_root
  rcases hdvd2 with ⟨r, rfl⟩
  have hsq : (Polynomial.X - Polynomial.C η) ^ 2 ∣ hTilde :=
    ⟨r, by rw [hq, pow_two, mul_assoc]⟩
  exact reducedWronskian_irreducible_not_sq_dvd hW
    (Polynomial.irreducible_X_sub_C η) hsq

/-- **Support Inclusion Theorem (`reducedWronskian_factor_gBar_dvd_hTilde`)**:
every irreducible factor `π ∈ K[X]` of `gBar` divides `hTilde`. -/
theorem reducedWronskian_factor_gBar_dvd_hTilde {K : Type*} [Field K] [CharZero K]
    {ρ σ rPrime sPrime : ℤ} {gBar hTilde : Polynomial K}
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime gBar hTilde)
    {π : Polynomial K} (hπ : Irreducible π) (hdvd_g : π ∣ gBar) :
    π ∣ hTilde := by
  by_contra hndvd_h
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
  obtain ⟨kap, gBase, _, hg_eq, hg_nd⟩ := extract_irred_pow hπ hW.gBar_ne_zero
  have hkap_pos : 1 ≤ kap := by
    by_contra h0
    have hk0 : kap = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hg_eq
    exact hg_nd (hg_eq ▸ hdvd_g)
  have hnot_dvd_X : ¬ (π ∣ Polynomial.X) := by
    intro hdX
    rcases hdX with ⟨u, hu⟩
    have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ Polynomial.X_ne_zero)
    have hdegX : (Polynomial.X : Polynomial K).natDegree = 1 := Polynomial.natDegree_X
    rw [hu, Polynomial.natDegree_mul hπ.ne_zero hu_ne] at hdegX
    have hdegπ : 1 ≤ π.natDegree := natDegree_pos_of_irred hπ
    have hdegu : u.natDegree = 0 := by omega
    let cZero : K := u.coeff 0
    have hu_eq : u = Polynomial.C cZero := Polynomial.eq_C_of_natDegree_eq_zero hdegu
    have hu0_ne : cZero ≠ 0 := fun h0 => hu_ne (by rw [hu_eq, h0, Polynomial.C_0])
    have hXdvd_π : Polynomial.X ∣ π := by
      refine ⟨Polynomial.C cZero⁻¹, ?_⟩
      rw [hu, hu_eq, mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hu0_ne, Polynomial.C_1,
        mul_one]
    have hXdvd_g : Polynomial.X ∣ gBar := dvd_trans hXdvd_π hdvd_g
    rcases hXdvd_g with ⟨v, hv⟩
    have hev0 := hW.gBar_eval_zero_ne
    rw [hv, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev0
    exact hev0 rfl
  rcases Nat.exists_eq_succ_of_ne_zero (show kap ≠ 0 by omega) with ⟨m, hm_eq⟩
  have hdg :
      gBar.derivative =
        π ^ m * (Polynomial.C ((m + 1 : ℕ) : K) * π.derivative * gBase + π * gBase.derivative) := by
    rw [hg_eq, hm_eq, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ']
    push_cast; simp only [map_add, map_one]; ring
  -- From `wronskian_eq`, `π ^ (m + 1)` divides `X * C (ρ + σ) * gBar.derivative * hTilde`.
  have hdvd_term :
      π ^ (m + 1) ∣ Polynomial.X * Polynomial.C ((ρ + σ : ℤ) : K) * gBar.derivative * hTilde := by
    have hg_eq' : gBar = π ^ (m + 1) * gBase := by rw [hg_eq, hm_eq]
    refine ⟨Polynomial.C ((rPrime - sPrime : ℤ) : K) * gBase * (hTilde - 1) +
        Polynomial.X * Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) *
          hTilde.derivative * gBase, ?_⟩
    linear_combination
      -hW.wronskian_eq +
      (Polynomial.C ((rPrime - sPrime : ℤ) : K) * (hTilde - 1) +
        Polynomial.X * Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) * hTilde.derivative) *
      hg_eq'
  rcases hdvd_term with ⟨q, hq⟩
  have hcanc_eq :
      π ^ m *
        (Polynomial.X * Polynomial.C ((ρ + σ : ℤ) : K) *
          Polynomial.C ((m + 1 : ℕ) : K) * π.derivative * gBase * hTilde) =
      π ^ m *
        (π * (q - Polynomial.X * Polynomial.C ((ρ + σ : ℤ) : K) * gBase.derivative * hTilde)) := by
    have hpow : π ^ (m + 1) = π ^ m * π := pow_succ π m
    rw [hdg, hpow] at hq
    linear_combination hq
  have hcanc := mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero) hcanc_eq
  have hdvd_prod :
      π ∣ Polynomial.X * Polynomial.C ((ρ + σ : ℤ) : K) *
          Polynomial.C ((m + 1 : ℕ) : K) * π.derivative * gBase * hTilde :=
    ⟨_, hcanc⟩
  have hsum_ne : ((ρ + σ : ℤ) : K) ≠ 0 := by
    have := hW.sum_pos
    exact Int.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hπ_prime.dvd_or_dvd hdvd_prod with hd1 | hdh
  · rcases hπ_prime.dvd_or_dvd hd1 with hd2 | hdgBase
    · rcases hπ_prime.dvd_or_dvd hd2 with hd3 | hdπ'
      · rcases hπ_prime.dvd_or_dvd hd3 with hd4 | hdCm
        · rcases hπ_prime.dvd_or_dvd hd4 with hdX | hdCsum
          · exact hnot_dvd_X hdX
          · exact hπ.not_isUnit (isUnit_of_dvd_unit hdCsum
              (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hsum_ne)))
        · exact hπ.not_isUnit (isUnit_of_dvd_unit hdCm
            (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hm1_ne)))
      · exact not_dvd_deriv_of_irred hπ hdπ'
    · exact hg_nd hdgBase
  · exact hndvd_h hdh

/-- Normalized linear root factor `1 - z X` in `Polynomial K` (with reciprocal root `η = z⁻¹`). -/
noncomputable def linearRootFactor {K : Type*} [CommRing K] (z : K) : Polynomial K :=
  1 - Polynomial.C z * Polynomial.X

private theorem linearRootFactor_irred {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    Irreducible (linearRootFactor z) := by
  have hassoc : Associated (Polynomial.X - Polynomial.C z⁻¹) (linearRootFactor z) := by
    refine ⟨⟨Polynomial.C (-z), Polynomial.C (-z⁻¹), ?_, ?_⟩, ?_⟩
    · rw [← Polynomial.C_mul, neg_mul_neg, mul_inv_cancel₀ hz, Polynomial.C_1]
    · rw [← Polynomial.C_mul, neg_mul_neg, inv_mul_cancel₀ hz, Polynomial.C_1]
    · dsimp [linearRootFactor]
      have hcz : Polynomial.C z⁻¹ * Polynomial.C (-z) = Polynomial.C (-1) := by
        rw [← Polynomial.C_mul, mul_neg, inv_mul_cancel₀ hz]
      calc
        (Polynomial.X - Polynomial.C z⁻¹) * Polynomial.C (-z)
          = Polynomial.X * Polynomial.C (-z) - Polynomial.C z⁻¹ * Polynomial.C (-z) :=
            sub_mul _ _ _
        _ = -(Polynomial.C z * Polynomial.X) - -(1 : Polynomial K) := by
            rw [hcz, Polynomial.C_neg, Polynomial.C_neg, Polynomial.C_1]; ring
        _ = 1 - Polynomial.C z * Polynomial.X := by ring
  exact hassoc.irreducible (Polynomial.irreducible_X_sub_C z⁻¹)

private theorem linearRootFactor_natDegree {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    (linearRootFactor z).natDegree = 1 := by
  unfold linearRootFactor
  have h1 : (1 : Polynomial K) - Polynomial.C z * Polynomial.X =
      -(Polynomial.C z * Polynomial.X) + 1 := by ring
  rw [h1]
  have hdeg_mul : (Polynomial.C z * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hz, Polynomial.natDegree_X]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_neg, hdeg_mul]
  · rw [Polynomial.natDegree_neg, hdeg_mul, Polynomial.natDegree_one]
    exact Nat.zero_lt_one

/-- **Multi-Root Logarithmic-Derivative Residue Formula (`multiRoot_wronskian_residue_at_root`)**:
when `hTilde = ∏ j : Fin d, (1 - z_j X)` (`z_j ≠ 0`) and
`gBar = C cLead * ∏ j : Fin d, (1 - z_j X)^{kap_j}` satisfy `IsReducedWronskianPair`, the roots `z`
are automatically pairwise distinct, every multiplicity satisfies
`(ρ + σ) * kap_j ≠ ρ * rPrime + σ * sPrime`, and for every `j : Fin d` (`η_j = (z_j)⁻¹`),
`(((ρ * rPrime + σ * sPrime) - (ρ + σ) * kap_j) : K) * (∏ m ≠ j, (1 - z_m / z_j)) = -(rPrime - sPrime)`
and `(((ρ * rPrime + σ * sPrime) - (ρ + σ) * kap_j) : K) * (η_j * hTilde'(η_j)) = rPrime - sPrime`. -/
theorem multiRoot_wronskian_residue_at_root {K : Type*} [Field K] [CharZero K]
    {ρ σ rPrime sPrime : ℤ} {d : ℕ} {z : Fin d → K} {kap : Fin d → ℕ} {cLead : K}
    (hz : ∀ j : Fin d, z j ≠ 0) (hcLead : cLead ≠ 0)
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime
      (Polynomial.C cLead * ∏ j : Fin d, linearRootFactor (z j) ^ kap j)
      (∏ j : Fin d, linearRootFactor (z j))) :
    Function.Injective z ∧
    ∀ j : Fin d,
      (ρ + σ) * (kap j : ℤ) ≠ ρ * rPrime + σ * sPrime ∧
      ((((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ) : ℤ) : K) *
        (∏ m ∈ Finset.univ.erase j, (1 - z m / z j)) =
          -((rPrime - sPrime : ℤ) : K)) ∧
      ((((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ) : ℤ) : K) *
        ((z j)⁻¹ * (∏ m : Fin d, linearRootFactor (z m)).derivative.eval (z j)⁻¹) =
          ((rPrime - sPrime : ℤ) : K)) := by
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hsq : linearRootFactor (z i) ^ 2 ∣ ∏ m : Fin d, linearRootFactor (z m) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩), hij, ← mul_assoc, ← pow_two]
      exact dvd_mul_right _ _
    exact reducedWronskian_irreducible_not_sq_dvd hW (linearRootFactor_irred (hz i)) hsq
  refine ⟨hinj, fun j => ?_⟩
  let η : K := (z j)⁻¹
  let Pj : Polynomial K := linearRootFactor (z j)
  let Hrem : Polynomial K := ∏ m ∈ Finset.univ.erase j, linearRootFactor (z m)
  let Grem : Polynomial K :=
    Polynomial.C cLead * ∏ m ∈ Finset.univ.erase j, linearRootFactor (z m) ^ kap m
  have hPj_ne : Pj ≠ 0 := (linearRootFactor_irred (hz j)).ne_zero
  have hPj_eval : Pj.eval η = 0 := by
    dsimp [Pj, linearRootFactor, η]
    simp [mul_inv_cancel₀ (hz j)]
  have hPj_deriv : Pj.derivative = Polynomial.C (-z j) := by
    dsimp [Pj, linearRootFactor]
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul,
      Polynomial.derivative_X, mul_one, zero_sub, Polynomial.C_neg]
  have hh_split : (∏ m : Fin d, linearRootFactor (z m)) = Pj * Hrem :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  have hg_split :
      (Polynomial.C cLead * ∏ m : Fin d, linearRootFactor (z m) ^ kap m) =
        Pj ^ kap j * Grem := by
    dsimp [Grem]
    rw [← Finset.mul_prod_erase Finset.univ (fun m => linearRootFactor (z m) ^ kap m)
      (Finset.mem_univ j)]
    ring
  have hHrem_eval : Hrem.eval η = ∏ m ∈ Finset.univ.erase j, (1 - z m / z j) := by
    dsimp [Hrem, linearRootFactor, η]
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [div_eq_mul_inv]
  have hHrem_ne : Hrem.eval η ≠ 0 := by
    rw [hHrem_eval]
    refine Finset.prod_ne_zero_iff.mpr fun m hm => ?_
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    intro h0
    have heq : z m / z j = 1 := (sub_eq_zero.mp h0).symm
    exact hmj (hinj ((div_eq_one_iff_eq (hz j)).mp heq))
  have hGrem_ne : Grem.eval η ≠ 0 := by
    dsimp [Grem]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    refine mul_ne_zero hcLead (Finset.prod_ne_zero_iff.mpr fun m hm => ?_)
    rw [Polynomial.eval_pow]
    refine pow_ne_zero (kap m) ?_
    dsimp [linearRootFactor, η]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, ← div_eq_mul_inv]
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    intro h0
    exact hmj (hinj ((div_eq_one_iff_eq (hz j)).mp (sub_eq_zero.mp h0).symm))
  -- Cancel `Pj ^ kap j` from `wronskian_eq` and evaluate at `η = (z j)⁻¹`!
  have hdg_h :
      (Pj ^ kap j * Grem).derivative * (Pj * Hrem) =
        Pj ^ kap j *
          (Polynomial.C ((kap j : ℕ) : K) * Pj.derivative * Grem * Hrem +
            Pj * Grem.derivative * Hrem) := by
    cases hk : kap j with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, zero_add]
      ring
    | succ m =>
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
      have hexp : Pj ^ m * Pj = Pj ^ (m + 1) := (pow_succ Pj m).symm
      calc
        ((Polynomial.C ((m + 1 : ℕ) : K) * Pj ^ m * Pj.derivative) * Grem +
            Pj ^ (m + 1) * Grem.derivative) * (Pj * Hrem)
          = (Pj ^ m * Pj) * (Polynomial.C ((m + 1 : ℕ) : K) * Pj.derivative * Grem * Hrem) +
              Pj ^ (m + 1) * (Pj * Grem.derivative * Hrem) := by ring
        _ = Pj ^ (m + 1) *
              (Polynomial.C ((m + 1 : ℕ) : K) * Pj.derivative * Grem * Hrem +
                Pj * Grem.derivative * Hrem) := by rw [hexp, mul_add]
  have hdh_g :
      (Pj * Hrem).derivative * (Pj ^ kap j * Grem) =
        Pj ^ kap j * (Pj.derivative * Hrem * Grem + Pj * Hrem.derivative * Grem) := by
    rw [Polynomial.derivative_mul]
    ring
  have hw_canc :
      Polynomial.C ((rPrime - sPrime : ℤ) : K) * Grem * (Pj * Hrem - 1) =
        Polynomial.X *
          (Polynomial.C ((ρ + σ : ℤ) : K) *
              (Polynomial.C ((kap j : ℕ) : K) * Pj.derivative * Grem * Hrem +
                Pj * Grem.derivative * Hrem) -
            Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) *
              (Pj.derivative * Hrem * Grem + Pj * Hrem.derivative * Grem)) := by
    apply mul_left_cancel₀ (pow_ne_zero (kap j) hPj_ne)
    have hw := hW.wronskian_eq
    rw [hh_split, hg_split] at hw
    have hlhs :
        Pj ^ kap j * (Polynomial.C ((rPrime - sPrime : ℤ) : K) * Grem * (Pj * Hrem - 1)) =
          Polynomial.C ((rPrime - sPrime : ℤ) : K) * (Pj ^ kap j * Grem) * (Pj * Hrem - 1) := by
      ring
    have hrhs :
        Polynomial.X *
          (Polynomial.C ((ρ + σ : ℤ) : K) * (Pj ^ kap j * Grem).derivative * (Pj * Hrem) -
            Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) *
              (Pj * Hrem).derivative * (Pj ^ kap j * Grem)) =
        Pj ^ kap j *
          (Polynomial.X *
            (Polynomial.C ((ρ + σ : ℤ) : K) *
                (Polynomial.C ((kap j : ℕ) : K) * Pj.derivative * Grem * Hrem +
                  Pj * Grem.derivative * Hrem) -
              Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) *
                (Pj.derivative * Hrem * Grem + Pj * Hrem.derivative * Grem))) := by
      have h1 :
          Polynomial.C ((ρ + σ : ℤ) : K) * (Pj ^ kap j * Grem).derivative * (Pj * Hrem) =
            Polynomial.C ((ρ + σ : ℤ) : K) * ((Pj ^ kap j * Grem).derivative * (Pj * Hrem)) :=
        mul_assoc _ _ _
      have h2 :
          Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) *
              (Pj * Hrem).derivative * (Pj ^ kap j * Grem) =
            Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) *
              ((Pj * Hrem).derivative * (Pj ^ kap j * Grem)) :=
        mul_assoc _ _ _
      rw [h1, h2, hdg_h, hdh_g]
      ring
    rw [hlhs, hw, hrhs]
  have hev := congrArg (Polynomial.eval η) hw_canc
  rw [hPj_deriv] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hPj_eval, zero_mul,
    add_zero, zero_sub] at hev
  have hηz : η * (-z j) = -1 := by
    dsimp [η]; rw [mul_neg, inv_mul_cancel₀ (hz j)]
  have hprod_id :
      ((((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ) : ℤ) : K) * Hrem.eval η) =
        -((rPrime - sPrime : ℤ) : K) := by
    apply mul_right_cancel₀ hGrem_ne
    push_cast at hev ⊢
    have hrew :
        η *
          (((ρ + σ : K) * ((kap j : K) * (-z j) * Grem.eval η * Hrem.eval η) -
            (ρ * rPrime + σ * sPrime : K) * ((-z j) * Hrem.eval η * Grem.eval η))) =
        (η * (-z j)) *
          (((ρ + σ : K) * (kap j : K) - (ρ * rPrime + σ * sPrime : K)) *
            Hrem.eval η * Grem.eval η) := by ring
    rw [hrew, hηz] at hev
    linear_combination -hev
  have hderiv_eval :
      η * (∏ m : Fin d, linearRootFactor (z m)).derivative.eval η = -Hrem.eval η := by
    rw [hh_split, Polynomial.derivative_mul, hPj_deriv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hPj_eval,
      zero_mul, add_zero]
    calc
      η * (-z j * Hrem.eval η) = (η * (-z j)) * Hrem.eval η := (mul_assoc _ _ _).symm
      _ = -Hrem.eval η := by rw [hηz, neg_one_mul]
  have hdiff_ne : ((rPrime - sPrime : ℤ) : K) ≠ 0 := by
    have := hW.diff_pos
    exact Int.cast_ne_zero.mpr (by omega)
  have hnum_ne : (ρ + σ) * (kap j : ℤ) ≠ ρ * rPrime + σ * sPrime := by
    intro heq
    have hzero : (((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ) : ℤ) : K) = 0 := by
      rw [heq, sub_self, Int.cast_zero]
    rw [hzero, zero_mul] at hprod_id
    exact hdiff_ne (neg_eq_zero.mp hprod_id.symm)
  refine ⟨hnum_ne, ?_, ?_⟩
  · rwa [← hHrem_eval]
  · rw [hderiv_eval, mul_neg, hprod_id, neg_neg]

private theorem reducedWronskian_top_degree_relation {K : Type*} [Field K] [CharZero K]
    {ρ σ rPrime sPrime : ℤ} {gPoly hPoly : Polynomial K}
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime gPoly hPoly)
    (hd_pos : 1 ≤ hPoly.natDegree) :
    rPrime - sPrime =
      (ρ + σ) * (gPoly.natDegree : ℤ) -
        (ρ * rPrime + σ * sPrime) * (hPoly.natDegree : ℤ) := by
  let gam : ℕ := gPoly.natDegree
  let d : ℕ := hPoly.natDegree
  have htop_deriv_mul :
      ∀ (u v : Polynomial K), 1 ≤ u.natDegree + v.natDegree →
        (Polynomial.X * (u.derivative * v)).coeff (u.natDegree + v.natDegree) =
          (u.natDegree : K) * u.coeff u.natDegree * v.coeff v.natDegree := by
    intro u v hpos
    have hshift : u.natDegree + v.natDegree = (u.natDegree + v.natDegree - 1) + 1 := by omega
    rw [hshift, mul_comm Polynomial.X, Polynomial.coeff_mul_X, Polynomial.coeff_mul]
    by_cases hu0 : u.natDegree = 0
    · rw [Finset.sum_eq_zero]
      · simp [hu0]
      · intro x _
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu0, Polynomial.derivative_C,
          Polynomial.coeff_zero, zero_mul]
    · have hmem : (u.natDegree - 1, v.natDegree) ∈
          Finset.antidiagonal (u.natDegree + v.natDegree - 1) := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (u.natDegree - 1, v.natDegree)]
      · rw [Polynomial.coeff_derivative]
        have h1 : u.natDegree - 1 + 1 = u.natDegree := by omega
        rw [h1]
        have hcast : ((u.natDegree - 1 : ℕ) : K) + 1 = (u.natDegree : K) := by
          exact_mod_cast h1
        rw [hcast]; ring
      · intro x hx hne
        have hanti := Finset.mem_antidiagonal.mp hx
        by_cases hx2 : v.natDegree < x.2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2, mul_zero]
        · have hx1 : u.natDegree < x.1 + 1 := by
            have : x.2 ≠ v.natDegree := fun h => hne (Prod.ext (by omega) h)
            omega
          rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hx1,
            zero_mul, zero_mul]
      · intro hn; exact absurd hmem hn
  have htop_lhs :
      (Polynomial.C ((rPrime - sPrime : ℤ) : K) * gPoly * (hPoly - 1)).coeff (gam + d) =
        ((rPrime - sPrime : ℤ) : K) * gPoly.coeff gam * hPoly.coeff d := by
    have hexp :
        Polynomial.C ((rPrime - sPrime : ℤ) : K) * gPoly * (hPoly - 1) =
          Polynomial.C ((rPrime - sPrime : ℤ) : K) * (gPoly * hPoly) -
            Polynomial.C ((rPrime - sPrime : ℤ) : K) * gPoly := by ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hg_zero : gPoly.coeff (gam + d) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [gam, d]; omega)
    have hgh_top : (gPoly * hPoly).coeff (gam + d) = gPoly.coeff gam * hPoly.coeff d := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (gam, d)]
      · intro x hx hne
        have hanti := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : gam < x.1
        · have h0 : gPoly.coeff x.1 = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [gam] at hx1; exact hx1)
          rw [h0, zero_mul]
        · have hx2 : d < x.2 := by
            have : x.1 ≠ gam := fun h => hne (Prod.ext h (by omega))
            omega
          have h0 : hPoly.coeff x.2 = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [d] at hx2; exact hx2)
          rw [h0, mul_zero]
      · intro hn
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : gam + d = gam + d)) hn
    rw [hgh_top, hg_zero, mul_zero, sub_zero, mul_assoc]
  have htop_rhs :
      (Polynomial.X *
        (Polynomial.C ((ρ + σ : ℤ) : K) * gPoly.derivative * hPoly -
          Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) * hPoly.derivative * gPoly)).coeff
          (gam + d) =
        (((ρ + σ : ℤ) : K) * (gam : K) - ((ρ * rPrime + σ * sPrime : ℤ) : K) * (d : K)) *
          gPoly.coeff gam * hPoly.coeff d := by
    have hrew :
        Polynomial.X *
          (Polynomial.C ((ρ + σ : ℤ) : K) * gPoly.derivative * hPoly -
            Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) * hPoly.derivative * gPoly) =
        Polynomial.C ((ρ + σ : ℤ) : K) * (Polynomial.X * (gPoly.derivative * hPoly)) -
          Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K) *
            (Polynomial.X * (hPoly.derivative * gPoly)) := by ring
    rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have ht1 :
        (Polynomial.X * (gPoly.derivative * hPoly)).coeff (gam + d) =
          (gam : K) * gPoly.coeff gam * hPoly.coeff d := by
      dsimp [gam, d]
      exact htop_deriv_mul gPoly hPoly (by omega)
    have ht2 :
        (Polynomial.X * (hPoly.derivative * gPoly)).coeff (gam + d) =
          (d : K) * hPoly.coeff d * gPoly.coeff gam := by
      dsimp [gam, d]
      rw [add_comm gPoly.natDegree hPoly.natDegree]
      exact htop_deriv_mul hPoly gPoly (by omega)
    rw [ht1, ht2]
    ring
  have hcoeff_eq := congrArg (fun P : Polynomial K => P.coeff (gam + d)) hW.wronskian_eq
  rw [htop_lhs, htop_rhs] at hcoeff_eq
  have hg_lead_ne : gPoly.coeff gam ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hW.gBar_ne_zero
  have hh_lead_ne : hPoly.coeff d ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hW.hTilde_ne_zero
  have hrel_K :
      ((rPrime - sPrime : ℤ) : K) =
        ((ρ + σ : ℤ) : K) * (gam : K) - ((ρ * rPrime + σ * sPrime : ℤ) : K) * (d : K) := by
    apply mul_right_cancel₀ (mul_ne_zero hg_lead_ne hh_lead_ne)
    linear_combination hcoeff_eq
  have hcast :
      ((rPrime - sPrime : ℤ) : K) =
        (((ρ + σ) * (gam : ℤ) - (ρ * rPrime + σ * sPrime) * (d : ℤ) : ℤ) : K) := by
    push_cast at hrel_K ⊢; exact hrel_K
  exact_mod_cast hcast

private theorem natDegree_prod_fin {K : Type*} [Field K] :
    ∀ (d : ℕ) (f : Fin d → Polynomial K),
      (∀ j : Fin d, f j ≠ 0) →
      (∏ j : Fin d, f j).natDegree = ∑ j : Fin d, (f j).natDegree ∧
        (∏ j : Fin d, f j) ≠ 0
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, Fin.sum_univ_zero, Polynomial.natDegree_one]
    exact ⟨rfl, one_ne_zero⟩
  | d + 1, f, hne => by
    have ha : f 0 ≠ 0 := hne 0
    have ⟨hd_tail, hne_tail⟩ := natDegree_prod_fin d (fun i => f i.succ) (fun i => hne i.succ)
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Polynomial.natDegree_mul ha hne_tail, hd_tail]
    exact ⟨rfl, mul_ne_zero ha hne_tail⟩

private theorem sum_fin_const_one : ∀ d : ℕ, (∑ _ : Fin d, (1 : ℕ)) = d
  | 0 => rfl
  | d + 1 => by rw [Fin.sum_univ_succ, sum_fin_const_one d, add_comm]

private theorem sum_fin_linear_sub (a b : ℤ) :
    ∀ (d : ℕ) (kap : Fin d → ℕ),
      (∑ j : Fin d, (a - b * (kap j : ℤ))) =
        (d : ℤ) * a - b * ((∑ j : Fin d, kap j : ℕ) : ℤ)
  | 0, _ => by
    rw [Fin.sum_univ_zero, Fin.sum_univ_zero]
    simp
  | d + 1, kap => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sum_fin_linear_sub a b d (fun i => kap i.succ)]
    push_cast; ring

/-- **Global Multi-Root Residue Partition Sum (`multiRoot_wronskian_residue_sum`)**:
for `1 ≤ d`, the integer residue numerators satisfy
`∑ j : Fin d, ((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ)) = -(rPrime - sPrime)`,
equivalently `∑ j : Fin d, α_j = -1` in `K`. -/
theorem multiRoot_wronskian_residue_sum {K : Type*} [Field K] [CharZero K]
    {ρ σ rPrime sPrime : ℤ} {d : ℕ} (hd : 1 ≤ d)
    {z : Fin d → K} {kap : Fin d → ℕ} {cLead : K}
    (hz : ∀ j : Fin d, z j ≠ 0) (hcLead : cLead ≠ 0)
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime
      (Polynomial.C cLead * ∏ j : Fin d, linearRootFactor (z j) ^ kap j)
      (∏ j : Fin d, linearRootFactor (z j))) :
    (∑ j : Fin d, ((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ))) =
      -(rPrime - sPrime) := by
  have hh_deg : (∏ j : Fin d, linearRootFactor (z j)).natDegree = d := by
    have ⟨hd1, _⟩ := natDegree_prod_fin d (fun j => linearRootFactor (z j))
      (fun j => (linearRootFactor_irred (hz j)).ne_zero)
    have hsum1 : (∑ j : Fin d, (linearRootFactor (z j)).natDegree) = ∑ _ : Fin d, (1 : ℕ) :=
      Finset.sum_congr rfl fun j _ => linearRootFactor_natDegree (hz j)
    exact Eq.trans hd1 (Eq.trans hsum1 (sum_fin_const_one d))
  have hg_deg :
      (Polynomial.C cLead * ∏ j : Fin d, linearRootFactor (z j) ^ kap j).natDegree =
        ∑ j : Fin d, kap j := by
    have ⟨hd1, _⟩ := natDegree_prod_fin d (fun j => linearRootFactor (z j) ^ kap j)
      (fun j => pow_ne_zero (kap j) (linearRootFactor_irred (hz j)).ne_zero)
    have hcmul := Polynomial.natDegree_C_mul (p := ∏ j : Fin d, linearRootFactor (z j) ^ kap j)
      hcLead
    have hsum_k :
        (∑ j : Fin d, (linearRootFactor (z j) ^ kap j).natDegree) = ∑ j : Fin d, kap j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.natDegree_pow, linearRootFactor_natDegree (hz j), mul_one]
    exact Eq.trans hcmul (Eq.trans hd1 hsum_k)
  generalize (Polynomial.C cLead * ∏ j : Fin d, linearRootFactor (z j) ^ kap j) = G at hW hg_deg
  generalize (∏ j : Fin d, linearRootFactor (z j)) = H at hW hh_deg
  have hrel_Z := reducedWronskian_top_degree_relation hW (by rw [hh_deg]; exact hd)
  rw [hg_deg, hh_deg] at hrel_Z
  rw [sum_fin_linear_sub]
  linarith

/-- **Three-Root Double-`(-1)` Residue Impossibility (`threeRoot_double_minus_one_impossible`)**:
for `d = 3` and nonzero `z : Fin 3 → K`, no two distinct indices `i ≠ j` can simultaneously have
`∏ m ≠ i, (1 - z_m / z_i) = 1` and `∏ m ≠ j, (1 - z_m / z_j) = 1` (i.e., `α_i = α_j = -1`). This
rules out both `κ = (2, 2, 1)` at `C_0 = (6, 15)` and `κ = (3, 3, 1)` at `C_0 = (8, 14)`. -/
theorem threeRoot_double_minus_one_impossible {K : Type*} [Field K] [CharZero K]
    {z : Fin 3 → K} (hz : ∀ j : Fin 3, z j ≠ 0)
    {i j : Fin 3} (hij : i ≠ j)
    (hi : (∏ m ∈ Finset.univ.erase i, (1 - z m / z i)) = 1)
    (hj : (∏ m ∈ Finset.univ.erase j, (1 - z m / z j)) = 1) :
    False := by
  have hpair : ∀ {a b c : K}, a ≠ 0 → b ≠ 0 →
      (1 - b / a) * (1 - c / a) = 1 → (1 - a / b) * (1 - c / b) = 1 → False := by
    intro a b c ha hb h1 h2
    have h1' : (a - b) * (a - c) = a ^ 2 := by
      apply mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 ha))
      have hc : (a - b) * (a - c) * (a ^ 2)⁻¹ = (1 - b / a) * (1 - c / a) := by
        field_simp
      rw [hc, h1, mul_inv_cancel₀ (pow_ne_zero 2 ha)]
    have h2' : (b - a) * (b - c) = b ^ 2 := by
      apply mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 hb))
      have hc : (b - a) * (b - c) * (b ^ 2)⁻¹ = (1 - a / b) * (1 - c / b) := by
        field_simp
      rw [hc, h2, mul_inv_cancel₀ (pow_ne_zero 2 hb)]
    have hzero : (2 : K) * a * b = 0 := by
      linear_combination -h1' - h2'
    exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hb hzero
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have herase0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have herase2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
  · exact hij rfl
  · rw [herase0, Finset.prod_pair (by decide)] at hi
    rw [herase1, Finset.prod_pair (by decide)] at hj
    exact hpair (hz 0) (hz 1) hi hj
  · rw [herase0, Finset.prod_pair (by decide), mul_comm] at hi
    rw [herase2, Finset.prod_pair (by decide)] at hj
    exact hpair (hz 0) (hz 2) hi hj
  · rw [herase1, Finset.prod_pair (by decide)] at hi
    rw [herase0, Finset.prod_pair (by decide)] at hj
    exact hpair (hz 1) (hz 0) hi hj
  · exact hij rfl
  · rw [herase1, Finset.prod_pair (by decide), mul_comm] at hi
    rw [herase2, Finset.prod_pair (by decide), mul_comm] at hj
    exact hpair (hz 1) (hz 2) hi hj
  · rw [herase2, Finset.prod_pair (by decide)] at hi
    rw [herase0, Finset.prod_pair (by decide), mul_comm] at hj
    exact hpair (hz 2) (hz 0) hi hj
  · rw [herase2, Finset.prod_pair (by decide), mul_comm] at hi
    rw [herase1, Finset.prod_pair (by decide), mul_comm] at hj
    exact hpair (hz 2) (hz 1) hi hj
  · exact hij rfl

/-- **Two-Root Single-`(-1)` Residue Impossibility (`twoRoot_minus_one_impossible`)**:
for `d = 2` and nonzero `z : Fin 2 → K`, no index `i : Fin 2` can have
`∏ m ≠ i, (1 - z_m / z_i) = 1` (i.e., `α_i = -1`), since `1 - z_m / z_i = 1` forces `z_m = 0`. -/
theorem twoRoot_minus_one_impossible {K : Type*} [Field K]
    {z : Fin 2 → K} (hz : ∀ j : Fin 2, z j ≠ 0)
    {i : Fin 2}
    (hi : (∏ m ∈ Finset.univ.erase i, (1 - z m / z i)) = 1) :
    False := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rcases hfin2 i with rfl | rfl
  · rw [herase0, Finset.prod_singleton] at hi
    have hdiv : z 1 / z 0 = 0 := by linear_combination -hi
    exact hz 1 ((div_eq_zero_iff.mp hdiv).resolve_right (hz 0))
  · rw [herase1, Finset.prod_singleton] at hi
    have hdiv : z 0 / z 1 = 0 := by linear_combination -hi
    exact hz 0 ((div_eq_zero_iff.mp hdiv).resolve_right (hz 1))

private theorem linearRootFactor_pow_coeff {K : Type*} [CommRing K] (z : K) :
    ∀ n : ℕ,
      (linearRootFactor z ^ n).coeff 0 = 1 ∧
        (linearRootFactor z ^ n).coeff 1 = -(n : K) * z
  | 0 => by
    rw [pow_zero]
    refine ⟨Polynomial.coeff_one_zero, ?_⟩
    rw [← Polynomial.C_1, Polynomial.coeff_C]
    simp
  | n + 1 => by
    obtain ⟨hcZero, hcOne⟩ := linearRootFactor_pow_coeff z n
    rw [pow_succ']
    have honeCoeff : (1 : Polynomial K).coeff 1 = 0 := by
      rw [← Polynomial.C_1, Polynomial.coeff_C]
      simp
    have hlinZero : (linearRootFactor z).coeff 0 = 1 := by
      unfold linearRootFactor
      rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_zero, mul_zero, sub_zero]
    have hlinOne : (linearRootFactor z).coeff 1 = -z := by
      unfold linearRootFactor
      rw [Polynomial.coeff_sub, honeCoeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_one, mul_one, zero_sub]
    constructor
    · rw [Polynomial.mul_coeff_zero, hlinZero, hcZero, mul_one]
    · have hanti : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
      rw [Polynomial.coeff_mul, hanti, Finset.sum_pair (by decide)]
      dsimp
      rw [hlinZero, hlinOne, hcZero, hcOne]
      push_cast; ring

/-- **Linear-Coefficient Single-Active-Root Wronskian Obstruction
(`wronskian_singleActiveRoot_sum_zero_impossible`)**:
in any Wronskian polynomial identity
`C aLeft * gBar * (hTilde - 1) = X * (C bPos * gBar.derivative * hTilde - C cRight * hTilde.derivative * gBar)`
with `hTilde.eval 0 = 1` and `aLeft + cRight = 0`, `gBar` cannot have the single-active-root form
`C cLead * (1 - z * X) ^ gam` with `1 ≤ gam`, `bPos ≠ 0`, `cLead ≠ 0`, and `z ≠ 0` in
characteristic zero. -/
theorem wronskian_singleActiveRoot_sum_zero_impossible {K : Type*} [Field K] [CharZero K]
    {aLeft bPos cRight cLead z : K} {gam : ℕ} {hTilde : Polynomial K}
    (hsum : aLeft + cRight = 0) (hbPos : bPos ≠ 0) (hcLead : cLead ≠ 0) (hz : z ≠ 0)
    (hgam : 1 ≤ gam) (hhZero : hTilde.eval 0 = 1)
    (hw :
      Polynomial.C aLeft * (Polynomial.C cLead * linearRootFactor z ^ gam) * (hTilde - 1) =
        Polynomial.X *
          (Polynomial.C bPos * (Polynomial.C cLead * linearRootFactor z ^ gam).derivative * hTilde -
            Polynomial.C cRight * hTilde.derivative *
              (Polynomial.C cLead * linearRootFactor z ^ gam))) :
    False := by
  let gBar : Polynomial K := Polynomial.C cLead * linearRootFactor z ^ gam
  change Polynomial.C aLeft * gBar * (hTilde - 1) =
    Polynomial.X *
      (Polynomial.C bPos * gBar.derivative * hTilde -
        Polynomial.C cRight * hTilde.derivative * gBar) at hw
  have hhCoeffZero : hTilde.coeff 0 = 1 := by
    rwa [← Polynomial.coeff_zero_eq_eval_zero] at hhZero
  have honeCoeff : (1 : Polynomial K).coeff 1 = 0 := by
    rw [← Polynomial.C_1, Polynomial.coeff_C]
    simp
  obtain ⟨hpowZero, hpowOne⟩ := linearRootFactor_pow_coeff z gam
  have hgZero : gBar.coeff 0 = cLead := by
    dsimp [gBar]; rw [Polynomial.coeff_C_mul, hpowZero, mul_one]
  have hgOne : gBar.coeff 1 = -(cLead * (gam : K) * z) := by
    dsimp [gBar]; rw [Polynomial.coeff_C_mul, hpowOne]; ring
  have hanti : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have hlhs : (Polynomial.C aLeft * gBar * (hTilde - 1)).coeff 1 =
      aLeft * cLead * hTilde.coeff 1 := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul, hanti,
      Finset.sum_pair (by decide)]
    dsimp
    rw [hgZero, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
      hhCoeffZero, sub_self, mul_zero, add_zero, honeCoeff, sub_zero, ← mul_assoc]
  have hrhs :
      (Polynomial.X *
        (Polynomial.C bPos * gBar.derivative * hTilde -
          Polynomial.C cRight * hTilde.derivative * gBar)).coeff 1 =
        -(bPos * cLead * (gam : K) * z) - cRight * cLead * hTilde.coeff 1 := by
    rw [mul_comm Polynomial.X, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_mul_X,
      Polynomial.coeff_sub, mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one, mul_one,
      hhCoeffZero, hgZero, hgOne]
    ring
  have hcEq := congrArg (fun P : Polynomial K => P.coeff 1) hw
  rw [hlhs, hrhs] at hcEq
  have hprodZero : bPos * cLead * (gam : K) * z = 0 := by
    linear_combination hcEq - cLead * hTilde.coeff 1 * hsum
  have hgamNe : (gam : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hbPos hcLead) hgamNe) hz hprodZero

/-- **Quantum Nonvanishing-Bracket Diophantine Obstruction
(`quantum_nonvanishing_bracket_diophantine_obstruction`)**:
let `P, Q ∈ FractionalWeyl l K` (`1 ≤ l`) satisfy `[Q, P] = Q * P - P * Q = 1`, and let `(ρ', σ')`
satisfy `0 < ρ'` and `0 < ρ' + σ'`. If the `(ρ', l * σ')`-valuations of `P` and `Q` have form
`v(P) = m * valC` and `v(Q) = n * valC` (`2 ≤ m`, `2 ≤ n`, `1 ≤ vInt`, `1 ≤ cNum`,
`valC = ρ' * (l * vInt - cNum) + l * σ' * vInt`), and the top commutator symbol
`fracCommSymbol l (ℓ(Q)) (ℓ(P))` is **nonzero**, then:
1. `(m + n) * valC = l * (ρ' + σ')` and `fracCommSymbol l (ℓ(Q)) (ℓ(P)) = 1`;
2. `∃ kInt ≥ 1, kInt * ((m + n) * vInt - 1) = m * cNum ∨ kInt * ((m + n) * vInt - 1) = n * cNum`;
3. `vInt < cNum`. -/
theorem quantum_nonvanishing_bracket_diophantine_obstruction
    {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l)
    {P Q : FractionalWeyl l K} (hcomm : Q * P - P * Q = 1)
    {ρPrime σPrime m n vInt cNum : ℤ}
    (hρ : 0 < ρPrime) (hsum : 0 < ρPrime + σPrime)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 1 ≤ vInt) (hc : 1 ≤ cNum)
    (hvP : vWeight ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl P) =
      m * (ρPrime * ((l : ℤ) * vInt - cNum) + (l : ℤ) * σPrime * vInt))
    (hvQ : vWeight ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl Q) =
      n * (ρPrime * ((l : ℤ) * vInt - cNum) + (l : ℤ) * σPrime * vInt))
    (hnonvan :
      fracCommSymbol l
        (leadForm ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl Q))
        (leadForm ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl P)) ≠ 0) :
    let valC := ρPrime * ((l : ℤ) * vInt - cNum) + (l : ℤ) * σPrime * vInt
    (m + n) * valC = (l : ℤ) * (ρPrime + σPrime) ∧
      fracCommSymbol l
        (leadForm ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl Q))
        (leadForm ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl P)) = monom 0 0 1 ∧
      (∃ kInt : ℤ, 1 ≤ kInt ∧
        (kInt * ((m + n) * vInt - 1) = m * cNum ∨
         kInt * ((m + n) * vInt - 1) = n * cNum)) ∧
      vInt < cNum := by
  let σL : ℤ := (l : ℤ) * σPrime
  let valC : ℤ := ρPrime * ((l : ℤ) * vInt - cNum) + σL * vInt
  let W : ℤ :=
    vWeight ρPrime σL (fracSymbol l hl Q) + vWeight ρPrime σL (fracSymbol l hl P) -
      (l : ℤ) * (ρPrime + σPrime)
  obtain ⟨hsupp_le, htop_eq⟩ := fracSymbol_comm_top hl hsum Q P
  rw [hcomm, fracSymbol_one] at hsupp_le htop_eq
  have h00_mem : ((0 : ℤ), (0 : ℕ)) ∈ (monom 0 0 (1 : K)).coeff.support := by
    rw [Finsupp.mem_support_iff, coeff_monom_same]
    exact one_ne_zero
  have h0_le_W : 0 ≤ W := by
    have hw := hsupp_le (0, 0) h00_mem
    unfold weight at hw
    dsimp [W, σL] at hw ⊢
    linarith
  have hW_eq_zero : W = 0 := by
    by_contra hW_ne
    have hW_pos : 0 < W := by omega
    have hhom0 : homogPart ρPrime σL W (monom 0 0 (1 : K)) = 0 := by
      refine homogPart_eq_zero_of_lt fun r hr => ?_
      have hrc := Finsupp.mem_support_iff.mp hr
      rw [coeff_monom] at hrc
      have heq : ((0 : ℤ), (0 : ℕ)) = r := by by_contra hne; simp [hne] at hrc
      rw [← heq]
      unfold weight; dsimp; omega
    dsimp [W, σL] at hhom0
    rw [hhom0] at htop_eq
    exact hnonvan htop_eq.symm
  have hval_sum : (m + n) * valC = (l : ℤ) * (ρPrime + σPrime) := by
    have hW_def : W = (m + n) * valC - (l : ℤ) * (ρPrime + σPrime) := by
      dsimp [W, σL, valC] at hvP hvQ ⊢
      linarith
    linarith
  have hcomm_eq_one :
      fracCommSymbol l
        (leadForm ρPrime σL (fracSymbol l hl Q))
        (leadForm ρPrime σL (fracSymbol l hl P)) = monom 0 0 1 := by
    have hhom_self : homogPart ρPrime σL 0 (monom 0 0 (1 : K)) = monom 0 0 1 := by
      refine homogPart_eq_self_of_isWeightedHomog fun r hr => ?_
      have hrc := Finsupp.mem_support_iff.mp hr
      rw [coeff_monom] at hrc
      have heq : ((0 : ℤ), (0 : ℕ)) = r := by by_contra hne; simp [hne] at hrc
      rw [← heq]; unfold weight; simp
    have ht : homogPart ρPrime σL W (monom 0 0 (1 : K)) =
        fracCommSymbol l
          (leadForm ρPrime σL (fracSymbol l hl Q))
          (leadForm ρPrime σL (fracSymbol l hl P)) := htop_eq
    rw [hW_eq_zero, hhom_self] at ht
    exact ht.symm
  -- Extract `(0, 0)` from `fracCommSymbol l (leadForm Q) (leadForm P)` to prove `p.2 = 0 ∨ q.2 = 0`!
  have h00_in_comm :
      ((0 : ℤ), (0 : ℕ)) ∈
        (fracCommSymbol l
          (leadForm ρPrime σL (fracSymbol l hl Q))
          (leadForm ρPrime σL (fracSymbol l hl P))).coeff.support := by
    rwa [hcomm_eq_one]
  have hrc := Finsupp.mem_support_iff.mp h00_in_comm
  unfold fracCommSymbol at hrc
  rw [coeff_smul] at hrc
  have hmul :
      ((0 : ℤ), (0 : ℕ)) ∈
        (monom (1 - (l : ℤ)) 0 (1 : K) *
          laurentBracket
            (leadForm ρPrime σL (fracSymbol l hl Q))
            (leadForm ρPrime σL (fracSymbol l hl P))).coeff.support :=
    Finsupp.mem_support_iff.mpr fun h0 => hrc (by rw [h0, mul_zero])
  obtain ⟨u, hu, r, hr, hsum_pt, -⟩ := exists_add_of_mem_support_mul hmul
  have huc := Finsupp.mem_support_iff.mp hu
  rw [coeff_monom] at huc
  have hu_eq : (1 - (l : ℤ), (0 : ℕ)) = u := by by_contra hne; simp [hne] at huc
  obtain ⟨q, hq, p, hp, hj, hr_eq, -⟩ := exists_pair_of_mem_support_laurentBracket hr
  have hy_zero : q.2 + p.2 - 1 = 0 := by
    have h2 := congrArg Prod.snd hsum_pt
    rw [← hu_eq, ← hr_eq] at h2
    simpa using h2
  have hpq_y : p.2 = 0 ∨ q.2 = 0 := by omega
  have hrel_base :
      ((m + n) * vInt - 1) * ((l : ℤ) * (ρPrime + σPrime)) = (m + n) * cNum * ρPrime := by
    have hval_expand : valC = (l : ℤ) * vInt * (ρPrime + σPrime) - ρPrime * cNum := by
      dsimp [valC, σL]; ring
    linear_combination hval_sum - (m + n) * hval_expand
  have hdioph :
      ∃ kInt : ℤ, 1 ≤ kInt ∧
        (kInt * ((m + n) * vInt - 1) = m * cNum ∨
         kInt * ((m + n) * vInt - 1) = n * cNum) := by
    rcases hpq_y with hp0 | hq0
    · have hwp := leadForm_isWeightedHomog ρPrime σL (fracSymbol l hl P) p hp
      unfold weight at hwp
      dsimp only [σL] at hwp
      rw [hp0, hvP, Int.natCast_zero, mul_zero, add_zero] at hwp
      change ρPrime * p.1 = m * valC at hwp
      have heq_p : p.1 * ((m + n) * vInt - 1) = m * cNum := by
        apply mul_left_cancel₀ (show (m + n) * ρPrime ≠ 0 by nlinarith)
        linear_combination
          ((m + n) * vInt - 1) * (m + n) * hwp +
          ((m + n) * vInt - 1) * m * hval_sum +
          m * hrel_base
      have hp_pos : 1 ≤ p.1 := by
        have hpos_rhs : 0 < m * cNum := mul_pos (by omega) (by omega)
        have hpos_den : 0 < (m + n) * vInt - 1 := by nlinarith
        nlinarith
      exact ⟨p.1, hp_pos, Or.inl heq_p⟩
    · have hwq := leadForm_isWeightedHomog ρPrime σL (fracSymbol l hl Q) q hq
      unfold weight at hwq
      dsimp only [σL] at hwq
      rw [hq0, hvQ, Int.natCast_zero, mul_zero, add_zero] at hwq
      change ρPrime * q.1 = n * valC at hwq
      have heq_q : q.1 * ((m + n) * vInt - 1) = n * cNum := by
        apply mul_left_cancel₀ (show (m + n) * ρPrime ≠ 0 by nlinarith)
        linear_combination
          ((m + n) * vInt - 1) * (m + n) * hwq +
          ((m + n) * vInt - 1) * n * hval_sum +
          n * hrel_base
      have hq_pos : 1 ≤ q.1 := by
        have hpos_rhs : 0 < n * cNum := mul_pos (by omega) (by omega)
        have hpos_den : 0 < (m + n) * vInt - 1 := by nlinarith
        nlinarith
      exact ⟨q.1, hq_pos, Or.inr heq_q⟩
  have hv_lt_c : vInt < cNum := by
    rcases hdioph with ⟨kInt, hk_ge, hcase⟩
    have hden_ge_m : m * vInt + 1 ≤ (m + n) * vInt - 1 := by nlinarith
    have hden_ge_n : n * vInt + 1 ≤ (m + n) * vInt - 1 := by nlinarith
    rcases hcase with hmc | hnc
    · have h1 : m * vInt + 1 ≤ kInt * ((m + n) * vInt - 1) := by nlinarith
      nlinarith
    · have h1 : n * vInt + 1 ≤ kInt * ((m + n) * vInt - 1) := by nlinarith
      nlinarith
  exact ⟨hval_sum, hcomm_eq_one, hdioph, hv_lt_c⟩

/-- Contrapositive vanishing criterion (`quantum_comm_symbol_eq_zero_of_defect_le`):
whenever `cNum ≤ vInt`, `[Q, P] = 1` forces `fracCommSymbol l (ℓ(Q)) (ℓ(P)) = 0` unconditionally
for all `m, n ≥ 2`. -/
theorem quantum_comm_symbol_eq_zero_of_defect_le
    {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l)
    {P Q : FractionalWeyl l K} (hcomm : Q * P - P * Q = 1)
    {ρPrime σPrime m n vInt cNum : ℤ}
    (hρ : 0 < ρPrime) (hsum : 0 < ρPrime + σPrime)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 1 ≤ vInt) (hc : 1 ≤ cNum)
    (hle : cNum ≤ vInt)
    (hvP : vWeight ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl P) =
      m * (ρPrime * ((l : ℤ) * vInt - cNum) + (l : ℤ) * σPrime * vInt))
    (hvQ : vWeight ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl Q) =
      n * (ρPrime * ((l : ℤ) * vInt - cNum) + (l : ℤ) * σPrime * vInt)) :
    fracCommSymbol l
      (leadForm ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl Q))
      (leadForm ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl P)) = 0 := by
  by_contra hnonvan
  obtain ⟨-, -, -, hlt⟩ :=
    quantum_nonvanishing_bracket_diophantine_obstruction hl hcomm hρ hsum hm hn hv hc hvP hvQ
      hnonvan
  omega

end MultiRootWronskianAndNonvanishingObstruction

end TruthMines.DixmierConjecture
