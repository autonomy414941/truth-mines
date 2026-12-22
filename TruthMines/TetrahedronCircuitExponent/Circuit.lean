import TruthMines.Core.Complexity.ArithmeticCircuit.Accumulation
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Division-Free Arithmetic Circuits and Formal Tensor Circuit Complexity

This module applies the shared division-free arithmetic DAG and its formal-polynomial semantics
(`TruthMines.Core.Complexity.ArithmeticCircuit.Composition`) to the higher-order tensor circuit model of
Brand, Curticapean, Kaski, Li, Orzel, Seppelt, and Wang (CCC 2026, `arXiv:2602.11975`) and
Huanyi Zhou (`arXiv:2611.38525v3`, Definition 2.16):

* Leaves are labeled by input variables `v : V` or constants `c : K`.
* Internal nodes are binary arithmetic gates (`+`, `-`, `×`); intermediate gate outputs may feed
  arbitrarily many downstream gates, and internal gates need not be homogeneous or set-multilinear.
* The output of a circuit `C : ArithmeticCircuit K V` is its formal polynomial
  `C.eval : MvPolynomial V K` (not merely its induced evaluation map on `K`-points).
* For a tensor `T : (∀ i : S, A i) → K`, `coeffPoly T` is its set-multilinear formal polynomial in
  `MvPolynomial (Σ i : S, A i) K`, `circuitSize T` is the minimum number of internal binary gates
  needed to compute `coeffPoly T`, and `asymptoticCircuitSize T` is
  `limsup_{N → ∞} (circuitSize (kroneckerPower T N)) ^ (1 / N)`.
-/

set_option autoImplicit false

namespace TruthMines.TetrahedronCircuitExponent

open TruthMines.Core.Complexity.DivisionFree

open scoped BigOperators Classical
open Filter Topology

/-! ## Elementary linear, bilinear, sum, and product circuit gadgets -/

/-- Direct structural sum of `n` specified input variables in `V`. -/
def sumVarsCircuit {K V : Type*} [Zero K] (n : ℕ) (f : Fin n → V) :
    ArithmeticCircuit K V := foldInputs .add 0 n f

@[simp] lemma size_sumVarsCircuit {K V : Type*} [Zero K] (n : ℕ) (f : Fin n → V) :
    (sumVarsCircuit (K := K) n f).size = n := size_foldInputs _ _ _ _

@[simp] lemma eval_sumVarsCircuit {K V : Type*} [CommRing K] :
    (n : ℕ) → (f : Fin n → V) →
      (sumVarsCircuit (K := K) n f).eval = ∑ i : Fin n, MvPolynomial.X (f i)
  | 0, f => by simp [sumVarsCircuit]
  | n+1, f => by
      rw [sumVarsCircuit, eval_foldInputs_succ, Fin.sum_univ_castSucc]
      change (sumVarsCircuit (K := K) n (fun j => f j.castSucc)).eval + _ = _
      rw [eval_sumVarsCircuit n]

/-- Sum of all input variables in a `Fintype` `I`, using `Fintype.card I` gates. -/
noncomputable def sumCircuit (K I : Type*) [CommRing K] [Fintype I] :
    ArithmeticCircuit K I :=
  sumVarsCircuit (Fintype.card I) (Fintype.equivFin I).symm

@[simp]
lemma size_sumCircuit (K I : Type*) [CommRing K] [Fintype I] :
    (sumCircuit K I).size = Fintype.card I :=
  size_sumVarsCircuit _ _

@[simp]
lemma eval_sumCircuit (K I : Type*) [CommRing K] [Fintype I] :
    (sumCircuit K I).eval = ∑ i : I, MvPolynomial.X i := by
  dsimp [sumCircuit]
  rw [eval_sumVarsCircuit]
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl)

/-- Multi-output linear transformation `o ↦ ∑ u : U, C (M o u) * X u` using
`2 * Fintype.card O * Fintype.card U` gates. -/
noncomputable def linearMapCircuit {K U O : Type*} [CommRing K] [Fintype U] [Fintype O]
    (M : O → U → K) : MultiCircuit K U O :=
  (MultiCircuit.piConst (fun o : O => (linearFormCircuit (M o)).toMulti)).reindexOut
    (fun o => (o, ()))

@[simp]
lemma size_linearMapCircuit {K U O : Type*} [CommRing K] [Fintype U] [Fintype O]
    (M : O → U → K) :
    (linearMapCircuit M).size = 2 * Fintype.card O * Fintype.card U := by
  simp [linearMapCircuit, MultiCircuit.size_piConst, mul_comm (Fintype.card O), mul_assoc]

@[simp]
lemma eval_linearMapCircuit {K U O : Type*} [CommRing K] [Fintype U] [Fintype O]
    (M : O → U → K) (o : O) :
    (linearMapCircuit M).eval o = ∑ u : U, MvPolynomial.C (M o u) * MvPolynomial.X u := by
  simp [linearMapCircuit]

/-- Bilinear inner product of the supplied variables, in their original gate order. -/
def dotVarsCircuit {K V : Type*} [Zero K] (n : ℕ) (f g : Fin n → V) :
    ArithmeticCircuit K V := mulAddInputs n (fun i => .inl (f i)) g

@[simp] lemma size_dotVarsCircuit {K V : Type*} [Zero K] (n : ℕ) (f g : Fin n → V) :
    (dotVarsCircuit (K := K) n f g).size = 2 * n := size_mulAddInputs _ _ _

@[simp] lemma eval_dotVarsCircuit {K V : Type*} [CommRing K] (n : ℕ) (f g : Fin n → V) :
    (dotVarsCircuit (K := K) n f g).eval =
      ∑ i : Fin n, MvPolynomial.X (f i) * MvPolynomial.X (g i) := by
  simp [dotVarsCircuit]

/-- Bilinear inner product `∑ i : I, X (.inl i) * X (.inr i)` using `2 * Fintype.card I` gates. -/
noncomputable def dotProductCircuit (K I : Type*) [CommRing K] [Fintype I] :
    ArithmeticCircuit K (I ⊕ I) :=
  let e := Fintype.equivFin I
  dotVarsCircuit (Fintype.card I) (fun j => .inl (e.symm j)) (fun j => .inr (e.symm j))

@[simp]
lemma size_dotProductCircuit (K I : Type*) [CommRing K] [Fintype I] :
    (dotProductCircuit K I).size = 2 * Fintype.card I :=
  size_dotVarsCircuit _ _ _

@[simp]
lemma eval_dotProductCircuit (K I : Type*) [CommRing K] [Fintype I] :
    (dotProductCircuit K I).eval =
      ∑ i : I, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) := by
  dsimp [dotProductCircuit]
  rw [eval_dotVarsCircuit]
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl)

/-- Scaled monomial with the supplied original left-to-right order of factors. -/
def scaledProdVarsCircuit {K V : Type*} (c : K) (n : ℕ) (f : Fin n → V) :
    ArithmeticCircuit K V := foldInputs .mul c n f

@[simp] lemma size_scaledProdVarsCircuit {K V : Type*} (c : K) (n : ℕ) (f : Fin n → V) :
    (scaledProdVarsCircuit c n f).size = n := size_foldInputs _ _ _ _

@[simp] lemma eval_scaledProdVarsCircuit {K V : Type*} [CommRing K] (c : K) :
    (n : ℕ) → (f : Fin n → V) →
      (scaledProdVarsCircuit c n f).eval =
        MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X (f i)
  | 0, f => by simp [scaledProdVarsCircuit]
  | n+1, f => by
      rw [scaledProdVarsCircuit, eval_foldInputs_succ, Fin.prod_univ_castSucc]
      change (scaledProdVarsCircuit c n (fun j => f j.castSucc)).eval * _ = _
      rw [eval_scaledProdVarsCircuit c n, mul_assoc]

/-! ## Formal tensor coefficient polynomials and asymptotic circuit complexity -/

/-- Set-multilinear formal coefficient polynomial of a tensor `T : (∀ i : S, A i) → K`
(Zhou `arXiv:2611.38525v3`, Definition 2.16). -/
noncomputable def coeffPoly {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    MvPolynomial (Σ i : S, A i) K :=
  ∑ a : (∀ i, A i), MvPolynomial.C (T a) * ∏ i : S, MvPolynomial.X ⟨i, a i⟩

/-- `N`-fold Kronecker power `T^{⊗_K N}` of a tensor `T : (∀ i : S, A i) → K`. -/
def kroneckerPower {K S : Type*} [CommSemiring K] {A : S → Type*}
    (T : (∀ i, A i) → K) (N : ℕ) : (∀ i, Fin N → A i) → K :=
  fun a => ∏ l : Fin N, T (fun i => a i l)

/-- Minimum number of binary `{+, -, ×}` gates in a division-free arithmetic circuit computing the
formal polynomial `p : MvPolynomial V K`. -/
noncomputable def polyCircuitSize {K V : Type*} [CommRing K]
    (p : MvPolynomial V K) : ℕ :=
  sInf {s : ℕ | ∃ C : ArithmeticCircuit K V, C.size = s ∧ C.eval = p}

/-- Minimum division-free arithmetic circuit size `C_K(T)` computing `coeffPoly T`. -/
noncomputable def circuitSize {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) : ℕ :=
  polyCircuitSize (coeffPoly T)

/-- Normalized `N`-th root `(C_K(T^{⊗_K N}))^(1 / N)` of the division-free circuit size of the
`N`-th Kronecker power. -/
noncomputable def circuitRoot {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) (N : ℕ) : ℝ :=
  (circuitSize (kroneckerPower T N) : ℝ) ^ (1 / (N : ℝ))

/-- Asymptotic division-free arithmetic circuit size
`C̃_K(T) = limsup_{N → ∞} C_K(T^{⊗_K N})^(1 / N)` (Zhou `arXiv:2611.38525v3`, Definition 2.16). -/
noncomputable def asymptoticCircuitSize {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) : ℝ :=
  Filter.limsup (circuitRoot T) Filter.atTop

/-! ## Soundness, existence, functoriality, and boundedness of `asymptoticCircuitSize` -/

/-- Every formal multivariate polynomial is computed by some division-free arithmetic circuit
(ruling out `sInf ∅ = 0` vacuity in `polyCircuitSize`). -/
theorem exists_circuit_eval {K V : Type*} [CommRing K] (p : MvPolynomial V K) :
    ∃ C : ArithmeticCircuit K V, C.eval = p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      exact ⟨⟨0, .nil, .inr (.inl c)⟩, rfl⟩
  | add p q ihp ihq =>
      obtain ⟨Cp, hp⟩ := ihp
      obtain ⟨Cq, hq⟩ := ihq
      let P := Cp.toMulti.pair Cq.toMulti
      refine ⟨⟨P.size + 1, .snoc P.dag .add (P.outs (.inl ())) (P.outs (.inr ())),
        .inr (.inr (Fin.last P.size))⟩, ?_⟩
      dsimp [ArithmeticCircuit.eval]
      rw [evalWire_last]
      change (GateOp.add).applyPoly (P.eval (.inl ())) (P.eval (.inr ())) = p + q
      simp [P, GateOp.applyPoly, hp, hq]
  | mul_X p v ih =>
      obtain ⟨Cp, hp⟩ := ih
      dsimp [ArithmeticCircuit.eval] at hp
      refine ⟨⟨Cp.size + 1, .snoc Cp.dag .mul Cp.output (.inl v),
        .inr (.inr (Fin.last Cp.size))⟩, ?_⟩
      simp [ArithmeticCircuit.eval, GateOp.applyPoly, hp]

lemma polyCircuitSize_le_of_circuit {K V : Type*} [CommRing K]
    {p : MvPolynomial V K} (C : ArithmeticCircuit K V) (h : C.eval = p) :
    polyCircuitSize p ≤ C.size :=
  Nat.sInf_le ⟨C, rfl, h⟩

lemma exists_optimal_circuit {K V : Type*} [CommRing K] (p : MvPolynomial V K) :
    ∃ C : ArithmeticCircuit K V, C.size = polyCircuitSize p ∧ C.eval = p := by
  obtain ⟨C₀, h₀⟩ := exists_circuit_eval p
  exact Nat.sInf_mem (s := {s : ℕ | ∃ C : ArithmeticCircuit K V, C.size = s ∧ C.eval = p})
    ⟨C₀.size, C₀, rfl, h₀⟩

@[simp]
lemma polyCircuitSize_const {K V : Type*} [CommRing K] (c : K) :
    polyCircuitSize (MvPolynomial.C c : MvPolynomial V K) = 0 :=
  Nat.eq_zero_of_le_zero (polyCircuitSize_le_of_circuit ⟨0, .nil, .inr (.inl c)⟩ rfl)

@[simp]
lemma coeffPoly_zero {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] :
    coeffPoly (0 : (∀ i, A i) → K) = 0 := by
  simp [coeffPoly]

@[simp]
lemma circuitSize_zero {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] :
    circuitSize (0 : (∀ i, A i) → K) = 0 := by
  simpa [circuitSize, coeffPoly_zero] using polyCircuitSize_const (V := Σ i : S, A i) (0 : K)

/-- Substituting variables and constants at the leaves of a circuit adds zero gates. -/
lemma polyCircuitSize_bind₁_leaves {K U V : Type*} [CommRing K]
    (σ : U → V ⊕ K) (p : MvPolynomial U K) :
    polyCircuitSize
      (MvPolynomial.bind₁ (fun u => Sum.elim MvPolynomial.X MvPolynomial.C (σ u)) p) ≤
    polyCircuitSize p := by
  obtain ⟨C, hs, he⟩ := exists_optimal_circuit p
  let M := (MultiCircuit.ofLeaves σ).splice C.toMulti
  refine (polyCircuitSize_le_of_circuit (M.toSingle ()) ?_).trans ?_
  · simp only [MultiCircuit.eval_toSingle, M, MultiCircuit.eval_splice,
      ArithmeticCircuit.eval_toMulti, he]
    rw [show (MultiCircuit.ofLeaves σ).eval =
      (fun u => Sum.elim MvPolynomial.X MvPolynomial.C (σ u)) from
      funext (MultiCircuit.eval_ofLeaves σ)]
  · simp [M, hs]

lemma polyCircuitSize_rename_le {K U V : Type*} [CommRing K]
    (f : U → V) (p : MvPolynomial U K) :
    polyCircuitSize (MvPolynomial.rename f p) ≤ polyCircuitSize p := by
  have hbind :
      MvPolynomial.rename f p =
        MvPolynomial.bind₁
          (fun u => Sum.elim MvPolynomial.X MvPolynomial.C (Sum.inl (f u) : V ⊕ K)) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add q r ihq ihr => simp [ihq, ihr]
    | mul_X q u ihq => simp [ihq]
  rw [hbind]
  exact polyCircuitSize_bind₁_leaves (fun u => .inl (f u)) p

/-- Renaming variables along a bijection preserves `polyCircuitSize`. -/
lemma polyCircuitSize_renameEquiv {K U V : Type*} [CommRing K]
    (e : U ≃ V) (p : MvPolynomial U K) :
    polyCircuitSize (MvPolynomial.rename e p) = polyCircuitSize p := by
  refine le_antisymm (polyCircuitSize_rename_le e p) ?_
  have hinv : MvPolynomial.rename e.symm (MvPolynomial.rename e p) = p := by
    rw [MvPolynomial.rename_rename, e.symm_comp_self, MvPolynomial.rename_id]
    rfl
  simpa [hinv] using polyCircuitSize_rename_le e.symm (MvPolynomial.rename e p)

/-- Multiplying a formal polynomial by a scalar constant adds at most one gate. -/
lemma polyCircuitSize_C_mul_le {K V : Type*} [CommRing K]
    (c : K) (p : MvPolynomial V K) :
    polyCircuitSize (MvPolynomial.C c * p) ≤ polyCircuitSize p + 1 := by
  obtain ⟨C, hs, he⟩ := exists_optimal_circuit p
  dsimp [ArithmeticCircuit.eval] at he
  let C' : ArithmeticCircuit K V :=
    ⟨C.size + 1, .snoc C.dag .mul (.inr (.inl c)) C.output, .inr (.inr (Fin.last C.size))⟩
  refine (polyCircuitSize_le_of_circuit C' ?_).trans ?_
  · simp [C', ArithmeticCircuit.eval, GateOp.applyPoly, he]
  · simp [C', hs]

/-- Naive term-by-term circuit computing `coeffPoly T` in `(card S + 1) * ∏ i, card (A i)` gates. -/
lemma circuitSize_le_naive {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    circuitSize T ≤ (Fintype.card S + 1) * Fintype.card (∀ i, A i) := by
  let eS := Fintype.equivFin S
  let term (a : ∀ i, A i) : MultiCircuit K (Σ i : S, A i) Unit :=
    (scaledProdVarsCircuit (T a) (Fintype.card S)
      (fun j => ⟨eS.symm j, a (eS.symm j)⟩)).toMulti
  let allTerms : MultiCircuit K (Σ i : S, A i) (∀ i, A i) :=
    (MultiCircuit.piConst term).reindexOut (fun a => (a, ()))
  let total := allTerms.splice (sumCircuit K (∀ i, A i)).toMulti
  refine (polyCircuitSize_le_of_circuit (total.toSingle ()) ?_).trans ?_
  · simp only [MultiCircuit.eval_toSingle, total, MultiCircuit.eval_splice,
      ArithmeticCircuit.eval_toMulti, eval_sumCircuit, map_sum, MvPolynomial.bind₁_X_right]
    dsimp [allTerms, term]
    simp only [MultiCircuit.eval_piConst,
      ArithmeticCircuit.eval_toMulti, eval_scaledProdVarsCircuit]
    unfold coeffPoly
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact Fintype.prod_equiv eS.symm _ _ (fun _ => rfl)
  · dsimp [MultiCircuit.toSingle, total, allTerms, term]
    rw [MultiCircuit.size_splice, MultiCircuit.size_reindexOut, MultiCircuit.size_piConst,
      ArithmeticCircuit.size_toMulti, size_sumCircuit]
    simp only [ArithmeticCircuit.size_toMulti, size_scaledProdVarsCircuit, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    exact le_of_eq (by ring)

lemma circuitRoot_nonneg {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) (N : ℕ) :
    0 ≤ circuitRoot T N := by
  unfold circuitRoot
  positivity

lemma isCoboundedUnder_circuitRoot {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (circuitRoot T) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Eventually.of_forall (circuitRoot_nonneg T))

/-- `circuitRoot T N` is eventually bounded above, so `asymptoticCircuitSize T` is always the
true `limsup` in `ℝ` (never `sInf ∅`). -/
theorem isBoundedUnder_circuitRoot {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (circuitRoot T) := by
  let M : ℝ := ((Fintype.card S + 1 : ℕ) : ℝ) * ((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) + 1
  refine ⟨M, Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hnaive := circuitSize_le_naive (kroneckerPower T N)
  have hcard :
      Fintype.card (∀ i : S, Fin N → A i) = (∏ i : S, Fintype.card (A i)) ^ N := by
    simp [Fintype.card_pi, Finset.prod_pow]
  rw [hcard] at hnaive
  have hM1 : (1 : ℝ) ≤ M := by
    dsimp [M]
    linarith [show (0 : ℝ) ≤ ((Fintype.card S + 1 : ℕ) : ℝ) *
      ((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) by positivity]
  have hpow : (circuitSize (kroneckerPower T N) : ℝ) ≤ M ^ N := by
    have h1 : (circuitSize (kroneckerPower T N) : ℝ) ≤
        ((Fintype.card S + 1 : ℕ) : ℝ) *
          (((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) ^ N) := by
      exact_mod_cast hnaive
    have hbase : ((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) ≤ M := by
      dsimp [M]
      have hS1 : (1 : ℝ) ≤ ((Fintype.card S + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos (Fintype.card S)
      nlinarith [show (0 : ℝ) ≤ ((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) by positivity]
    by_cases h0 : (∏ i : S, Fintype.card (A i)) = 0
    · have hN0 : N ≠ 0 := by omega
      rw [h0, Nat.cast_zero, zero_pow hN0, mul_zero] at h1
      exact h1.trans (pow_nonneg (by linarith) N)
    · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [pow_succ']
      calc
        (circuitSize (kroneckerPower T (k + 1)) : ℝ)
            ≤ ((Fintype.card S + 1 : ℕ) : ℝ) *
                (((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) ^ (k + 1)) := h1
        _ ≤ (((Fintype.card S + 1 : ℕ) : ℝ) *
              ((∏ i : S, Fintype.card (A i) : ℕ) : ℝ)) *
              (((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) ^ k) := by ring_nf; rfl
        _ ≤ M * (M ^ k) := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hbase k)
              (by positivity) (by linarith)
            dsimp [M]
            linarith
  unfold circuitRoot
  calc
    (circuitSize (kroneckerPower T N) : ℝ) ^ (1 / (N : ℝ))
        ≤ (M ^ N) ^ (1 / (N : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = M := by
        rw [← Real.rpow_natCast_mul (by linarith), mul_one_div_cancel hNpos.ne', Real.rpow_one]

/-- Criterion for bounding `asymptoticCircuitSize T` from eventual power bounds on
`circuitSize (kroneckerPower T N)`. -/
theorem asymptoticCircuitSize_le_of_eventually_pow {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ B' : ℝ, B < B' → ∀ᶠ N : ℕ in Filter.atTop,
      (circuitSize (kroneckerPower T N) : ℝ) ≤ B' ^ N) :
    asymptoticCircuitSize T ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB' : B < B + ε := by linarith
  have hpos : 0 < B + ε := by linarith
  have hev : ∀ᶠ N : ℕ in Filter.atTop, circuitRoot T N ≤ B + ε := by
    filter_upwards [Filter.eventually_gt_atTop 0, h (B + ε) hB'] with N hN hle
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    unfold circuitRoot
    calc
      (circuitSize (kroneckerPower T N) : ℝ) ^ (1 / (N : ℝ))
          ≤ ((B + ε) ^ N) ^ (1 / (N : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = B + ε := by
          rw [← Real.rpow_natCast_mul hpos.le, mul_one_div_cancel hNr.ne', Real.rpow_one]
  exact Filter.limsup_le_of_le (isCoboundedUnder_circuitRoot T) hev

lemma asymptoticCircuitSize_nonneg {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    0 ≤ asymptoticCircuitSize T :=
  Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall (circuitRoot_nonneg T))
    (isBoundedUnder_circuitRoot T)

end TruthMines.TetrahedronCircuitExponent
