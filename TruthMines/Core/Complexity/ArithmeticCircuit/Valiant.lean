module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Composition
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Valiant's exact arithmetic classes

The class VP uses formal polynomials and the existing division-free DAG.
VNP is an exponential Boolean sum of a VP verifier. Projections substitute
one variable or field scalar for each old variable; their realization on
the native circuit does not increase the arithmetic gate count.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Valiant

open MvPolynomial
open scoped BigOperators Classical

/-- Polynomial boundedness of a natural-valued resource function. -/
def PolyBound (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ n, f n ≤ (n + 2)^e

namespace PolyBound

theorem of_le {f g : ℕ → ℕ} (hg : PolyBound g) (h : ∀ n, f n ≤ g n) : PolyBound f :=
  let ⟨e, he⟩ := hg
  ⟨e, fun n => (h n).trans (he n)⟩

theorem const (c : ℕ) : PolyBound (fun _ => c) := by
  refine ⟨c, fun n => ?_⟩
  calc
    c ≤ 2^c := (Nat.lt_two_pow_self c).le
    _ ≤ (n+2)^c := Nat.pow_le_pow_left (by omega) _

theorem index : PolyBound id := ⟨1, by intro n; simp⟩

theorem add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun n => ?_⟩
  have ha' := (ha n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_left a b))
  have hb' := (hb n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_right a b))
  calc
    f n + g n ≤ 2 * (n+2)^max a b := by omega
    _ ≤ (n+2) * (n+2)^max a b := Nat.mul_le_mul_right _ (by omega)
    _ = (n+2)^(max a b + 1) := by rw [pow_succ, mul_comm]

theorem mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun n => by rw [pow_add]; exact Nat.mul_le_mul (ha n) (hb n)⟩

theorem comp {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f (g n)) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg.add (const 2)
  refine ⟨b*a, fun n => ?_⟩
  rw [pow_mul]
  exact (ha (g n)).trans (Nat.pow_le_pow_left (hb n) a)

theorem pair {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => Nat.pair (f n) (g n)) := by
  have h := (hf.add hg).add (const 1)
  refine (h.mul h).of_le fun n => ?_
  calc
    _ ≤ (max (f n) (g n) + 1)^2 := (Nat.pair_lt_max_add_one_sq _ _).le
    _ ≤ (f n + g n + 1)^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := pow_two _

end PolyBound

universe u v w
variable {K : Type u} [Field K]

/-- A polynomial family with finite, possibly varying variable types. -/
structure Family (K : Type u) [Field K] where
  vars : ℕ → Type v
  [finiteVars : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) K

attribute [instance] Family.finiteVars

/-- Exact polynomial-size division-free circuits, with polynomially bounded
number of variables and output degree. -/
def VP (f : Family K) : Prop :=
  PolyBound (fun n => Fintype.card (f.vars n)) ∧ PolyBound (fun n => (f.poly n).totalDegree) ∧
    ∃ C : ∀ n, ArithmeticCircuit K (f.vars n),
      (∀ n, (C n).eval = f.poly n) ∧ PolyBound (fun n => (C n).size)

/-- A scalar/variable substitution on formal polynomials. -/
noncomputable def project {V W : Type*} (σ : V → W ⊕ K) :
    MvPolynomial V K →ₐ[K] MvPolynomial W K :=
  bind₁ (fun v => Sum.elim X C (σ v))

@[simp] theorem project_X {V W : Type*} (σ : V → W ⊕ K) (x : V) :
    project σ (X x) = Sum.elim X C (σ x) := by simp [project]

@[simp] theorem project_C {V W : Type*} (σ : V → W ⊕ K) (c : K) :
    project σ (C c) = C c := by simp [project]

theorem project_degree {V W : Type*} (σ : V → W ⊕ K) (p : MvPolynomial V K) :
    (project σ p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  have hv (x : V) : (Sum.elim X C (σ x) : MvPolynomial W K).totalDegree ≤ 1 := by
    cases σ x <;> simp
  have hdegree : (project σ (monomial a (p.coeff a))).totalDegree ≤
      ∑ x ∈ a.support, a x := by
    rw [project, ← aeval_eq_bind₁, aeval_monomial, Finsupp.prod, algebraMap_eq]
    calc
      _ ≤ (C (p.coeff a) : MvPolynomial W K).totalDegree +
          (∏ x ∈ a.support, Sum.elim X C (σ x) ^ a x).totalDegree := totalDegree_mul _ _
      _ ≤ ∑ x ∈ a.support, a x := by
        rw [totalDegree_C, zero_add]
        refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        exact (totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (a x) (hv x))
  exact hdegree.trans (le_totalDegree ha)

/-- Substitution compiles into the native DAG by replacing only its leaves. -/
noncomputable def projectCircuit {V W : Type*} (σ : V → W ⊕ K)
    (C₀ : ArithmeticCircuit K V) : ArithmeticCircuit K W :=
  ((MultiCircuit.ofLeaves σ).splice C₀.toMulti).toSingle ()

@[simp] theorem projectCircuit_size {V W : Type*} (σ : V → W ⊕ K)
    (C₀ : ArithmeticCircuit K V) : (projectCircuit σ C₀).size = C₀.size := by
  simp [projectCircuit]

@[simp] theorem projectCircuit_eval {V W : Type*} (σ : V → W ⊕ K)
    (C₀ : ArithmeticCircuit K V) : (projectCircuit σ C₀).eval = project σ C₀.eval := by
  simp only [projectCircuit, MultiCircuit.eval_toSingle, MultiCircuit.eval_splice,
    ArithmeticCircuit.eval_toMulti, project]
  have h : (MultiCircuit.ofLeaves σ : MultiCircuit K W V).eval =
      fun v => Sum.elim X C (σ v) := funext (MultiCircuit.eval_ofLeaves σ)
  rw [h]

theorem project_rename {V W : Type*} (e : V → W) (p : MvPolynomial V K) :
    project (fun v => Sum.inl (e v)) p = rename e p := by
  rw [project, rename_eq_aeval, aeval_eq_bind₁]
  rfl

theorem project_comp {V W Z : Type*} (σ : V → W ⊕ K) (τ : W → Z ⊕ K)
    (p : MvPolynomial V K) :
    project τ (project σ p) = project (fun x => Sum.elim τ Sum.inr (σ x)) p := by
  unfold project
  rw [bind₁_bind₁]
  have h : (fun i => bind₁ (fun v => Sum.elim X C (τ v)) (Sum.elim X C (σ i))) =
      fun i => Sum.elim X C (Sum.elim τ Sum.inr (σ i)) := by
    funext v
    cases σ v <;> simp
  rw [h]

/-- A polynomial projection reduction between families. Variable cardinality
of the receiving family is required to be polynomial, as in the definition
of a p-family; the index of the supplying family is polynomially bounded. -/
def PProjects (f : Family.{u,v} K) (g : Family.{u,w} K) : Prop :=
  PolyBound (fun n => Fintype.card (f.vars n)) ∧
    ∃ r : ℕ → ℕ, PolyBound r ∧
      ∃ σ : ∀ n, g.vars (r n) → f.vars n ⊕ K,
        ∀ n, project (σ n) (g.poly (r n)) = f.poly n

theorem VP.of_projection {f : Family.{u,v} K} {g : Family.{u,w} K}
    (hg : VP g) (h : PProjects f g) : VP f := by
  obtain ⟨hf, r, hr, σ, he⟩ := h
  obtain ⟨_, hd, C₀, hc, hb⟩ := hg
  refine ⟨hf, (hd.comp hr).of_le (fun n => ?_), fun n => projectCircuit (σ n) (C₀ (r n)),
    fun n => ?_, (hb.comp hr).of_le (fun n => by simp)⟩
  · rw [← he]
    exact project_degree _ _
  · rw [projectCircuit_eval, hc, he]

/-- Evaluate all witness bits while retaining the formal input variables. -/
noncomputable def booleanEval {V : Type*} {r : ℕ} (z : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) K →ₐ[K] MvPolynomial V K :=
  project (Sum.elim Sum.inl (fun i => Sum.inr (if z i then 1 else 0)))

/-- Valiant's exponential Boolean summation. -/
noncomputable def booleanSum {V : Type*} {r : ℕ} (p : MvPolynomial (V ⊕ Fin r) K) :
    MvPolynomial V K :=
  ∑ z : Fin r → Bool, booleanEval z p

theorem booleanSum_degree {V : Type*} {r : ℕ} (p : MvPolynomial (V ⊕ Fin r) K) :
    (booleanSum p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro z _
  exact project_degree _ _

/-- The genuine witness extension of a polynomial family. -/
def verifierFamily (f : Family K) (r : ℕ → ℕ)
    (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) K) : Family K where
  vars n := f.vars n ⊕ Fin (r n)
  poly := g

/-- VNP consists of Boolean sums of exact VP verifiers. -/
def VNP (f : Family K) : Prop :=
  ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) K),
    VP (verifierFamily f r g) ∧ ∀ n, booleanSum (g n) = f.poly n

theorem VNP.varBound {f : Family K} (h : VNP f) :
    PolyBound (fun n => Fintype.card (f.vars n)) := by
  obtain ⟨r, g, hv, he⟩ := h
  exact hv.1.of_le fun n => by simp only [verifierFamily, Fintype.card_sum, Fintype.card_fin]; omega

theorem VNP.degreeBound {f : Family K} (h : VNP f) :
    PolyBound (fun n => (f.poly n).totalDegree) := by
  obtain ⟨r, g, hv, he⟩ := h
  exact hv.2.1.of_le fun n => by rw [← he]; exact booleanSum_degree _

theorem VP.inVNP {f : Family K} (h : VP f) : VNP f := by
  let g (n : ℕ) := rename (Sum.inl : f.vars n → f.vars n ⊕ Fin 0) (f.poly n)
  refine ⟨fun _ => 0, g, VP.of_projection h ?_, fun n => ?_⟩
  · refine ⟨h.1.of_le fun n => by simp [verifierFamily, Fintype.card_sum], id, PolyBound.index,
      fun n x => .inl (.inl x), fun n => ?_⟩
    exact project_rename _ _
  · have hz : Unique (Fin 0 → Bool) := inferInstance
    simp only [booleanSum, Finset.univ_unique, Finset.sum_singleton, g, ← project_rename]
    rw [booleanEval, project_comp]
    change project (fun x : f.vars n => Sum.inl x) (f.poly n) = f.poly n
    rw [project_rename]
    simp

end TruthMines.Core.Complexity.DivisionFree.Valiant
