module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Composition
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.SetTheory.Cardinal.Finite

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
    c ≤ 2^c := (Nat.lt_two_pow_self (n := c)).le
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

/-- This power-envelope convention is equivalent to a bound by an actual
polynomial with natural coefficients. -/
theorem iff_polynomial (f : ℕ → ℕ) :
    PolyBound f ↔ ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(Polynomial.X + Polynomial.C 2)^e, fun n => ?_⟩
    simpa using he n
  · rintro ⟨p, hp⟩
    apply of_le (g := fun n => p.eval n) _ hp
    clear hp
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simpa only [Polynomial.eval_add] using ihp.add ihq
    | monomial e c =>
      have he : PolyBound (fun n => n^e) :=
        ⟨e, fun n => Nat.pow_le_pow_left (by omega) _⟩
      simpa only [Polynomial.eval_monomial] using (const c).mul he

end PolyBound

universe u v w z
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

/-- A standard p-projection reduction between families. Only the index
function has a polynomial bound; a receiving family's variable bound is
a separate premise when invoking closure of complexity classes. -/
def PProjects (f : Family.{u,v} K) (g : Family.{u,w} K) : Prop :=
  ∃ r : ℕ → ℕ, PolyBound r ∧
    ∃ σ : ∀ n, g.vars (r n) → f.vars n ⊕ K,
      ∀ n, project (σ n) (g.poly (r n)) = f.poly n

theorem PProjects.refl (f : Family.{u,v} K) : PProjects f f := by
  refine ⟨id, PolyBound.index, fun _ x => .inl x, fun n => ?_⟩
  rw [project_rename]
  exact rename_id_apply _

theorem PProjects.trans {f : Family.{u,v} K} {g : Family.{u,w} K}
    {h : Family.{u,z} K} (hfg : PProjects f g) (hgh : PProjects g h) : PProjects f h := by
  obtain ⟨r, hr, σ, hs⟩ := hfg
  obtain ⟨t, ht, τ, hτ⟩ := hgh
  refine ⟨fun n => t (r n), ht.comp hr,
    fun n x => Sum.elim (σ n) Sum.inr (τ (r n) x), fun n => ?_⟩
  rw [← project_comp, hτ, hs]

theorem VP.of_projection {f : Family.{u,v} K} {g : Family.{u,w} K}
    (hg : VP g) (hf : PolyBound (fun n => Fintype.card (f.vars n)))
    (h : PProjects f g) : VP f := by
  obtain ⟨r, hr, σ, he⟩ := h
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
  exact hv.1.of_le fun n => Fintype.card_le_of_injective
    (Sum.inl : f.vars n → f.vars n ⊕ Fin (r n)) Sum.inl_injective

theorem VNP.degreeBound {f : Family K} (h : VNP f) :
    PolyBound (fun n => (f.poly n).totalDegree) := by
  obtain ⟨r, g, hv, he⟩ := h
  exact hv.2.1.of_le fun n => by rw [← he]; exact booleanSum_degree _

/-- Extend an input projection while leaving each witness variable unchanged. -/
def witnessProjection {V W : Type*} (r : ℕ) (σ : V → W ⊕ K) :
    V ⊕ Fin r → (W ⊕ Fin r) ⊕ K :=
  Sum.elim (fun x => Sum.elim (fun y => .inl (.inl y)) Sum.inr (σ x))
    (fun z => .inl (.inr z))

theorem booleanSum_project {V W : Type*} {r : ℕ} (σ : V → W ⊕ K)
    (p : MvPolynomial (V ⊕ Fin r) K) :
    booleanSum (project (witnessProjection r σ) p) = project σ (booleanSum p) := by
  rw [booleanSum, booleanSum, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [booleanEval, booleanEval, project_comp, project_comp]
  apply congrArg (fun π => project π p)
  funext x
  rcases x with v | z'
  · unfold witnessProjection
    cases h : σ v <;> simp [h]
  · rfl

theorem VNP.of_projection {f : Family.{u,v} K} {g : Family.{u,w} K}
    (hg : VNP g) (hf : PolyBound (fun n => Fintype.card (f.vars n)))
    (h : PProjects f g) : VNP f := by
  obtain ⟨m, hm, σ, he⟩ := h
  obtain ⟨r, p, hv, hp⟩ := hg
  let r' (n : ℕ) := r (m n)
  let q (n : ℕ) := project (witnessProjection (r' n) (σ n)) (p (m n))
  have hr : PolyBound r := hv.1.of_le fun n => by
    have hc : Fintype.card (Fin (r n)) ≤ Fintype.card ((verifierFamily g r p).vars n) :=
      Fintype.card_le_of_injective
        (Sum.inr : Fin (r n) → (verifierFamily g r p).vars n) Sum.inr_injective
    simpa only [Fintype.card_fin] using hc
  have hrf : PolyBound r' := hr.comp hm
  have hvars : PolyBound (fun n => Fintype.card ((verifierFamily f r' q).vars n)) := by
    refine (hf.add hrf).of_le fun n => ?_
    change Fintype.card (f.vars n ⊕ Fin (r' n)) ≤ Fintype.card (f.vars n) + r' n
    rw [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨r', q, VP.of_projection hv hvars
    ⟨m, hm, fun n => witnessProjection (r' n) (σ n), fun n => rfl⟩, fun n => ?_⟩
  change booleanSum (project (witnessProjection (r' n) (σ n)) (p (m n))) = f.poly n
  rw [booleanSum_project, hp, he]

/-- VP-completeness under the standard polynomial projections. -/
def VPComplete (g : Family.{u,v} K) : Prop :=
  VP g ∧ ∀ f : Family.{u,v} K, VP f → PProjects f g

/-- VNP-completeness under the standard polynomial projections. -/
def VNPComplete (g : Family.{u,v} K) : Prop :=
  VNP g ∧ ∀ f : Family.{u,v} K, VNP f → PProjects f g

theorem VP.inVNP {f : Family K} (h : VP f) : VNP f := by
  let g (n : ℕ) := rename (Sum.inl : f.vars n → f.vars n ⊕ Fin 0) (f.poly n)
  refine ⟨fun _ => 0, g, VP.of_projection h ?_ ?_, fun n => ?_⟩
  · exact h.1.of_le fun n => Fintype.card_le_of_injective
      (Sum.elim id Fin.elim0 : f.vars n ⊕ Fin 0 → f.vars n)
      (by intro x y hxy; rcases x with x | x
          · rcases y with y | y
            · exact congrArg Sum.inl hxy
            · exact y.elim0
          · exact x.elim0)
  · exact ⟨id, PolyBound.index, fun n x => .inl (.inl x), fun n => project_rename _ _⟩
  · have hz : Unique (Fin 0 → Bool) := inferInstance
    simp only [booleanSum, Finset.univ_unique, Finset.sum_singleton, g, ← project_rename]
    rw [booleanEval, project_comp]
    change project (fun x : f.vars n => Sum.inl x) (f.poly n) = f.poly n
    rw [project_rename]
    exact rename_id_apply _

end TruthMines.Core.Complexity.DivisionFree.Valiant
