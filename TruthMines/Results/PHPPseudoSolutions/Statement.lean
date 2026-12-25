module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Algebraic Pseudo-Solutions, Search Trees, and PHP Restrictions

Definitions matching Jan Krajíček, *Extended Nullstellensatz proof systems*, Proceedings of the
American Mathematical Society 152(11) (2024), 4881–4892 (`arXiv:2301.10617v3`), Sections 3–4
(Definition 3.1, Theorem 3.2, Problem 3.5, Definition 4.2, Problem 4.4), as also restated in
*Pseudo-solutions of polynomial systems and the lower bound problem for $\mathrm{AC}^0[p]$-Frege
systems* (`arXiv:2609.35927v2`, September 2026), Sections 1 and 3–4 (Definitions 3.1 and 4.3).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PHPPseudoSolutions

open scoped BigOperators Classical

/-- Variables $x_{ij}$ of the negated pigeonhole principle $\neg\mathcal{PHP}_n$:
pigeons $i \in [n + 1]$ and holes $j \in [n]$. -/
abbrev PHPVar (n : ℕ) : Type :=
  Fin (n + 1) × Fin n

/-- The $\mathbb{F}_p$-subspace $\mathbb{F}_p^{\le d}[V]$ of polynomials of total degree at most `d`. -/
noncomputable def lowDegSubmodule (V : Type) (p d : ℕ) :
    Submodule (ZMod p) (MvPolynomial V (ZMod p)) where
  carrier := { g : MvPolynomial V (ZMod p) | g.totalDegree ≤ d }
  add_mem' {g h} hg hh := (MvPolynomial.totalDegree_add g h).trans (max_le hg hh)
  zero_mem' := by simp
  smul_mem' c {g} hg := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul (MvPolynomial.C c) g).trans ?_
    simpa [MvPolynomial.totalDegree_C] using hg

/-- Polynomials over $\mathbb{F}_p$ (`ZMod p`) in variables `V` of total degree at most `d`,
denoting Krajíček's vector space $\mathbb{F}_p^{\le d}[V]$ ($S(n, d)$ when $V = \mathrm{PHPVar}\,n$). -/
abbrev LowDegPoly (V : Type) (p d : ℕ) : Type :=
  lowDegSubmodule V p d

/-- Monomials in variables `V` of total degree at most `d`. -/
abbrev BoundedMonom (V : Type) (d : ℕ) : Type :=
  { m : V →₀ ℕ // (m.sum fun _ e => e) ≤ d }

private lemma single_le_finsupp_sum {V : Type} (m : V →₀ ℕ) (v : V) :
    m v ≤ m.sum (fun _ e => e) := by
  by_cases hv : v ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
  · rw [Finsupp.notMem_support_iff.mp hv]
    exact Nat.zero_le _

instance boundedMonom_finite (V : Type) [Finite V] (d : ℕ) : Finite (BoundedMonom V d) := by
  refine Finite.of_injective
    (fun (m : BoundedMonom V d) (v : V) =>
      (⟨m.1 v, Nat.lt_succ_of_le ((single_le_finsupp_sum m.1 v).trans m.2)⟩ : Fin (d + 1))) ?_
  intro m₁ m₂ h
  ext v
  exact Fin.mk.inj (congrFun h v)

instance lowDegPoly_finite (V : Type) [Finite V] (p d : ℕ) [NeZero p] :
    Finite (LowDegPoly V p d) := by
  refine Finite.of_injective
    (fun (g : LowDegPoly V p d) (m : BoundedMonom V d) => g.1.coeff m.1) ?_
  intro g₁ g₂ h
  ext m
  by_cases hm : (m.sum fun _ e => e) ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have h1 : m ∉ g₁.1.support := fun hmem =>
      hm ((MvPolynomial.le_totalDegree hmem).trans g₁.2)
    have h2 : m ∉ g₂.1.support := fun hmem =>
      hm ((MvPolynomial.le_totalDegree hmem).trans g₂.2)
    rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

noncomputable instance lowDegPoly_fintype (V : Type) [Finite V] (p d : ℕ) [NeZero p] :
    Fintype (LowDegPoly V p d) :=
  Fintype.ofFinite _

/-- Constant polynomial $a \in \mathbb{F}_p$ inside $\mathbb{F}_p^{\le d}[V]$. -/
noncomputable def constLowDeg {V : Type} {p d : ℕ} (a : ZMod p) : LowDegPoly V p d :=
  ⟨MvPolynomial.C a, by
    show (MvPolynomial.C a).totalDegree ≤ d
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le d⟩

/-- A degree-$d$ $\mathcal{F}$-design $\omega : \mathbb{F}_p^{\le d}[V] \to \mathbb{F}_p$
(Krajíček, *Proc. AMS* 2024, Section 3 & `arXiv:2609.35927v2`, Definition 3.1(1)–(2)):
1. $\omega(a) = a$ for all $a \in \mathbb{F}_p$,
2. $\omega(g + h) = \omega(g) + \omega(h)$ for all $g, h \in \mathbb{F}_p^{\le d}[V]$,
3. $\omega(f g) = 0$ whenever $f \in \mathcal{F}$, $g \in \mathbb{F}_p^{\le d}[V]$, and $\deg(f g) \le d$. -/
structure IsDesign {V : Type} {p : ℕ} (F : Set (MvPolynomial V (ZMod p))) (d : ℕ)
    (ω : LowDegPoly V p d → ZMod p) : Prop where
  map_const : ∀ a : ZMod p, ω (constLowDeg a) = a
  map_add : ∀ g h : LowDegPoly V p d, ω (g + h) = ω g + ω h
  map_axiom_mul : ∀ f ∈ F, ∀ g : LowDegPoly V p d,
    ∀ hfg : (f * g.1).totalDegree ≤ d, ω ⟨f * g.1, hfg⟩ = 0

/-- A conflict pair $(g, g') \in (\mathbb{F}_p^{\le d}[V])^2$ for $\omega$:
$\deg(g g') \le d$ and $\omega(g) \cdot \omega(g') \ne \omega(g g')$
(Krajíček, *Proc. AMS* 2024, Section 3 & `arXiv:2609.35927v2`, Section 3). -/
def IsConflictPair {V : Type} {p d : ℕ} (ω : LowDegPoly V p d → ZMod p)
    (pair : LowDegPoly V p d × LowDegPoly V p d) : Prop :=
  ∃ h : (pair.1.1 * pair.2.1).totalDegree ≤ d,
    ω pair.1 * ω pair.2 ≠ ω ⟨pair.1.1 * pair.2.1, h⟩

/-- A $p$-ary algebraic search tree querying polynomials in $\mathbb{F}_p^{\le d}[V]$ with leaf
labels in `α` (Krajíček, *Proc. AMS* 2024, Section 3). -/
inductive SearchTree (V : Type) (p d : ℕ) (α : Type) : Type
  | leaf (label : α) : SearchTree V p d α
  | node (query : LowDegPoly V p d) (branch : ZMod p → SearchTree V p d α) : SearchTree V p d α

namespace SearchTree

/-- Maximum root-to-leaf edge count of a $p$-ary search tree. -/
def height {V : Type} {p d : ℕ} [NeZero p] {α : Type} : SearchTree V p d α → ℕ
  | leaf _ => 0
  | node _ br => 1 + Finset.univ.sup (fun a : ZMod p => (br a).height)

/-- Evaluation $T(\omega)$ of a search tree on a map $\omega : \mathbb{F}_p^{\le d}[V] \to \mathbb{F}_p$. -/
def eval {V : Type} {p d : ℕ} {α : Type} (T : SearchTree V p d α)
    (ω : LowDegPoly V p d → ZMod p) : α :=
  match T with
  | leaf x => x
  | node q br => (br (ω q)).eval ω

end SearchTree

/-- Uniform set-distribution conflict-pair failure probability
$\mathrm{Prob}_{\omega \in \Omega}[T(\omega)\text{ is not a conflict pair for }\omega]$
(`arXiv:2301.10617v3`, Definition 3.1 & Problem 4.4). -/
noncomputable def conflictFailProb {V : Type} [Finite V] {p d : ℕ} [NeZero p]
    (Ω : Finset (LowDegPoly V p d → ZMod p))
    (T : SearchTree V p d (LowDegPoly V p d × LowDegPoly V p d)) : ℚ :=
  ((Ω.filter (fun ω => ¬ IsConflictPair ω (T.eval ω))).card : ℚ) / (Ω.card : ℚ)

/-- A $(d, e, \gamma)$-pseudo-solution of $\mathcal{F}$ (Krajíček, *Proc. AMS* 2024, Definition 3.1 &
`arXiv:2609.35927v2`, Definition 3.1): a nonempty finite set $\Omega$ of degree-$d$ $\mathcal{F}$-designs
such that every $(d, e)$-tree fails to find a conflict pair with uniform probability at least $\gamma$. -/
def IsPseudoSolution {V : Type} [Finite V] {p : ℕ} [NeZero p]
    (F : Set (MvPolynomial V (ZMod p))) (d e : ℕ) (γ : ℚ)
    (Ω : Finset (LowDegPoly V p d → ZMod p)) : Prop :=
  Ω.Nonempty ∧
  (∀ ω ∈ Ω, IsDesign F d ω) ∧
  ∀ T : SearchTree V p d (LowDegPoly V p d × LowDegPoly V p d),
    T.height ≤ e → γ ≤ conflictFailProb Ω T

/-- Restriction of a map $\omega : \mathbb{F}_p^{\le d}[V] \to \mathbb{F}_p$ to lower degree $d_0 \le d$. -/
def restrictDesignDegree {V : Type} {p d₀ d : ℕ} (hd : d₀ ≤ d)
    (ω : LowDegPoly V p d → ZMod p) : LowDegPoly V p d₀ → ZMod p :=
  fun g => ω ⟨g.1, g.2.trans hd⟩

/-- Negated pigeonhole polynomial system $\neg\mathcal{PHP}$ over arbitrary finite pigeon type `P`
and hole type `H` (Krajíček `arXiv:2609.35927v2`, Section 1 & Section 4):
- $x_{i_1 j} x_{i_2 j}$ for $i_1 \ne i_2 \in P$, $j \in H$;
- $x_{i j_1} x_{i j_2}$ for $i \in P$, $j_1 \ne j_2 \in H$;
- $1 - \sum_{j \in H} x_{i j}$ for $i \in P$;
- $x_{i j}^2 - x_{i j}$ for $(i, j) \in P \times H$. -/
def negPHPSystemOn (P H : Type) [Fintype H] (p : ℕ) :
    Set (MvPolynomial (P × H) (ZMod p)) :=
  { f | ∃ i₁ i₂ : P, ∃ j : H, i₁ ≠ i₂ ∧ f = MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j) } ∪
  { f | ∃ i : P, ∃ j₁ j₂ : H, j₁ ≠ j₂ ∧ f = MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂) } ∪
  { f | ∃ i : P, f = 1 - ∑ j : H, MvPolynomial.X (i, j) } ∪
  { f | ∃ v : P × H, f = MvPolynomial.X v ^ 2 - MvPolynomial.X v }

/-- The standard negated pigeonhole system $\neg\mathcal{PHP}_n$ on $[n + 1]$ pigeons and $[n]$ holes. -/
def negPHPSystem (n p : ℕ) : Set (MvPolynomial (PHPVar n) (ZMod p)) :=
  negPHPSystemOn (Fin (n + 1)) (Fin n) p

/-- A partial injective restriction $\rho : \subseteq [n + 1] \to [n]$
(Krajíček, *Proc. AMS* 2024, Section 4 & `arXiv:2609.35927v2`, Section 4). -/
@[ext]
structure PHPRestriction (n : ℕ) : Type where
  assign : Fin (n + 1) → Option (Fin n)
  inj : ∀ i₁ i₂ : Fin (n + 1), ∀ j : Fin n,
    assign i₁ = some j → assign i₂ = some j → i₁ = i₂
  deriving DecidableEq

instance phpRestriction_finite (n : ℕ) : Finite (PHPRestriction n) :=
  Finite.of_injective PHPRestriction.assign (fun _ _ h => PHPRestriction.ext h)

noncomputable instance phpRestriction_fintype (n : ℕ) : Fintype (PHPRestriction n) :=
  Fintype.ofFinite _

lemma totalDegree_X_le_one_ring {R V : Type} [CommRing R] (x : V) :
    (MvPolynomial.X (R := R) x).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le (fun s hs => ?_)
  by_cases h : Finsupp.single x 1 = s
  · subst h; simp
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hs
    simp [h] at hs

lemma totalDegree_aeval_le_of_le_one {R V W : Type} [CommRing R] [Fintype V]
    (σ : V → MvPolynomial W R) (hσ : ∀ v : V, (σ v).totalDegree ≤ 1)
    (g : MvPolynomial V R) :
    (MvPolynomial.aeval σ g).totalDegree ≤ g.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum g.support _).trans ?_
  refine Finset.sup_le (fun m hm => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hsum :
      (∑ x : V, ((σ x) ^ (m x)).totalDegree) ≤ ∑ x : V, m x := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simpa using Nat.mul_le_mul_left (m x) (hσ x)
  have hsupp : (∑ x : V, m x) = m.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hsum.trans (by rw [hsupp]; exact MvPolynomial.le_totalDegree hm)

namespace PHPRestriction

/-- Unassigned pigeons $D^\rho = [n + 1] \setminus \mathrm{dom}(\rho)$. -/
def unassignedPigeons {n : ℕ} (ρ : PHPRestriction n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => ρ.assign i = none)

/-- Unassigned holes $R^\rho = [n] \setminus \mathrm{rng}(\rho)$. -/
def unassignedHoles {n : ℕ} (ρ : PHPRestriction n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ∀ i : Fin (n + 1), ρ.assign i ≠ some j)

/-- Number of remaining holes $n_\rho = |R^\rho| = n - |\rho|$. -/
def nRho {n : ℕ} (ρ : PHPRestriction n) : ℕ :=
  ρ.unassignedHoles.card

/-- Unassigned variable type $D^\rho \times R^\rho$ of the restricted system $(\neg\mathcal{PHP}_n)^\rho$. -/
abbrev RestrictedVar {n : ℕ} (ρ : PHPRestriction n) : Type :=
  { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons } ×
  { j : Fin n // j ∈ ρ.unassignedHoles }

instance restrictedVar_finite {n : ℕ} (ρ : PHPRestriction n) : Finite ρ.RestrictedVar :=
  Finite.of_injective (fun x : ρ.RestrictedVar => (x.1.1, x.2.1)) (by
    intro a b h
    cases a; cases b
    cases Prod.mk.inj h
    congr <;> exact Subtype.ext (by assumption))

/-- Variable substitution $x_{ij}^\rho$ into $\mathbb{F}_p[D^\rho \times R^\rho]$
(Krajíček `arXiv:2609.35927v2`, Section 4):
- $1$ if $i \in \mathrm{dom}(\rho)$ and $\rho(i) = j$,
- $0$ if $i \in \mathrm{dom}(\rho)$ and $\rho(i) \ne j$, or $j \in \mathrm{rng}(\rho)$ and $\rho^{-1}(j) \ne i$,
- $x_{ij}$ if $(i, j) \in D^\rho \times R^\rho$. -/
noncomputable def substVar {n : ℕ} (ρ : PHPRestriction n) (p : ℕ) (v : PHPVar n) :
    MvPolynomial ρ.RestrictedVar (ZMod p) :=
  if ρ.assign v.1 = some v.2 then
    1
  else if hi : v.1 ∈ ρ.unassignedPigeons then
    if hj : v.2 ∈ ρ.unassignedHoles then
      MvPolynomial.X (⟨v.1, hi⟩, ⟨v.2, hj⟩)
    else
      0
  else
    0

/-- Polynomial restriction homomorphism $g \mapsto g^\rho : \mathbb{F}_p[\mathrm{Var}(\neg\mathcal{PHP}_n)]
\to \mathbb{F}_p[D^\rho \times R^\rho]$. -/
noncomputable def restrictPoly {n : ℕ} (ρ : PHPRestriction n) (p : ℕ) :
    MvPolynomial (PHPVar n) (ZMod p) →ₐ[ZMod p] MvPolynomial ρ.RestrictedVar (ZMod p) :=
  MvPolynomial.aeval (ρ.substVar p)

lemma totalDegree_substVar_le_one {n : ℕ} (ρ : PHPRestriction n) (p : ℕ) (v : PHPVar n) :
    (ρ.substVar p v).totalDegree ≤ 1 := by
  unfold substVar
  split_ifs
  · simp
  · exact totalDegree_X_le_one_ring _
  · simp
  · simp

lemma totalDegree_restrictPoly_le {n : ℕ} (ρ : PHPRestriction n) (p : ℕ)
    (g : MvPolynomial (PHPVar n) (ZMod p)) :
    (ρ.restrictPoly p g).totalDegree ≤ g.totalDegree :=
  totalDegree_aeval_le_of_le_one (ρ.substVar p) (ρ.totalDegree_substVar_le_one p) g

/-- Restriction $g \mapsto g^\rho$ as an $\mathbb{F}_p$-linear map $S(n, d) \to S(n, d)^\rho$. -/
noncomputable def restrictLowDeg {n : ℕ} (ρ : PHPRestriction n) (p d : ℕ)
    (g : LowDegPoly (PHPVar n) p d) : LowDegPoly ρ.RestrictedVar p d :=
  ⟨ρ.restrictPoly p g.1, (ρ.totalDegree_restrictPoly_le p g.1).trans g.2⟩

/-- The restricted polynomial system $(\neg\mathcal{PHP}_n)^\rho$ on $D^\rho \times R^\rho$. -/
def restrictedSystem {n : ℕ} (ρ : PHPRestriction n) (p : ℕ) :
    Set (MvPolynomial ρ.RestrictedVar (ZMod p)) :=
  negPHPSystemOn { i : Fin (n + 1) // i ∈ ρ.unassignedPigeons }
    { j : Fin n // j ∈ ρ.unassignedHoles } p

/-- Lifting $\omega = (\rho, L)$ to $S(n, d)$ by $\omega(g) := L(g^\rho)$
(Krajíček, *Proc. AMS* 2024, Definition 4.2(2) & `arXiv:2609.35927v2`, Definition 4.3(2)). -/
noncomputable def liftDesign {n : ℕ} (ρ : PHPRestriction n) {p d : ℕ}
    (L : LowDegPoly ρ.RestrictedVar p d → ZMod p) :
    LowDegPoly (PHPVar n) p d → ZMod p :=
  fun g => L (ρ.restrictLowDeg p d g)

end PHPRestriction

/-- Partial injective restrictions $\rho$ leaving $n_\rho = m$ unassigned holes
(recovering $\mathsf{Res}(n, d)$ of `arXiv:2609.35927v2` at $m = 2d$, and covering both even and
odd $n_\rho = \lfloor n^\epsilon \rfloor$ in *Proc. AMS* 2024, Definition 4.2). -/
noncomputable def ResWithHoles (n m : ℕ) : Finset (PHPRestriction n) :=
  Finset.univ.filter (fun ρ => ρ.nRho = m)

/-- The finite set $\mathsf{Des}(n, d)^\rho$ of all degree-$d$ designs on $(\neg\mathcal{PHP}_n)^\rho$. -/
noncomputable def DesRhoSet {n : ℕ} (p d : ℕ) [NeZero p] (ρ : PHPRestriction n) :
    Finset (LowDegPoly ρ.RestrictedVar p d → ZMod p) :=
  letI : Finite ρ.RestrictedVar := PHPRestriction.restrictedVar_finite ρ
  letI : Fintype (LowDegPoly ρ.RestrictedVar p d → ZMod p) := Fintype.ofFinite _
  Finset.univ.filter (fun L => IsDesign (ρ.restrictedSystem p) d L)

/-- The pair sample space $\{ (\rho, L) \mid n_\rho = m,\; L \in \mathsf{Des}(n, d)^\rho \}$
parameterized by arbitrary remaining-hole count $n_\rho = m$ (covering arbitrary even or odd
$n_\rho = \lfloor n^\epsilon \rfloor$ in *Proc. AMS* 2024, Definition 4.2, and $m = 2d$ in
`arXiv:2609.35927v2`, Definition 4.3). -/
noncomputable def OmegaPairWithHoles (n p m d : ℕ) [NeZero p] :
    Finset (Σ ρ : PHPRestriction n, (LowDegPoly ρ.RestrictedVar p d → ZMod p)) :=
  (ResWithHoles n m).sigma (fun ρ => DesRhoSet p d ρ)

/-- The distinct-map candidate pseudo-solution set $\Omega(n, m, d) \subseteq \mathsf{Des}(n, d)$
with $n_\rho = m$ remaining holes (recovering $\Omega(n, d)$ of `arXiv:2609.35927v2`, Definition 4.3
at $m = 2d$, and $\Omega_{n, \epsilon}$ of *Proc. AMS* 2024, Definition 4.2). -/
noncomputable def OmegaWithHoles (n p m d : ℕ) [NeZero p] :
    Finset (LowDegPoly (PHPVar n) p d → ZMod p) :=
  (OmegaPairWithHoles n p m d).image (fun s => s.1.liftDesign s.2)

/-- Restriction of $\Omega(n, m, d)$ from degree $d$ (e.g. $d = \lfloor m / 2 \rfloor$) to query
degree $d_0 \le d$ (`Problem 3.5` / `Problem 4.4` of *Proc. AMS* 2024, covering both even and odd
$m = \lfloor n^\epsilon \rfloor$, and recovering restricted $\Omega(n, d)$ at $m = 2d$). -/
noncomputable def OmegaRestrictedWithHoles (n p m d₀ d : ℕ) [NeZero p] (hd : d₀ ≤ d) :
    Finset (LowDegPoly (PHPVar n) p d₀ → ZMod p) :=
  (OmegaWithHoles n p m d).image (restrictDesignDegree hd)

/-- Exact finite-`n` all-primes pseudo-solution threshold on `OmegaRestrictedWithHoles`. -/
def Claim.not_isPseudoSolution_omegaRestrictedWithHoles_all_primes : Prop :=
  ∀ (n p m d₀ d e S : ℕ) [Fact p.Prime],
    2 ≤ d₀ → ∀ (hd : d₀ ≤ d), 2 * d ≤ m → m ≤ n → 1 ≤ S →
    Nat.clog 2 S + 3 ≤ m → Nat.clog 2 S + Nat.clog 2 n + 3 ≤ e →
    (OmegaRestrictedWithHoles n p m d₀ d hd).Nonempty ∧
    (∀ ω ∈ OmegaRestrictedWithHoles n p m d₀ d hd, IsDesign (negPHPSystem n p) d₀ ω) ∧
    ¬ IsPseudoSolution (negPHPSystem n p) d₀ e ((1 : ℚ) / (S : ℚ))
        (OmegaRestrictedWithHoles n p m d₀ d hd)

/-- Exact finite-`n` odd-prime pseudo-solution threshold on `OmegaRestrictedWithHoles`. -/
def Claim.not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime : Prop :=
  ∀ (n p m d₀ d e S : ℕ) [Fact p.Prime],
    3 ≤ p → 2 ≤ d₀ → ∀ (hd : d₀ ≤ d), 2 * d ≤ m → m ≤ n → 1 ≤ S →
    2 * Nat.clog 2 S + 10 ≤ 3 * m → 2 * Nat.clog 2 S + 3 * Nat.clog 2 n + 10 ≤ 3 * e →
    (OmegaRestrictedWithHoles n p m d₀ d hd).Nonempty ∧
    (∀ ω ∈ OmegaRestrictedWithHoles n p m d₀ d hd, IsDesign (negPHPSystem n p) d₀ ω) ∧
    ¬ IsPseudoSolution (negPHPSystem n p) d₀ e ((1 : ℚ) / (S : ℚ))
        (OmegaRestrictedWithHoles n p m d₀ d hd)

/-- Negative resolution of Krajíček (2024) Problem 4.4 Question 1 (Problem 3.5) for all odd primes. -/
def Claim.refute_krajicek_2024_problem_4_4_odd_prime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
    ∀ (m d : ℕ → ℕ),
      (∃ N₀, ∀ n ≥ N₀, 2 * d n ≤ m n ∧ m n ≤ n) →
      (∀ M : ℕ, ∃ N₀, ∀ n ≥ N₀, M * Nat.clog 2 n ≤ d n) →
      ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
        ∀ (d₀ e : ℕ → ℕ) (hdd : ∀ n, d₀ n ≤ d n),
          (∃ N₀, ∀ n ≥ N₀, 2 ≤ d₀ n) →
          (∃ N₀, ∀ n ≥ N₀, (69 * r * Nat.log 2 n) / 100 ≤ e n) →
          ∃ N₀ : ℕ, ∀ n ≥ N₀,
            (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)).Nonempty ∧
            (∀ ω ∈ OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n),
              IsDesign (negPHPSystem n p) (d₀ n) ω) ∧
            ¬ IsPseudoSolution (negPHPSystem n p) (d₀ n) (e n)
                ((1 : ℚ) / ((n : ℚ) ^ r))
                (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n))

/-- Refutation of Krajíček (2024) Problem 4.4 Question 2 in the equal-exponent sub-regime for odd primes. -/
def Claim.refute_krajicek_2024_question_2_equal_exponent_odd_prime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
    ∀ (L m d₀ d e : ℕ → ℕ) (hdd : ∀ n, d₀ n ≤ d n),
      (∃ N₀, ∀ n ≥ N₀, 2 ≤ d₀ n ∧ 2 * d n ≤ m n ∧ m n ≤ n) →
      (∃ N₀, ∀ n ≥ N₀, L n ≤ m n) →
      (∃ N₀, ∀ n ≥ N₀, L n ≤ e n) →
      (∃ N₀, ∀ n ≥ N₀, 3 * Nat.clog 2 n + 10 ≤ L n) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)).Nonempty ∧
        (∀ ω ∈ OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n),
          IsDesign (negPHPSystem n p) (d₀ n) ω) ∧
        ¬ IsPseudoSolution (negPHPSystem n p) (d₀ n) (e n)
            ((1 : ℚ) / ((2 : ℚ) ^ (L n)))
            (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n))

/-- All-primes Extended Nullstellensatz and subexponential pseudo-solution obstruction. -/
def Claim.not_isPseudoSolution_ens_and_subexp_all_primes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∀ (S m d₀ d e : ℕ → ℕ) (hdd : ∀ n, d₀ n ≤ d n),
      (∃ N₀, ∀ n ≥ N₀, 1 ≤ S n) →
      (∃ N₀, ∀ n ≥ N₀, 2 ≤ d₀ n ∧ 2 * d n ≤ m n ∧ m n ≤ n) →
      (∃ N₀, ∀ n ≥ N₀, Nat.clog 2 (S n) + 3 ≤ m n) →
      (∃ N₀, ∀ n ≥ N₀, Nat.clog 2 (S n) + Nat.clog 2 n + 3 ≤ e n) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)).Nonempty ∧
        (∀ ω ∈ OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n),
          IsDesign (negPHPSystem n p) (d₀ n) ω) ∧
        ¬ IsPseudoSolution (negPHPSystem n p) (d₀ n) (e n)
            ((1 : ℚ) / (S n : ℚ))
            (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n))

end TruthMines.Results.PHPPseudoSolutions
