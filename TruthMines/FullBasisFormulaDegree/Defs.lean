module

public import Mathlib.Data.ZMod.Basic
public import TruthMines.Core.Probability.ProbabilisticPolynomials

/-!
# Full-Binary-Basis (`B₂`) Boolean Formulas, Depth-3 Parity-of-AND Sums, and `𝔽₂` Correlation

Core definitions and exact identities for full-binary-basis Boolean formulas (`B2Formula n`),
depth-3 `SUM ∘ MOD₂ ∘ AND` real-weighted parity approximations (`ParitySumApprox n`), and
low-degree `𝔽₂`-polynomial Walsh correlation (`f2PolyCorrelation`).

* `B2Formula n`: Boolean formulas on `n` variables over the complete binary basis
  `B₂ = {op : Bool → Bool → Bool}` of all `16` binary Boolean gates (including `XOR`, `XNOR`,
  `AND`, `OR`, `NAND`, `NOR`, implications, and projections), with leaf literals `lit i pos`
  and constants `const b`.
* `B2Formula.size`: total number of leaves.
* `B2Formula.neg`: leaf-preserving formula negation (`F.neg.size = F.size`,
  `F.neg.eval x = !(F.eval x)`).
* `B2Formula.poly`: exact ring polynomial representation over any commutative ring `R` of total
  degree at most `F.size`.
* `ParitySumApprox n`: deterministic depth-3 `SUM ∘ MOD₂ ∘ AND` representation
  `x ↦ ∑_k w_k (-1)^{q_k(x)}` where each `q_k ∈ (ZMod 2)[X₀, …, X_{n-1}]` has bounded total
  degree (bottom `AND` fan-in).
* `f2PolyCorrelation f q`: normalized Walsh correlation
  `|𝔼_{x ∈ {0,1}^n} [(-1)^{f(x)} (-1)^{q(x)}]|` between a Boolean function `f` and an
  `𝔽₂`-polynomial `q`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.FullBasisFormulaDegree

open MvPolynomial Finset Classical
open TruthMines.Core.ProbabilisticPolynomials

/-! ### Full-binary-basis (`B₂`) Boolean formulas -/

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

lemma size_pos (F : B2Formula n) : 0 < F.size := by
  induction F with
  | lit => simp [size]
  | const => simp [size]
  | gate _ F G ihF _ => simp [size]; omega

/-- Leaf-preserving negation of a `B₂`-formula by complementing either the leaf or top gate. -/
def neg : B2Formula n → B2Formula n
  | lit i pos => lit i (!pos)
  | const b => const (!b)
  | gate op F G => gate (fun u v => !(op u v)) F G

@[simp]
lemma eval_neg (F : B2Formula n) (x : Fin n → Bool) : F.neg.eval x = !(F.eval x) := by
  cases F with
  | lit i pos => cases pos <;> simp [neg, eval]
  | const b => simp [neg, eval]
  | gate op F G => simp [neg, eval]

@[simp]
lemma size_neg (F : B2Formula n) : F.neg.size = F.size := by
  cases F <;> rfl

/-- Exact bilinear ring interpolant of an arbitrary binary gate `op : Bool → Bool → Bool`. -/
def gatePoly {K : Type} [CommRing K] (op : Bool → Bool → Bool) (p q : K) : K :=
  (1 - p) * (1 - q) * bit K (op false false) +
  (1 - p) * q * bit K (op false true) +
  p * (1 - q) * bit K (op true false) +
  p * q * bit K (op true true)

lemma map_gatePoly {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (op : Bool → Bool → Bool) (p q : K) :
    φ (gatePoly op p q) = gatePoly op (φ p) (φ q) := by
  have hbit : ∀ b : Bool, φ (bit K b) = bit L b := by
    intro b; cases b <;> simp [bit]
  simp [gatePoly, hbit]

lemma gatePoly_bit {R : Type} [CommRing R] (op : Bool → Bool → Bool) (a b : Bool) :
    gatePoly op (bit R a) (bit R b) = bit R (op a b) := by
  cases a <;> cases b <;> simp [gatePoly, bit]

lemma totalDegree_gatePoly_le {σ R : Type} [CommRing R] (op : Bool → Bool → Bool)
    (P Q : MvPolynomial σ R) :
    (gatePoly op P Q).totalDegree ≤ P.totalDegree + Q.totalDegree := by
  have h1P : (1 - P).totalDegree ≤ P.totalDegree :=
    (totalDegree_sub _ _).trans (max_le (by simp) le_rfl)
  have h1Q : (1 - Q).totalDegree ≤ Q.totalDegree :=
    (totalDegree_sub _ _).trans (max_le (by simp) le_rfl)
  have hterm : ∀ (A B : MvPolynomial σ R) (b : Bool),
      A.totalDegree ≤ P.totalDegree → B.totalDegree ≤ Q.totalDegree →
      (A * B * C (bit R b)).totalDegree ≤ P.totalDegree + Q.totalDegree := by
    intro A B b hA hB
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add hA hB)
  unfold gatePoly
  have hb00 : bit (MvPolynomial σ R) (op false false) = C (bit R (op false false)) := by
    cases op false false <;> simp [bit]
  have hb01 : bit (MvPolynomial σ R) (op false true) = C (bit R (op false true)) := by
    cases op false true <;> simp [bit]
  have hb10 : bit (MvPolynomial σ R) (op true false) = C (bit R (op true false)) := by
    cases op true false <;> simp [bit]
  have hb11 : bit (MvPolynomial σ R) (op true true) = C (bit R (op true true)) := by
    cases op true true <;> simp [bit]
  rw [hb00, hb01, hb10, hb11]
  refine (totalDegree_add _ _).trans (max_le ?_ (hterm P Q _ le_rfl le_rfl))
  refine (totalDegree_add _ _).trans (max_le ?_ (hterm P (1 - Q) _ le_rfl h1Q))
  exact (totalDegree_add _ _).trans (max_le (hterm (1 - P) (1 - Q) _ h1P h1Q)
    (hterm (1 - P) Q _ h1P le_rfl))

/-- Exact polynomial representation of a `B₂`-formula over any commutative ring `R`. -/
noncomputable def poly (R : Type) [CommRing R] : B2Formula n → MvPolynomial (Fin n) R
  | lit i pos => if pos then X i else 1 - X i
  | const b => C (bit R b)
  | gate op F G => gatePoly op (poly R F) (poly R G)

lemma eval_poly {R : Type} [CommRing R] (F : B2Formula n) (x : Fin n → Bool) :
    MvPolynomial.eval (fun i => bit R (x i)) (F.poly R) = bit R (F.eval x) := by
  induction F with
  | lit i pos => cases pos <;> simp [poly, eval, bit_not]
  | const b => simp [poly, eval]
  | gate op F G ihF ihG =>
    simp only [poly, eval, map_gatePoly, ihF, ihG, gatePoly_bit]

lemma totalDegree_poly_le {R : Type} [CommRing R] (F : B2Formula n) :
    (F.poly R).totalDegree ≤ F.size := by
  induction F with
  | lit i pos =>
    cases pos
    · simp only [poly, size]
      exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le' i))
    · simpa [poly, size] using totalDegree_X_le' (R := R) i
  | const b => simp [poly, size, totalDegree_C]
  | gate op F G ihF ihG =>
    simp only [poly, size]
    exact (totalDegree_gatePoly_le op _ _).trans (Nat.add_le_add ihF ihG)

/-- Every `B₂`-formula has an exact deterministic probabilistic polynomial of degree `≤ F.size`. -/
lemma exact_probPoly {R : Type} [CommRing R] (F : B2Formula n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P : ProbPoly R n, P.Computes F.eval ε ∧ P.degree ≤ F.size :=
  ⟨ProbPoly.ofPoly (F.poly R), ProbPoly.ofPoly_computes _ _ F.eval_poly hε,
    by rw [ProbPoly.ofPoly_degree]; exact F.totalDegree_poly_le⟩

/-- List of leaf subformulas of a `B₂`-formula. -/
def leaves : B2Formula n → List (B2Formula n)
  | lit i p => [lit i p]
  | const b => [const b]
  | gate _ F G => leaves F ++ leaves G

lemma length_leaves (F : B2Formula n) : F.leaves.length = F.size := by
  induction F <;> simp_all [leaves, size]

lemma size_of_mem_leaves (F : B2Formula n) : ∀ G ∈ F.leaves, G.size = 1 := by
  induction F with
  | lit i p => simp [leaves, size]
  | const b => simp [leaves, size]
  | gate _ F G ihF ihG =>
    intro H hH
    simp only [leaves, List.mem_append] at hH
    rcases hH with hH | hH
    · exact ihF H hH
    · exact ihG H hH

lemma eval_congr_leaves (F : B2Formula n) (x x' : Fin n → Bool)
    (h : ∀ G ∈ F.leaves, G.eval x = G.eval x') : F.eval x = F.eval x' := by
  induction F with
  | lit i p => exact h _ (by simp [leaves])
  | const b => rfl
  | gate op F G ihF ihG =>
    simp only [eval]
    rw [ihF (fun G' hG' => h G' (by simp [leaves, hG'])),
      ihG (fun G' hG' => h G' (by simp [leaves, hG']))]

end B2Formula

/-! ### Characters, depth-3 `SUM ∘ MOD₂ ∘ AND` parity sums, and `𝔽₂`-polynomial Walsh correlation -/

/-- Real `{±1}` character encoding of `Bool`: `false ↦ +1`, `true ↦ -1`, i.e. `(-1)^b`. -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

/-- Real `{±1}` additive character of `ZMod 2`: `0 ↦ +1`, `1 ↦ -1`. -/
def zmod2Sign (z : ZMod 2) : ℝ := if z.val = 0 then 1 else -1

@[simp] lemma boolSign_false : boolSign false = 1 := rfl
@[simp] lemma boolSign_true : boolSign true = -1 := rfl

lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_eq_one_sub_two_bit (b : Bool) : boolSign b = 1 - 2 * bit ℝ b := by
  cases b <;> norm_num [boolSign, bit]

@[simp] lemma zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

lemma zmod2Sign_one : zmod2Sign 1 = -1 := rfl

lemma zmod2Sign_bit (b : Bool) : zmod2Sign (bit (ZMod 2) b) = boolSign b := by
  cases b <;> rfl

lemma zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  have ha : a.val < 2 := a.val_lt
  have hb : b.val < 2 := b.val_lt
  simp only [zmod2Sign, ZMod.val_add]
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with ha' | ha' <;>
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with hb' | hb' <;>
    simp [ha', hb']

lemma zmod2Sign_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, zmod2Sign (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, zmod2Sign_add, ih]

lemma abs_zmod2Sign (z : ZMod 2) : |zmod2Sign z| = 1 := by
  by_cases hz : z.val = 0 <;> simp [zmod2Sign, hz]

/-- A real linear combination of `m` parity-of-AND (`MOD₂ ∘ AND`) polynomial characters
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

/-- `{0, 1}`-scale evaluation `(1 - A.eval x) / 2`. -/
noncomputable def evalZeroOne (A : ParitySumApprox n) (x : Fin n → Bool) : ℝ :=
  (1 - A.eval x) / 2

/-- Maximum bottom `𝔽₂`-polynomial total degree (`AND` fan-in) across all `m` terms. -/
noncomputable def maxDegree (A : ParitySumApprox n) : ℕ :=
  Finset.univ.sup fun k => (A.poly k).totalDegree

/-- Total `ℓ₁` weight `∑_k |weight_k|` of the top `SUM` gate. -/
noncomputable def l1Weight (A : ParitySumApprox n) : ℝ :=
  ∑ k : Fin A.m, |A.weight k|

/-- Uniform `{±1}`-scale approximation error at most `ε` across all `x ∈ {0, 1}^n`. -/
def Approximates (A : ParitySumApprox n) (f : (Fin n → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ x : Fin n → Bool, |A.eval x - boolSign (f x)| ≤ ε

lemma approximates_zeroOne {A : ParitySumApprox n} {f : (Fin n → Bool) → Bool} {ε : ℝ}
    (h : A.Approximates f ε) (x : Fin n → Bool) :
    |A.evalZeroOne x - bit ℝ (f x)| ≤ ε / 2 := by
  have hdiff : A.evalZeroOne x - bit ℝ (f x) = -(A.eval x - boolSign (f x)) / 2 := by
    unfold evalZeroOne
    rw [boolSign_eq_one_sub_two_bit]
    ring
  rw [hdiff, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
  exact div_le_div_of_nonneg_right (h x) (by norm_num)

end ParitySumApprox

/-- Normalized Walsh correlation `|𝔼_{x ∈ {0, 1}^n}[(-1)^{f(x)} (-1)^{q(x)}]|` between a Boolean
function `f` and an `𝔽₂`-polynomial `q`. -/
noncomputable def f2PolyCorrelation {n : ℕ} (f : (Fin n → Bool) → Bool)
    (q : MvPolynomial (Fin n) (ZMod 2)) : ℝ :=
  |(∑ x : Fin n → Bool,
      boolSign (f x) * zmod2Sign (MvPolynomial.eval (fun i => bit (ZMod 2) (x i)) q)) /
    (2 ^ n : ℝ)|

end TruthMines.FullBasisFormulaDegree
