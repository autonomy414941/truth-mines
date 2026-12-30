module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.Finite.Basic
public import TruthMines.Core.Complexity.ACC.Circuit
public import TruthMines.Core.Probability.ProbabilisticPolynomials

/-!
# Razborov's polynomial approximation of `AC⁰[p]` circuits

For a prime `p`, every circuit over `NOT`, unbounded fan-in `AND`/`OR` and `MOD_p^A` gates is
approximated by a probabilistic polynomial over `ZMod p` in the sense of
`TruthMines.Core.Probability.ProbabilisticPolynomials.ProbPoly`.

A seed consists of `ℓ` subsets of the wire positions of a gate, shared by all gates.  An `OR`
gate with input polynomials `y_j` becomes `1 - ∏_t (1 - (∑_{j ∈ S_t} y_j) ^ (p - 1))`, an `AND`
gate is treated through De Morgan's law, and a `MOD_p^A` gate is the exact polynomial
`∑_{a ∈ A} (1 - (∑_j y_j - a) ^ (p - 1))`.

* `Circuit.approx`: the probabilistic polynomial of a circuit with `ℓ` tests per gate;
* `Circuit.approx_degree_le`: for `ℓ ≥ 1` its degree is at most `((p - 1) ℓ) ^ depth`;
* `Circuit.approx_computes`: for every `ℓ`, on every input it errs for at most an
  `andOrCount / 2 ^ ℓ` fraction of the seeds, where `andOrCount` is the number of `AND` and `OR`
  gates.

The degree bound needs `ℓ ≥ 1`: with `ℓ = 0` a `MOD_p^A` gate can still have degree `p - 1`, while
`((p - 1) ℓ) ^ depth` is `0` at positive depth.

## References

* A. Razborov, "Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition", *Math. Notes* **41** (1987), 333–338.
* R. Smolensky, "Algebraic methods in the theory of lower bounds for Boolean circuit complexity",
  *Proc. 19th ACM STOC* (1987), 77–82.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.ACC

open Finset MvPolynomial
open scoped Classical
open TruthMines.Core.Probability.ProbabilisticPolynomials (bit ProbPoly)

variable {p n ℓ K : ℕ}

/-- Seeds: `ℓ` independent uniformly random subsets of the wire positions `0, …, K - 1`. -/
abbrev Seed (ℓ K : ℕ) : Type := Fin ℓ → Fin K → Bool

/-- Whether the position subset `r` contains position `j`. -/
def pick (r : Fin K → Bool) (j : ℕ) : Bool :=
  if h : j < K then r ⟨j, h⟩ else false

section Algebra

variable {R : Type*} [CommRing R]

/-- Sum of the entries of `u` at the positions in `r`. -/
def rowSum (r : Fin K → Bool) {k : ℕ} (u : Fin k → R) : R :=
  ∑ j : Fin k, if pick r j then u j else 0

/-- Razborov's test product. -/
def rowProd (p : ℕ) (ω : Seed ℓ K) {k : ℕ} (u : Fin k → R) : R :=
  ∏ t : Fin ℓ, (1 - rowSum (ω t) u ^ (p - 1))

lemma map_rowSum {R' : Type*} [CommRing R'] (φ : R →+* R') (r : Fin K → Bool) {k : ℕ}
    (u : Fin k → R) : φ (rowSum r u) = rowSum r fun j => φ (u j) := by
  simp only [rowSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> simp

lemma map_rowProd {R' : Type*} [CommRing R'] (φ : R →+* R') (ω : Seed ℓ K) {k : ℕ}
    (u : Fin k → R) : φ (rowProd p ω u) = rowProd p ω fun j => φ (u j) := by
  simp [rowProd, map_prod, map_rowSum]

end Algebra

section Field

variable [Fact p.Prime]

lemma one_sub_pow_eq (a : ZMod p) : 1 - a ^ (p - 1) = if a = 0 then 1 else 0 := by
  by_cases h : a = 0
  · have hp : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
    simp [h, zero_pow hp]
  · simp [h, ZMod.pow_card_sub_one_eq_one h]

lemma rowProd_eq (ω : Seed ℓ K) {k : ℕ} (u : Fin k → ZMod p) :
    rowProd p ω u = if ∀ t, rowSum (ω t) u = 0 then 1 else 0 := by
  simp only [rowProd, one_sub_pow_eq]
  rw [Finset.prod_ite_zero]
  simp

/-- At most half of the position subsets have a vanishing selected sum of a nonzero vector. -/
lemma two_mul_card_rowSum_eq_zero_le {k : ℕ} (hk : k ≤ K) (u : Fin k → ZMod p) (hu : u ≠ 0) :
    2 * (univ.filter fun r : Fin K → Bool => rowSum r u = 0).card ≤ 2 ^ K := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
  set a : Fin K := ⟨j₀, lt_of_lt_of_le j₀.2 hk⟩ with ha
  set Z := univ.filter fun r : Fin K → Bool => rowSum r u = 0 with hZ
  let flip : (Fin K → Bool) → (Fin K → Bool) := fun r => Function.update r a (!r a)
  have hsum : ∀ r, rowSum (flip r) u = rowSum r u + if r a then -u j₀ else u j₀ := by
    intro r
    have hterm : ∀ j : Fin k, (if pick (flip r) j then u j else 0) =
        (if pick r j then u j else 0) + if j = j₀ then (if r a then -u j₀ else u j₀) else 0 := by
      intro j
      have hjK : (j : ℕ) < K := lt_of_lt_of_le j.2 hk
      by_cases hj : j = j₀
      · subst hj
        have h1 : pick (flip r) j = !r a := by simp [pick, hjK, flip, ha]
        have h2 : pick r j = r a := by simp [pick, hjK, ha]
        rw [h1, h2]
        cases r a <;> simp
      · have hne : (⟨j, hjK⟩ : Fin K) ≠ a := by
          intro h
          exact hj (Fin.ext (by simpa [ha] using congrArg Fin.val h))
        have h1 : pick (flip r) j = pick r j := by
          simp [pick, hjK, flip, Function.update_of_ne hne]
        rw [h1]
        simp [hj]
    simp only [rowSum, hterm, Finset.sum_add_distrib]
    simp
  have hflip : ∀ r ∈ Z, flip r ∉ Z := by
    intro r hr hr'
    rw [hZ, mem_filter] at hr hr'
    have := hsum r
    rw [hr.2, hr'.2, zero_add] at this
    cases h : r a
    · rw [h] at this
      exact hj₀ (by simpa using this.symm)
    · rw [h] at this
      exact hj₀ (by simpa using this.symm)
  have hinj : Function.Injective flip := by
    intro r r' h
    have hinv : ∀ q, flip (flip q) = q := by
      intro q
      funext i
      by_cases hi : i = a
      · subst hi; simp [flip]
      · simp [flip, Function.update_of_ne hi]
    rw [← hinv r, ← hinv r', h]
  have hdisj : Disjoint Z (Z.image flip) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr'
    exact hflip q hq hr
  have hcard : (Z ∪ Z.image flip).card ≤ Fintype.card (Fin K → Bool) := Finset.card_le_univ _
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj] at hcard
  have : Fintype.card (Fin K → Bool) = 2 ^ K := by simp
  omega

/-- A nonzero vector passes all `ℓ` tests of Razborov's product for at most a `2 ^ (-ℓ)` fraction
of the seeds. -/
lemma card_rowProd_ne_zero_le {k : ℕ} (hk : k ≤ K) (u : Fin k → ZMod p) (hu : u ≠ 0) :
    2 ^ ℓ * (univ.filter fun ω : Seed ℓ K => rowProd p ω u ≠ 0).card ≤
      Fintype.card (Seed ℓ K) := by
  classical
  set Z := univ.filter fun r : Fin K → Bool => rowSum r u = 0 with hZ
  have hset : (univ.filter fun ω : Seed ℓ K => rowProd p ω u ≠ 0) =
      Fintype.piFinset fun _ : Fin ℓ => Z := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hZ, rowProd_eq]
    split_ifs with h <;> simp [h]
  rw [hset, Fintype.card_piFinset_const, ← mul_pow]
  calc (2 * Z.card) ^ ℓ ≤ (2 ^ K) ^ ℓ :=
        Nat.pow_le_pow_left (two_mul_card_rowSum_eq_zero_le hk u hu) ℓ
    _ = Fintype.card (Seed ℓ K) := by simp [Seed, ← pow_mul, mul_comm]

end Field

/-! ### Razborov's polynomial gates -/

section GateAlgebra

variable {R : Type*} [CommRing R]

/-- Razborov's algebraic version of a gate with seed `ω`: `NOT` and `MOD` gates are exact, `AND`
and `OR` gates are replaced by test products.  The ring homomorphism `c` supplies constants. -/
def Gate.alg (c : ZMod p →+* R) (ω : Seed ℓ K) {s : ℕ} : Gate p n s → (Wire n s → R) → R
  | .not w, v => 1 - v w
  | .and _ ws, v => rowProd p ω fun j => 1 - v (ws j)
  | .or _ ws, v => 1 - rowProd p ω fun j => v (ws j)
  | .mod A _ ws, v => ∑ a ∈ A, (1 - ((∑ j, v (ws j)) - c a) ^ (p - 1))

lemma Gate.map_alg {R' : Type*} [CommRing R'] (φ : R →+* R') (c : ZMod p →+* R) (ω : Seed ℓ K)
    {s : ℕ} (g : Gate p n s) (v : Wire n s → R) :
    φ (g.alg c ω v) = g.alg (φ.comp c) ω fun w => φ (v w) := by
  cases g <;> simp [Gate.alg, map_rowProd, map_sum]

/-- Algebraic values of all gates of a DAG. -/
def Dag.alg (c : ZMod p →+* R) (ω : Seed ℓ K) (inp : Fin n → R) {s : ℕ} (d : Dag p n s) :
    Fin s → R :=
  d.run inp fun _ g v => g.alg c ω v

lemma Dag.map_alg {R' : Type*} [CommRing R'] (φ : R →+* R') (c : ZMod p →+* R) (ω : Seed ℓ K)
    (inp : Fin n → R) {s : ℕ} (d : Dag p n s) (i : Fin s) :
    φ (d.alg c ω inp i) = d.alg (φ.comp c) ω (fun i => φ (inp i)) i := by
  induction d with
  | nil => exact i.elim0
  | snoc prev g ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Dag.alg, Dag.run_snoc_last, Gate.map_alg]
      congr 1
      funext w
      cases w with
      | inl i => rfl
      | inr i => exact ih i
    · simpa only [Dag.alg, Dag.run_snoc_castSucc] using ih i

end GateAlgebra

section Correctness

variable [Fact p.Prime]

/-- An `AND` or `OR` gate is computed incorrectly from the true values of its wires for at most
a `2 ^ (-ℓ)` fraction of the seeds, and a `NOT` or `MOD` gate for none. -/
lemma Gate.card_alg_ne_le {s : ℕ} (g : Gate p n s) (hK : g.fanIn ≤ K) (b : Wire n s → Bool) :
    2 ^ ℓ * (univ.filter fun ω : Seed ℓ K =>
        g.alg (RingHom.id (ZMod p)) ω (fun w => bit (ZMod p) (b w)) ≠
          bit (ZMod p) (g.eval b)).card ≤ g.andOr * Fintype.card (Seed ℓ K) := by
  classical
  cases g with
  | not w =>
    have : (univ.filter fun ω : Seed ℓ K =>
        (Gate.not w : Gate p n s).alg (RingHom.id (ZMod p)) ω (fun w => bit (ZMod p) (b w)) ≠
          bit (ZMod p) ((Gate.not w : Gate p n s).eval b)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun ω _ => ?_
      simp only [Gate.alg, Gate.eval, ne_eq, not_not]
      cases b w <;> simp [bit]
    simp [this]
  | and k ws =>
    by_cases hall : ∀ j, b (ws j) = true
    · have : (univ.filter fun ω : Seed ℓ K =>
          (Gate.and k ws : Gate p n s).alg (RingHom.id (ZMod p)) ω
            (fun w => bit (ZMod p) (b w)) ≠
            bit (ZMod p) ((Gate.and k ws : Gate p n s).eval b)) = ∅ := by
        refine filter_eq_empty_iff.mpr fun ω _ => ?_
        simp only [Gate.alg, Gate.eval, ne_eq, not_not, rowProd_eq]
        simp [hall, bit, rowSum]
      simp [this]
    · have hu : (fun j => 1 - bit (ZMod p) (b (ws j))) ≠ 0 := by
        obtain ⟨j, hj⟩ := not_forall.mp hall
        refine Function.ne_iff.mpr ⟨j, ?_⟩
        simp [bit, hj]
      rw [show (Gate.and k ws : Gate p n s).andOr = 1 from rfl, one_mul]
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
        (card_rowProd_ne_zero_le (ℓ := ℓ) (show k ≤ K from hK) _ hu)
      intro ω hω
      simp only [mem_filter, mem_univ, true_and, Gate.alg, Gate.eval] at hω ⊢
      simpa [hall, bit] using hω
  | or k ws =>
    by_cases hex : ∃ j, b (ws j) = true
    · have hu : (fun j => bit (ZMod p) (b (ws j))) ≠ 0 := by
        obtain ⟨j, hj⟩ := hex
        refine Function.ne_iff.mpr ⟨j, ?_⟩
        simp [bit, hj]
      rw [show (Gate.or k ws : Gate p n s).andOr = 1 from rfl, one_mul]
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
        (card_rowProd_ne_zero_le (ℓ := ℓ) (show k ≤ K from hK) _ hu)
      intro ω hω
      simp only [mem_filter, mem_univ, true_and, Gate.alg, Gate.eval] at hω ⊢
      simpa [hex, bit] using hω
    · have : (univ.filter fun ω : Seed ℓ K =>
          (Gate.or k ws : Gate p n s).alg (RingHom.id (ZMod p)) ω
            (fun w => bit (ZMod p) (b w)) ≠
            bit (ZMod p) ((Gate.or k ws : Gate p n s).eval b)) = ∅ := by
        refine filter_eq_empty_iff.mpr fun ω _ => ?_
        have hfalse : ∀ j, b (ws j) = false := fun j => by
          simpa using fun h => hex ⟨j, h⟩
        simp only [Gate.alg, Gate.eval, ne_eq, not_not, rowProd_eq]
        simp [hfalse, bit, rowSum]
      simp [this]
  | mod A k ws =>
    have : (univ.filter fun ω : Seed ℓ K =>
        (Gate.mod A k ws : Gate p n s).alg (RingHom.id (ZMod p)) ω
          (fun w => bit (ZMod p) (b w)) ≠
          bit (ZMod p) ((Gate.mod A k ws : Gate p n s).eval b)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun ω _ => ?_
      simp only [Gate.alg, Gate.eval, ne_eq, not_not, RingHom.id_apply, bit]
      rw [Finset.sum_boole]
      simp only [one_sub_pow_eq, sub_eq_zero]
      rw [Finset.sum_ite_eq]
      simp
    simp [this]

/-- Some gate of the DAG is computed incorrectly by the seed `ω` from the true values of its
wires on input `x`. -/
def Dag.Bad (ω : Seed ℓ K) (x : Fin n → Bool) : {s : ℕ} → Dag p n s → Prop
  | 0, .nil => False
  | _ + 1, .snoc prev g => prev.Bad ω x ∨
      g.alg (RingHom.id (ZMod p)) ω (fun w => bit (ZMod p) (Sum.elim x (prev.eval x) w)) ≠
        bit (ZMod p) (g.eval (Sum.elim x (prev.eval x)))

lemma Dag.alg_eq_of_not_bad (ω : Seed ℓ K) (x : Fin n → Bool) {s : ℕ} (d : Dag p n s)
    (h : ¬ d.Bad ω x) (i : Fin s) :
    d.alg (RingHom.id (ZMod p)) ω (fun i => bit (ZMod p) (x i)) i = bit (ZMod p) (d.eval x i) := by
  induction d with
  | nil => exact i.elim0
  | snoc prev g ih =>
    simp only [Dag.Bad, not_or, not_not] at h
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have hw : (Sum.elim (fun i => bit (ZMod p) (x i))
          (prev.alg (RingHom.id (ZMod p)) ω fun i => bit (ZMod p) (x i)) :
            Wire n _ → ZMod p) = fun w => bit (ZMod p) (Sum.elim x (prev.eval x) w) := by
        funext w
        cases w with
        | inl i => rfl
        | inr i => exact ih h.1 i
      simp only [Dag.alg, Dag.eval, Dag.run_snoc_last] at hw ⊢
      rw [hw]
      exact h.2
    · simpa only [Dag.alg, Dag.eval, Dag.run_snoc_castSucc] using ih h.1 i

lemma Dag.card_bad_le (x : Fin n → Bool) {s : ℕ} (d : Dag p n s) (hK : d.fanIn ≤ K) :
    2 ^ ℓ * (univ.filter fun ω : Seed ℓ K => d.Bad ω x).card ≤
      d.andOrCount * Fintype.card (Seed ℓ K) := by
  classical
  induction d with
  | nil =>
    have : (univ.filter fun ω : Seed ℓ K => (Dag.nil : Dag p n 0).Bad ω x) = ∅ :=
      filter_eq_empty_iff.mpr fun ω _ h => h
    simp [this]
  | snoc prev g ih =>
    have h1 := ih (le_trans (le_max_left _ _) hK)
    have h2 := g.card_alg_ne_le (ℓ := ℓ) (le_trans (le_max_right _ _) hK)
      (Sum.elim x (prev.eval x))
    simp only [Dag.Bad, filter_or, Dag.andOrCount]
    refine le_trans (Nat.mul_le_mul_left _ (card_union_le _ _)) ?_
    rw [Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add h1 h2

end Correctness

/-! ### Degree -/

section Degree

variable [Fact p.Prime]

lemma totalDegree_rowSum_le {σ : Type*} (r : Fin K → Bool) {k : ℕ}
    (u : Fin k → MvPolynomial σ (ZMod p)) (B : ℕ) (hu : ∀ j, (u j).totalDegree ≤ B) :
    (rowSum r u).totalDegree ≤ B := by
  refine totalDegree_finsetSum_le fun j _ => ?_
  split
  · exact hu j
  · simp

lemma totalDegree_rowProd_le {σ : Type*} (ω : Seed ℓ K) {k : ℕ}
    (u : Fin k → MvPolynomial σ (ZMod p)) (B : ℕ) (hu : ∀ j, (u j).totalDegree ≤ B) :
    (rowProd p ω u).totalDegree ≤ (p - 1) * ℓ * B := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ t : Fin ℓ, (1 - rowSum (ω t) u ^ (p - 1)).totalDegree
      ≤ ∑ _t : Fin ℓ, (p - 1) * B := by
        refine Finset.sum_le_sum fun t _ => ?_
        refine (totalDegree_sub _ _).trans ?_
        rw [totalDegree_one]
        exact max_le (Nat.zero_le _) ((totalDegree_pow _ _).trans
          (Nat.mul_le_mul_left _ (totalDegree_rowSum_le _ _ _ hu)))
    _ = (p - 1) * ℓ * B := by
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring

lemma Gate.totalDegree_alg_le (hℓ : 1 ≤ ℓ) (ω : Seed ℓ K) {s : ℕ} (g : Gate p n s)
    (v : Wire n s → MvPolynomial (Fin n) (ZMod p)) (dep : Wire n s → ℕ)
    (hv : ∀ w, (v w).totalDegree ≤ ((p - 1) * ℓ) ^ dep w) :
    (g.alg MvPolynomial.C ω v).totalDegree ≤ ((p - 1) * ℓ) ^ g.depth dep := by
  have hp : 1 ≤ p - 1 := Nat.le_sub_one_of_lt (Fact.out : p.Prime).one_lt
  have hL : 1 ≤ (p - 1) * ℓ := Nat.mul_pos hp hℓ
  have hsup : ∀ {k : ℕ} (ws : Fin k → Wire n s) (j : Fin k),
      (v (ws j)).totalDegree ≤ ((p - 1) * ℓ) ^ (univ.sup fun j => dep (ws j)) := fun ws j =>
    (hv _).trans (Nat.pow_le_pow_right hL (Finset.le_sup (f := fun j => dep (ws j)) (mem_univ j)))
  have hone : ∀ q : MvPolynomial (Fin n) (ZMod p), (1 - q).totalDegree ≤ q.totalDegree := fun q =>
    (totalDegree_sub _ _).trans (by simp)
  cases g with
  | not w => exact (hone _).trans (hv w)
  | and k ws =>
    refine (totalDegree_rowProd_le ω _ _ fun j => (hone _).trans (hsup ws j)).trans ?_
    simp [Gate.depth, pow_succ, mul_comm]
  | or k ws =>
    refine (hone _).trans ((totalDegree_rowProd_le ω _ _ fun j => hsup ws j).trans ?_)
    simp [Gate.depth, pow_succ, mul_comm]
  | mod A k ws =>
    simp only [Gate.alg, Gate.depth, pow_succ]
    refine totalDegree_finsetSum_le fun a _ => (hone _).trans ((totalDegree_pow _ _).trans ?_)
    have hsub : ((∑ j, v (ws j)) - MvPolynomial.C a).totalDegree ≤
        ((p - 1) * ℓ) ^ (univ.sup fun j => dep (ws j)) := by
      refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      exact totalDegree_finsetSum_le fun j _ => hsup ws j
    calc (p - 1) * ((∑ j, v (ws j)) - MvPolynomial.C a).totalDegree
        ≤ (p - 1) * ((p - 1) * ℓ) ^ (univ.sup fun j => dep (ws j)) :=
          Nat.mul_le_mul_left _ hsub
      _ ≤ ((p - 1) * ℓ) ^ (univ.sup fun j => dep (ws j)) * ((p - 1) * ℓ) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hℓ)

lemma Dag.totalDegree_alg_le (hℓ : 1 ≤ ℓ) (ω : Seed ℓ K) {s : ℕ} (d : Dag p n s) (i : Fin s) :
    (d.alg MvPolynomial.C ω X i).totalDegree ≤ ((p - 1) * ℓ) ^ d.depth i := by
  induction d with
  | nil => exact i.elim0
  | snoc prev g ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Dag.alg, Dag.depth, Dag.run_snoc_last]
      refine g.totalDegree_alg_le hℓ ω _ _ fun w => ?_
      cases w with
      | inl i => simp
      | inr i => exact ih i
    · simpa only [Dag.alg, Dag.depth, Dag.run_snoc_castSucc] using ih i

end Degree

/-! ### Razborov's approximation theorem -/

/-- Razborov's probabilistic polynomial of a circuit with `ℓ` tests per gate. -/
noncomputable def Circuit.approx (C : Circuit p n) (ℓ : ℕ) : ProbPoly (ZMod p) n where
  Ω := Seed ℓ C.dag.fanIn
  poly ω := Sum.elim X (C.dag.alg MvPolynomial.C ω X) C.out

/-- For `ℓ ≥ 1`, Razborov's probabilistic polynomial of a depth-`d` circuit with `ℓ` tests per
gate has degree at most `((p - 1) ℓ) ^ d`. -/
theorem Circuit.approx_degree_le [Fact p.Prime] (C : Circuit p n) (hℓ : 1 ≤ ℓ) :
    (C.approx ℓ).degree ≤ ((p - 1) * ℓ) ^ C.depth := by
  refine Finset.sup_le fun ω _ => ?_
  simp only [Circuit.approx, Circuit.depth]
  cases C.out with
  | inl i => simp
  | inr i => exact C.dag.totalDegree_alg_le hℓ ω i

/-- On every input, the polynomial of a seed differs from the circuit only if some gate is
computed incorrectly from the true values of its wires. -/
lemma Circuit.eval_poly_eq_of_not_bad [Fact p.Prime] (C : Circuit p n) (ω : Seed ℓ C.dag.fanIn)
    (x : Fin n → Bool) (h : ¬ C.dag.Bad ω x) :
    MvPolynomial.eval (fun i => bit (ZMod p) (x i))
      (Sum.elim X (C.dag.alg MvPolynomial.C ω X) C.out) = bit (ZMod p) (C.eval x) := by
  simp only [Circuit.eval]
  cases C.out with
  | inl i => simp
  | inr i =>
    have hcomp : (MvPolynomial.eval fun i => bit (ZMod p) (x i)).comp MvPolynomial.C =
        RingHom.id (ZMod p) := by
      ext a
      simp
    simp only [Sum.elim_inr]
    rw [Dag.map_alg (MvPolynomial.eval fun i => bit (ZMod p) (x i)), hcomp]
    simp only [eval_X]
    exact C.dag.alg_eq_of_not_bad ω x h i

/-- **Razborov's approximation theorem.**  For every `ℓ` and on every input, Razborov's
probabilistic polynomial with `ℓ` tests per gate of a circuit with `s` gates of type `AND` or `OR`
errs for at most an `s / 2 ^ ℓ` fraction of the seeds. -/
theorem Circuit.approx_computes [Fact p.Prime] (C : Circuit p n) (ℓ : ℕ) :
    (C.approx ℓ).Computes C.eval (C.andOrCount / 2 ^ ℓ) := by
  intro x
  have hsub : (C.approx ℓ).errCount C.eval x ≤
      (univ.filter fun ω : Seed ℓ C.dag.fanIn => C.dag.Bad ω x).card := by
    unfold ProbPoly.errCount
    refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, not_not.mp fun hbad => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hω
    exact hω (C.eval_poly_eq_of_not_bad ω x hbad)
  have hbad : 2 ^ ℓ * (univ.filter fun ω : Seed ℓ C.dag.fanIn => C.dag.Bad ω x).card ≤
      C.andOrCount * Fintype.card (Seed ℓ C.dag.fanIn) := C.dag.card_bad_le x le_rfl
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  calc ((C.approx ℓ).errCount C.eval x : ℝ) * 2 ^ ℓ
      ≤ (univ.filter fun ω : Seed ℓ C.dag.fanIn => C.dag.Bad ω x).card * 2 ^ ℓ := by
        gcongr
    _ ≤ C.andOrCount * Fintype.card (C.approx ℓ).Ω := by
        rw [mul_comm]
        exact_mod_cast hbad

end TruthMines.Core.Complexity.ACC
