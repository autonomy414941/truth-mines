module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Basic
import TruthMines.Core.FieldTheory.InseparableGeneration
import TruthMines.Core.NumberTheory.Transcendence.Shared.LinearNormalization

/-!
# Coordinate Partition Rank, Lagrange Extension-Tower Copies, and Leibniz Pivot Extraction

Shared higher-order tensor partition-rank and polynomial-specialization machinery used across
partition-rank field stability, multilinear polynomial strength separations, higher-order
partition subrank, square matrix multiplication subrank, and Kronecker slice-rank descent:

* **Coordinate tensors, cuts, and partition decompositions**: `Tensor`, `Cut`, `Piece`,
  `Piece.entry`, `Represents`, `Costs`, `rank`, `change`, `rank_le`, `attained`, and
  `piece_of_local`.
* **Multilinear contractions and ordered linear cut rows**: `contract`, `Cut.eval`, `Piece.zero`,
  `Represents.zero`, `Cut.last`, `Cut.pivot`, `Cut.congr`, `Cut.row`, and `Cut.linear`.
* **Division-free ordered pivot elimination and cut avoidance**: `solve`, `avoid` (furnishing a
  common coordinate `j` with `x i j ≠ 0` across all input slots `i`), and `lower`.
* **Lagrange block mixing and algebraic extension-tower copies**: `mix`, `Copies`, `tower`,
  `entries`, `entries_finite`, `restrict`, `polynomial`, and `block`.
* **Slotwise Leibniz derivatives, nonvanishing specialization, and partition extraction**: `diff`,
  `diff_add`, `diff_sum`, `diff_factor`, `shift`, `recover`, `split_derivatives`, `decompose`,
  `extract`, and the associated multilinear polynomial `Variables`, `Form`, and `multilinear`.
-/

open Finset IntermediateField Module MvPolynomial

namespace TruthMines.Core.Algebra.PartitionRank

@[expose] public section
noncomputable section

/-! ## Coordinate tensors and partition decompositions -/

abbrev Tensor (n : ℕ) (ι ο K : Type) := (Fin n → ι) → ο → K

/-- The factor on the side of the partition disjoint from the output. -/
structure Cut (n : ℕ) (ι K : Type) where
  mask : Finset (Fin n)
  active : mask.Nonempty
  coeff : (↥mask → ι) → K

/-- One product across a nontrivial partition of the `n + 1` slots. -/
structure Piece (n : ℕ) (ι ο K : Type) extends Cut n ι K where
  other : ({i // i ∉ mask} → ι) → ο → K

section Rank

variable {n : ℕ} {ι ο K E : Type} [Field K] [Field E]

def Piece.entry (P : Piece n ι ο K) : Tensor n ι ο K :=
  fun x o => P.coeff (fun i => x i) * P.other (fun i => x i) o

def Represents {I : Type} [Fintype I] (P : I → Piece n ι ο K) (T : Tensor n ι ο K) : Prop :=
  ∀ x o, T x o = ∑ t, (P t).entry x o

def Costs (T : Tensor n ι ο K) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Piece n ι ο K), Fintype.card I ≤ r ∧ Represents P T

/-- Coordinate partition rank of an `(n + 1)`-way tensor with `n` input slots and one output slot. -/
def rank (T : Tensor n ι ο K) : ℕ := sInf {r | Costs T r}

def change (E : Type) [Field E] [Algebra K E] (T : Tensor n ι ο K) : Tensor n ι ο E :=
  fun x o => algebraMap K E (T x o)

theorem rank_le {I : Type} [Fintype I] {T : Tensor n ι ο K} {P : I → Piece n ι ο K}
    (h : Represents P T) : rank T ≤ Fintype.card I :=
  Nat.sInf_le (s := {r | Costs T r}) ⟨I, _, P, le_rfl, h⟩

theorem attained [Fintype ο] (hn : 0 < n) (T : Tensor n ι ο K) : Costs T (rank T) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P : ο → Piece n ι ο K := fun k =>
    ⟨⟨univ, univ_nonempty, fun x => T (fun i => x ⟨i, mem_univ _⟩) k⟩,
      fun _ o => if k = o then 1 else 0⟩
  have hp : Represents P T := by intro x o; simp [P, Piece.entry]
  exact Nat.sInf_mem (s := {r | Costs T r}) ⟨_, ο, _, P, le_rfl, hp⟩

/-- Assemble a piece from functions known to depend only on the indicated slots. -/
theorem piece_of_local [Nonempty ι] (S : Finset (Fin n)) (h : S.Nonempty)
    (a : (Fin n → ι) → K) (b : Tensor n ι ο K)
    (ha : ∀ x y, (∀ i ∈ S, x i = y i) → a x = a y)
    (hb : ∀ x y, (∀ i ∉ S, x i = y i) → ∀ o, b x o = b y o) :
    ∃ P : Piece n ι ο K, ∀ x o, P.entry x o = a x * b x o := by
  let j : ι := Classical.arbitrary ι
  let f (z : ↥S → ι) (i : Fin n) := if hi : i ∈ S then z ⟨i, hi⟩ else j
  let g (z : {i // i ∉ S} → ι) (i : Fin n) := if hi : i ∉ S then z ⟨i, hi⟩ else j
  refine ⟨⟨⟨S, h, fun z => a (f z)⟩, fun z => b (g z)⟩, fun x o => ?_⟩
  exact congrArg₂ (· * ·) (ha _ x (fun i hi => by simp [f, hi]))
    (hb _ x (fun i hi => by simp [g, hi]) o)

end Rank

/-! ## Multilinear contractions and linear cut rows -/

section Evaluation

variable {n : ℕ} {ι ο K : Type} [Fintype ι] [Field K]

def contract (T : Tensor n ι ο K) (x : Fin n → ι → K) (o : ο) : K :=
  ∑ f, T f o * ∏ i, x i (f i)

def Cut.eval (c : Cut n ι K) (x : Fin n → ι → K) : K :=
  ∑ f, c.coeff f * ∏ i : ↥c.mask, x i (f i)

theorem Piece.zero (P : Piece n ι ο K) (x : Fin n → ι → K) (o : ο)
    (h : P.toCut.eval x = 0) : contract P.entry x o = 0 := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ P.mask) (fun _ => ι)
  let a (f : ↥P.mask → ι) := P.coeff f * ∏ i : ↥P.mask, x i (f i)
  let b (g : {i // i ∉ P.mask} → ι) := P.other g o * ∏ i : {i // i ∉ P.mask}, x i (g i)
  calc
    _ = ∑ f, a (e f).1 * b (e f).2 := by
      refine sum_congr rfl fun f _ => ?_
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ P.mask)]
      unfold Piece.entry
      rw [mul_mul_mul_comm]
      unfold a b
      congr! 4
    _ = ∑ fg : (↥P.mask → ι) × ({i // i ∉ P.mask} → ι), a fg.1 * b fg.2 :=
      e.sum_comp (fun fg => a fg.1 * b fg.2)
    _ = P.toCut.eval x * ∑ g, b g := by
      rw [Fintype.sum_prod_type, show P.toCut.eval x = ∑ f, a f from rfl, sum_mul]
      simp only [mul_sum]
    _ = 0 := by rw [h, zero_mul]

theorem Represents.zero {I : Type} [Fintype I] {P : I → Piece n ι ο K}
    {T : Tensor n ι ο K} (h : Represents P T) (x : Fin n → ι → K)
    (hx : ∀ t, (P t).toCut.eval x = 0) (o : ο) : contract T x o = 0 := by
  unfold Represents at h
  simp only [contract, h, sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun t _ => (P t).zero x o (hx t)

namespace Cut

def last (c : Cut n ι K) := c.mask.max' c.active

def pivot (c : Cut n ι K) : ↥c.mask := ⟨c.last, max'_mem _ _⟩

theorem congr (c : Cut n ι K) (x y : Fin n → ι → K)
    (h : ∀ i, i ≤ c.last → x i = y i) : c.eval x = c.eval y := by
  refine sum_congr rfl fun f _ => congrArg (c.coeff f * ·) (prod_congr rfl ?_)
  intro i _
  rw [h i (le_max' _ _ i.property)]

open scoped Classical in
def row (c : Cut n ι K) (x : Fin n → ι → K) (j : ι) : K :=
  ∑ f, if f c.pivot = j then c.coeff f * ∏ i ∈ univ.erase c.pivot, x i (f i) else 0

theorem linear (c : Cut n ι K) (x : Fin n → ι → K) (v : ι → K) :
    c.eval (Function.update x c.last v) = ∑ j, c.row x j * v j := by
  classical
  simp only [row, sum_mul]
  rw [sum_comm (f := fun j f =>
    (if f c.pivot = j then c.coeff f * ∏ i ∈ univ.erase c.pivot, x i (f i) else 0) * v j)]
  refine sum_congr rfl fun f _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [← prod_erase_mul _ _ (mem_univ c.pivot), mul_assoc,
    show c.pivot.val = c.last from rfl, Function.update_self]
  refine congrArg (c.coeff f * ·) (congrArg (· * v (f c.pivot)) (prod_congr rfl ?_))
  intro i hi
  rw [Function.update_of_ne (show i.val ≠ c.last from
    fun he => (mem_erase.mp hi).1 (Subtype.ext he))]

end Cut

end Evaluation

/-! ## Division-free ordered pivot elimination and cut avoidance -/

section Systems

private theorem eliminate {R A B : Type} [CommRing R] [IsDomain R] [Fintype B]
    (s : Finset A) (X : B → R) (M : A → B → R) :
    ∃ (y : B → R) (q : R) (p : Finset B), q ≠ 0 ∧ p.card ≤ s.card ∧
      (∀ j ∉ p, y j = q * X j) ∧ (∀ i ∈ s, ∑ j, M i j * y j = 0) := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty => exact ⟨X, 1, ∅, one_ne_zero, le_rfl, by simp, by simp⟩
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha]
    by_cases h : ∀ j, M a j = 0
    · obtain ⟨y, q, p, hq, hp, hy, hs⟩ := ih M
      refine ⟨y, q, p, hq, hp.trans (Nat.le_succ _), hy, fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl | hi
      · simp [h]
      · exact hs i hi
    push Not at h
    obtain ⟨b, hb⟩ := h
    let N (i : A) (j : B) := M a b * M i j - M i b * M a j
    obtain ⟨y, q, p, hq, hp, hy, hs⟩ := ih N
    let z (j : B) := M a b * y j - if j = b then ∑ k, M a k * y k else 0
    refine ⟨z, M a b * q, insert b p, mul_ne_zero hb hq,
      (card_insert_le _ _).trans (Nat.add_le_add_right hp _), ?_, ?_⟩
    · intro j hj
      simp only [mem_insert, not_or] at hj
      simp [z, hj.1, hy j hj.2, mul_assoc]
    intro i hi
    have he : ∑ j, M i j * z j = ∑ j, N i j * y j := by
      simp only [z, N, mul_sub, sub_mul, sum_sub_distrib, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ite_true, mul_assoc, ← mul_sum]
      have hx (j) : M i j * (M a b * y j) = M a b * (M i j * y j) := mul_left_comm _ _ _
      simp only [hx, ← mul_sum]
    rw [he]
    rcases mem_insert.mp hi with rfl | hi
    · simp [N]
    · exact hs i hi

theorem solve {R A B : Type} [CommRing R] [IsDomain R] [Fintype A] [Fintype B] {n : ℕ}
    (X : Fin n → B → R) (last : A → Fin n) (good : A → (Fin n → B → R) → Prop)
    (keep : ∀ a x y, (∀ i, i ≤ last a → x i = y i) → good a x → good a y)
    (step : ∀ a x, ∃ M : B → R, ∀ v, ∑ j, M j * v j = 0 →
      good a (Function.update x (last a) v)) :
    ∃ (y : Fin n → B → R) (q : Fin n → R) (p : Finset (Fin n × B)),
      (∀ i, q i ≠ 0) ∧ p.card ≤ Fintype.card A ∧
      (∀ i j, (i, j) ∉ p → y i j = q i * X i j) ∧ ∀ a, good a y := by
  classical
  let done (e : ℕ) := univ.filter (fun a => (last a).val < e)
  suffices hh : ∀ e ≤ n, ∃ (y : Fin n → B → R) (q : Fin n → R) (p : Finset (Fin n × B)),
      (∀ i, q i ≠ 0) ∧ p.card ≤ (done e).card ∧
      (∀ i j, (i, j) ∉ p → y i j = q i * X i j) ∧ ∀ a ∈ done e, good a y by
    obtain ⟨y, q, p, hq, hp, hy, hg⟩ := hh n le_rfl
    exact ⟨y, q, p, hq, hp.trans (card_le_univ _), hy,
      fun a => hg a (mem_filter.mpr ⟨mem_univ _, (last a).isLt⟩)⟩
  intro e he
  induction e with
  | zero => exact ⟨X, fun _ => 1, ∅, fun _ => one_ne_zero, by simp, by simp, by simp [done]⟩
  | succ e ih =>
    let k : Fin n := ⟨e, he⟩
    let s := univ.filter (fun a => last a = k)
    obtain ⟨x, q, p, hq, hp, hx, hg⟩ := ih (by omega)
    choose M hM using fun a => step a x
    obtain ⟨v, u, t, hu, ht, hv, hm⟩ := eliminate s (X k) M
    refine ⟨Function.update x k v, Function.update q k u, p ∪ t.image (Prod.mk k), ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = k
      · simpa [h] using hu
      · simpa [h] using hq i
    · have hdis : Disjoint (done e) s := by
        refine disjoint_left.mpr fun a ha hs => ?_
        have h := (mem_filter.mp ha).2
        rw [(mem_filter.mp hs).2] at h
        exact lt_irrefl _ h
      have heq : done (e + 1) = done e ∪ s := by
        ext a
        simp [done, s, Fin.ext_iff, k]
        omega
      rw [heq, card_union_of_disjoint hdis]
      exact (card_union_le _ _).trans (Nat.add_le_add hp (card_image_le.trans ht))
    · intro i j hij
      simp only [mem_union, not_or] at hij
      by_cases h : i = k
      · subst i
        rw [Function.update_self, Function.update_self]
        exact hv _ fun hj => hij.2 (mem_image_of_mem _ hj)
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        exact hx _ _ hij.1
    intro a ha
    by_cases h : last a = k
    · have hs : a ∈ s := mem_filter.mpr ⟨mem_univ _, h⟩
      simpa only [h] using hM a v (hm a hs)
    have hlt : (last a).val < e := by
      have hl := (mem_filter.mp ha).2
      have hne : (last a).val ≠ e := fun h' => h (Fin.ext h')
      omega
    refine keep a x _ (fun i hi => ?_) (hg _ (mem_filter.mpr ⟨mem_univ _, hlt⟩))
    exact (Function.update_of_ne (show i ≠ k from ne_of_lt (lt_of_le_of_lt hi hlt)) _ _).symm

theorem avoid {ι A K : Type} [Fintype ι] [Fintype A] [Field K] {n : ℕ}
    (c : A → Cut n ι K) (h : Fintype.card A < Fintype.card ι) :
    ∃ (x : Fin n → ι → K) (j : ι), (∀ i, x i j ≠ 0) ∧ ∀ a, (c a).eval x = 0 := by
  classical
  let G (a : A) (x : Fin n → ι → K) := (c a).eval x = 0
  obtain ⟨x, q, p, hq, hp, hx, hg⟩ := solve (fun _ _ => (1 : K)) (fun a => (c a).last) G
    (fun a x y he hz => ((c a).congr x y he).symm.trans hz)
    (fun a x => ⟨(c a).row x, fun v hv => ((c a).linear _ _).trans hv⟩)
  have hc : (p.image Prod.snd).card < (univ : Finset ι).card :=
    card_image_le.trans_lt (hp.trans_lt h)
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨x, j, fun i => ?_, hg⟩
  rw [hx i j (fun hij => hj (mem_image_of_mem _ hij)), mul_one]
  exact hq i

theorem lower {ι ο K : Type} [Fintype ι] [Fintype ο] [Field K] {n : ℕ}
    (hn : 0 < n) (T : Tensor n ι ο K)
    (h : ∀ x : Fin n → ι → K, (∀ i, x i ≠ 0) → (∀ o, contract T x o = 0) → False) :
    Fintype.card ι ≤ rank T := by
  by_contra! hh
  obtain ⟨I, hI, P, hc, hP⟩ := attained hn T
  obtain ⟨x, j, hxj, he⟩ := avoid (fun a => (P a).toCut) (hc.trans_lt hh)
  exact h x (fun i hi => hxj i (by simp [hi])) (hP.zero x he)

end Systems

/-! ## Lagrange block mixing and algebraic extension-tower copies -/

section Tower

private inductive Regular {V K E : Type} [Field K] [Field E] [Algebra K E] :
    ((V → K) → E) → Prop
  | basic (c : E) (p : MvPolynomial V K) : Regular (fun z => eval z p • c)
  | add {f g : (V → K) → E} : Regular f → Regular g → Regular (fun z => f z + g z)

private theorem Regular.const {V K E : Type} [Field K] [Field E] [Algebra K E] (c : E) :
    Regular (fun _ : V → K => c) := by
  simpa using Regular.basic c (1 : MvPolynomial V K)

private theorem Regular.mul {V K E : Type} [Field K] [Field E] [Algebra K E]
    {f g : (V → K) → E} (hf : Regular f) (hg : Regular g) :
    Regular (fun z => f z * g z) := by
  induction hf with
  | basic a p =>
    induction hg with
    | basic b q =>
      simpa only [map_mul, mul_smul, smul_mul_assoc, mul_smul_comm] using
        Regular.basic (a * b) (q * p)
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact Regular.add h₁ h₂
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact Regular.add h₁ h₂

private theorem Regular.sum {V K E J : Type} [Field K] [Field E] [Algebra K E]
    (s : Finset J) (u : J → (V → K) → E) (hu : ∀ j, Regular (u j)) :
    Regular (fun z => ∑ j ∈ s, u j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.const (V := V) (K := K) (0 : E))
  | @insert j s hj ih => simp only [sum_insert hj]; exact Regular.add (hu j) ih

private theorem Regular.prod {V K E J : Type} [Field K] [Field E] [Algebra K E]
    (s : Finset J) (u : J → (V → K) → E) (hu : ∀ j, Regular (u j)) :
    Regular (fun z => ∏ j ∈ s, u j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.const (V := V) (K := K) (1 : E))
  | @insert j s hj ih => simp only [prod_insert hj]; exact Regular.mul (hu j) ih

private theorem Regular.coord {V K E : Type} [Field K] [Field E] [Algebra K E]
    {f : (V → K) → E} (d : E →ₗ[K] K) (hf : Regular f) :
    ∃ p : MvPolynomial V K, ∀ z, eval z p = d (f z) := by
  induction hf with
  | basic c p => exact ⟨p * C (d c), by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨p, hp⟩ := h₁
    obtain ⟨q, hq⟩ := h₂
    exact ⟨p + q, by simp [hp, hq]⟩

private theorem Regular.row {V K E ι : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]
    {n : ℕ} (c : Cut n ι E) (x : (V → K) → Fin n → ι → E)
    (hx : ∀ i j, Regular (fun z => x z i j)) (j : ι) :
    Regular (fun z => c.row (x z) j) := by
  classical
  unfold Cut.row
  refine Regular.sum _ (fun f z => if f c.pivot = j then
    c.coeff f * ∏ i ∈ univ.erase c.pivot, x z i (f i) else 0) ?_
  intro f
  by_cases h : f c.pivot = j
  · simp only [h, ite_true]
    exact Regular.mul (Regular.const _)
      (Regular.prod _ (fun (i : ↥c.mask) z => x z i (f i)) fun i => hx _ _)
  · simp only [h, ite_false]; exact Regular.const _

def mix {K E I ι : Type} [Field K] [Field E] [Algebra K E] [Fintype I] {n : ℕ}
    (w : I → E) (x : Fin n → I × ι → K) (i : Fin n) (j : ι) : E :=
  ∑ b, x i (b, j) • w b

private def spec {V K I ι : Type} [Field K] {n : ℕ}
    (y : Fin n → I × ι → MvPolynomial V K) (z : V → K) (i : Fin n) (j : I × ι) : K :=
  eval z (y i j)

private theorem mixed_row {K E I ι : Type} [Field K] [Field E] [Algebra K E]
    [Fintype I] [Fintype ι] {n : ℕ} (w : I → E) (c : Cut n ι E) (x : Fin n → I × ι → K)
    (d : E →ₗ[K] K) (v : I × ι → K) :
    d (c.eval (mix w (Function.update x c.last v))) =
      ∑ j : I × ι, d (c.row (mix w x) j.2 * w j.1) * v j := by
  have he : mix w (Function.update x c.last v) =
      Function.update (mix w x) c.last (fun i => ∑ b, v (b, i) • w b) := by
    funext k i
    by_cases h : k = c.last <;> simp [h, mix]
  rw [he, c.linear, Fintype.sum_prod_type, sum_comm (f := fun b i =>
    d (c.row (mix w x) i * w b) * v (b, i))]
  simp only [map_sum, mul_sum, mul_smul_comm, map_smul, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => mul_comm _ _

private theorem poly_row {V K E I ι : Type} [Field K] [Field E] [Algebra K E]
    [Fintype I] [Fintype ι] {n : ℕ} (w : I → E) (c : Cut n ι E)
    (y : Fin n → I × ι → MvPolynomial V K) (d : E →ₗ[K] K) :
    ∃ M : I × ι → MvPolynomial V K, ∀ v, ∑ j, M j * v j = 0 →
      ∀ z, d (c.eval (mix w (spec (Function.update y c.last v) z))) = 0 := by
  have hx (i : Fin n) (j : ι) : Regular (fun z => mix w (spec y z) i j) :=
    Regular.sum _ (fun b z => eval z (y i (b, j)) • w b) fun b => .basic _ _
  choose M hM using fun j : I × ι =>
    Regular.coord d ((Regular.row c _ hx j.2).mul (Regular.const (w j.1)))
  refine ⟨M, fun v hv z => ?_⟩
  have he : spec (Function.update y c.last v) z =
      Function.update (spec y z) c.last (fun j => eval z (v j)) := by
    funext i j
    by_cases h : i = c.last <;> simp [spec, h]
  rw [he, mixed_row]
  simpa only [map_sum, map_mul, hM, map_zero] using congrArg (eval z) hv

private theorem chart {V K E I ι A : Type} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Fintype I] [Fintype ι] [Fintype A] {n : ℕ}
    (w : I → E) (c : A → Cut n ι E) (X : Fin n → I × ι → MvPolynomial V K) :
    ∃ (y : Fin n → I × ι → MvPolynomial V K) (q : Fin n → MvPolynomial V K)
        (p : Finset (Fin n × I × ι)), (∀ i, q i ≠ 0) ∧
      p.card ≤ Fintype.card A * finrank K E ∧
      (∀ i j, (i, j) ∉ p → y i j = q i * X i j) ∧
      ∀ z a, (c a).eval (mix w (spec y z)) = 0 := by
  let b := finBasis K E
  let l (t : A × Fin (finrank K E)) := (c t.1).last
  let G (t : A × Fin (finrank K E)) (y : Fin n → I × ι → MvPolynomial V K) :=
    ∀ z, b.coord t.2 ((c t.1).eval (mix w (spec y z))) = 0
  have hk : ∀ a x y, (∀ i, i ≤ l a → x i = y i) → G a x → G a y := by
    intro a x y he hx z
    rw [← (c a.1).congr (mix w (spec x z)) _ (fun i hi => by
      funext j
      simp only [mix, spec, he i hi])]
    exact hx z
  obtain ⟨y, q, p, hq, hp, hy, hg⟩ := solve X l G hk
    (fun a x => poly_row w (c a.1) x (b.coord a.2))
  refine ⟨y, q, p, hq, by simpa using hp, hy, fun z a => ?_⟩
  apply b.repr.injective
  rw [map_zero]
  exact Finsupp.ext fun i => hg (a, i) z

/-- Vanishing after mixing implies vanishing separately on each block. -/
def Copies {E I : Type} [Field E] [Fintype I] (n : ℕ) (K : Type) [Field K] [Algebra K E]
    (w : I → E) : Prop :=
  ∀ (ι ο : Type) [Fintype ι] (T : Tensor n ι ο K) (x : Fin n → I × ι → K) (o : ο),
    contract (change E T) (mix w x) o = 0 →
    ∀ b : I, contract T (fun i j => x i (b, j)) o = 0

private theorem interpolate {K E : Type} [Field K] [Field E] [Algebra K E] [Infinite K] {n : ℕ}
    (P : PowerBasis K E) (m : ℕ) (hd : n * (m - 1) < P.dim) :
    ∃ w : Fin m → E, Copies n K w := by
  let v (i : Fin m) := Infinite.natEmbedding K i.val
  have hv : Set.InjOn v ↑(univ : Finset (Fin m)) :=
    fun _ _ _ _ h => Fin.ext ((Infinite.natEmbedding K).injective h)
  let B := Lagrange.basis univ v
  refine ⟨fun b => Polynomial.aeval P.gen (B b), ?_⟩
  intro ι ο _ T x o h b
  let Y (i : Fin n) (j : ι) := ∑ k, Polynomial.C (x i (k, j)) * B k
  let F : Polynomial K := ∑ f, Polynomial.C (T f o) * ∏ i, Y i (f i)
  have he : Polynomial.aeval P.gen F = 0 := by
    simpa only [F, Y, map_sum, map_mul, map_prod, Polynomial.aeval_C, contract, change, mix,
      Algebra.smul_def] using h
  have hy (i j) : (Y i j).natDegree ≤ m - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans ?_
    simp only [B, Lagrange.natDegree_basis hv (mem_univ k), card_univ, Fintype.card_fin, le_refl]
  have hf : F.natDegree ≤ n * (m - 1) := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun f _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    exact (sum_le_sum (s := univ) (fun i _ => hy i (f i))).trans (by simp)
  have hz : F = 0 := by
    by_contra hn
    have hh := Polynomial.natDegree_le_of_dvd (minpoly.dvd K P.gen he) hn
    rw [P.natDegree_minpoly] at hh
    exact hd.not_ge (hh.trans hf)
  have hu (i j) : Polynomial.evalRingHom (v b) (Y i j) = x i (b, j) := by
    rw [show Y i j = _ from rfl, map_sum, sum_eq_single b]
    · simp [B, Lagrange.eval_basis_self hv (mem_univ b)]
    · intro k _ hkb
      simp [B, Lagrange.eval_basis_of_ne hkb (mem_univ b)]
    · simp
  have ht := congrArg (Polynomial.evalRingHom (v b)) hz
  simp only [F, map_sum, map_mul, map_prod, hu, map_zero] at ht
  simpa [contract] using ht

private theorem simple_copies {K E : Type} [Field K] [Field E] [Algebra K E]
    [Infinite K] [FiniteDimensional K E] {n : ℕ} (hn : 0 < n) (P : PowerBasis K E) :
    ∃ (m : ℕ) (_ : Nonempty (Fin m)) (w : Fin m → E), Copies n K w ∧
      finrank K E ≤ n * m := by
  let m := (P.dim - 1) / n + 1
  have hd := finrank_pos (R := K) (M := E)
  rw [P.finrank] at hd
  have h : n * (m - 1) < P.dim := by
    rw [show m - 1 = (P.dim - 1) / n by rfl]
    exact lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)
  obtain ⟨w, hw⟩ := interpolate P m h
  have ht := Nat.lt_mul_div_succ (P.dim - 1) hn
  exact ⟨m, ⟨⟨0, Nat.succ_pos _⟩⟩, w, hw, by rw [P.finrank]; unfold m; omega⟩

private theorem Copies.comp {K L E I J : Type} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    [Fintype I] [Fintype J] {n : ℕ} {u : I → L} {v : J → E}
    (hu : Copies n K u) (hv : Copies n L v) :
    Copies n K (fun a : I × J => u a.1 • v a.2) := by
  intro ι ο _ T x o h b
  let y (i : Fin n) (t : J × ι) := ∑ a, x i ((a, t.1), t.2) • u a
  have hm : mix v y = mix (fun a : I × J => u a.1 • v a.2) x := by
    funext i j
    simp only [mix, y, Fintype.sum_prod_type, sum_smul, smul_assoc]
    exact sum_comm
  have he : change E (change L T) = change E T := by
    funext f k
    exact (IsScalarTower.algebraMap_apply K L E _).symm
  have hs := hv ι ο (change L T) y o (by rw [hm, he]; exact h) b.2
  exact hu ι ο T (fun i t => x i ((t.1, b.2), t.2)) o hs b.1

theorem tower {K E : Type} [Field K] [Field E] [Algebra K E] [Infinite K]
    [Algebra.IsAlgebraic K E] {n : ℕ} (hn : 0 < n) (s : Set E) (l : List E)
    (hs : s ⊆ (adjoin K {x | x ∈ l} : Set E)) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : FiniteDimensional K M)
        (g : M →ₐ[K] E) (I : Type) (_ : Fintype I) (_ : Nonempty I) (w : I → M),
      s ⊆ Set.range g ∧ Copies n K w ∧ finrank K M ≤ n ^ l.length * Fintype.card I := by
  induction l generalizing K with
  | nil =>
    have hh : adjoin K {x : E | x ∈ ([] : List E)} = ⊥ := by simp
    rw [hh] at hs
    refine ⟨K, inferInstance, inferInstance, inferInstance, Algebra.ofId K E, Unit,
      inferInstance, inferInstance, fun _ => 1, fun _ hx => mem_bot.mp (hs hx), ?_, by simp⟩
    intro ι ο _ T x o h b
    simpa [contract, mix, change, Subsingleton.elim b ()] using h
  | cons a l ih =>
    let F := K⟮a⟯
    have ha : IsIntegral K a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    let : FiniteDimensional K F := adjoin.finiteDimensional ha
    let : Algebra.IsAlgebraic F E :=
      ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).tower_top F⟩
    have hb : adjoin K {x | x ∈ a :: l} ≤ (adjoin F {x | x ∈ l}).restrictScalars K :=
      TruthMines.Core.FieldTheory.InseparableGeneration.adjoin_cons_le_restrictScalars K a l
    obtain ⟨m, hm, u, hu, hd⟩ := simple_copies hn (adjoin.powerBasis ha)
    let : Infinite F := Infinite.of_injective _ (algebraMap K F).injective
    obtain ⟨M, iM, iA, iD, g, I, iI, hI, v, hg, hv, he⟩ := ih (K := F) (fun _ hx => hb (hs hx))
    let : Algebra K M := Algebra.compHom M (algebraMap K F)
    let : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let : FiniteDimensional K M := FiniteDimensional.trans K F M
    refine ⟨M, iM, inferInstance, inferInstance, g.restrictScalars K, Fin m × I, inferInstance,
      inferInstance, _, hg, hu.comp hv, ?_⟩
    rw [← finrank_mul_finrank K F M, List.length_cons, pow_succ', Fintype.card_prod,
      Fintype.card_fin]
    exact (Nat.mul_le_mul hd he).trans (le_of_eq (mul_mul_mul_comm _ _ _ _))

def entries {E ι ο A : Type} {n : ℕ} (P : A → Piece n ι ο E) : Set E :=
  Set.range (fun t : Σ a, (↥(P a).mask → ι) => (P t.1).coeff t.2) ∪
  Set.range (fun t : Σ a, ({i // i ∉ (P a).mask} → ι) × ο => (P t.1).other t.2.1 t.2.2)

theorem entries_finite {E ι ο A : Type} [Fintype ι] [Fintype ο] [Fintype A] {n : ℕ}
    (P : A → Piece n ι ο E) : (entries P).Finite := by
  classical
  exact (Set.finite_range _).union (Set.finite_range _)

theorem restrict {K L E ι ο A : Type} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Fintype A] {n : ℕ}
    {P : A → Piece n ι ο E} {T : Tensor n ι ο K} (h : Represents P (change E T))
    (g : L →ₐ[K] E) (hs : entries P ⊆ Set.range g) :
    ∃ Q : A → Piece n ι ο L, Represents Q (change L T) := by
  choose f hf using fun a x => hs (show (P a).coeff x ∈ entries P from .inl ⟨⟨a, x⟩, rfl⟩)
  choose b hb using fun a x o => hs (show (P a).other x o ∈ entries P from .inr ⟨⟨a, x, o⟩, rfl⟩)
  let Q : A → Piece n ι ο L := fun a => ⟨⟨(P a).mask, (P a).active, f a⟩, b a⟩
  have hi : Function.Injective g := g.injective
  refine ⟨Q, fun x o => hi ?_⟩
  simp only [change, Q, Piece.entry, g.commutes, map_mul, map_sum, hf, hb]
  exact h x o

private theorem cheap {I ι : Type} [Fintype I] [Nonempty I] {n : ℕ}
    (p : Finset (Fin n × I × ι)) (r : ℕ) (hp : p.card ≤ r * Fintype.card I) :
    ∃ (b : I) (t : Finset (Fin n × ι)), t.card ≤ r ∧
      ∀ i j, (i, j) ∉ t → (i, b, j) ∉ p := by
  classical
  let f (z : Fin n × I × ι) := z.2.1
  have he : p.card = ∑ b, (p.filter (fun z => f z = b)).card :=
    card_eq_sum_card_fiberwise (fun z _ => mem_univ (f z))
  obtain ⟨b, hb⟩ : ∃ b, (p.filter (fun z => f z = b)).card ≤ r := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty (univ_nonempty (α := I)) (fun b _ => h b)
    rw [← he, sum_const, card_univ, smul_eq_mul, mul_comm] at hh
    exact hp.not_gt hh
  refine ⟨b, (p.filter (fun z => f z = b)).image (fun z => (z.1, z.2.2)),
    card_image_le.trans hb, fun i j h h' => ?_⟩
  exact h (mem_image.mpr ⟨(i, b, j), mem_filter.mpr ⟨h', rfl⟩, rfl⟩)

def polynomial {V K ι ο : Type} [Field K] [Fintype ι] {n : ℕ}
    (T : Tensor n ι ο K) (y : Fin n → ι → MvPolynomial V K) (o : ο) : MvPolynomial V K :=
  ∑ f, C (T f o) * ∏ i, y i (f i)

theorem block {K E I ι ο A : Type} [Field K] [Field E] [Algebra K E]
    [Infinite K] [FiniteDimensional K E] [Fintype I] [Fintype ι] [Fintype A] [Nonempty I]
    {n : ℕ} (T : Tensor n ι ο K) (P : A → Piece n ι ο E) (h : Represents P (change E T))
    (w : I → E) (hw : Copies n K w) (r : ℕ) (hd : finrank K E ≤ r * Fintype.card I) :
    ∃ (e : Fin n × ι → Fin n × I × ι) (y : Fin n → ι → MvPolynomial (Fin n × I × ι) K)
        (q : Fin n → MvPolynomial (Fin n × I × ι) K) (t : Finset (Fin n × ι)),
      Function.Injective e ∧ (∀ i, q i ≠ 0) ∧ t.card ≤ Fintype.card A * r ∧
      (∀ i j, (i, j) ∉ t → y i j = q i * X (e (i, j))) ∧ ∀ o, polynomial T y o = 0 := by
  obtain ⟨y, q, p, hq, hp, hy, hg⟩ := chart w (fun a => (P a).toCut)
    (fun i j => (X (i, j) : MvPolynomial (Fin n × I × ι) K))
  obtain ⟨b, t, ht, hb⟩ := cheap p (Fintype.card A * r)
    (by rw [mul_assoc]; exact hp.trans (Nat.mul_le_mul_left _ hd))
  refine ⟨fun z => (z.1, b, z.2), fun i j => y i (b, j), q, t,
    fun x z h => by simpa [Prod.ext_iff] using h, hq, ht, fun i j hij => hy i _ (hb _ _ hij), ?_⟩
  intro o
  apply MvPolynomial.funext
  intro z
  have he := hw ι ο T (spec y z) o (h.zero _ (hg z) o) b
  simpa only [polynomial, map_sum, map_mul, map_prod, eval_C, map_zero, contract, spec] using he

end Tower

/-! ## Slotwise Leibniz derivatives, nonvanishing specialization, and partition extraction -/

section Extraction

def diff {V K : Type} [Field K] {n : ℕ} (x : Fin n → V) :
    List (Fin n) → MvPolynomial V K → MvPolynomial V K
  | [], P => P
  | i :: l, P => diff x l (pderiv (x i) P)

theorem diff_add {V K : Type} [Field K] {n : ℕ} (x : Fin n → V) (l : List (Fin n))
    (P Q : MvPolynomial V K) : diff x l (P + Q) = diff x l P + diff x l Q := by
  induction l generalizing P Q with
  | nil => rfl
  | cons i l ih => simp only [diff, map_add, ih]

theorem diff_sum {V K I : Type} [Field K] [Fintype I] {n : ℕ} (x : Fin n → V)
    (l : List (Fin n)) (P : I → MvPolynomial V K) :
    diff x l (∑ i, P i) = ∑ i, diff x l (P i) := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih => simp only [diff, map_sum, ih]

theorem diff_factor {V K : Type} [Field K] {n : ℕ} (x : Fin n → V) (l : List (Fin n))
    (P Q : MvPolynomial V K) (hp : ∀ i, pderiv (x i) P = 0) :
    diff x l (P * Q) = P * diff x l Q := by
  induction l generalizing Q with
  | nil => rfl
  | cons i l ih => simp only [diff, pderiv_mul, hp, zero_mul, zero_add, ih]

private theorem diff_congr {V K : Type} [Field K] {n : ℕ} (x y : Fin n → V)
    (l : List (Fin n)) (h : ∀ i ∈ l, x i = y i) (P : MvPolynomial V K) :
    diff x l P = diff y l P := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih =>
    rw [diff, diff, h i (by simp)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

private theorem distribute (V K : Type) [Field K] {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → List (Fin n)),
      Fintype.card I = 2 ^ l.length ∧
      (∀ a, u a ⊆ l ∧ v a ⊆ l ∧ ∀ i ∈ u a, i ∉ v a) ∧
      ∀ (x : Fin n → V) (P Q : MvPolynomial V K),
        diff x l (P * Q) = ∑ a, diff x (u a) P * diff x (v a) Q := by
  induction l with
  | nil => exact ⟨Unit, inferInstance, fun _ => [], fun _ => [], by simp, by simp, by simp [diff]⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨I, hI, u, v, hc, hu, he⟩ := ih hl
    refine ⟨I ⊕ I, inferInstance, Sum.elim (fun a => i :: u a) u,
      Sum.elim v (fun a => i :: v a), by simp [hc, pow_succ, mul_two], ?_, ?_⟩
    · rintro (a | a) <;> obtain ⟨h₁, h₂, h₃⟩ := hu a
      · refine ⟨List.cons_subset_cons _ h₁, List.subset_cons_of_subset _ h₂, ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact fun h => hi (h₂ h)
        · exact h₃ j hj
      · refine ⟨List.subset_cons_of_subset _ h₁, List.cons_subset_cons _ h₂, ?_⟩
        intro j hj h
        rcases List.mem_cons.mp h with rfl | h
        · exact hi (h₁ hj)
        · exact h₃ j hj h
    · intro x P Q
      simp only [diff, pderiv_mul, diff_add, he, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

def shift {V K ι : Type} [Field K] {n : ℕ} (e : Fin n × ι → V) (a : Fin n → ι → K)
    (i : Fin n) (j : ι) : MvPolynomial V K :=
  X (e (i, j)) + C (a i j)

private theorem pderiv_away {V K ι : Type} [Field K] {n : ℕ} {e : Fin n × ι → V}
    (he : Function.Injective e) (a : Fin n → ι → K) (x f : Fin n → ι) (i : Fin n)
    (s : Finset (Fin n)) (hi : i ∉ s) :
    pderiv (e (i, x i)) (∏ j ∈ s, shift e a j (f j)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [mem_insert, not_or] at hi
    have h : e (j, f j) ≠ e (i, x i) := fun h => hi.1 (congrArg Prod.fst (he h)).symm
    rw [prod_insert hj, pderiv_mul, ih hi.2]
    simp [shift, pderiv_X_of_ne h]

open scoped Classical in
private theorem recover_word {V K ι : Type} [Field K] {n : ℕ} {e : Fin n × ι → V}
    (he : Function.Injective e) (a : Fin n → ι → K) (x f : Fin n → ι)
    (l : List (Fin n)) (hl : l.Nodup) :
    diff (fun i => e (i, x i)) l (∏ j ∈ l.toFinset, shift e a j (f j)) =
      if ∀ j ∈ l, f j = x j then 1 else 0 := by
  classical
  induction l with
  | nil => simp [diff]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hh : i ∉ l.toFinset := by simpa
    rw [diff, List.toFinset_cons, prod_insert hh, pderiv_mul, pderiv_away he a x f i _ hh,
      mul_zero, add_zero]
    by_cases h : f i = x i
    · simp [shift, h, show diff (fun i => e (i, x i)) l
        (∏ j ∈ l.toFinset, (X (e (j, f j)) + C (a j (f j)))) = _ from ih hl]
    · have hne : e (i, f i) ≠ e (i, x i) := fun hz => h (congrArg Prod.snd (he hz))
      have hz : diff (fun i => e (i, x i)) l (0 : MvPolynomial V K) = 0 := by
        simpa using diff_factor (fun i => e (i, x i)) l (0 : MvPolynomial V K) 0 (by simp)
      simp [shift, pderiv_X_of_ne hne, h, hz]

theorem recover {V K ι ο : Type} [Field K] [Fintype ι] {n : ℕ} {e : Fin n × ι → V}
    (he : Function.Injective e) (T : Tensor n ι ο K) (a : Fin n → ι → K)
    (x : Fin n → ι) (o : ο) :
    diff (fun i => e (i, x i)) univ.toList (polynomial T (shift e a) o) = C (T x o) := by
  classical
  have hh (f : Fin n → ι) :
      diff (fun i => e (i, x i)) univ.toList (∏ j, shift e a j (f j)) =
      if f = x then 1 else 0 := by
    simpa [funext_iff] using recover_word he a x f univ.toList univ.nodup_toList
  rw [polynomial, diff_sum]
  have hc (f : Fin n → ι) : diff (fun i => e (i, x i)) univ.toList
      (C (T f o) * ∏ j, shift e a j (f j)) = C (T f o) * (if f = x then 1 else 0) := by
    rw [diff_factor _ _ _ _ (by simp), hh]
  simp [hc]

private theorem errors {V K ι : Type} [Field K] [Infinite K] {n : ℕ}
    (e : Fin n × ι → V) (y : Fin n → ι → MvPolynomial V K)
    (q : Fin n → MvPolynomial V K) (t : Finset (Fin n × ι)) (hq : ∀ i, q i ≠ 0)
    (hy : ∀ i j, (i, j) ∉ t → y i j = q i * X (e (i, j))) :
    ∃ (b : V → K) (a : Fin n → ι → K) (R : ↥t → MvPolynomial V K),
      eval b (∏ i, q i) ≠ 0 ∧ (∀ k, eval b (R k) = 0) ∧
      ∀ i j, q i * shift e a i j - y i j ∈ Ideal.span (Set.range R) := by
  obtain ⟨b, hb0⟩ :=
    TruthMines.Core.NumberTheory.Transcendence.Shared.LinearNormalization.exists_base_nonzero
      K (E := K) (p := ∏ i, q i) (prod_ne_zero_iff.mpr fun i _ => hq i)
  have hbProd : eval b (∏ i, q i) ≠ 0 := by simpa using hb0
  have hb (i : Fin n) : eval b (q i) ≠ 0 := by
    rw [map_prod, prod_ne_zero_iff] at hbProd
    exact hbProd i (mem_univ i)
  let a i j := eval b (y i j) / eval b (q i) - b (e (i, j))
  let R (k : ↥t) := q k.val.1 * shift e a k.val.1 k.val.2 - y k.val.1 k.val.2
  refine ⟨b, a, R, hbProd, ?_, ?_⟩
  · intro k
    simp only [R, shift, a, map_sub, map_mul, map_add, eval_X, eval_C, add_sub_cancel]
    rw [mul_div_cancel₀ _ (hb _), sub_self]
  intro i j
  by_cases h : (i, j) ∈ t
  · exact Ideal.subset_span ⟨⟨(i, j), h⟩, rfl⟩
  have ha : a i j = 0 := by
    simp [a, hy i j h, mul_div_cancel_left₀ _ (hb i)]
  simp [shift, ha, hy i j h]

private theorem ideal_member {V K ι ο : Type} [Field K] [Fintype ι] {n : ℕ}
    (T : Tensor n ι ο K) (e : Fin n × ι → V)
    (y : Fin n → ι → MvPolynomial V K) (q : Fin n → MvPolynomial V K)
    (a : Fin n → ι → K) (J : Ideal (MvPolynomial V K))
    (h : ∀ i j, q i * shift e a i j - y i j ∈ J) (o : ο) (hy : polynomial T y o = 0) :
    (∏ i, q i) * polynomial T (shift e a) o ∈ J := by
  let g := Ideal.Quotient.mk J
  have he (f : Fin n → ι) :
      g ((∏ i, q i) * ∏ i, shift e a i (f i)) = g (∏ i, y i (f i)) := by
    rw [← prod_mul_distrib, map_prod, map_prod]
    exact prod_congr rfl fun i _ => Ideal.Quotient.eq.mpr (h i (f i))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change g _ = 0
  rw [← map_zero g, ← hy, polynomial, polynomial, mul_sum, map_sum, map_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_left_comm, map_mul, he, ← map_mul]

private theorem normalize {V K ι ο A : Type} [Field K] [Fintype ι] [Fintype A]
    {n p : ℕ} [CharP K p] (hp : 0 < p) (e : Fin n × ι → V) (he : Function.Injective e)
    (T : Tensor n ι ο K) (a : Fin n → ι → K) (R : A → MvPolynomial V K)
    (Q : MvPolynomial V K) (b : V → K) (hb : eval b Q ≠ 0)
    (h : ∀ o, Q * polynomial T (shift e a) o ∈ Ideal.span (Set.range R)) :
    ∃ H : ο → A → MvPolynomial V K, ∀ x o, T x o = ∑ k,
      eval b (diff (fun i => e (i, x i)) univ.toList (R k * H o k)) := by
  let D := C ((eval b Q ^ p)⁻¹) * Q ^ p
  have hd : eval b D = 1 := by simp [D, inv_mul_cancel₀ (pow_ne_zero p hb)]
  have hD (j : V) : pderiv j D = 0 := by simp [D]
  let J := Ideal.span (Set.range R)
  have hh (o) : D * polynomial T (shift e a) o ∈ J := by
    unfold D
    rw [show Q ^ p = Q ^ (p - 1) * Q by rw [← pow_succ, Nat.sub_add_cancel hp],
      mul_assoc, mul_assoc]
    exact J.mul_mem_left _ (J.mul_mem_left _ (h o))
  choose H hH using fun o => (Submodule.mem_span_range_iff_exists_fun _).mp (hh o)
  refine ⟨H, fun x o => ?_⟩
  have heq : ∑ k, R k * H o k = D * polynomial T (shift e a) o := by
    rw [← hH o]
    exact sum_congr rfl fun k _ => mul_comm _ _
  rw [← map_sum, ← diff_sum, heq, diff_factor _ _ _ _ (fun _ => hD _), recover he,
    map_mul, hd, one_mul, eval_C]

theorem split_derivatives {V K ι ο : Type} [Field K] [Nonempty ι] {n : ℕ}
    (hn : 0 < n) (e : Fin n × ι → V) (b : V → K)
    (R : MvPolynomial V K) (H : ο → MvPolynomial V K) (hr : eval b R = 0)
    (u v : List (Fin n)) (hd : ∀ i ∈ u, i ∉ v) :
    ∃ P : Piece n ι ο K, ∀ x o, P.entry x o =
      eval b (diff (fun i => e (i, x i)) u R) *
      eval b (diff (fun i => e (i, x i)) v (H o)) := by
  by_cases hu : u = []
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨⟨⟨univ, univ_nonempty, fun _ => 0⟩, fun _ _ => 0⟩, by simp [Piece.entry, hu, diff, hr]⟩
  apply piece_of_local u.toFinset (by simpa using hu)
  · intro x y he
    exact congrArg (eval b) (diff_congr _ _ _ (fun i hi =>
      congrArg (fun j => e (i, j)) (he i (List.mem_toFinset.mpr hi))) R)
  intro x y he o
  exact congrArg (eval b) (diff_congr _ _ _ (fun i hi =>
    congrArg (fun j => e (i, j)) (he i (fun h => hd i (List.mem_toFinset.mp h) hi))) (H o))

theorem decompose {V K ι ο A : Type} [Field K] [Nonempty ι] [Fintype A] {n : ℕ}
    (hn : 0 < n) (e : Fin n × ι → V)
    (T : Tensor n ι ο K) (b : V → K) (R : A → MvPolynomial V K)
    (H : ο → A → MvPolynomial V K) (hr : ∀ k, eval b (R k) = 0)
    (h : ∀ x o, T x o = ∑ k, eval b (diff (fun i => e (i, x i)) univ.toList (R k * H o k))) :
    rank T ≤ Fintype.card A * 2 ^ n := by
  obtain ⟨I, hI, u, v, hc, hu, he⟩ := distribute V K (univ : Finset (Fin n)).toList univ.nodup_toList
  choose P hP using fun t : A × I => split_derivatives hn e b (R t.1) (fun o => H o t.1)
    (hr t.1) (u t.2) (v t.2) (hu t.2).2.2
  have hh : Represents P T := by
    intro x o
    rw [h, Fintype.sum_prod_type]
    simp only [he, map_sum, map_mul, hP]
  simpa [hc] using rank_le hh

theorem extract {V K ι ο : Type} [Field K] [Fintype ι] [Infinite K] {n p : ℕ} [CharP K p]
    (hp : 0 < p) (hn : 0 < n) (T : Tensor n ι ο K) (e : Fin n × ι → V) (he : Function.Injective e)
    (y : Fin n → ι → MvPolynomial V K) (q : Fin n → MvPolynomial V K)
    (t : Finset (Fin n × ι)) (hq : ∀ i, q i ≠ 0)
    (hy : ∀ i j, (i, j) ∉ t → y i j = q i * X (e (i, j))) (hz : ∀ o, polynomial T y o = 0) :
    rank T ≤ t.card * 2 ^ n := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let P : Empty → Piece n ι ο K := Empty.elim
    have hh : Represents P T := fun x => isEmptyElim (x ⟨0, hn⟩)
    exact (rank_le hh).trans (by simp)
  | inr h =>
    obtain ⟨b, a, R, hb, hr, hi⟩ := errors e y q t hq hy
    obtain ⟨H, hH⟩ := normalize hp e he T a R _ b hb
      (fun o => ideal_member T e y q a _ hi o (hz o))
    simpa using decompose hn e T b R H hr hH

/-! ## Associated multilinear form on the direct sum of all `n + 1` coordinate spaces -/

abbrev Variables (n : ℕ) (ι ο : Type) := (Fin n × ι) ⊕ ο

abbrev Form (n : ℕ) (ι ο K : Type) [Field K] := MvPolynomial (Variables n ι ο) K

def multilinear {K ι ο : Type} [Field K] [Fintype ι] [Fintype ο] {n : ℕ}
    (T : Tensor n ι ο K) : Form n ι ο K :=
  ∑ o, X (Sum.inr o) * polynomial T (shift Sum.inl 0) o

end Extraction

end
end
end TruthMines.Core.Algebra.PartitionRank
