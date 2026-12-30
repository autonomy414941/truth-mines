module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Basic

/-!
# Shared tools for Artinian minor certificates

The Fröberg computations use the same Hilbert series, exponent enumeration, indexed
trees and rank arguments. The row and column encodings depend on the monomial keys.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Algebra.ArtinianMinorEngine

open MvPolynomial Module
open scoped BigOperators Matrix

/-- Balanced indexed binary tree for `O(log m)` random access without deep linear recursion. -/
inductive BTree (α : Type) where
  | empty : BTree α
  | leaf : α → BTree α
  | node : Nat → BTree α → BTree α → BTree α

/-- Looks up index `idx` in `BTree α`, returning `dflt` if out of bounds. -/
def BTree.getD {α : Type} (dflt : α) (t : BTree α) (idx : Nat) : α :=
  match t with
  | .empty => dflt
  | .leaf v => if idx == 0 then v else dflt
  | .node leftSz l r =>
    if idx < leftSz then l.getD dflt idx else r.getD dflt (idx - leftSz)

/-- Checks predicate `p` at every leaf of `BTree α`. -/
def BTree.all {α : Type} (p : α → Bool) : BTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node _ l r => l.all p && r.all p

theorem BTree.all_getD {α : Type} (p : α → Bool) (dflt : α) (hdflt : p dflt = true)
    (t : BTree α) (hall : t.all p = true) (idx : ℕ) :
    p (t.getD dflt idx) = true := by
  induction t generalizing idx with
  | empty => simpa [BTree.getD] using hdflt
  | leaf v =>
    simp only [BTree.all] at hall
    unfold BTree.getD
    split_ifs
    · exact hall
    · exact hdflt
  | node leftSz l r ihl ihr =>
    simp only [BTree.all, Bool.and_eq_true] at hall
    unfold BTree.getD
    split_ifs
    · exact ihl hall.1 idx
    · exact ihr hall.2 (idx - leftSz)

/-! ## Computable Fröberg Power-Series Coefficients and Truncated Hilbert Function -/

/-- The `j`-th coefficient of `(1 - t^d)^r / (1 - t)^n` (`d ≥ 1, n ≥ 1`). -/
def frobergUntruncatedCoeff (n d r j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j / d + 1),
    (-1 : ℤ) ^ i * (Nat.choose r i : ℤ) * (Nat.choose (j - i * d + (n - 1)) (n - 1) : ℤ)

/-- Fröberg's predicted Hilbert function `[(1 - t^d)^r / (1 - t)^n]_+`: equals the `j`-th
coefficient of `(1 - t^d)^r / (1 - t)^n` while all coefficients up to degree `j` are strictly
positive, and `0` from the first non-positive coefficient onward. -/
def frobergPredictedHilbert (n d r j : ℕ) : ℕ :=
  if ∀ m ≤ j, 0 < frobergUntruncatedCoeff n d r m then
    (frobergUntruncatedCoeff n d r j).toNat
  else 0

/-- Formal power-series verification in `PowerSeries ℤ`: `(1 - X^d)^r * ∑_{k ≥ 0} C(k+n-1, n-1) X^k`
has `j`-th coefficient `frobergUntruncatedCoeff n d r j` for all `d ≥ 1`. -/
theorem coeff_powerSeries_eq_frobergUntruncatedCoeff (n d r j : ℕ) (hd : 1 ≤ d) :
    PowerSeries.coeff j
      ((1 - (PowerSeries.X : PowerSeries ℤ) ^ d) ^ r *
        PowerSeries.mk (fun k => (Nat.choose (k + (n - 1)) (n - 1) : ℤ))) =
      frobergUntruncatedCoeff n d r j := by
  have hbinom :
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) ^ r =
        ∑ i ∈ Finset.range (r + 1),
          PowerSeries.C ((-1 : ℤ) ^ i * (Nat.choose r i : ℤ)) *
            ((PowerSeries.X : PowerSeries ℤ) ^ (i * d)) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm d i]
    have hcast : ((Nat.choose r i : ℕ) : PowerSeries ℤ) = PowerSeries.C (Nat.choose r i : ℤ) := by
      simp
    have hsign : ((-1 : PowerSeries ℤ) ^ i) = PowerSeries.C ((-1 : ℤ) ^ i) := by
      simp [map_pow, map_neg, map_one]
    rw [hcast, hsign, map_mul]
    ring
  rw [hbinom, Finset.sum_mul, map_sum]
  have hterm : ∀ i : ℕ,
      PowerSeries.coeff j
        ((PowerSeries.C ((-1 : ℤ) ^ i * (Nat.choose r i : ℤ)) *
            ((PowerSeries.X : PowerSeries ℤ) ^ (i * d))) *
          PowerSeries.mk (fun k => (Nat.choose (k + (n - 1)) (n - 1) : ℤ))) =
        if i ≤ j / d then
          (-1 : ℤ) ^ i * (Nat.choose r i : ℤ) * (Nat.choose (j - i * d + (n - 1)) (n - 1) : ℤ)
        else 0 := by
    intro i
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    have hiff : i * d ≤ j ↔ i ≤ j / d := by
      rw [mul_comm, Nat.le_div_iff_mul_le (by omega), mul_comm]
    by_cases hij : i * d ≤ j
    · have hij' : i ≤ j / d := hiff.mp hij
      rw [ite_eq_left_of_eq_true _ _ (eq_true hij), ite_eq_left_of_eq_true _ _ (eq_true hij')]
      simp [mul_assoc]
    · have hij' : ¬ i ≤ j / d := fun h => hij (hiff.mpr h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hij), ite_eq_right_of_eq_false _ _ (eq_false hij')]
      simp
  simp_rw [hterm]
  unfold frobergUntruncatedCoeff
  by_cases hrj : j / d ≤ r
  · rw [← Finset.sum_filter]
    have hfilt : (Finset.range (r + 1)).filter (fun i => i ≤ j / d) = Finset.range (j / d + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
  · have hleft :
        (∑ x ∈ Finset.range (r + 1),
          if x ≤ j / d then
            (-1 : ℤ) ^ x * (Nat.choose r x : ℤ) * (Nat.choose (j - x * d + (n - 1)) (n - 1) : ℤ)
          else 0) =
        ∑ x ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ x * (Nat.choose r x : ℤ) * (Nat.choose (j - x * d + (n - 1)) (n - 1) : ℤ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      have hxle : x ≤ j / d := by omega
      exact ite_eq_left_of_eq_true _ _ (eq_true hxle)
    rw [hleft]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun x hx hnx => ?_
    rw [Finset.mem_range] at hx hnx
    have hgt : r < x := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]

/-! ## Finite Enumeration and Cardinality of Homogeneous Exponent Tuples -/

/-- Prepend embedding `(Fin m → ℕ) ↪ (Fin (m + 1) → ℕ)` with fixed head `a`. -/
def consNatEmb (m a : ℕ) : (Fin m → ℕ) ↪ (Fin (m + 1) → ℕ) where
  toFun t := Fin.cons (α := fun _ => ℕ) a t
  inj' t₁ t₂ h := by
    funext i
    have := congrFun h i.succ
    simpa using this

@[simp]
theorem consNatEmb_apply (m a : ℕ) (t : Fin m → ℕ) :
    consNatEmb m a t = Fin.cons (α := fun _ => ℕ) a t := rfl

/-- Set of multi-indices `(d : Fin m → ℕ)` summing to `j`, constructed recursively as a `Finset`. -/
def tupleSumFinset : (m j : ℕ) → Finset (Fin m → ℕ)
  | 0, 0 => {Fin.elim0}
  | 0, _ + 1 => ∅
  | m + 1, j =>
    (Finset.range (j + 1)).biUnion fun a =>
      (tupleSumFinset m (j - a)).map (consNatEmb m a)

theorem mem_tupleSumFinset {m j : ℕ} (v : Fin m → ℕ) :
    v ∈ tupleSumFinset m j ↔ ∑ i : Fin m, v i = j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero =>
      simp only [tupleSumFinset, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty,
        iff_true]
      funext i
      exact i.elim0
    | succ j =>
      simp [tupleSumFinset]
  | succ m ih =>
    simp only [tupleSumFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      rw [ih] at ht
      rw [Fin.sum_univ_succ]
      simp only [consNatEmb_apply, Fin.cons_zero, Fin.cons_succ, ht]
      omega
    · intro hsum
      rw [Fin.sum_univ_succ] at hsum
      refine ⟨v 0, by omega, fun i => v i.succ, ?_, ?_⟩
      · rw [ih]
        omega
      · funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro k
          simp

private theorem sum_range_choose_sub (m j : ℕ) :
    ∑ a ∈ Finset.range (j + 1), Nat.choose (j - a + m) m = Nat.choose (j + (m + 1)) (m + 1) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hshift :
        (∑ k ∈ Finset.range (j + 1), Nat.choose (j + 1 - (k + 1) + m) m) =
          ∑ k ∈ Finset.range (j + 1), Nat.choose (j - k + m) m := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      omega
    rw [hshift, ih, add_comm]
    have h1 : j + 1 + m = j + m + 1 := by omega
    have h2 : j + (m + 1) = j + m + 1 := by omega
    have h3 : j + 1 + (m + 1) = (j + m + 1) + 1 := by omega
    rw [h1, h2, h3]
    exact Nat.choose_succ_succ (j + m + 1) m

theorem card_tupleSumFinset (m j : ℕ) :
    (tupleSumFinset (m + 1) j).card = Nat.choose (j + m) m := by
  induction m generalizing j with
  | zero =>
    simp only [tupleSumFinset, Nat.add_zero, Nat.choose_zero_right]
    rw [Finset.card_biUnion]
    · have hterm : ∀ a ∈ Finset.range (j + 1),
          ((tupleSumFinset 0 (j - a)).map (consNatEmb 0 a)).card = if a = j then 1 else 0 := by
        intro a ha
        rw [Finset.mem_range] at ha
        rw [Finset.card_map]
        by_cases haj : a = j
        · subst haj
          simp [tupleSumFinset]
        · obtain ⟨k, hk⟩ : ∃ k, j - a = k + 1 := ⟨j - a - 1, by omega⟩
          rw [hk]
          simp [tupleSumFinset, haj]
      rw [Finset.sum_congr rfl hterm]
      simp
    · intro a _ b _ hab
      change Disjoint ((tupleSumFinset 0 (j - a)).map (consNatEmb 0 a))
        ((tupleSumFinset 0 (j - b)).map (consNatEmb 0 b))
      rw [Finset.disjoint_left]
      intro v hva hvb
      simp only [Finset.mem_map] at hva hvb
      rcases hva with ⟨ta, _, rfl⟩
      rcases hvb with ⟨tb, _, hcons⟩
      have := congrFun hcons 0
      simp only [consNatEmb_apply, Fin.cons_zero] at this
      exact hab this.symm
  | succ m ih =>
    have hcard :
        (tupleSumFinset (m + 2) j).card =
          ∑ a ∈ Finset.range (j + 1), (tupleSumFinset (m + 1) (j - a)).card := by
      unfold tupleSumFinset
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => Finset.card_map _
      · intro a _ b _ hab
        change Disjoint ((tupleSumFinset (m + 1) (j - a)).map (consNatEmb (m + 1) a))
          ((tupleSumFinset (m + 1) (j - b)).map (consNatEmb (m + 1) b))
        rw [Finset.disjoint_left]
        intro v hva hvb
        simp only [Finset.mem_map] at hva hvb
        rcases hva with ⟨ta, _, rfl⟩
        rcases hvb with ⟨tb, _, hcons⟩
        have := congrFun hcons 0
        simp only [consNatEmb_apply, Fin.cons_zero] at this
        exact hab this.symm
    rw [hcard]
    simp_rw [ih]
    exact sum_range_choose_sub m j

noncomputable section

/-- Canonical equivalence `(Fin m →₀ ℕ) ≃ (Fin m → ℕ)`. -/
def finsuppEquivFun (m : ℕ) : (Fin m →₀ ℕ) ≃ (Fin m → ℕ) :=
  Finsupp.equivFunOnFinite

/-- Strictly ordered index pairs `(a, b) ∈ Fin r × Fin r` with `a < b`. -/
def koszulPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  (Finset.univ : Finset (Fin r × Fin r)).filter fun p => p.1 < p.2

theorem card_koszulPairs (r : ℕ) : (koszulPairs r).card = Nat.choose r 2 := by
  induction r with
  | zero =>
    simp [koszulPairs]
  | succ r ih =>
    have hpart :
        (koszulPairs (r + 1)).card =
          ((koszulPairs (r + 1)).filter (fun p => p.2 ≠ Fin.last r)).card +
            ((koszulPairs (r + 1)).filter (fun p => p.2 = Fin.last r)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      · rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h1.2 h2.2
    have h1 : ((koszulPairs (r + 1)).filter (fun p => p.2 ≠ Fin.last r)).card =
        (koszulPairs r).card := by
      symm
      refine Finset.card_bij (fun (p : Fin r × Fin r) _ => (p.1.castSucc, p.2.castSucc))
        (fun p hp => ?_) (fun p₁ _ p₂ _ h => ?_) (fun q hq => ?_)
      · simp only [koszulPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hp, ?_⟩
        intro heq
        have := congrArg Fin.val heq
        simp at this
        omega
      · cases p₁; cases p₂
        have h1' := congrArg (fun x => x.1.1) h
        have h2' := congrArg (fun x => x.2.1) h
        ext
        · exact h1'
        · exact h2'
      · simp only [koszulPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hlt2 : q.2.1 < r := by
          have := q.2.isLt
          have hne : q.2.1 ≠ r := fun h => hq.2 (Fin.ext h)
          omega
        have hq12 : q.1.1 < q.2.1 := hq.1
        have hlt1 : q.1.1 < r := lt_trans hq12 hlt2
        refine ⟨(⟨q.1.1, hlt1⟩, ⟨q.2.1, hlt2⟩), ?_, ?_⟩
        · simp only [koszulPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hq12
        · ext <;> rfl
    have h2 : ((koszulPairs (r + 1)).filter (fun p => p.2 = Fin.last r)).card = r := by
      refine Eq.trans ?_ (Finset.card_fin r)
      symm
      refine Finset.card_bij (fun (a : Fin r) _ => (a.castSucc, Fin.last r))
        (fun a _ => ?_) (fun a₁ _ a₂ _ h => ?_) (fun q hq => ?_)
      · simp [koszulPairs, Fin.castSucc_lt_last a]
      · exact Fin.ext (congrArg (fun x => x.1.1) h)
      · simp only [koszulPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hlt1 : q.1.1 < r := by
          have hq12 : q.1.1 < q.2.1 := hq.1
          have hq2 : q.2.1 = r := congrArg Fin.val hq.2
          omega
        exact ⟨⟨q.1.1, hlt1⟩, Finset.mem_univ _, Prod.ext (Fin.ext rfl) hq.2.symm⟩
    rw [hpart, h1, h2, ih]
    have hchoose1 : r = Nat.choose r 1 := (Nat.choose_one_right r).symm
    nth_rw 2 [hchoose1]
    rw [add_comm (Nat.choose r 2) (Nat.choose r 1)]
    exact (Nat.choose_succ_succ r 1).symm

theorem zmod2_indicator_xor (p q : Bool) :
    (if p then (1 : ZMod 2) else 0) + (if q then (1 : ZMod 2) else 0) =
      if xor p q then (1 : ZMod 2) else 0 := by
  cases p <;> cases q <;> decide

theorem intCast_ne_zero_of_zmod2_ne_zero {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2) {z : ℤ} (hz : (z : ZMod 2) ≠ 0) :
    (z : K) ≠ 0 := by
  have hnot_dvd : ¬ (2 : ℤ) ∣ z := by
    intro hdvd
    exact hz ((CharP.intCast_eq_zero_iff (ZMod 2) 2 z).mpr hdvd)
  rcases hchar with h0 | h2
  · have : CharZero K := h0
    have hzne : z ≠ 0 := fun h => hnot_dvd (h ▸ dvd_zero 2)
    exact Int.cast_ne_zero.mpr hzne
  · intro hk0
    have hdvd_rc : (ringChar K : ℤ) ∣ z :=
      (CharP.intCast_eq_zero_iff K (ringChar K) z).mp hk0
    rw [h2] at hdvd_rc
    exact hnot_dvd hdvd_rc

/-- Every `Rows × Fin k` matrix over a field with linearly independent columns admits a `k × k`
row selection with nonzero determinant, proved by Schur-complement induction on `k`. -/
theorem exists_row_submatrix_det_ne_zero {K : Type*} [Field K] :
    ∀ (k : ℕ) {Rows : Type*} [Fintype Rows] (M : Matrix Rows (Fin k) K),
      LinearIndependent K (fun p : Fin k => fun d : Rows => M d p) →
      ∃ rowSel : Fin k → Rows, (M.submatrix rowSel id).det ≠ 0
  | 0, Rows, _, M, _ =>
    ⟨Fin.elim0, by simp [Matrix.det_fin_zero]⟩
  | k + 1, Rows, _, M, hli => by
    classical
    let eSum : Fin k ⊕ Unit ≃ Fin (k + 1) :=
      (Equiv.sumCongr (Equiv.refl (Fin k)) (finOneEquiv.symm)).trans finSumFinEquiv
    let M₀ : Matrix Rows (Fin k) K := fun d p => M d (eSum (Sum.inl p))
    have hli₀ : LinearIndependent K (fun p : Fin k => fun d : Rows => M₀ d p) :=
      hli.comp (fun p => eSum (Sum.inl p)) (fun a b h => Sum.inl_injective (eSum.injective h))
    obtain ⟨rowSel₀, hdet₀⟩ := exists_row_submatrix_det_ne_zero k M₀ hli₀
    let A : Matrix (Fin k) (Fin k) K := M₀.submatrix rowSel₀ id
    have hUnitA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (IsUnit.mk0 A.det hdet₀)
    let _instInvA : Invertible A := hUnitA.invertible
    let bCol : Matrix (Fin k) Unit K := fun i _ => M (rowSel₀ i) (eSum (Sum.inr ()))
    let w : Fin k → K := fun p => (⅟A * bCol) p ()
    let v : Rows → K := fun d =>
      M d (eSum (Sum.inr ())) - ∑ p : Fin k, w p * M₀ d p
    have hv_ne : v ≠ 0 := by
      intro hv0
      let coeff : Fin (k + 1) → K := fun q =>
        match eSum.symm q with
        | Sum.inl p => - w p
        | Sum.inr () => 1
      have hcomb : ∑ q : Fin (k + 1), coeff q • (fun d : Rows => M d q) = 0 := by
        rw [← eSum.sum_comp]
        simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.sum_singleton]
        funext d
        have h1 : coeff (eSum (Sum.inr ())) = 1 := by simp [coeff]
        have h2 : ∀ p : Fin k, coeff (eSum (Sum.inl p)) = - w p := fun p => by simp [coeff]
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, one_mul,
          neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
        have hvd : v d = 0 := congrFun hv0 d
        unfold v M₀ at hvd
        rw [sub_eq_zero] at hvd
        rw [hvd]
        abel
      have hcoeff0 := Fintype.linearIndependent_iff.mp hli coeff hcomb (eSum (Sum.inr ()))
      simp [coeff] at hcoeff0
    obtain ⟨dLast, hdLast⟩ : ∃ d : Rows, v d ≠ 0 := by
      by_contra hall
      apply hv_ne
      funext d
      by_contra hne
      exact hall ⟨d, hne⟩
    let rowSum : Fin k ⊕ Unit → Rows := Sum.elim rowSel₀ (fun _ => dLast)
    let rowSel : Fin (k + 1) → Rows := rowSum ∘ eSum.symm
    refine ⟨rowSel, ?_⟩
    let Bsum : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) K := M.submatrix rowSum eSum
    have hB_eq : (M.submatrix rowSel id).submatrix eSum eSum = Bsum := by
      ext x y
      simp [Bsum, rowSel]
    have hdet_eq : (M.submatrix rowSel id).det = Bsum.det := by
      have hsub_det := Matrix.det_submatrix_equiv_self eSum (M.submatrix rowSel id)
      rw [hB_eq] at hsub_det
      exact hsub_det.symm
    rw [hdet_eq]
    let cRow : Matrix Unit (Fin k) K := fun _ p => M₀ dLast p
    let dBot : Matrix Unit Unit K := fun _ _ => M dLast (eSum (Sum.inr ()))
    have hBlocks : Bsum = Matrix.fromBlocks A bCol cRow dBot := by
      ext (i | u) (p | u') <;> rfl
    rw [hBlocks, Matrix.det_fromBlocks₁₁, Matrix.det_unique (dBot - cRow * ⅟A * bCol)]
    have hschur : (dBot - cRow * ⅟A * bCol) default default = v dLast := by
      rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
      dsimp only [dBot, cRow, v, w, PUnit.default_eq_unit]
      congr 1
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hschur]
    exact mul_ne_zero hdet₀ hdLast

theorem exists_nonsingular_submatrix_of_span_finrank
    {K : Type*} [Field K] {RowIdx ColIdx : Type*} [Fintype RowIdx] [Fintype ColIdx]
    (M : RowIdx → ColIdx → K) (k : ℕ)
    (hdim : Module.finrank K (Submodule.span K (Set.range fun col d => M d col)) = k) :
    ∃ (rowSel : Fin k → RowIdx) (colSel : Fin k → ColIdx),
      ((Matrix.of M).submatrix rowSel colSel).det ≠ 0 := by
  obtain ⟨bSet, hb_sub, hb_span, hli_b⟩ :=
    exists_linearIndependent K (Set.range fun col d => M d col)
  rcases ((Set.finite_range (fun col d => M d col)).subset hb_sub).nonempty_fintype with ⟨_⟩
  have hrange_b : Set.range ((↑) : bSet → (RowIdx → K)) = bSet := Subtype.range_coe
  let bBasis : Module.Basis bSet K ↥(Submodule.span K (Set.range fun col d => M d col)) :=
    (Module.Basis.span hli_b).map (LinearEquiv.ofEq _ _ (by rw [hrange_b, hb_span]))
  have hcard_b : Fintype.card bSet = k := (Module.finrank_eq_card_basis bBasis).symm.trans hdim
  let eb : Fin k ≃ bSet := (Fintype.equivFinOfCardEq hcard_b).symm
  let colSel : Fin k → ColIdx := fun p => Classical.choose (hb_sub (eb p).2)
  have hcolSel_eq : ∀ p : Fin k, (fun d => M d (colSel p)) = (eb p).1 :=
    fun p => Classical.choose_spec (hb_sub (eb p).2)
  have hli_fin : LinearIndependent K (fun p : Fin k => fun d : RowIdx => M d (colSel p)) := by
    have hcomp :
        (fun p : Fin k => fun d : RowIdx => M d (colSel p)) =
          ((↑) : bSet → (RowIdx → K)) ∘ eb := by
      funext p
      exact hcolSel_eq p
    rw [hcomp]
    exact hli_b.comp eb eb.injective
  obtain ⟨rowSel, hdet₀⟩ := exists_row_submatrix_det_ne_zero k
    (Matrix.of fun d p => M d (colSel p)) hli_fin
  exact ⟨rowSel, colSel, hdet₀⟩

theorem le_span_finrank_of_submatrix_det_ne_zero
    {K : Type*} [Field K] {RowIdx ColIdx : Type*} [Fintype RowIdx] [Fintype ColIdx]
    (M : RowIdx → ColIdx → K) {k : ℕ}
    (rowSel : Fin k → RowIdx) (colSel : Fin k → ColIdx)
    (hdet : ((Matrix.of M).submatrix rowSel colSel).det ≠ 0) :
    k ≤ Module.finrank K (Submodule.span K (Set.range fun col d => M d col)) := by
  have hli_c : LinearIndependent K (fun p : Fin k => fun d : RowIdx => M d (colSel p)) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hmul : ((Matrix.of M).submatrix rowSel colSel) *ᵥ v = 0 := by
      funext i
      have hi := congrFun hv (rowSel i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      rw [Matrix.mulVec, dotProduct]
      simpa [Matrix.submatrix_apply, Matrix.of_apply, mul_comm] using hi
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
  let S_c := Submodule.span K (Set.range fun col : ColIdx => fun d : RowIdx => M d col)
  let w_c : Fin k → S_c := fun p =>
    ⟨fun d => M d (colSel p), Submodule.subset_span ⟨colSel p, rfl⟩⟩
  have hli_wc : LinearIndependent K w_c := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    apply Fintype.linearIndependent_iff.mp hli_c v
    have hv' : S_c.subtype (∑ i : Fin k, v i • w_c i) = 0 := by rw [hv, map_zero]
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using hv'
  simpa using hli_wc.fintype_card_le_finrank

/-- A minor nonzero at one specialization gives a principal open set where
the dimension of the column span is at least its value at that point. -/
theorem exists_minor_of_specialization {K : Type*} [Field K]
    {σ Row Col : Type*} [Fintype Row] [Fintype Col]
    (U : Matrix Row Col (MvPolynomial σ K)) (M : (σ → K) → Row → Col → K)
    (heval : ∀ c x y, MvPolynomial.eval c (U x y) = M c x y)
    (c₀ : σ → K) (k : ℕ)
    (hk : Module.finrank K (Submodule.span K (Set.range fun y x => M c₀ x y)) = k) :
    ∃ Δ : MvPolynomial σ K, MvPolynomial.eval c₀ Δ ≠ 0 ∧
      ∀ c, MvPolynomial.eval c Δ ≠ 0 →
        k ≤ Module.finrank K (Submodule.span K (Set.range fun y x => M c x y)) := by
  obtain ⟨rows, cols, hdet⟩ := exists_nonsingular_submatrix_of_span_finrank (M c₀) k hk
  let Δ := (U.submatrix rows cols).det
  have hΔ : ∀ c, MvPolynomial.eval c Δ =
      ((Matrix.of (M c)).submatrix rows cols).det := by
    intro c
    unfold Δ
    rw [RingHom.map_det (MvPolynomial.eval c)]
    congr 1
    ext x y
    exact heval c (rows x) (cols y)
  refine ⟨Δ, by rw [hΔ]; exact hdet, fun c hc => ?_⟩
  rw [hΔ] at hc
  exact le_span_finrank_of_submatrix_det_ne_zero (M c) rows cols hc

/-- Coordinates identify a homogeneous ideal piece with the span of the columns
of its Macaulay matrix, for any number of variables and generator degree. -/
theorem finrank_eq_span_of_macaulayMap {K : Type*} [Field K] {n r j e : ℕ} (hj : e ≤ j)
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous e)
    (exps : ℕ → Finset (Fin n →₀ ℕ))
    (mem_exps : ∀ {k} (d : Fin n →₀ ℕ), d ∈ exps k ↔ d.degree = k)
    (I : Submodule K ↥(homogeneousSubmodule (Fin n) K j))
    (M : (Fin r → ↥(homogeneousSubmodule (Fin n) K (j - e))) →ₗ[K]
      ↥(homogeneousSubmodule (Fin n) K j))
    (hI : I = LinearMap.range M)
    (hmem : ∀ p : ↥(homogeneousSubmodule (Fin n) K j),
      p ∈ I ↔ (p : MvPolynomial (Fin n) K) ∈ Ideal.span (Set.range F))
    (hM : ∀ g, (M g : MvPolynomial (Fin n) K) =
      ∑ i, (g i : MvPolynomial (Fin n) K) * F i)
    (entry : ↥(exps j) → Fin r × ↥(exps (j - e)) → K)
    (hentry : ∀ d col, entry d col =
      (MvPolynomial.monomial col.2.1 (1 : K) * F col.1).coeff d.1) :
    Module.finrank K I =
      Module.finrank K (Submodule.span K (Set.range fun col d => entry d col)) := by
  let coordMap : ↥(homogeneousSubmodule (Fin n) K j) →ₗ[K] (↥(exps j) → K) :=
    { toFun := fun p d => (p : MvPolynomial (Fin n) K).coeff d.1
      map_add' := fun p₁ p₂ => by
        funext d
        exact map_add (MvPolynomial.coeffAddMonoidHom d.1)
          (p₁ : MvPolynomial (Fin n) K) (p₂ : MvPolynomial (Fin n) K)
      map_smul' := fun _ _ => by funext d; simp }
  have hcoord_inj : Function.Injective coordMap := by
    intro p₁ p₂ h
    ext1
    ext d
    by_cases hd : d.degree = j
    · exact congrFun h ⟨d, (mem_exps d).mpr hd⟩
    · rw [(p₁.2).coeff_eq_zero hd, (p₂.2).coeff_eq_zero hd]
  let targetSpan := Submodule.span K
    (Set.range fun col : Fin r × ↥(exps (j - e)) =>
      fun d : ↥(exps j) => entry d col)
  have hspan_eq : I.map coordMap = targetSpan := by
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      rw [hI] at hp
      rcases LinearMap.mem_range.mp hp with ⟨g, rfl⟩
      have hg_expand : ∀ i : Fin r,
          (g i : MvPolynomial (Fin n) K) =
            ∑ u ∈ (exps (j - e)).attach,
              ((g i : MvPolynomial (Fin n) K).coeff u.1) •
                MvPolynomial.monomial u.1 (1 : K) := by
        intro i
        have hgi : (g i : MvPolynomial (Fin n) K).IsHomogeneous (j - e) := (g i).2
        ext d
        simp only [MvPolynomial.coeff_sum, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
          MvPolynomial.coeff_monomial]
        by_cases hd : d.degree = j - e
        · let u₀ : ↥(exps (j - e)) := ⟨d, (mem_exps d).mpr hd⟩
          have hite : ∀ u ∈ (exps (j - e)).attach,
              (if u.1 = d then (g i : MvPolynomial (Fin n) K).coeff u.1 else 0) =
                if u = u₀ then (g i : MvPolynomial (Fin n) K).coeff d else 0 := by
            intro u _
            by_cases hu : u = u₀
            · subst hu; simp [u₀]
            · have hne : u.1 ≠ d := fun h => hu (Subtype.ext h)
              simp [hu, hne]
          rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ u₀]
          have hmem : u₀ ∈ (exps (j - e)).attach := Finset.mem_attach _ u₀
          exact (ite_eq_left_of_eq_true _ _ (eq_true hmem)).symm
        · rw [hgi.coeff_eq_zero hd]
          symm
          refine Finset.sum_eq_zero fun u _ => ?_
          have hu_deg : u.1.degree = j - e := (mem_exps u.1).mp u.2
          have hne : u.1 ≠ d := fun h => hd (h ▸ hu_deg)
          exact ite_eq_right_of_eq_false _ _ (eq_false hne)
      have hexpr :
          coordMap (M g) =
            ∑ col : Fin r × ↥(exps (j - e)),
              ((g col.1 : MvPolynomial (Fin n) K).coeff col.2.1) •
                (fun d : ↥(exps j) => entry d col) := by
        funext d
        simp only [coordMap, hM, LinearMap.coe_mk, AddHom.coe_mk,
          MvPolynomial.coeff_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [hg_expand i]
        rw [Finset.sum_mul, MvPolynomial.coeff_sum, Finset.attach_eq_univ]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Algebra.smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul,
          hentry]
      rw [hexpr]
      refine Submodule.sum_mem _ fun col _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨col, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨col, rfl⟩
      let pCol : ↥(homogeneousSubmodule (Fin n) K j) :=
        ⟨MvPolynomial.monomial col.2.1 (1 : K) * F col.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          have hu : (MvPolynomial.monomial col.2.1 (1 : K)).IsHomogeneous (j - e) :=
            MvPolynomial.isHomogeneous_monomial 1 ((mem_exps col.2.1).mp col.2.2)
          simpa [show (j - e) + e = j by omega] using hu.mul (hF col.1)⟩
      have hp_mem : pCol ∈ I := by
        rw [hmem]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨col.1, rfl⟩)
      refine ⟨pCol, hp_mem, ?_⟩
      funext d
      exact (hentry d col).symm
  let eSub : ↥I ≃ₗ[K] ↥(I.map coordMap) :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨coordMap x.1, Submodule.mem_map_of_mem x.2⟩
        map_add' := fun x y => Subtype.ext (map_add coordMap x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul coordMap r x.1) }
      ⟨fun x y h => Subtype.ext (hcoord_inj (congrArg Subtype.val h)),
       fun y => by
         rcases y.2 with ⟨p, hp, hpeq⟩
         exact ⟨⟨p, hp⟩, Subtype.ext hpeq⟩⟩
  change Module.finrank K ↥I = Module.finrank K ↥targetSpan
  rw [← hspan_eq]
  exact eSub.finrank_eq

end

end TruthMines.Core.Algebra.ArtinianMinorEngine
