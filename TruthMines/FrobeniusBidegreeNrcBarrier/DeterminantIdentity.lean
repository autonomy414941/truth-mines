import TruthMines.FrobeniusBidegreeNrcBarrier.SqFree
import TruthMines.FrobeniusBidegreeNrcBarrier.TruncatedDerivation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Universal Frobenius-Bidegree Determinant Identity

For every odd prime `p`, every `e : ℕ`, every commutative ring `R` of characteristic `p`,
and any `x, y : Fin ((p - 1) * (e + 1)) → R`, this module proves the exact determinant identity

    det (frobeniusBidegreeMatrix p e x y)
      = (-1)^(e + 1) * (∏ i < j, (x j * y i - x i * y j)) * cauchyCoeffFull p e x y.

Here `frobeniusBidegreeMatrix p e x y` is the `M × M` (`M = (p - 1) * (e + 1)`) matrix with
`(i, j)`-entry `x_i^(a + p*b) * y_i^((p - 2 - a) + p*(e - b))` where `a = j % (p - 1)` and
`b = j / (p - 1)`, and `cauchyCoeffFull p e x y` is the coefficient of `X_1 ... X_M` in
`∏_{b=0}^e (∑_i x_i^b y_i^(e - b) X_i)^(p - 1) ∈ R[X_1, ..., X_M] / (X_i^2)`.
-/

namespace TruthMines.FrobeniusBidegreeNrcBarrier

open Finset MvPolynomial Matrix

section BidegreeExponents

/-- Bidegree exponent `a + p * b` for column index `j`, where `a = j % (p - 1)`, `b = j / (p - 1)`. -/
def biDegExp (p j : ℕ) : ℕ :=
  j % (p - 1) + p * (j / (p - 1))

theorem biDegExp_eq_add_div {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    biDegExp p j = j + j / (p - 1) := by
  unfold biDegExp
  have hdiv := Nat.mod_add_div j (p - 1)
  have hp1 : p = (p - 1) + 1 := by omega
  calc
    j % (p - 1) + p * (j / (p - 1))
        = j % (p - 1) + ((p - 1) + 1) * (j / (p - 1)) := by rw [← hp1]
    _ = (j % (p - 1) + (p - 1) * (j / (p - 1))) + j / (p - 1) := by ring
    _ = j + j / (p - 1) := by rw [hdiv]

theorem biDegExp_le {p e : ℕ} (hp : 2 ≤ p) (j : Fin ((p - 1) * (e + 1))) :
    biDegExp p j.val ≤ (p - 2) + p * e := by
  unfold biDegExp
  have hpos : 0 < p - 1 := by omega
  have hmod : j.val % (p - 1) ≤ p - 2 := by
    have := Nat.mod_lt j.val hpos
    omega
  have hdiv : j.val / (p - 1) ≤ e := by
    have hdivlt : j.val / (p - 1) < e + 1 := Nat.div_lt_of_lt_mul j.isLt
    omega
  have hmul : p * (j.val / (p - 1)) ≤ p * e := Nat.mul_le_mul_left p hdiv
  omega

theorem biDegExp_mod_p {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    biDegExp p j % p = j % (p - 1) := by
  unfold biDegExp
  rw [Nat.add_mul_mod_self_left]
  have hlt : j % (p - 1) < p := lt_trans (Nat.mod_lt j (by omega)) (by omega)
  exact Nat.mod_eq_of_lt hlt

theorem biDegExp_div_p {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    biDegExp p j / p = j / (p - 1) := by
  unfold biDegExp
  have hlt : j % (p - 1) < p := lt_trans (Nat.mod_lt j (by omega)) (by omega)
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < p), Nat.div_eq_of_lt hlt, zero_add]

theorem biDegExp_injective {p : ℕ} (hp : 2 ≤ p) : Function.Injective (biDegExp p) := by
  intro i j hij
  have hmod : i % (p - 1) = j % (p - 1) := by
    rw [← biDegExp_mod_p hp i, ← biDegExp_mod_p hp j, hij]
  have hdiv : i / (p - 1) = j / (p - 1) := by
    rw [← biDegExp_div_p hp i, ← biDegExp_div_p hp j, hij]
  rw [← Nat.mod_add_div i (p - 1), ← Nat.mod_add_div j (p - 1), hmod, hdiv]

/-- Inverse of `biDegExp p` on `{n ≤ (p - 2) + p * e | n % p ≠ p - 1}`. -/
def biDegInv {p e : ℕ} (hp : 2 ≤ p) (n : ℕ) (hle : n ≤ (p - 2) + p * e)
    (hmod : n % p ≠ p - 1) : Fin ((p - 1) * (e + 1)) :=
  ⟨n % p + (p - 1) * (n / p), by
    have hmp : n % p < p - 1 := by
      have := Nat.mod_lt n (by omega : 0 < p)
      omega
    have hdp : n / p ≤ e := by
      have hlt : n < p * (e + 1) := by
        have hpe : p * (e + 1) = p + p * e := by ring
        omega
      have : n / p < e + 1 := Nat.div_lt_of_lt_mul hlt
      omega
    have hmul : (p - 1) * (n / p) ≤ (p - 1) * e := Nat.mul_le_mul_left (p - 1) hdp
    have hsum : (p - 1) + (p - 1) * e = (p - 1) * (e + 1) := by ring
    omega⟩

theorem biDegExp_biDegInv {p e : ℕ} (hp : 2 ≤ p) (n : ℕ)
    (hle : n ≤ (p - 2) + p * e) (hmod : n % p ≠ p - 1) :
    biDegExp p (biDegInv hp n hle hmod).val = n := by
  unfold biDegExp biDegInv
  dsimp only
  have hmp : n % p < p - 1 := by
    have := Nat.mod_lt n (by omega : 0 < p)
    omega
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmp]
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < p - 1), Nat.div_eq_of_lt hmp, zero_add]
  exact Nat.mod_add_div n p

/-- Affine Frobenius-bidegree matrix `((x_i)^(biDegExp p j))`. -/
def frobeniusBidegreeMatrixAffine {R : Type*} [CommRing R] (p e : ℕ)
    (x : Fin ((p - 1) * (e + 1)) → R) :
    Matrix (Fin ((p - 1) * (e + 1))) (Fin ((p - 1) * (e + 1))) R :=
  Matrix.of fun i j => x i ^ biDegExp p j.val

/-- Homogeneous Frobenius-bidegree matrix `x_i^(biDegExp p j) * y_i^((p - 2 + p*e) - biDegExp p j)`. -/
def frobeniusBidegreeMatrix {R : Type*} [CommRing R] (p e : ℕ)
    (x y : Fin ((p - 1) * (e + 1)) → R) :
    Matrix (Fin ((p - 1) * (e + 1))) (Fin ((p - 1) * (e + 1))) R :=
  Matrix.of fun i j =>
    x i ^ biDegExp p j.val * y i ^ (((p - 2) + p * e) - biDegExp p j.val)

end BidegreeExponents

section BalancedExpansion

/-- Partial balanced maps assigning each element of `A` to a label in `s`, each label used `p - 1` times. -/
def balancedMaps (p e : ℕ) (s : Finset (Fin (e + 1)))
    (A : Finset (Fin ((p - 1) * (e + 1)))) :
    Finset (Fin ((p - 1) * (e + 1)) → Option (Fin (e + 1))) :=
  Finset.univ.filter fun φ =>
    (∀ i, i ∉ A → φ i = none) ∧
    (∀ i ∈ A, ∃ b ∈ s, φ i = some b) ∧
    (∀ b ∈ s, (A.filter fun i => φ i = some b).card = p - 1)

/-- Full balanced maps `Fin ((p - 1) * (e + 1)) → Fin (e + 1)` with every fiber of size `p - 1`. -/
def balancedFull (p e : ℕ) : Finset (Fin ((p - 1) * (e + 1)) → Fin (e + 1)) :=
  Finset.univ.filter fun φ =>
    ∀ b : Fin (e + 1), (Finset.univ.filter fun i => φ i = b).card = p - 1

theorem frobeniusSocleOpOn_sqOne_eq_balanced {R : Type*} [CommRing R] (p e : ℕ)
    (L : Fin (e + 1) → Fin ((p - 1) * (e + 1)) → R)
    (s : Finset (Fin (e + 1))) (A : Finset (Fin ((p - 1) * (e + 1)))) :
    frobeniusSocleOpOn p e L s sqOne A =
      ((p - 1).factorial : R) ^ s.card *
        ∑ φ ∈ balancedMaps p e s A,
          ∏ i ∈ A, match φ i with | some b => L b i | none => 1 := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    rw [frobeniusSocleOpOn_empty, Finset.card_empty, pow_zero, one_mul]
    change sqOne A = _
    by_cases hA : A = ∅
    · subst hA
      have hbal : balancedMaps p e ∅ ∅ = {fun _ => none} := by
        ext φ
        simp only [balancedMaps, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, not_false_eq_true, forall_const, Finset.mem_singleton]
        constructor
        · intro h; funext i; exact h.1 i
        · rintro rfl; exact ⟨fun _ => rfl, fun _ h => False.elim h, fun _ h => False.elim h⟩
      rw [hbal]
      simp [sqOne]
    · have hbal : balancedMaps p e ∅ A = ∅ := by
        ext φ
        simp only [balancedMaps, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro h
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hA
        rcases h.2.1 i hi with ⟨b, hb, _⟩
        exact False.elim hb
      rw [hbal]
      simp [sqOne, hA]
  | insert b s hb ih =>
    rw [frobeniusSocleOpOn_insert p e L s hb, Module.End.mul_apply, mulLinLM_pow_apply,
      mulLin_iterate_apply, Finset.card_insert_of_notMem hb, pow_succ']
    simp_rw [ih]
    have hpull :
        ∑ t ∈ A.powersetCard (p - 1),
            ((p - 1).factorial : R) * (∏ i ∈ t, L b i) *
              (((p - 1).factorial : R) ^ s.card *
                ∑ ψ ∈ balancedMaps p e s (A \ t),
                  ∏ i ∈ A \ t, match ψ i with | some c => L c i | none => 1) =
        ((p - 1).factorial : R) * ((p - 1).factorial : R) ^ s.card *
          ∑ t ∈ A.powersetCard (p - 1), ∑ ψ ∈ balancedMaps p e s (A \ t),
            (∏ i ∈ t, L b i) * ∏ i ∈ A \ t, match ψ i with | some c => L c i | none => 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      ring
    rw [hpull]
    congr 1
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p' _ => fun i => if i ∈ p'.1 then some b else p'.2 i) ?_ ?_ ?_ ?_
    · intro p' hp'
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, balancedMaps, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp' ⊢
      rcases hp' with ⟨⟨htA, htcard⟩, hnone, hsome, hfib⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i hiA
        have hit : i ∉ p'.1 := fun h => hiA (htA h)
        have hisdiff : i ∉ A \ p'.1 := fun h => hiA (Finset.mem_sdiff.mp h).1
        simp only [hit, ↓reduceIte, hnone i hisdiff]
      · intro i hiA
        by_cases hit : i ∈ p'.1
        · exact ⟨b, Finset.mem_insert_self b s, by simp [hit]⟩
        · rcases hsome i (Finset.mem_sdiff.mpr ⟨hiA, hit⟩) with ⟨c, hcs, hc⟩
          exact ⟨c, Finset.mem_insert_of_mem hcs, by simp [hit, hc]⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcs
        · have hfeq : A.filter (fun i => (if i ∈ p'.1 then some c else p'.2 i) = some c) = p'.1 := by
            ext i
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hiA, heq⟩
              by_cases hit : i ∈ p'.1
              · exact hit
              · simp only [hit, ↓reduceIte] at heq
                rcases hsome i (Finset.mem_sdiff.mpr ⟨hiA, hit⟩) with ⟨d, hds, hd⟩
                rw [hd] at heq
                have : d = c := Option.some.inj heq
                exact False.elim (hb (this ▸ hds))
            · intro hit
              exact ⟨htA hit, by simp [hit]⟩
          rw [hfeq, htcard]
        · have hcb : c ≠ b := fun h => hb (h ▸ hcs)
          have hfeq : A.filter (fun i => (if i ∈ p'.1 then some b else p'.2 i) = some c) =
              (A \ p'.1).filter (fun i => p'.2 i = some c) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_sdiff]
            by_cases hit : i ∈ p'.1
            · simp [hit, hcb.symm]
            · simp [hit]
          rw [hfeq, hfib c hcs]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, balancedMaps, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := by
        ext i
        have hi := congrFun heq i
        constructor
        · intro hi1
          simp only [hi1, ↓reduceIte] at hi
          by_cases hi2 : i ∈ p₂.1
          · exact hi2
          · simp only [hi2, ↓reduceIte] at hi
            have hiA : i ∈ A := hp₁.1.1 hi1
            rcases hp₂.2.2.1 i (Finset.mem_sdiff.mpr ⟨hiA, hi2⟩) with ⟨c, hcs, hc⟩
            rw [hc] at hi
            have : b = c := Option.some.inj hi
            exact False.elim (hb (this ▸ hcs))
        · intro hi2
          simp only [hi2, ↓reduceIte] at hi
          by_cases hi1 : i ∈ p₁.1
          · exact hi1
          · simp only [hi1, ↓reduceIte] at hi
            have hiA : i ∈ A := hp₂.1.1 hi2
            rcases hp₁.2.2.1 i (Finset.mem_sdiff.mpr ⟨hiA, hi1⟩) with ⟨c, hcs, hc⟩
            rw [hc] at hi
            have : c = b := Option.some.inj hi
            exact False.elim (hb (this ▸ hcs))
      have h2 : p₁.2 = p₂.2 := by
        funext i
        by_cases hi1 : i ∈ p₁.1
        · have hi2 : i ∈ p₂.1 := h1 ▸ hi1
          rw [hp₁.2.1 i (by simp [hi1]), hp₂.2.1 i (by simp [hi2])]
        · have hi2 : i ∉ p₂.1 := fun h => hi1 (h1.symm ▸ h)
          have hi := congrFun heq i
          simp only [hi1, hi2, ↓reduceIte] at hi
          exact hi
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro φ hφ
      simp only [balancedMaps, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      rcases hφ with ⟨hnone, hsome, hfib⟩
      let t := A.filter (fun i => φ i = some b)
      let ψ : Fin ((p - 1) * (e + 1)) → Option (Fin (e + 1)) :=
        fun i => if i ∈ t then none else φ i
      refine ⟨⟨t, ψ⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard, balancedMaps, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨⟨Finset.filter_subset _ _, hfib b (Finset.mem_insert_self b s)⟩, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hit : i ∈ t
          · simp [ψ, hit]
          · simp only [ψ, hit, ↓reduceIte]
            have hiA : i ∉ A := fun h => hi (Finset.mem_sdiff.mpr ⟨h, hit⟩)
            exact hnone i hiA
        · intro i hi
          rcases Finset.mem_sdiff.mp hi with ⟨hiA, hit⟩
          rcases hsome i hiA with ⟨c, hc, hφi⟩
          rcases Finset.mem_insert.mp hc with rfl | hcs
          · exact False.elim (hit (Finset.mem_filter.mpr ⟨hiA, hφi⟩))
          · exact ⟨c, hcs, by simp [ψ, hit, hφi]⟩
        · intro c hcs
          have hcb : c ≠ b := fun h => hb (h ▸ hcs)
          have hfeq : (A \ t).filter (fun i => ψ i = some c) = A.filter (fun i => φ i = some c) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_sdiff, ψ, t]
            constructor
            · rintro ⟨⟨hiA, hit⟩, heq⟩
              simp only [hit, ↓reduceIte] at heq
              exact ⟨hiA, heq⟩
            · rintro ⟨hiA, heq⟩
              have hit : ¬ (i ∈ A ∧ φ i = some b) := fun h => hcb (Option.some.inj (heq.symm.trans h.2))
              refine ⟨⟨hiA, hit⟩, ?_⟩
              simp only [hit, ↓reduceIte]
              exact heq
          rw [hfeq, hfib c (Finset.mem_insert_of_mem hcs)]
      · funext i
        by_cases hit : i ∈ t
        · simp only [hit, ↓reduceIte]
          exact (Finset.mem_filter.mp hit).2.symm
        · simp [ψ, hit]
    · intro p' hp'
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp'
      rw [← Finset.prod_sdiff hp'.1.1]
      rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hit : i ∉ p'.1 := (Finset.mem_sdiff.mp hi).2
        simp [hit]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [hi]

theorem frobeniusSocle_univ_eq_balancedFull {R : Type*} [CommRing R] (p e : ℕ)
    (L : Fin (e + 1) → Fin ((p - 1) * (e + 1)) → R) :
    frobeniusSocle p e L Finset.univ =
      ((p - 1).factorial : R) ^ (e + 1) *
        ∑ φ ∈ balancedFull p e, ∏ i : Fin ((p - 1) * (e + 1)), L (φ i) i := by
  unfold frobeniusSocle frobeniusSocleOp
  rw [frobeniusSocleOpOn_sqOne_eq_balanced, Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Finset.sum_bij (fun φ _ => fun i => (φ i).getD 0) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [balancedMaps, balancedFull, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    intro b
    have heq : Finset.univ.filter (fun i => (φ i).getD 0 = b) =
        Finset.univ.filter (fun i => φ i = some b) := by
      ext i
      rcases hφ.2.1 i trivial with ⟨c, hφi⟩
      simp [hφi]
    rw [heq, hφ.2.2 b trivial]
  · intro φ₁ hφ₁ φ₂ hφ₂ h
    simp only [balancedMaps, Finset.mem_filter, Finset.mem_univ, true_and] at hφ₁ hφ₂
    funext i
    rcases hφ₁.2.1 i trivial with ⟨c₁, h1⟩
    rcases hφ₂.2.1 i trivial with ⟨c₂, h2⟩
    have hi := congrFun h i
    rw [h1, h2] at hi ⊢
    simpa using hi
  · intro ψ hψ
    simp only [balancedFull, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    refine ⟨fun i => some (ψ i), ?_, ?_⟩
    · simp only [balancedMaps, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun _ h => False.elim (h trivial),
        fun i _ => ⟨ψ i, rfl⟩, ?_⟩
      intro b _
      have heq : Finset.univ.filter (fun i => some (ψ i) = some b) =
          Finset.univ.filter (fun i => ψ i = b) := by
        ext i; simp
      rw [heq, hψ b]
    · funext i; rfl
  · intro φ hφ
    simp only [balancedMaps, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases hφ.2.1 i trivial with ⟨c, hφi⟩
    simp [hφi]

end BalancedExpansion

section AffineIdentity

variable {p e : ℕ}

/-- The universal balanced symmetric polynomial `m_λ = ∑_{φ balanced} ∏_i X_i^(φ i)` over `ZMod p`. -/
noncomputable def balancedSymPoly (p e : ℕ) :
    MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p) :=
  ∑ φ ∈ balancedFull p e, ∏ i : Fin ((p - 1) * (e + 1)), X i ^ (φ i).val

/-- The product `F = det(vandermonde X) * balancedSymPoly p e` over `ZMod p`. -/
noncomputable def targetPoly (p e : ℕ) :
    MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p) :=
  (Matrix.vandermonde (MvPolynomial.X : Fin ((p - 1) * (e + 1)) →
      MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p))).det * balancedSymPoly p e

theorem targetPoly_eq_signed_cauchy [Fact p.Prime] :
    targetPoly p e =
      (-1 : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) ^ (e + 1) *
        (Matrix.vandermonde (MvPolynomial.X : Fin ((p - 1) * (e + 1)) →
          MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p))).det *
        cauchyCoeffFull p e MvPolynomial.X 1 := by
  have hwilson : ((p - 1).factorial : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) = -1 := by
    rw [← map_natCast C, ZMod.wilsons_lemma p, map_neg, map_one]
  unfold cauchyCoeffFull cauchyCoeff targetPoly balancedSymPoly
  rw [frobeniusSocle_univ_eq_balancedFull, hwilson]
  have hL : ∀ (φ : Fin ((p - 1) * (e + 1)) → Fin (e + 1)),
      ∏ i : Fin ((p - 1) * (e + 1)),
          (X i : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) ^ (φ i).val *
            (1 : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) ^ (e - (φ i).val) =
        ∏ i : Fin ((p - 1) * (e + 1)), X i ^ (φ i).val := by
    intro φ
    refine Finset.prod_congr rfl fun i _ => by simp
  simp_rw [Pi.one_apply, hL]
  have hsign : ((-1 : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) ^ (e + 1)) *
      ((-1 : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) ^ (e + 1)) = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (Matrix.vandermonde X).det * ∑ φ ∈ balancedFull p e, ∏ i, X i ^ (φ i).val
        = 1 * ((Matrix.vandermonde X).det * ∑ φ ∈ balancedFull p e, ∏ i, X i ^ (φ i).val) :=
          (one_mul _).symm
    _ = ((-1) ^ (e + 1) * (-1) ^ (e + 1)) *
          ((Matrix.vandermonde X).det * ∑ φ ∈ balancedFull p e, ∏ i, X i ^ (φ i).val) := by
          rw [hsign]
    _ = (-1) ^ (e + 1) * (Matrix.vandermonde X).det *
          ((-1) ^ (e + 1) * ∑ φ ∈ balancedFull p e, ∏ i, X i ^ (φ i).val) := by
          ring

/-- `balancedSymPoly p e` is invariant under every permutation of variables. -/
theorem rename_balancedSymPoly (σ : Equiv.Perm (Fin ((p - 1) * (e + 1)))) :
    MvPolynomial.rename σ (balancedSymPoly p e) = balancedSymPoly p e := by
  unfold balancedSymPoly
  rw [map_sum]
  refine Finset.sum_bij (fun φ _ => φ ∘ σ.symm) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [balancedFull, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    intro b
    have hcard : (Finset.univ.filter fun i => φ (σ.symm i) = b).card =
        (Finset.univ.filter fun j => φ j = b).card := by
      refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact σ.symm.injective h
      · intro j hj
        refine ⟨σ j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj
    simp only [Function.comp_apply]
    rw [hcard, hφ b]
  · intro φ₁ _ φ₂ _ h
    funext i
    simpa using congrFun h (σ i)
  · intro ψ hψ
    refine ⟨ψ ∘ σ, ?_, by funext i; simp⟩
    simp only [balancedFull, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    intro b
    have hcard : (Finset.univ.filter fun i => ψ (σ i) = b).card =
        (Finset.univ.filter fun j => ψ j = b).card := by
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact σ.injective h
      · intro j hj
        refine ⟨σ.symm j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj
    simp only [Function.comp_apply]
    rw [hcard, hψ b]
  · intro φ _
    rw [map_prod]
    simp_rw [map_pow, MvPolynomial.rename_X]
    exact Fintype.prod_equiv σ (fun i => X (σ i) ^ (φ i).val)
      (fun j => X j ^ (φ (σ.symm j)).val) (fun i => by simp)

/-- `targetPoly p e` is alternating under every variable permutation `σ`. -/
theorem rename_targetPoly (σ : Equiv.Perm (Fin ((p - 1) * (e + 1)))) :
    MvPolynomial.rename σ (targetPoly p e) =
      (Equiv.Perm.sign σ : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) * targetPoly p e := by
  unfold targetPoly
  rw [map_mul, rename_balancedSymPoly, ← mul_assoc]
  congr 1
  let f : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p) →+*
      MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p) := (MvPolynomial.rename σ).toRingHom
  change f (Matrix.vandermonde (MvPolynomial.X : Fin ((p - 1) * (e + 1)) →
        MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p))).det = _
  rw [RingHom.map_det f]
  have hmat : f.mapMatrix
      (Matrix.vandermonde (MvPolynomial.X : Fin ((p - 1) * (e + 1)) →
        MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p))) =
      (Matrix.vandermonde (MvPolynomial.X : Fin ((p - 1) * (e + 1)) →
        MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p))).submatrix σ id := by
    ext i j
    simp [f, Matrix.vandermonde]
  rw [hmat, Matrix.det_permute]

/-- Permuting the multi-index scales `coeff d (targetPoly p e)` by `sign σ`. -/
theorem coeff_targetPoly_perm (σ : Equiv.Perm (Fin ((p - 1) * (e + 1))))
    (d : Fin ((p - 1) * (e + 1)) →₀ ℕ) :
    (targetPoly p e).coeff (Finsupp.mapDomain σ d) =
      (Equiv.Perm.sign σ : ZMod p) * (targetPoly p e).coeff d := by
  have h1 : (MvPolynomial.rename σ (targetPoly p e)).coeff (Finsupp.mapDomain σ d) =
      (targetPoly p e).coeff d :=
    MvPolynomial.coeff_rename_mapDomain σ σ.injective (targetPoly p e) d
  rw [rename_targetPoly] at h1
  have hcast : (Equiv.Perm.sign σ : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) =
      C (Equiv.Perm.sign σ : ZMod p) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hcast, MvPolynomial.coeff_C_mul] at h1
  have hsq : ((Equiv.Perm.sign σ : ZMod p)) * ((Equiv.Perm.sign σ : ZMod p)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    (targetPoly p e).coeff (Finsupp.mapDomain σ d)
        = 1 * (targetPoly p e).coeff (Finsupp.mapDomain σ d) := (one_mul _).symm
    _ = ((Equiv.Perm.sign σ : ZMod p) * (Equiv.Perm.sign σ : ZMod p)) *
          (targetPoly p e).coeff (Finsupp.mapDomain σ d) := by rw [hsq]
    _ = (Equiv.Perm.sign σ : ZMod p) *
          ((Equiv.Perm.sign σ : ZMod p) * (targetPoly p e).coeff (Finsupp.mapDomain σ d)) := by
          rw [mul_assoc]
    _ = (Equiv.Perm.sign σ : ZMod p) * (targetPoly p e).coeff d := by rw [h1]

/-- For odd prime `p`, every monomial in `(targetPoly p e).support` has pairwise distinct exponents. -/
theorem targetPoly_support_injective [Fact p.Prime] (hp2 : p ≠ 2)
    {d : Fin ((p - 1) * (e + 1)) →₀ ℕ} (hd : d ∈ (targetPoly p e).support) :
    Function.Injective d := by
  intro i j hij
  by_contra hne
  let σ : Equiv.Perm (Fin ((p - 1) * (e + 1))) := Equiv.swap i j
  have hfix : Finsupp.mapDomain σ d = d := by
    ext k
    rw [Finsupp.mapDomain_equiv_apply]
    by_cases hki : k = i
    · subst hki; simp [σ, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [σ, hij]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hcoeff := coeff_targetPoly_perm σ d
  rw [hfix, Equiv.Perm.sign_swap hne] at hcoeff
  have h2 : (2 : ZMod p) * (targetPoly p e).coeff d = 0 := by
    have hneg : (targetPoly p e).coeff d = - (targetPoly p e).coeff d := by
      simpa using hcoeff
    calc
      (2 : ZMod p) * (targetPoly p e).coeff d
          = (targetPoly p e).coeff d + (targetPoly p e).coeff d := by ring
      _ = (targetPoly p e).coeff d + (- (targetPoly p e).coeff d) := by
            conv_lhs => rhs; rw [hneg]
      _ = 0 := add_neg_cancel _
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hp : p.Prime := Fact.out
    have := hp.two_le
    omega
  have hc0 : (targetPoly p e).coeff d = 0 :=
    (mul_eq_zero.mp h2).resolve_left h2ne
  exact (MvPolynomial.mem_support_iff.mp hd) hc0

/-- Every monomial in `(targetPoly p e).support` has all exponents `≤ (p - 2) + p * e`. -/
theorem targetPoly_support_le {p e : ℕ} (hp : 2 ≤ p)
    {d : Fin ((p - 1) * (e + 1)) →₀ ℕ} (hd : d ∈ (targetPoly p e).support)
    (i : Fin ((p - 1) * (e + 1))) :
    d i ≤ (p - 2) + p * e := by
  classical
  have hmul := MvPolynomial.support_mul _ _ hd
  rw [Finset.mem_add] at hmul
  rcases hmul with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  -- Bound `d₁ i ≤ (p - 1) * (e + 1) - 1` from `det (vandermonde X)`.
  have hd₁_le : d₁ i ≤ (p - 1) * (e + 1) - 1 := by
    rw [Matrix.det_apply] at hd₁
    have hsum := MvPolynomial.support_sum hd₁
    rw [Finset.mem_biUnion] at hsum
    rcases hsum with ⟨σ, _, hσ⟩
    have hprod :
        (Equiv.Perm.sign σ • ∏ k : Fin ((p - 1) * (e + 1)),
          (Matrix.vandermonde (MvPolynomial.X : Fin ((p - 1) * (e + 1)) →
            MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p))) (σ k) k) =
        monomial (∑ k : Fin ((p - 1) * (e + 1)), Finsupp.single (σ k) k.val)
          (Equiv.Perm.sign σ : ZMod p) := by
      have hterm :
          ∏ k : Fin ((p - 1) * (e + 1)),
            (X (σ k) : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) ^ k.val =
          monomial (∑ k : Fin ((p - 1) * (e + 1)), Finsupp.single (σ k) k.val) (1 : ZMod p) := by
        have hgen : ∀ s : Finset (Fin ((p - 1) * (e + 1))),
            ∏ k ∈ s, (X (σ k) : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) ^ k.val =
              monomial (∑ k ∈ s, Finsupp.single (σ k) k.val) (1 : ZMod p) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        exact hgen Finset.univ
      simp only [Matrix.vandermonde_apply]
      rw [hterm, Units.smul_def, zsmul_eq_mul,
        ← map_intCast (C : ZMod p →+* MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)),
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hprod] at hσ
    have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hσ)
    subst heq
    rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, Finsupp.single_eq_same]
      have := (σ.symm i).isLt
      omega
    · intro k _ hk
      have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      exact Finsupp.single_eq_of_ne hne.symm
    · intro h; exact False.elim (h (Finset.mem_univ _))
  -- Bound `d₂ i ≤ e` from `balancedSymPoly p e`.
  have hd₂_le : d₂ i ≤ e := by
    unfold balancedSymPoly at hd₂
    have hsum := MvPolynomial.support_sum hd₂
    rw [Finset.mem_biUnion] at hsum
    rcases hsum with ⟨φ, _, hφ⟩
    have hprod :
        ∏ k : Fin ((p - 1) * (e + 1)),
          (X k : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) ^ (φ k).val =
        monomial (∑ k : Fin ((p - 1) * (e + 1)), Finsupp.single k (φ k).val) (1 : ZMod p) := by
      have hgen : ∀ s : Finset (Fin ((p - 1) * (e + 1))),
          ∏ k ∈ s, (X k : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) ^ (φ k).val =
            monomial (∑ k ∈ s, Finsupp.single k (φ k).val) (1 : ZMod p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      exact hgen Finset.univ
    rw [hprod] at hφ
    have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hφ)
    subst heq
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp only [Finsupp.single_eq_same]
      have := (φ i).isLt
      omega
    · intro k _ hki
      exact Finsupp.single_eq_of_ne hki.symm
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp only [Finsupp.add_apply]
  have hM : (p - 1) * (e + 1) - 1 + e = (p - 2) + p * e := by
    have h1 : (p - 1) * (e + 1) = (p - 1) + (p - 1) * e := by ring
    have h2 : p * e = (p - 1) * e + e := by
      have : p = (p - 1) + 1 := by omega
      calc p * e = ((p - 1) + 1) * e := by rw [← this]
        _ = (p - 1) * e + e := by ring
    omega
  omega

private theorem charP_mvPolynomial_zmod (σ : Type*) (p : ℕ) :
    CharP (MvPolynomial σ (ZMod p)) p :=
  ⟨fun n => by
    rw [← map_natCast (C : ZMod p →+* MvPolynomial σ (ZMod p)),
      map_eq_zero_iff (C : ZMod p →+* MvPolynomial σ (ZMod p)) (MvPolynomial.C_injective σ (ZMod p)),
      ZMod.natCast_eq_zero_iff]⟩

private theorem noncommProd_const_one {α M : Type*} [Monoid M] (s : Finset α)
    (h : Set.Pairwise (↑s : Set α) (Function.onFun Commute (fun _ : α => (1 : M)))) :
    s.noncommProd (fun _ => (1 : M)) h = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Finset.noncommProd_empty _ _
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, one_mul]
    exact ih (h.mono (by simp))

/-- Evaluation of `MvPolynomial (Fin (e + 2)) (ZMod p)` on commuting linear operators `mulLinLM (L b)`. -/
noncomputable def evalL {m : ℕ} (p e : ℕ)
    (L : Fin (e + 2) → Fin m → MvPolynomial (Fin m) (ZMod p))
    (g : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    SqFree m (MvPolynomial (Fin m) (ZMod p)) →ₗ[MvPolynomial (Fin m) (ZMod p)]
      SqFree m (MvPolynomial (Fin m) (ZMod p)) :=
  ∑ d ∈ g.support,
    (C (g.coeff d) : MvPolynomial (Fin m) (ZMod p)) •
      (Finset.univ : Finset (Fin (e + 2))).noncommProd
        (fun b => (mulLinLM (L b)) ^ (d b))
        (fun b₁ _ b₂ _ _ => ((mulLinLM_comm (L b₁) (L b₂)).pow_left _).pow_right _)

theorem evalL_zero {m : ℕ} (L : Fin (e + 2) → Fin m → MvPolynomial (Fin m) (ZMod p)) :
    evalL p e L 0 = 0 := by
  simp [evalL]

theorem evalL_add {m : ℕ} (L : Fin (e + 2) → Fin m → MvPolynomial (Fin m) (ZMod p))
    (g₁ g₂ : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    evalL p e L (g₁ + g₂) = evalL p e L g₁ + evalL p e L g₂ := by
  classical
  unfold evalL
  have hsub : (g₁ + g₂).support ⊆ g₁.support ∪ g₂.support := MvPolynomial.support_add
  have h1 : g₁.support ⊆ g₁.support ∪ g₂.support := Finset.subset_union_left
  have h2 : g₂.support ⊆ g₁.support ∪ g₂.support := Finset.subset_union_right
  rw [Finset.sum_subset hsub (fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_smul]),
    Finset.sum_subset h1 (fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_smul]),
    Finset.sum_subset h2 (fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_smul]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcoeff : (g₁ + g₂).coeff d = g₁.coeff d + g₂.coeff d := by simp
  rw [hcoeff, map_add, add_smul]

theorem evalL_monomial {m : ℕ} (L : Fin (e + 2) → Fin m → MvPolynomial (Fin m) (ZMod p))
    (d : Fin (e + 2) →₀ ℕ) (c : ZMod p) :
    evalL p e L (monomial d c) =
      (C c : MvPolynomial (Fin m) (ZMod p)) •
        (Finset.univ : Finset (Fin (e + 2))).noncommProd
          (fun b => (mulLinLM (L b)) ^ (d b))
          (fun b₁ _ b₂ _ _ => ((mulLinLM_comm (L b₁) (L b₂)).pow_left _).pow_right _) := by
  classical
  unfold evalL
  by_cases hc : c = 0
  · subst hc; simp
  · simp [MvPolynomial.support_monomial, hc, MvPolynomial.coeff_monomial]

theorem evalL_C {m : ℕ} (L : Fin (e + 2) → Fin m → MvPolynomial (Fin m) (ZMod p)) (c : ZMod p) :
    evalL p e L (C c) = (C c : MvPolynomial (Fin m) (ZMod p)) • 1 := by
  rw [← MvPolynomial.monomial_zero', evalL_monomial]
  have h1 : (Finset.univ : Finset (Fin (e + 2))).noncommProd
      (fun b => (mulLinLM (L b)) ^ ((0 : Fin (e + 2) →₀ ℕ) b))
      (fun b₁ _ b₂ _ _ => ((mulLinLM_comm (L b₁) (L b₂)).pow_left _).pow_right _) = 1 := by
    have htriv : (Finset.univ : Finset (Fin (e + 2))).noncommProd
        (fun b => (mulLinLM (L b)) ^ ((0 : Fin (e + 2) →₀ ℕ) b))
        (fun b₁ _ b₂ _ _ => ((mulLinLM_comm (L b₁) (L b₂)).pow_left _).pow_right _) =
      (Finset.univ : Finset (Fin (e + 2))).noncommProd (fun _ => 1)
        (fun _ _ _ _ _ => Commute.one_left 1) :=
      Finset.noncommProd_congr rfl (fun b _ => by simp) _
    exact htriv.trans (noncommProd_const_one _ _)
  rw [h1]

theorem evalL_X {m : ℕ} (L : Fin (e + 2) → Fin m → MvPolynomial (Fin m) (ZMod p))
    (b : Fin (e + 2)) :
    evalL p e L (X b) = mulLinLM (L b) := by
  rw [MvPolynomial.X, evalL_monomial, map_one, one_smul]
  let F : Fin (e + 2) → SqFree m (MvPolynomial (Fin m) (ZMod p)) →ₗ[MvPolynomial (Fin m) (ZMod p)]
      SqFree m (MvPolynomial (Fin m) (ZMod p)) :=
    fun c => (mulLinLM (L c)) ^ ((Finsupp.single b 1 : Fin (e + 2) →₀ ℕ) c)
  have hcomm : Set.Pairwise (↑(Finset.univ : Finset (Fin (e + 2))) : Set (Fin (e + 2)))
      (Function.onFun Commute F) :=
    fun b₁ _ b₂ _ _ => ((mulLinLM_comm (L b₁) (L b₂)).pow_left _).pow_right _
  change (Finset.univ : Finset (Fin (e + 2))).noncommProd F hcomm = mulLinLM (L b)
  rw [noncommProd_eq_mul_erase Finset.univ F hcomm (Finset.mem_univ b)]
  have hrest : (Finset.univ.erase b).noncommProd F (hcomm.mono (by simp)) = 1 := by
    have hcongr : (Finset.univ.erase b).noncommProd F (hcomm.mono (by simp)) =
        (Finset.univ.erase b).noncommProd (fun _ => 1)
          (fun _ _ _ _ _ => Commute.one_left 1) :=
      Finset.noncommProd_congr rfl (fun c hc => by
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        simp [F, Finsupp.single_eq_of_ne hcb]) _
    exact hcongr.trans (noncommProd_const_one _ _)
  rw [hrest, mul_one]
  simp [F]

theorem evalL_mul_X {m : ℕ} (L : Fin (e + 2) → Fin m → MvPolynomial (Fin m) (ZMod p))
    (g : MvPolynomial (Fin (e + 2)) (ZMod p)) (b : Fin (e + 2)) :
    evalL p e L (g * X b) = evalL p e L g * mulLinLM (L b) := by
  induction g using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, evalL_monomial, evalL_monomial,
      Algebra.smul_mul_assoc]
    congr 1
    let F₁ : Fin (e + 2) → Module.End (MvPolynomial (Fin m) (ZMod p))
        (SqFree m (MvPolynomial (Fin m) (ZMod p))) :=
      fun j => (mulLinLM (L j)) ^ ((d + Finsupp.single b 1 : Fin (e + 2) →₀ ℕ) j)
    let F₂ : Fin (e + 2) → Module.End (MvPolynomial (Fin m) (ZMod p))
        (SqFree m (MvPolynomial (Fin m) (ZMod p))) :=
      fun j => (mulLinLM (L j)) ^ (d j)
    have hcomm₁ : Set.Pairwise (↑(Finset.univ : Finset (Fin (e + 2))) : Set (Fin (e + 2)))
        (Function.onFun Commute F₁) :=
      fun b₁ _ b₂ _ _ => ((mulLinLM_comm (L b₁) (L b₂)).pow_left _).pow_right _
    have hcomm₂ : Set.Pairwise (↑(Finset.univ : Finset (Fin (e + 2))) : Set (Fin (e + 2)))
        (Function.onFun Commute F₂) :=
      fun b₁ _ b₂ _ _ => ((mulLinLM_comm (L b₁) (L b₂)).pow_left _).pow_right _
    change Finset.univ.noncommProd F₁ hcomm₁ = Finset.univ.noncommProd F₂ hcomm₂ * mulLinLM (L b)
    rw [noncommProd_eq_mul_erase Finset.univ F₁ hcomm₁ (Finset.mem_univ b),
      noncommProd_eq_mul_erase Finset.univ F₂ hcomm₂ (Finset.mem_univ b)]
    have hrest : (Finset.univ.erase b).noncommProd F₁ (hcomm₁.mono (by simp)) =
        (Finset.univ.erase b).noncommProd F₂ (hcomm₂.mono (by simp)) := by
      refine Finset.noncommProd_congr rfl (fun j hj => ?_) _
      have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
      simp [F₁, F₂, Finsupp.single_eq_of_ne hjb]
    rw [hrest]
    have hgen : ∀ (s : Finset (Fin (e + 2)))
        (hc : Set.Pairwise (↑s : Set (Fin (e + 2))) (Function.onFun Commute F₂)),
          Commute (s.noncommProd F₂ hc) (mulLinLM (L b)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [Commute.one_left]
      | insert a s ha ih =>
        intro hc
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
        exact ((mulLinLM_comm (L a) (L b)).pow_left (d a)).mul_left (ih _)
    rw [mul_assoc, (hgen (Finset.univ.erase b) _).eq, ← mul_assoc]
    congr 1
    simp [F₁, F₂, pow_succ]
  | add g₁ g₂ ih₁ ih₂ =>
    rw [add_mul, evalL_add, evalL_add, add_mul, ih₁, ih₂]

theorem evalL_mul {m : ℕ} (L : Fin (e + 2) → Fin m → MvPolynomial (Fin m) (ZMod p))
    (g₁ g₂ : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    evalL p e L (g₁ * g₂) = evalL p e L g₁ * evalL p e L g₂ := by
  induction g₂ using MvPolynomial.induction_on with
  | C a =>
    rw [evalL_C, Algebra.mul_smul_comm, mul_one, mul_comm g₁ (C a), MvPolynomial.C_mul']
    induction g₁ using MvPolynomial.induction_on' with
    | monomial d c =>
      rw [MvPolynomial.smul_monomial, evalL_monomial, evalL_monomial, smul_eq_mul,
        map_mul, smul_smul]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [smul_add, evalL_add, evalL_add, smul_add, ih₁, ih₂]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [mul_add, evalL_add, evalL_add, mul_add, ih₁, ih₂]
  | mul_X f b ih =>
    rw [← mul_assoc, evalL_mul_X, evalL_mul_X, ih, mul_assoc]

theorem evalL_eq_zero_of_inIdeal {m : ℕ} [Fact p.Prime]
    (L : Fin (e + 2) → Fin m → MvPolynomial (Fin m) (ZMod p))
    {g : MvPolynomial (Fin (e + 2)) (ZMod p)} (hg : inIdeal p g) :
    evalL p e L g = 0 := by
  have hp : p.Prime := Fact.out
  have : CharP (MvPolynomial (Fin m) (ZMod p)) p := charP_mvPolynomial_zmod (Fin m) p
  unfold evalL
  refine Finset.sum_eq_zero fun d hd => ?_
  rcases hg d hd with ⟨b, hb⟩
  let F : Fin (e + 2) → Module.End (MvPolynomial (Fin m) (ZMod p))
      (SqFree m (MvPolynomial (Fin m) (ZMod p))) :=
    fun j => (mulLinLM (L j)) ^ (d j)
  have hcomm : Set.Pairwise (↑(Finset.univ : Finset (Fin (e + 2))) : Set (Fin (e + 2)))
      (Function.onFun Commute F) :=
    fun b₁ _ b₂ _ _ => ((mulLinLM_comm (L b₁) (L b₂)).pow_left _).pow_right _
  change (C (g.coeff d) : MvPolynomial (Fin m) (ZMod p)) •
      Finset.univ.noncommProd F hcomm = 0
  rw [noncommProd_eq_mul_erase Finset.univ F hcomm (Finset.mem_univ b)]
  have hpow0 : F b = 0 := by
    dsimp only [F]
    rw [← Nat.add_sub_of_le hb, pow_add, mulLinLM_pow_charP p hp.ne_zero (L b), zero_mul]
  rw [hpow0, zero_mul, smul_zero]

/-- Coordinatewise `pderiv i₀` on `SqFree m (MvPolynomial (Fin m) (ZMod p))`. -/
noncomputable def pderivSq {m : ℕ} (i₀ : Fin m)
    (f : SqFree m (MvPolynomial (Fin m) (ZMod p))) :
    SqFree m (MvPolynomial (Fin m) (ZMod p)) :=
  fun A => pderiv i₀ (f A)

theorem pderivSq_zero {m : ℕ} (i₀ : Fin m) :
    pderivSq (p := p) i₀ 0 = 0 := by
  ext A; simp [pderivSq]

theorem pderivSq_add {m : ℕ} (i₀ : Fin m) (f g : SqFree m (MvPolynomial (Fin m) (ZMod p))) :
    pderivSq i₀ (f + g) = pderivSq i₀ f + pderivSq i₀ g := by
  ext A; simp [pderivSq, map_add]

theorem pderivSq_neg {m : ℕ} (i₀ : Fin m) (f : SqFree m (MvPolynomial (Fin m) (ZMod p))) :
    pderivSq i₀ (-f) = - pderivSq i₀ f := by
  ext A; simp [pderivSq, map_neg]

theorem pderivSq_C_smul {m : ℕ} (i₀ : Fin m) (a : ZMod p)
    (f : SqFree m (MvPolynomial (Fin m) (ZMod p))) :
    pderivSq i₀ ((C a : MvPolynomial (Fin m) (ZMod p)) • f) =
      (C a : MvPolynomial (Fin m) (ZMod p)) • pderivSq i₀ f := by
  ext A
  simp [pderivSq, Derivation.leibniz]

theorem pderivSq_sqOne {m : ℕ} (i₀ : Fin m) :
    pderivSq (p := p) i₀ sqOne = 0 := by
  ext A
  unfold pderivSq sqOne
  split_ifs <;> simp

theorem pderivSq_iterate_apply {m : ℕ} (i₀ : Fin m) (r : ℕ)
    (f : SqFree m (MvPolynomial (Fin m) (ZMod p))) (A : Finset (Fin m)) :
    (pderivSq i₀)^[r] f A = (pderiv i₀)^[r] (f A) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

/-- `(pderiv i₀)^[p - 1] (targetPoly p e) = 0`, killing all monomials with `d i₀ % p = p - 1`. -/
theorem pderiv_pred_targetPoly_eq_zero [Fact p.Prime] (_hp2 : p ≠ 2) :
    let i₀ : Fin ((p - 1) * (e + 1)) := ⟨0, by
      have hp : p.Prime := Fact.out
      have := hp.two_le
      exact Nat.mul_pos (by omega) (Nat.succ_pos e)⟩
    (pderiv i₀)^[p - 1] (targetPoly p e) = 0 := by
  have hp : p.Prime := Fact.out
  have hp2le : 2 ≤ p := hp.two_le
  have hMpos : 0 < (p - 1) * (e + 1) := Nat.mul_pos (by omega) (Nat.succ_pos e)
  let M := (p - 1) * (e + 1)
  let i₀ : Fin M := ⟨0, hMpos⟩
  let S := MvPolynomial (Fin M) (ZMod p)
  change (pderiv i₀)^[p - 1] (targetPoly p e) = 0
  -- Step 1: Factor `det (vandermonde X) = (∏ j ≠ i₀, (X j - X i₀)) * Δ_rest` with `pderiv i₀ Δ_rest = 0`.
  let Δ_rest : S := ∏ i ∈ (Finset.univ : Finset (Fin M)).erase i₀,
    ∏ j ∈ Finset.Ioi i, (X j - X i)
  have hΔ_factor : (Matrix.vandermonde (MvPolynomial.X : Fin M → S)).det =
      (∏ j ∈ (Finset.univ : Finset (Fin M)).erase i₀, (X j - X i₀)) * Δ_rest := by
    rw [Matrix.det_vandermonde]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin M => ∏ j ∈ Finset.Ioi i, (X j - X i : S)) (Finset.mem_univ i₀)]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_erase, Finset.mem_univ, and_true, Fin.lt_def]
    constructor
    · intro h heq; subst heq; exact Nat.lt_irrefl _ h
    · intro hne
      have : j.val ≠ 0 := fun h => hne (Fin.ext h)
      exact Nat.pos_of_ne_zero this
  have hpderiv_Δ_rest : pderiv i₀ Δ_rest = 0 := by
    have hprod : ∀ (s : Finset (Fin M)), i₀ ∉ s →
        pderiv i₀ (∏ i ∈ s, ∏ j ∈ Finset.Ioi i, (X j - X i : S)) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hi₀s
        rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have hai₀ : a ≠ i₀ := fun h => hi₀s (h ▸ Finset.mem_insert_self a s)
        have hi₀s' : i₀ ∉ s := fun h => hi₀s (Finset.mem_insert_of_mem h)
        rw [ih hi₀s', mul_zero, zero_add]
        have hinner : ∀ (t : Finset (Fin M)), i₀ ∉ t →
            pderiv i₀ (∏ j ∈ t, (X j - X a : S)) = 0 := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp
          | insert b t hb iht =>
            intro hi₀t
            rw [Finset.prod_insert hb, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
            have hbi₀ : b ≠ i₀ := fun h => hi₀t (h ▸ Finset.mem_insert_self b t)
            have hi₀t' : i₀ ∉ t := fun h => hi₀t (Finset.mem_insert_of_mem h)
            rw [iht hi₀t', mul_zero, zero_add, map_sub,
              pderiv_X_of_ne hbi₀, pderiv_X_of_ne hai₀, sub_self, mul_zero]
        have hi₀Ioi : i₀ ∉ Finset.Ioi a := by
          simp only [Finset.mem_Ioi, Fin.lt_def]
          exact Nat.not_lt_zero a.val
        rw [hinner _ hi₀Ioi, mul_zero]
    exact hprod _ (Finset.notMem_erase i₀ _)
  have hpderiv_const_mul : ∀ (r : ℕ) (c f : S), pderiv i₀ c = 0 →
      (pderiv i₀)^[r] (c * f) = c * (pderiv i₀)^[r] f := by
    intro r c f hc
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, hc, mul_zero, add_zero]
  -- Step 2: Express `(∏ j ≠ i₀, (X j - X i₀)) * cauchyCoeffFull p e X 1` as
  -- `- (evalL Ltilde (truncTarget p e) sqOne) (univ.erase i₀)`.
  have : CharP S p := charP_mvPolynomial_zmod (Fin M) p
  let Ltilde : Fin (e + 2) → Fin M → S := fun b i =>
    if i = i₀ then 0 else (X i - X i₀) ^ b.val
  let Lhat : Fin (e + 1) → Fin M → S := fun b i => (X i - X i₀) ^ b.val
  have hshift : frobeniusSocleOp p e (fun b i => (X i : S) ^ b.val * (1 : S) ^ (e - b.val)) =
      frobeniusSocleOp p e Lhat := by
    let α : Fin (e + 1) → Fin (e + 1) → S := fun b r =>
      ((b.val.choose r.val : ℕ) : S) * (- X i₀) ^ (b.val - r.val)
    have hL : (fun b : Fin (e + 1) =>
        (fun i : Fin M => (X i : S) ^ b.val * (1 : S) ^ (e - b.val)) +
          ∑ r ∈ Finset.univ.filter (· < b),
            α b r • (fun i : Fin M => (X i : S) ^ r.val * (1 : S) ^ (e - r.val))) = Lhat := by
      funext b i
      simp only [Lhat, α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        one_pow, mul_one]
      rw [sub_eq_add_neg, add_pow, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_bij (fun (r : Fin (e + 1)) _ => r.val) ?_ ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro k hk
        have hkb : k < b.val := Finset.mem_range.mp hk
        refine ⟨⟨k, lt_trans hkb b.isLt⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkb⟩
      · intro r _; ring
    rw [← hL]
    exact (frobeniusSocleOp_unipotent p hp.ne_zero e
      (fun b i => (X i : S) ^ b.val * (1 : S) ^ (e - b.val)) α).symm
  -- Split `Lhat 0 = δ₀ + Ltilde 0` and evaluate at `Finset.univ`.
  let δ₀ : Fin M → S := fun i => if i = i₀ then 1 else 0
  have hδ₀_sq : (mulLinLM δ₀) ^ 2 = 0 := by
    refine LinearMap.ext fun f => funext fun A => ?_
    rw [sq, Module.End.mul_apply, mulLinLM_apply, mulLinLM_apply]
    simp only [mulLin, δ₀, LinearMap.zero_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hii₀ : i = i₀
    · subst hii₀
      simp only [↓reduceIte, one_mul]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp [hji]
    · simp [hii₀]
  have hvanish_mem : ∀ (L : Fin M → S) (f : SqFree M S),
      L i₀ = 0 → (∀ A, i₀ ∈ A → f A = 0) → (∀ A, i₀ ∈ A → mulLin L f A = 0) := by
    intro L f hL0 hf A hA
    simp only [mulLin]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hii₀ : i = i₀
    · subst hii₀; rw [hL0, zero_mul]
    · rw [hf (A.erase i) (Finset.mem_erase.mpr ⟨Ne.symm hii₀, hA⟩), mul_zero]
  have hvanish_pow : ∀ (L : Fin M → S) (k : ℕ) (f : SqFree M S),
      L i₀ = 0 → (∀ A, i₀ ∈ A → f A = 0) →
        (∀ A, i₀ ∈ A → ((mulLinLM L) ^ k) f A = 0) := by
    intro L k f hL0 hf
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      intro A hA
      rw [pow_succ', Module.End.mul_apply, mulLinLM_apply]
      exact hvanish_mem L _ hL0 ih A hA
  have hvanish_prod : ∀ (s : Finset (Fin (e + 1))) (f : SqFree M S),
      (∀ A, i₀ ∈ A → f A = 0) →
      (∀ A, i₀ ∈ A → frobeniusSocleOpOn p e (fun b => Ltilde b.castSucc) s f A = 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro f hf; simpa [frobeniusSocleOpOn_empty] using hf
    | insert b s hb ih =>
      intro f hf A hA
      rw [frobeniusSocleOpOn_insert p e _ s hb, Module.End.mul_apply]
      exact hvanish_pow (Ltilde b.castSucc) (p - 1) _ (by simp [Ltilde]) (ih f hf) A hA
  have hsqOne_vanish : ∀ A : Finset (Fin M), i₀ ∈ A → (sqOne : SqFree M S) A = 0 := by
    intro A hA
    have hne : A ≠ ∅ := Finset.ne_empty_of_mem hA
    simp [sqOne, hne]
  have hLhat_zero : Lhat 0 = δ₀ + Ltilde 0 := by
    ext i
    by_cases h : i = i₀ <;> simp [Lhat, δ₀, Ltilde, h]
  have hLhat_pos : ∀ b ∈ (Finset.univ : Finset (Fin (e + 1))).erase 0,
      Lhat b = Ltilde b.castSucc := by
    intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hbpos : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
    ext i
    by_cases h : i = i₀
    · subst h
      simp [Lhat, Ltilde, zero_pow hbpos]
    · simp [Lhat, Ltilde, h]
  let restOp : SqFree M S →ₗ[S] SqFree M S :=
    frobeniusSocleOpOn p e (fun b => Ltilde b.castSucc) ((Finset.univ : Finset (Fin (e + 1))).erase 0)
  have hbin : (mulLinLM (Lhat 0)) ^ (p - 1) =
      (mulLinLM (Ltilde 0)) ^ (p - 1) +
        ((p - 1 : ℕ) : Module.End S (SqFree M S)) *
          (mulLinLM δ₀ * (mulLinLM (Ltilde 0)) ^ (p - 2)) := by
    rw [hLhat_zero, mulLinLM_add]
    have hcomm : Commute (mulLinLM δ₀) (mulLinLM (Ltilde 0)) := mulLinLM_comm δ₀ (Ltilde 0)
    rw [hcomm.add_pow]
    have hge2 : ∀ k ∈ Finset.range (p - 1 + 1), k ≠ 0 → k ≠ 1 →
        (mulLinLM δ₀) ^ k * (mulLinLM (Ltilde 0)) ^ (p - 1 - k) *
          (((p - 1).choose k : ℕ) : Module.End S (SqFree M S)) = 0 := by
      intro k _ hk0 hk1
      have h2le : 2 ≤ k := by omega
      have hpow0 : (mulLinLM δ₀) ^ k = 0 := by
        rw [← Nat.add_sub_of_le h2le, pow_add, hδ₀_sq, zero_mul]
      rw [hpow0, zero_mul, zero_mul]
    have h0mem : 0 ∈ Finset.range (p - 1 + 1) := Finset.mem_range.mpr (by omega)
    have h1mem : 1 ∈ (Finset.range (p - 1 + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    have hrest0 :
        ∑ k ∈ ((Finset.range (p - 1 + 1)).erase 0).erase 1,
          (mulLinLM δ₀) ^ k * (mulLinLM (Ltilde 0)) ^ (p - 1 - k) *
            (((p - 1).choose k : ℕ) : Module.End S (SqFree M S)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkr : k ∈ Finset.range (p - 1 + 1) := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      exact hge2 k hkr hk0 hk1
    rw [hrest0, add_zero]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    have hsub2 : p - 1 - 1 = p - 2 := by omega
    rw [hsub2, (Nat.commute_cast _ _).eq]
  have hcauchy_eval :
      cauchyCoeffFull p e MvPolynomial.X 1 =
        - (((mulLinLM (Ltilde 0)) ^ (p - 2) * restOp) sqOne) (Finset.univ.erase i₀) := by
    unfold cauchyCoeffFull cauchyCoeff frobeniusSocle
    simp only [Pi.one_apply]
    rw [hshift]
    unfold frobeniusSocleOp
    rw [frobeniusSocleOpOn_eq_mul_erase p e Lhat Finset.univ (Finset.mem_univ 0)]
    have hrest_eq : frobeniusSocleOpOn p e Lhat ((Finset.univ : Finset (Fin (e + 1))).erase 0) = restOp :=
      frobeniusSocleOpOn_congr p e _ _ _ hLhat_pos
    rw [hrest_eq, hbin, add_mul, LinearMap.add_apply, Pi.add_apply]
    have hterm1 : (((mulLinLM (Ltilde 0)) ^ (p - 1) * restOp) sqOne) Finset.univ = 0 := by
      rw [Module.End.mul_apply]
      exact hvanish_pow (Ltilde 0) (p - 1) _ (by simp [Ltilde])
        (hvanish_prod _ sqOne hsqOne_vanish) Finset.univ (Finset.mem_univ i₀)
    rw [hterm1, zero_add]
    have hcast_pred : ((p - 1 : ℕ) : Module.End S (SqFree M S)) =
        (-1 : S) • (1 : Module.End S (SqFree M S)) := by
      have h1 : ((p - 1 : ℕ) : S) = -1 := by
        rw [← map_natCast (C : ZMod p →+* S), Nat.cast_sub hp.pos, ZMod.natCast_self, zero_sub,
          Nat.cast_one, map_neg, map_one]
      have hnat : ∀ k : ℕ, (k : Module.End S (SqFree M S)) =
          (k : S) • (1 : Module.End S (SqFree M S)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, add_smul, one_smul]
      rw [hnat (p - 1), h1]
    rw [hcast_pred, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
    congr 1
    rw [mul_assoc, Module.End.mul_apply, mulLinLM_apply]
    simp only [mulLin, δ₀]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hii₀; simp [hii₀]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  -- Step 3: Rescale by `w i = if i = i₀ then 1 else X i - X i₀`.
  let w : Fin M → S := fun i => if i = i₀ then 1 else X i - X i₀
  have hw_mul : ∀ b : Fin (e + 1), (fun i => w i * Ltilde b.castSucc i) = Ltilde b.succ := by
    intro b
    ext i
    by_cases h : i = i₀
    · simp [w, Ltilde, h]
    · simp [w, Ltilde, h, pow_succ']
  have hscale_op : ∀ (k : ℕ) (b : Fin (e + 1)) (f : SqFree M S),
      scaleSq w (((mulLinLM (Ltilde b.castSucc)) ^ k) f) =
        ((mulLinLM (Ltilde b.succ)) ^ k) (scaleSq w f) := by
    intro k b f
    rw [mulLinLM_pow_apply, mulLinLM_pow_apply, scaleSq_mulLin_iterate, hw_mul b]
  have hscale_rest : ∀ (s : Finset (Fin (e + 1))) (f : SqFree M S),
      scaleSq w (frobeniusSocleOpOn p e (fun b => Ltilde b.castSucc) s f) =
        frobeniusSocleOpOn p e (fun b => Ltilde b.succ) s (scaleSq w f) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro f; simp [frobeniusSocleOpOn_empty]
    | insert b s hb ih =>
      intro f
      rw [frobeniusSocleOpOn_insert p e _ s hb, frobeniusSocleOpOn_insert p e _ s hb,
        Module.End.mul_apply, Module.End.mul_apply, hscale_op, ih]
  have hscaled_prod :
      (∏ j ∈ (Finset.univ : Finset (Fin M)).erase i₀, (X j - X i₀ : S)) *
          cauchyCoeffFull p e MvPolynomial.X 1 =
        - (evalL p e Ltilde (truncTarget p e) sqOne) (Finset.univ.erase i₀) := by
    rw [hcauchy_eval, mul_neg]
    congr 1
    have hprod_w : (∏ j ∈ (Finset.univ : Finset (Fin M)).erase i₀, (X j - X i₀ : S)) =
        ∏ j ∈ (Finset.univ : Finset (Fin M)).erase i₀, w j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp [w, hne]
    rw [hprod_w]
    change scaleSq w (((mulLinLM (Ltilde (0 : Fin (e + 1)).castSucc)) ^ (p - 2) * restOp) sqOne)
      (Finset.univ.erase i₀) = _
    rw [Module.End.mul_apply, hscale_op (p - 2) 0, hscale_rest, scaleSq_sqOne]
    -- Show `evalL Ltilde (truncTarget p e) = (mulLinLM (Ltilde 1))^(p - 2) * ∏_{b ∈ univ.erase 0} (mulLinLM (Ltilde b.succ))^(p - 1)`.
    have heval_target : evalL p e Ltilde (truncTarget p e) =
        (mulLinLM (Ltilde (0 : Fin (e + 1)).succ)) ^ (p - 2) *
          frobeniusSocleOpOn p e (fun b => Ltilde b.succ) ((Finset.univ : Finset (Fin (e + 1))).erase 0) := by
      unfold truncTarget
      rw [evalL_mul]
      have heval_pow : ∀ (b : Fin (e + 2)) (k : ℕ),
          evalL p e Ltilde ((X b : MvPolynomial (Fin (e + 2)) (ZMod p)) ^ k) =
            (mulLinLM (Ltilde b)) ^ k := by
        intro b k
        induction k with
        | zero =>
          simpa [pow_zero] using evalL_C Ltilde 1
        | succ k ih =>
          rw [pow_succ, evalL_mul_X, ih, pow_succ]
      have heval_prod : ∀ s : Finset (Fin (e + 1)),
          evalL p e Ltilde (∏ b ∈ s, (X b.succ : MvPolynomial (Fin (e + 2)) (ZMod p)) ^ (p - 1)) =
            frobeniusSocleOpOn p e (fun b => Ltilde b.succ) s := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, frobeniusSocleOpOn_empty]
          simpa using evalL_C Ltilde 1
        | insert b s hb ih =>
          rw [Finset.prod_insert hb, evalL_mul, heval_pow, ih, frobeniusSocleOpOn_insert p e _ s hb]
      rw [heval_pow, heval_prod]
      rfl
    rw [heval_target, Module.End.mul_apply]
  -- Step 4: Intertwine `pderivSq i₀` with `- shiftDeriv` through `evalL Ltilde`.
  have hpderiv_mulLin_Ltilde : ∀ (b : Fin (e + 2)) (f : SqFree M S),
      pderivSq i₀ (mulLin (Ltilde b) f) =
        - evalL p e Ltilde (shiftDeriv p e (X b)) f + mulLin (Ltilde b) (pderivSq i₀ f) := by
    intro b f
    funext A
    simp only [pderivSq, mulLin, Pi.add_apply, Pi.neg_apply, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · rw [shiftDeriv_X_zero, evalL_zero]
      simp only [LinearMap.zero_apply, Pi.zero_apply, neg_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : i = i₀ <;> simp [Ltilde, h]
    · rw [shiftDeriv_X_succ]
      have heval_s : evalL p e Ltilde
          (((j.val + 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) * X j.castSucc) =
          (((j.val + 1 : ℕ) : S)) • mulLinLM (Ltilde j.castSucc) := by
        rw [← map_natCast (C : ZMod p →+* MvPolynomial (Fin (e + 2)) (ZMod p)),
          evalL_mul_X, evalL_C, Algebra.smul_mul_assoc, one_mul, map_natCast]
      rw [heval_s, LinearMap.smul_apply, mulLinLM_apply]
      simp only [mulLin, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i = i₀
      · simp [Ltilde, h]
      · simp only [Ltilde, h, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
        rw [Derivation.leibniz_pow, map_sub, pderiv_X_of_ne h, pderiv_X_self,
          zero_sub, nsmul_eq_mul]
        simp only [Nat.add_sub_cancel]
        ring
  have hpderiv_evalL : ∀ (g : MvPolynomial (Fin (e + 2)) (ZMod p)) (f : SqFree M S),
      pderivSq i₀ (evalL p e Ltilde g f) =
        - evalL p e Ltilde (shiftDeriv p e g) f + evalL p e Ltilde g (pderivSq i₀ f) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      intro f
      rw [evalL_C, shiftDeriv_C, evalL_zero, LinearMap.zero_apply, neg_zero, zero_add]
      simp [pderivSq_C_smul]
    | add g₁ g₂ ih₁ ih₂ =>
      intro f
      rw [evalL_add, shiftDeriv_add, evalL_add, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.add_apply, pderivSq_add, ih₁, ih₂]
      funext A; simp only [Pi.add_apply, Pi.neg_apply]; ring
    | mul_X g b ih =>
      intro f
      rw [evalL_mul_X, Module.End.mul_apply, mulLinLM_apply, ih, hpderiv_mulLin_Ltilde,
        map_add, map_neg, shiftDeriv_mul, evalL_add, evalL_mul_X, evalL_mul,
        LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, mulLinLM_apply]
      funext A
      simp only [Module.End.mul_apply, mulLinLM_apply, Pi.add_apply, Pi.neg_apply]
      ring
  have hpderiv_evalL_sqOne : ∀ (r : ℕ) (g : MvPolynomial (Fin (e + 2)) (ZMod p)),
      (pderivSq i₀)^[r] (evalL p e Ltilde g sqOne) =
        (-1 : S) ^ r • evalL p e Ltilde ((shiftDeriv p e)^[r] g) sqOne := by
    intro r
    induction r with
    | zero => intro g; simp
    | succ r ih =>
      intro g
      rw [Function.iterate_succ_apply, hpderiv_evalL, pderivSq_sqOne, map_zero, add_zero]
      have hneg : ∀ (k : ℕ) (h : SqFree M S), (pderivSq i₀)^[k] (-h) = - (pderivSq i₀)^[k] h := by
        intro k h
        induction k generalizing h with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply, pderivSq_neg, ihk, ← Function.iterate_succ_apply]
      rw [hneg, ih, Function.iterate_succ_apply]
      funext A
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, pow_succ']
      ring
  -- Step 5: Assemble and apply `inIdeal_shiftDeriv_pred_truncTarget`!
  rw [targetPoly_eq_signed_cauchy, hΔ_factor]
  have hrearr :
      (-1 : S) ^ (e + 1) * ((∏ j ∈ (Finset.univ : Finset (Fin M)).erase i₀, (X j - X i₀ : S)) * Δ_rest) *
          cauchyCoeffFull p e MvPolynomial.X 1 =
      ((-1 : S) ^ (e + 1) * Δ_rest) *
        ((∏ j ∈ (Finset.univ : Finset (Fin M)).erase i₀, (X j - X i₀ : S)) *
          cauchyCoeffFull p e MvPolynomial.X 1) := by
    rw [mul_comm (∏ j ∈ (Finset.univ : Finset (Fin M)).erase i₀, (X j - X i₀ : S)) Δ_rest,
      ← mul_assoc ((-1 : S) ^ (e + 1)), mul_assoc]
  rw [hrearr]
  have hconst0 : pderiv i₀ ((-1 : S) ^ (e + 1) * Δ_rest) = 0 := by
    have hsign0 : pderiv i₀ ((-1 : S) ^ (e + 1)) = 0 := by
      have : (-1 : S) ^ (e + 1) = C ((-1 : ZMod p) ^ (e + 1)) := by simp
      rw [this, pderiv_C]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hsign0, hpderiv_Δ_rest, mul_zero, mul_zero, add_zero]
  rw [hpderiv_const_mul (p - 1) _ _ hconst0, hscaled_prod]
  have hneg_iter : ∀ (r : ℕ) (f : S), (pderiv i₀)^[r] (-f) = - (pderiv i₀)^[r] f := by
    intro r f
    induction r generalizing f with
    | zero => rfl
    | succ r ihr =>
      rw [Function.iterate_succ_apply, map_neg, ihr, ← Function.iterate_succ_apply]
  rw [hneg_iter, ← pderivSq_iterate_apply, hpderiv_evalL_sqOne,
    evalL_eq_zero_of_inIdeal Ltilde inIdeal_shiftDeriv_pred_truncTarget]
  simp

/-- Iterate of `pderiv i` on `monomial` coefficients: `(coeff d ((pderiv i)^[k] f))`. -/
theorem coeff_pderiv_iterate {σ : Type*} (i : σ) (k : ℕ)
    (f : MvPolynomial σ (ZMod p)) (d : σ →₀ ℕ) :
    ((pderiv i)^[k] f).coeff d =
      (((d i + k).descFactorial k : ℕ) : ZMod p) *
        f.coeff (d + Finsupp.single i k) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ih]
    have hadd : (d + Finsupp.single i 1) + Finsupp.single i k = d + Finsupp.single i (k + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 k]
    have hval : ((d + Finsupp.single i 1 : σ →₀ ℕ) i) + k = d i + (k + 1) := by
      simp [add_assoc, add_comm]
    have hdesc : (d i + (k + 1)).descFactorial (k + 1) =
        (d i + 1) * (d i + (k + 1)).descFactorial k := by
      have h1 : (d i + (k + 1)) - k = d i + 1 := by omega
      rw [Nat.descFactorial_succ, h1, mul_comm]
    rw [hadd, hval, hdesc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Every monomial in `(targetPoly p e).support` avoids exponents `≡ p - 1 (mod p)`. -/
theorem targetPoly_support_mod_ne [Fact p.Prime] (hp2 : p ≠ 2)
    {d : Fin ((p - 1) * (e + 1)) →₀ ℕ} (hd : d ∈ (targetPoly p e).support)
    (i : Fin ((p - 1) * (e + 1))) :
    d i % p ≠ p - 1 := by
  have hp : p.Prime := Fact.out
  have hp2le : 2 ≤ p := hp.two_le
  have hMpos : 0 < (p - 1) * (e + 1) := Nat.mul_pos (by omega) (Nat.succ_pos e)
  let i₀ : Fin ((p - 1) * (e + 1)) := ⟨0, hMpos⟩
  -- Swap `i` to `i₀` via alternation of `targetPoly p e`.
  let σ : Equiv.Perm (Fin ((p - 1) * (e + 1))) := Equiv.swap i i₀
  let d' : Fin ((p - 1) * (e + 1)) →₀ ℕ := Finsupp.mapDomain σ d
  have hd' : d' ∈ (targetPoly p e).support := by
    rw [MvPolynomial.mem_support_iff, coeff_targetPoly_perm]
    have hsign : (Equiv.Perm.sign σ : ZMod p) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp [h]
      · simp [h]
    exact mul_ne_zero hsign (MvPolynomial.mem_support_iff.mp hd)
  have hd'0 : d' i₀ = d i := by
    dsimp only [d', σ]
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  intro hmod
  have hge : p - 1 ≤ d' i₀ := by
    rw [hd'0]
    have h1 := Nat.mod_le (d i) p
    omega
  let d'' : Fin ((p - 1) * (e + 1)) →₀ ℕ := d' - Finsupp.single i₀ (p - 1)
  have hd''_add : d'' + Finsupp.single i₀ (p - 1) = d' := by
    ext j
    simp only [d'', Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases h : j = i₀
    · subst h; simp only [Finsupp.single_eq_same]; omega
    · simp only [Finsupp.single_eq_of_ne h, Nat.sub_zero, add_zero]
  have hd''_val : d'' i₀ + (p - 1) = d' i₀ := by
    simpa [Finsupp.add_apply] using congrArg (fun f : Fin _ →₀ ℕ => f i₀) hd''_add
  have hzero : ((pderiv i₀)^[p - 1] (targetPoly p e)).coeff d'' = 0 := by
    rw [pderiv_pred_targetPoly_eq_zero (p := p) (e := e) hp2]
    simp
  rw [coeff_pderiv_iterate, hd''_add, hd''_val] at hzero
  -- Compute `(d' i₀).descFactorial (p - 1) ≡ (p - 1)! = -1 (mod p)` since `d' i₀ ≡ p - 1 (mod p)`.
  have hdesc_mod : ((d' i₀).descFactorial (p - 1) : ZMod p) = -1 := by
    have hmod' : d' i₀ % p = p - 1 := by rw [hd'0]; exact hmod
    have hstep : ∀ k ≤ p - 1,
        ((d' i₀).descFactorial k : ZMod p) = ((p - 1).descFactorial k : ZMod p) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
          ih (by omega)]
        congr 1
        have h1 : (d' i₀ - k : ℕ) ≡ (p - 1 - k : ℕ) [MOD p] := by
          have hq := Nat.div_add_mod (d' i₀) p
          rw [hmod'] at hq
          have heq : d' i₀ - k = p * (d' i₀ / p) + (p - 1 - k) := by omega
          rw [heq, Nat.ModEq, Nat.mul_add_mod]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
    rw [hstep (p - 1) le_rfl, Nat.descFactorial_self, ZMod.wilsons_lemma p]
  rw [hdesc_mod, neg_one_mul, neg_eq_zero] at hzero
  exact (MvPolynomial.mem_support_iff.mp hd') hzero

/-- Canonical balanced map `i ↦ i / (p - 1)`. -/
def canonicalBalanced (p e : ℕ) (_hp : 2 ≤ p) :
    Fin ((p - 1) * (e + 1)) → Fin (e + 1) :=
  fun i => ⟨i.val / (p - 1), Nat.div_lt_of_lt_mul i.isLt⟩

theorem canonicalBalanced_mem (p e : ℕ) (hp : 2 ≤ p) :
    canonicalBalanced p e hp ∈ balancedFull p e := by
  simp only [balancedFull, Finset.mem_filter, Finset.mem_univ, true_and]
  intro b
  have hbij : (Finset.univ.filter fun i : Fin ((p - 1) * (e + 1)) =>
      canonicalBalanced p e hp i = b).card = (Finset.univ : Finset (Fin (p - 1))).card := by
    refine Finset.card_bij (fun i _ => ⟨i.val % (p - 1), Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have hdiv1 : i₁.val / (p - 1) = b.val := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
      have hdiv2 : i₂.val / (p - 1) = b.val := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
      have hmod : i₁.val % (p - 1) = i₂.val % (p - 1) := congrArg Fin.val h
      ext
      rw [← Nat.mod_add_div i₁.val (p - 1), ← Nat.mod_add_div i₂.val (p - 1), hmod, hdiv1, hdiv2]
    · intro a _
      have hlt : a.val + (p - 1) * b.val < (p - 1) * (e + 1) := by
        have hb : b.val ≤ e := by omega
        have hmul : (p - 1) * b.val ≤ (p - 1) * e := Nat.mul_le_mul_left (p - 1) hb
        have hsum : (p - 1) + (p - 1) * e = (p - 1) * (e + 1) := by ring
        have := a.isLt
        omega
      refine ⟨⟨a.val + (p - 1) * b.val, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext
        simp only [canonicalBalanced, Nat.add_mul_div_left _ _ (by omega : 0 < p - 1),
          Nat.div_eq_of_lt a.isLt, zero_add]
      · ext
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Downward block induction: the unique `(τ, φ)` with `τ i + φ i = biDegExp p i` is `(1, canonicalBalanced)`. -/
theorem unique_perm_balanced_of_sum_eq_biDegExp (p e : ℕ) (hp : 2 ≤ p)
    (τ : Equiv.Perm (Fin ((p - 1) * (e + 1))))
    (φ : Fin ((p - 1) * (e + 1)) → Fin (e + 1)) (hφ : φ ∈ balancedFull p e)
    (hsum : ∀ i : Fin ((p - 1) * (e + 1)), (τ i).val + (φ i).val = biDegExp p i.val) :
    τ = 1 ∧ φ = canonicalBalanced p e hp := by
  have hfib := (Finset.mem_filter.mp hφ).2
  suffices hblock : ∀ t ≤ e + 1, ∀ i : Fin ((p - 1) * (e + 1)),
      (e + 1 - t) * (p - 1) ≤ i.val →
      τ i = i ∧ φ i = canonicalBalanced p e hp i by
    have hall := hblock (e + 1) le_rfl
    refine ⟨Equiv.ext fun i => (hall i (by simp)).1, funext fun i => (hall i (by simp)).2⟩
  intro t ht
  induction t with
  | zero =>
    intro i hi
    have hlt := i.isLt
    have hcomm : (e + 1 - 0) * (p - 1) = (p - 1) * (e + 1) := by simp [mul_comm]
    omega
  | succ t ih =>
    have ih' := ih (by omega)
    let k := e - t
    have hk_eq : e + 1 - (t + 1) = k := by omega
    have hk1_eq : e + 1 - t = k + 1 := by omega
    let B : Finset (Fin ((p - 1) * (e + 1))) :=
      Finset.univ.filter fun i => k * (p - 1) ≤ i.val ∧ i.val < (k + 1) * (p - 1)
    -- Step A: For `i ∈ B`, `(φ i).val ≤ k` and `(τ i).val < (k + 1) * (p - 1)`.
    have hφ_le : ∀ i ∈ B, (φ i).val ≤ k := by
      intro i hiB
      by_contra hgt
      push Not at hgt
      let b := φ i
      -- All `p - 1` elements in block `b.val` lie above `(k + 1) * (p - 1)`, so by IH they map to `b`.
      let C : Finset (Fin ((p - 1) * (e + 1))) :=
        Finset.univ.filter fun j => j.val / (p - 1) = b.val
      have hC_card : C.card = p - 1 := by
        simpa [C, canonicalBalanced, Fin.ext_iff] using
          (Finset.mem_filter.mp (canonicalBalanced_mem p e hp)).2 b
      have hC_sub : C ⊆ Finset.univ.filter (fun j => φ j = b) := by
        intro j hjC
        have hjdiv : j.val / (p - 1) = b.val := (Finset.mem_filter.mp hjC).2
        have hjge : (k + 1) * (p - 1) ≤ j.val := by
          have h1 : (k + 1) * (p - 1) ≤ b.val * (p - 1) := Nat.mul_le_mul_right (p - 1) hgt
          have h2 := Nat.div_mul_le_self j.val (p - 1)
          rw [hjdiv] at h2
          exact le_trans h1 h2
        have hφj := (ih' j (by rwa [hk1_eq])).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hφj]
        ext
        exact hjdiv
      have hi_not_C : i ∉ C := by
        intro hiC
        have hidiv : i.val / (p - 1) = b.val := (Finset.mem_filter.mp hiC).2
        have hilt : i.val < (k + 1) * (p - 1) := (Finset.mem_filter.mp hiB).2.2
        have : i.val / (p - 1) < k + 1 :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hilt (mul_comm _ _))
        omega
      have hsub_ins : insert i C ⊆ Finset.univ.filter (fun j => φ j = b) :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩) hC_sub
      have hcard_le := Finset.card_le_card hsub_ins
      rw [Finset.card_insert_of_notMem hi_not_C, hC_card, hfib b] at hcard_le
      omega
    have hτ_lt : ∀ i ∈ B, (τ i).val < (k + 1) * (p - 1) := by
      intro i hiB
      by_contra hge
      push Not at hge
      have hfix := (ih' (τ i) (by rwa [hk1_eq])).1
      have heq : τ i = i := τ.injective hfix
      have hilt : i.val < (k + 1) * (p - 1) := (Finset.mem_filter.mp hiB).2.2
      rw [heq] at hge
      omega
    -- Step B: For `i ∈ B`, `i.val ≤ (τ i).val` and `τ i ∈ B`.
    have hτ_ge : ∀ i ∈ B, i.val ≤ (τ i).val := by
      intro i hiB
      have hdiv : i.val / (p - 1) = k := by
        have hlo : k * (p - 1) ≤ i.val := (Finset.mem_filter.mp hiB).2.1
        have hhi : i.val < (k + 1) * (p - 1) := (Finset.mem_filter.mp hiB).2.2
        have h1 : k ≤ i.val / (p - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
        have h2 : i.val / (p - 1) < k + 1 :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hhi (mul_comm _ _))
        omega
      have hbi := biDegExp_eq_add_div hp i.val
      rw [hdiv] at hbi
      have hs := hsum i
      rw [hbi] at hs
      have hle := hφ_le i hiB
      omega
    have hτ_mem : ∀ i ∈ B, τ i ∈ B := by
      intro i hiB
      have hlo : k * (p - 1) ≤ i.val := (Finset.mem_filter.mp hiB).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hlo (hτ_ge i hiB), hτ_lt i hiB⟩
    -- Step C: Since `τ` maps `B` injectively into `B`, `∑_{i ∈ B} (τ i).val = ∑_{i ∈ B} i.val`.
    have hsum_eq : ∑ i ∈ B, i.val = ∑ i ∈ B, (τ i).val := by
      have himg : B.image τ = B := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hiB, rfl⟩
          exact hτ_mem i hiB
        · rw [Finset.card_image_of_injective B τ.injective]
      conv_lhs => rw [← himg]
      rw [Finset.sum_image (fun a _ b _ h => τ.injective h)]
    have hτ_eq_B : ∀ i ∈ B, τ i = i := by
      have hval := (Finset.sum_eq_sum_iff_of_le hτ_ge).mp hsum_eq
      intro i hiB
      exact Fin.ext (hval i hiB).symm
    -- Combine `B` and the higher blocks from IH!
    intro i hi
    rw [hk_eq] at hi
    by_cases hlt : i.val < (k + 1) * (p - 1)
    · have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hlt⟩
      have hτi := hτ_eq_B i hiB
      refine ⟨hτi, ?_⟩
      have hbi := biDegExp_eq_add_div hp i.val
      have hs := hsum i
      rw [hτi, hbi] at hs
      ext
      dsimp only [canonicalBalanced]
      omega
    · push Not at hlt
      exact ih' i (by rwa [hk1_eq])

/-- Exact coefficient `1` on the canonical bidegree exponent `r i = biDegExp p i.val`. -/
theorem coeff_biDegExp_targetPoly [Fact p.Prime] :
    let r : Fin ((p - 1) * (e + 1)) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (fun i => biDegExp p i.val)
    (targetPoly p e).coeff r = 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hp2le : 2 ≤ p := hp.two_le
  let M := (p - 1) * (e + 1)
  let r : Fin M →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => biDegExp p i.val)
  change (targetPoly p e).coeff r = 1
  -- Expand `targetPoly = ∑ τ, ∑ φ ∈ balancedFull, sign τ • monomial (τ + φ) 1`.
  have hexpand : targetPoly p e =
      ∑ τ : Equiv.Perm (Fin M), ∑ φ ∈ balancedFull p e,
        monomial (Finsupp.equivFunOnFinite.symm (fun i => (τ i).val + (φ i).val))
          (Equiv.Perm.sign τ : ZMod p) := by
    unfold targetPoly balancedSymPoly
    rw [Matrix.det_apply, Finset.sum_mul]
    -- Reindex `σ ↦ σ.symm` in `Matrix.det_apply` so the exponent of `X i` is `(τ i).val`.
    refine Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin M))) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hprod_vand :
        ∏ k : Fin M, (Matrix.vandermonde (MvPolynomial.X : Fin M → MvPolynomial (Fin M) (ZMod p)))
            (τ.symm k) k =
          ∏ i : Fin M, (X i : MvPolynomial (Fin M) (ZMod p)) ^ (τ i).val := by
      simp only [Matrix.vandermonde_apply]
      exact Fintype.prod_equiv τ.symm (fun k => X (τ.symm k) ^ k.val)
        (fun i => X i ^ (τ i).val) (fun k => by simp)
    have hsign : Equiv.Perm.sign τ.symm = Equiv.Perm.sign τ := by
      change Equiv.Perm.sign τ⁻¹ = Equiv.Perm.sign τ
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    change (Equiv.Perm.sign τ.symm •
        ∏ k : Fin M, (Matrix.vandermonde (MvPolynomial.X : Fin M → MvPolynomial (Fin M) (ZMod p)))
          (τ.symm k) k) *
        ∏ i : Fin M, (X i : MvPolynomial (Fin M) (ZMod p)) ^ (φ i).val = _
    rw [hprod_vand, hsign, Units.smul_def, zsmul_eq_mul,
      ← map_intCast (C : ZMod p →+* MvPolynomial (Fin M) (ZMod p)), mul_assoc,
      ← Finset.prod_mul_distrib]
    have hprod_mono :
        ∏ i : Fin M, ((X i : MvPolynomial (Fin M) (ZMod p)) ^ (τ i).val * X i ^ (φ i).val) =
          monomial (Finsupp.equivFunOnFinite.symm (fun i => (τ i).val + (φ i).val)) (1 : ZMod p) := by
      have hgen : ∀ s : Finset (Fin M),
          ∏ i ∈ s, (X i : MvPolynomial (Fin M) (ZMod p)) ^ ((τ i).val + (φ i).val) =
            monomial (∑ i ∈ s, Finsupp.single i ((τ i).val + (φ i).val)) (1 : ZMod p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      simp_rw [← pow_add]
      rw [hgen Finset.univ]
      refine congrArg (fun d => monomial d (1 : ZMod p)) ?_
      ext i
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact Finsupp.single_eq_of_ne hji.symm
      · intro h; exact False.elim (h (Finset.mem_univ i))
    rw [hprod_mono, MvPolynomial.C_mul_monomial, mul_one]
  rw [hexpand, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin M))]
  · rw [Finset.sum_eq_single (canonicalBalanced p e hp2le)]
    · have heq : Finsupp.equivFunOnFinite.symm
          (fun i : Fin M => i.val + (canonicalBalanced p e hp2le i).val) = r := by
        ext i
        exact (biDegExp_eq_add_div hp2le i.val).symm
      simp [heq]
    · intro φ hφ hne
      have hneq : Finsupp.equivFunOnFinite.symm
          (fun i : Fin M => i.val + (φ i).val) ≠ r := by
        intro heq
        have hsum : ∀ i : Fin M, ((1 : Equiv.Perm (Fin M)) i).val + (φ i).val = biDegExp p i.val := by
          intro i
          exact congrArg (fun f : Fin M →₀ ℕ => f i) heq
        exact hne (unique_perm_balanced_of_sum_eq_biDegExp p e hp2le 1 φ hφ hsum).2
      simp [hneq]
    · intro hnot
      exact False.elim (hnot (canonicalBalanced_mem p e hp2le))
  · intro τ _ hτ1
    refine Finset.sum_eq_zero fun φ hφ => ?_
    have hneq : Finsupp.equivFunOnFinite.symm
        (fun i : Fin M => (τ i).val + (φ i).val) ≠ r := by
      intro heq
      have hsum : ∀ i : Fin M, (τ i).val + (φ i).val = biDegExp p i.val := by
        intro i
        simpa [r] using congrArg (fun f : Fin M →₀ ℕ => f i) heq
      exact hτ1 (unique_perm_balanced_of_sum_eq_biDegExp p e hp2le τ φ hφ hsum).1
    simp [hneq]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ 1))

/-- **Universal Affine Frobenius-Bidegree Determinant Identity** over `MvPolynomial (Fin M) (ZMod p)`. -/
theorem det_frobeniusBidegree_affine_univ [Fact p.Prime] (hp2 : p ≠ 2) :
    (frobeniusBidegreeMatrixAffine p e (MvPolynomial.X : Fin ((p - 1) * (e + 1)) →
        MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p))).det =
      (-1 : MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p)) ^ (e + 1) *
        (Matrix.vandermonde (MvPolynomial.X : Fin ((p - 1) * (e + 1)) →
          MvPolynomial (Fin ((p - 1) * (e + 1))) (ZMod p))).det *
        cauchyCoeffFull p e MvPolynomial.X 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hp2le : 2 ≤ p := hp.two_le
  let M := (p - 1) * (e + 1)
  let r : Fin M →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => biDegExp p i.val)
  rw [← targetPoly_eq_signed_cauchy]
  -- Expand LHS determinant as a sum over `τ : Equiv.Perm (Fin M)` of `sign τ * monomial (r ∘ τ) 1`.
  have hLHS :
      (frobeniusBidegreeMatrixAffine p e (MvPolynomial.X : Fin M → MvPolynomial (Fin M) (ZMod p))).det =
        ∑ τ : Equiv.Perm (Fin M),
          monomial (Finsupp.mapDomain τ r) (Equiv.Perm.sign τ : ZMod p) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hprod :
        ∏ j : Fin M, (X (τ j) : MvPolynomial (Fin M) (ZMod p)) ^ biDegExp p j.val =
          monomial (Finsupp.mapDomain τ r) (1 : ZMod p) := by
      have hgen : ∀ s : Finset (Fin M),
          ∏ j ∈ s, (X (τ j) : MvPolynomial (Fin M) (ZMod p)) ^ biDegExp p j.val =
            monomial (∑ j ∈ s, Finsupp.single (τ j) (biDegExp p j.val)) (1 : ZMod p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hgen Finset.univ]
      refine congrArg (fun d => monomial d (1 : ZMod p)) ?_
      ext i
      rw [Finsupp.finsetSum_apply, Finsupp.mapDomain_equiv_apply, Finset.sum_eq_single (τ.symm i)]
      · simp [r]
      · intro j _ hj
        exact Finsupp.single_eq_of_ne (fun h => hj (by rw [h, Equiv.symm_apply_apply]))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp only [frobeniusBidegreeMatrixAffine, Matrix.of_apply]
    rw [hprod, Units.smul_def, zsmul_eq_mul,
      ← map_intCast (C : ZMod p →+* MvPolynomial (Fin M) (ZMod p)),
      MvPolynomial.C_mul_monomial, mul_one]
  -- Compare every coefficient `d : Fin M →₀ ℕ` of LHS and `targetPoly p e`.
  ext d
  rw [hLHS, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ (targetPoly p e).support
  · -- Construct the unique `τ : Equiv.Perm (Fin M)` with `Finsupp.mapDomain τ r = d`.
    have hinj := targetPoly_support_injective (p := p) (e := e) hp2 hd
    have hle := fun i => targetPoly_support_le (p := p) (e := e) hp2le hd i
    have hmod := fun i => targetPoly_support_mod_ne (p := p) (e := e) hp2 hd i
    let f : Fin M → Fin M := fun i => biDegInv hp2le (d i) (hle i) (hmod i)
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ h
      apply hinj
      rw [← biDegExp_biDegInv hp2le (d i₁) (hle i₁) (hmod i₁),
        ← biDegExp_biDegInv hp2le (d i₂) (hle i₂) (hmod i₂)]
      exact congrArg (fun x : Fin M => biDegExp p x.val) h
    let σ : Equiv.Perm (Fin M) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let τ : Equiv.Perm (Fin M) := σ.symm
    have hmap : Finsupp.mapDomain τ r = d := by
      ext i
      rw [Finsupp.mapDomain_equiv_apply]
      change biDegExp p (σ i).val = d i
      exact biDegExp_biDegInv hp2le (d i) (hle i) (hmod i)
    rw [Finset.sum_eq_single τ]
    · simp only [hmap, ↓reduceIte]
      have hcoeff := coeff_targetPoly_perm (p := p) (e := e) τ r
      rw [hmap, coeff_biDegExp_targetPoly, mul_one] at hcoeff
      exact hcoeff.symm
    · intro τ' _ hne
      have hneq : Finsupp.mapDomain τ' r ≠ d := by
        intro hmap'
        apply hne
        ext j
        have heq := congrArg (fun g : Fin M →₀ ℕ => g (τ' j)) (hmap'.trans hmap.symm)
        rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply] at heq
        simp only [Equiv.symm_apply_apply] at heq
        change biDegExp p j.val = biDegExp p (τ.symm (τ' j)).val at heq
        have hval := biDegExp_injective hp2le heq
        have hfin : j = τ.symm (τ' j) := Fin.ext hval
        exact congrArg Fin.val ((Equiv.eq_symm_apply τ).mp hfin).symm
      simp [hneq]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ τ))
  · -- `d ∉ support`: LHS sum is also `0` because every `mapDomain τ r` has nonzero coeff `sign τ`.
    have hd0 : (targetPoly p e).coeff d = 0 :=
      MvPolynomial.notMem_support_iff.mp hd
    rw [hd0]
    refine Finset.sum_eq_zero fun τ _ => ?_
    have hneq : Finsupp.mapDomain τ r ≠ d := by
      intro hmap
      have hcoeff := coeff_targetPoly_perm (p := p) (e := e) τ r
      rw [hmap, coeff_biDegExp_targetPoly, mul_one, hd0] at hcoeff
      have hsign : (Equiv.Perm.sign τ : ZMod p) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      exact hsign hcoeff.symm
    simp [hneq]

end AffineIdentity

section HomogeneousIdentity

/-- **Universal Homogeneous Frobenius-Bidegree Determinant Identity** over any commutative ring `R`
of odd prime characteristic `p`. -/
theorem det_frobeniusBidegree_hom {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hp2 : p ≠ 2) (e : ℕ) (x y : Fin ((p - 1) * (e + 1)) → R) :
    (frobeniusBidegreeMatrix p e x y).det =
      (-1 : R) ^ (e + 1) *
        (∏ i : Fin ((p - 1) * (e + 1)), ∏ j ∈ Finset.Ioi i, (x j * y i - x i * y j)) *
        cauchyCoeffFull p e x y := by
  have hp : p.Prime := Fact.out
  have hp2le : 2 ≤ p := hp.two_le
  let M := (p - 1) * (e + 1)
  -- First prove the universal identity in `Q := MvPolynomial (Fin M ⊕ Fin M) (ZMod p)`.
  let Q := MvPolynomial (Fin M ⊕ Fin M) (ZMod p)
  let Xv : Fin M → Q := fun i => MvPolynomial.X (Sum.inl i)
  let Yv : Fin M → Q := fun i => MvPolynomial.X (Sum.inr i)
  have huniv :
      (frobeniusBidegreeMatrix p e Xv Yv).det =
        (-1 : Q) ^ (e + 1) *
          (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (Xv j * Yv i - Xv i * Yv j)) *
          cauchyCoeffFull p e Xv Yv := by
    let K := FractionRing Q
    let ι : Q →+* K := algebraMap Q K
    have hι_inj : Function.Injective ι := IsFractionRing.injective Q K
    apply hι_inj
    let t : Fin M → K := fun i => ι (Xv i) / ι (Yv i)
    have hYv_ne : ∀ i : Fin M, ι (Yv i) ≠ 0 := by
      intro i h0
      have : Yv i = 0 := hι_inj (h0.trans (map_zero ι).symm)
      exact MvPolynomial.X_ne_zero (Sum.inr i) this
    -- Evaluate `det_frobeniusBidegree_affine_univ` in `K` at `t`.
    let φ : MvPolynomial (Fin M) (ZMod p) →+* K :=
      MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C) t
    have haff := congrArg φ (det_frobeniusBidegree_affine_univ (p := p) (e := e) hp2)
    have hφ_LHS : φ (frobeniusBidegreeMatrixAffine p e MvPolynomial.X).det =
        (frobeniusBidegreeMatrixAffine p e t).det := by
      rw [RingHom.map_det φ]
      congr 1
      ext i j
      simp [frobeniusBidegreeMatrixAffine, φ]
    have hφ_vand : φ (Matrix.vandermonde MvPolynomial.X).det =
        ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (t j - t i) := by
      rw [Matrix.det_vandermonde, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [φ]
    have hφ_cauchy : φ (cauchyCoeffFull p e MvPolynomial.X 1) = cauchyCoeffFull p e t 1 := by
      unfold cauchyCoeffFull cauchyCoeff
      rw [frobeniusSocle_univ_eq_balancedFull, frobeniusSocle_univ_eq_balancedFull,
        map_mul, map_pow, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [φ]
    rw [hφ_LHS, map_mul, map_mul, map_pow, map_neg, map_one, hφ_vand, hφ_cauchy] at haff
    -- Multiply both sides of `haff` by `∏ i : Fin M, ι (Yv i) ^ ((p - 2) + p * e)`.
    let D : ℕ := (p - 2) + p * e
    have hD_eq : D = (M - 1) + e := by
      dsimp only [D, M]
      have h1 : (p - 1) * (e + 1) = (p - 1) + (p - 1) * e := by ring
      have h2 : p * e = (p - 1) * e + e := by
        have : p = (p - 1) + 1 := by omega
        calc p * e = ((p - 1) + 1) * e := by rw [← this]
          _ = (p - 1) * e + e := by ring
      omega
    have hmul_eq := congrArg (fun z : K => (∏ i : Fin M, ι (Yv i) ^ D) * z) haff
    -- LHS simplifies to `ι ((frobeniusBidegreeMatrix p e Xv Yv).det)`.
    have hLHS_clear :
        (∏ i : Fin M, ι (Yv i) ^ D) * (frobeniusBidegreeMatrixAffine p e t).det =
          ι (frobeniusBidegreeMatrix p e Xv Yv).det := by
      rw [← Matrix.det_diagonal, ← Matrix.det_mul, RingHom.map_det ι]
      congr 1
      ext i j
      simp only [Matrix.diagonal_mul, frobeniusBidegreeMatrixAffine, frobeniusBidegreeMatrix,
        Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_mul, map_pow, t]
      rw [div_pow]
      have hle : biDegExp p j.val ≤ D := biDegExp_le hp2le j
      have hy : ι (Yv i) ^ D = ι (Yv i) ^ (D - biDegExp p j.val) * ι (Yv i) ^ biDegExp p j.val := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hy]
      have hne := pow_ne_zero (biDegExp p j.val) (hYv_ne i)
      rw [mul_assoc, mul_div_cancel₀ _ hne, mul_comm]
    -- Vandermonde clearing: `(∏ i, ι (Yv i)^(M - 1)) * ∏ i < j, (t j - t i) = ∏ i < j, (ι (Xv j)*ι (Yv i) - ι (Xv i)*ι (Yv j))`.
    have hvand_clear :
        (∏ i : Fin M, ι (Yv i) ^ (M - 1)) * (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (t j - t i)) =
          ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (ι (Xv j) * ι (Yv i) - ι (Xv i) * ι (Yv j)) := by
      have hpair_prod :
          ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (ι (Yv i) * ι (Yv j)) =
            ∏ i : Fin M, ι (Yv i) ^ (M - 1) := by
        have h1 : ∀ i : Fin M,
            ∏ j ∈ Finset.Ioi i, (ι (Yv i) * ι (Yv j)) =
              ι (Yv i) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, ι (Yv j) := by
          intro i
          rw [Finset.prod_mul_distrib, Finset.prod_const]
        simp_rw [h1, Finset.prod_mul_distrib]
        have h2 :
            ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, ι (Yv j) =
              ∏ j : Fin M, ι (Yv j) ^ (Finset.Iio j).card := by
          rw [Finset.prod_sigma']
          have hswap :
              ∏ p' ∈ (Finset.univ : Finset (Fin M)).sigma (fun i => Finset.Ioi i), ι (Yv p'.2) =
                ∏ p' ∈ (Finset.univ : Finset (Fin M)).sigma (fun j => Finset.Iio j), ι (Yv p'.1) := by
            refine Finset.prod_bij (fun p' _ => ⟨p'.2, p'.1⟩) ?_ ?_ ?_ ?_
            · intro p' hp'
              simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi,
                Finset.mem_Iio] at hp' ⊢
              exact hp'
            · intro p₁ _ p₂ _ h
              have h1' : p₁.2 = p₂.2 := congrArg Sigma.fst h
              have h2' : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
              exact Sigma.ext h2' (heq_of_eq h1')
            · intro q hq
              refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
              simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi,
                Finset.mem_Iio] at hq ⊢
              exact hq
            · intro _ _; rfl
          rw [hswap, Finset.prod_sigma]
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only
          rw [Finset.prod_const]
        rw [h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add]
        congr 1
        have hcard : (Finset.Ioi i).card + (Finset.Iio i).card = M - 1 := by
          have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            simp only [Finset.mem_Ioi, Finset.mem_Iio] at h1 h2
            exact lt_asymm h1 h2
          have hunion : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
            ext x
            simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
              Finset.mem_univ, and_true]
            constructor
            · rintro (h | h)
              · exact ne_of_gt h
              · exact ne_of_lt h
            · intro h
              exact (lt_or_gt_of_ne h).symm
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
        exact hcard
      rw [← hpair_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [t]
      have hi := hYv_ne i
      have hj := hYv_ne j
      rw [mul_sub, mul_assoc (ι (Yv i)), mul_div_cancel₀ _ hj,
        mul_comm (ι (Yv i)) (ι (Yv j)), mul_assoc (ι (Yv j)), mul_div_cancel₀ _ hi,
        mul_comm (ι (Yv i)) (ι (Xv j)), mul_comm (ι (Yv j)) (ι (Xv i))]
    -- Cauchy clearing: `(∏ i, ι (Yv i)^e) * cauchyCoeffFull p e t 1 = cauchyCoeffFull p e (ι ∘ Xv) (ι ∘ Yv)`.
    have hcauchy_clear :
        (∏ i : Fin M, ι (Yv i) ^ e) * cauchyCoeffFull p e t 1 =
          ι (cauchyCoeffFull p e Xv Yv) := by
      unfold cauchyCoeffFull cauchyCoeff
      rw [frobeniusSocle_univ_eq_balancedFull, frobeniusSocle_univ_eq_balancedFull,
        map_mul, map_pow, map_natCast, map_sum, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Pi.one_apply, one_pow, mul_one, map_mul, map_pow, t, div_pow]
      have hle : (ψ i).val ≤ e := by have := (ψ i).isLt; omega
      have hy : ι (Yv i) ^ e = ι (Yv i) ^ (e - (ψ i).val) * ι (Yv i) ^ (ψ i).val := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hy]
      have hne := pow_ne_zero (ψ i).val (hYv_ne i)
      rw [mul_assoc, mul_div_cancel₀ _ hne, mul_comm]
    -- Combine the cleared LHS and RHS in `K`!
    rw [hLHS_clear] at hmul_eq
    have hsplit_Y : (∏ i : Fin M, ι (Yv i) ^ D) =
        (∏ i : Fin M, ι (Yv i) ^ (M - 1)) * (∏ i : Fin M, ι (Yv i) ^ e) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, hD_eq]
    rw [hsplit_Y] at hmul_eq
    have hRHS_rearr :
        ((∏ i : Fin M, ι (Yv i) ^ (M - 1)) * (∏ i : Fin M, ι (Yv i) ^ e)) *
            ((-1 : K) ^ (e + 1) * (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (t j - t i)) *
              cauchyCoeffFull p e t 1) =
        (-1 : K) ^ (e + 1) *
          ((∏ i : Fin M, ι (Yv i) ^ (M - 1)) * (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (t j - t i))) *
          ((∏ i : Fin M, ι (Yv i) ^ e) * cauchyCoeffFull p e t 1) := by
      ring
    rw [hRHS_rearr, hvand_clear, hcauchy_clear] at hmul_eq
    rw [hmul_eq, map_mul, map_mul, map_pow, map_neg, map_one, map_prod]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  -- Specialize `huniv` to ANY `[CommRing R] [CharP R p]` via `eval₂Hom (ZMod.castHom dvd_rfl R) (Sum.elim x y)`.
  let evalR : MvPolynomial (Fin M ⊕ Fin M) (ZMod p) →+* R :=
    MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) R) (Sum.elim x y)
  have hevalX : ∀ i : Fin M, evalR (Xv i) = x i := fun i => by simp [evalR, Xv]
  have hevalY : ∀ i : Fin M, evalR (Yv i) = y i := fun i => by simp [evalR, Yv]
  have hspec := congrArg evalR huniv
  have hLHS_spec : evalR (frobeniusBidegreeMatrix p e Xv Yv).det =
      (frobeniusBidegreeMatrix p e x y).det := by
    rw [RingHom.map_det evalR]
    congr 1
    ext i j
    simp [frobeniusBidegreeMatrix, hevalX, hevalY]
  have hV_spec : evalR (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (Xv j * Yv i - Xv i * Yv j)) =
      ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (x j * y i - x i * y j) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [hevalX, hevalY]
  have hC_spec : evalR (cauchyCoeffFull p e Xv Yv) = cauchyCoeffFull p e x y := by
    unfold cauchyCoeffFull cauchyCoeff
    rw [frobeniusSocle_univ_eq_balancedFull, frobeniusSocle_univ_eq_balancedFull,
      map_mul, map_pow, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hevalX, hevalY]
  rw [hLHS_spec, map_mul, map_mul, map_pow, map_neg, map_one, hV_spec, hC_spec] at hspec
  exact hspec

end HomogeneousIdentity

end TruthMines.FrobeniusBidegreeNrcBarrier
