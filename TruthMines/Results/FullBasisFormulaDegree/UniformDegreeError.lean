module

public import TruthMines.Results.FullBasisFormulaDegree.TelescopingCert

/-!
# General-Ring `2 · s^(14/15)` Probabilistic Degree for Full-Binary-Basis (`B₂`) Formulas

Proves the unconditional ring-universal probabilistic degree theorem for full-binary-basis (`B₂`,
all `16` binary Boolean gates including `XOR` and `XNOR`) Boolean formulas over **every**
commutative ring `R`:

* `B2Formula.probDegree_inv1024_le_pow_14_15`:
  Every `B₂`-formula `F` of leaf size `s = F.size ≥ 1` admits a uniform probabilistic polynomial
  over `R` computing `F.eval` with worst-case error at most `1 / 1024` and degree at most
  `2 · s^(14/15)`.

## Proof Architecture

* **Tree-preserving heavy cut (`HeavyTree`)**: At `r = 256` and `T = s / 256 ≥ 1`, non-degenerate
  nodes of size `≥ T` form a binary skeleton with `B` terminals of sizes in `[T, 2T)` (total size
  `m T`, `1 ≤ B ≤ m ≤ 256`) and `2B - 1` unary spine chains. Along each chain, greedy packing with
  threshold `T / 8` merges small steps into 1-hole segments of leaf budget `≤ T / 8` while keeping
  larger steps (`> T / 8`) as scalar binary gates, ensuring every consecutive pair on a chain has
  combined size `> T / 8` (`AdjHeavy`) and bounding the total chain item count by
  `J ≤ 16(256 - m) + 2B`.
* **Uncentered intercepts & 3-level active telescoping (`P₁, P₃, P₅`)**: Leaving each small-segment
  intercept `b = g_x(0)` uncentered in `b + Δ(1 - 2Φ)z` (`WPoly.smallSegW`) separates `b` from its
  entire descendant subtree `z`, whose random charge is deterministically at least
  `b₀ = 18 / 125 = 0.144 ≥ (1 / 8)^(14/15)`. Substituting `c + (P₁ - c) + (P₃ - P₁) + (P₅ - P₃)`
  charges higher majorities only when lower majorities fail and closes the fixed-error `1 / 1024`
  induction in a single exponential-moment truncation (`WPoly.trunc`) without multi-round
  amplification chains.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.FullBasisFormulaDegree

open MvPolynomial Finset Classical
open TruthMines.Core.Probability.ProbabilisticPolynomials

/-! ### Product-space MGF and union-bound combinators -/

section ProductCombinators

lemma sum_exp_add_prod {α β : Type} [Fintype α] [Fintype β]
    (Z1 : α → ℝ) (Z2 : β → ℝ) (u C1 C2 : ℝ)
    (h1 : ∑ a : α, Real.exp (u * Z1 a) ≤ Fintype.card α * Real.exp (u * C1))
    (h2 : ∑ b : β, Real.exp (u * Z2 b) ≤ Fintype.card β * Real.exp (u * C2)) :
    ∑ p : α × β, Real.exp (u * (Z1 p.1 + Z2 p.2)) ≤
      Fintype.card (α × β) * Real.exp (u * (C1 + C2)) := by
  have hsplit : ∑ p : α × β, Real.exp (u * (Z1 p.1 + Z2 p.2)) =
      (∑ a : α, Real.exp (u * Z1 a)) * (∑ b : β, Real.exp (u * Z2 b)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_add, Real.exp_add]
  rw [hsplit]
  have ha0 : 0 ≤ ∑ a : α, Real.exp (u * Z1 a) :=
    Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  have hb0 : 0 ≤ (Fintype.card α : ℝ) * Real.exp (u * C1) := by positivity
  calc (∑ a : α, Real.exp (u * Z1 a)) * (∑ b : β, Real.exp (u * Z2 b))
      ≤ ((Fintype.card α : ℝ) * Real.exp (u * C1)) *
          ((Fintype.card β : ℝ) * Real.exp (u * C2)) := mul_le_mul h1 h2
            (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) hb0
    _ = ((Fintype.card α : ℝ) * Fintype.card β) *
          (Real.exp (u * C1) * Real.exp (u * C2)) := by ring
    _ = Fintype.card (α × β) * Real.exp (u * (C1 + C2)) := by
          rw [Fintype.card_prod, Nat.cast_mul, ← Real.exp_add, mul_add]

lemma card_bad_prod {α β : Type} [Fintype α] [Fintype β]
    (G1 : α → Prop) (G2 : β → Prop)
    [d1 : DecidablePred fun a : α => ¬ G1 a]
    [d2 : DecidablePred fun b : β => ¬ G2 b]
    [d12 : DecidablePred fun p : α × β => ¬ (G1 p.1 ∧ G2 p.2)]
    {e1 e2 : ℝ}
    (h1 : ((@univ.filter α (fun a => ¬ G1 a) d1).card : ℝ) ≤ e1 * Fintype.card α)
    (h2 : ((@univ.filter β (fun b => ¬ G2 b) d2).card : ℝ) ≤ e2 * Fintype.card β) :
    ((@univ.filter (α × β) (fun p => ¬ (G1 p.1 ∧ G2 p.2)) d12).card : ℝ) ≤
      (e1 + e2) * Fintype.card (α × β) := by
  have heq12 : @univ.filter (α × β) (fun p => ¬ (G1 p.1 ∧ G2 p.2)) d12 =
      univ.filter (fun p : α × β => ¬ (G1 p.1 ∧ G2 p.2)) := by ext; simp
  have heq1 : @univ.filter α (fun a => ¬ G1 a) d1 = univ.filter (fun a : α => ¬ G1 a) := by
    ext; simp
  have heq2 : @univ.filter β (fun b => ¬ G2 b) d2 = univ.filter (fun b : β => ¬ G2 b) := by
    ext; simp
  rw [heq12]
  rw [heq1] at h1
  rw [heq2] at h2
  have hsub : (univ.filter fun p : α × β => ¬ (G1 p.1 ∧ G2 p.2)) ⊆
      (univ.filter fun p : α × β => ¬ G1 p.1) ∪ (univ.filter fun p : α × β => ¬ G2 p.2) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, not_and_or, mem_union] at hp ⊢
    exact hp
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc1 := card_filter_fst (α := α) (β := β) (fun a => ¬ G1 a)
  have hc2 := card_filter_snd (α := α) (β := β) (fun b => ¬ G2 b)
  calc (((univ.filter fun p : α × β => ¬ (G1 p.1 ∧ G2 p.2)).card : ℕ) : ℝ)
      ≤ ((univ.filter fun p : α × β => ¬ G1 p.1).card : ℝ) +
          ((univ.filter fun p : α × β => ¬ G2 p.2).card : ℝ) := by exact_mod_cast hcard
    _ = ((univ.filter fun a => ¬ G1 a).card : ℝ) * Fintype.card β +
          Fintype.card α * ((univ.filter fun b => ¬ G2 b).card : ℝ) := by
          rw [hc1, hc2]; push_cast; ring
    _ ≤ (e1 * Fintype.card α) * Fintype.card β +
          Fintype.card α * (e2 * Fintype.card β) := by gcongr
    _ = (e1 + e2) * Fintype.card (α × β) := by
          rw [Fintype.card_prod, Nat.cast_mul]; ring

end ProductCombinators

/-! ### Single-occurrence `(P₁, P₃, P₅)` expectation and union bounds -/

section SingleOccurrence

variable {R : Type} [CommRing R] {n : ℕ}

/-- Three independent `(1, 3, 5)`-majority estimates for a Boolean target `f`. -/
structure BitEst (R : Type) [CommRing R] (n : ℕ) where
  P1 : ProbPoly R n
  P3 : ProbPoly R n
  P5 : ProbPoly R n

/-- Correctness and degree invariants of a `BitEst` at base error `p = 1 / 1024` and base degree
budget `D`. -/
def BitEst.Valid (E : BitEst R n) (f : (Fin n → Bool) → Bool) (D : ℝ) : Prop :=
  E.P1.Computes f (1 / 1024) ∧
  E.P3.Computes f (3 * (1 / 1024 : ℝ) ^ 2) ∧
  E.P5.Computes f (10 * (1 / 1024 : ℝ) ^ 3) ∧
  (E.P1.degree : ℝ) ≤ D ∧
  (E.P3.degree : ℝ) ≤ 3 * D ∧
  (E.P5.degree : ℝ) ≤ 5 * D

/-- Builds a `BitEst` from any base `ProbPoly` of error `≤ 1 / 1024` and degree `≤ D`. -/
noncomputable def BitEst.ofBase (P : ProbPoly R n) (f : (Fin n → Bool) → Bool) {D : ℝ}
    (hP : P.Computes f (1 / 1024)) (hd : (P.degree : ℝ) ≤ D) :
    { E : BitEst R n // E.Valid f D } := by
  have h3 := amplify_choose P f (1 / 1024) (by norm_num) hP 1
  have h5 := amplify_choose P f (1 / 1024) (by norm_num) hP 2
  let P3 := Classical.choose h3
  have hP3 := Classical.choose_spec h3
  let P5 := Classical.choose h5
  have hP5 := Classical.choose_spec h5
  refine ⟨⟨P, P3, P5⟩, hP, ?_, ?_, hd, ?_, ?_⟩
  · have hc3 : (2 * 1 + 1).choose (1 + 1) = 3 := by decide
    exact hP3.1.mono (by rw [hc3]; norm_num)
  · have hc5 : (2 * 2 + 1).choose (2 + 1) = 10 := by decide
    exact hP5.1.mono (by rw [hc5]; norm_num)
  · calc (P3.degree : ℝ) ≤ ((3 * P.degree : ℕ) : ℝ) := by exact_mod_cast hP3.2
      _ = 3 * (P.degree : ℝ) := by push_cast; ring
      _ ≤ 3 * D := by linarith
  · calc (P5.degree : ℝ) ≤ ((5 * P.degree : ℕ) : ℝ) := by exact_mod_cast hP5.2
      _ = 5 * (P.degree : ℝ) := by push_cast; ring
      _ ≤ 5 * D := by linarith

/-- Exact zero-error, zero-degree `BitEst` for a constant Boolean `b`. -/
noncomputable def BitEst.ofConst (b : Bool) {D : ℝ} (hD : 0 ≤ D) :
    { E : BitEst R n // E.Valid (fun _ => b) D } := by
  let P := ProbPoly.ofPoly (MvPolynomial.C (bit R b) : MvPolynomial (Fin n) R)
  have hP : P.Computes (fun _ => b) (1 / 1024) :=
    ProbPoly.ofPoly_computes _ _ (fun _ => by simp) (by norm_num)
  have hd : (P.degree : ℝ) ≤ D := by
    rw [ProbPoly.ofPoly_degree, totalDegree_C]
    simpa using hD
  exact BitEst.ofBase P (fun _ => b) hP hd

/-- Sample space of a centered occurrence `(c, ω₁, ω₃, ω₅)`. -/
abbrev CenteredΩ (E : BitEst R n) : Type :=
  Bool × E.P1.Ω × E.P3.Ω × E.P5.Ω

/-- Sample space of an uncentered intercept occurrence `(ω₁, ω₃, ω₅)`. -/
abbrev InterceptΩ (E : BitEst R n) : Type :=
  E.P1.Ω × E.P3.Ω × E.P5.Ω

lemma centered_badP5_le (E : BitEst R n) {f : (Fin n → Bool) → Bool} {D : ℝ}
    (hE : E.Valid f D) (x : Fin n → Bool) :
    ((univ.filter fun ω : CenteredΩ E =>
        MvPolynomial.eval (fun i => bit R (x i)) (E.P5.poly ω.2.2.2) ≠ bit R (f x)).card : ℝ) ≤
      (10 * (1 / 1024 : ℝ) ^ 3) * Fintype.card (CenteredΩ E) := by
  have h1 := card_filter_snd (α := Bool) (β := E.P1.Ω × E.P3.Ω × E.P5.Ω)
    (fun p => MvPolynomial.eval (fun i => bit R (x i)) (E.P5.poly p.2.2) ≠ bit R (f x))
  have h2 := card_filter_snd (α := E.P1.Ω) (β := E.P3.Ω × E.P5.Ω)
    (fun p => MvPolynomial.eval (fun i => bit R (x i)) (E.P5.poly p.2) ≠ bit R (f x))
  have h3 := card_filter_snd (α := E.P3.Ω) (β := E.P5.Ω)
    (fun ω5 => MvPolynomial.eval (fun i => bit R (x i)) (E.P5.poly ω5) ≠ bit R (f x))
  have h5 : (E.P5.errCount f x : ℝ) ≤ (10 * (1 / 1024 : ℝ) ^ 3) * Fintype.card E.P5.Ω :=
    hE.2.2.1 x
  unfold ProbPoly.errCount at h5
  rw [h1, h2, h3]
  have hcard : (Fintype.card (CenteredΩ E) : ℝ) =
      (Fintype.card Bool : ℝ) * (Fintype.card E.P1.Ω *
        (Fintype.card E.P3.Ω * Fintype.card E.P5.Ω)) := by
    simp only [CenteredΩ, Fintype.card_prod, Nat.cast_mul]
  rw [hcard]
  push_cast
  have hc : (0 : ℝ) ≤ (Fintype.card Bool : ℝ) * Fintype.card E.P1.Ω * Fintype.card E.P3.Ω := by
    positivity
  nlinarith

lemma intercept_badP5_le (E : BitEst R n) {f : (Fin n → Bool) → Bool} {D : ℝ}
    (hE : E.Valid f D) (x : Fin n → Bool) :
    ((univ.filter fun ω : InterceptΩ E =>
        MvPolynomial.eval (fun i => bit R (x i)) (E.P5.poly ω.2.2) ≠ bit R (f x)).card : ℝ) ≤
      (10 * (1 / 1024 : ℝ) ^ 3) * Fintype.card (InterceptΩ E) := by
  have h2 := card_filter_snd (α := E.P1.Ω) (β := E.P3.Ω × E.P5.Ω)
    (fun p => MvPolynomial.eval (fun i => bit R (x i)) (E.P5.poly p.2) ≠ bit R (f x))
  have h3 := card_filter_snd (α := E.P3.Ω) (β := E.P5.Ω)
    (fun ω5 => MvPolynomial.eval (fun i => bit R (x i)) (E.P5.poly ω5) ≠ bit R (f x))
  have h5 : (E.P5.errCount f x : ℝ) ≤ (10 * (1 / 1024 : ℝ) ^ 3) * Fintype.card E.P5.Ω :=
    hE.2.2.1 x
  unfold ProbPoly.errCount at h5
  rw [h2, h3]
  have hcard : (Fintype.card (InterceptΩ E) : ℝ) =
      (Fintype.card E.P1.Ω : ℝ) * (Fintype.card E.P3.Ω * Fintype.card E.P5.Ω) := by
    simp only [InterceptΩ, Fintype.card_prod, Nat.cast_mul]
  rw [hcard]
  push_cast
  have hc : (0 : ℝ) ≤ (Fintype.card E.P1.Ω : ℝ) * Fintype.card E.P3.Ω := by positivity
  nlinarith

/-- Exact product expectation bound for a centered occurrence's exponential moment. -/
lemma centered_exp_sum_le (E : BitEst R n) {f : (Fin n → Bool) → Bool} {D : ℝ}
    (hE : E.Valid f D) {a b0 : ℝ} (hb0 : 0 ≤ b0) (hba : b0 ≤ a) (x : Fin n → Bool) :
    ∑ ω : CenteredΩ E,
        Real.exp ((3 / 5) * WPoly.nonIntCharge a b0 (f x) ω.1
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω.2.1))
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω.2.2.1))) ≤
      Fintype.card (CenteredΩ E) *
        ((1 - (1 / 1024 : ℝ) - 3 * (1 / 1024 : ℝ) ^ 2) *
          ((Real.exp ((3 / 5) * a) + Real.exp ((3 / 5) * b0)) / 2) +
         (1 / 1024 : ℝ) * Real.exp (3 * (3 / 5) * a) +
         3 * (1 / 1024 : ℝ) ^ 2 * Real.exp (5 * (3 / 5) * a)) := by
  set y := f x
  set M0 : ℝ := (Real.exp ((3 / 5) * a) + Real.exp ((3 / 5) * b0)) / 2
  set E3 : ℝ := Real.exp (3 * (3 / 5) * a)
  set E5 : ℝ := Real.exp (5 * (3 / 5) * a)
  have hM0_le_E3 : M0 ≤ E3 := by
    have h1 : Real.exp ((3 / 5) * b0) ≤ Real.exp ((3 / 5) * a) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp ((3 / 5) * a) ≤ E3 :=
      Real.exp_le_exp.mpr (by have : 0 ≤ a := hb0.trans hba; linarith)
    dsimp [M0]; linarith
  have hM0_le_E5 : M0 ≤ E5 := by
    have h2 : E3 ≤ E5 :=
      Real.exp_le_exp.mpr (by have : 0 ≤ a := hb0.trans hba; linarith)
    linarith
  -- Sum over `c : Bool` and `ω5 : E.P5.Ω`
  have hbool : ∀ (v1 v3 : R),
      ∑ c : Bool, Real.exp ((3 / 5) * WPoly.nonIntCharge a b0 y c v1 v3) =
        2 * (if v3 ≠ bit R y then E5 else if v1 ≠ bit R y then E3 else M0) := by
    intro v1 v3
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, WPoly.nonIntCharge]
    by_cases hv3 : v3 = bit R y
    · by_cases hv1 : v1 = bit R y
      · rw [hv3, hv1]; cases y <;> (simp [M0]; ring)
      · simp [hv3, hv1, E3]; ring_nf
    · simp [hv3, E5]; ring_nf
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner :
      ∑ p : E.P1.Ω × E.P3.Ω × E.P5.Ω,
        ∑ c : Bool, Real.exp ((3 / 5) * WPoly.nonIntCharge a b0 y c
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly p.1))
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly p.2.1))) =
      2 * (Fintype.card E.P5.Ω : ℝ) *
        ∑ ω1 : E.P1.Ω, ∑ ω3 : E.P3.Ω,
          (if MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y then E5
           else if MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω1) ≠ bit R y then E3
           else M0) := by
    simp_rw [Fintype.sum_prod_type, hbool, Finset.sum_const, card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω3 _ => ?_
    ring
  rw [hinner]
  set B1 : Finset E.P1.Ω := univ.filter fun ω1 =>
    MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω1) ≠ bit R y
  set B3 : Finset E.P3.Ω := univ.filter fun ω3 =>
    MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y
  have hB1_le : (B1.card : ℝ) ≤ (1 / 1024 : ℝ) * Fintype.card E.P1.Ω := hE.1 x
  have hB3_le : (B3.card : ℝ) ≤ (3 * (1 / 1024 : ℝ) ^ 2) * Fintype.card E.P3.Ω := hE.2.1 x
  have hB3_card_le : B3.card ≤ Fintype.card E.P3.Ω := Finset.card_le_univ _
  have hG3 : ((Fintype.card E.P3.Ω : ℝ) - B3.card) ≤ Fintype.card E.P3.Ω := by
    have : (0 : ℝ) ≤ B3.card := Nat.cast_nonneg _
    linarith
  have hG3_nonneg : 0 ≤ (Fintype.card E.P3.Ω : ℝ) - B3.card := by
    have : (B3.card : ℝ) ≤ Fintype.card E.P3.Ω := by exact_mod_cast hB3_card_le
    linarith
  have hsum13 :
      ∑ ω1 : E.P1.Ω, ∑ ω3 : E.P3.Ω,
        (if MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y then E5
         else if MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω1) ≠ bit R y then E3
         else M0) =
      (Fintype.card E.P1.Ω : ℝ) * (Fintype.card E.P3.Ω : ℝ) * M0 +
      ((Fintype.card E.P3.Ω : ℝ) - B3.card) * (B1.card : ℝ) * (E3 - M0) +
      (Fintype.card E.P1.Ω : ℝ) * (B3.card : ℝ) * (E5 - M0) := by
    have hrow : ∀ ω1 : E.P1.Ω,
        ∑ ω3 : E.P3.Ω,
          (if MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y then E5
           else if MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω1) ≠ bit R y then E3
           else M0) =
        (B3.card : ℝ) * E5 + ((Fintype.card E.P3.Ω : ℝ) - B3.card) *
          (if ω1 ∈ B1 then E3 else M0) := by
      intro ω1
      have hite1 : (if MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω1) ≠ bit R y
          then E3 else M0) = (if ω1 ∈ B1 then E3 else M0) := by
        simp [B1]
      simp_rw [hite1]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcomp : (univ.filter fun ω3 : E.P3.Ω =>
          ¬ MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y).card + B3.card =
          Fintype.card E.P3.Ω := by
        have hcard3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset E.P3.Ω))
          (p := fun ω3 => MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y)
        rw [card_univ, add_comm] at hcard3
        exact hcard3
      have hcompR : ((univ.filter fun ω3 : E.P3.Ω =>
          ¬ MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y).card : ℝ) =
          (Fintype.card E.P3.Ω : ℝ) - B3.card := by
        have hcast : ((univ.filter fun ω3 : E.P3.Ω =>
            ¬ MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y).card : ℝ) +
            B3.card = Fintype.card E.P3.Ω := by exact_mod_cast hcomp
        linarith
      rw [hcompR]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hfilt1 : (univ.filter fun x : E.P1.Ω => x ∈ B1) = B1 := by ext; simp
    have hcomp1 : (univ.filter fun x : E.P1.Ω => x ∉ B1).card + B1.card =
        Fintype.card E.P1.Ω := by
      have hcard1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset E.P1.Ω))
        (p := fun x => x ∈ B1)
      rw [card_univ, hfilt1, add_comm] at hcard1
      exact hcard1
    have hcomp1R : ((univ.filter fun x : E.P1.Ω => x ∉ B1).card : ℝ) =
        (Fintype.card E.P1.Ω : ℝ) - B1.card := by
      have hcast : ((univ.filter fun x : E.P1.Ω => x ∉ B1).card : ℝ) + B1.card =
          Fintype.card E.P1.Ω := by exact_mod_cast hcomp1
      linarith
    rw [hfilt1, hcomp1R]
    ring
  rw [hsum13]
  have ht2 : ((Fintype.card E.P3.Ω : ℝ) - B3.card) * (B1.card : ℝ) * (E3 - M0) ≤
      (Fintype.card E.P3.Ω : ℝ) * ((1 / 1024 : ℝ) * Fintype.card E.P1.Ω) * (E3 - M0) := by
    have hE3M0 : 0 ≤ E3 - M0 := by linarith
    have hm1 : ((Fintype.card E.P3.Ω : ℝ) - B3.card) * (B1.card : ℝ) ≤
        (Fintype.card E.P3.Ω : ℝ) * ((1 / 1024 : ℝ) * Fintype.card E.P1.Ω) :=
      mul_le_mul hG3 hB1_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right hm1 hE3M0
  have ht3 : (Fintype.card E.P1.Ω : ℝ) * (B3.card : ℝ) * (E5 - M0) ≤
      (Fintype.card E.P1.Ω : ℝ) * ((3 * (1 / 1024 : ℝ) ^ 2) * Fintype.card E.P3.Ω) * (E5 - M0) := by
    have hE5M0 : 0 ≤ E5 - M0 := by linarith
    have hm2 : (Fintype.card E.P1.Ω : ℝ) * (B3.card : ℝ) ≤
        (Fintype.card E.P1.Ω : ℝ) * ((3 * (1 / 1024 : ℝ) ^ 2) * Fintype.card E.P3.Ω) :=
      mul_le_mul_of_nonneg_left hB3_le (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right hm2 hE5M0
  have hcard : (Fintype.card (CenteredΩ E) : ℝ) =
      2 * (Fintype.card E.P1.Ω : ℝ) * (Fintype.card E.P3.Ω : ℝ) * (Fintype.card E.P5.Ω : ℝ) := by
    simp only [CenteredΩ, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hcard]
  have hc5 : (0 : ℝ) ≤ 2 * (Fintype.card E.P5.Ω : ℝ) := by positivity
  nlinarith

/-- Exact product expectation bound for an uncentered intercept occurrence's extra charge. -/
lemma intercept_exp_sum_le (E : BitEst R n) {f : (Fin n → Bool) → Bool} {D : ℝ}
    (hE : E.Valid f D) {a : ℝ} (ha : 0 ≤ a) (x : Fin n → Bool) :
    ∑ ω : InterceptΩ E,
        Real.exp ((3 / 5) * WPoly.intExtraCharge a (f x)
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω.1))
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω.2.1))) ≤
      Fintype.card (InterceptΩ E) *
        (1 + (1 / 1024 : ℝ) * (Real.exp (2 * (3 / 5) * a) - 1) +
         3 * (1 / 1024 : ℝ) ^ 2 * (Real.exp (4 * (3 / 5) * a) - 1)) := by
  set y := f x
  set E2 : ℝ := Real.exp (2 * (3 / 5) * a)
  set E4 : ℝ := Real.exp (4 * (3 / 5) * a)
  have h1_le_E2 : 1 ≤ E2 := Real.one_le_exp (by positivity)
  have h1_le_E4 : 1 ≤ E4 := Real.one_le_exp (by positivity)
  have hval : ∀ (v1 v3 : R),
      Real.exp ((3 / 5) * WPoly.intExtraCharge a y v1 v3) =
        if v3 ≠ bit R y then E4 else if v1 ≠ bit R y then E2 else 1 := by
    intro v1 v3
    unfold WPoly.intExtraCharge
    split_ifs <;> (simp [E2, E4]; try ring_nf)
  simp_rw [Fintype.sum_prod_type, hval, Finset.sum_const, card_univ, nsmul_eq_mul]
  set B1 : Finset E.P1.Ω := univ.filter fun ω1 =>
    MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω1) ≠ bit R y
  set B3 : Finset E.P3.Ω := univ.filter fun ω3 =>
    MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y
  have hB1_le : (B1.card : ℝ) ≤ (1 / 1024 : ℝ) * Fintype.card E.P1.Ω := hE.1 x
  have hB3_le : (B3.card : ℝ) ≤ (3 * (1 / 1024 : ℝ) ^ 2) * Fintype.card E.P3.Ω := hE.2.1 x
  have hG3 : ((Fintype.card E.P3.Ω : ℝ) - B3.card) ≤ Fintype.card E.P3.Ω := by
    have : (0 : ℝ) ≤ B3.card := Nat.cast_nonneg _
    linarith
  have hpull :
      ∑ ω1 : E.P1.Ω, ∑ ω3 : E.P3.Ω,
        (Fintype.card E.P5.Ω : ℝ) *
          (if MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y then E4
           else if MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω1) ≠ bit R y then E2
           else 1) =
      (Fintype.card E.P5.Ω : ℝ) *
        ((Fintype.card E.P1.Ω : ℝ) * (Fintype.card E.P3.Ω : ℝ) +
         ((Fintype.card E.P3.Ω : ℝ) - B3.card) * (B1.card : ℝ) * (E2 - 1) +
         (Fintype.card E.P1.Ω : ℝ) * (B3.card : ℝ) * (E4 - 1)) := by
    simp_rw [← Finset.mul_sum]
    congr 1
    have hrow : ∀ ω1 : E.P1.Ω,
        ∑ ω3 : E.P3.Ω,
          (if MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y then E4
           else if MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω1) ≠ bit R y then E2
           else 1) =
        (B3.card : ℝ) * E4 + ((Fintype.card E.P3.Ω : ℝ) - B3.card) *
          (if ω1 ∈ B1 then E2 else 1) := by
      intro ω1
      have hite1 : (if MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω1) ≠ bit R y
          then E2 else 1) = (if ω1 ∈ B1 then E2 else 1) := by
        simp [B1]
      simp_rw [hite1]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcomp : (univ.filter fun ω3 : E.P3.Ω =>
          ¬ MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y).card + B3.card =
          Fintype.card E.P3.Ω := by
        have hcard3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset E.P3.Ω))
          (p := fun ω3 => MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y)
        rw [card_univ, add_comm] at hcard3
        exact hcard3
      have hcompR : ((univ.filter fun ω3 : E.P3.Ω =>
          ¬ MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y).card : ℝ) =
          (Fintype.card E.P3.Ω : ℝ) - B3.card := by
        have hcast : ((univ.filter fun ω3 : E.P3.Ω =>
            ¬ MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω3) ≠ bit R y).card : ℝ) +
            B3.card = Fintype.card E.P3.Ω := by exact_mod_cast hcomp
        linarith
      rw [hcompR]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hfilt1 : (univ.filter fun x : E.P1.Ω => x ∈ B1) = B1 := by ext; simp
    have hcomp1 : (univ.filter fun x : E.P1.Ω => x ∉ B1).card + B1.card =
        Fintype.card E.P1.Ω := by
      have hcard1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset E.P1.Ω))
        (p := fun x => x ∈ B1)
      rw [card_univ, hfilt1, add_comm] at hcard1
      exact hcard1
    have hcomp1R : ((univ.filter fun x : E.P1.Ω => x ∉ B1).card : ℝ) =
        (Fintype.card E.P1.Ω : ℝ) - B1.card := by
      have hcast : ((univ.filter fun x : E.P1.Ω => x ∉ B1).card : ℝ) + B1.card =
          Fintype.card E.P1.Ω := by exact_mod_cast hcomp1
      linarith
    rw [hfilt1, hcomp1R]
    ring
  rw [hpull]
  have ht2 : ((Fintype.card E.P3.Ω : ℝ) - B3.card) * (B1.card : ℝ) * (E2 - 1) ≤
      (Fintype.card E.P3.Ω : ℝ) * ((1 / 1024 : ℝ) * Fintype.card E.P1.Ω) * (E2 - 1) := by
    have hm1 : ((Fintype.card E.P3.Ω : ℝ) - B3.card) * (B1.card : ℝ) ≤
        (Fintype.card E.P3.Ω : ℝ) * ((1 / 1024 : ℝ) * Fintype.card E.P1.Ω) :=
      mul_le_mul hG3 hB1_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right hm1 (by linarith)
  have ht3 : (Fintype.card E.P1.Ω : ℝ) * (B3.card : ℝ) * (E4 - 1) ≤
      (Fintype.card E.P1.Ω : ℝ) * ((3 * (1 / 1024 : ℝ) ^ 2) * Fintype.card E.P3.Ω) * (E4 - 1) := by
    have hm2 : (Fintype.card E.P1.Ω : ℝ) * (B3.card : ℝ) ≤
        (Fintype.card E.P1.Ω : ℝ) * ((3 * (1 / 1024 : ℝ) ^ 2) * Fintype.card E.P3.Ω) :=
      mul_le_mul_of_nonneg_left hB3_le (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right hm2 (by linarith)
  have hcard : (Fintype.card (InterceptΩ E) : ℝ) =
      (Fintype.card E.P1.Ω : ℝ) * (Fintype.card E.P3.Ω : ℝ) * (Fintype.card E.P5.Ω : ℝ) := by
    simp only [InterceptΩ, Fintype.card_prod, Nat.cast_mul]; ring
  rw [hcard]
  have hc5 : (0 : ℝ) ≤ Fintype.card E.P5.Ω := Nat.cast_nonneg _
  nlinarith

end SingleOccurrence

/-! ### Tree-preserving heavy cut (`ChainItem` and `HeavyTree`) -/

/-- Packed item along a unary spine chain above a heavy skeleton node:
either a single large step (`> T / 8` leaves) or a packed small 1-hole segment (`≤ T / 8` leaves). -/
inductive ChainItem (n : ℕ) : Type
  | large (st : SpineStep n)
  | small (seg : Seg n)

/-- Binary heavy-node skeleton preserving descendant ancestry under every unary chain. -/
inductive HeavyTree (n : ℕ) : Type
  | term (chain : List (ChainItem n)) (G : B2Formula n)
  | bin (chain : List (ChainItem n)) (op : Bool → Bool → Bool) (L R : HeavyTree n)

section HeavyCut

variable {n : ℕ}

def itemEval : ChainItem n → (Fin n → Bool) → Bool → Bool
  | .large st, x, z => st.eval x z
  | .small seg, x, z => segEval seg x z

def itemLeaves : ChainItem n → ℕ
  | .large st => st.sideSize
  | .small seg => segLeaves seg

def chainEval : List (ChainItem n) → (Fin n → Bool) → Bool → Bool
  | [], _, z => z
  | it :: rest, x, z => itemEval it x (chainEval rest x z)

def chainLeaves (L : List (ChainItem n)) : ℕ :=
  (L.map itemLeaves).sum

/-- Greedily prepends a spine step `st` onto an already-packed chain with threshold `τ`. -/
noncomputable def consChain (τ : ℝ) (st : SpineStep n) (L : List (ChainItem n)) :
    List (ChainItem n) :=
  if (st.sideSize : ℝ) ≤ τ then
    match L with
    | .small seg :: rest =>
      if ((st.sideSize + segLeaves seg : ℕ) : ℝ) ≤ τ then
        .small (st :: seg) :: rest
      else
        .small [st] :: .small seg :: rest
    | rest => .small [st] :: rest
  else
    .large st :: L

lemma chainEval_consChain (τ : ℝ) (st : SpineStep n) (L : List (ChainItem n))
    (x : Fin n → Bool) (z : Bool) :
    chainEval (consChain τ st L) x z = st.eval x (chainEval L x z) := by
  unfold consChain
  by_cases h1 : (st.sideSize : ℝ) ≤ τ
  · simp only [h1, ↓reduceIte]
    rcases L with _ | ⟨hd, tl⟩
    · simp [chainEval, itemEval, segEval]
    · rcases hd with st2 | seg
      · simp [chainEval, itemEval, segEval]
      · dsimp only
        split_ifs <;> simp [chainEval, itemEval, segEval]
  · simp only [h1, ↓reduceIte]
    rfl

lemma chainLeaves_consChain (τ : ℝ) (st : SpineStep n) (L : List (ChainItem n)) :
    chainLeaves (consChain τ st L) = st.sideSize + chainLeaves L := by
  unfold consChain
  by_cases h1 : (st.sideSize : ℝ) ≤ τ
  · simp only [h1, ↓reduceIte]
    rcases L with _ | ⟨hd, tl⟩
    · simp [chainLeaves, itemLeaves, segLeaves]
    · rcases hd with st2 | seg
      · simp [chainLeaves, itemLeaves, segLeaves]
      · dsimp only
        split_ifs <;> (simp [chainLeaves, itemLeaves, segLeaves]; try omega)
  · simp only [h1, ↓reduceIte]
    simp [chainLeaves, itemLeaves]

def ItemOK (T τ : ℝ) : ChainItem n → Prop
  | .large st => τ < (st.sideSize : ℝ) ∧ (st.sideSize : ℝ) < T
  | .small seg => 0 < segLeaves seg ∧ (segLeaves seg : ℝ) ≤ τ

lemma itemLeaves_pos_of_itemOK {T τ : ℝ} (hτ : 0 < τ) {it : ChainItem n}
    (h : ItemOK T τ it) : 0 < itemLeaves it := by
  cases it with
  | large st =>
    have hgt : (0 : ℝ) < st.sideSize := hτ.trans h.1
    exact_mod_cast hgt
  | small seg => exact h.1

lemma itemOK_consChain {T τ : ℝ} {st : SpineStep n}
    (hst0 : 0 < st.sideSize) (hstT : (st.sideSize : ℝ) < T)
    {L : List (ChainItem n)} (hL : ∀ it ∈ L, ItemOK T τ it) :
    ∀ it ∈ consChain τ st L, ItemOK T τ it := by
  unfold consChain
  by_cases h1 : (st.sideSize : ℝ) ≤ τ
  · simp only [h1, ↓reduceIte]
    rcases L with _ | ⟨hd, tl⟩
    · intro it hit
      simp only [List.mem_singleton] at hit
      subst hit
      exact ⟨by simp [segLeaves]; omega, by simpa [segLeaves] using h1⟩
    · rcases hd with st2 | seg
      · intro it hit
        rcases List.mem_cons.mp hit with rfl | hit'
        · exact ⟨by simp [segLeaves]; omega, by simpa [segLeaves] using h1⟩
        · exact hL it hit'
      · dsimp only
        by_cases h2 : ((st.sideSize + segLeaves seg : ℕ) : ℝ) ≤ τ
        · simp only [h2, ↓reduceIte]
          intro it hit
          rcases List.mem_cons.mp hit with rfl | hit'
          · exact ⟨by simp [segLeaves]; omega, by simpa [segLeaves] using h2⟩
          · exact hL it (List.mem_cons_of_mem _ hit')
        · simp only [h2, ↓reduceIte]
          intro it hit
          rcases List.mem_cons.mp hit with rfl | hit'
          · exact ⟨by simp [segLeaves]; omega, by simpa [segLeaves] using h1⟩
          · exact hL it hit'
  · simp only [h1, ↓reduceIte]
    intro it hit
    rcases List.mem_cons.mp hit with rfl | hit'
    · exact ⟨lt_of_not_ge h1, hstT⟩
    · exact hL it hit'

/-- Every consecutive pair of items on a packed chain has combined leaf count `> τ`. -/
def AdjHeavy (τ : ℝ) : List (ChainItem n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => τ < ((itemLeaves a + itemLeaves b : ℕ) : ℝ) ∧ AdjHeavy τ (b :: rest)

private lemma adjHeavy_tail {τ : ℝ} {b : ChainItem n} {rest : List (ChainItem n)}
    (h : AdjHeavy τ (b :: rest)) : AdjHeavy τ rest := by
  cases rest with
  | nil => trivial
  | cons c tl => exact h.2

lemma adjHeavy_consChain {T τ : ℝ} (hτ : 0 < τ) {st : SpineStep n}
    (hst0 : 0 < st.sideSize) {L : List (ChainItem n)}
    (hL : ∀ it ∈ L, ItemOK T τ it) (hadj : AdjHeavy τ L) :
    AdjHeavy τ (consChain τ st L) := by
  unfold consChain
  have hstR : (0 : ℝ) < st.sideSize := by exact_mod_cast hst0
  by_cases h1 : (st.sideSize : ℝ) ≤ τ
  · simp only [h1, ↓reduceIte]
    rcases L with _ | ⟨hd, tl⟩
    · trivial
    · rcases hd with st2 | seg
      · have hst2 := (hL (.large st2) List.mem_cons_self).1
        refine ⟨?_, hadj⟩
        simp only [itemLeaves, segLeaves, add_zero, Nat.cast_add]
        linarith
      · dsimp only
        by_cases h2 : ((st.sideSize + segLeaves seg : ℕ) : ℝ) ≤ τ
        · simp only [h2, ↓reduceIte]
          rcases tl with _ | ⟨b, tl'⟩
          · trivial
          · rcases hadj with ⟨hseg_b, hadj_tl⟩
            refine ⟨?_, hadj_tl⟩
            simp only [itemLeaves, segLeaves, Nat.cast_add] at hseg_b ⊢
            linarith
        · simp only [h2, ↓reduceIte]
          refine ⟨?_, hadj⟩
          simp only [itemLeaves, segLeaves, add_zero]
          exact lt_of_not_ge h2
  · simp only [h1, ↓reduceIte]
    have hgt : τ < (st.sideSize : ℝ) := lt_of_not_ge h1
    rcases L with _ | ⟨b, tl⟩
    · trivial
    · have hb0 : (0 : ℝ) < itemLeaves b := by
        exact_mod_cast itemLeaves_pos_of_itemOK hτ (hL b List.mem_cons_self)
      refine ⟨?_, hadj⟩
      simp only [itemLeaves, Nat.cast_add]
      linarith

lemma length_le_of_adjHeavy {τ : ℝ} (hτ : 0 < τ) :
    ∀ L : List (ChainItem n), AdjHeavy τ L →
      (L.length : ℝ) ≤ (2 / τ) * (chainLeaves L : ℝ) + 1
  | [], _ => by simp [chainLeaves]
  | [a], _ => by
    simp only [List.length_singleton, Nat.cast_one, chainLeaves, List.map_singleton,
      List.sum_singleton]
    have : 0 ≤ (2 / τ) * (itemLeaves a : ℝ) := by positivity
    linarith
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have ih := length_le_of_adjHeavy hτ rest (adjHeavy_tail hrest)
    have hmul : 2 ≤ (2 / τ) * ((itemLeaves a + itemLeaves b : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
      linarith
    simp only [List.length_cons, chainLeaves, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one] at hmul ih ⊢
    linarith

noncomputable def HeavyTree.prependStep (τ : ℝ) (st : SpineStep n) : HeavyTree n → HeavyTree n
  | .term ch G => .term (consChain τ st ch) G
  | .bin ch op L R => .bin (consChain τ st ch) op L R

def HeavyTree.eval : HeavyTree n → (Fin n → Bool) → Bool
  | .term ch G, x => chainEval ch x (G.eval x)
  | .bin ch op L R, x => chainEval ch x (op (L.eval x) (R.eval x))

def HeavyTree.termCount : HeavyTree n → ℕ
  | .term _ _ => 1
  | .bin _ _ L R => L.termCount + R.termCount

def HeavyTree.termLeaves : HeavyTree n → ℕ
  | .term _ G => G.size
  | .bin _ _ L R => L.termLeaves + R.termLeaves

def HeavyTree.nontermLeaves : HeavyTree n → ℕ
  | .term ch _ => chainLeaves ch
  | .bin ch _ L R => chainLeaves ch + L.nontermLeaves + R.nontermLeaves

def HeavyTree.itemCount : HeavyTree n → ℕ
  | .term ch _ => ch.length
  | .bin ch _ L R => ch.length + L.itemCount + R.itemCount

def HeavyTree.OK (T τ : ℝ) : HeavyTree n → Prop
  | .term ch G =>
    (∀ it ∈ ch, ItemOK T τ it) ∧ AdjHeavy τ ch ∧ T ≤ (G.size : ℝ) ∧ (G.size : ℝ) < 2 * T
  | .bin ch _ L R =>
    (∀ it ∈ ch, ItemOK T τ it) ∧ AdjHeavy τ ch ∧ L.OK T τ ∧ R.OK T τ

lemma HeavyTree.termCount_pos (tr : HeavyTree n) : 1 ≤ tr.termCount := by
  induction tr with
  | term => simp [termCount]
  | bin _ _ L R ihL ihR => simp [termCount]; omega

lemma HeavyTree.termCount_mul_le {T τ : ℝ} (tr : HeavyTree n) (h : tr.OK T τ) :
    (tr.termCount : ℝ) * T ≤ (tr.termLeaves : ℝ) := by
  induction tr with
  | term ch G =>
    simp only [termCount, termLeaves, Nat.cast_one, one_mul]
    exact h.2.2.1
  | bin ch op L R ihL ihR =>
    simp only [termCount, termLeaves, Nat.cast_add]
    have hL := ihL h.2.2.1
    have hR := ihR h.2.2.2
    linarith

lemma HeavyTree.itemCount_le {T : ℝ} (hT : 0 < T) (tr : HeavyTree n)
    (h : tr.OK T (T / 8)) :
    (tr.itemCount : ℝ) ≤
      (16 / T) * (tr.nontermLeaves : ℝ) + (2 * (tr.termCount : ℝ) - 1) := by
  have hτ : 0 < T / 8 := by linarith
  have h2τ : 2 / (T / 8) = 16 / T := by ring
  induction tr with
  | term ch G =>
    have hlen := length_le_of_adjHeavy hτ ch h.2.1
    rw [h2τ] at hlen
    simp only [itemCount, nontermLeaves, termCount, Nat.cast_one]
    linarith
  | bin ch op L R ihL ihR =>
    have hlen := length_le_of_adjHeavy hτ ch h.2.1
    rw [h2τ] at hlen
    have hL := ihL h.2.2.1
    have hR := ihR h.2.2.2
    simp only [itemCount, nontermLeaves, termCount, Nat.cast_add]
    linarith

/-- Builds the tree-preserving heavy skeleton of a non-degenerate `B₂`-formula `F` with
`1 ≤ T ≤ F.size`. -/
noncomputable def buildHeavyTree (T : ℝ) (hT : 1 ≤ T) :
    (F : B2Formula n) → F.NonDegen → T ≤ (F.size : ℝ) → HeavyTree n
  | .lit i pos, _, _ => .term [] (.lit i pos)
  | .const b, _, _ => .term [] (.const b)
  | .gate op G H, hnd, _hF =>
    if ((B2Formula.gate op G H).size : ℝ) < 2 * T then
      .term [] (.gate op G H)
    else if hG : T ≤ (G.size : ℝ) then
      if hH : T ≤ (H.size : ℝ) then
        .bin [] op (buildHeavyTree T hT G hnd.2.1 hG) (buildHeavyTree T hT H hnd.2.2 hH)
      else
        (buildHeavyTree T hT G hnd.2.1 hG).prependStep (T / 8)
          (toSpineStep (fun s z => op z s) H)
    else if hH : T ≤ (H.size : ℝ) then
      (buildHeavyTree T hT H hnd.2.2 hH).prependStep (T / 8) (toSpineStep op G)
    else
      .term [] (.gate op G H)

lemma buildHeavyTree_spec (T : ℝ) (hT : 1 ≤ T) (F : B2Formula n)
    (hnd : F.NonDegen) (hF : T ≤ (F.size : ℝ)) :
    let tr := buildHeavyTree T hT F hnd hF
    (∀ x, tr.eval x = F.eval x) ∧
    tr.termLeaves + tr.nontermLeaves = F.size ∧
    tr.OK T (T / 8) := by
  have hτ : 0 < T / 8 := by linarith
  have hprep : ∀ (st : SpineStep n) (tr : HeavyTree n),
      0 < st.sideSize → (st.sideSize : ℝ) < T → tr.OK T (T / 8) →
      (∀ x, (tr.prependStep (T / 8) st).eval x = st.eval x (tr.eval x)) ∧
      (tr.prependStep (T / 8) st).termLeaves + (tr.prependStep (T / 8) st).nontermLeaves =
        st.sideSize + (tr.termLeaves + tr.nontermLeaves) ∧
      (tr.prependStep (T / 8) st).OK T (T / 8) := by
    intro st tr hst0 hstT hok
    cases tr with
    | term ch G =>
      refine ⟨fun x => chainEval_consChain (T / 8) st ch x (G.eval x), ?_, ?_⟩
      · simp only [HeavyTree.prependStep, HeavyTree.termLeaves, HeavyTree.nontermLeaves,
          chainLeaves_consChain]
        omega
      · exact ⟨itemOK_consChain hst0 hstT hok.1, adjHeavy_consChain hτ hst0 hok.1 hok.2.1,
          hok.2.2.1, hok.2.2.2⟩
    | bin ch op L R =>
      refine ⟨fun x => chainEval_consChain (T / 8) st ch x (op (L.eval x) (R.eval x)), ?_, ?_⟩
      · simp only [HeavyTree.prependStep, HeavyTree.termLeaves, HeavyTree.nontermLeaves,
          chainLeaves_consChain]
        omega
      · exact ⟨itemOK_consChain hst0 hstT hok.1, adjHeavy_consChain hτ hst0 hok.1 hok.2.1,
          hok.2.2.1, hok.2.2.2⟩
  induction F with
  | lit i pos =>
    refine ⟨fun _ => rfl, by simp [buildHeavyTree, HeavyTree.termLeaves, HeavyTree.nontermLeaves,
      chainLeaves], ?_⟩
    exact ⟨by simp, trivial, hF, by simp [B2Formula.size]; linarith⟩
  | const b =>
    refine ⟨fun _ => rfl, by simp [buildHeavyTree, HeavyTree.termLeaves, HeavyTree.nontermLeaves,
      chainLeaves], ?_⟩
    exact ⟨by simp, trivial, hF, by simp [B2Formula.size]; linarith⟩
  | gate op G H ihG ihH =>
    dsimp only [buildHeavyTree]
    by_cases hlt : ((B2Formula.gate op G H).size : ℝ) < 2 * T
    · simp only [hlt, ↓reduceIte]
      refine ⟨fun _ => rfl, by simp [HeavyTree.termLeaves, HeavyTree.nontermLeaves, chainLeaves],
        by simp, trivial, hF, hlt⟩
    · simp only [hlt, ↓reduceIte]
      by_cases hG : T ≤ (G.size : ℝ)
      · simp only [hG, ↓reduceDIte]
        obtain ⟨hevG, hszG, hokG⟩ := ihG hnd.2.1 hG
        by_cases hH : T ≤ (H.size : ℝ)
        · simp only [hH, ↓reduceDIte]
          obtain ⟨hevH, hszH, hokH⟩ := ihH hnd.2.2 hH
          refine ⟨fun x => ?_, ?_, by simp, trivial, hokG, hokH⟩
          · simp [HeavyTree.eval, chainEval, B2Formula.eval, hevG x, hevH x]
          · simp only [HeavyTree.termLeaves, HeavyTree.nontermLeaves, chainLeaves, List.map_nil,
              List.sum_nil, B2Formula.size]
            omega
        · simp only [hH, ↓reduceDIte]
          have hst0 : 0 < (toSpineStep (fun s z => op z s) H).sideSize := by
            simp [sideSize_toSpineStep]; exact H.size_pos
          have hstT : ((toSpineStep (fun s z => op z s) H).sideSize : ℝ) < T := by
            simp [sideSize_toSpineStep]; exact lt_of_not_ge hH
          obtain ⟨hevp, hszp, hokp⟩ := hprep (toSpineStep (fun s z => op z s) H) _ hst0 hstT hokG
          refine ⟨fun x => ?_, ?_, hokp⟩
          · rw [hevp x, hevG x]
            simpa [B2Formula.eval] using
              eval_toSpineStep (fun s z => op z s) (isNonDegenGate_flip hnd.1) H x (G.eval x)
          · simp only [sideSize_toSpineStep] at hszp
            simp only [B2Formula.size]
            omega
      · simp only [hG, ↓reduceDIte]
        by_cases hH : T ≤ (H.size : ℝ)
        · simp only [hH, ↓reduceDIte]
          obtain ⟨hevH, hszH, hokH⟩ := ihH hnd.2.2 hH
          have hst0 : 0 < (toSpineStep op G).sideSize := by
            simp [sideSize_toSpineStep]; exact G.size_pos
          have hstT : ((toSpineStep op G).sideSize : ℝ) < T := by
            simp [sideSize_toSpineStep]; exact lt_of_not_ge hG
          obtain ⟨hevp, hszp, hokp⟩ := hprep (toSpineStep op G) _ hst0 hstT hokH
          refine ⟨fun x => ?_, ?_, hokp⟩
          · rw [hevp x, hevH x]
            simpa [B2Formula.eval] using eval_toSpineStep op hnd.1 G x (H.eval x)
          · simp only [sideSize_toSpineStep] at hszp
            simp only [B2Formula.size]
            omega
        · exfalso
          have hsz : ((B2Formula.gate op G H).size : ℝ) = (G.size : ℝ) + (H.size : ℝ) := by
            simp [B2Formula.size]
          linarith

end HeavyCut

/-! ### Recursive `WPoly` bundle over `HeavyTree` and fixed-error `2 · s^(14/15)` theorem -/

section FixedError1415

variable {R : Type} [CommRing R] {n : ℕ}

/-- Compiled random `WPoly` package for a subtree of `HeavyTree` at cut scale `T`. -/
structure SubtreePkg (R : Type) [CommRing R] (n : ℕ) (T : ℝ)
    (target : (Fin n → Bool) → Bool) where
  Ω : Type
  [ft : Fintype Ω]
  [ne : Nonempty Ω]
  wpoly : Ω → WPoly n R
  goodP5 : (Fin n → Bool) → Ω → Prop
  charge : (Fin n → Bool) → Ω → ℝ
  occCount : ℕ
  mgfBudget : ℝ
  deg_ok : ∀ ω, WPoly.DegBounded (2 * T ^ (14 / 15 : ℝ)) (wpoly ω)
  charge_floor : ∀ x ω, (18 / 125 : ℝ) ≤ charge x ω
  eval_dom : ∀ x ω, goodP5 x ω →
    MvPolynomial.eval (fun i => bit R (x i)) (WPoly.evalSum (wpoly ω)) = bit R (target x) ∧
    WPoly.DominatedBy x (charge x ω) (wpoly ω)
  badP5_le : ∀ x, ((univ.filter fun ω => ¬ goodP5 x ω).card : ℝ) ≤
    (occCount : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3) * Fintype.card Ω
  mgf_le : ∀ x, ∑ ω : Ω, Real.exp ((3 / 5) * charge x ω) ≤
    Fintype.card Ω * Real.exp ((3 / 5) * mgfBudget)

attribute [instance] SubtreePkg.ft SubtreePkg.ne

/-- Builds a `BitEst` for `sub : B2Formula n ⊕ Bool` of leaf budget `w < s` from the inductive
hypothesis on strict subformulas. -/
private noncomputable def mkSubEst {s : ℕ}
    (ih : ∀ (G : B2Formula n), G.size < s →
      ∃ P : ProbPoly R n, P.Computes G.eval (1 / 1024) ∧
        (P.degree : ℝ) ≤ 2 * (G.size : ℝ) ^ (14 / 15 : ℝ))
    (sub : B2Formula n ⊕ Bool) (w : ℕ)
    (hw : ∀ G, sub = .inl G → G.size ≤ w) (hws : w < s) :
    { E : BitEst R n // E.Valid (evalS sub) (2 * (w : ℝ) ^ (14 / 15 : ℝ)) } := by
  rcases sub with G | b
  · have hGw : G.size ≤ w := hw G rfl
    have hGs : G.size < s := lt_of_le_of_lt hGw hws
    let P := Classical.choose (ih G hGs)
    have hP := Classical.choose_spec (ih G hGs)
    have hd : (P.degree : ℝ) ≤ 2 * (w : ℝ) ^ (14 / 15 : ℝ) := by
      refine hP.2.trans ?_
      have hle : (G.size : ℝ) ≤ w := by exact_mod_cast hGw
      gcongr
    exact BitEst.ofBase P G.eval hP.1 hd
  · exact BitEst.ofConst b (by positivity)

/-- Compiles a terminal node `G` (`T ≤ G.size < 2T < s`) into a `SubtreePkg`. -/
private noncomputable def compileTerminal {s : ℕ} {T : ℝ} (hT : 0 < T)
    (ih : ∀ (G : B2Formula n), G.size < s →
      ∃ P : ProbPoly R n, P.Computes G.eval (1 / 1024) ∧
        (P.degree : ℝ) ≤ 2 * (G.size : ℝ) ^ (14 / 15 : ℝ))
    (G : B2Formula n) (hlo : T ≤ (G.size : ℝ)) (hhi : (G.size : ℝ) < 2 * T) (hGs : G.size < s) :
    SubtreePkg R n T G.eval := by
  let Esub := mkSubEst ih (.inl G) G.size (fun _ h => by injection h with h'; subst h'; exact le_rfl) hGs
  let E := Esub.1
  have hE : E.Valid G.eval (2 * (G.size : ℝ) ^ (14 / 15 : ℝ)) := Esub.2
  set xNorm : ℝ := (G.size : ℝ) / T
  set a : ℝ := xNorm ^ (14 / 15 : ℝ)
  have hx1 : 1 ≤ xNorm := (one_le_div hT).mpr hlo
  have hx2 : xNorm ≤ 2 := (div_le_iff₀ hT).mpr hhi.le
  have ha1 : 1 ≤ a := Real.one_le_rpow hx1 (by norm_num)
  have hba : (18 / 125 : ℝ) ≤ a := by linarith
  have hscale_a : (2 * T ^ (14 / 15 : ℝ)) * a = 2 * (G.size : ℝ) ^ (14 / 15 : ℝ) := by
    dsimp [a, xNorm]
    rw [Real.div_rpow (Nat.cast_nonneg _) hT.le]
    have hTp : 0 < T ^ (14 / 15 : ℝ) := Real.rpow_pos_of_pos hT _
    field_simp
  refine
    { Ω := CenteredΩ E
      wpoly := fun ω =>
        WPoly.centeredLeaf a ω.1 (E.P1.poly ω.2.1) (E.P3.poly ω.2.2.1) (E.P5.poly ω.2.2.2)
      goodP5 := fun x ω =>
        MvPolynomial.eval (fun i => bit R (x i)) (E.P5.poly ω.2.2.2) = bit R (G.eval x)
      charge := fun x ω =>
        WPoly.nonIntCharge a (18 / 125) (G.eval x) ω.1
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω.2.1))
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω.2.2.1))
      occCount := 1
      mgfBudget := (639 / 1000) * xNorm
      deg_ok := fun ω => by
        apply WPoly.degBounded_centeredLeaf
        · rw [hscale_a]
          exact le_trans (by exact_mod_cast E.P1.totalDegree_le_degree ω.2.1) hE.2.2.2.1
        · rw [show (2 * T ^ (14 / 15 : ℝ)) * (3 * a) = 3 * ((2 * T ^ (14 / 15 : ℝ)) * a) by ring,
            hscale_a]
          exact le_trans (by exact_mod_cast E.P3.totalDegree_le_degree ω.2.2.1) hE.2.2.2.2.1
        · rw [show (2 * T ^ (14 / 15 : ℝ)) * (5 * a) = 5 * ((2 * T ^ (14 / 15 : ℝ)) * a) by ring,
            hscale_a]
          exact le_trans (by exact_mod_cast E.P5.totalDegree_le_degree ω.2.2.2) hE.2.2.2.2.2
      charge_floor := fun x ω =>
        WPoly.floor_le_nonIntCharge (by norm_num) hba (G.eval x) ω.1 _ _
      eval_dom := fun x ω hg => by
        refine ⟨?_, WPoly.dominatedBy_centeredLeaf (by norm_num) hba (G.eval x) ω.1 hg⟩
        rw [WPoly.evalSum_centeredLeaf]
        exact hg
      badP5_le := fun x => by
        simpa using centered_badP5_le E hE x
      mgf_le := fun x => by
        refine (centered_exp_sum_le E hE (by norm_num) hba x).trans ?_
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have htm := terminal_mgf_le hx1 hx2
        dsimp only at htm
        rw [show (3 / 5 : ℝ) * ((639 / 1000) * xNorm) = (3 / 5) * (639 / 1000) * xNorm by ring]
        exact htm }

/-- Prepends a large step `st` (`T / 8 < st.sideSize < T < s`) onto a `SubtreePkg`. -/
private noncomputable def compileLargeStep {s : ℕ} {T : ℝ} (hT : 0 < T)
    (ih : ∀ (G : B2Formula n), G.size < s →
      ∃ P : ProbPoly R n, P.Computes G.eval (1 / 1024) ∧
        (P.degree : ℝ) ≤ 2 * (G.size : ℝ) ^ (14 / 15 : ℝ))
    (st : SpineStep n) (hstT : (st.sideSize : ℝ) < T) (hsts : st.sideSize < s)
    {uTarget : (Fin n → Bool) → Bool} (U : SubtreePkg R n T uTarget) :
    SubtreePkg R n T (fun x => st.eval x (uTarget x)) := by
  let Esub := mkSubEst ih (.inl st.side) st.sideSize
    (fun _ h => by injection h with h'; subst h'; exact le_rfl) hsts
  let E := Esub.1
  have hE : E.Valid st.side.eval (2 * (st.sideSize : ℝ) ^ (14 / 15 : ℝ)) := Esub.2
  set xNorm : ℝ := (st.sideSize : ℝ) / T
  set a : ℝ := xNorm ^ (14 / 15 : ℝ)
  have hx0 : 0 ≤ xNorm := div_nonneg (Nat.cast_nonneg _) hT.le
  have hx1 : xNorm ≤ 1 := (div_le_one hT).mpr hstT.le
  have ha0 : 0 ≤ a := Real.rpow_nonneg hx0 _
  have hscale_a : (2 * T ^ (14 / 15 : ℝ)) * a = 2 * (st.sideSize : ℝ) ^ (14 / 15 : ℝ) := by
    dsimp [a, xNorm]
    rw [Real.div_rpow (Nat.cast_nonneg _) hT.le]
    have hTp : 0 < T ^ (14 / 15 : ℝ) := Real.rpow_pos_of_pos hT _
    field_simp
  refine
    { Ω := CenteredΩ E × U.Ω
      wpoly := fun ω =>
        WPoly.gateW st.gateOp
          (WPoly.centeredLeaf a ω.1.1 (E.P1.poly ω.1.2.1) (E.P3.poly ω.1.2.2.1)
            (E.P5.poly ω.1.2.2.2))
          (U.wpoly ω.2)
      goodP5 := fun x ω =>
        (MvPolynomial.eval (fun i => bit R (x i)) (E.P5.poly ω.1.2.2.2) = bit R (st.side.eval x)) ∧
        U.goodP5 x ω.2
      charge := fun x ω =>
        WPoly.nonIntCharge a 0 (st.side.eval x) ω.1.1
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω.1.2.1))
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω.1.2.2.1)) +
        U.charge x ω.2
      occCount := 1 + U.occCount
      mgfBudget := ((3 / 5) * xNorm + 2 * (13 / 10000)) + U.mgfBudget
      deg_ok := fun ω => by
        apply WPoly.degBounded_gateW
        · apply WPoly.degBounded_centeredLeaf
          · rw [hscale_a]
            exact le_trans (by exact_mod_cast E.P1.totalDegree_le_degree ω.1.2.1) hE.2.2.2.1
          · rw [show (2 * T ^ (14 / 15 : ℝ)) * (3 * a) = 3 * ((2 * T ^ (14 / 15 : ℝ)) * a) by ring,
              hscale_a]
            exact le_trans (by exact_mod_cast E.P3.totalDegree_le_degree ω.1.2.2.1) hE.2.2.2.2.1
          · rw [show (2 * T ^ (14 / 15 : ℝ)) * (5 * a) = 5 * ((2 * T ^ (14 / 15 : ℝ)) * a) by ring,
              hscale_a]
            exact le_trans (by exact_mod_cast E.P5.totalDegree_le_degree ω.1.2.2.2) hE.2.2.2.2.2
        · exact U.deg_ok ω.2
      charge_floor := fun x ω => by
        have h1 := WPoly.floor_le_nonIntCharge (R := R) le_rfl ha0 (st.side.eval x) ω.1.1
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω.1.2.1))
          (MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω.1.2.2.1))
        have h2 := U.charge_floor x ω.2
        linarith
      eval_dom := fun x ω ⟨hgS, hgU⟩ => by
        obtain ⟨hevU, hdomU⟩ := U.eval_dom x ω.2 hgU
        refine ⟨?_, ?_⟩
        · rw [WPoly.evalSum_gateW, B2Formula.map_gatePoly, WPoly.evalSum_centeredLeaf, hgS, hevU,
            B2Formula.gatePoly_bit, SpineStep.eval]
        · apply WPoly.dominatedBy_gateW _
            (WPoly.floor_le_nonIntCharge le_rfl ha0 _ _ _ _)
            (le_trans (by norm_num) (U.charge_floor x ω.2))
            (WPoly.dominatedBy_centeredLeaf le_rfl ha0 _ _ hgS)
            hdomU
      badP5_le := fun x => by
        have h := card_bad_prod
          (fun ω1 : CenteredΩ E =>
            MvPolynomial.eval (fun i => bit R (x i)) (E.P5.poly ω1.2.2.2) = bit R (st.side.eval x))
          (fun ω2 : U.Ω => U.goodP5 x ω2)
          (centered_badP5_le E hE x) (U.badP5_le x)
        have heq : (10 * (1 / 1024 : ℝ) ^ 3 + (U.occCount : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3)) *
            Fintype.card (CenteredΩ E × U.Ω) =
            ((1 + U.occCount : ℕ) : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3) *
              Fintype.card (CenteredΩ E × U.Ω) := by push_cast; ring
        rw [heq] at h
        simpa [Finset.filter_congr_decidable] using h
      mgf_le := fun x => by
        have hS : ∑ ω1 : CenteredΩ E,
            Real.exp ((3 / 5) * WPoly.nonIntCharge a 0 (st.side.eval x) ω1.1
              (MvPolynomial.eval (fun i => bit R (x i)) (E.P1.poly ω1.2.1))
              (MvPolynomial.eval (fun i => bit R (x i)) (E.P3.poly ω1.2.2.1))) ≤
            Fintype.card (CenteredΩ E) *
              Real.exp ((3 / 5) * ((3 / 5) * xNorm + 2 * (13 / 10000))) := by
          refine (centered_exp_sum_le E hE le_rfl ha0 x).trans ?_
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          simp only [mul_zero, Real.exp_zero]
          have hnt := nonterm_mgf_le hx0 hx1
          dsimp only at hnt
          exact hnt.trans (Real.exp_le_exp.mpr (by linarith))
        exact sum_exp_add_prod _ _ (3 / 5) _ _ hS (U.mgf_le x) }

/-- Prepends a small 1-hole segment `seg` (`segLeaves seg ≤ T / 8 < s`) onto a `SubtreePkg`,
covering its base intercept cost `a_b ≤ (1/8)^(14/15) ≤ 0.144` via the descendant floor. -/
private noncomputable def compileSmallSeg {s : ℕ} {T : ℝ} (hT : 0 < T)
    (ih : ∀ (G : B2Formula n), G.size < s →
      ∃ P : ProbPoly R n, P.Computes G.eval (1 / 1024) ∧
        (P.degree : ℝ) ≤ 2 * (G.size : ℝ) ^ (14 / 15 : ℝ))
    (seg : Seg n) (hseg : (segLeaves seg : ℝ) ≤ T / 8) (hsegs : segLeaves seg < s)
    {uTarget : (Fin n → Bool) → Bool} (U : SubtreePkg R n T uTarget) :
    SubtreePkg R n T (fun x => segEval seg x (uTarget x)) := by
  set w := segLeaves seg
  set wD := ((segAndList seg).map B2Formula.size).sum
  set wP := ((segXorList seg).map B2Formula.size).sum
  have hwDP : wD + wP = w := segAndLeaves_add_segXorLeaves seg
  let EintSub := mkSubEst ih (segBuild seg false) w (size_segBuild seg false) hsegs
  let EDSub := mkSubEst ih (segDelta seg) wD (size_foldAnd (segAndList seg)) (by omega)
  let EPSub := mkSubEst ih (segPhi seg) wP
    (size_foldXor (segXorConst seg) (segXorList seg)) (by omega)
  let Eint := EintSub.1
  let ED := EDSub.1
  let EP := EPSub.1
  have hEint := EintSub.2
  have hED := EDSub.2
  have hEP := EPSub.2
  set xw : ℝ := (w : ℝ) / T
  set xD : ℝ := (wD : ℝ) / T
  set xP : ℝ := (wP : ℝ) / T
  have hxw_eq : xw = xD + xP := by
    dsimp [xw, xD, xP]
    rw [← hwDP, Nat.cast_add, add_div]
  have hxD0 : 0 ≤ xD := div_nonneg (Nat.cast_nonneg _) hT.le
  have hxP0 : 0 ≤ xP := div_nonneg (Nat.cast_nonneg _) hT.le
  have hxw_le : xw ≤ 1 / 8 := by
    dsimp [xw]
    rw [div_le_iff₀ hT]
    linarith
  have hxD1 : xD ≤ 1 := by linarith
  have hxP1 : xP ≤ 1 := by linarith
  set aw : ℝ := xw ^ (14 / 15 : ℝ)
  set aD : ℝ := xD ^ (14 / 15 : ℝ)
  set aP : ℝ := xP ^ (14 / 15 : ℝ)
  have haw0 : 0 ≤ aw := Real.rpow_nonneg (by linarith) _
  have haD0 : 0 ≤ aD := Real.rpow_nonneg hxD0 _
  have haP0 : 0 ≤ aP := Real.rpow_nonneg hxP0 _
  have haw_le_b0 : aw ≤ 18 / 125 := by
    calc aw ≤ (1 / 8 : ℝ) ^ (14 / 15 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hxw_le (by norm_num)
      _ ≤ 18 / 125 := one_eighth_rpow_14_15_le
  have haw_subadd : aw ≤ aD + aP := by
    dsimp [aw, aD, aP]
    rw [hxw_eq]
    exact rpow_14_15_subadd hxD0 hxP0
  have hscale : ∀ (m : ℕ),
      (2 * T ^ (14 / 15 : ℝ)) * (((m : ℝ) / T) ^ (14 / 15 : ℝ)) =
        2 * (m : ℝ) ^ (14 / 15 : ℝ) := by
    intro m
    rw [Real.div_rpow (Nat.cast_nonneg _) hT.le]
    have hTp : 0 < T ^ (14 / 15 : ℝ) := Real.rpow_pos_of_pos hT _
    field_simp
  refine
    { Ω := (InterceptΩ Eint × (CenteredΩ ED × CenteredΩ EP)) × U.Ω
      wpoly := fun ω =>
        WPoly.smallSegW
          (WPoly.interceptLeaf aw (Eint.P1.poly ω.1.1.1) (Eint.P3.poly ω.1.1.2.1)
            (Eint.P5.poly ω.1.1.2.2))
          (WPoly.centeredLeaf aD ω.1.2.1.1 (ED.P1.poly ω.1.2.1.2.1) (ED.P3.poly ω.1.2.1.2.2.1)
            (ED.P5.poly ω.1.2.1.2.2.2))
          (WPoly.centeredLeaf aP ω.1.2.2.1 (EP.P1.poly ω.1.2.2.2.1) (EP.P3.poly ω.1.2.2.2.2.1)
            (EP.P5.poly ω.1.2.2.2.2.2))
          (U.wpoly ω.2)
      goodP5 := fun x ω =>
        ((MvPolynomial.eval (fun i => bit R (x i)) (Eint.P5.poly ω.1.1.2.2) =
            bit R (evalS (segBuild seg false) x)) ∧
         ((MvPolynomial.eval (fun i => bit R (x i)) (ED.P5.poly ω.1.2.1.2.2.2) =
            bit R (evalS (segDelta seg) x)) ∧
          (MvPolynomial.eval (fun i => bit R (x i)) (EP.P5.poly ω.1.2.2.2.2.2) =
            bit R (evalS (segPhi seg) x)))) ∧
        U.goodP5 x ω.2
      charge := fun x ω =>
        (WPoly.intExtraCharge aw (evalS (segBuild seg false) x)
          (MvPolynomial.eval (fun i => bit R (x i)) (Eint.P1.poly ω.1.1.1))
          (MvPolynomial.eval (fun i => bit R (x i)) (Eint.P3.poly ω.1.1.2.1)) +
         (WPoly.nonIntCharge aD 0 (evalS (segDelta seg) x) ω.1.2.1.1
            (MvPolynomial.eval (fun i => bit R (x i)) (ED.P1.poly ω.1.2.1.2.1))
            (MvPolynomial.eval (fun i => bit R (x i)) (ED.P3.poly ω.1.2.1.2.2.1)) +
          WPoly.nonIntCharge aP 0 (evalS (segPhi seg) x) ω.1.2.2.1
            (MvPolynomial.eval (fun i => bit R (x i)) (EP.P1.poly ω.1.2.2.2.1))
            (MvPolynomial.eval (fun i => bit R (x i)) (EP.P3.poly ω.1.2.2.2.2.1)))) +
        U.charge x ω.2
      occCount := 3 + U.occCount
      mgfBudget := ((3 / 5) * xw + 2 * (13 / 10000)) + U.mgfBudget
      deg_ok := fun ω => by
        apply WPoly.degBounded_smallSegW
        · apply WPoly.degBounded_interceptLeaf
          · rw [show aw = ((w : ℝ) / T) ^ (14 / 15 : ℝ) from rfl, hscale w]
            exact le_trans (by exact_mod_cast Eint.P1.totalDegree_le_degree _) hEint.2.2.2.1
          · rw [show (2 * T ^ (14 / 15 : ℝ)) * (3 * aw) =
                3 * ((2 * T ^ (14 / 15 : ℝ)) * (((w : ℝ) / T) ^ (14 / 15 : ℝ))) by ring,
              hscale w]
            exact le_trans (by exact_mod_cast Eint.P3.totalDegree_le_degree _) hEint.2.2.2.2.1
          · rw [show (2 * T ^ (14 / 15 : ℝ)) * (5 * aw) =
                5 * ((2 * T ^ (14 / 15 : ℝ)) * (((w : ℝ) / T) ^ (14 / 15 : ℝ))) by ring,
              hscale w]
            exact le_trans (by exact_mod_cast Eint.P5.totalDegree_le_degree _) hEint.2.2.2.2.2
        · apply WPoly.degBounded_centeredLeaf
          · rw [show aD = ((wD : ℝ) / T) ^ (14 / 15 : ℝ) from rfl, hscale wD]
            exact le_trans (by exact_mod_cast ED.P1.totalDegree_le_degree _) hED.2.2.2.1
          · rw [show (2 * T ^ (14 / 15 : ℝ)) * (3 * aD) =
                3 * ((2 * T ^ (14 / 15 : ℝ)) * (((wD : ℝ) / T) ^ (14 / 15 : ℝ))) by ring,
              hscale wD]
            exact le_trans (by exact_mod_cast ED.P3.totalDegree_le_degree _) hED.2.2.2.2.1
          · rw [show (2 * T ^ (14 / 15 : ℝ)) * (5 * aD) =
                5 * ((2 * T ^ (14 / 15 : ℝ)) * (((wD : ℝ) / T) ^ (14 / 15 : ℝ))) by ring,
              hscale wD]
            exact le_trans (by exact_mod_cast ED.P5.totalDegree_le_degree _) hED.2.2.2.2.2
        · apply WPoly.degBounded_centeredLeaf
          · rw [show aP = ((wP : ℝ) / T) ^ (14 / 15 : ℝ) from rfl, hscale wP]
            exact le_trans (by exact_mod_cast EP.P1.totalDegree_le_degree _) hEP.2.2.2.1
          · rw [show (2 * T ^ (14 / 15 : ℝ)) * (3 * aP) =
                3 * ((2 * T ^ (14 / 15 : ℝ)) * (((wP : ℝ) / T) ^ (14 / 15 : ℝ))) by ring,
              hscale wP]
            exact le_trans (by exact_mod_cast EP.P3.totalDegree_le_degree _) hEP.2.2.2.2.1
          · rw [show (2 * T ^ (14 / 15 : ℝ)) * (5 * aP) =
                5 * ((2 * T ^ (14 / 15 : ℝ)) * (((wP : ℝ) / T) ^ (14 / 15 : ℝ))) by ring,
              hscale wP]
            exact le_trans (by exact_mod_cast EP.P5.totalDegree_le_degree _) hEP.2.2.2.2.2
        · exact U.deg_ok ω.2
      charge_floor := fun x ω => by
        have h0 := WPoly.intExtraCharge_nonneg (R := R) haw0 (evalS (segBuild seg false) x)
          (MvPolynomial.eval (fun i => bit R (x i)) (Eint.P1.poly ω.1.1.1))
          (MvPolynomial.eval (fun i => bit R (x i)) (Eint.P3.poly ω.1.1.2.1))
        have h1 := WPoly.floor_le_nonIntCharge (R := R) le_rfl haD0 (evalS (segDelta seg) x)
          ω.1.2.1.1
          (MvPolynomial.eval (fun i => bit R (x i)) (ED.P1.poly ω.1.2.1.2.1))
          (MvPolynomial.eval (fun i => bit R (x i)) (ED.P3.poly ω.1.2.1.2.2.1))
        have h2 := WPoly.floor_le_nonIntCharge (R := R) le_rfl haP0 (evalS (segPhi seg) x)
          ω.1.2.2.1
          (MvPolynomial.eval (fun i => bit R (x i)) (EP.P1.poly ω.1.2.2.2.1))
          (MvPolynomial.eval (fun i => bit R (x i)) (EP.P3.poly ω.1.2.2.2.2.1))
        have h3 := U.charge_floor x ω.2
        linarith
      eval_dom := fun x ω ⟨⟨hgI, hgD, hgP⟩, hgU⟩ => by
        obtain ⟨hevU, hdomU⟩ := U.eval_dom x ω.2 hgU
        refine ⟨?_, ?_⟩
        · apply WPoly.eval_evalSum_smallSegW seg x (uTarget x)
          · rw [WPoly.evalSum_interceptLeaf]; exact hgI
          · rw [WPoly.evalSum_centeredLeaf]; exact hgD
          · rw [WPoly.evalSum_centeredLeaf]; exact hgP
          · exact hevU
        · have hdomI := WPoly.dominatedBy_interceptLeaf haw0 (evalS (segBuild seg false) x)
            (p1 := Eint.P1.poly ω.1.1.1) (p3 := Eint.P3.poly ω.1.1.2.1) hgI
          have hdomD := WPoly.dominatedBy_centeredLeaf le_rfl haD0 (evalS (segDelta seg) x)
            ω.1.2.1.1 (p1 := ED.P1.poly ω.1.2.1.2.1) (p3 := ED.P3.poly ω.1.2.1.2.2.1) hgD
          have hdomP := WPoly.dominatedBy_centeredLeaf le_rfl haP0 (evalS (segPhi seg) x)
            ω.1.2.2.1 (p1 := EP.P1.poly ω.1.2.2.2.1) (p3 := EP.P3.poly ω.1.2.2.2.2.1) hgP
          have hdom := WPoly.dominatedBy_smallSegW
            (WPoly.intExtraCharge_nonneg (R := R) haw0 (evalS (segBuild seg false) x)
              (MvPolynomial.eval (fun i => bit R (x i)) (Eint.P1.poly ω.1.1.1))
              (MvPolynomial.eval (fun i => bit R (x i)) (Eint.P3.poly ω.1.1.2.1)))
            (WPoly.floor_le_nonIntCharge (R := R) le_rfl haD0 (evalS (segDelta seg) x) ω.1.2.1.1
              (MvPolynomial.eval (fun i => bit R (x i)) (ED.P1.poly ω.1.2.1.2.1))
              (MvPolynomial.eval (fun i => bit R (x i)) (ED.P3.poly ω.1.2.1.2.2.1)))
            (WPoly.floor_le_nonIntCharge (R := R) le_rfl haP0 (evalS (segPhi seg) x) ω.1.2.2.1
              (MvPolynomial.eval (fun i => bit R (x i)) (EP.P1.poly ω.1.2.2.2.1))
              (MvPolynomial.eval (fun i => bit R (x i)) (EP.P3.poly ω.1.2.2.2.2.1)))
            (haw_le_b0.trans (U.charge_floor x ω.2))
            hdomI hdomD hdomP hdomU
          exact hdom.mono (by linarith)
      badP5_le := fun x => by
        have hDP := card_bad_prod
          (fun ωD : CenteredΩ ED =>
            MvPolynomial.eval (fun i => bit R (x i)) (ED.P5.poly ωD.2.2.2) =
              bit R (evalS (segDelta seg) x))
          (fun ωP : CenteredΩ EP =>
            MvPolynomial.eval (fun i => bit R (x i)) (EP.P5.poly ωP.2.2.2) =
              bit R (evalS (segPhi seg) x))
          (e1 := 10 * (1 / 1024 : ℝ) ^ 3) (e2 := 10 * (1 / 1024 : ℝ) ^ 3)
          (centered_badP5_le ED hED x) (centered_badP5_le EP hEP x)
        have hIDP := card_bad_prod
          (fun ωI : InterceptΩ Eint =>
            MvPolynomial.eval (fun i => bit R (x i)) (Eint.P5.poly ωI.2.2) =
              bit R (evalS (segBuild seg false) x))
          (fun ωDP : CenteredΩ ED × CenteredΩ EP =>
            (MvPolynomial.eval (fun i => bit R (x i)) (ED.P5.poly ωDP.1.2.2.2) =
              bit R (evalS (segDelta seg) x)) ∧
            (MvPolynomial.eval (fun i => bit R (x i)) (EP.P5.poly ωDP.2.2.2.2) =
              bit R (evalS (segPhi seg) x)))
          (e1 := 10 * (1 / 1024 : ℝ) ^ 3)
          (e2 := 10 * (1 / 1024 : ℝ) ^ 3 + 10 * (1 / 1024 : ℝ) ^ 3)
          (intercept_badP5_le Eint hEint x) hDP
        have hAll := card_bad_prod _ (fun ωU : U.Ω => U.goodP5 x ωU)
          (e1 := 10 * (1 / 1024 : ℝ) ^ 3 +
            (10 * (1 / 1024 : ℝ) ^ 3 + 10 * (1 / 1024 : ℝ) ^ 3))
          (e2 := (U.occCount : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3))
          (by convert hIDP using 2) (U.badP5_le x)
        have heq :
            (10 * (1 / 1024 : ℝ) ^ 3 +
              (10 * (1 / 1024 : ℝ) ^ 3 + 10 * (1 / 1024 : ℝ) ^ 3) +
              (U.occCount : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3)) *
              Fintype.card ((InterceptΩ Eint × (CenteredΩ ED × CenteredΩ EP)) × U.Ω) =
            ((3 + U.occCount : ℕ) : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3) *
              Fintype.card ((InterceptΩ Eint × (CenteredΩ ED × CenteredΩ EP)) × U.Ω) := by
          push_cast; ring
        rw [heq] at hAll
        simpa [Finset.filter_congr_decidable] using hAll
      mgf_le := fun x => by
        have hI : ∑ ωI : InterceptΩ Eint,
            Real.exp ((3 / 5) * WPoly.intExtraCharge aw (evalS (segBuild seg false) x)
              (MvPolynomial.eval (fun i => bit R (x i)) (Eint.P1.poly ωI.1))
              (MvPolynomial.eval (fun i => bit R (x i)) (Eint.P3.poly ωI.2.1))) ≤
            Fintype.card (InterceptΩ Eint) *
              Real.exp ((3 / 5) * ((22 / 10000) * aw)) := by
          refine (intercept_exp_sum_le Eint hEint haw0 x).trans ?_
          have hint := intercept_mgf_le haw0 haw_le_b0
          rw [show (3 / 5 : ℝ) * ((22 / 10000) * aw) = (3 / 5) * (22 / 10000) * aw by ring]
          gcongr
        have hD : ∑ ωD : CenteredΩ ED,
            Real.exp ((3 / 5) * WPoly.nonIntCharge aD 0 (evalS (segDelta seg) x) ωD.1
              (MvPolynomial.eval (fun i => bit R (x i)) (ED.P1.poly ωD.2.1))
              (MvPolynomial.eval (fun i => bit R (x i)) (ED.P3.poly ωD.2.2.1))) ≤
            Fintype.card (CenteredΩ ED) *
              Real.exp ((3 / 5) * ((3 / 5) * xD + 13 / 10000 - (22 / 10000) * aD)) := by
          refine (centered_exp_sum_le ED hED le_rfl haD0 x).trans ?_
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          simp only [mul_zero, Real.exp_zero]
          exact nonterm_mgf_le hxD0 hxD1
        have hP : ∑ ωP : CenteredΩ EP,
            Real.exp ((3 / 5) * WPoly.nonIntCharge aP 0 (evalS (segPhi seg) x) ωP.1
              (MvPolynomial.eval (fun i => bit R (x i)) (EP.P1.poly ωP.2.1))
              (MvPolynomial.eval (fun i => bit R (x i)) (EP.P3.poly ωP.2.2.1))) ≤
            Fintype.card (CenteredΩ EP) *
              Real.exp ((3 / 5) * ((3 / 5) * xP + 13 / 10000 - (22 / 10000) * aP)) := by
          refine (centered_exp_sum_le EP hEP le_rfl haP0 x).trans ?_
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          simp only [mul_zero, Real.exp_zero]
          exact nonterm_mgf_le hxP0 hxP1
        have hDP := sum_exp_add_prod _ _ (3 / 5) _ _ hD hP
        have hIDP := sum_exp_add_prod _ _ (3 / 5) _ _ hI hDP
        have hIDP' : ∑ ω1 : InterceptΩ Eint × (CenteredΩ ED × CenteredΩ EP),
            Real.exp ((3 / 5) *
              (WPoly.intExtraCharge aw (evalS (segBuild seg false) x)
                (MvPolynomial.eval (fun i => bit R (x i)) (Eint.P1.poly ω1.1.1))
                (MvPolynomial.eval (fun i => bit R (x i)) (Eint.P3.poly ω1.1.2.1)) +
               (WPoly.nonIntCharge aD 0 (evalS (segDelta seg) x) ω1.2.1.1
                  (MvPolynomial.eval (fun i => bit R (x i)) (ED.P1.poly ω1.2.1.2.1))
                  (MvPolynomial.eval (fun i => bit R (x i)) (ED.P3.poly ω1.2.1.2.2.1)) +
                WPoly.nonIntCharge aP 0 (evalS (segPhi seg) x) ω1.2.2.1
                  (MvPolynomial.eval (fun i => bit R (x i)) (EP.P1.poly ω1.2.2.2.1))
                  (MvPolynomial.eval (fun i => bit R (x i)) (EP.P3.poly ω1.2.2.2.2.1))))) ≤
            Fintype.card (InterceptΩ Eint × (CenteredΩ ED × CenteredΩ EP)) *
              Real.exp ((3 / 5) * ((3 / 5) * xw + 2 * (13 / 10000))) := by
          refine hIDP.trans ?_
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Nat.cast_nonneg _)
          linarith
        exact sum_exp_add_prod _ _ (3 / 5) _ _ hIDP' (U.mgf_le x) }

/-- Compiles a packed chain `ch : List (ChainItem n)` above a `SubtreePkg`. -/
private noncomputable def compileChain {s : ℕ} {T : ℝ} (hT : 0 < T) (h2Ts : 2 * T ≤ (s : ℝ))
    (ih : ∀ (G : B2Formula n), G.size < s →
      ∃ P : ProbPoly R n, P.Computes G.eval (1 / 1024) ∧
        (P.degree : ℝ) ≤ 2 * (G.size : ℝ) ^ (14 / 15 : ℝ)) :
    (ch : List (ChainItem n)) → (∀ it ∈ ch, ItemOK T (T / 8) it) →
      {uTarget : (Fin n → Bool) → Bool} → (U : SubtreePkg R n T uTarget) →
      { P : SubtreePkg R n T (fun x => chainEval ch x (uTarget x)) //
        P.occCount ≤ 3 * ch.length + U.occCount ∧
        P.mgfBudget = (3 / 5) * ((chainLeaves ch : ℝ) / T) +
          2 * (13 / 10000) * (ch.length : ℝ) + U.mgfBudget }
  | [], _, _, U =>
    ⟨U, by simp, by simp [chainLeaves]⟩
  | it :: rest, hch, uTarget, U => by
    let Urest := compileChain hT h2Ts ih rest (fun i hi => hch i (List.mem_cons_of_mem it hi)) U
    have hit := hch it List.mem_cons_self
    cases it with
    | large st =>
      have hsts : st.sideSize < s := by
        have hlt : (st.sideSize : ℝ) < s := by linarith [hit.2]
        exact_mod_cast hlt
      let P := compileLargeStep hT ih st hit.2 hsts Urest.1
      refine ⟨P, ?_, ?_⟩
      · have h1 : P.occCount = 1 + Urest.1.occCount := rfl
        have h2 := Urest.2.1
        simp only [List.length_cons]; omega
      · have h1 : P.mgfBudget = ((3 / 5) * ((st.sideSize : ℝ) / T) + 2 * (13 / 10000)) +
            Urest.1.mgfBudget := rfl
        rw [h1, Urest.2.2]
        simp only [chainLeaves, List.map_cons, List.sum_cons, itemLeaves, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        ring
    | small seg =>
      have hsegs : segLeaves seg < s := by
        have hlt : (segLeaves seg : ℝ) < s := by linarith [hit.2]
        exact_mod_cast hlt
      let P := compileSmallSeg hT ih seg hit.2 hsegs Urest.1
      refine ⟨P, ?_, ?_⟩
      · have h1 : P.occCount = 3 + Urest.1.occCount := rfl
        have h2 := Urest.2.1
        simp only [List.length_cons]; omega
      · have h1 : P.mgfBudget = ((3 / 5) * ((segLeaves seg : ℝ) / T) + 2 * (13 / 10000)) +
            Urest.1.mgfBudget := rfl
        rw [h1, Urest.2.2]
        simp only [chainLeaves, List.map_cons, List.sum_cons, itemLeaves, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        ring

/-- Compiles a binary branch `.bin` combining left and right `SubtreePkg`s. -/
private noncomputable def compileBin {T : ℝ} (op : Bool → Bool → Bool)
    {lTarget rTarget : (Fin n → Bool) → Bool}
    (PL : SubtreePkg R n T lTarget) (PR : SubtreePkg R n T rTarget) :
    SubtreePkg R n T (fun x => op (lTarget x) (rTarget x)) where
  Ω := PL.Ω × PR.Ω
  wpoly := fun ω => WPoly.gateW op (PL.wpoly ω.1) (PR.wpoly ω.2)
  goodP5 := fun x ω => PL.goodP5 x ω.1 ∧ PR.goodP5 x ω.2
  charge := fun x ω => PL.charge x ω.1 + PR.charge x ω.2
  occCount := PL.occCount + PR.occCount
  mgfBudget := PL.mgfBudget + PR.mgfBudget
  deg_ok := fun ω => WPoly.degBounded_gateW op (PL.deg_ok ω.1) (PR.deg_ok ω.2)
  charge_floor := fun x ω => by
    have hL := PL.charge_floor x ω.1
    have hR := PR.charge_floor x ω.2
    linarith
  eval_dom := fun x ω ⟨hgL, hgR⟩ => by
    obtain ⟨hevL, hdomL⟩ := PL.eval_dom x ω.1 hgL
    obtain ⟨hevR, hdomR⟩ := PR.eval_dom x ω.2 hgR
    refine ⟨?_, ?_⟩
    · rw [WPoly.evalSum_gateW, B2Formula.map_gatePoly, hevL, hevR, B2Formula.gatePoly_bit]
    · exact WPoly.dominatedBy_gateW op
        (le_trans (by norm_num) (PL.charge_floor x ω.1))
        (le_trans (by norm_num) (PR.charge_floor x ω.2))
        hdomL hdomR
  badP5_le := fun x => by
    have h := card_bad_prod (fun ω1 => PL.goodP5 x ω1) (fun ω2 => PR.goodP5 x ω2)
      (PL.badP5_le x) (PR.badP5_le x)
    have heq :
        ((PL.occCount : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3) +
          (PR.occCount : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3)) *
          Fintype.card (PL.Ω × PR.Ω) =
        ((PL.occCount + PR.occCount : ℕ) : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3) *
          Fintype.card (PL.Ω × PR.Ω) := by push_cast; ring
    rw [heq] at h
    simpa [Finset.filter_congr_decidable] using h
  mgf_le := fun x => sum_exp_add_prod _ _ (3 / 5) _ _ (PL.mgf_le x) (PR.mgf_le x)

/-- Compiles an entire `HeavyTree` into a `SubtreePkg` when `2T < s` (`s / 256 = T`). -/
private noncomputable def compileHeavyTree {s : ℕ} {T : ℝ} (hT : 0 < T) (h2Ts : 2 * T ≤ (s : ℝ))
    (ih : ∀ (G : B2Formula n), G.size < s →
      ∃ P : ProbPoly R n, P.Computes G.eval (1 / 1024) ∧
        (P.degree : ℝ) ≤ 2 * (G.size : ℝ) ^ (14 / 15 : ℝ)) :
    (tr : HeavyTree n) → tr.OK T (T / 8) →
      { P : SubtreePkg R n T tr.eval //
        P.occCount ≤ tr.termCount + 3 * tr.itemCount ∧
        P.mgfBudget = (3 / 5) * ((tr.nontermLeaves : ℝ) / T) +
          2 * (13 / 10000) * (tr.itemCount : ℝ) +
          (639 / 1000) * ((tr.termLeaves : ℝ) / T) }
  | .term ch G, hok => by
    have hGs : G.size < s := by
      have hlt : (G.size : ℝ) < s := lt_of_lt_of_le hok.2.2.2 h2Ts
      exact_mod_cast hlt
    let U0 := compileTerminal hT ih G hok.2.2.1 hok.2.2.2 hGs
    let PC := compileChain hT h2Ts ih ch hok.1 U0
    refine ⟨PC.1, ?_, ?_⟩
    · have h1 := PC.2.1
      have hU0 : U0.occCount = 1 := rfl
      simp only [HeavyTree.termCount, HeavyTree.itemCount]; omega
    · rw [PC.2.2]
      have hU0 : U0.mgfBudget = (639 / 1000) * ((G.size : ℝ) / T) := rfl
      rw [hU0]
      simp only [HeavyTree.nontermLeaves, HeavyTree.itemCount, HeavyTree.termLeaves]
  | .bin ch op L R, hok => by
    let PL := compileHeavyTree hT h2Ts ih L hok.2.2.1
    let PR := compileHeavyTree hT h2Ts ih R hok.2.2.2
    let PB := compileBin op PL.1 PR.1
    let PC := compileChain hT h2Ts ih ch hok.1 PB
    refine ⟨PC.1, ?_, ?_⟩
    · have hC := PC.2.1
      have hB : PB.occCount = PL.1.occCount + PR.1.occCount := rfl
      have hL := PL.2.1
      have hR := PR.2.1
      simp only [HeavyTree.termCount, HeavyTree.itemCount]
      omega
    · rw [PC.2.2]
      have hB : PB.mgfBudget = PL.1.mgfBudget + PR.1.mgfBudget := rfl
      rw [hB, PL.2.2, PR.2.2]
      simp only [HeavyTree.nontermLeaves, HeavyTree.itemCount, HeavyTree.termLeaves, Nat.cast_add]
      ring

/-- **General-Ring `2 · s^(14/15)` Probabilistic Degree Theorem for Full-Binary-Basis (`B₂`)
Formulas**:
for every commutative ring `R`, every variable count `n`, and every `B₂`-formula `F : B2Formula n`
(allowing all `16` binary Boolean gates including `XOR` and `XNOR`) of leaf size `s = F.size ≥ 1`,
there exists a uniform probabilistic polynomial `P : ProbPoly R n` computing `F.eval` with
worst-case per-input error probability at most `1 / 1024` and degree
`(P.degree : ℝ) ≤ 2 · s^(14/15)`. -/
theorem B2Formula.probDegree_inv1024_le_pow_14_15 (R : Type) [CommRing R] {n : ℕ}
    (F : B2Formula n) :
    ∃ P : ProbPoly R n, P.Computes F.eval (1 / 1024) ∧
      (P.degree : ℝ) ≤ 2 * (F.size : ℝ) ^ (14 / 15 : ℝ) := by
  suffices hmain : ∀ s : ℕ, ∀ G : B2Formula n, G.size = s →
      ∃ P : ProbPoly R n, P.Computes G.eval (1 / 1024) ∧
        (P.degree : ℝ) ≤ 2 * (G.size : ℝ) ^ (14 / 15 : ℝ) from
    hmain F.size F rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ihs =>
    intro G hGs
    subst hGs
    by_cases hsmall : G.size ≤ 256
    · obtain ⟨P, hPc, hPd⟩ := G.exact_probPoly (R := R) (ε := 1 / 1024) (by norm_num)
      refine ⟨P, hPc, ?_⟩
      exact le_trans (by exact_mod_cast hPd) (nat_le_two_mul_rpow_14_15 G.size_pos hsmall)
    · push Not at hsmall
      -- Prune degenerate gates first; if size drops, finish directly by strong induction
      set G' := G.prune
      have hG'sz : G'.size ≤ G.size := G.size_prune_le
      rcases lt_or_eq_of_le hG'sz with hlt | heq
      · obtain ⟨P, hPc, hPd⟩ := ihs G'.size hlt G' rfl
        have hev : G'.eval = G.eval := funext G.eval_prune
        rw [hev] at hPc
        refine ⟨P, hPc, hPd.trans ?_⟩
        have hle : (G'.size : ℝ) ≤ G.size := by exact_mod_cast hG'sz
        gcongr
      · -- `G'` is non-degenerate of size `s = G.size > 256`
        have ih : ∀ H : B2Formula n, H.size < G'.size →
            ∃ P : ProbPoly R n, P.Computes H.eval (1 / 1024) ∧
              (P.degree : ℝ) ≤ 2 * (H.size : ℝ) ^ (14 / 15 : ℝ) :=
          fun H hH => ihs H.size (by omega) H rfl
        set s0 := G'.size
        have hs256 : 256 < s0 := by omega
        set T : ℝ := (s0 : ℝ) / 256
        have hT1 : 1 ≤ T := by
          dsimp [T]; rw [one_le_div (by norm_num)]
          exact_mod_cast (show 256 ≤ s0 by omega)
        have hT0 : 0 < T := by linarith
        have h2Ts : 2 * T ≤ (s0 : ℝ) := by dsimp [T]; linarith
        have hTs : T ≤ (s0 : ℝ) := by linarith
        let tr := buildHeavyTree T hT1 G' G.nonDegen_prune hTs
        have htr_spec := buildHeavyTree_spec T hT1 G' G.nonDegen_prune hTs
        have htr_ev : ∀ x, tr.eval x = G'.eval x := htr_spec.1
        have htr_sz : tr.termLeaves + tr.nontermLeaves = s0 := htr_spec.2.1
        have htr_ok : tr.OK T (T / 8) := htr_spec.2.2
        let Pkg := compileHeavyTree (R := R) hT0 h2Ts ih tr htr_ok
        let U := Pkg.1
        have hPkg_occ : U.occCount ≤ tr.termCount + 3 * tr.itemCount := Pkg.2.1
        have hPkg_mgf : U.mgfBudget = (3 / 5) * ((tr.nontermLeaves : ℝ) / T) +
            2 * (13 / 10000) * (tr.itemCount : ℝ) +
            (639 / 1000) * ((tr.termLeaves : ℝ) / T) := Pkg.2.2
        set W : ℝ := (256 : ℝ) ^ (14 / 15 : ℝ)
        let P : ProbPoly R n :=
          { Ω := U.Ω
            poly := fun ω => WPoly.trunc W (U.wpoly ω) }
        have hevG : ∀ x, tr.eval x = G.eval x := fun x => (htr_ev x).trans (G.eval_prune x)
        refine ⟨P, ?_, ?_⟩
        · intro x
          -- Error occurs only if `¬ U.goodP5 x ω` or `W < U.charge x ω`
          have hsub : (univ.filter fun ω : U.Ω =>
              MvPolynomial.eval (fun i => bit R (x i)) (P.poly ω) ≠ bit R (G.eval x)) ⊆
              (univ.filter fun ω : U.Ω => ¬ U.goodP5 x ω) ∪
              (univ.filter fun ω : U.Ω => W ≤ U.charge x ω) := by
            intro ω hω
            simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
            by_cases hg : U.goodP5 x ω
            · right
              by_contra hltW
              push Not at hltW
              obtain ⟨hevSum, hdom⟩ := U.eval_dom x ω hg
              have htrunc := WPoly.eval_trunc_eq_eval_evalSum hdom hltW.le
              apply hω
              dsimp [P]
              rw [htrunc, hevSum, hevG x]
            · exact Or.inl hg
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          -- Bound `B` (`tr.termCount`), `m` (`tr.termLeaves / T`), `J` (`tr.itemCount`), and `occCount`
          set B : ℝ := (tr.termCount : ℝ)
          set m : ℝ := (tr.termLeaves : ℝ) / T
          set J : ℝ := (tr.itemCount : ℝ)
          have hB1 : 1 ≤ B := by dsimp [B]; exact_mod_cast tr.termCount_pos
          have hBm : B ≤ m := by
            dsimp [B, m]; rw [le_div_iff₀ hT0]
            exact tr.termCount_mul_le htr_ok
          have hmr : m ≤ 256 := by
            dsimp [m, T]
            have hle : (tr.termLeaves : ℝ) ≤ s0 := by
              have : tr.termLeaves ≤ s0 := by omega
              exact_mod_cast this
            have hs0_pos : (0 : ℝ) < s0 := by positivity
            rw [div_div_eq_mul_div, div_le_iff₀ hs0_pos]
            linarith
          have hnt_eq : (tr.nontermLeaves : ℝ) / T = 256 - m := by
            have hsumR : (tr.termLeaves : ℝ) + (tr.nontermLeaves : ℝ) = s0 := by
              exact_mod_cast htr_sz
            dsimp [m, T]
            have hs0_ne : (s0 : ℝ) ≠ 0 := by positivity
            field_simp
            linarith
          have hJ_le : J ≤ 16 * (256 - m) + 2 * B := by
            have h1 := tr.itemCount_le hT0 htr_ok
            have hrew : (16 / T) * (tr.nontermLeaves : ℝ) = 16 * ((tr.nontermLeaves : ℝ) / T) := by
              ring
            rw [hrew, hnt_eq] at h1
            dsimp [J, B] at h1 ⊢
            linarith
          have hocc_le : (U.occCount : ℝ) ≤ 12288 := by
            have h1 : (U.occCount : ℝ) ≤ B + 3 * J := by
              dsimp [B, J]; exact_mod_cast hPkg_occ
            linarith
          have hbad1 : ((univ.filter fun ω : U.Ω => ¬ U.goodP5 x ω).card : ℝ) ≤
              ((1 / 8 : ℝ) * (1 / 1024)) * Fintype.card U.Ω := by
            refine (U.badP5_le x).trans ?_
            have hnum : (12288 : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3) ≤ (1 / 8) * (1 / 1024) := by
              norm_num
            have h1 : (U.occCount : ℝ) * (10 * (1 / 1024 : ℝ) ^ 3) ≤ (1 / 8) * (1 / 1024) :=
              le_trans (mul_le_mul_of_nonneg_right hocc_le (by norm_num)) hnum
            exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          -- Markov's inequality on `exp((3 / 5) * U.charge x ω)`
          have hS_le : U.mgfBudget ≤
              (3 / 5) * (256 - m) + (13 / 10000) * (32 * (256 - m) + 4 * B) +
                (639 / 1000) * m := by
            rw [hPkg_mgf, hnt_eq]
            linarith
          have hmarkov : ((univ.filter fun ω : U.Ω => W ≤ U.charge x ω).card : ℝ) *
              Real.exp ((3 / 5) * W) ≤
              ∑ ω : U.Ω, Real.exp ((3 / 5) * U.charge x ω) := by
            calc ((univ.filter fun ω : U.Ω => W ≤ U.charge x ω).card : ℝ) *
                  Real.exp ((3 / 5) * W)
                = ∑ _ω ∈ univ.filter (fun ω : U.Ω => W ≤ U.charge x ω),
                    Real.exp ((3 / 5) * W) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ ω ∈ univ.filter (fun ω : U.Ω => W ≤ U.charge x ω),
                    Real.exp ((3 / 5) * U.charge x ω) := by
                  apply Finset.sum_le_sum
                  intro ω hω
                  rw [mem_filter] at hω
                  exact Real.exp_le_exp.mpr (by linarith [hω.2])
              _ ≤ ∑ ω : U.Ω, Real.exp ((3 / 5) * U.charge x ω) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun _ _ _ => Real.exp_nonneg _)
          have hbad2 : ((univ.filter fun ω : U.Ω => W ≤ U.charge x ω).card : ℝ) ≤
              ((7 / 8 : ℝ) * (1 / 1024)) * Fintype.card U.Ω := by
            have hposW : 0 < Real.exp ((3 / 5) * W) := Real.exp_pos _
            rw [← mul_le_mul_iff_right₀ hposW]
            calc Real.exp ((3 / 5) * W) *
                  ((univ.filter fun ω : U.Ω => W ≤ U.charge x ω).card : ℝ)
                = ((univ.filter fun ω : U.Ω => W ≤ U.charge x ω).card : ℝ) *
                    Real.exp ((3 / 5) * W) := mul_comm _ _
              _ ≤ ∑ ω : U.Ω, Real.exp ((3 / 5) * U.charge x ω) := hmarkov
              _ ≤ Fintype.card U.Ω * Real.exp ((3 / 5) * U.mgfBudget) := U.mgf_le x
              _ = Real.exp ((3 / 5) * W) *
                    (Real.exp ((3 / 5) * (U.mgfBudget - W)) * Fintype.card U.Ω) := by
                  have hexp : Real.exp ((3 / 5) * U.mgfBudget) =
                      Real.exp ((3 / 5) * W) * Real.exp ((3 / 5) * (U.mgfBudget - W)) := by
                    rw [← Real.exp_add]; congr 1; ring
                  rw [hexp]; ring
              _ ≤ Real.exp ((3 / 5) * W) *
                    (((7 / 8 : ℝ) * (1 / 1024)) * Fintype.card U.Ω) := by
                  gcongr
                  refine (Real.exp_le_exp.mpr (show (3 / 5) * (U.mgfBudget - W) ≤
                    (3 / 5) * ((3 / 5) * (256 - m) + (13 / 10000) * (32 * (256 - m) + 4 * B) +
                      (639 / 1000) * m - W) by linarith)).trans ?_
                  exact total_tail_exp_le hB1 hBm hmr
          unfold ProbPoly.errCount
          calc (((univ.filter fun ω : P.Ω =>
                MvPolynomial.eval (fun i => bit R (x i)) (P.poly ω) ≠
                  bit R (G.eval x)).card : ℕ) : ℝ)
              ≤ ((univ.filter fun ω : U.Ω => ¬ U.goodP5 x ω).card : ℝ) +
                  ((univ.filter fun ω : U.Ω => W ≤ U.charge x ω).card : ℝ) := by
                exact_mod_cast hcard
            _ ≤ ((1 / 8 : ℝ) * (1 / 1024)) * Fintype.card U.Ω +
                  ((7 / 8 : ℝ) * (1 / 1024)) * Fintype.card U.Ω := add_le_add hbad1 hbad2
            _ = (1 / 1024 : ℝ) * Fintype.card P.Ω := by change _ = (1 / 1024 : ℝ) * Fintype.card U.Ω; ring
        · rw [ProbPoly.degree_le_iff]
          intro ω
          have hW0 : 0 ≤ W := by positivity
          have hd := WPoly.totalDegree_trunc_le (by positivity) hW0 (U.deg_ok ω)
          refine hd.trans (le_of_eq ?_)
          dsimp [W, T]
          rw [show s0 = G.size from heq, Real.div_rpow (Nat.cast_nonneg _) (by norm_num)]
          have h256p : (0 : ℝ) < (256 : ℝ) ^ (14 / 15 : ℝ) := by positivity
          field_simp

end FixedError1415

end TruthMines.Results.FullBasisFormulaDegree
