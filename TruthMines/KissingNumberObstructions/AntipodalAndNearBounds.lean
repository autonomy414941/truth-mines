import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import TruthMines.KissingNumberObstructions.Defs

/-!
# Exact Antipodal Kissing Numbers and Quantitative Near-Antipodal Stability (`5 ≤ d ≤ 8`)

Establishes quantitative near-antipodal pair obstructions across dimensions `5 ≤ d ≤ 8`, together
with a self-contained integration-free formalization of the classical exact antipodal kissing
numbers `τ_ant(5) = 40`, `τ_ant(6) = 72`, `τ_ant(7) = 126`, and `τ_ant(8) = 240`:

1. **Universal Degree-4 Projective Code Budget & Bound (`projectiveCode_degree4_budget_eq`)**:
   Every projective spherical code `L ⊂ S^(d-1)` (`d ≥ 2`) with threshold `s ≥ 0`,
   `s² ≤ 6 / (d + 4)` satisfies `|L| * (3 - (d + 2) * s²) ≤ d * (d + 2) * (1 - s²)`.
   For projective half-codes (`s = 1 / 2`, `5 ≤ d ≤ 9`), `|L| * (10 - d) ≤ 3 * d * (d + 2)`,
   recovering the classical Delsarte bounds `τ_ant(6) ≤ 72`, `τ_ant(7) ≤ 126`, and
   `τ_ant(8) ≤ 240` of V. I. Levenshtein (*Dokl. Akad. Nauk SSSR* 245(6), 1299–1303, 1979;
   cf. Katsutoshi Hashimoto, `doi:10.5281/zenodo.24815979`, 2026 for `τ(8) = 240` in Lean 4),
   with equality rigidity forcing `2⟨u, v⟩ ∈ {-1, 0, 1}` for distinct `u, v ∈ L`, a tight spherical
   frame (`∑_{v ∈ L} ⟨u, v⟩² = |L| / d`), and vanishing degree-4 harmonic sum.
2. **Dimension-5 Gram-Integrality Elimination (`antipodal_kissing_dim5_card_le_40`)**:
   At `d = 5, |L| = 21`, equality rigidity forces `∑_{v ∈ L} (2⟨u₀, v⟩)² = 84 / 5` while every
   summand lies in `{0, 1, 4} ⊂ ℤ`, refuting `|L| = 21` (`5 ∤ 84`) and establishing the classical
   bound `τ_ant(5) ≤ 40` of P. G. Boyvalenkov (*Designs, Codes and Cryptography* 3(1), 69–74, 1993;
   cf. V. V. Arestov & A. G. Babenko, `arXiv:math/0306405`, 2003) and K. M. Anstreicher
   (*Discrete & Computational Geometry* 28(1), 107–114, 2002), first formalized in Lean 4 by Toya
   Nishiwaki (`doi:10.5281/zenodo.24638988`, Nov 29, 2026; see also Uchral Nyam-Osor,
   `doi:10.5281/zenodo.24763452` and `doi:10.5281/zenodo.24814540`, Dec 2026).
3. **Quantitative Near-Antipodal Pair Obstructions (addressing Nyam-Osor `doi:10.5281/zenodo.24383942`, Section 7.2)**:
   * `d = 5`: at most `20` distinct pairs `{x, y} ⊆ X` with `⟨x, y⟩ ≤ -1 + ε` (`0 ≤ ε ≤ 1 / 8000`).
   * `d = 6`: at most `36` distinct pairs with `⟨x, y⟩ ≤ -1 + ε` (`0 ≤ ε ≤ 1 / 190`).
   * `d = 7`: at most `63` distinct pairs with `⟨x, y⟩ ≤ -1 + ε` (`0 ≤ ε ≤ 1 / 525`).
   * `d = 8`: at most `120` distinct pairs with `⟨x, y⟩ ≤ -1 + ε` (`0 ≤ ε ≤ 1 / 1940`).
4. **Root-System Witnesses (`D₅`, `E₆`, `E₇`, `E₈`) & Exact Antipodal Kissing Numbers**:
   Constructs `D₅` (`40`), `E₆` (`72`), `E₇` (`126`), and `E₈` (`240`) as slices of the integer
   `E₈` root system `D₈ ∪ S₈⁺`, proving `τ_ant(5) = 40`, `τ_ant(6) = 72`, `τ_ant(7) = 126`, and
   `τ_ant(8) = 240`.
-/

set_option autoImplicit false

namespace TruthMines.KissingNumberObstructions

open TruthMines.Core
open scoped BigOperators

/-! ### 0. Computable Integer `E₈` Root Slices (`D₅`, `E₆`, `E₇`, `E₈`) -/

private def pairs8 : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p => p.1 < p.2

private def typeIIdx : Finset ((Fin 8 × Fin 8) × (Bool × Bool)) :=
  pairs8 ×ˢ Finset.univ

private def mkTypeI (idx : (Fin 8 × Fin 8) × (Bool × Bool)) (k : Fin 8) : ℤ :=
  if k = idx.1.1 then (if idx.2.1 then 2 else -2)
  else if k = idx.1.2 then (if idx.2.2 then 2 else -2)
  else 0

/-- Even-sign vectors in `{-1, 1}⁸` parametrized by their trailing `7` signs `s : Fin 7 → Bool`,
with coordinate `0` set to `∏ j : Fin 7, (±1)` so the full `8`-coordinate product is `+1`. -/
private def signOfBool (b : Bool) : ℤ :=
  if b then -1 else 1

private def mkTypeII (s : Fin 7 → Bool) : Fin 8 → ℤ :=
  Fin.cons (∏ j : Fin 7, signOfBool (s j)) (fun j => signOfBool (s j))

private def typeIIdxE7 : Finset ((Fin 8 × Fin 8) × (Bool × Bool)) :=
  typeIIdx.filter fun idx => mkTypeI idx 6 = mkTypeI idx 7

private def liftE7 (s : Fin 6 → Bool) (j : Fin 7) : Bool :=
  if h : j.1 < 6 then s ⟨j.1, h⟩ else s 5

private def typeIIdxE6 : Finset ((Fin 8 × Fin 8) × (Bool × Bool)) :=
  typeIIdx.filter fun idx => mkTypeI idx 5 = mkTypeI idx 6 ∧ mkTypeI idx 6 = mkTypeI idx 7

private def liftE6 (s : Fin 5 → Bool) (j : Fin 7) : Bool :=
  if h : j.1 < 5 then s ⟨j.1, h⟩ else s 4

private def typeIIdxD5 : Finset ((Fin 8 × Fin 8) × (Bool × Bool)) :=
  typeIIdx.filter fun idx =>
    mkTypeI idx 5 = 0 ∧ mkTypeI idx 6 = 0 ∧ mkTypeI idx 7 = 0

private lemma card_typeIIdx : typeIIdx.card = 112 := by decide
private lemma card_typeIIdxE7 : typeIIdxE7.card = 62 := by decide
private lemma card_typeIIdxE6 : typeIIdxE6.card = 40 := by decide
private lemma card_typeIIdxD5 : typeIIdxD5.card = 40 := by decide

noncomputable section

open scoped Classical

/-! ### 1. Universal Degree-4 Projective Code Master Identity & Rigidity -/

theorem IsProjectiveCode.mono {d : ℕ} {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂)
    {L : Finset (Fin d → ℝ)} (hL : IsProjectiveCode d s₁ L) :
    IsProjectiveCode d s₂ L :=
  ⟨hL.1, fun u hu v hv hne => (hL.2 u hu v hv hne).trans h12⟩

private lemma degree4_kernel_decomp {d : ℕ} (hd : 1 ≤ d) (s t : ℝ) :
    t ^ 4 - s ^ 2 * t ^ 2 =
      (t ^ 4 - (6 / ((d : ℝ) + 4)) * t ^ 2 + 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) +
        (6 / ((d : ℝ) + 4) - s ^ 2) * (t ^ 2 - 1 / (d : ℝ)) +
        (3 - ((d : ℝ) + 2) * s ^ 2) / ((d : ℝ) * ((d : ℝ) + 2)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hd0, hd2, hd4]
  ring

private lemma sum_diag_add_offDiag {α : Type*} [DecidableEq α] (L : Finset α) (f : α → α → ℝ) :
    (∑ u ∈ L, ∑ v ∈ L, f u v) =
      (∑ u ∈ L, f u u) + ∑ u ∈ L, ∑ v ∈ L.erase u, f u v := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  exact (Finset.add_sum_erase L (fun v => f u v) hu).symm

/-- **Degree-4 harmonic budget identity**: for any finite set of unit vectors `L ⊂ S^(d-1)` (`d ≥ 1`)
and any scalar `s ∈ ℝ`, the degree-4 + degree-2 harmonic norms plus the off-diagonal deficit
`(u ≠ v) ↦ ⟨u, v⟩² (s² - ⟨u, v⟩²)` equal `|L| (1 - s²) - ((3 - (d + 2) s²) / (d (d + 2))) |L|²`. -/
theorem projectiveCode_degree4_budget_eq {d : ℕ} (hd : 1 ≤ d) (s : ℝ)
    {L : Finset (Fin d → ℝ)} (hunit : ∀ u ∈ L, euclidDot u u = 1) :
    (∑ p : Fin 4 → Fin d, (∑ u ∈ L, phi4 d u p) ^ 2) +
      (6 / ((d : ℝ) + 4) - s ^ 2) * (∑ p : Fin d × Fin d, (∑ u ∈ L, phi2 d u p) ^ 2) +
      (∑ u ∈ L, ∑ v ∈ L.erase u, (euclidDot u v) ^ 2 * (s ^ 2 - (euclidDot u v) ^ 2)) =
      (L.card : ℝ) * (1 - s ^ 2) -
        ((3 - ((d : ℝ) + 2) * s ^ 2) / ((d : ℝ) * ((d : ℝ) + 2))) * (L.card : ℝ) ^ 2 := by
  have hP4 := weighted_sum_P4_eq_sq L (fun _ => (1 : ℝ)) id hunit
  have hP2 := weighted_sum_P2_eq_sq hd L (fun _ => (1 : ℝ)) id hunit
  simp only [one_mul, id_eq] at hP4 hP2
  have hsplit := sum_diag_add_offDiag L
    (fun u v => (euclidDot u v) ^ 4 - s ^ 2 * (euclidDot u v) ^ 2)
  have hdiag : (∑ u ∈ L, ((euclidDot u u) ^ 4 - s ^ 2 * (euclidDot u u) ^ 2)) =
      (L.card : ℝ) * (1 - s ^ 2) := by
    have h1 : ∀ u ∈ L, (euclidDot u u) ^ 4 - s ^ 2 * (euclidDot u u) ^ 2 = 1 - s ^ 2 := by
      intro u hu
      rw [hunit u hu]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  let c2 : ℝ := 6 / ((d : ℝ) + 4) - s ^ 2
  let c0 : ℝ := (3 - ((d : ℝ) + 2) * s ^ 2) / ((d : ℝ) * ((d : ℝ) + 2))
  have hdecomp : (∑ u ∈ L, ∑ v ∈ L, ((euclidDot u v) ^ 4 - s ^ 2 * (euclidDot u v) ^ 2)) =
      (∑ p : Fin 4 → Fin d, (∑ u ∈ L, phi4 d u p) ^ 2) +
        c2 * (∑ p : Fin d × Fin d, (∑ u ∈ L, phi2 d u p) ^ 2) +
        c0 * (L.card : ℝ) ^ 2 := by
    let g4 : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun u v =>
      (euclidDot u v) ^ 4 - (6 / ((d : ℝ) + 4)) * (euclidDot u v) ^ 2 +
        3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))
    let g2 : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun u v =>
      (euclidDot u v) ^ 2 - 1 / (d : ℝ)
    have hpt : ∀ u v : Fin d → ℝ,
        (euclidDot u v) ^ 4 - s ^ 2 * (euclidDot u v) ^ 2 = g4 u v + (c2 * g2 u v + c0) := by
      intro u v
      have h := degree4_kernel_decomp hd s (euclidDot u v)
      dsimp [g4, g2]
      linarith
    have hsum1 :
        (∑ u ∈ L, ∑ v ∈ L, ((euclidDot u v) ^ 4 - s ^ 2 * (euclidDot u v) ^ 2)) =
        (∑ u ∈ L, ∑ v ∈ L, g4 u v) +
          c2 * (∑ u ∈ L, ∑ v ∈ L, g2 u v) +
          (∑ _u ∈ L, ∑ _v ∈ L, c0) := by
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hsum1, hP4, hP2]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hoff : (∑ u ∈ L, ∑ v ∈ L.erase u, ((euclidDot u v) ^ 4 - s ^ 2 * (euclidDot u v) ^ 2)) =
      -(∑ u ∈ L, ∑ v ∈ L.erase u, (euclidDot u v) ^ 2 * (s ^ 2 - (euclidDot u v) ^ 2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hdecomp, hdiag, hoff] at hsplit
  dsimp [c2, c0] at hsplit
  linarith

/-- **General degree-4 projective spherical code bound**: if `2 ≤ d`, `0 ≤ s`, and
`s² ≤ 6 / (d + 4)`, every `s`-projective code `L ⊂ S^(d-1)` satisfies
`|L| * (3 - (d + 2) * s²) ≤ d * (d + 2) * (1 - s²)`. -/
theorem projectiveCode_card_bound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 ≤ s) (hs_top : s ^ 2 ≤ 6 / ((d : ℝ) + 4))
    {L : Finset (Fin d → ℝ)} (hL : IsProjectiveCode d s L) :
    (L.card : ℝ) * (3 - ((d : ℝ) + 2) * s ^ 2) ≤
      (d : ℝ) * ((d : ℝ) + 2) * (1 - s ^ 2) := by
  by_cases hcard : L.card = 0
  · rw [hcard, Nat.cast_zero, zero_mul]
    have hs1 : s ^ 2 ≤ 1 := by
      have h6 : (6 : ℝ) / ((d : ℝ) + 4) ≤ 1 := by
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hdd : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 2) := by positivity
    exact mul_nonneg hdd (by linarith)
  · have hcard_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hbud := projectiveCode_degree4_budget_eq (by omega : 1 ≤ d) s hL.1
    have h1 : 0 ≤ ∑ p : Fin 4 → Fin d, (∑ u ∈ L, phi4 d u p) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ (6 / ((d : ℝ) + 4) - s ^ 2) *
        (∑ p : Fin d × Fin d, (∑ u ∈ L, phi2 d u p) ^ 2) :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : 0 ≤ ∑ u ∈ L, ∑ v ∈ L.erase u,
        (euclidDot u v) ^ 2 * (s ^ 2 - (euclidDot u v) ^ 2) := by
      refine Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun v hv => ?_
      have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      have hvL : v ∈ L := Finset.mem_of_mem_erase hv
      have habs : |euclidDot u v| ≤ s := hL.2 u hu v hvL hne
      have hsq : (euclidDot u v) ^ 2 ≤ s ^ 2 := by
        have h0 := abs_nonneg (euclidDot u v)
        nlinarith [sq_abs (euclidDot u v)]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    have hrhs_nn : 0 ≤ (L.card : ℝ) * (1 - s ^ 2) -
        ((3 - ((d : ℝ) + 2) * s ^ 2) / ((d : ℝ) * ((d : ℝ) + 2))) * (L.card : ℝ) ^ 2 := by
      linarith
    have hdd_pos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 2) := by positivity
    have hdiv : ((3 - ((d : ℝ) + 2) * s ^ 2) / ((d : ℝ) * ((d : ℝ) + 2))) * (L.card : ℝ) ≤
        1 - s ^ 2 := by
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hdd_pos] at hdiv
    linarith

/-! ### 2. Projective Half-Code Bound, Equality Rigidity, and `Anti40` (`5 ≤ d ≤ 9`) -/

/-- **Projective half-code master bound (`5 ≤ d ≤ 9`)**: every projective half-code `L ⊂ S^(d-1)`
satisfies `L.card * (10 - d) ≤ 3 * d * (d + 2)`. -/
theorem projectiveHalfCode_card_bound {d : ℕ} (hd5 : 5 ≤ d) (hd9 : d ≤ 9)
    {L : Finset (Fin d → ℝ)} (hL : IsProjectiveHalfCode d L) :
    L.card * (10 - d) ≤ 3 * d * (d + 2) := by
  have hd9_real : (d : ℝ) ≤ 9 := Nat.cast_le.mpr hd9
  have hs_top : ((1 / 2 : ℝ)) ^ 2 ≤ 6 / ((d : ℝ) + 4) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb := projectiveCode_card_bound (by omega : 2 ≤ d) (by norm_num : (0 : ℝ) ≤ 1 / 2) hs_top hL
  have hreal : (L.card : ℝ) * (10 - (d : ℝ)) ≤ 3 * (d : ℝ) * ((d : ℝ) + 2) := by linarith
  have hcast : ((L.card * (10 - d) : ℕ) : ℝ) ≤ ((3 * d * (d + 2) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : d ≤ 10)]
    exact hreal
  exact Nat.cast_le.mp hcast

/-- **Equality rigidity for extremal projective half-codes (`5 ≤ d ≤ 9`)**: whenever
`L.card * (10 - d) = 3 * d * (d + 2)`, every distinct pair `u, v ∈ L` satisfies
`(2 * ⟨u, v⟩)² ∈ {0, 1}`, `L` forms a tight spherical frame (`∑_{v ∈ L} ⟨u, v⟩² = |L| / d`), and
the degree-4 harmonic moment vanishes identically. -/
theorem projectiveHalfCode_equality_rigidity {d : ℕ} (hd5 : 5 ≤ d) (hd9 : d ≤ 9)
    {L : Finset (Fin d → ℝ)} (hL : IsProjectiveHalfCode d L)
    (heq_card : L.card * (10 - d) = 3 * d * (d + 2)) :
    (∀ u ∈ L, ∀ v ∈ L, u ≠ v →
      (2 * euclidDot u v) ^ 2 = 0 ∨ (2 * euclidDot u v) ^ 2 = 1) ∧
    (∀ u ∈ L, (∑ v ∈ L, (euclidDot u v) ^ 2) = (L.card : ℝ) / (d : ℝ)) ∧
    (∀ p : Fin 4 → Fin d, (∑ u ∈ L, phi4 d u p) = 0) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd9_real : (d : ℝ) ≤ 9 := Nat.cast_le.mpr hd9
  have hcard_real : (L.card : ℝ) * (10 - (d : ℝ)) = 3 * (d : ℝ) * ((d : ℝ) + 2) := by
    have hc := congrArg (fun n : ℕ => (n : ℝ)) heq_card
    push_cast [Nat.cast_sub (by omega : d ≤ 10)] at hc
    exact hc
  have hbud := projectiveCode_degree4_budget_eq hd1 (1 / 2) hL.1
  have hrhs0 : (L.card : ℝ) * (1 - (1 / 2 : ℝ) ^ 2) -
      ((3 - ((d : ℝ) + 2) * (1 / 2 : ℝ) ^ 2) / ((d : ℝ) * ((d : ℝ) + 2))) *
        (L.card : ℝ) ^ 2 = 0 := by
    field_simp [hd0, hd2]
    nlinarith
  rw [hrhs0] at hbud
  have hc2_pos : 0 < 6 / ((d : ℝ) + 4) - (1 / 2 : ℝ) ^ 2 := by
    have hlt : (1 / 4 : ℝ) < 6 / ((d : ℝ) + 4) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hterm_nn4 : 0 ≤ ∑ p : Fin 4 → Fin d, (∑ u ∈ L, phi4 d u p) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm_nn2_raw : 0 ≤ ∑ p : Fin d × Fin d, (∑ u ∈ L, phi2 d u p) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm_nn2 : 0 ≤ (6 / ((d : ℝ) + 4) - (1 / 2 : ℝ) ^ 2) *
      (∑ p : Fin d × Fin d, (∑ u ∈ L, phi2 d u p) ^ 2) :=
    mul_nonneg (le_of_lt hc2_pos) hterm_nn2_raw
  have hoff_each : ∀ u ∈ L, ∀ v ∈ L.erase u,
      0 ≤ (euclidDot u v) ^ 2 * ((1 / 2 : ℝ) ^ 2 - (euclidDot u v) ^ 2) := by
    intro u hu v hv
    have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    have hvL : v ∈ L := Finset.mem_of_mem_erase hv
    have habs : |euclidDot u v| ≤ 1 / 2 := hL.2 u hu v hvL hne
    have hsq : (euclidDot u v) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [sq_abs (euclidDot u v), abs_nonneg (euclidDot u v)]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hterm_off : 0 ≤ ∑ u ∈ L, ∑ v ∈ L.erase u,
      (euclidDot u v) ^ 2 * ((1 / 2 : ℝ) ^ 2 - (euclidDot u v) ^ 2) :=
    Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun v hv => hoff_each u hu v hv
  have hphi4_sum0 : (∑ p : Fin 4 → Fin d, (∑ u ∈ L, phi4 d u p) ^ 2) = 0 := by linarith
  have hphi2_prod0 : (6 / ((d : ℝ) + 4) - (1 / 2 : ℝ) ^ 2) *
      (∑ p : Fin d × Fin d, (∑ u ∈ L, phi2 d u p) ^ 2) = 0 := by linarith
  have hphi2_sum0 : (∑ p : Fin d × Fin d, (∑ u ∈ L, phi2 d u p) ^ 2) = 0 := by
    rcases mul_eq_zero.mp hphi2_prod0 with h0 | h0
    · linarith
    · exact h0
  have hoff_sum0 : (∑ u ∈ L, ∑ v ∈ L.erase u,
      (euclidDot u v) ^ 2 * ((1 / 2 : ℝ) ^ 2 - (euclidDot u v) ^ 2)) = 0 := by linarith
  have hphi4_zero : ∀ p : Fin 4 → Fin d, (∑ u ∈ L, phi4 d u p) = 0 := by
    intro p
    have hle : (∑ u ∈ L, phi4 d u p) ^ 2 ≤
        ∑ q : Fin 4 → Fin d, (∑ u ∈ L, phi4 d u q) ^ 2 :=
      Finset.single_le_sum (f := fun q => (∑ u ∈ L, phi4 d u q) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    have hsq0 : (∑ u ∈ L, phi4 d u p) ^ 2 = 0 :=
      le_antisymm (hphi4_sum0 ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hphi2_zero : ∀ p : Fin d × Fin d, (∑ u ∈ L, phi2 d u p) = 0 := by
    intro p
    have hle : (∑ u ∈ L, phi2 d u p) ^ 2 ≤
        ∑ q : Fin d × Fin d, (∑ u ∈ L, phi2 d u q) ^ 2 :=
      Finset.single_le_sum (f := fun q => (∑ u ∈ L, phi2 d u q) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    have hsq0 : (∑ u ∈ L, phi2 d u p) ^ 2 = 0 :=
      le_antisymm (hphi2_sum0 ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  refine ⟨?_, ?_, hphi4_zero⟩
  · intro u hu v hv hne
    have hv_er : v ∈ L.erase u := Finset.mem_erase.mpr ⟨hne.symm, hv⟩
    have hu_sum_le : (∑ w ∈ L.erase u,
        (euclidDot u w) ^ 2 * ((1 / 2 : ℝ) ^ 2 - (euclidDot u w) ^ 2)) ≤
        ∑ u' ∈ L, ∑ w ∈ L.erase u',
          (euclidDot u' w) ^ 2 * ((1 / 2 : ℝ) ^ 2 - (euclidDot u' w) ^ 2) :=
      Finset.single_le_sum
        (fun u' hu' => Finset.sum_nonneg fun w hw => hoff_each u' hu' w hw) hu
    have hv_le : (euclidDot u v) ^ 2 * ((1 / 2 : ℝ) ^ 2 - (euclidDot u v) ^ 2) ≤
        ∑ w ∈ L.erase u,
          (euclidDot u w) ^ 2 * ((1 / 2 : ℝ) ^ 2 - (euclidDot u w) ^ 2) :=
      Finset.single_le_sum (fun w hw => hoff_each u hu w hw) hv_er
    have hprod0 : (euclidDot u v) ^ 2 * ((1 / 2 : ℝ) ^ 2 - (euclidDot u v) ^ 2) = 0 :=
      le_antisymm ((hv_le.trans hu_sum_le).trans (le_of_eq hoff_sum0)) (hoff_each u hu v hv_er)
    rcases mul_eq_zero.mp hprod0 with h0 | h14
    · left; nlinarith
    · right; nlinarith
  · intro u hu
    have hframe0 : (∑ v ∈ L, ((euclidDot u v) ^ 2 - 1 / (d : ℝ))) = 0 := by
      calc
        (∑ v ∈ L, ((euclidDot u v) ^ 2 - 1 / (d : ℝ)))
            = ∑ v ∈ L, ∑ p : Fin d × Fin d, phi2 d u p * phi2 d v p := by
              refine Finset.sum_congr rfl fun v hv => ?_
              exact (inner_phi2_eq hd1 (hL.1 u hu) (hL.1 v hv)).symm
        _ = ∑ p : Fin d × Fin d, phi2 d u p * (∑ v ∈ L, phi2 d v p) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by
              simp_rw [hphi2_zero, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hframe0
    field_simp [hd0] at hframe0 ⊢
    linarith

/-- **Dimension-5 projective half-code elimination (`|L| ≤ 20`)**: no `21`-element projective
half-code exists on `S⁴ ⊂ ℝ⁵`, because tight-frame rigidity forces `∑_{v ∈ L} (2⟨u₀, v⟩)² = 84 / 5`
while `(2⟨u₀, v⟩)² ∈ {0, 1, 4} ⊂ ℤ`. -/
theorem projectiveHalfCode_dim5_card_le_20 {L : Finset (Fin 5 → ℝ)}
    (hL : IsProjectiveHalfCode 5 L) :
    L.card ≤ 20 := by
  have h21 : L.card ≤ 21 := by
    have hb := projectiveHalfCode_card_bound (by norm_num) (by norm_num) hL
    omega
  by_contra hgt
  have hcard21 : L.card = 21 := by omega
  have hrig := projectiveHalfCode_equality_rigidity (by norm_num) (by norm_num) hL
    (by rw [hcard21])
  rcases Finset.card_pos.mp (by omega : 0 < L.card) with ⟨u₀, hu₀⟩
  have hsum_frame : (∑ v ∈ L, (2 * euclidDot u₀ v) ^ 2) = 84 / 5 := by
    have h4 : ∀ v : Fin 5 → ℝ, (2 * euclidDot u₀ v) ^ 2 = 4 * (euclidDot u₀ v) ^ 2 :=
      fun _ => by ring
    simp_rw [h4, ← Finset.mul_sum, hrig.2.1 u₀ hu₀, hcard21]
    norm_num
  let g : (Fin 5 → ℝ) → ℤ := fun v =>
    if v = u₀ then 4 else if (2 * euclidDot u₀ v) ^ 2 = 0 then 0 else 1
  have hg : ∀ v ∈ L, (2 * euclidDot u₀ v) ^ 2 = (g v : ℝ) := by
    intro v hv
    dsimp [g]
    split_ifs with hvu h0
    · subst hvu
      rw [hL.1 v hv]
      norm_num
    · simp [h0]
    · rcases hrig.1 u₀ hu₀ v hv (Ne.symm hvu) with h0' | h1
      · exact False.elim (h0 h0')
      · simp [h1]
  have hsum_int : (∑ v ∈ L, (2 * euclidDot u₀ v) ^ 2) = ((∑ v ∈ L, g v : ℤ) : ℝ) := by
    rw [Finset.sum_congr rfl hg, Int.cast_sum]
  rw [hsum_int] at hsum_frame
  have h5 : (((5 * ∑ v ∈ L, g v : ℤ)) : ℝ) = ((84 : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat, hsum_frame]
    norm_num
  have hint : 5 * (∑ v ∈ L, g v) = 84 := Int.cast_injective h5
  omega

/-- **Dimension-5 antipodal kissing bound (`τ_ant(5) ≤ 40`, `Anti40`)**: every antipodal kissing
configuration in `ℝ⁵` has cardinality at most `40` (Boyvalenkov 1993; Anstreicher 2002; first
formalized in Lean 4 by Nishiwaki, `doi:10.5281/zenodo.24638988`, Nov 2026). -/
theorem antipodal_kissing_dim5_card_le_40 {P : Finset (Fin 5 → ℝ)}
    (hP : IsKissingConfiguration 5 P) (hant : IsAntipodal P) :
    P.card ≤ 40 := by
  rcases exists_projectiveHalfCode_of_antipodal hP hant with ⟨L, hL, hcard⟩
  have h20 := projectiveHalfCode_dim5_card_le_20 hL
  omega

theorem antipodal_kissing_dim6_card_le_72 {P : Finset (Fin 6 → ℝ)}
    (hP : IsKissingConfiguration 6 P) (hant : IsAntipodal P) :
    P.card ≤ 72 := by
  rcases exists_projectiveHalfCode_of_antipodal hP hant with ⟨L, hL, hcard⟩
  have hb := projectiveHalfCode_card_bound (by norm_num) (by norm_num) hL
  omega

theorem antipodal_kissing_dim7_card_le_126 {P : Finset (Fin 7 → ℝ)}
    (hP : IsKissingConfiguration 7 P) (hant : IsAntipodal P) :
    P.card ≤ 126 := by
  rcases exists_projectiveHalfCode_of_antipodal hP hant with ⟨L, hL, hcard⟩
  have hb := projectiveHalfCode_card_bound (by norm_num) (by norm_num) hL
  omega

theorem antipodal_kissing_dim8_card_le_240 {P : Finset (Fin 8 → ℝ)}
    (hP : IsKissingConfiguration 8 P) (hant : IsAntipodal P) :
    P.card ≤ 240 := by
  rcases exists_projectiveHalfCode_of_antipodal hP hant with ⟨L, hL, hcard⟩
  have hb := projectiveHalfCode_card_bound (by norm_num) (by norm_num) hL
  omega

/-! ### 3. Quantitative Near-Antipodal Stability Obstructions (`d = 5, 6, 7, 8`) -/

private lemma threshold_mono_le {ε ε₀ : ℝ} (hε : ε ≤ ε₀) (hε₀ : ε₀ < 2) :
    (1 + ε) / (2 - ε) ≤ (1 + ε₀) / (2 - ε₀) := by
  have h1 : 0 < 2 - ε := by linarith
  have h2 : 0 < 2 - ε₀ := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

private lemma near_dim5_pointwise_up (t : ℝ) (ht_top : t ^ 2 ≤ (8001 / 15999 : ℝ) ^ 2) :
    (if t ^ 2 ≤ 3 / 16 then (0 : ℝ) else 1) - (2 * t) ^ 2 ≤
      (64 / 3) * (t ^ 2 * ((8001 / 15999 : ℝ) ^ 2 - t ^ 2)) := by
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have h4 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
  rw [h4]
  generalize t ^ 2 = u at ht_top ht2_nn ⊢
  split_ifs with h316
  · nlinarith
  · nlinarith

private lemma near_dim5_pointwise_lo (t : ℝ) (ht_top : t ^ 2 ≤ (8001 / 15999 : ℝ) ^ 2) :
    (2 * t) ^ 2 - (if t ^ 2 ≤ 3 / 16 then (0 : ℝ) else 1) ≤
      64 * (t ^ 2 * ((8001 / 15999 : ℝ) ^ 2 - t ^ 2)) +
        4 * ((8001 / 15999 : ℝ) ^ 2 - 1 / 4) := by
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have h4 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
  rw [h4]
  generalize t ^ 2 = u at ht_top ht2_nn ⊢
  split_ifs with h316
  · nlinarith
  · nlinarith

private lemma near_dim5_budget_contradiction (S₄ S₂ Soff sum4 : ℝ) (M : ℤ)
    (hS₄ : 0 ≤ S₄) (hS₂ : 0 ≤ S₂) (_hSoff : 0 ≤ Soff)
    (hbud : S₄ + (6 / ((5 : ℝ) + 4) - (8001 / 15999 : ℝ) ^ 2) * S₂ + Soff =
      21 * (1 - (8001 / 15999 : ℝ) ^ 2) -
        ((3 - ((5 : ℝ) + 2) * (8001 / 15999 : ℝ) ^ 2) / ((5 : ℝ) * ((5 : ℝ) + 2))) * 21 ^ 2)
    (hsum4 : sum4 = 1764 / 5 + 4 * S₂)
    (hup : (M : ℝ) - sum4 ≤ (64 / 3) * Soff)
    (hlo : sum4 - (M : ℝ) ≤ 64 * Soff + 1680 * ((8001 / 15999 : ℝ) ^ 2 - 1 / 4)) :
    False := by
  norm_num at hbud hlo
  have hM_lt : (M : ℝ) < ((353 : ℤ) : ℝ) := by
    rw [Int.cast_ofNat]
    linarith
  have hM_gt : ((352 : ℤ) : ℝ) < (M : ℝ) := by
    rw [Int.cast_ofNat]
    linarith
  have h1 : M < 353 := Int.cast_lt.mp hM_lt
  have h2 : 352 < M := Int.cast_lt.mp hM_gt
  omega

/-- **Dimension-5 quantitative near-antipodal pair cap (`p ≤ 20` for `ε ≤ 1 / 8000`)**:
no kissing configuration `X ⊂ S⁴ ⊂ ℝ⁵` can contain more than `20` distinct unordered pairs
`{x, y} ⊆ X` with `⟨x, y⟩ ≤ -1 + ε` (`0 ≤ ε ≤ 1 / 8000`). -/
theorem near_antipodal_pairs_dim5_le_20 {p : ℕ} {X : Finset (Fin 5 → ℝ)}
    (hX : IsKissingConfiguration 5 X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 8000)
    (x y : Fin p → Fin 5 → ℝ)
    (hx : ∀ i : Fin p, x i ∈ X) (hy : ∀ i : Fin p, y i ∈ X)
    (hnear : ∀ i : Fin p, euclidDot (x i) (y i) ≤ -1 + ε)
    (hdistinct : Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 5 → ℝ)))) :
    p ≤ 20 := by
  by_contra hgt
  have hp21 : 21 ≤ p := by omega
  let emb : Fin 21 ↪ Fin p := Fin.castLEEmb hp21
  rcases near_antipodal_bisectors_projectiveCode hX hε0 (by linarith : ε ≤ 1 / 10)
      (fun i => x (emb i)) (fun i => y (emb i))
      (fun i => hx (emb i)) (fun i => hy (emb i))
      (fun i => hnear (emb i))
      (fun i j hij => emb.injective (hdistinct hij)) with ⟨L, hcard, hL_eps⟩
  have hs_le : (1 + ε) / (2 - ε) ≤ 8001 / 15999 := by
    have hm := threshold_mono_le hε1 (by norm_num : (1 / 8000 : ℝ) < 2)
    have hval : (1 + (1 / 8000 : ℝ)) / (2 - 1 / 8000) = 8001 / 15999 := by norm_num
    rwa [hval] at hm
  have hL : IsProjectiveCode 5 (8001 / 15999) L := hL_eps.mono hs_le
  have hbud := projectiveCode_degree4_budget_eq (by norm_num : 1 ≤ 5) (8001 / 15999) hL.1
  rw [hcard] at hbud
  have hoff_sq_le : ∀ u ∈ L, ∀ v ∈ L.erase u,
      (euclidDot u v) ^ 2 ≤ (8001 / 15999 : ℝ) ^ 2 := by
    intro u hu v hv
    have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    have hvL : v ∈ L := Finset.mem_of_mem_erase hv
    have habs : |euclidDot u v| ≤ 8001 / 15999 := hL.2 u hu v hvL hne
    nlinarith [sq_abs (euclidDot u v), abs_nonneg (euclidDot u v)]
  have hP2 := weighted_sum_P2_eq_sq (by norm_num : 1 ≤ 5) L (fun _ => (1 : ℝ)) id hL.1
  simp only [one_mul, id_eq] at hP2
  have hsum_4sq : (∑ u ∈ L, ∑ v ∈ L, (2 * euclidDot u v) ^ 2) =
      1764 / 5 + 4 * (∑ q : Fin 5 × Fin 5, (∑ u ∈ L, phi2 5 u q) ^ 2) := by
    have hsub : (∑ u ∈ L, ∑ v ∈ L, ((euclidDot u v) ^ 2 - 1 / ((5 : ℕ) : ℝ))) =
        (∑ u ∈ L, ∑ v ∈ L, (euclidDot u v) ^ 2) - 441 / 5 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
    have h4 : (∑ u ∈ L, ∑ v ∈ L, (2 * euclidDot u v) ^ 2) =
        4 * (∑ u ∈ L, ∑ v ∈ L, (euclidDot u v) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  let m : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℤ := fun u v =>
    if u = v then 4 else if (euclidDot u v) ^ 2 ≤ 3 / 16 then 0 else 1
  have hm_cast_off : ∀ u v : Fin 5 → ℝ, u ≠ v →
      (m u v : ℝ) = if (euclidDot u v) ^ 2 ≤ 3 / 16 then (0 : ℝ) else 1 := by
    intro u v hne
    dsimp [m]
    split_ifs <;> simp_all
  have hdiff_up : ((∑ u ∈ L, ∑ v ∈ L, m u v : ℤ) : ℝ) -
      (∑ u ∈ L, ∑ v ∈ L, (2 * euclidDot u v) ^ 2) ≤
      (64 / 3) * (∑ u ∈ L, ∑ v ∈ L.erase u,
        (euclidDot u v) ^ 2 * ((8001 / 15999 : ℝ) ^ 2 - (euclidDot u v) ^ 2)) := by
    push_cast
    simp_rw [← Finset.sum_sub_distrib]
    have hrow : ∀ u ∈ L,
        (∑ v ∈ L, ((m u v : ℝ) - (2 * euclidDot u v) ^ 2)) =
          ∑ v ∈ L.erase u, ((m u v : ℝ) - (2 * euclidDot u v) ^ 2) := by
      intro u hu
      rw [← Finset.add_sum_erase L _ hu]
      have hdiag0 : (m u u : ℝ) - (2 * euclidDot u u) ^ 2 = 0 := by
        dsimp [m]; simp only [↓reduceIte, hL.1 u hu]; norm_num
      rw [hdiag0, zero_add]
    rw [Finset.sum_congr rfl hrow, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [hm_cast_off u v (Finset.ne_of_mem_erase hv).symm]
    exact near_dim5_pointwise_up (euclidDot u v) (hoff_sq_le u hu v hv)
  have hdiff_lo : (∑ u ∈ L, ∑ v ∈ L, (2 * euclidDot u v) ^ 2) -
      ((∑ u ∈ L, ∑ v ∈ L, m u v : ℤ) : ℝ) ≤
      64 * (∑ u ∈ L, ∑ v ∈ L.erase u,
        (euclidDot u v) ^ 2 * ((8001 / 15999 : ℝ) ^ 2 - (euclidDot u v) ^ 2)) +
        1680 * ((8001 / 15999 : ℝ) ^ 2 - 1 / 4) := by
    push_cast
    simp_rw [← Finset.sum_sub_distrib]
    have hrow : ∀ u ∈ L,
        (∑ v ∈ L, ((2 * euclidDot u v) ^ 2 - (m u v : ℝ))) =
          ∑ v ∈ L.erase u, ((2 * euclidDot u v) ^ 2 - (m u v : ℝ)) := by
      intro u hu
      rw [← Finset.add_sum_erase L _ hu]
      have hdiag0 : (2 * euclidDot u u) ^ 2 - (m u u : ℝ) = 0 := by
        dsimp [m]; simp only [↓reduceIte, hL.1 u hu]; norm_num
      rw [hdiag0, zero_add]
    have hcount : (∑ u ∈ L, ∑ _v ∈ L.erase u, (4 * ((8001 / 15999 : ℝ) ^ 2 - 1 / 4))) =
        1680 * ((8001 / 15999 : ℝ) ^ 2 - 1 / 4) := by
      have hinner : ∀ u ∈ L,
          (∑ _v ∈ L.erase u, (4 * ((8001 / 15999 : ℝ) ^ 2 - 1 / 4))) =
            80 * ((8001 / 15999 : ℝ) ^ 2 - 1 / 4) := by
        intro u hu
        rw [Finset.sum_const, Finset.card_erase_of_mem hu, hcard, nsmul_eq_mul]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hrow, ← hcount, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [hm_cast_off u v (Finset.ne_of_mem_erase hv).symm]
    exact near_dim5_pointwise_lo (euclidDot u v) (hoff_sq_le u hu v hv)
  exact near_dim5_budget_contradiction
    (∑ q : Fin 4 → Fin 5, (∑ u ∈ L, phi4 5 u q) ^ 2)
    (∑ q : Fin 5 × Fin 5, (∑ u ∈ L, phi2 5 u q) ^ 2)
    (∑ u ∈ L, ∑ v ∈ L.erase u,
      (euclidDot u v) ^ 2 * ((8001 / 15999 : ℝ) ^ 2 - (euclidDot u v) ^ 2))
    (∑ u ∈ L, ∑ v ∈ L, (2 * euclidDot u v) ^ 2)
    (∑ u ∈ L, ∑ v ∈ L, m u v)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun v hv =>
      mul_nonneg (sq_nonneg _) (by linarith [hoff_sq_le u hu v hv]))
    (by push_cast at hbud; exact hbud)
    hsum_4sq hdiff_up hdiff_lo

/-- **Dimension-6 quantitative near-antipodal pair cap (`p ≤ 36` for `ε ≤ 1 / 190`)**. -/
theorem near_antipodal_pairs_dim6_le_36 {p : ℕ} {X : Finset (Fin 6 → ℝ)}
    (hX : IsKissingConfiguration 6 X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 190)
    (x y : Fin p → Fin 6 → ℝ)
    (hx : ∀ i : Fin p, x i ∈ X) (hy : ∀ i : Fin p, y i ∈ X)
    (hnear : ∀ i : Fin p, euclidDot (x i) (y i) ≤ -1 + ε)
    (hdistinct : Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 6 → ℝ)))) :
    p ≤ 36 := by
  by_contra hgt
  let emb : Fin 37 ↪ Fin p := Fin.castLEEmb (by omega : 37 ≤ p)
  rcases near_antipodal_bisectors_projectiveCode hX hε0 (by linarith : ε ≤ 1 / 10)
      (fun i => x (emb i)) (fun i => y (emb i))
      (fun i => hx (emb i)) (fun i => hy (emb i))
      (fun i => hnear (emb i))
      (fun i j hij => emb.injective (hdistinct hij)) with ⟨L, hcard, hL_eps⟩
  let s₀ : ℝ := 191 / 379
  have hs_le : (1 + ε) / (2 - ε) ≤ s₀ := by
    have hm := threshold_mono_le hε1 (by norm_num : (1 / 190 : ℝ) < 2)
    have hval : (1 + (1 / 190 : ℝ)) / (2 - 1 / 190) = s₀ := by dsimp [s₀]; norm_num
    rwa [hval] at hm
  have hb := projectiveCode_card_bound (by norm_num : 2 ≤ 6)
    (by dsimp [s₀]; norm_num) (by dsimp [s₀]; norm_num) (hL_eps.mono hs_le)
  rw [hcard] at hb
  dsimp [s₀] at hb
  norm_num at hb

/-- **Dimension-7 quantitative near-antipodal pair cap (`p ≤ 63` for `ε ≤ 1 / 525`)**. -/
theorem near_antipodal_pairs_dim7_le_63 {p : ℕ} {X : Finset (Fin 7 → ℝ)}
    (hX : IsKissingConfiguration 7 X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 525)
    (x y : Fin p → Fin 7 → ℝ)
    (hx : ∀ i : Fin p, x i ∈ X) (hy : ∀ i : Fin p, y i ∈ X)
    (hnear : ∀ i : Fin p, euclidDot (x i) (y i) ≤ -1 + ε)
    (hdistinct : Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 7 → ℝ)))) :
    p ≤ 63 := by
  by_contra hgt
  let emb : Fin 64 ↪ Fin p := Fin.castLEEmb (by omega : 64 ≤ p)
  rcases near_antipodal_bisectors_projectiveCode hX hε0 (by linarith : ε ≤ 1 / 10)
      (fun i => x (emb i)) (fun i => y (emb i))
      (fun i => hx (emb i)) (fun i => hy (emb i))
      (fun i => hnear (emb i))
      (fun i j hij => emb.injective (hdistinct hij)) with ⟨L, hcard, hL_eps⟩
  let s₀ : ℝ := 526 / 1049
  have hs_le : (1 + ε) / (2 - ε) ≤ s₀ := by
    have hm := threshold_mono_le hε1 (by norm_num : (1 / 525 : ℝ) < 2)
    have hval : (1 + (1 / 525 : ℝ)) / (2 - 1 / 525) = s₀ := by dsimp [s₀]; norm_num
    rwa [hval] at hm
  have hb := projectiveCode_card_bound (by norm_num : 2 ≤ 7)
    (by dsimp [s₀]; norm_num) (by dsimp [s₀]; norm_num) (hL_eps.mono hs_le)
  rw [hcard] at hb
  dsimp [s₀] at hb
  norm_num at hb

/-- **Dimension-8 quantitative near-antipodal pair cap (`p ≤ 120` for `ε ≤ 1 / 1940`)**. -/
theorem near_antipodal_pairs_dim8_le_120 {p : ℕ} {X : Finset (Fin 8 → ℝ)}
    (hX : IsKissingConfiguration 8 X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 1940)
    (x y : Fin p → Fin 8 → ℝ)
    (hx : ∀ i : Fin p, x i ∈ X) (hy : ∀ i : Fin p, y i ∈ X)
    (hnear : ∀ i : Fin p, euclidDot (x i) (y i) ≤ -1 + ε)
    (hdistinct : Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 8 → ℝ)))) :
    p ≤ 120 := by
  by_contra hgt
  let emb : Fin 121 ↪ Fin p := Fin.castLEEmb (by omega : 121 ≤ p)
  rcases near_antipodal_bisectors_projectiveCode hX hε0 (by linarith : ε ≤ 1 / 10)
      (fun i => x (emb i)) (fun i => y (emb i))
      (fun i => hx (emb i)) (fun i => hy (emb i))
      (fun i => hnear (emb i))
      (fun i j hij => emb.injective (hdistinct hij)) with ⟨L, hcard, hL_eps⟩
  let s₀ : ℝ := 647 / 1293
  have hs_le : (1 + ε) / (2 - ε) ≤ s₀ := by
    have hm := threshold_mono_le hε1 (by norm_num : (1 / 1940 : ℝ) < 2)
    have hval : (1 + (1 / 1940 : ℝ)) / (2 - 1 / 1940) = s₀ := by dsimp [s₀]; norm_num
    rwa [hval] at hm
  have hb := projectiveCode_card_bound (by norm_num : 2 ≤ 8)
    (by dsimp [s₀]; norm_num) (by dsimp [s₀]; norm_num) (hL_eps.mono hs_le)
  rw [hcard] at hb
  dsimp [s₀] at hb
  norm_num at hb

/-! ### 4. Root-System Witnesses (`D₅`, `E₆`, `E₇`, `E₈`) and Exact Antipodal Kissing Numbers -/

private def intDot8 (v w : Fin 8 → ℤ) : ℤ :=
  ∑ i : Fin 8, v i * w i

private lemma intDot8_comm (v w : Fin 8 → ℤ) : intDot8 v w = intDot8 w v := by
  simp only [intDot8, mul_comm]

private lemma mem_typeIIdx_lt {idx : (Fin 8 × Fin 8) × (Bool × Bool)}
    (h : idx ∈ typeIIdx) : idx.1.1 < idx.1.2 := by
  rw [typeIIdx, Finset.mem_product, pairs8, Finset.mem_filter] at h
  exact h.1.2

private lemma mkTypeI_apply_first {idx : (Fin 8 × Fin 8) × (Bool × Bool)} :
    mkTypeI idx idx.1.1 = if idx.2.1 then 2 else -2 := by
  simp [mkTypeI]

private lemma mkTypeI_apply_second {idx : (Fin 8 × Fin 8) × (Bool × Bool)}
    (hlt : idx.1.1 < idx.1.2) :
    mkTypeI idx idx.1.2 = if idx.2.2 then 2 else -2 := by
  have hne : idx.1.2 ≠ idx.1.1 := ne_of_gt hlt
  simp [mkTypeI, hne]

private lemma mkTypeI_eq_zero_iff {idx : (Fin 8 × Fin 8) × (Bool × Bool)}
    (hlt : idx.1.1 < idx.1.2) (k : Fin 8) :
    mkTypeI idx k ≠ 0 ↔ k = idx.1.1 ∨ k = idx.1.2 := by
  unfold mkTypeI
  by_cases h1 : k = idx.1.1
  · subst h1
    cases idx.2.1 <;> simp
  · by_cases h2 : k = idx.1.2
    · subst h2
      have hne : idx.1.2 ≠ idx.1.1 := ne_of_gt hlt
      cases idx.2.2 <;> simp [hne]
    · simp [h1, h2]

private lemma injOn_mkTypeI : Set.InjOn mkTypeI ↑typeIIdx := by
  intro a ha b hb hab
  have ha_lt := mem_typeIIdx_lt ha
  have hb_lt := mem_typeIIdx_lt hb
  have hsupp : ∀ k : Fin 8, (k = a.1.1 ∨ k = a.1.2) ↔ (k = b.1.1 ∨ k = b.1.2) := by
    intro k
    rw [← mkTypeI_eq_zero_iff ha_lt k, ← mkTypeI_eq_zero_iff hb_lt k, hab]
  have ha1 : a.1.1 = b.1.1 ∨ a.1.1 = b.1.2 := (hsupp a.1.1).mp (Or.inl rfl)
  have ha2 : a.1.2 = b.1.1 ∨ a.1.2 = b.1.2 := (hsupp a.1.2).mp (Or.inr rfl)
  have hb1 : b.1.1 = a.1.1 ∨ b.1.1 = a.1.2 := (hsupp b.1.1).mpr (Or.inl rfl)
  have hp1 : a.1.1 = b.1.1 := by
    rcases ha1 with h | h
    · exact h
    · rcases hb1 with h' | h'
      · exact h'.symm
      · exfalso; exact lt_asymm ha_lt (h ▸ h' ▸ hb_lt)
  have hp2 : a.1.2 = b.1.2 := by
    rcases ha2 with h | h
    · exfalso; exact lt_irrefl a.1.1 (lt_of_lt_of_eq ha_lt (h.trans hp1.symm))
    · exact h
  have hs1 : a.2.1 = b.2.1 := by
    have hval := congrFun hab a.1.1
    rw [mkTypeI_apply_first, hp1, mkTypeI_apply_first] at hval
    cases h1 : a.2.1 <;> cases h2 : b.2.1 <;> simp [h1, h2] at hval ⊢
  have hs2 : a.2.2 = b.2.2 := by
    have hval := congrFun hab a.1.2
    rw [mkTypeI_apply_second ha_lt, hp2, mkTypeI_apply_second hb_lt] at hval
    cases h1 : a.2.2 <;> cases h2 : b.2.2 <;> simp [h1, h2] at hval ⊢
  exact Prod.ext (Prod.ext hp1 hp2) (Prod.ext hs1 hs2)

private lemma signOfBool_sq (b : Bool) : signOfBool b * signOfBool b = 1 := by
  cases b <;> rfl

private lemma signOfBool_not (b : Bool) : signOfBool (!b) = -signOfBool b := by
  cases b <;> rfl

private lemma signOfBool_pm (b : Bool) : signOfBool b = 1 ∨ signOfBool b = -1 := by
  cases b <;> simp [signOfBool]

private lemma mkTypeII_pm (s : Fin 7 → Bool) (i : Fin 8) :
    mkTypeII s i = 1 ∨ mkTypeII s i = -1 := by
  refine Fin.cases ?_ ?_ i
  · simp only [mkTypeII, Fin.cons_zero]
    have hsq : (∏ j : Fin 7, signOfBool (s j)) * (∏ j : Fin 7, signOfBool (s j)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => signOfBool_sq (s j)
    have h0 : (∏ j : Fin 7, signOfBool (s j) - 1) * (∏ j : Fin 7, signOfBool (s j) + 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp h0 with h1 | hm1
    · left; omega
    · right; omega
  · intro j
    simp only [mkTypeII, Fin.cons_succ]
    exact signOfBool_pm (s j)

private lemma mkTypeII_prod (s : Fin 7 → Bool) :
    (∏ i : Fin 8, mkTypeII s i) = 1 := by
  rw [Fin.prod_univ_succ]
  simp only [mkTypeII, Fin.cons_zero, Fin.cons_succ]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => signOfBool_sq (s j)

private lemma mkTypeII_neg (s : Fin 7 → Bool) :
    -mkTypeII s = mkTypeII (fun j => !s j) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [Pi.neg_apply, mkTypeII, Fin.cons_zero]
    simp_rw [signOfBool_not]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    ring
  · intro j
    simp only [Pi.neg_apply, mkTypeII, Fin.cons_succ]
    exact (signOfBool_not (s j)).symm

private lemma inj_mkTypeII : Function.Injective mkTypeII := by
  intro s1 s2 h
  ext j
  have hj := congrFun h j.succ
  simp only [mkTypeII, Fin.cons_succ, signOfBool] at hj
  cases h1 : s1 j <;> cases h2 : s2 j <;> simp [h1, h2] at hj ⊢

private lemma mkTypeI_ne_mkTypeII (idx : (Fin 8 × Fin 8) × (Bool × Bool)) (s : Fin 7 → Bool) :
    mkTypeI idx ≠ mkTypeII s := by
  intro h
  have h1 := congrFun h 1
  dsimp [mkTypeI] at h1
  rcases mkTypeII_pm s 1 with hp | hm
  · rw [hp] at h1; split_ifs at h1 <;> omega
  · rw [hm] at h1; split_ifs at h1 <;> omega

private lemma intDot8_typeI_with_any {idx : (Fin 8 × Fin 8) × (Bool × Bool)}
    (hlt : idx.1.1 < idx.1.2) (w : Fin 8 → ℤ) :
    intDot8 (mkTypeI idx) w =
      mkTypeI idx idx.1.1 * w idx.1.1 + mkTypeI idx idx.1.2 * w idx.1.2 := by
  unfold intDot8
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx.1.1)]
  have hmem2 : idx.1.2 ∈ (Finset.univ : Finset (Fin 8)).erase idx.1.1 :=
    Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem2]
  have hrest0 : (∑ k ∈ (Finset.univ.erase idx.1.1).erase idx.1.2, mkTypeI idx k * w k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk2 : k ≠ idx.1.2 := (Finset.mem_erase.mp hk).1
    have hk1 : k ≠ idx.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [mkTypeI, hk1, hk2]
  rw [hrest0, add_zero]

private lemma intDot8_typeI_self {idx : (Fin 8 × Fin 8) × (Bool × Bool)}
    (h : idx ∈ typeIIdx) :
    intDot8 (mkTypeI idx) (mkTypeI idx) = 8 := by
  have hlt := mem_typeIIdx_lt h
  rw [intDot8_typeI_with_any hlt, mkTypeI_apply_first, mkTypeI_apply_second hlt]
  cases idx.2.1 <;> cases idx.2.2 <;> norm_num

private lemma abs_mkTypeI_le_two (idx : (Fin 8 × Fin 8) × (Bool × Bool)) (k : Fin 8) :
    -2 ≤ mkTypeI idx k ∧ mkTypeI idx k ≤ 2 := by
  dsimp [mkTypeI]; split_ifs <;> omega

private lemma intDot8_typeI_typeI_le {a b : (Fin 8 × Fin 8) × (Bool × Bool)}
    (ha : a ∈ typeIIdx) (hb : b ∈ typeIIdx) (hne : a ≠ b) :
    intDot8 (mkTypeI a) (mkTypeI b) ≤ 4 := by
  have ha_lt := mem_typeIIdx_lt ha
  have hb_lt := mem_typeIIdx_lt hb
  rw [intDot8_typeI_with_any ha_lt]
  by_cases hp : a.1 = b.1
  · have hs_ne : a.2 ≠ b.2 := fun hs => hne (Prod.ext hp hs)
    have hp1 : a.1.1 = b.1.1 := congrArg Prod.fst hp
    have hp2 : a.1.2 = b.1.2 := congrArg Prod.snd hp
    rw [mkTypeI_apply_first, mkTypeI_apply_second ha_lt, hp1, hp2,
      mkTypeI_apply_first, mkTypeI_apply_second hb_lt]
    rcases a with ⟨pa, sa1, sa2⟩
    rcases b with ⟨pb, sb1, sb2⟩
    cases sa1 <;> cases sa2 <;> cases sb1 <;> cases sb2 <;> simp at hs_ne ⊢
  · by_cases h1 : mkTypeI b a.1.1 = 0
    · rw [h1, mul_zero, zero_add]
      have ha2 := abs_mkTypeI_le_two a a.1.2
      have hb2 := abs_mkTypeI_le_two b a.1.2
      nlinarith
    · by_cases h2 : mkTypeI b a.1.2 = 0
      · rw [h2, mul_zero, add_zero]
        have ha1 := abs_mkTypeI_le_two a a.1.1
        have hb1 := abs_mkTypeI_le_two b a.1.1
        nlinarith
      · exfalso
        have hm1 := (mkTypeI_eq_zero_iff hb_lt a.1.1).mp h1
        have hm2 := (mkTypeI_eq_zero_iff hb_lt a.1.2).mp h2
        have hfst : a.1.1 = b.1.1 := by
          rcases hm1 with h | h
          · exact h
          · rcases hm2 with h' | h'
            · exfalso; exact lt_asymm ha_lt (h ▸ h' ▸ hb_lt)
            · exfalso; exact ne_of_lt ha_lt (h.trans h'.symm)
        have hsnd : a.1.2 = b.1.2 := by
          rcases hm2 with h | h
          · exfalso; exact lt_irrefl a.1.1 (lt_of_lt_of_eq ha_lt (h.trans hfst.symm))
          · exact h
        exact hp (Prod.ext hfst hsnd)

private lemma intDot8_typeI_typeII_le {idx : (Fin 8 × Fin 8) × (Bool × Bool)}
    (h : idx ∈ typeIIdx) (s : Fin 7 → Bool) :
    intDot8 (mkTypeI idx) (mkTypeII s) ≤ 4 := by
  have hlt := mem_typeIIdx_lt h
  rw [intDot8_typeI_with_any hlt]
  have ha1 := abs_mkTypeI_le_two idx idx.1.1
  have ha2 := abs_mkTypeI_le_two idx idx.1.2
  have hb1 : -1 ≤ mkTypeII s idx.1.1 ∧ mkTypeII s idx.1.1 ≤ 1 := by
    rcases mkTypeII_pm s idx.1.1 with h1 | hm1 <;> omega
  have hb2 : -1 ≤ mkTypeII s idx.1.2 ∧ mkTypeII s idx.1.2 ≤ 1 := by
    rcases mkTypeII_pm s idx.1.2 with h1 | hm1 <;> omega
  nlinarith

private lemma intDot8_typeII_self (s : Fin 7 → Bool) :
    intDot8 (mkTypeII s) (mkTypeII s) = 8 := by
  unfold intDot8
  have hsq : ∀ i : Fin 8, mkTypeII s i * mkTypeII s i = 1 := by
    intro i
    rcases mkTypeII_pm s i with hp | hm
    · rw [hp]; norm_num
    · rw [hm]; norm_num
  simp [hsq]

private lemma intDot8_typeII_typeII_le {s1 s2 : Fin 7 → Bool} (hne : s1 ≠ s2) :
    intDot8 (mkTypeII s1) (mkTypeII s2) ≤ 4 := by
  have hv_ne : mkTypeII s1 ≠ mkTypeII s2 := fun h => hne (inj_mkTypeII h)
  have hex1 : ∃ i₀ : Fin 8, mkTypeII s1 i₀ ≠ mkTypeII s2 i₀ := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  rcases hex1 with ⟨i₀, hi₀⟩
  have hval_diff : ∀ i : Fin 8, mkTypeII s1 i ≠ mkTypeII s2 i →
      mkTypeII s1 i * mkTypeII s2 i = -1 := by
    intro i hi
    rcases mkTypeII_pm s1 i with h1 | h1 <;> rcases mkTypeII_pm s2 i with h2 | h2 <;>
      rw [h1, h2] at hi ⊢ <;> first | exact False.elim (hi rfl) | norm_num
  have hval_eq : ∀ i : Fin 8, mkTypeII s1 i = mkTypeII s2 i →
      mkTypeII s1 i * mkTypeII s2 i = 1 := by
    intro i hi
    rcases mkTypeII_pm s1 i with h1 | h1
    · rw [← hi, h1]; norm_num
    · rw [← hi, h1]; norm_num
  have hex2 : ∃ i₁ ∈ (Finset.univ : Finset (Fin 8)).erase i₀,
      mkTypeII s1 i₁ ≠ mkTypeII s2 i₁ := by
    by_contra hnone
    push Not at hnone
    have hprod1 : (∏ i : Fin 8, mkTypeII s1 i * mkTypeII s2 i) = 1 := by
      rw [Finset.prod_mul_distrib, mkTypeII_prod s1, mkTypeII_prod s2, mul_one]
    have hprod_m1 : (∏ i : Fin 8, mkTypeII s1 i * mkTypeII s2 i) = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      rw [hval_diff i₀ hi₀]
      have hrest : (∏ i ∈ Finset.univ.erase i₀, mkTypeII s1 i * mkTypeII s2 i) = 1 :=
        Finset.prod_eq_one fun i hi => hval_eq i (hnone i hi)
      rw [hrest, mul_one]
    omega
  rcases hex2 with ⟨i₁, hi₁_mem, hi₁⟩
  unfold intDot8
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  rw [← Finset.add_sum_erase _ _ hi₁_mem]
  rw [hval_diff i₀ hi₀, hval_diff i₁ hi₁]
  have hrest_le : (∑ i ∈ (Finset.univ.erase i₀).erase i₁,
      mkTypeII s1 i * mkTypeII s2 i) ≤ 6 := by
    have hle1 : ∀ i ∈ (Finset.univ.erase i₀).erase i₁,
        mkTypeII s1 i * mkTypeII s2 i ≤ (1 : ℤ) := by
      intro i _
      rcases mkTypeII_pm s1 i with h1 | h1 <;> rcases mkTypeII_pm s2 i with h2 | h2 <;>
        rw [h1, h2] <;> omega
    calc
      (∑ i ∈ (Finset.univ.erase i₀).erase i₁, mkTypeII s1 i * mkTypeII s2 i)
          ≤ ∑ _i ∈ (Finset.univ.erase i₀).erase i₁, (1 : ℤ) := Finset.sum_le_sum hle1
      _ = (((Finset.univ.erase i₀).erase i₁).card : ℤ) := by simp
      _ = 6 := by
            rw [Finset.card_erase_of_mem hi₁_mem,
              Finset.card_erase_of_mem (Finset.mem_univ i₀)]
            norm_num
  omega

private def e8IntSet : Finset (Fin 8 → ℤ) :=
  typeIIdx.image mkTypeI ∪ (Finset.univ : Finset (Fin 7 → Bool)).image mkTypeII

private def e7IntSet : Finset (Fin 8 → ℤ) :=
  typeIIdxE7.image mkTypeI ∪
    (Finset.univ : Finset (Fin 6 → Bool)).image (fun s => mkTypeII (liftE7 s))

private def e6IntSet : Finset (Fin 8 → ℤ) :=
  typeIIdxE6.image mkTypeI ∪
    (Finset.univ : Finset (Fin 5 → Bool)).image (fun s => mkTypeII (liftE6 s))

private def d5IntSet : Finset (Fin 8 → ℤ) :=
  typeIIdxD5.image mkTypeI

private lemma neg_mkTypeI_eq (idx : (Fin 8 × Fin 8) × (Bool × Bool)) :
    -mkTypeI idx = mkTypeI (idx.1, (!idx.2.1, !idx.2.2)) := by
  ext k
  rcases idx with ⟨pair, s1, s2⟩
  cases s1 <;> cases s2 <;> dsimp [mkTypeI] <;> split_ifs <;> rfl

private lemma e8IntSet_props :
    e8IntSet.card = 240 ∧
    (∀ v ∈ e8IntSet, intDot8 v v = 8) ∧
    (∀ v ∈ e8IntSet, ∀ w ∈ e8IntSet, v ≠ w → intDot8 v w ≤ 4) ∧
    (∀ v ∈ e8IntSet, -v ∈ e8IntSet) := by
  have hdisj : Disjoint (typeIIdx.image mkTypeI)
      ((Finset.univ : Finset (Fin 7 → Bool)).image mkTypeII) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨idx, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨s, _, hsEq⟩
    exact mkTypeI_ne_mkTypeII idx s hsEq.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e8IntSet, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn injOn_mkTypeI,
      Finset.card_image_of_injective _ inj_mkTypeII,
      card_typeIIdx, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  · intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨idx, hidx, rfl⟩
      exact intDot8_typeI_self hidx
    · rcases Finset.mem_image.mp hv2 with ⟨s, _, rfl⟩
      exact intDot8_typeII_self s
  · intro v hv w hw hne
    rcases Finset.mem_union.mp hv with hv1 | hv2 <;>
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · rcases Finset.mem_image.mp hv1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hw1 with ⟨b, hb, rfl⟩
      exact intDot8_typeI_typeI_le ha hb fun h => hne (congrArg mkTypeI h)
    · rcases Finset.mem_image.mp hv1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨s, _, rfl⟩
      exact intDot8_typeI_typeII_le ha s
    · rcases Finset.mem_image.mp hv2 with ⟨s, _, rfl⟩
      rcases Finset.mem_image.mp hw1 with ⟨a, ha, rfl⟩
      rw [intDot8_comm]
      exact intDot8_typeI_typeII_le ha s
    · rcases Finset.mem_image.mp hv2 with ⟨s1, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨s2, _, rfl⟩
      exact intDot8_typeII_typeII_le fun h => hne (congrArg mkTypeII h)
  · intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨idx, hidx, rfl⟩
      rw [neg_mkTypeI_eq]
      refine Finset.mem_union_left _ (Finset.mem_image_of_mem mkTypeI ?_)
      rw [typeIIdx, Finset.mem_product] at hidx ⊢
      exact ⟨hidx.1, Finset.mem_univ _⟩
    · rcases Finset.mem_image.mp hv2 with ⟨s, _, rfl⟩
      rw [mkTypeII_neg]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem mkTypeII (Finset.mem_univ _))

private lemma kissing_of_intSubslice {d : ℕ} (S : Finset (Fin 8 → ℤ))
    (hS_sub : S ⊆ e8IntSet) (hS_neg : ∀ v ∈ S, -v ∈ S)
    (Ψ : (Fin 8 → ℤ) → (Fin d → ℝ))
    (hΨ_neg : ∀ v ∈ S, Ψ (-v) = -Ψ v)
    (hΨ_dot : ∀ v ∈ S, ∀ w ∈ S, euclidDot (Ψ v) (Ψ w) = (1 / 8 : ℝ) * (intDot8 v w : ℝ)) :
    (S.image Ψ).card = S.card ∧
      IsKissingConfiguration d (S.image Ψ) ∧
      IsAntipodal (S.image Ψ) := by
  have he8 := e8IntSet_props
  have hunit : ∀ v ∈ S, euclidDot (Ψ v) (Ψ v) = 1 := by
    intro v hv
    rw [hΨ_dot v hv v hv, he8.2.1 v (hS_sub hv)]
    norm_num
  have hpair : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → euclidDot (Ψ v) (Ψ w) ≤ 1 / 2 := by
    intro v hv w hw hne
    rw [hΨ_dot v hv w hw]
    have hle : (intDot8 v w : ℝ) ≤ 4 := by
      exact_mod_cast he8.2.2.1 v (hS_sub hv) w (hS_sub hw) hne
    linarith
  have hinj : Set.InjOn Ψ ↑S := by
    intro v hv w hw hEq
    by_contra hne
    have hp := hpair v hv w hw hne
    rw [hEq, hunit w hw] at hp
    norm_num at hp
  refine ⟨Finset.card_image_of_injOn hinj, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    exact hunit v hv
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    exact hpair v hv w hw fun h => hne (congrArg Ψ h)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rw [← hΨ_neg v hv]
    exact Finset.mem_image_of_mem Ψ (hS_neg v hv)

private lemma scale1_mul (a b : ℝ) :
    ((1 / (2 * Real.sqrt 2)) * a) * ((1 / (2 * Real.sqrt 2)) * b) = (1 / 8) * (a * b) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  rw [hsq2]
  ring

private lemma scale3_mul (a b : ℝ) :
    ((Real.sqrt 3 / (2 * Real.sqrt 2)) * a) * ((Real.sqrt 3 / (2 * Real.sqrt 2)) * b) =
      (3 / 8) * (a * b) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  rw [hsq2, hsq3]
  ring

private lemma scale2_mul (a b : ℝ) :
    ((1 / 2 : ℝ) * a) * ((1 / 2 : ℝ) * b) = (2 / 8) * (a * b) := by
  ring

private def d5Proj (v : Fin 8 → ℤ) (i : Fin 5) : ℝ :=
  (1 / (2 * Real.sqrt 2)) * (v (Fin.castAdd 3 i) : ℝ)

private def e6Proj (v : Fin 8 → ℤ) (i : Fin 6) : ℝ :=
  if i = 5 then (Real.sqrt 3 / (2 * Real.sqrt 2)) * (v 5 : ℝ)
  else (1 / (2 * Real.sqrt 2)) * (v (Fin.castAdd 2 i) : ℝ)

private def e7Proj (v : Fin 8 → ℤ) (i : Fin 7) : ℝ :=
  if i = 6 then (1 / 2) * (v 6 : ℝ)
  else (1 / (2 * Real.sqrt 2)) * (v (Fin.castAdd 1 i) : ℝ)

private def e8Proj (v : Fin 8 → ℤ) (i : Fin 8) : ℝ :=
  (1 / (2 * Real.sqrt 2)) * (v i : ℝ)

/-- Explicit `40`-point antipodal `D₅` kissing configuration in `ℝ⁵`. -/
def d5KissingConfig : Finset (Fin 5 → ℝ) :=
  d5IntSet.image d5Proj

/-- Explicit `72`-point antipodal `E₆` kissing configuration in `ℝ⁶`. -/
def e6KissingConfig : Finset (Fin 6 → ℝ) :=
  e6IntSet.image e6Proj

/-- Explicit `126`-point antipodal `E₇` kissing configuration in `ℝ⁷`. -/
def e7KissingConfig : Finset (Fin 7 → ℝ) :=
  e7IntSet.image e7Proj

/-- Explicit `240`-point antipodal `E₈` kissing configuration in `ℝ⁸`. -/
def e8KissingConfig : Finset (Fin 8 → ℝ) :=
  e8IntSet.image e8Proj

theorem d5KissingConfig_spec :
    d5KissingConfig.card = 40 ∧
      IsKissingConfiguration 5 d5KissingConfig ∧
      IsAntipodal d5KissingConfig := by
  have hsub : d5IntSet ⊆ e8IntSet := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨idx, hidx, rfl⟩
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem mkTypeI (Finset.mem_of_mem_filter idx hidx))
  have hzero : ∀ v ∈ d5IntSet, v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨idx, hidx, rfl⟩
    exact (Finset.mem_filter.mp hidx).2
  have hneg : ∀ v ∈ d5IntSet, -v ∈ d5IntSet := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨idx, hidx, rfl⟩
    have hmem := Finset.mem_filter.mp hidx
    rw [neg_mkTypeI_eq]
    refine Finset.mem_image_of_mem mkTypeI (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · rw [typeIIdx, Finset.mem_product] at hmem ⊢
      exact ⟨hmem.1.1, Finset.mem_univ _⟩
    · rw [← neg_mkTypeI_eq]
      simp [hmem.2.1, hmem.2.2.1, hmem.2.2.2]
  have hcard_d5 : d5IntSet.card = 40 := by
    have hinj : Set.InjOn mkTypeI ↑typeIIdxD5 :=
      injOn_mkTypeI.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [d5IntSet, Finset.card_image_of_injOn hinj, card_typeIIdxD5]
  have hmain := kissing_of_intSubslice d5IntSet hsub hneg d5Proj
    (fun v _ => by ext i; dsimp [d5Proj]; simp)
    (fun v hv w hw => by
      rcases hzero v hv with ⟨hv5, hv6, hv7⟩
      rcases hzero w hw with ⟨hw5, hw6, hw7⟩
      unfold euclidDot intDot8 d5Proj
      rw [Fin.sum_univ_five, Fin.sum_univ_eight]
      change _ = (1 / 8 : ℝ) * ↑(v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 +
        v 4 * w 4 + v 5 * w 5 + v 6 * w 6 + v 7 * w 7)
      repeat' rw [scale1_mul]
      rw [hv5, hv6, hv7, hw5, hw6, hw7]
      push_cast
      ring)
  unfold d5KissingConfig
  rwa [hcard_d5] at hmain

theorem e6KissingConfig_spec :
    e6KissingConfig.card = 72 ∧
      IsKissingConfiguration 6 e6KissingConfig ∧
      IsAntipodal e6KissingConfig := by
  have hsub : e6IntSet ⊆ e8IntSet := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨idx, hidx, rfl⟩
      exact Finset.mem_union_left _
        (Finset.mem_image_of_mem mkTypeI (Finset.mem_of_mem_filter idx hidx))
    · rcases Finset.mem_image.mp hv2 with ⟨s, _, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem mkTypeII (Finset.mem_univ _))
  have heq567 : ∀ v ∈ e6IntSet, v 5 = v 6 ∧ v 6 = v 7 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨idx, hidx, rfl⟩
      exact (Finset.mem_filter.mp hidx).2
    · rcases Finset.mem_image.mp hv2 with ⟨s, _, rfl⟩
      exact ⟨rfl, rfl⟩
  have hneg : ∀ v ∈ e6IntSet, -v ∈ e6IntSet := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨idx, hidx, rfl⟩
      have hmem := Finset.mem_filter.mp hidx
      rw [neg_mkTypeI_eq]
      refine Finset.mem_union_left _
        (Finset.mem_image_of_mem mkTypeI (Finset.mem_filter.mpr ⟨?_, ?_⟩))
      · rw [typeIIdx, Finset.mem_product] at hmem ⊢
        exact ⟨hmem.1.1, Finset.mem_univ _⟩
      · rw [← neg_mkTypeI_eq]; simp [hmem.2.1, hmem.2.2]
    · rcases Finset.mem_image.mp hv2 with ⟨s, _, rfl⟩
      rw [mkTypeII_neg]
      have hlift : (fun j : Fin 7 => !liftE6 s j) = liftE6 (fun i : Fin 5 => !s i) := by
        ext j; dsimp [liftE6]; split_ifs <;> rfl
      rw [hlift]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun t => mkTypeII (liftE6 t)) (Finset.mem_univ _))
  have hinj_lift6 : Function.Injective (fun s : Fin 5 → Bool => mkTypeII (liftE6 s)) := by
    intro s1 s2 h
    have hl := inj_mkTypeII h
    ext i
    have hi := congrFun hl ⟨i.1, by omega⟩
    dsimp [liftE6] at hi
    simp [i.2] at hi
    exact hi
  have hcard_e6 : e6IntSet.card = 72 := by
    have hdisj : Disjoint (typeIIdxE6.image mkTypeI)
        ((Finset.univ : Finset (Fin 5 → Bool)).image (fun s => mkTypeII (liftE6 s))) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨idx, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨s, _, hsEq⟩
      exact mkTypeI_ne_mkTypeII idx (liftE6 s) hsEq.symm
    have hinjI : Set.InjOn mkTypeI ↑typeIIdxE6 :=
      injOn_mkTypeI.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [e6IntSet, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinjI,
      Finset.card_image_of_injective _ hinj_lift6,
      card_typeIIdxE6, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hmain := kissing_of_intSubslice e6IntSet hsub hneg e6Proj
    (fun v _ => by ext i; dsimp [e6Proj]; split_ifs <;> simp)
    (fun v hv w hw => by
      rcases heq567 v hv with ⟨hv56, hv67⟩
      rcases heq567 w hw with ⟨hw56, hw67⟩
      unfold euclidDot intDot8 e6Proj
      rw [Fin.sum_univ_six, Fin.sum_univ_eight]
      change ((1 / (2 * Real.sqrt 2)) * (v 0 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 0 : ℝ)) +
          ((1 / (2 * Real.sqrt 2)) * (v 1 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 1 : ℝ)) +
          ((1 / (2 * Real.sqrt 2)) * (v 2 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 2 : ℝ)) +
          ((1 / (2 * Real.sqrt 2)) * (v 3 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 3 : ℝ)) +
          ((1 / (2 * Real.sqrt 2)) * (v 4 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 4 : ℝ)) +
          ((Real.sqrt 3 / (2 * Real.sqrt 2)) * (v 5 : ℝ)) *
            ((Real.sqrt 3 / (2 * Real.sqrt 2)) * (w 5 : ℝ)) =
        (1 / 8 : ℝ) * ↑(v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 +
          v 4 * w 4 + v 5 * w 5 + v 6 * w 6 + v 7 * w 7)
      repeat' rw [scale1_mul]
      rw [scale3_mul, ← hv67, ← hv56, ← hw67, ← hw56]
      push_cast
      ring)
  unfold e6KissingConfig
  rwa [hcard_e6] at hmain

theorem e7KissingConfig_spec :
    e7KissingConfig.card = 126 ∧
      IsKissingConfiguration 7 e7KissingConfig ∧
      IsAntipodal e7KissingConfig := by
  have hsub : e7IntSet ⊆ e8IntSet := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨idx, hidx, rfl⟩
      exact Finset.mem_union_left _
        (Finset.mem_image_of_mem mkTypeI (Finset.mem_of_mem_filter idx hidx))
    · rcases Finset.mem_image.mp hv2 with ⟨s, _, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem mkTypeII (Finset.mem_univ _))
  have heq67 : ∀ v ∈ e7IntSet, v 6 = v 7 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨idx, hidx, rfl⟩
      exact (Finset.mem_filter.mp hidx).2
    · rcases Finset.mem_image.mp hv2 with ⟨s, _, rfl⟩
      rfl
  have hneg : ∀ v ∈ e7IntSet, -v ∈ e7IntSet := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨idx, hidx, rfl⟩
      have hmem := Finset.mem_filter.mp hidx
      rw [neg_mkTypeI_eq]
      refine Finset.mem_union_left _
        (Finset.mem_image_of_mem mkTypeI (Finset.mem_filter.mpr ⟨?_, ?_⟩))
      · rw [typeIIdx, Finset.mem_product] at hmem ⊢
        exact ⟨hmem.1.1, Finset.mem_univ _⟩
      · rw [← neg_mkTypeI_eq]; simp [hmem.2]
    · rcases Finset.mem_image.mp hv2 with ⟨s, _, rfl⟩
      rw [mkTypeII_neg]
      have hlift : (fun j : Fin 7 => !liftE7 s j) = liftE7 (fun i : Fin 6 => !s i) := by
        ext j; dsimp [liftE7]; split_ifs <;> rfl
      rw [hlift]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun t => mkTypeII (liftE7 t)) (Finset.mem_univ _))
  have hinj_lift7 : Function.Injective (fun s : Fin 6 → Bool => mkTypeII (liftE7 s)) := by
    intro s1 s2 h
    have hl := inj_mkTypeII h
    ext i
    have hi := congrFun hl ⟨i.1, by omega⟩
    dsimp [liftE7] at hi
    simp [i.2] at hi
    exact hi
  have hcard_e7 : e7IntSet.card = 126 := by
    have hdisj : Disjoint (typeIIdxE7.image mkTypeI)
        ((Finset.univ : Finset (Fin 6 → Bool)).image (fun s => mkTypeII (liftE7 s))) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨idx, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨s, _, hsEq⟩
      exact mkTypeI_ne_mkTypeII idx (liftE7 s) hsEq.symm
    have hinjI : Set.InjOn mkTypeI ↑typeIIdxE7 :=
      injOn_mkTypeI.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [e7IntSet, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinjI,
      Finset.card_image_of_injective _ hinj_lift7,
      card_typeIIdxE7, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hmain := kissing_of_intSubslice e7IntSet hsub hneg e7Proj
    (fun v _ => by ext i; dsimp [e7Proj]; split_ifs <;> simp)
    (fun v hv w hw => by
      have hv67 := heq67 v hv
      have hw67 := heq67 w hw
      unfold euclidDot intDot8 e7Proj
      rw [Fin.sum_univ_seven, Fin.sum_univ_eight]
      change ((1 / (2 * Real.sqrt 2)) * (v 0 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 0 : ℝ)) +
          ((1 / (2 * Real.sqrt 2)) * (v 1 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 1 : ℝ)) +
          ((1 / (2 * Real.sqrt 2)) * (v 2 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 2 : ℝ)) +
          ((1 / (2 * Real.sqrt 2)) * (v 3 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 3 : ℝ)) +
          ((1 / (2 * Real.sqrt 2)) * (v 4 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 4 : ℝ)) +
          ((1 / (2 * Real.sqrt 2)) * (v 5 : ℝ)) * ((1 / (2 * Real.sqrt 2)) * (w 5 : ℝ)) +
          ((1 / 2 : ℝ) * (v 6 : ℝ)) * ((1 / 2 : ℝ) * (w 6 : ℝ)) =
        (1 / 8 : ℝ) * ↑(v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 +
          v 4 * w 4 + v 5 * w 5 + v 6 * w 6 + v 7 * w 7)
      repeat' rw [scale1_mul]
      rw [scale2_mul, ← hv67, ← hw67]
      push_cast
      ring)
  unfold e7KissingConfig
  rwa [hcard_e7] at hmain

theorem e8KissingConfig_spec :
    e8KissingConfig.card = 240 ∧
      IsKissingConfiguration 8 e8KissingConfig ∧
      IsAntipodal e8KissingConfig := by
  have he8 := e8IntSet_props
  have hmain := kissing_of_intSubslice e8IntSet (Finset.Subset.refl _) he8.2.2.2 e8Proj
    (fun v _ => by ext i; dsimp [e8Proj]; simp)
    (fun v _ w _ => by
      unfold euclidDot intDot8 e8Proj
      rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
      change _ = (1 / 8 : ℝ) * ↑(v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 +
        v 4 * w 4 + v 5 * w 5 + v 6 * w 6 + v 7 * w 7)
      repeat' rw [scale1_mul]
      push_cast
      ring)
  unfold e8KissingConfig
  rwa [he8.1] at hmain

/-- **Exact antipodal kissing number in dimension 5 (`τ_ant(5) = 40`)**. -/
theorem exact_antipodal_kissing_dim5 :
    (∀ P : Finset (Fin 5 → ℝ), IsKissingConfiguration 5 P → IsAntipodal P → P.card ≤ 40) ∧
    (∃ P : Finset (Fin 5 → ℝ),
      IsKissingConfiguration 5 P ∧ IsAntipodal P ∧ P.card = 40) :=
  ⟨fun _ hP hant => antipodal_kissing_dim5_card_le_40 hP hant,
   d5KissingConfig, d5KissingConfig_spec.2.1, d5KissingConfig_spec.2.2, d5KissingConfig_spec.1⟩

/-- **Exact antipodal kissing number in dimension 6 (`τ_ant(6) = 72`)**. -/
theorem exact_antipodal_kissing_dim6 :
    (∀ P : Finset (Fin 6 → ℝ), IsKissingConfiguration 6 P → IsAntipodal P → P.card ≤ 72) ∧
    (∃ P : Finset (Fin 6 → ℝ),
      IsKissingConfiguration 6 P ∧ IsAntipodal P ∧ P.card = 72) :=
  ⟨fun _ hP hant => antipodal_kissing_dim6_card_le_72 hP hant,
   e6KissingConfig, e6KissingConfig_spec.2.1, e6KissingConfig_spec.2.2, e6KissingConfig_spec.1⟩

/-- **Exact antipodal kissing number in dimension 7 (`τ_ant(7) = 126`)**. -/
theorem exact_antipodal_kissing_dim7 :
    (∀ P : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 P → IsAntipodal P → P.card ≤ 126) ∧
    (∃ P : Finset (Fin 7 → ℝ),
      IsKissingConfiguration 7 P ∧ IsAntipodal P ∧ P.card = 126) :=
  ⟨fun _ hP hant => antipodal_kissing_dim7_card_le_126 hP hant,
   e7KissingConfig, e7KissingConfig_spec.2.1, e7KissingConfig_spec.2.2, e7KissingConfig_spec.1⟩

/-- **Exact antipodal kissing number in dimension 8 (`τ_ant(8) = 240`)**. -/
theorem exact_antipodal_kissing_dim8 :
    (∀ P : Finset (Fin 8 → ℝ), IsKissingConfiguration 8 P → IsAntipodal P → P.card ≤ 240) ∧
    (∃ P : Finset (Fin 8 → ℝ),
      IsKissingConfiguration 8 P ∧ IsAntipodal P ∧ P.card = 240) :=
  ⟨fun _ hP hant => antipodal_kissing_dim8_card_le_240 hP hant,
   e8KissingConfig, e8KissingConfig_spec.2.1, e8KissingConfig_spec.2.2, e8KissingConfig_spec.1⟩

end

end TruthMines.KissingNumberObstructions
