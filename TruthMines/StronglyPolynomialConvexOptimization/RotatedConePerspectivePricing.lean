module

public import TruthMines.StronglyPolynomialConvexOptimization.MonotoneMatricesAndCongruence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paired-Slot Reciprocal Scaling, Midpoint Exclusion, and Perspective Rotated-SOCP Pricing

Formalizes the convex-analytic and algebraic pricing machinery from Section 2.2 (`Lemma \ref{lem:mid}`)
and Section 6.2 (`\eqref{eq:rot}` and the perspective transformation to bounded-polyhedron convex QP)
of *Strongly polynomial linear programming* over every ordered field `K`:

1. **Paired-Slot Complementarity Form and Reciprocal Scaling Invariance
   (`slotGap`, `reciprocalScale`, `slotGap_reciprocalScale`)**:
   Scaling positive slots by `d_i` and negative slots by `d_i⁻¹` (`d_i ≠ 0`) preserves
   `Q(y) = ∑_i y_{i+} y_{i-}` identically.
2. **Midpoint Label-Conflict Exclusion (`midpoint_excludes_conflicting_labels`,
   `labelParams_satisfy_midpoint_bound`, `Lemma \ref{lem:mid}`)**:
   On any midpoint-closed set `S` of paired-slot vectors satisfying `-ε ≤ y_s ≤ 2` and
   `slotGap y ≤ η` with `0 ≤ ε ≤ 1/20` and `2 N ε + η < 1/100` (in particular at the paper's
   parameters `H = 2^{100 N^2}`, `ε = H^{-10}`, `η = H^{-1}` for `N ≥ 1`), at most one of
   `y_{i+} ≥ 1/4` and `y_{i-} ≥ 1/4` is attainable on `S`.
3. **Ordered-Field Convexity, Gap Control, and Perturbation Completeness of the Shifted Rotated
   Second-Order Cone (`InShiftedRotatedCone`, `inShiftedRotatedCone_convex_comb`,
   `shiftedRotatedCone_gap_le`, `shiftedRotatedCone_of_approx_solution`)**:
   Proves convexity of `0 ≤ λ ∧ 0 ≤ g(ξ) + ε ∧ vᵀ Ã v ≤ (λ + ε)(g(ξ) + ε)` purely over `K`
   (without square roots), bounds the complementarity gap by `ε (λ + g(ξ) + ε)`, and proves
   perturbation containment for calibrated basis approximations.
4. **Exact Perspective Bijection (`rotatedCone_perspective_forward`,
   `rotatedCone_perspective_backward`, `rotatedCone_perspective_iff`)**:
   Establishes the exact equivalence via `s = (λ + ε)⁻¹`, `ξ̄ = s • ξ` between the shifted
   rotated-SOCP label test on `λ ≤ H` and the single-quadratic-inequality bounded-polyhedron
   convex QP `(H + ε)⁻¹ ≤ s`, `λ̄ + ε s = 1`, `v̄ᵀ Ã v̄ ≤ g(ξ̄) + ε s`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Finset Matrix
open scoped BigOperators Matrix

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Paired-slot complementarity quadratic form `Q(y) = ∑_{i=1}^N y_{i+} y_{i-}`. -/
def slotGap {N : Nat} (y : Fin N ⊕ Fin N → K) : K :=
  ∑ i : Fin N, y (.inl i) * y (.inr i)

/-- Reciprocal paired-slot scaling `(y_{i+}, y_{i-}) ↦ (d_i y_{i+}, d_i⁻¹ y_{i-})`. -/
def reciprocalScale {N : Nat} (d : Fin N → K) (y : Fin N ⊕ Fin N → K) : Fin N ⊕ Fin N → K :=
  Sum.elim (fun i => d i * y (.inl i)) (fun i => (d i)⁻¹ * y (.inr i))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Reciprocal scaling leaves `slotGap` identically invariant (`lp.tex` §2.2, `quadratic.tex` §6.2). -/
theorem slotGap_reciprocalScale {N : Nat} {d : Fin N → K} (hd : ∀ i, d i ≠ 0)
    (y : Fin N ⊕ Fin N → K) :
    slotGap (reciprocalScale d y) = slotGap y := by
  unfold slotGap reciprocalScale
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdi := hd i
  simp only [Sum.elim_inl, Sum.elim_inr]
  field_simp [hdi]

/-! ## Midpoint Label-Conflict Exclusion (`Lemma \ref{lem:mid}`) -/

private theorem pair_product_ge_neg_two_eps {ε a b : K} (hε : 0 ≤ ε)
    (ha₁ : -ε ≤ a) (ha₂ : a ≤ 2) (hb₁ : -ε ≤ b) (hb₂ : b ≤ 2) :
    -(2 * ε) ≤ a * b := by
  rcases le_or_gt 0 a with ha0 | haneg
  · rcases le_or_gt 0 b with hb0 | hbneg
    · have : 0 ≤ a * b := mul_nonneg ha0 hb0
      linarith
    · nlinarith
  · rcases le_or_gt 0 b with hb0 | hbneg
    · nlinarith
    · have : 0 < a * b := mul_pos_of_neg_of_neg haneg hbneg
      linarith

/-- **Midpoint Label-Conflict Exclusion (`Lemma \ref{lem:mid}` of `lp.tex` and `quadratic.tex`)**:
Let `S` be any midpoint-closed set of paired-slot vectors over an ordered field `K` on which
`-ε ≤ y_s ≤ 2` for all slots `s` and `slotGap y ≤ η`, where `0 ≤ ε ≤ 1/20` and
`2 N ε + η < 1/100`. Then for every coordinate `i : Fin N`, `S` cannot simultaneously contain a
vector attaining `y_{i+} ≥ 1/4` and a vector attaining `y_{i-} ≥ 1/4`. -/
theorem midpoint_excludes_conflicting_labels {N : Nat}
    {S : Set (Fin N ⊕ Fin N → K)} {ε η : K}
    (hmid : ∀ y₁ ∈ S, ∀ y₂ ∈ S, (1 / 2 : K) • (y₁ + y₂) ∈ S)
    (hbox : ∀ y ∈ S, ∀ s : Fin N ⊕ Fin N, -ε ≤ y s ∧ y s ≤ 2)
    (hgap : ∀ y ∈ S, slotGap y ≤ η)
    (hε0 : 0 ≤ ε) (hε20 : ε ≤ (1 / 20 : K))
    (hη : 2 * (N : K) * ε + η < (1 / 100 : K))
    (i : Fin N) :
    ¬ ((∃ y₁ ∈ S, (1 / 4 : K) ≤ y₁ (.inl i)) ∧ (∃ y₂ ∈ S, (1 / 4 : K) ≤ y₂ (.inr i))) := by
  classical
  rintro ⟨⟨y₁, hy₁S, hy₁i⟩, ⟨y₂, hy₂S, hy₂i⟩⟩
  let m : Fin N ⊕ Fin N → K := (1 / 2 : K) • (y₁ + y₂)
  have hmS : m ∈ S := hmid y₁ hy₁S y₂ hy₂S
  have hm_inl : (1 / 10 : K) ≤ m (.inl i) := by
    have h2 : -ε ≤ y₂ (.inl i) := (hbox y₂ hy₂S (.inl i)).1
    change (1 / 10 : K) ≤ (1 / 2 : K) * (y₁ (.inl i) + y₂ (.inl i))
    linarith
  have hm_inr : (1 / 10 : K) ≤ m (.inr i) := by
    have h1 : -ε ≤ y₁ (.inr i) := (hbox y₁ hy₁S (.inr i)).1
    change (1 / 10 : K) ≤ (1 / 2 : K) * (y₁ (.inr i) + y₂ (.inr i))
    linarith
  have hi_prod : (1 / 100 : K) ≤ m (.inl i) * m (.inr i) := by
    nlinarith
  have hj_prod (j : Fin N) : -(2 * ε) ≤ m (.inl j) * m (.inr j) :=
    pair_product_ge_neg_two_eps hε0
      (hbox m hmS (.inl j)).1 (hbox m hmS (.inl j)).2
      (hbox m hmS (.inr j)).1 (hbox m hmS (.inr j)).2
  have hsplit :
      slotGap m =
        m (.inl i) * m (.inr i) + ∑ j ∈ Finset.univ.erase i, m (.inl j) * m (.inr j) := by
    unfold slotGap
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest :
      ((Finset.univ.erase i).card : K) * (-(2 * ε)) ≤
        ∑ j ∈ Finset.univ.erase i, m (.inl j) * m (.inr j) := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_sum (Finset.univ.erase i) _ (-(2 * ε)) (fun j _ => hj_prod j)
  have hcard_le : ((Finset.univ.erase i).card : K) ≤ (N : K) := by
    have hnat : (Finset.univ.erase i).card ≤ N := by
      exact (Finset.card_erase_le).trans (by simp)
    exact Nat.cast_le.mpr hnat
  have hrest' : -(2 * (N : K) * ε) ≤ ((Finset.univ.erase i).card : K) * (-(2 * ε)) := by
    nlinarith
  have hupper : slotGap m ≤ η := hgap m hmS
  linarith

private theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_le_two_pow n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      omega

/-- Verification that the paper's pricing parameters `H = 2^{100 N^2}`, `ε = H^{-10}`, `η = H^{-1}`
satisfy the hypotheses of `midpoint_excludes_conflicting_labels` for every `N ≥ 1`. -/
theorem labelParams_satisfy_midpoint_bound {N : Nat} (hN : 1 ≤ N) :
    let H : K := (2 : K) ^ (100 * N ^ 2)
    let ε : K := H⁻¹ ^ 10
    let η : K := H⁻¹
    0 ≤ ε ∧ ε ≤ (1 / 20 : K) ∧ 2 * (N : K) * ε + η < (1 / 100 : K) := by
  intro H ε η
  have hpow_exp : 10 ≤ 100 * N ^ 2 := by nlinarith
  have hH_ge_1024 : (1024 : K) ≤ H := by
    have hnat : 2 ^ 10 ≤ 2 ^ (100 * N ^ 2) := Nat.pow_le_pow_right (by decide) hpow_exp
    have hcast : ((2 ^ 10 : Nat) : K) ≤ ((2 ^ (100 * N ^ 2) : Nat) : K) := Nat.cast_le.mpr hnat
    simpa [H] using hcast
  have hH_pos : 0 < H := by linarith
  have hHinv_nonneg : 0 ≤ H⁻¹ := inv_nonneg.mpr hH_pos.le
  have hHinv_le_one : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hHinv_le : H⁻¹ ≤ (1 / 1024 : K) := by
    rw [one_div]
    exact (inv_le_inv₀ hH_pos (by norm_num : (0 : K) < 1024)).mpr hH_ge_1024
  have hε0 : 0 ≤ ε := pow_nonneg hHinv_nonneg 10
  have hε_le_Hinv : ε ≤ H⁻¹ := by
    have h9 : H⁻¹ ^ 9 ≤ 1 := pow_le_one₀ hHinv_nonneg hHinv_le_one
    calc
      ε = H⁻¹ ^ 9 * H⁻¹ := by dsimp [ε]; ring
      _ ≤ 1 * H⁻¹ := mul_le_mul_of_nonneg_right h9 hHinv_nonneg
      _ = H⁻¹ := one_mul _
  have h2N_le_H : 2 * (N : K) ≤ H := by
    have h1 : N + 1 ≤ 100 * N ^ 2 := by nlinarith
    have h2 : 2 * N ≤ 2 ^ (N + 1) := by
      have := nat_le_two_pow N
      omega
    have h3 : 2 * N ≤ 2 ^ (100 * N ^ 2) := h2.trans (Nat.pow_le_pow_right (by decide) h1)
    have hcast : ((2 * N : Nat) : K) ≤ ((2 ^ (100 * N ^ 2) : Nat) : K) := Nat.cast_le.mpr h3
    simpa [H] using hcast
  have h2Nε_le : 2 * (N : K) * ε ≤ H⁻¹ := by
    have h9 : H⁻¹ ^ 9 ≤ H⁻¹ := by
      have h8 : H⁻¹ ^ 8 ≤ 1 := pow_le_one₀ hHinv_nonneg hHinv_le_one
      calc
        H⁻¹ ^ 9 = H⁻¹ ^ 8 * H⁻¹ := by ring
        _ ≤ 1 * H⁻¹ := mul_le_mul_of_nonneg_right h8 hHinv_nonneg
        _ = H⁻¹ := one_mul _
    calc
      2 * (N : K) * ε ≤ H * (H⁻¹ ^ 10) := mul_le_mul_of_nonneg_right h2N_le_H hε0
      _ = (H * H⁻¹) * H⁻¹ ^ 9 := by ring
      _ = H⁻¹ ^ 9 := by rw [mul_inv_cancel₀ hH_pos.ne', one_mul]
      _ ≤ H⁻¹ := h9
  refine ⟨hε0, by linarith, ?_⟩
  dsimp [η]
  linarith

/-! ## Shifted Rotated Second-Order Cone (`\eqref{eq:rot}`) and Perspective Convex QP -/

/-- Shifted rotated second-order cone constraint `\eqref{eq:rot}` from `quadratic.tex` §6.2 on
row-coefficient pairs `ξ = (v, λ) ∈ K^N × K`:
`0 ≤ λ`, `0 ≤ g(ξ) + ε`, and `vᵀ Ã v ≤ (λ + ε)(g(ξ) + ε)`. -/
def InShiftedRotatedCone {N : Nat} (ATilde : Matrix (Fin N) (Fin N) K)
    (g : ((Fin N → K) × K) →ₗ[K] K) (ε : K) (ξ : (Fin N → K) × K) : Prop :=
  0 ≤ ξ.2 ∧ 0 ≤ g ξ + ε ∧ ξ.1 ⬝ᵥ (ATilde *ᵥ ξ.1) ≤ (ξ.2 + ε) * (g ξ + ε)

/-- **Pure-Ordered-Field Convexity of the Shifted Rotated Second-Order Cone (`\eqref{eq:rot}`)**:
Whenever `ATilde` is symmetric positive semidefinite and `0 ≤ ε`, `InShiftedRotatedCone ATilde g ε`
is closed under convex combinations over every ordered field `K`. -/
theorem inShiftedRotatedCone_convex_comb {N : Nat}
    {ATilde : Matrix (Fin N) (Fin N) K} (hSymm : ATilde.IsSymm) (hPSD : IsMonotoneMatrix ATilde)
    (g : ((Fin N → K) × K) →ₗ[K] K) {ε : K} (hε : 0 ≤ ε)
    {ξ₁ ξ₂ : (Fin N → K) × K}
    (h₁ : InShiftedRotatedCone ATilde g ε ξ₁) (h₂ : InShiftedRotatedCone ATilde g ε ξ₂)
    {t s : K} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    InShiftedRotatedCone ATilde g ε (t • ξ₁ + s • ξ₂) := by
  rcases h₁ with ⟨hlam₁, hg₁, hq₁⟩
  rcases h₂ with ⟨hlam₂, hg₂, hq₂⟩
  let a₁ := ξ₁.2 + ε
  let b₁ := g ξ₁ + ε
  let a₂ := ξ₂.2 + ε
  let b₂ := g ξ₂ + ε
  have ha₁ : 0 ≤ a₁ := by dsimp [a₁]; linarith
  have ha₂ : 0 ≤ a₂ := by dsimp [a₂]; linarith
  have ha_comb : (t • ξ₁ + s • ξ₂).2 + ε = t * a₁ + s * a₂ := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, a₁, a₂]
    nlinarith
  have hb_comb : g (t • ξ₁ + s • ξ₂) + ε = t * b₁ + s * b₂ := by
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul, b₁, b₂]
    nlinarith
  refine ⟨by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith,
    by rw [hb_comb]; nlinarith, ?_⟩
  rw [ha_comb, hb_comb]
  have hcross := symm_psd_cross_le hSymm hPSD ha₁ hg₁ ha₂ hg₂ hq₁ hq₂
  have hexp :
      (t • ξ₁ + s • ξ₂).1 ⬝ᵥ (ATilde *ᵥ (t • ξ₁ + s • ξ₂).1) =
        t ^ 2 * (ξ₁.1 ⬝ᵥ (ATilde *ᵥ ξ₁.1)) +
          t * s * (2 * (ξ₁.1 ⬝ᵥ (ATilde *ᵥ ξ₂.1))) +
          s ^ 2 * (ξ₂.1 ⬝ᵥ (ATilde *ᵥ ξ₂.1)) := by
    simp only [Prod.fst_add, Prod.smul_fst, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [symm_dotProduct_mulVec_comm hSymm ξ₂.1 ξ₁.1]
    ring
  rw [hexp]
  have hts_nonneg : 0 ≤ t * s := mul_nonneg ht hs
  have hterm1 : t ^ 2 * (ξ₁.1 ⬝ᵥ (ATilde *ᵥ ξ₁.1)) ≤ t ^ 2 * (a₁ * b₁) :=
    mul_le_mul_of_nonneg_left hq₁ (sq_nonneg t)
  have hterm2 : t * s * (2 * (ξ₁.1 ⬝ᵥ (ATilde *ᵥ ξ₂.1))) ≤ t * s * (a₁ * b₂ + a₂ * b₁) :=
    mul_le_mul_of_nonneg_left hcross hts_nonneg
  have hterm3 : s ^ 2 * (ξ₂.1 ⬝ᵥ (ATilde *ᵥ ξ₂.1)) ≤ s ^ 2 * (a₂ * b₂) :=
    mul_le_mul_of_nonneg_left hq₂ (sq_nonneg s)
  nlinarith

/-- **Uniform Complementarity Gap Bound on the Shifted Rotated Cone (`quadratic.tex` §6.2)**:
If `ATilde = A + δ • 1` with `0 ≤ δ`, every point `ξ = (v, λ)` in
`InShiftedRotatedCone ATilde g ε` satisfies `vᵀ A v - λ g(ξ) ≤ ε (λ + g(ξ) + ε)`. -/
theorem shiftedRotatedCone_gap_le {N : Nat}
    (A : Matrix (Fin N) (Fin N) K) (g : ((Fin N → K) × K) →ₗ[K] K)
    {δ ε : K} (hδ : 0 ≤ δ) {ξ : (Fin N → K) × K}
    (hξ : InShiftedRotatedCone (A + δ • (1 : Matrix (Fin N) (Fin N) K)) g ε ξ) :
    ξ.1 ⬝ᵥ (A *ᵥ ξ.1) - ξ.2 * g ξ ≤ ε * (ξ.2 + g ξ + ε) := by
  have hq := hξ.2.2
  have hshift :
      ξ.1 ⬝ᵥ ((A + δ • (1 : Matrix (Fin N) (Fin N) K)) *ᵥ ξ.1) =
        ξ.1 ⬝ᵥ (A *ᵥ ξ.1) + δ * (ξ.1 ⬝ᵥ ξ.1) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hvv : 0 ≤ δ * (ξ.1 ⬝ᵥ ξ.1) :=
    mul_nonneg hδ (Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ.1 i))
  rw [hshift] at hq
  linarith

/-- **Calibrated Perturbation Completeness (`quadratic.tex`, lines 217–223)**:
Any exact scaled solution `ξ = (v, λ)` (`0 ≤ λ`, `0 ≤ gStar(ξ)`, `vᵀ AStar v = λ gStar(ξ)`)
belongs to the shifted rotated cone for `(ATilde, g, ε)` whenever the basis approximation errors
satisfy `gStar(ξ) - g(ξ) ≤ ε / 2`, `(λ + ε)(gStar(ξ) - g(ξ)) ≤ ε^2 / 2`, and
`vᵀ ATilde v - vᵀ AStar v ≤ ε^2 / 2` with `0 ≤ ε`. -/
theorem shiftedRotatedCone_of_approx_solution {N : Nat}
    (AStar ATilde : Matrix (Fin N) (Fin N) K)
    (gStar g : ((Fin N → K) × K) →ₗ[K] K) {ε : K} (hε : 0 ≤ ε)
    {ξ : (Fin N → K) × K}
    (hlam : 0 ≤ ξ.2) (hgStar : 0 ≤ gStar ξ)
    (hexact : ξ.1 ⬝ᵥ (AStar *ᵥ ξ.1) = ξ.2 * gStar ξ)
    (hg_err₁ : gStar ξ - g ξ ≤ ε / 2)
    (hg_err₂ : (ξ.2 + ε) * (gStar ξ - g ξ) ≤ ε ^ 2 / 2)
    (hA_err : ξ.1 ⬝ᵥ (ATilde *ᵥ ξ.1) - ξ.1 ⬝ᵥ (AStar *ᵥ ξ.1) ≤ ε ^ 2 / 2) :
    InShiftedRotatedCone ATilde g ε ξ := by
  refine ⟨hlam, by linarith, ?_⟩
  have hid :
      (ξ.2 + ε) * (g ξ + ε) =
        ξ.2 * gStar ξ + ε * gStar ξ + ε * ξ.2 + ε ^ 2 - (ξ.2 + ε) * (gStar ξ - g ξ) := by
    ring
  have hnonneg₁ : 0 ≤ ε * gStar ξ := mul_nonneg hε hgStar
  have hnonneg₂ : 0 ≤ ε * ξ.2 := mul_nonneg hε hlam
  linarith

/-- Perspective-transformed convex QP constraints (`quadratic.tex`, lines 229–241) in variables
`ξBar = (vBar, λBar)` and `s = (λ + ε)⁻¹`. -/
def InPerspectiveRotatedQP {N : Nat} (ATilde : Matrix (Fin N) (Fin N) K)
    (g : ((Fin N → K) × K) →ₗ[K] K) (H ε : K) (ξBar : (Fin N → K) × K) (s : K) : Prop :=
  (H + ε)⁻¹ ≤ s ∧ 0 ≤ ξBar.2 ∧ ξBar.2 + ε * s = 1 ∧
    0 ≤ g ξBar + ε * s ∧ ξBar.1 ⬝ᵥ (ATilde *ᵥ ξBar.1) ≤ g ξBar + ε * s

/-- Forward perspective map `ξ ↦ ((ξ.2 + ε)⁻¹ • ξ, (ξ.2 + ε)⁻¹)`. -/
theorem rotatedCone_perspective_forward {N : Nat}
    (ATilde : Matrix (Fin N) (Fin N) K) (g : ((Fin N → K) × K) →ₗ[K] K)
    {H ε : K} (hH : 0 ≤ H) (hε : 0 < ε) {ξ : (Fin N → K) × K}
    (hcone : InShiftedRotatedCone ATilde g ε ξ) (hbox : ξ.2 ≤ H) :
    let s : K := (ξ.2 + ε)⁻¹
    InPerspectiveRotatedQP ATilde g H ε (s • ξ) s ∧ s ≤ ε⁻¹ := by
  rcases hcone with ⟨hlam0, hg0, hq⟩
  intro s
  have hden_pos : 0 < ξ.2 + ε := by linarith
  have hs_pos : 0 < s := inv_pos.mpr hden_pos
  have hs_ge : (H + ε)⁻¹ ≤ s :=
    (inv_le_inv₀ (by linarith) hden_pos).mpr (by linarith)
  have hs_le : s ≤ ε⁻¹ :=
    (inv_le_inv₀ hden_pos hε).mpr (by linarith)
  have hnorm : (s • ξ).2 + ε * s = 1 := by
    simp only [Prod.smul_snd, smul_eq_mul, s]
    field_simp [hden_pos.ne']
  have hgBar : g (s • ξ) + ε * s = s * (g ξ + ε) := by
    rw [map_smul, smul_eq_mul]
    ring
  have hqBar : (s • ξ).1 ⬝ᵥ (ATilde *ᵥ (s • ξ).1) ≤ g (s • ξ) + ε * s := by
    rw [hgBar]
    have hmul : s ^ 2 * (ξ.1 ⬝ᵥ (ATilde *ᵥ ξ.1)) ≤ s ^ 2 * ((ξ.2 + ε) * (g ξ + ε)) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg s)
    have hquad_s : (s • ξ).1 ⬝ᵥ (ATilde *ᵥ (s • ξ).1) = s ^ 2 * (ξ.1 ⬝ᵥ (ATilde *ᵥ ξ.1)) := by
      simp only [Prod.smul_fst, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hrhs_s : s ^ 2 * ((ξ.2 + ε) * (g ξ + ε)) = s * (g ξ + ε) := by
      dsimp [s]
      field_simp [hden_pos.ne']
    linarith
  exact ⟨⟨hs_ge, mul_nonneg hs_pos.le hlam0, hnorm, by rw [hgBar]; exact mul_nonneg hs_pos.le hg0,
    hqBar⟩, hs_le⟩

/-- Inverse perspective map `(ξBar, s) ↦ s⁻¹ • ξBar`. -/
theorem rotatedCone_perspective_backward {N : Nat}
    (ATilde : Matrix (Fin N) (Fin N) K) (g : ((Fin N → K) × K) →ₗ[K] K)
    {H ε : K} (hH : 0 ≤ H) (hε : 0 < ε) {ξBar : (Fin N → K) × K} {s : K}
    (hp : InPerspectiveRotatedQP ATilde g H ε ξBar s) :
    0 < s ∧ InShiftedRotatedCone ATilde g ε (s⁻¹ • ξBar) ∧ (s⁻¹ • ξBar).2 ≤ H := by
  rcases hp with ⟨hs_ge, hlamBar0, hnorm, hgBar0, hqBar⟩
  have hHE_pos : 0 < H + ε := by linarith
  have hs_pos : 0 < s := (inv_pos.mpr hHE_pos).trans_le hs_ge
  have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
  have hlam_plus_ε : (s⁻¹ • ξBar).2 + ε = s⁻¹ := by
    simp only [Prod.smul_snd, smul_eq_mul]
    have : ξBar.2 = 1 - ε * s := by linarith
    rw [this]
    field_simp [hs_pos.ne']
    ring
  have hg_plus_ε : g (s⁻¹ • ξBar) + ε = s⁻¹ * (g ξBar + ε * s) := by
    rw [map_smul, smul_eq_mul]
    field_simp [hs_pos.ne']
  have hlam_le_H : (s⁻¹ • ξBar).2 ≤ H := by
    have hsinv_le : s⁻¹ ≤ H + ε := by
      have := (inv_le_inv₀ hs_pos (inv_pos.mpr hHE_pos)).mpr hs_ge
      simpa using this
    linarith
  have hq :
      (s⁻¹ • ξBar).1 ⬝ᵥ (ATilde *ᵥ (s⁻¹ • ξBar).1) ≤
        ((s⁻¹ • ξBar).2 + ε) * (g (s⁻¹ • ξBar) + ε) := by
    rw [hlam_plus_ε, hg_plus_ε]
    have hquad_s :
        (s⁻¹ • ξBar).1 ⬝ᵥ (ATilde *ᵥ (s⁻¹ • ξBar).1) =
          (s⁻¹) ^ 2 * (ξBar.1 ⬝ᵥ (ATilde *ᵥ ξBar.1)) := by
      simp only [Prod.smul_fst, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hquad_s]
    have hmul := mul_le_mul_of_nonneg_left hqBar (sq_nonneg s⁻¹)
    linarith [show (s⁻¹) ^ 2 * (g ξBar + ε * s) = s⁻¹ * (s⁻¹ * (g ξBar + ε * s)) by ring]
  exact ⟨hs_pos, ⟨mul_nonneg hsinv_pos.le hlamBar0,
    by rw [hg_plus_ε]; exact mul_nonneg hsinv_pos.le hgBar0, hq⟩, hlam_le_H⟩

/-- **Exact Perspective Equivalence (`quadratic.tex`, §6.2)**:
Existence of a candidate in `InShiftedRotatedCone ATilde g ε` with `λ ≤ H` (and optional slot lower
threshold `1/4`) is equivalent to feasibility of `InPerspectiveRotatedQP ATilde g H ε`. -/
theorem rotatedCone_perspective_iff {N : Nat}
    (ATilde : Matrix (Fin N) (Fin N) K) (g : ((Fin N → K) × K) →ₗ[K] K)
    {H ε : K} (hH : 0 ≤ H) (hε : 0 < ε) :
    (∃ ξ : (Fin N → K) × K, InShiftedRotatedCone ATilde g ε ξ ∧ ξ.2 ≤ H) ↔
      ∃ (ξBar : (Fin N → K) × K) (s : K), InPerspectiveRotatedQP ATilde g H ε ξBar s := by
  constructor
  · rintro ⟨ξ, hcone, hbox⟩
    exact ⟨(ξ.2 + ε)⁻¹ • ξ, (ξ.2 + ε)⁻¹,
      (rotatedCone_perspective_forward ATilde g hH hε hcone hbox).1⟩
  · rintro ⟨ξBar, s, hp⟩
    obtain ⟨_, hcone, hbox⟩ := rotatedCone_perspective_backward ATilde g hH hε hp
    exact ⟨s⁻¹ • ξBar, hcone, hbox⟩

end OrderedField

end TruthMines.StronglyPolynomialConvexOptimization
