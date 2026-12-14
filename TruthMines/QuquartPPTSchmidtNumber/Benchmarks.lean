import TruthMines.QuquartPPTSchmidtNumber.Basic
import TruthMines.QuquartPPTSchmidtNumber.Duality

/-!
# Certified Benchmark PPT States of Schmidt Number Two (`4 ⊗ 4`) and Three (`4 ⊗ 5`)

Constructs and machine-checks the two foundational lower-bound witnesses bracketing **Open Quantum
Problems E35** (`https://openquantumproblems.com/p/E35`):

1. **Two-ququart (`4 ⊗ 4`) PPT state of exact Schmidt number `2`** (`twoQuquartSN2State`,
   establishing `M_PPT(4, 4) ≥ 2` and non-vacuity of `InSchmidtCone 2 \ IsSeparable` on
   `ℂ⁴ ⊗ ℂ⁴`): formalizes `ρ₂ = (P_+ + |v⟩⟨v|) / 11` (`|v⟩ = (|01⟩ + |23⟩) / √2`,
   Lee `arXiv:2612.11228v2`, Section V) with an explicit finite `SR ≤ 2` decomposition (avoiding
   Haar integration), an explicit integer-coefficient sum-of-squares partial-transpose certificate,
   and an algebraic `4 × 4` antisymmetric Pfaffian proof of `¬ IsSeparable twoQuquartSN2State`.
2. **Ququart–ququint (`4 ⊗ 5`) generalized grid PPT state of exact Schmidt number `3`**
   (`grid4x5SN3State`, Krebs & Gachechiladze, *Phys. Rev. A* 113, 062428, 2026, Theorem 5,
   establishing `M_PPT(4, 5) ≥ 3` — the smallest bipartite dimension currently known to host a PPT
   state of Schmidt number `3`): formalizes the trace-`31` `(1, 2)`-extended generalized grid
   density state with an explicit `10`-term sum-of-squares partial-transpose certificate, an
   explicit `SR ≤ 3` decomposition, and a pure-polynomial Nullstellensatz range-criterion proof of
   `¬ InSchmidtCone 2 grid4x5SN3State` via five `3 × 3` minors of `Ψ_{4×5}`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Computational product basis vectors and universal partial-transpose cross identity -/

/-- Computational product basis vector `|i, j⟩ = |i⟩ ⊗ |j⟩ : m × n → ℂ`. -/
def eb {m n : Type*} [DecidableEq m] [DecidableEq n] (i : m) (j : n) : m × n → ℂ :=
  vecTensor (Pi.single i 1) (Pi.single j 1)

theorem hasSchmidtRankAtMost_eb {m n : Type*} [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) :
    HasSchmidtRankAtMost 1 (eb i j) :=
  hasSchmidtRankAtMost_vecTensor _ _

theorem star_eb_apply {m n : Type*} [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (p : m × n) :
    star (eb i j p) = eb i j p := by
  simp only [eb, vecTensor_apply, Pi.single_apply, star_mul', apply_ite star, star_one, star_zero]

@[simp]
theorem star_eb_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) (ψ : m × n → ℂ) :
    star (eb i j) ⬝ᵥ ψ = ψ (i, j) := by
  unfold dotProduct
  rw [Finset.sum_eq_single (i, j)]
  · simp [eb, vecTensor, Pi.single_eq_same]
  · rintro ⟨a, b⟩ _ hne
    simp only [Pi.star_apply, eb, vecTensor_apply, Pi.single_apply, star_mul',
      apply_ite star, star_one, star_zero]
    by_cases ha : a = i
    · subst ha
      have hb : b ≠ j := fun h => hne (by subst h; rfl)
      simp [hb]
    · simp [ha]
  · intro h; exact absurd (Finset.mem_univ (i, j)) h

theorem eb_apply_ite {m n : Type*} [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (a : m) (b : n) :
    eb i j (a, b) = (if a = i then (1 : ℂ) else 0) * (if b = j then 1 else 0) := by
  simp [eb, vecTensor, Pi.single_apply]

@[simp]
theorem eb_apply_self {m n : Type*} [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    eb i j (i, j) = 1 := by
  simp [eb, vecTensor]

theorem eb_apply_of_ne {m n : Type*} [DecidableEq m] [DecidableEq n]
    {i : m} {j : n} {p : m × n} (h : p ≠ (i, j)) :
    eb i j p = 0 := by
  rcases p with ⟨a, b⟩
  simp only [eb, vecTensor_apply, Pi.single_apply]
  by_cases ha : a = i
  · subst ha
    have hb : b ≠ j := fun hb => h (by subst hb; rfl)
    simp [hb]
  · simp [ha]

/-- Universal partial-transpose cross-term identity on computational basis vectors:
`|i₁, j₁⟩⟨i₂, j₂|^{T_B} = |i₁, j₂⟩⟨i₂, j₁|`. -/
theorem eb_pt_cross {m n : Type*} [DecidableEq m] [DecidableEq n]
    (i₁ i₂ : m) (j₁ j₂ : n) (p q : m × n) :
    eb i₁ j₁ (p.1, q.2) * star (eb i₂ j₂ (q.1, p.2)) = eb i₁ j₂ p * star (eb i₂ j₁ q) := by
  simp only [eb, vecTensor_apply, Pi.single_apply, star_mul', apply_ite star, star_one, star_zero]
  ring

/-! ### Part 1: Two-ququart (`4 ⊗ 4`) PPT state of exact Schmidt number `2` -/

/-- Unnormalized trace-`22` two-ququart operator `22 ρ₂ = 2 P_+ + (|01⟩ + |23⟩)(⟨01| + ⟨23|)`
expressed directly as an explicit finite sum of `SR ≤ 2` rank-one projections. -/
def twoQuquartSN2Raw : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  (2 : ℂ) • (pureProj (eb 0 0) + pureProj (eb 1 1) + pureProj (eb 2 2) + pureProj (eb 3 3)) +
  (pureProj (eb 0 1 + eb 1 0) + pureProj (eb 0 2 + eb 2 0) + pureProj (eb 0 3 + eb 3 0) +
   pureProj (eb 1 2 + eb 2 1) + pureProj (eb 1 3 + eb 3 1) + pureProj (eb 2 3 + eb 3 2)) +
  pureProj (eb 0 1 + eb 2 3)

/-- Explicit sum-of-squares decomposition of `partialTransposeB twoQuquartSN2Raw`. -/
def twoQuquartSN2PT : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  pureProj (eb 0 0 + eb 1 1 + eb 2 2 + eb 3 3) +
  pureProj (eb 0 3 + eb 2 1) +
  (2 : ℂ) • pureProj (eb 0 1) + (2 : ℂ) • pureProj (eb 2 3) +
  (pureProj (eb 0 0) + pureProj (eb 1 1) + pureProj (eb 2 2) + pureProj (eb 3 3) +
   pureProj (eb 0 2) + pureProj (eb 1 0) + pureProj (eb 1 2) + pureProj (eb 1 3) +
   pureProj (eb 2 0) + pureProj (eb 3 0) + pureProj (eb 3 1) + pureProj (eb 3 2))

/-- Normalized two-ququart density state `ρ₂ = (1 / 22) • twoQuquartSN2Raw`. -/
noncomputable def twoQuquartSN2State : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  (((22 : ℝ)⁻¹ : ℝ) : ℂ) • twoQuquartSN2Raw

theorem partialTransposeB_twoQuquartSN2Raw :
    partialTransposeB twoQuquartSN2Raw = twoQuquartSN2PT := by
  ext p q
  unfold twoQuquartSN2Raw twoQuquartSN2PT partialTransposeB
  simp only [Matrix.add_apply, Matrix.smul_apply, pureProj_apply, Pi.add_apply, star_add,
    smul_eq_mul]
  simp only [add_mul, mul_add, eb_pt_cross]
  ring

theorem twoQuquartSN2Raw_inSchmidtCone_two :
    InSchmidtCone 2 twoQuquartSN2Raw := by
  have h1 : ∀ i j : Fin 4, InSchmidtCone 2 (pureProj (eb i j)) := fun i j =>
    inSchmidtCone_mono (by decide : 1 ≤ 2) (inSchmidtCone_pureProj (hasSchmidtRankAtMost_eb i j))
  have h2 : ∀ i₁ j₁ i₂ j₂ : Fin 4, InSchmidtCone 2 (pureProj (eb i₁ j₁ + eb i₂ j₂)) :=
    fun i₁ j₁ i₂ j₂ =>
      inSchmidtCone_pureProj
        (hasSchmidtRankAtMost_add (hasSchmidtRankAtMost_eb i₁ j₁) (hasSchmidtRankAtMost_eb i₂ j₂))
  unfold twoQuquartSN2Raw
  refine inSchmidtCone_add (inSchmidtCone_add ?_ ?_) (h2 0 1 2 3)
  · have hdiag := inSchmidtCone_add (inSchmidtCone_add (inSchmidtCone_add (h1 0 0) (h1 1 1))
      (h1 2 2)) (h1 3 3)
    simpa using inSchmidtCone_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdiag
  · exact inSchmidtCone_add (inSchmidtCone_add (inSchmidtCone_add (inSchmidtCone_add
      (inSchmidtCone_add (h2 0 1 1 0) (h2 0 2 2 0)) (h2 0 3 3 0)) (h2 1 2 2 1))
      (h2 1 3 3 1)) (h2 2 3 3 2)

theorem twoQuquartSN2Raw_isPPT :
    IsPPT twoQuquartSN2Raw := by
  refine ⟨inSchmidtCone_posSemidef twoQuquartSN2Raw_inSchmidtCone_two, ?_⟩
  rw [partialTransposeB_twoQuquartSN2Raw]
  unfold twoQuquartSN2PT
  have hp : ∀ ψ : Fin 4 × Fin 4 → ℂ, (pureProj ψ).PosSemidef := pureProj_posSemidef
  have h201 : ((2 : ℂ) • pureProj (eb (0 : Fin 4) (1 : Fin 4))).PosSemidef := by
    simpa using (inSchmidtCone_posSemidef
      (inSchmidtCone_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (inSchmidtCone_pureProj (hasSchmidtRankAtMost_eb 0 1))))
  have h223 : ((2 : ℂ) • pureProj (eb (2 : Fin 4) (3 : Fin 4))).PosSemidef := by
    simpa using (inSchmidtCone_posSemidef
      (inSchmidtCone_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (inSchmidtCone_pureProj (hasSchmidtRankAtMost_eb 2 3))))
  exact (((hp _).add (hp _)).add h201).add h223 |>.add
    ((((((((((((hp _).add (hp _)).add (hp _)).add (hp _)).add (hp _)).add (hp _)).add
      (hp _)).add (hp _)).add (hp _)).add (hp _)).add (hp _)).add (hp _))

theorem twoQuquartSN2Raw_trace :
    twoQuquartSN2Raw.trace = 22 := by
  have htr1 : ∀ i j : Fin 4, (pureProj (eb i j)).trace = 1 := by
    intro i j
    rw [pureProj_trace, star_eb_dotProduct, eb_apply_self]
  have htr2 : ∀ {i₁ j₁ i₂ j₂ : Fin 4}, (i₂, j₂) ≠ (i₁, j₁) →
      (pureProj (eb i₁ j₁ + eb i₂ j₂)).trace = 2 := by
    intro i₁ j₁ i₂ j₂ hne
    rw [pureProj_trace, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      star_eb_dotProduct, star_eb_dotProduct, star_eb_dotProduct, star_eb_dotProduct,
      eb_apply_self, eb_apply_self, eb_apply_of_ne hne, eb_apply_of_ne hne.symm]
    norm_num
  unfold twoQuquartSN2Raw
  simp only [Matrix.trace_add, Matrix.trace_smul, htr1, smul_eq_mul]
  rw [htr2 (by decide), htr2 (by decide), htr2 (by decide), htr2 (by decide),
    htr2 (by decide), htr2 (by decide), htr2 (by decide)]
  norm_num

/-- Antisymmetric part `ψ(i, j) - ψ(j, i)` and `4 × 4` Pfaffian invariant of a two-ququart vector. -/
def skewEntry (ψ : Fin 4 × Fin 4 → ℂ) (i j : Fin 4) : ℂ :=
  ψ (i, j) - ψ (j, i)

def skewPfaffian4 (ψ : Fin 4 × Fin 4 → ℂ) : ℂ :=
  skewEntry ψ 0 1 * skewEntry ψ 2 3 -
  skewEntry ψ 0 2 * skewEntry ψ 1 3 +
  skewEntry ψ 0 3 * skewEntry ψ 1 2

/-- For every product vector `u ⊗ v` on `ℂ⁴ ⊗ ℂ⁴`, the antisymmetric `4 × 4` Pfaffian vanishes
identically (the Plücker relation for rank-`≤ 2` skew-symmetric matrices). -/
theorem skewPfaffian4_of_hasSchmidtRankAtMost_one {ψ : Fin 4 × Fin 4 → ℂ}
    (hψ : HasSchmidtRankAtMost 1 ψ) :
    skewPfaffian4 ψ = 0 := by
  obtain ⟨u, v, rfl⟩ := (hasSchmidtRankAtMost_one_iff ψ).mp hψ
  simp only [skewPfaffian4, skewEntry, vecTensor_apply]
  ring

private theorem pureProj_mulVec_eq_zero_of_dotProduct_zero {α : Type*} [Fintype α]
    {φ z : α → ℂ} (h : star φ ⬝ᵥ z = 0) :
    (pureProj φ).mulVec z = 0 := by
  rw [pureProj_mulVec, h, zero_smul]

theorem twoQuquartSN2Raw_not_isSeparable :
    ¬ IsSeparable twoQuquartSN2Raw := by
  unfold IsSeparable
  let wProbe : Fin 4 × Fin 4 → ℂ := (eb 0 1 - eb 1 0) + (eb 2 3 - eb 3 2)
  have hsym_orth : ∀ (i j a b : Fin 4),
      star (eb i j + eb j i) ⬝ᵥ (eb a b - eb b a) = 0 := by
    intro i j a b
    simp only [star_add, add_dotProduct, dotProduct_sub, star_eb_dotProduct, eb_apply_ite]
    ring
  have hdiag_orth : ∀ (i a b : Fin 4),
      star (eb i i) ⬝ᵥ (eb a b - eb b a) = 0 := by
    intro i a b
    simp only [dotProduct_sub, star_eb_dotProduct, eb_apply_ite]
    ring
  have hmul_anti : ∀ (a b : Fin 4), (a, b) ≠ (0, 1) → (b, a) ≠ (0, 1) →
      (a, b) ≠ (2, 3) → (b, a) ≠ (2, 3) →
      twoQuquartSN2Raw.mulVec (eb a b - eb b a) = 0 := by
    intro a b h1 h2 h3 h4
    have hw : star (eb (0 : Fin 4) 1 + eb 2 3) ⬝ᵥ (eb a b - eb b a) = 0 := by
      simp only [star_add, add_dotProduct, dotProduct_sub, star_eb_dotProduct]
      rw [eb_apply_of_ne h1.symm, eb_apply_of_ne h2.symm,
        eb_apply_of_ne h3.symm, eb_apply_of_ne h4.symm]
      ring
    unfold twoQuquartSN2Raw
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
      pureProj_mulVec_eq_zero_of_dotProduct_zero (hdiag_orth _ a b),
      pureProj_mulVec_eq_zero_of_dotProduct_zero (hsym_orth _ _ a b),
      pureProj_mulVec_eq_zero_of_dotProduct_zero hw, add_zero, smul_zero]
  have hmul_diff :
      twoQuquartSN2Raw.mulVec ((eb 0 1 - eb 1 0) - (eb 2 3 - eb 3 2)) = 0 := by
    let z : Fin 4 × Fin 4 → ℂ := (eb 0 1 - eb 1 0) - (eb 2 3 - eb 3 2)
    have hd : ∀ i : Fin 4, star (eb i i) ⬝ᵥ z = 0 := fun i => by
      dsimp [z]; rw [dotProduct_sub, hdiag_orth, hdiag_orth, sub_zero]
    have hs : ∀ i j : Fin 4, star (eb i j + eb j i) ⬝ᵥ z = 0 := fun i j => by
      dsimp [z]; rw [dotProduct_sub, hsym_orth, hsym_orth, sub_zero]
    have hw : star (eb (0 : Fin 4) 1 + eb 2 3) ⬝ᵥ z = 0 := by
      dsimp [z]
      simp [star_add, add_dotProduct, dotProduct_sub, star_eb_dotProduct, eb_apply_ite]
    change twoQuquartSN2Raw.mulVec z = 0
    unfold twoQuquartSN2Raw
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
      pureProj_mulVec_eq_zero_of_dotProduct_zero (hd _),
      pureProj_mulVec_eq_zero_of_dotProduct_zero (hs _ _),
      pureProj_mulVec_eq_zero_of_dotProduct_zero hw, add_zero, smul_zero]
  have hw_pos : star wProbe ⬝ᵥ twoQuquartSN2Raw.mulVec wProbe ≠ 0 := by
    have hd : ∀ i : Fin 4, star (eb i i) ⬝ᵥ wProbe = 0 := fun i => by
      dsimp [wProbe]; rw [dotProduct_add, hdiag_orth, hdiag_orth, add_zero]
    have hs : ∀ i j : Fin 4, star (eb i j + eb j i) ⬝ᵥ wProbe = 0 := fun i j => by
      dsimp [wProbe]; rw [dotProduct_add, hsym_orth, hsym_orth, add_zero]
    have hw : star (eb (0 : Fin 4) 1 + eb 2 3) ⬝ᵥ wProbe = 2 := by
      dsimp [wProbe]
      simp [star_add, add_dotProduct, dotProduct_add, dotProduct_sub, star_eb_dotProduct,
        eb_apply_ite]
      norm_num
    have hmul : twoQuquartSN2Raw.mulVec wProbe = (2 : ℂ) • (eb 0 1 + eb 2 3) := by
      unfold twoQuquartSN2Raw
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
        pureProj_mulVec_eq_zero_of_dotProduct_zero (hd _),
        pureProj_mulVec_eq_zero_of_dotProduct_zero (hs _ _),
        pureProj_mulVec, hw, zero_add, smul_zero]
    rw [hmul, dotProduct_smul]
    have hconj : star wProbe ⬝ᵥ (eb (0 : Fin 4) 1 + eb 2 3) = 2 := by
      have h1 : star (star (eb (0 : Fin 4) 1 + eb 2 3) ⬝ᵥ wProbe) =
          star wProbe ⬝ᵥ (eb 0 1 + eb 2 3) := by
        simp [dotProduct, mul_comm]
      rw [← h1, hw]; norm_num
    rw [hconj]
    norm_num
  refine not_inSchmidtCone_of_range_orthog twoQuquartSN2Raw wProbe hw_pos ?_
  intro ψ hker hSR1
  have hskew_eq : ∀ a b : Fin 4, star (eb a b - eb b a) ⬝ᵥ ψ = skewEntry ψ a b := by
    intro a b
    simp [star_sub, sub_dotProduct, star_eb_dotProduct, skewEntry]
  have h02 : skewEntry ψ 0 2 = 0 := by
    rw [← hskew_eq]; exact hker _ (hmul_anti 0 2 (by decide) (by decide) (by decide) (by decide))
  have h03 : skewEntry ψ 0 3 = 0 := by
    rw [← hskew_eq]; exact hker _ (hmul_anti 0 3 (by decide) (by decide) (by decide) (by decide))
  have h12 : skewEntry ψ 1 2 = 0 := by
    rw [← hskew_eq]; exact hker _ (hmul_anti 1 2 (by decide) (by decide) (by decide) (by decide))
  have h13 : skewEntry ψ 1 3 = 0 := by
    rw [← hskew_eq]; exact hker _ (hmul_anti 1 3 (by decide) (by decide) (by decide) (by decide))
  have hdiff : skewEntry ψ 0 1 - skewEntry ψ 2 3 = 0 := by
    have h := hker _ hmul_diff
    rwa [star_sub, sub_dotProduct, hskew_eq, hskew_eq] at h
  have hpf := skewPfaffian4_of_hasSchmidtRankAtMost_one hSR1
  unfold skewPfaffian4 at hpf
  rw [h02, h03, h12, h13] at hpf
  have h01_eq_23 : skewEntry ψ 2 3 = skewEntry ψ 0 1 := (sub_eq_zero.mp hdiff).symm
  rw [h01_eq_23] at hpf
  have hsq : skewEntry ψ 0 1 * skewEntry ψ 0 1 = 0 := by linear_combination hpf
  have h01 : skewEntry ψ 0 1 = 0 := mul_self_eq_zero.mp hsq
  dsimp [wProbe]
  rw [star_add, add_dotProduct, hskew_eq, hskew_eq, h01_eq_23, h01, add_zero]

/-- **Two-Ququart Schmidt-Number-`2` Benchmark Theorem** (`M_PPT(4, 4) ≥ 2`):
`twoQuquartSN2State` is a normalized PPT density state on `ℂ⁴ ⊗ ℂ⁴` of exact Schmidt number `2`
(`InSchmidtCone 2` and `¬ IsSeparable`). -/
theorem twoQuquartSN2State_benchmark :
    IsDensityState twoQuquartSN2State ∧
      IsPPT twoQuquartSN2State ∧
      InSchmidtCone 2 twoQuquartSN2State ∧
      ¬ IsSeparable twoQuquartSN2State := by
  have hpos : (0 : ℝ) ≤ (22 : ℝ)⁻¹ := by norm_num
  have hS2 : InSchmidtCone 2 twoQuquartSN2State :=
    inSchmidtCone_smul_of_nonneg hpos twoQuquartSN2Raw_inSchmidtCone_two
  refine ⟨⟨inSchmidtCone_posSemidef hS2, ?_⟩, ?_, hS2, ?_⟩
  · unfold twoQuquartSN2State
    rw [Matrix.trace_smul, twoQuquartSN2Raw_trace, smul_eq_mul]
    norm_num
  · unfold twoQuquartSN2State IsPPT
    refine ⟨inSchmidtCone_posSemidef hS2, ?_⟩
    rw [partialTransposeB_smul]
    have h1 : (((22 : ℝ)⁻¹ : ℝ) : ℂ) = algebraMap ℝ ℂ ((22 : ℝ)⁻¹) := rfl
    exact twoQuquartSN2Raw_isPPT.2.smul (a := ((22 : ℝ)⁻¹ : ℝ)) hpos
  · intro hsep
    apply twoQuquartSN2Raw_not_isSeparable
    have h22 : twoQuquartSN2Raw = ((22 : ℝ) : ℂ) • twoQuquartSN2State := by
      unfold twoQuquartSN2State
      rw [smul_smul]
      norm_num
    rw [h22]
    exact inSchmidtCone_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 22) hsep

/-! ### Part 2: Krebs–Gachechiladze `4 ⊗ 5` generalized grid PPT state of Schmidt number `3` -/

/-- Unnormalized trace-`31` `4 ⊗ 5` generalized grid operator `ρ^{4×5}` (Krebs & Gachechiladze,
*Phys. Rev. A* 113, 062428, 2026, Theorem 5). -/
def grid4x5Raw : Matrix (Fin 4 × Fin 5) (Fin 4 × Fin 5) ℂ :=
  pureProj (eb 0 0 + eb 1 1 + eb 2 2) +
  pureProj (eb 0 1 + eb 1 2) +
  pureProj (eb 1 0 - eb 2 1) +
  (3 : ℂ) • pureProj (eb 0 2 + eb 3 4) +
  (3 : ℂ) • pureProj (eb 2 0 + eb 3 3) +
  (3 : ℂ) • (pureProj (eb 3 0) + pureProj (eb 3 2) + pureProj (eb 2 3) + pureProj (eb 0 4))

/-- Explicit `10`-term sum-of-squares decomposition of `partialTransposeB grid4x5Raw`. -/
def grid4x5PT : Matrix (Fin 4 × Fin 5) (Fin 4 × Fin 5) ℂ :=
  pureProj (eb 0 2 + eb 1 1 - eb 2 0) +
  (2 : ℂ) • pureProj (eb 0 2 + eb 2 0) +
  pureProj (eb 0 1 + eb 1 0) +
  pureProj (eb 1 2 + eb 2 1) +
  pureProj (eb 0 0) +
  pureProj (eb 2 2) +
  (3 : ℂ) • pureProj (eb 0 4 + eb 3 2) +
  (3 : ℂ) • pureProj (eb 2 3 + eb 3 0) +
  (3 : ℂ) • pureProj (eb 3 4) +
  (3 : ℂ) • pureProj (eb 3 3)

/-- Normalized `4 ⊗ 5` density state `ρ_{4×5} = (1 / 31) • grid4x5Raw`. -/
noncomputable def grid4x5SN3State : Matrix (Fin 4 × Fin 5) (Fin 4 × Fin 5) ℂ :=
  (((31 : ℝ)⁻¹ : ℝ) : ℂ) • grid4x5Raw

theorem partialTransposeB_grid4x5Raw :
    partialTransposeB grid4x5Raw = grid4x5PT := by
  ext p q
  unfold grid4x5Raw grid4x5PT partialTransposeB
  simp only [Matrix.add_apply, Matrix.smul_apply, pureProj_apply, Pi.add_apply, Pi.sub_apply,
    star_add, star_sub, smul_eq_mul]
  simp only [add_mul, mul_add, sub_mul, mul_sub, eb_pt_cross]
  ring

theorem grid4x5Raw_inSchmidtCone_three :
    InSchmidtCone 3 grid4x5Raw := by
  have h1 : ∀ (i : Fin 4) (j : Fin 5), InSchmidtCone 3 (pureProj (eb i j)) := fun i j =>
    inSchmidtCone_mono (by decide : 1 ≤ 3) (inSchmidtCone_pureProj (hasSchmidtRankAtMost_eb i j))
  have h2 : ∀ (i₁ : Fin 4) (j₁ : Fin 5) (i₂ : Fin 4) (j₂ : Fin 5),
      InSchmidtCone 3 (pureProj (eb i₁ j₁ + eb i₂ j₂)) := fun i₁ j₁ i₂ j₂ =>
    inSchmidtCone_mono (by decide : 2 ≤ 3)
      (inSchmidtCone_pureProj
        (hasSchmidtRankAtMost_add (hasSchmidtRankAtMost_eb i₁ j₁) (hasSchmidtRankAtMost_eb i₂ j₂)))
  have h2sub : InSchmidtCone 3 (pureProj (eb (1 : Fin 4) (0 : Fin 5) - eb 2 1)) := by
    have hneg : HasSchmidtRankAtMost 1 (-eb (2 : Fin 4) (1 : Fin 5)) := by
      simpa using hasSchmidtRankAtMost_smul (-1 : ℂ) (hasSchmidtRankAtMost_eb (2 : Fin 4) (1 : Fin 5))
    rw [sub_eq_add_neg]
    exact inSchmidtCone_mono (by decide : 2 ≤ 3)
      (inSchmidtCone_pureProj (hasSchmidtRankAtMost_add (hasSchmidtRankAtMost_eb 1 0) hneg))
  have h3 : InSchmidtCone 3 (pureProj (eb (0 : Fin 4) (0 : Fin 5) + eb 1 1 + eb 2 2)) :=
    inSchmidtCone_pureProj
      (hasSchmidtRankAtMost_add
        (hasSchmidtRankAtMost_add (hasSchmidtRankAtMost_eb 0 0) (hasSchmidtRankAtMost_eb 1 1))
        (hasSchmidtRankAtMost_eb 2 2))
  have hs3 : ∀ {σ : Matrix (Fin 4 × Fin 5) (Fin 4 × Fin 5) ℂ},
      InSchmidtCone 3 σ → InSchmidtCone 3 ((3 : ℂ) • σ) := fun hσ => by
    simpa using inSchmidtCone_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) hσ
  unfold grid4x5Raw
  exact inSchmidtCone_add
    (inSchmidtCone_add
      (inSchmidtCone_add
        (inSchmidtCone_add
          (inSchmidtCone_add h3 (h2 0 1 1 2))
          h2sub)
        (hs3 (h2 0 2 3 4)))
      (hs3 (h2 2 0 3 3)))
    (hs3 (inSchmidtCone_add (inSchmidtCone_add (inSchmidtCone_add (h1 3 0) (h1 3 2))
      (h1 2 3)) (h1 0 4)))

theorem grid4x5Raw_isPPT :
    IsPPT grid4x5Raw := by
  refine ⟨inSchmidtCone_posSemidef grid4x5Raw_inSchmidtCone_three, ?_⟩
  rw [partialTransposeB_grid4x5Raw]
  unfold grid4x5PT
  have hp : ∀ ψ : Fin 4 × Fin 5 → ℂ, (pureProj ψ).PosSemidef := pureProj_posSemidef
  have hs : ∀ (c : ℝ) (hc : 0 ≤ c) (ψ : Fin 4 × Fin 5 → ℂ),
      ((c : ℂ) • pureProj ψ).PosSemidef := fun c hc ψ =>
    (hp ψ).smul (a := c) hc
  have h2 : ((2 : ℂ) • pureProj (eb (0 : Fin 4) (2 : Fin 5) + eb 2 0)).PosSemidef := by
    simpa using hs 2 (by norm_num) (eb 0 2 + eb 2 0)
  have h3a : ((3 : ℂ) • pureProj (eb (0 : Fin 4) (4 : Fin 5) + eb 3 2)).PosSemidef := by
    simpa using hs 3 (by norm_num) (eb 0 4 + eb 3 2)
  have h3b : ((3 : ℂ) • pureProj (eb (2 : Fin 4) (3 : Fin 5) + eb 3 0)).PosSemidef := by
    simpa using hs 3 (by norm_num) (eb 2 3 + eb 3 0)
  have h3c : ((3 : ℂ) • pureProj (eb (3 : Fin 4) (4 : Fin 5))).PosSemidef := by
    simpa using hs 3 (by norm_num) (eb 3 4)
  have h3d : ((3 : ℂ) • pureProj (eb (3 : Fin 4) (3 : Fin 5))).PosSemidef := by
    simpa using hs 3 (by norm_num) (eb 3 3)
  exact (((((((((hp _).add h2).add (hp _)).add (hp _)).add (hp _)).add (hp _)).add
    h3a).add h3b).add h3c).add h3d

theorem grid4x5Raw_trace :
    grid4x5Raw.trace = 31 := by
  have htr1 : ∀ (i : Fin 4) (j : Fin 5), (pureProj (eb i j)).trace = 1 := by
    intro i j; rw [pureProj_trace, star_eb_dotProduct, eb_apply_self]
  have htr2 : ∀ {i₁ : Fin 4} {j₁ : Fin 5} {i₂ : Fin 4} {j₂ : Fin 5},
      (i₂, j₂) ≠ (i₁, j₁) → (pureProj (eb i₁ j₁ + eb i₂ j₂)).trace = 2 := by
    intro i₁ j₁ i₂ j₂ hne
    rw [pureProj_trace, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      star_eb_dotProduct, star_eb_dotProduct, star_eb_dotProduct, star_eb_dotProduct,
      eb_apply_self, eb_apply_self, eb_apply_of_ne hne, eb_apply_of_ne hne.symm]
    norm_num
  have htr2sub : (pureProj (eb (1 : Fin 4) (0 : Fin 5) - eb 2 1)).trace = 2 := by
    rw [pureProj_trace, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      star_eb_dotProduct, star_eb_dotProduct, star_eb_dotProduct, star_eb_dotProduct,
      eb_apply_self, eb_apply_self,
      eb_apply_of_ne (by decide : ((2 : Fin 4), (1 : Fin 5)) ≠ (1, 0)),
      eb_apply_of_ne (by decide : ((1 : Fin 4), (0 : Fin 5)) ≠ (2, 1))]
    norm_num
  have htr3 : (pureProj (eb (0 : Fin 4) (0 : Fin 5) + eb 1 1 + eb 2 2)).trace = 3 := by
    rw [pureProj_trace, star_add, star_add, add_dotProduct, add_dotProduct]
    simp only [dotProduct_add, star_eb_dotProduct]
    rw [eb_apply_self, eb_apply_self, eb_apply_self,
      eb_apply_of_ne (by decide), eb_apply_of_ne (by decide), eb_apply_of_ne (by decide),
      eb_apply_of_ne (by decide), eb_apply_of_ne (by decide), eb_apply_of_ne (by decide)]
    norm_num
  unfold grid4x5Raw
  simp only [Matrix.trace_add, Matrix.trace_smul, htr3, htr2sub, htr1, smul_eq_mul]
  rw [htr2 (by decide), htr2 (by decide), htr2 (by decide)]
  norm_num

/-- `3 × 3` minor of a bipartite vector `ψ : m × n → ℂ` on rows `(r₀, r₁, r₂)` and columns
`(c₀, c₁, c₂)`. -/
def det3Minor {m n : Type*} (ψ : m × n → ℂ) (r₀ r₁ r₂ : m) (c₀ c₁ c₂ : n) : ℂ :=
  ψ (r₀, c₀) * (ψ (r₁, c₁) * ψ (r₂, c₂) - ψ (r₁, c₂) * ψ (r₂, c₁)) -
  ψ (r₀, c₁) * (ψ (r₁, c₀) * ψ (r₂, c₂) - ψ (r₁, c₂) * ψ (r₂, c₀)) +
  ψ (r₀, c₂) * (ψ (r₁, c₀) * ψ (r₂, c₁) - ψ (r₁, c₁) * ψ (r₂, c₀))

/-- Every `3 × 3` minor of a bipartite vector of Schmidt rank at most `2` vanishes identically. -/
theorem det3Minor_eq_zero_of_hasSchmidtRankAtMost_two {m n : Type*}
    {ψ : m × n → ℂ} (hψ : HasSchmidtRankAtMost 2 ψ) (r₀ r₁ r₂ : m) (c₀ c₁ c₂ : n) :
    det3Minor ψ r₀ r₁ r₂ c₀ c₁ c₂ = 0 := by
  rcases hψ with ⟨u, v, rfl⟩
  simp only [det3Minor, Fin.sum_univ_two, Finset.sum_apply, vecTensor_apply]
  ring

private theorem grid4x5Raw_mulVec_eq_zero_of_orth {z : Fin 4 × Fin 5 → ℂ}
    (h0 : star (eb 0 0 + eb 1 1 + eb 2 2) ⬝ᵥ z = 0)
    (h1 : star (eb 0 1 + eb 1 2) ⬝ᵥ z = 0)
    (h2 : star (eb 1 0 - eb 2 1) ⬝ᵥ z = 0)
    (h3 : star (eb 0 2 + eb 3 4) ⬝ᵥ z = 0)
    (h4 : star (eb 2 0 + eb 3 3) ⬝ᵥ z = 0)
    (h5 : star (eb 3 0) ⬝ᵥ z = 0)
    (h6 : star (eb 3 2) ⬝ᵥ z = 0)
    (h7 : star (eb 2 3) ⬝ᵥ z = 0)
    (h8 : star (eb 0 4) ⬝ᵥ z = 0) :
    grid4x5Raw.mulVec z = 0 := by
  unfold grid4x5Raw
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
    pureProj_mulVec_eq_zero_of_dotProduct_zero h0,
    pureProj_mulVec_eq_zero_of_dotProduct_zero h1,
    pureProj_mulVec_eq_zero_of_dotProduct_zero h2,
    pureProj_mulVec_eq_zero_of_dotProduct_zero h3,
    pureProj_mulVec_eq_zero_of_dotProduct_zero h4,
    pureProj_mulVec_eq_zero_of_dotProduct_zero h5,
    pureProj_mulVec_eq_zero_of_dotProduct_zero h6,
    pureProj_mulVec_eq_zero_of_dotProduct_zero h7,
    pureProj_mulVec_eq_zero_of_dotProduct_zero h8,
    add_zero, smul_zero]

private theorem eb_dot_eb {i₁ i₂ : Fin 4} {j₁ j₂ : Fin 5} (hne : (i₂, j₂) ≠ (i₁, j₁)) :
    eb i₂ j₂ (i₁, j₁) = 0 :=
  eb_apply_of_ne hne.symm

theorem grid4x5Raw_not_inSchmidtCone_two :
    ¬ InSchmidtCone 2 grid4x5Raw := by
  have hw_pos : star (eb (1 : Fin 4) (1 : Fin 5)) ⬝ᵥ grid4x5Raw.mulVec (eb 1 1) ≠ 0 := by
    have hmul : grid4x5Raw.mulVec (eb 1 1) = eb 0 0 + eb 1 1 + eb 2 2 := by
      unfold grid4x5Raw
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, pureProj_mulVec,
        star_add, star_sub, add_dotProduct, sub_dotProduct, star_eb_dotProduct, eb_apply_ite]
    rw [hmul, star_eb_dotProduct]
    simp [eb_apply_ite]
  refine not_inSchmidtCone_of_range_orthog grid4x5Raw (eb 1 1) hw_pos ?_
  intro ψ hker hSR2
  have hz03 : ψ (0, 3) = 0 := by
    rw [← star_eb_dotProduct 0 3 ψ]
    refine hker (eb 0 3) (grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp [star_add, star_sub, add_dotProduct, sub_dotProduct, star_eb_dotProduct, eb_apply_ite]
  have hz13 : ψ (1, 3) = 0 := by
    rw [← star_eb_dotProduct 1 3 ψ]
    refine hker (eb 1 3) (grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp [star_add, star_sub, add_dotProduct, sub_dotProduct, star_eb_dotProduct, eb_apply_ite]
  have hz14 : ψ (1, 4) = 0 := by
    rw [← star_eb_dotProduct 1 4 ψ]
    refine hker (eb 1 4) (grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp [star_add, star_sub, add_dotProduct, sub_dotProduct, star_eb_dotProduct, eb_apply_ite]
  have hz24 : ψ (2, 4) = 0 := by
    rw [← star_eb_dotProduct 2 4 ψ]
    refine hker (eb 2 4) (grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp [star_add, star_sub, add_dotProduct, sub_dotProduct, star_eb_dotProduct, eb_apply_ite]
  have hz31 : ψ (3, 1) = 0 := by
    rw [← star_eb_dotProduct 3 1 ψ]
    refine hker (eb 3 1) (grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp [star_add, star_sub, add_dotProduct, sub_dotProduct, star_eb_dotProduct, eb_apply_ite]
  have h00 : ψ (0, 0) = ψ (1, 1) := by
    refine sub_eq_zero.mp ?_
    have h := hker (eb 0 0 - eb 1 1) (by
      refine grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_sub,
          star_eb_dotProduct, eb_apply_ite])
    simpa [star_sub, sub_dotProduct, star_eb_dotProduct] using h
  have h22 : ψ (2, 2) = ψ (1, 1) := by
    refine sub_eq_zero.mp ?_
    have h := hker (eb 2 2 - eb 1 1) (by
      refine grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_sub,
          star_eb_dotProduct, eb_apply_ite])
    simpa [star_sub, sub_dotProduct, star_eb_dotProduct] using h
  have h12 : ψ (1, 2) = ψ (0, 1) := by
    refine sub_eq_zero.mp ?_
    have h := hker (eb 1 2 - eb 0 1) (by
      refine grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_sub,
          star_eb_dotProduct, eb_apply_ite])
    simpa [star_sub, sub_dotProduct, star_eb_dotProduct] using h
  have h21 : ψ (2, 1) = -ψ (1, 0) := by
    refine eq_neg_of_add_eq_zero_left ?_
    have h := hker (eb 2 1 + eb 1 0) (by
      refine grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
          star_eb_dotProduct, eb_apply_ite])
    simpa [star_add, add_dotProduct, star_eb_dotProduct] using h
  have h34 : ψ (3, 4) = ψ (0, 2) := by
    refine sub_eq_zero.mp ?_
    have h := hker (eb 3 4 - eb 0 2) (by
      refine grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_sub,
          star_eb_dotProduct, eb_apply_ite])
    simpa [star_sub, sub_dotProduct, star_eb_dotProduct] using h
  have h33 : ψ (3, 3) = ψ (2, 0) := by
    refine sub_eq_zero.mp ?_
    have h := hker (eb 3 3 - eb 2 0) (by
      refine grid4x5Raw_mulVec_eq_zero_of_orth ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_sub,
          star_eb_dotProduct, eb_apply_ite])
    simpa [star_sub, sub_dotProduct, star_eb_dotProduct] using h
  -- Five `3 × 3` minors of `Ψ_{4×5}` and the Nullstellensatz identity `2 ψ(1,1)^4 = 0`:
  have hm1 := det3Minor_eq_zero_of_hasSchmidtRankAtMost_two hSR2 0 1 3 0 1 3
  have hm2 := det3Minor_eq_zero_of_hasSchmidtRankAtMost_two hSR2 1 2 3 1 2 4
  have hm3 := det3Minor_eq_zero_of_hasSchmidtRankAtMost_two hSR2 0 1 3 1 2 3
  have hm4 := det3Minor_eq_zero_of_hasSchmidtRankAtMost_two hSR2 1 2 3 0 1 4
  have hm5 := det3Minor_eq_zero_of_hasSchmidtRankAtMost_two hSR2 0 1 2 0 1 2
  simp only [det3Minor, hz03, hz13, hz14, hz24, hz31, h00, h22, h12, h21, h34, h33]
    at hm1 hm2 hm3 hm4 hm5
  have hpow4 : (2 : ℂ) * ((ψ (1, 1)) ^ 2 * (ψ (1, 1)) ^ 2) = 0 := by
    linear_combination
      (2 : ℂ) * ψ (1, 1) * hm5 - (2 : ℂ) * ψ (1, 1) * hm3 - (2 : ℂ) * ψ (1, 1) * hm4 -
      ψ (0, 2) * hm1 - ψ (2, 0) * hm2
  have hp2 : (ψ (1, 1)) ^ 2 = 0 := by
    have h := (mul_eq_zero.mp hpow4).resolve_left (by norm_num)
    exact mul_self_eq_zero.mp h
  have hp1 : ψ (1, 1) = 0 := by
    rw [sq] at hp2
    exact mul_self_eq_zero.mp hp2
  rw [star_eb_dotProduct]
  exact hp1

/-- **Krebs–Gachechiladze `4 ⊗ 5` Schmidt-Number-`3` Benchmark Theorem** (`M_PPT(4, 5) ≥ 3`):
`grid4x5SN3State` is a normalized PPT density state on `ℂ⁴ ⊗ ℂ⁵` of exact Schmidt number `3`
(`InSchmidtCone 3` and `¬ InSchmidtCone 2`). -/
theorem grid4x5SN3State_benchmark :
    IsDensityState grid4x5SN3State ∧
      IsPPT grid4x5SN3State ∧
      InSchmidtCone 3 grid4x5SN3State ∧
      ¬ InSchmidtCone 2 grid4x5SN3State := by
  have hpos : (0 : ℝ) ≤ (31 : ℝ)⁻¹ := by norm_num
  have hS3 : InSchmidtCone 3 grid4x5SN3State :=
    inSchmidtCone_smul_of_nonneg hpos grid4x5Raw_inSchmidtCone_three
  refine ⟨⟨inSchmidtCone_posSemidef hS3, ?_⟩, ?_, hS3, ?_⟩
  · unfold grid4x5SN3State
    rw [Matrix.trace_smul, grid4x5Raw_trace, smul_eq_mul]
    norm_num
  · unfold grid4x5SN3State IsPPT
    refine ⟨inSchmidtCone_posSemidef hS3, ?_⟩
    rw [partialTransposeB_smul]
    exact grid4x5Raw_isPPT.2.smul (a := ((31 : ℝ)⁻¹ : ℝ)) hpos
  · intro hS2
    apply grid4x5Raw_not_inSchmidtCone_two
    have h31 : grid4x5Raw = ((31 : ℝ) : ℂ) • grid4x5SN3State := by
      unfold grid4x5SN3State
      rw [smul_smul]
      norm_num
    rw [h31]
    exact inSchmidtCone_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 31) hS2

end TruthMines.QuquartPPTSchmidtNumber
