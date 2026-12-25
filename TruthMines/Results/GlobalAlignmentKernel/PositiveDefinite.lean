module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import TruthMines.Results.GlobalAlignmentKernel.Stretches

/-!
# Sufficiency of Geometric Divisibility and Specialization to Constant Words

This module proves:
* `psd_gram_factorization`: every real symmetric positive semidefinite matrix on `Fin n` factors as
  a finite Gram matrix `M i j = ∑ r : Fin n, B i r * B j r` (elementary inductive Cholesky / Schur
  complement proof);
* `isKernelPSD_globalAlignmentKernel_of_geomTransform` **(3 → 1)**: if `geomTransform k` is PSD on
  `α`, then `globalAlignmentKernel k` is PSD on all nonempty words `NonemptyWord α`;
* `isKernelPSD_constWord_of_globalAlignmentKernel` **(1 → 2)**: restriction of a PSD global
  alignment kernel to constant words `constWord x m` (mixing arbitrary lengths in the same Gram
  matrix).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Results.GlobalAlignmentKernel

/-! ### Finite real PSD Gram factorization (elementary Cholesky induction) -/

/-- Every symmetric PSD bilinear form on `Fin n` admits a finite feature representation
`M p q = ∑ r : Fin n, B p r * B q r`. -/
private lemma psd_gram_factorization :
    ∀ (n : ℕ) (M : Fin n → Fin n → ℝ),
      (∀ p q, M p q = M q p) →
      (∀ c : Fin n → ℝ, 0 ≤ ∑ p : Fin n, ∑ q : Fin n, c p * c q * M p q) →
      ∃ B : Fin n → Fin n → ℝ, ∀ p q, M p q = ∑ r : Fin n, B p r * B q r
  | 0, _, _, _ => ⟨fun p _ ↦ p.elim0, fun p _ ↦ p.elim0⟩
  | n + 1, M, hsym, hpsd => by
    have hd_nn : 0 ≤ M 0 0 := by
      have h0 := hpsd (fun p ↦ if p = 0 then 1 else 0)
      simpa [Fin.sum_univ_succ] using h0
    rcases eq_or_lt_of_le hd_nn with hd_eq | hd_pos
    · have hM00 : M 0 0 = 0 := hd_eq.symm
      have hrow0 : ∀ i : Fin n, M 0 i.succ = 0 := by
        intro i
        by_contra hne
        let t : ℝ := -(M i.succ i.succ + 1) / (2 * M 0 i.succ)
        let c : Fin (n + 1) → ℝ := fun p ↦ if p = 0 then t else if p = i.succ then 1 else 0
        have hval := hpsd c
        have hsum_eq : (∑ p : Fin (n + 1), ∑ q : Fin (n + 1), c p * c q * M p q) =
            2 * t * M 0 i.succ + M i.succ i.succ := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.sum_univ_succ, c, ↓reduceIte, Fin.succ_ne_zero, Fin.succ_inj,
            hM00, mul_zero, zero_add, mul_ite, ite_mul, mul_one, one_mul, zero_mul,
            Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          have hsym_i : M i.succ 0 = M 0 i.succ := hsym i.succ 0
          rw [hsym_i]
          ring
        rw [hsum_eq] at hval
        have h2ne : 2 * M 0 i.succ ≠ 0 := mul_ne_zero two_ne_zero hne
        have hcalc : 2 * t * M 0 i.succ + M i.succ i.succ = -1 := by
          dsimp only [t]
          have : 2 * (-(M i.succ i.succ + 1) / (2 * M 0 i.succ)) * M 0 i.succ =
              (-(M i.succ i.succ + 1) / (2 * M 0 i.succ)) * (2 * M 0 i.succ) := by ring
          rw [this, div_mul_cancel₀ _ h2ne]
          ring
        linarith
      let M' : Fin n → Fin n → ℝ := fun i j ↦ M i.succ j.succ
      have hsym' : ∀ i j, M' i j = M' j i := fun i j ↦ hsym i.succ j.succ
      have hpsd' : ∀ c : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * M' i j := by
        intro c
        have h := hpsd (Fin.cons 0 c)
        simpa [Fin.sum_univ_succ, M'] using h
      obtain ⟨B', hB'⟩ := psd_gram_factorization n M' hsym' hpsd'
      refine ⟨fun p r ↦ Fin.cases 0 (fun r' ↦ Fin.cases 0 (fun p' ↦ B' p' r') p) r, ?_⟩
      intro p q
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun p' ↦ ?_) p <;> refine Fin.cases ?_ (fun q' ↦ ?_) q
      · simp [hM00]
      · simp [hrow0 q']
      · simp [hsym p'.succ 0, hrow0 p']
      · simp [hB' p' q', M']
    · let d : ℝ := M 0 0
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      let M' : Fin n → Fin n → ℝ := fun i j ↦ M i.succ j.succ - M 0 i.succ * M 0 j.succ / d
      have hsym' : ∀ i j, M' i j = M' j i := by
        intro i j
        dsimp only [M']
        rw [hsym i.succ j.succ, mul_comm (M 0 i.succ) (M 0 j.succ)]
      have hpsd' : ∀ c : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * M' i j := by
        intro c
        set S : ℝ := ∑ i : Fin n, c i * M 0 i.succ
        let c0 : ℝ := -S / d
        let cExt : Fin (n + 1) → ℝ := Fin.cons c0 c
        have h := hpsd cExt
        have hexpand : (∑ p : Fin (n + 1), ∑ q : Fin (n + 1), cExt p * cExt q * M p q) =
            c0 * c0 * d + 2 * c0 * S + ∑ i : Fin n, ∑ j : Fin n, c i * c j * M i.succ j.succ := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.sum_univ_succ, cExt, Fin.cons_zero, Fin.cons_succ]
          have h1 : (∑ j : Fin n, c0 * c j * M 0 j.succ) = c0 * S := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          have h2 : (∑ i : Fin n, (c i * c0 * M i.succ 0 + ∑ j : Fin n, c i * c j * M i.succ j.succ)) =
              c0 * S + ∑ i : Fin n, ∑ j : Fin n, c i * c j * M i.succ j.succ := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hsym i.succ 0]
            ring
          rw [h1, h2]
          dsimp only [d]
          ring
        have hschur : (∑ i : Fin n, ∑ j : Fin n, c i * c j * M' i j) =
            (∑ i : Fin n, ∑ j : Fin n, c i * c j * M i.succ j.succ) - S * S / d := by
          have hsub : ∀ i j : Fin n, c i * c j * M' i j =
              c i * c j * M i.succ j.succ - c i * c j * (M 0 i.succ * M 0 j.succ / d) := by
            intro i j; dsimp only [M']; ring
          simp_rw [hsub, Finset.sum_sub_distrib]
          congr 1
          have hfac : (∑ i : Fin n, ∑ j : Fin n, c i * c j * (M 0 i.succ * M 0 j.succ / d)) =
              (∑ i : Fin n, c i * M 0 i.succ * (∑ j : Fin n, c j * M 0 j.succ)) / d := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
          rw [hfac, ← Finset.sum_mul]
        have hquad : c0 * c0 * d + 2 * c0 * S = -(S * S / d) := by
          dsimp only [c0]
          have h1 : (-S / d) * (-S / d) * d = S * S / d := by
            calc (-S / d) * (-S / d) * d = ((-S) * (-S) / d) * (d / d) := by ring
              _ = (S * S / d) * 1 := by rw [div_self hd_ne]; ring
              _ = S * S / d := mul_one _
          have h2 : 2 * (-S / d) * S = -(2 * (S * S / d)) := by ring
          rw [h1, h2]
          ring
        rw [hexpand, hquad] at h
        linarith
      obtain ⟨B', hB'⟩ := psd_gram_factorization n M' hsym' hpsd'
      let s : ℝ := Real.sqrt d
      have hs_sq : s * s = d := Real.mul_self_sqrt (le_of_lt hd_pos)
      refine ⟨fun p r ↦ Fin.cases (M 0 p / s) (fun r' ↦ Fin.cases 0 (fun p' ↦ B' p' r') p) r, ?_⟩
      intro p q
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hdiv : (M 0 p / s) * (M 0 q / s) = M 0 p * M 0 q / d := by
        rw [div_mul_div_comm, hs_sq]
      rw [hdiv]
      refine Fin.cases ?_ (fun p' ↦ ?_) p <;> refine Fin.cases ?_ (fun q' ↦ ?_) q
      · simp only [Fin.cases_zero, mul_zero, Finset.sum_const_zero, add_zero]
        dsimp only [d]
        rw [mul_div_cancel_right₀ _ hd_ne]
      · simp only [Fin.cases_zero, zero_mul, Finset.sum_const_zero, add_zero]
        dsimp only [d]
        rw [mul_div_cancel_left₀ _ hd_ne]
      · simp only [Fin.cases_zero, mul_zero, Finset.sum_const_zero, add_zero]
        rw [hsym p'.succ 0]
        dsimp only [d]
        rw [mul_div_cancel_right₀ _ hd_ne]
      · simp only [Fin.cases_succ]
        rw [← hB' p' q']
        dsimp only [M']
        ring

/-! ### Sufficiency (3 → 1) and specialization to constant words (1 → 2) -/

/-- Each degree-`(L + 1)` stretched kernel `stretchSum h` is PSD whenever `h` is PSD on `α`. -/
lemma stretchSum_quadraticForm_nonneg {α : Type*} {h : α → α → ℝ}
    (hpsd : IsKernelPSD h) {N : ℕ} (u : Fin N → NonemptyWord α) (c : Fin N → ℝ) (L : ℕ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j * stretchSum h (u i) (u j) L := by
  let ι := Σ i : Fin N, Fin ((u i).predLen + 1)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let letter : ι → α := fun p ↦ (u p.1).letter p.2
  let M : Fin (Fintype.card ι) → Fin (Fintype.card ι) → ℝ :=
    fun a b ↦ h (letter (e.symm a)) (letter (e.symm b))
  have hsymM : ∀ a b, M a b = M b a := fun a b ↦ hpsd.1 _ _
  have hpsdM : ∀ w : Fin (Fintype.card ι) → ℝ,
      0 ≤ ∑ a : Fin (Fintype.card ι), ∑ b : Fin (Fintype.card ι), w a * w b * M a b :=
    fun w ↦ hpsd.2 (Fintype.card ι) (fun a ↦ letter (e.symm a)) w
  obtain ⟨B, hB⟩ := psd_gram_factorization (Fintype.card ι) M hsymM hpsdM
  let φ : ι → Fin (Fintype.card ι) → ℝ := fun p r ↦ B (e p) r
  have hφ : ∀ p q : ι, h (letter p) (letter q) = ∑ r : Fin (Fintype.card ι), φ p r * φ q r := by
    intro p q
    have := hB (e p) (e q)
    simpa [M, φ] using this
  let F : Fin N → (Fin (L + 1) → Fin (Fintype.card ι)) → ℝ :=
    fun i ρ ↦ ∑ a : Stretch (u i).predLen L, ∏ t : Fin (L + 1), φ ⟨i, a.toFun t⟩ (ρ t)
  have hterm : ∀ i j : Fin N,
      stretchSum h (u i) (u j) L =
        ∑ ρ : Fin (L + 1) → Fin (Fintype.card ι), F i ρ * F j ρ := by
    intro i j
    unfold stretchSum
    have hinner : ∀ (a : Stretch (u i).predLen L) (b : Stretch (u j).predLen L),
        (∏ t : Fin (L + 1), h ((u i).letter (a.toFun t)) ((u j).letter (b.toFun t))) =
        ∑ ρ : Fin (L + 1) → Fin (Fintype.card ι),
          (∏ t : Fin (L + 1), φ ⟨i, a.toFun t⟩ (ρ t)) *
          (∏ t : Fin (L + 1), φ ⟨j, b.toFun t⟩ (ρ t)) := by
      intro a b
      have h1 : (∏ t : Fin (L + 1), h ((u i).letter (a.toFun t)) ((u j).letter (b.toFun t))) =
          ∏ t : Fin (L + 1), ∑ r : Fin (Fintype.card ι), φ ⟨i, a.toFun t⟩ r * φ ⟨j, b.toFun t⟩ r :=
        Finset.prod_congr rfl fun t _ ↦ hφ ⟨i, a.toFun t⟩ ⟨j, b.toFun t⟩
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ Finset.prod_mul_distrib
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hswap : ∀ a : Stretch (u i).predLen L,
        (∑ b : Stretch (u j).predLen L, ∑ ρ : Fin (L + 1) → Fin (Fintype.card ι),
          (∏ t : Fin (L + 1), φ ⟨i, a.toFun t⟩ (ρ t)) *
          (∏ t : Fin (L + 1), φ ⟨j, b.toFun t⟩ (ρ t))) =
        ∑ ρ : Fin (L + 1) → Fin (Fintype.card ι),
          (∏ t : Fin (L + 1), φ ⟨i, a.toFun t⟩ (ρ t)) *
          (∑ b : Stretch (u j).predLen L, ∏ t : Fin (L + 1), φ ⟨j, b.toFun t⟩ (ρ t)) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ ↦ (Finset.mul_sum ..).symm
    calc (∑ b : Stretch (u j).predLen L, ∑ a : Stretch (u i).predLen L,
            ∑ ρ : Fin (L + 1) → Fin (Fintype.card ι),
              (∏ t : Fin (L + 1), φ ⟨i, a.toFun t⟩ (ρ t)) *
              (∏ t : Fin (L + 1), φ ⟨j, b.toFun t⟩ (ρ t)))
        = ∑ a : Stretch (u i).predLen L, ∑ b : Stretch (u j).predLen L,
            ∑ ρ : Fin (L + 1) → Fin (Fintype.card ι),
              (∏ t : Fin (L + 1), φ ⟨i, a.toFun t⟩ (ρ t)) *
              (∏ t : Fin (L + 1), φ ⟨j, b.toFun t⟩ (ρ t)) := Finset.sum_comm
      _ = ∑ a : Stretch (u i).predLen L, ∑ ρ : Fin (L + 1) → Fin (Fintype.card ι),
            (∏ t : Fin (L + 1), φ ⟨i, a.toFun t⟩ (ρ t)) *
            (∑ b : Stretch (u j).predLen L, ∏ t : Fin (L + 1), φ ⟨j, b.toFun t⟩ (ρ t)) :=
          Finset.sum_congr rfl fun a _ ↦ hswap a
      _ = ∑ ρ : Fin (L + 1) → Fin (Fintype.card ι),
            ∑ a : Stretch (u i).predLen L,
              (∏ t : Fin (L + 1), φ ⟨i, a.toFun t⟩ (ρ t)) *
              (∑ b : Stretch (u j).predLen L, ∏ t : Fin (L + 1), φ ⟨j, b.toFun t⟩ (ρ t)) :=
          Finset.sum_comm
      _ = ∑ ρ : Fin (L + 1) → Fin (Fintype.card ι), F i ρ * F j ρ :=
          Finset.sum_congr rfl fun ρ _ ↦ (Finset.sum_mul ..).symm
  have hsq : (∑ i : Fin N, ∑ j : Fin N, c i * c j * stretchSum h (u i) (u j) L) =
      ∑ ρ : Fin (L + 1) → Fin (Fintype.card ι), (∑ i : Fin N, c i * F i ρ) ^ 2 := by
    simp_rw [hterm]
    have hmul : ∀ i j : Fin N,
        c i * c j * (∑ ρ, F i ρ * F j ρ) = ∑ ρ, (c i * F i ρ) * (c j * F j ρ) := by
      intro i j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ by ring
    simp_rw [hmul]
    calc (∑ i : Fin N, ∑ j : Fin N, ∑ ρ, (c i * F i ρ) * (c j * F j ρ))
        = ∑ i : Fin N, ∑ ρ, ∑ j : Fin N, (c i * F i ρ) * (c j * F j ρ) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ρ, ∑ i : Fin N, ∑ j : Fin N, (c i * F i ρ) * (c j * F j ρ) := Finset.sum_comm
      _ = ∑ ρ, (∑ i : Fin N, c i * F i ρ) ^ 2 := by
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
  rw [hsq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **(3 → 1)**: If the geometric-divisibility transform `geomTransform k` is PSD on `α`, then the
global alignment kernel `globalAlignmentKernel k` is PSD on all nonempty words `NonemptyWord α`. -/
theorem isKernelPSD_globalAlignmentKernel_of_geomTransform
    {α : Type*} {k : α → α → ℝ} (hk : IsLocalKernel k)
    (hpsd : IsKernelPSD (geomTransform k)) :
    IsKernelPSD (globalAlignmentKernel k) := by
  refine ⟨globalAlignmentKernel_symm hk.1, fun N u c ↦ ?_⟩
  have hsum : HasSum (fun L : ℕ ↦ ∑ i : Fin N, ∑ j : Fin N,
      c i * c j * stretchSum (geomTransform k) (u i) (u j) L)
      (∑ i : Fin N, ∑ j : Fin N, c i * c j * globalAlignmentKernel k (u i) (u j)) := by
    refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
    exact (hasSum_stretchSum hk (u i) (u j)).mul_left (c i * c j)
  exact hsum.nonneg fun L ↦ stretchSum_quadraticForm_nonneg hpsd u c L

/-- **(1 → 2)**: If `globalAlignmentKernel k` is PSD on all nonempty words, then its restriction to
constant words `constWord x m` (mixing arbitrary lengths in the same Gram matrix) is PSD. -/
theorem isKernelPSD_constWord_of_globalAlignmentKernel
    {α : Type*} {k : α → α → ℝ}
    (hpsd : IsKernelPSD (globalAlignmentKernel k)) :
    IsKernelPSD (fun p q : α × ℕ ↦ globalAlignmentKernel k (constWord p.1 p.2) (constWord q.1 q.2)) :=
  ⟨fun p q ↦ hpsd.1 (constWord p.1 p.2) (constWord q.1 q.2),
   fun N p c ↦ hpsd.2 N (fun i ↦ constWord (p i).1 (p i).2) c⟩

end TruthMines.Results.GlobalAlignmentKernel
