module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import TruthMines.Results.GlobalAlignmentKernel.Defs

/-!
# Word Stretches, Equation (1), and Constant-Word Series Equation (2)

This module defines nondecreasing surjections (`Stretch m L : Fin (L + 1) → Fin (m + 1)`) and
proves:
* the Pascal decomposition `Stretch (m + 1) (L + 1) ≃ Stretch (m + 1) L ⊕ Stretch m L` and exact
  cardinality `Fintype.card (Stretch m L) = Nat.choose L m`;
* **Equation (1)** (`hasSum_stretchSum`): for any symmetric nonnegative local kernel `k` with
  geometric-divisibility transform `h = geomTransform k`,
  `HasSum (fun L ↦ stretchSum h u v L) (globalAlignmentKernel k u v)`;
* **Equation (2)** (`hasSum_constWord`): for constant words `constWord x m` and `constWord y n`,
  `HasSum (fun L ↦ (Nat.choose L m : ℝ) * (Nat.choose L n : ℝ) * h x y ^ (L + 1))
          (globalAlignmentKernel k (constWord x m) (constWord y n))`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Filter Topology

namespace TruthMines.Results.GlobalAlignmentKernel

/-! ### Nondecreasing surjections `Stretch m L` and Pascal decomposition -/

/-- A stretch of length `L + 1` of a word of length `m + 1`: a nondecreasing surjection
`Fin (L + 1) → Fin (m + 1)`. -/
@[ext]
structure Stretch (m L : ℕ) where
  toFun : Fin (L + 1) → Fin (m + 1)
  mono : Monotone toFun
  surj : Function.Surjective toFun

lemma Stretch.apply_zero {m L : ℕ} (a : Stretch m L) : a.toFun 0 = 0 := by
  obtain ⟨t, ht⟩ := a.surj 0
  have hle : a.toFun 0 ≤ a.toFun t := a.mono (Fin.zero_le t)
  rw [ht] at hle
  exact le_antisymm hle (Fin.zero_le _)

lemma Stretch.apply_last {m L : ℕ} (a : Stretch m L) : a.toFun (Fin.last L) = Fin.last m := by
  obtain ⟨t, ht⟩ := a.surj (Fin.last m)
  have hle : a.toFun t ≤ a.toFun (Fin.last L) := a.mono (Fin.le_last t)
  rw [ht] at hle
  exact le_antisymm (Fin.le_last _) hle

/-- Unique stretch of a length-1 word to length `L + 1`. -/
def stretchZeroEquiv (L : ℕ) : Stretch 0 L ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun y ↦ ⟨0, (Fin.eq_zero y).symm⟩⟩
  left_inv a := by ext t; simp [Fin.eq_zero (a.toFun t)]
  right_inv _ := rfl

/-- No surjection exists from `Fin 1` to `Fin (m + 2)`. -/
def stretchSuccZeroEquiv (m : ℕ) : Stretch (m + 1) 0 ≃ Empty where
  toFun a := by
    have h0 := a.apply_zero
    have hl := a.apply_last
    have h0l : (0 : Fin 1) = Fin.last 0 := rfl
    rw [← h0l, h0] at hl
    have := congrArg Fin.val hl
    simp at this
  invFun e := e.elim
  left_inv a := by
    have h0 := a.apply_zero
    have hl := a.apply_last
    have h0l : (0 : Fin 1) = Fin.last 0 := rfl
    rw [← h0l, h0] at hl
    have := congrArg Fin.val hl
    simp at this
  right_inv e := e.elim

/-- Extend a stretch `Fin (L + 1) → Fin (m + 2)` by repeating the final index `Fin.last (m + 1)`. -/
def extendStretchSame {m L : ℕ} (a : Stretch (m + 1) L) : Stretch (m + 1) (L + 1) where
  toFun := Fin.lastCases (Fin.last (m + 1)) a.toFun
  mono := by
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro _; exact le_rfl
    · intro hij
      exfalso
      exact not_lt.mpr hij (Fin.castSucc_lt_last j')
    · intro _
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      exact Fin.le_last _
    · intro hij
      simp only [Fin.lastCases_castSucc]
      exact a.mono (Fin.castSucc_le_castSucc_iff.mp hij)
  surj y := by
    obtain ⟨t, ht⟩ := a.surj y
    exact ⟨t.castSucc, by simpa using ht⟩

/-- Extend a stretch `Fin (L + 1) → Fin (m + 1)` by advancing to the new final index `Fin.last (m + 1)`. -/
def extendStretchStep {m L : ℕ} (a : Stretch m L) : Stretch (m + 1) (L + 1) where
  toFun := Fin.lastCases (Fin.last (m + 1)) (fun t ↦ (a.toFun t).castSucc)
  mono := by
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro _; exact le_rfl
    · intro hij
      exfalso
      exact not_lt.mpr hij (Fin.castSucc_lt_last j')
    · intro _
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      exact Fin.le_last _
    · intro hij
      simp only [Fin.lastCases_castSucc]
      exact Fin.castSucc_le_castSucc_iff.mpr (a.mono (Fin.castSucc_le_castSucc_iff.mp hij))
  surj y := by
    refine Fin.lastCases ?_ (fun y' ↦ ?_) y
    · exact ⟨Fin.last (L + 1), by simp⟩
    · obtain ⟨t, ht⟩ := a.surj y'
      exact ⟨t.castSucc, by simp [ht]⟩

/-- Pascal bijection `Stretch (m + 1) (L + 1) ≃ Stretch (m + 1) L ⊕ Stretch m L`. -/
def stretchSuccSuccEquiv (m L : ℕ) :
    Stretch (m + 1) (L + 1) ≃ Stretch (m + 1) L ⊕ Stretch m L where
  toFun a :=
    if h : a.toFun (Fin.last L).castSucc = Fin.last (m + 1) then
      Sum.inl
        { toFun := fun t ↦ a.toFun t.castSucc
          mono := fun _ _ hij ↦ a.mono (Fin.castSucc_le_castSucc_iff.mpr hij)
          surj := fun y ↦ by
            by_cases hy : y = Fin.last (m + 1)
            · exact ⟨Fin.last L, h.trans hy.symm⟩
            · obtain ⟨t, ht⟩ := a.surj y
              revert ht
              refine Fin.lastCases ?_ (fun t' ht ↦ ⟨t', ht⟩) t
              intro ht
              exfalso
              rw [a.apply_last] at ht
              exact hy ht.symm }
    else
      have hlt : ∀ t : Fin (L + 1), (a.toFun t.castSucc).val < m + 1 := by
        intro t
        have hle1 : a.toFun t.castSucc ≤ a.toFun (Fin.last L).castSucc :=
          a.mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last t))
        have hlt2 : a.toFun (Fin.last L).castSucc < Fin.last (m + 1) :=
          lt_of_le_of_ne (Fin.le_last _) h
        have hlt3 := lt_of_le_of_lt hle1 hlt2
        simpa [Fin.lt_def] using hlt3
      Sum.inr
        { toFun := fun t ↦ ⟨(a.toFun t.castSucc).val, hlt t⟩
          mono := fun _ _ hij ↦ a.mono (Fin.castSucc_le_castSucc_iff.mpr hij)
          surj := fun y ↦ by
            obtain ⟨t, ht⟩ := a.surj y.castSucc
            revert ht
            refine Fin.lastCases ?_ (fun t' ht ↦ ⟨t', Fin.ext (by simpa using congrArg Fin.val ht)⟩) t
            intro ht
            exfalso
            rw [a.apply_last] at ht
            have := congrArg Fin.val ht
            simp at this
            omega }
  invFun s :=
    match s with
    | Sum.inl a => extendStretchSame a
    | Sum.inr a => extendStretchStep a
  left_inv a := by
    dsimp only
    split_ifs with h
    · ext t
      refine Fin.lastCases ?_ (fun t' ↦ ?_) t
      · simp [extendStretchSame, a.apply_last]
      · simp [extendStretchSame]
    · ext t
      refine Fin.lastCases ?_ (fun t' ↦ ?_) t
      · simp [extendStretchStep, a.apply_last]
      · simp [extendStretchStep]
  right_inv s := by
    rcases s with a | a
    · have h : (extendStretchSame a).toFun (Fin.last L).castSucc = Fin.last (m + 1) := by
        simp [extendStretchSame, a.apply_last]
      dsimp only
      rw [dite_eq_left h]
      congr 1
      ext t
      simp [extendStretchSame]
    · have h : (extendStretchStep a).toFun (Fin.last L).castSucc ≠ Fin.last (m + 1) := by
        intro heq
        simp only [extendStretchStep, Fin.lastCases_castSucc] at heq
        have := congrArg Fin.val heq
        simp at this
        omega
      dsimp only
      rw [dite_eq_right h]
      congr 1
      ext t
      simp [extendStretchStep]

/-- Inductive `Fintype` instance on `Stretch m L`. -/
@[instance_reducible]
def mkFintypeStretch : ∀ m L : ℕ, Fintype (Stretch m L)
  | 0, L => Fintype.ofEquiv Unit (stretchZeroEquiv L).symm
  | m + 1, 0 => Fintype.ofEquiv Empty (stretchSuccZeroEquiv m).symm
  | m + 1, L + 1 =>
    letI := mkFintypeStretch (m + 1) L
    letI := mkFintypeStretch m L
    Fintype.ofEquiv (Stretch (m + 1) L ⊕ Stretch m L) (stretchSuccSuccEquiv m L).symm

instance (m L : ℕ) : Fintype (Stretch m L) := mkFintypeStretch m L

/-- There are exactly `Nat.choose L m` stretches of length `L + 1` of a word of length `m + 1`. -/
theorem card_stretch (m L : ℕ) : Fintype.card (Stretch m L) = Nat.choose L m := by
  induction L generalizing m with
  | zero =>
    cases m with
    | zero =>
      rw [Fintype.card_congr (stretchZeroEquiv 0), Fintype.card_unit]
      rfl
    | succ m =>
      rw [Fintype.card_congr (stretchSuccZeroEquiv m), Fintype.card_empty]
      rfl
  | succ L ih =>
    cases m with
    | zero =>
      rw [Fintype.card_congr (stretchZeroEquiv (L + 1)), Fintype.card_unit]
      simp
    | succ m =>
      rw [Fintype.card_congr (stretchSuccSuccEquiv m L), Fintype.card_sum, ih (m + 1), ih m,
        Nat.choose_succ_succ, add_comm]

/-! ### Stretch kernel sum `stretchSum` and its exact recurrence -/

/-- The degree-`(L + 1)` stretched kernel sum
`S_{L+1}(u, v) = ∑_{a ∈ A_{m,L+1}} ∑_{b ∈ A_{n,L+1}} ∏_{t=0}^L h(u_{a(t)}, v_{b(t)})`. -/
def stretchSum {α : Type*} (h : α → α → ℝ) (u v : NonemptyWord α) (L : ℕ) : ℝ :=
  ∑ a : Stretch u.predLen L, ∑ b : Stretch v.predLen L,
    ∏ t : Fin (L + 1), h (u.letter (a.toFun t)) (v.letter (b.toFun t))

lemma stretchSum_nonneg {α : Type*} {h : α → α → ℝ} (hh : ∀ x y, 0 ≤ h x y)
    (u v : NonemptyWord α) (L : ℕ) :
    0 ≤ stretchSum h u v L := by
  unfold stretchSum
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ hh _ _

private lemma prod_fin_succ_last {L : ℕ} (f : Fin (L + 2) → ℝ) :
    (∏ t : Fin (L + 2), f t) = f (Fin.last (L + 1)) * ∏ t : Fin (L + 1), f t.castSucc := by
  rw [Fin.prod_univ_castSucc, mul_comm]

lemma stretchSum_zero_zero {α : Type*} (h : α → α → ℝ) (u v : Fin 1 → α) (L : ℕ) :
    stretchSum h ⟨0, u⟩ ⟨0, v⟩ L = (h (u 0) (v 0)) ^ (L + 1) := by
  unfold stretchSum
  rw [← Equiv.sum_comp (stretchZeroEquiv L).symm]
  simp only [Fintype.sum_unique, stretchZeroEquiv, Equiv.coe_fn_symm_mk]
  rw [← Equiv.sum_comp (stretchZeroEquiv L).symm]
  simp only [Fintype.sum_unique, stretchZeroEquiv, Equiv.coe_fn_symm_mk, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma stretchSum_succ_zero_zero {α : Type*} (h : α → α → ℝ) {m : ℕ}
    (u : Fin (m + 2) → α) (v : Fin 1 → α) :
    stretchSum h ⟨m + 1, u⟩ ⟨0, v⟩ 0 = 0 := by
  unfold stretchSum
  rw [← Equiv.sum_comp (stretchSuccZeroEquiv m).symm]
  simp

lemma stretchSum_zero_succ_zero {α : Type*} (h : α → α → ℝ) {n : ℕ}
    (u : Fin 1 → α) (v : Fin (n + 2) → α) :
    stretchSum h ⟨0, u⟩ ⟨n + 1, v⟩ 0 = 0 := by
  unfold stretchSum
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [← Equiv.sum_comp (stretchSuccZeroEquiv n).symm]
  simp

lemma stretchSum_succ_succ_zero {α : Type*} (h : α → α → ℝ) {m n : ℕ}
    (u : Fin (m + 2) → α) (v : Fin (n + 2) → α) :
    stretchSum h ⟨m + 1, u⟩ ⟨n + 1, v⟩ 0 = 0 := by
  unfold stretchSum
  rw [← Equiv.sum_comp (stretchSuccZeroEquiv m).symm]
  simp

lemma stretchSum_succ_zero_succ {α : Type*} (h : α → α → ℝ) {m L : ℕ}
    (u : Fin (m + 2) → α) (v : Fin 1 → α) :
    stretchSum h ⟨m + 1, u⟩ ⟨0, v⟩ (L + 1) =
      h (u (Fin.last (m + 1))) (v 0) *
        (stretchSum h ⟨m + 1, u⟩ ⟨0, v⟩ L + stretchSum h (initWord u) ⟨0, v⟩ L) := by
  unfold stretchSum
  rw [← Equiv.sum_comp (stretchSuccSuccEquiv m L).symm, Fintype.sum_sum_type]
  have hsumB : ∀ (f : Stretch 0 (L + 1) → ℝ),
      (∑ b : Stretch 0 (L + 1), f b) = f ((stretchZeroEquiv (L + 1)).symm ()) := by
    intro f
    rw [← Equiv.sum_comp (stretchZeroEquiv (L + 1)).symm]
    simp
  have hsumB' : ∀ (f : Stretch 0 L → ℝ),
      (∑ b : Stretch 0 L, f b) = f ((stretchZeroEquiv L).symm ()) := by
    intro f
    rw [← Equiv.sum_comp (stretchZeroEquiv L).symm]
    simp
  simp_rw [hsumB, hsumB']
  have h1 : ∀ a : Stretch (m + 1) L,
      (∏ t : Fin (L + 2),
        h (u ((extendStretchSame a).toFun t)) (v (((stretchZeroEquiv (L + 1)).symm ()).toFun t))) =
      h (u (Fin.last (m + 1))) (v 0) *
        (∏ t : Fin (L + 1), h (u (a.toFun t)) (v (((stretchZeroEquiv L).symm ()).toFun t))) := by
    intro a
    rw [prod_fin_succ_last]
    simp [extendStretchSame, stretchZeroEquiv]
  have h2 : ∀ a : Stretch m L,
      (∏ t : Fin (L + 2),
        h (u ((extendStretchStep a).toFun t)) (v (((stretchZeroEquiv (L + 1)).symm ()).toFun t))) =
      h (u (Fin.last (m + 1))) (v 0) *
        (∏ t : Fin (L + 1), h ((initWord u).letter (a.toFun t))
          (v (((stretchZeroEquiv L).symm ()).toFun t))) := by
    intro a
    rw [prod_fin_succ_last]
    simp [extendStretchStep, stretchZeroEquiv, initWord]
  simp only [stretchSuccSuccEquiv, Equiv.coe_fn_symm_mk]
  dsimp only [initWord] at h2 ⊢
  simp_rw [h1, h2, ← Finset.mul_sum]
  rw [mul_add]
  convert rfl
  ext x
  exact ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ Finset.mem_univ x⟩

lemma stretchSum_zero_succ_succ {α : Type*} (h : α → α → ℝ) {n L : ℕ}
    (u : Fin 1 → α) (v : Fin (n + 2) → α) :
    stretchSum h ⟨0, u⟩ ⟨n + 1, v⟩ (L + 1) =
      h (u 0) (v (Fin.last (n + 1))) *
        (stretchSum h ⟨0, u⟩ ⟨n + 1, v⟩ L + stretchSum h ⟨0, u⟩ (initWord v) L) := by
  unfold stretchSum
  have hsumA : ∀ (f : Stretch 0 (L + 1) → ℝ),
      (∑ a : Stretch 0 (L + 1), f a) = f ((stretchZeroEquiv (L + 1)).symm ()) := by
    intro f; rw [← Equiv.sum_comp (stretchZeroEquiv (L + 1)).symm]; simp
  have hsumA' : ∀ (f : Stretch 0 L → ℝ),
      (∑ a : Stretch 0 L, f a) = f ((stretchZeroEquiv L).symm ()) := by
    intro f; rw [← Equiv.sum_comp (stretchZeroEquiv L).symm]; simp
  rw [hsumA, hsumA', hsumA', ← Equiv.sum_comp (stretchSuccSuccEquiv n L).symm, Fintype.sum_sum_type]
  have h1 : ∀ b : Stretch (n + 1) L,
      (∏ t : Fin (L + 2),
        h (u (((stretchZeroEquiv (L + 1)).symm ()).toFun t)) (v ((extendStretchSame b).toFun t))) =
      h (u 0) (v (Fin.last (n + 1))) *
        (∏ t : Fin (L + 1), h (u (((stretchZeroEquiv L).symm ()).toFun t)) (v (b.toFun t))) := by
    intro b
    rw [prod_fin_succ_last]
    simp [extendStretchSame, stretchZeroEquiv]
  have h2 : ∀ b : Stretch n L,
      (∏ t : Fin (L + 2),
        h (u (((stretchZeroEquiv (L + 1)).symm ()).toFun t)) (v ((extendStretchStep b).toFun t))) =
      h (u 0) (v (Fin.last (n + 1))) *
        (∏ t : Fin (L + 1), h (u (((stretchZeroEquiv L).symm ()).toFun t))
          ((initWord v).letter (b.toFun t))) := by
    intro b
    rw [prod_fin_succ_last]
    simp [extendStretchStep, stretchZeroEquiv, initWord]
  simp only [stretchSuccSuccEquiv, Equiv.coe_fn_symm_mk]
  dsimp only [initWord] at h2 ⊢
  simp_rw [h1, h2, ← Finset.mul_sum]
  rw [mul_add]
  convert rfl
  ext x
  exact ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ Finset.mem_univ x⟩

lemma stretchSum_succ_succ_succ {α : Type*} (h : α → α → ℝ) {m n L : ℕ}
    (u : Fin (m + 2) → α) (v : Fin (n + 2) → α) :
    stretchSum h ⟨m + 1, u⟩ ⟨n + 1, v⟩ (L + 1) =
      h (u (Fin.last (m + 1))) (v (Fin.last (n + 1))) *
        (stretchSum h ⟨m + 1, u⟩ ⟨n + 1, v⟩ L +
         stretchSum h (initWord u) ⟨n + 1, v⟩ L +
         stretchSum h ⟨m + 1, u⟩ (initWord v) L +
         stretchSum h (initWord u) (initWord v) L) := by
  unfold stretchSum
  rw [← Equiv.sum_comp (stretchSuccSuccEquiv m L).symm, Fintype.sum_sum_type]
  have hinner : ∀ a : Stretch (m + 1) (L + 1),
      (∑ b : Stretch (n + 1) (L + 1), ∏ t : Fin (L + 2), h (u (a.toFun t)) (v (b.toFun t))) =
      (∑ b : Stretch (n + 1) L,
        ∏ t : Fin (L + 2), h (u (a.toFun t)) (v ((extendStretchSame b).toFun t))) +
      (∑ b : Stretch n L,
        ∏ t : Fin (L + 2), h (u (a.toFun t)) (v ((extendStretchStep b).toFun t))) := by
    intro a
    rw [← Equiv.sum_comp (stretchSuccSuccEquiv n L).symm, Fintype.sum_sum_type]
    rfl
  simp only [stretchSuccSuccEquiv, Equiv.coe_fn_symm_mk]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hSS : ∀ (a : Stretch (m + 1) L) (b : Stretch (n + 1) L),
      (∏ t : Fin (L + 2), h (u ((extendStretchSame a).toFun t)) (v ((extendStretchSame b).toFun t))) =
      h (u (Fin.last (m + 1))) (v (Fin.last (n + 1))) *
        ∏ t : Fin (L + 1), h (u (a.toFun t)) (v (b.toFun t)) := by
    intro a b; rw [prod_fin_succ_last]; simp [extendStretchSame]
  have hST : ∀ (a : Stretch (m + 1) L) (b : Stretch n L),
      (∏ t : Fin (L + 2), h (u ((extendStretchSame a).toFun t)) (v ((extendStretchStep b).toFun t))) =
      h (u (Fin.last (m + 1))) (v (Fin.last (n + 1))) *
        ∏ t : Fin (L + 1), h (u (a.toFun t)) ((initWord v).letter (b.toFun t)) := by
    intro a b; rw [prod_fin_succ_last]; simp [extendStretchSame, extendStretchStep, initWord]
  have hTS : ∀ (a : Stretch m L) (b : Stretch (n + 1) L),
      (∏ t : Fin (L + 2), h (u ((extendStretchStep a).toFun t)) (v ((extendStretchSame b).toFun t))) =
      h (u (Fin.last (m + 1))) (v (Fin.last (n + 1))) *
        ∏ t : Fin (L + 1), h ((initWord u).letter (a.toFun t)) (v (b.toFun t)) := by
    intro a b; rw [prod_fin_succ_last]; simp [extendStretchSame, extendStretchStep, initWord]
  have hTT : ∀ (a : Stretch m L) (b : Stretch n L),
      (∏ t : Fin (L + 2), h (u ((extendStretchStep a).toFun t)) (v ((extendStretchStep b).toFun t))) =
      h (u (Fin.last (m + 1))) (v (Fin.last (n + 1))) *
        ∏ t : Fin (L + 1), h ((initWord u).letter (a.toFun t)) ((initWord v).letter (b.toFun t)) := by
    intro a b; rw [prod_fin_succ_last]; simp [extendStretchStep, initWord]
  dsimp only [initWord] at hST hTS hTT ⊢
  simp_rw [hSS, hST, hTS, hTT, ← Finset.mul_sum]
  have hreord : ∀ a b c d : ℝ, (a + b) + (c + d) = a + c + b + d := fun _ _ _ _ ↦ by ring
  rw [hreord, mul_add, mul_add, mul_add]
  convert rfl <;> (ext x; exact ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ Finset.mem_univ x⟩)

/-! ### Geometric recurrence `HasSum` lemma and Equations (1)–(2) -/

/-- If `0 ≤ h < 1`, `S 0 = 0`, `S (L + 1) = h * (S L + R L)` with `S, R ≥ 0`, and `HasSum R A`,
then `HasSum S ((h / (1 - h)) * A)`. -/
private lemma hasSum_of_geom_recurrence {h A : ℝ} {S R : ℕ → ℝ}
    (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hS_nn : ∀ L, 0 ≤ S L) (hR_nn : ∀ L, 0 ≤ R L)
    (hS0 : S 0 = 0) (hrec : ∀ L, S (L + 1) = h * (S L + R L))
    (hR : HasSum R A) :
    HasSum S ((h / (1 - h)) * A) := by
  have h1mh_pos : 0 < 1 - h := by linarith
  have h1mh_ne : 1 - h ≠ 0 := ne_of_gt h1mh_pos
  have hpart : ∀ N : ℕ,
      (1 - h) * (∑ L ∈ Finset.range (N + 1), S L) + h * S N =
        h * (∑ L ∈ Finset.range N, R L) := by
    intro N
    induction N with
    | zero =>
      simp [hS0]
    | succ N ih =>
      rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ R N]
      have hr := hrec N
      linarith
  have hbound : ∀ N : ℕ, ∑ L ∈ Finset.range N, S L ≤ (h / (1 - h)) * A := by
    intro N
    cases N with
    | zero =>
      have hA_nn : 0 ≤ A := hR.nonneg hR_nn
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (div_nonneg hh0 (le_of_lt h1mh_pos)) hA_nn
    | succ N =>
      have hle_A : ∑ L ∈ Finset.range N, R L ≤ A := by
        rw [← hR.tsum_eq]
        exact hR.summable.sum_le_tsum (Finset.range N) (fun L _ ↦ hR_nn L)
      have h1 : (1 - h) * (∑ L ∈ Finset.range (N + 1), S L) ≤ h * A := by
        have hp := hpart N
        have hS_term : 0 ≤ h * S N := mul_nonneg hh0 (hS_nn N)
        have hR_mul : h * (∑ L ∈ Finset.range N, R L) ≤ h * A :=
          mul_le_mul_of_nonneg_left hle_A hh0
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h1mh_pos]
      linarith
  have hSumS : Summable S := summable_of_sum_range_le hS_nn hbound
  have hLimLHS : Tendsto (fun N ↦ (1 - h) * (∑ L ∈ Finset.range (N + 1), S L) + h * S N)
      atTop (nhds ((1 - h) * (∑' L, S L) + h * 0)) := by
    have h1 : Tendsto (fun N ↦ ∑ L ∈ Finset.range (N + 1), S L) atTop (nhds (∑' L, S L)) :=
      (hSumS.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto S atTop (nhds 0) := hSumS.tendsto_atTop_zero
    exact (h1.const_mul (1 - h)).add (h2.const_mul h)
  have hLimRHS : Tendsto (fun N ↦ h * (∑ L ∈ Finset.range N, R L))
      atTop (nhds (h * A)) :=
    hR.tendsto_sum_nat.const_mul h
  have hLimEq : (1 - h) * (∑' L, S L) + h * 0 = h * A :=
    tendsto_nhds_unique (hLimLHS.congr fun N ↦ hpart N) hLimRHS
  have htsum_eq : (∑' L, S L) = (h / (1 - h)) * A := by
    rw [mul_zero, add_zero] at hLimEq
    rw [div_mul_eq_mul_div, eq_div_iff h1mh_ne]
    linarith
  rw [← htsum_eq]
  exact hSumS.hasSum

/-- **Equation (1)**: for every symmetric nonnegative local kernel `k` and all nonempty words `u, v`,
the global alignment kernel equals the infinite series of stretched `h`-sums. -/
theorem hasSum_stretchSum {α : Type*} {k : α → α → ℝ} (hk : IsLocalKernel k)
    (u v : NonemptyWord α) :
    HasSum (fun L ↦ stretchSum (geomTransform k) u v L) (globalAlignmentKernel k u v) := by
  have hind : ∀ s : ℕ, ∀ u v : NonemptyWord α, u.predLen + v.predLen = s →
      HasSum (fun L ↦ stretchSum (geomTransform k) u v L) (globalAlignmentKernel k u v) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro u v hs
      rcases u with ⟨m, u⟩
      rcases v with ⟨n, v⟩
      dsimp only at hs
      cases m with
      | zero =>
        cases n with
        | zero =>
          simp_rw [stretchSum_zero_zero]
          rw [globalAlignmentKernel_zero_zero]
          have hh0 := geomTransform_nonneg hk (u 0) (v 0)
          have hh1 := geomTransform_lt_one hk (u 0) (v 0)
          have hgeom := hasSum_geometric_of_lt_one hh0 hh1
          have hmul : HasSum (fun L : ℕ ↦ geomTransform k (u 0) (v 0) * (geomTransform k (u 0) (v 0)) ^ L)
              (geomTransform k (u 0) (v 0) * (1 - geomTransform k (u 0) (v 0))⁻¹) :=
            hgeom.mul_left _
          have hpow : ∀ L : ℕ, geomTransform k (u 0) (v 0) * (geomTransform k (u 0) (v 0)) ^ L =
              (geomTransform k (u 0) (v 0)) ^ (L + 1) := fun L ↦ by rw [pow_succ']
          simp_rw [hpow] at hmul
          rwa [← div_eq_mul_inv, geomTransform_div_one_sub hk] at hmul
        | succ n =>
          have hprev := ih (0 + n) (by omega) ⟨0, u⟩ (initWord v) rfl
          have hrec := hasSum_of_geom_recurrence
            (geomTransform_nonneg hk (u 0) (v (Fin.last (n + 1))))
            (geomTransform_lt_one hk (u 0) (v (Fin.last (n + 1))))
            (fun L ↦ stretchSum_nonneg (geomTransform_nonneg hk) _ _ L)
            (fun L ↦ stretchSum_nonneg (geomTransform_nonneg hk) _ _ L)
            (stretchSum_zero_succ_zero _ u v)
            (fun L ↦ stretchSum_zero_succ_succ _ u v)
            hprev
          rwa [geomTransform_div_one_sub hk, ← globalAlignmentKernel_zero_succ] at hrec
      | succ m =>
        cases n with
        | zero =>
          have hprev := ih (m + 0) (by omega) (initWord u) ⟨0, v⟩ rfl
          have hrec := hasSum_of_geom_recurrence
            (geomTransform_nonneg hk (u (Fin.last (m + 1))) (v 0))
            (geomTransform_lt_one hk (u (Fin.last (m + 1))) (v 0))
            (fun L ↦ stretchSum_nonneg (geomTransform_nonneg hk) _ _ L)
            (fun L ↦ stretchSum_nonneg (geomTransform_nonneg hk) _ _ L)
            (stretchSum_succ_zero_zero _ u v)
            (fun L ↦ stretchSum_succ_zero_succ _ u v)
            hprev
          rwa [geomTransform_div_one_sub hk, ← globalAlignmentKernel_succ_zero] at hrec
        | succ n =>
          have h1 := ih (m + (n + 1)) (by omega) (initWord u) ⟨n + 1, v⟩ rfl
          have h2 := ih ((m + 1) + n) (by omega) ⟨m + 1, u⟩ (initWord v) rfl
          have h3 := ih (m + n) (by omega) (initWord u) (initWord v) rfl
          have hR : HasSum (fun L ↦
              stretchSum (geomTransform k) (initWord u) ⟨n + 1, v⟩ L +
              stretchSum (geomTransform k) ⟨m + 1, u⟩ (initWord v) L +
              stretchSum (geomTransform k) (initWord u) (initWord v) L)
              (globalAlignmentKernel k (initWord u) ⟨n + 1, v⟩ +
               globalAlignmentKernel k ⟨m + 1, u⟩ (initWord v) +
               globalAlignmentKernel k (initWord u) (initWord v)) :=
            (h1.add h2).add h3
          have hrec := hasSum_of_geom_recurrence
            (geomTransform_nonneg hk (u (Fin.last (m + 1))) (v (Fin.last (n + 1))))
            (geomTransform_lt_one hk (u (Fin.last (m + 1))) (v (Fin.last (n + 1))))
            (fun L ↦ stretchSum_nonneg (geomTransform_nonneg hk) _ _ L)
            (fun L ↦ add_nonneg
              (add_nonneg (stretchSum_nonneg (geomTransform_nonneg hk) _ _ L)
                (stretchSum_nonneg (geomTransform_nonneg hk) _ _ L))
              (stretchSum_nonneg (geomTransform_nonneg hk) _ _ L))
            (stretchSum_succ_succ_zero _ u v)
            (fun L ↦ by
              rw [stretchSum_succ_succ_succ]
              ring)
            hR
          rwa [geomTransform_div_one_sub hk, ← globalAlignmentKernel_succ_succ] at hrec
  exact hind (u.predLen + v.predLen) u v rfl

/-- Constant-word stretch sum equals `C(L, m) * C(L, n) * h(x, y)^(L + 1)`. -/
lemma stretchSum_constWord {α : Type*} (h : α → α → ℝ) (x y : α) (m n L : ℕ) :
    stretchSum h (constWord x m) (constWord y n) L =
      (Nat.choose L m : ℝ) * (Nat.choose L n : ℝ) * (h x y) ^ (L + 1) := by
  unfold stretchSum constWord
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul,
    card_stretch]
  ring

/-- **Equation (2)**: exact series formula for the global alignment kernel on constant words
`x^{m+1}` and `y^{n+1}` (mixing arbitrary lengths `m + 1, n + 1 ≥ 1`). -/
theorem hasSum_constWord {α : Type*} {k : α → α → ℝ} (hk : IsLocalKernel k)
    (x y : α) (m n : ℕ) :
    HasSum (fun L : ℕ ↦ (Nat.choose L m : ℝ) * (Nat.choose L n : ℝ) * (geomTransform k x y) ^ (L + 1))
      (globalAlignmentKernel k (constWord x m) (constWord y n)) := by
  simpa [stretchSum_constWord] using hasSum_stretchSum hk (constWord x m) (constWord y n)

end TruthMines.Results.GlobalAlignmentKernel
