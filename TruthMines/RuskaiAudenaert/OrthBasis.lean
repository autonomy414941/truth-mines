import TruthMines.RuskaiAudenaert.Rank
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Orthogonal traceless Hermitian basis and first-k-row/column star basis

Constructs:
1. An explicit pairwise-orthogonal family of `m^2 - 1` nonzero traceless
   Hermitian matrices in `Mat (Fin m)`.
2. An explicit spanning family of `2*k*r - k^2` Hermitian matrices in `Mat (Fin r)`
   for the first `k` rows and columns, such that any Hermitian matrix orthogonal
   to all of them vanishes in the first `k` rows and columns.
-/

noncomputable section

namespace TruthMines.RuskaiAudenaert

open Matrix

/-- Strict upper-triangular pairs in `Fin m × Fin m`. -/
abbrev OffPair (m : ℕ) := { p : Fin m × Fin m // p.1 < p.2 }

/-- Index set of cardinality `m^2 - 1` for an orthogonal basis of traceless
Hermitian `m × m` matrices: `m - 1` Helmert diagonals, plus real and imaginary
off-diagonal pairs. -/
abbrev TracelessIdx (m : ℕ) := Fin (m - 1) ⊕ OffPair m ⊕ OffPair m

/-- Strict upper-triangular pairs with row index `< k` in `Fin r`. -/
abbrev StarOffPair (r k : ℕ) := { p : Fin k × Fin r // p.1.1 < p.2.1 }

/-- Index set of cardinality `2*k*r - k^2` for Hermitian matrices supported on
the first `k` rows and columns of `Mat (Fin r)`. -/
abbrev StarIdx (r k : ℕ) := Fin k ⊕ StarOffPair r k ⊕ StarOffPair r k

theorem card_offPair_mul_two (m : ℕ) : 2 * Fintype.card (OffPair m) = m * (m - 1) := by
  have h1 : Fintype.card (OffPair m) =
      ∑ a : Fin m, (Finset.univ.filter fun b : Fin m => a < b).card := by
    rw [Fintype.card_subtype]
    have hcard : (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).card =
        (Finset.univ.sigma fun a : Fin m => Finset.univ.filter fun b : Fin m => a < b).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp; simp_all
      · intro p₁ _ p₂ _ h; exact Prod.ext (by simpa using congrArg Sigma.fst h)
          (by cases p₁; cases p₂; simp at h; exact h.2)
      · intro s hs; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        exact ⟨(s.1, s.2), by simp [hs], rfl⟩
    rw [hcard, Finset.card_sigma]
  rw [h1]
  have hcard : ∀ a : Fin m, (Finset.univ.filter fun b : Fin m => a < b).card = m - 1 - a.1 := by
    intro a
    have hbij : (Finset.univ.filter fun b : Fin m => a < b).card = (Finset.Ioo a.1 m).card := by
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_Ioo.mpr ⟨hb, b.2⟩
      · intro b₁ _ b₂ _ h; exact Fin.ext h
      · intro x hx
        rw [Finset.mem_Ioo] at hx
        exact ⟨⟨x, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  simp_rw [hcard]
  cases m with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [Fin.sum_univ_eq_sum_range (fun i => n - i)]
    clear h1 hcard
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, add_zero]
      have hshift : ∑ i ∈ Finset.range (n + 1), (n + 1 - i) =
          (∑ i ∈ Finset.range (n + 1), (n - i)) + (n + 1) := by
        have : ∀ i ∈ Finset.range (n + 1), n + 1 - i = (n - i) + 1 := by
          intro i hi; rw [Finset.mem_range] at hi; omega
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_one]
      rw [hshift, mul_add, ih]
      ring

theorem card_tracelessIdx {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (TracelessIdx m) = m * m - 1 := by
  simp only [TracelessIdx, Fintype.card_sum, Fintype.card_fin]
  have h := card_offPair_mul_two m
  have hmul : m * (m - 1) = m * m - m := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hle : m ≤ m * m := Nat.le_mul_self m
  omega

theorem card_starOffPair_mul_two {r k : ℕ} (hk : k ≤ r) :
    2 * Fintype.card (StarOffPair r k) + k = 2 * k * r - k * k := by
  have h1 : Fintype.card (StarOffPair r k) =
      ∑ a : Fin k, (Finset.univ.filter fun b : Fin r => a.1 < b.1).card := by
    rw [Fintype.card_subtype]
    have hcard : (Finset.univ.filter fun p : Fin k × Fin r => p.1.1 < p.2.1).card =
        (Finset.univ.sigma fun a : Fin k => Finset.univ.filter fun b : Fin r => a.1 < b.1).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp; simp_all
      · intro p₁ _ p₂ _ h; exact Prod.ext (by simpa using congrArg Sigma.fst h)
          (by cases p₁; cases p₂; simp at h; exact h.2)
      · intro s hs; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        exact ⟨(s.1, s.2), by simp [hs], rfl⟩
    rw [hcard, Finset.card_sigma]
  rw [h1]
  have hcard : ∀ a : Fin k, (Finset.univ.filter fun b : Fin r => a.1 < b.1).card = r - 1 - a.1 := by
    intro a
    have hbij : (Finset.univ.filter fun b : Fin r => a.1 < b.1).card = (Finset.Ioo a.1 r).card := by
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_Ioo.mpr ⟨hb, b.2⟩
      · intro b₁ _ b₂ _ h; exact Fin.ext h
      · intro x hx
        rw [Finset.mem_Ioo] at hx
        exact ⟨⟨x, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun i => r - 1 - i)]
  clear h1 hcard
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ r := Nat.le_of_succ_le hk
    rw [Finset.sum_range_succ, mul_add]
    have hih := ih hk'
    have hle : k * k ≤ 2 * k * r := by nlinarith
    have hle2 : (k + 1) * (k + 1) ≤ 2 * (k + 1) * r := by nlinarith
    zify [hle, hle2, hk, hk'] at hih ⊢
    have : ((r - 1 - k : ℕ) : ℤ) = (r : ℤ) - 1 - (k : ℤ) := by omega
    rw [this]
    linarith

theorem card_starIdx {r k : ℕ} (hk : k ≤ r) :
    Fintype.card (StarIdx r k) = 2 * k * r - k * k := by
  simp only [StarIdx, Fintype.card_sum, Fintype.card_fin]
  have h := card_starOffPair_mul_two hk
  omega

/-- Elementary off-diagonal Hermitian matrix `c • E_{a,b} + conj(c) • E_{b,a}`. -/
def offMat {n : ℕ} (a b : Fin n) (c : ℂ) : Mat (Fin n) :=
  Matrix.of fun u v =>
    (if u = a ∧ v = b then c else 0) + (if u = b ∧ v = a then star c else 0)

theorem offMat_isHermitian {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : ℂ) :
    (offMat a b c).IsHermitian := by
  ext u v
  simp only [offMat, conjTranspose_apply, of_apply]
  by_cases h1 : u = a ∧ v = b
  · rcases h1 with ⟨rfl, rfl⟩; simp [hab, hab.symm]
  · by_cases h2 : u = b ∧ v = a
    · rcases h2 with ⟨rfl, rfl⟩; simp [hab, hab.symm]
    · have h1' : ¬ (v = b ∧ u = a) := fun h => h1 ⟨h.2, h.1⟩
      have h2' : ¬ (v = a ∧ u = b) := fun h => h2 ⟨h.2, h.1⟩
      simp [h1, h2, h1', h2']

theorem trace_offMat_mul {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : ℂ) (X : Mat (Fin n)) :
    (offMat a b c * X).trace = c * X b a + star c * X a b := by
  simp only [offMat, trace, diag_apply, mul_apply, of_apply]
  have hinner : ∀ u : Fin n,
      (∑ v : Fin n, ((if u = a ∧ v = b then c else 0) +
        (if u = b ∧ v = a then star c else 0)) * X v u) =
      (if u = a then c * X b a else 0) + (if u = b then star c * X a b else 0) := by
    intro u
    by_cases hua : u = a
    · subst hua
      rw [Finset.sum_eq_single b]
      · simp [hab, hab.symm]
      · intro v _ hvb; simp [hvb, hab]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · by_cases hub : u = b
      · subst hub
        rw [Finset.sum_eq_single a]
        · simp [hab, hab.symm]
        · intro v _ hva; simp [hva, hab.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      · refine (Finset.sum_eq_zero fun v _ => by simp [hua, hub]).trans (by simp [hua, hub])
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The orthogonal traceless Hermitian basis matrices in `Mat (Fin m)`. -/
def tracelessMat {m : ℕ} : TracelessIdx m → Mat (Fin m)
  | Sum.inl i =>
      Matrix.diagonal fun a : Fin m =>
        if a.1 ≤ i.1 then (1 : ℂ)
        else if a.1 = i.1 + 1 then -((i.1 + 1 : ℕ) : ℂ)
        else 0
  | Sum.inr (Sum.inl ⟨⟨a, b⟩, _⟩) => offMat a b 1
  | Sum.inr (Sum.inr ⟨⟨a, b⟩, _⟩) => offMat a b Complex.I

theorem tracelessMat_isHermitian {m : ℕ} (x : TracelessIdx m) :
    (tracelessMat x).IsHermitian := by
  rcases x with i | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
  · ext u v
    simp only [tracelessMat, conjTranspose_apply, diagonal_apply]
    by_cases huv : u = v
    · subst huv; split_ifs <;> simp
    · simp [huv, Ne.symm huv]
  · exact offMat_isHermitian (ne_of_lt hab) 1
  · exact offMat_isHermitian (ne_of_lt hab) Complex.I

private theorem card_fin_le {m : ℕ} (i : Fin (m - 1)) :
    (Finset.univ.filter fun a : Fin m => a.1 ≤ i.1).card = i.1 + 1 := by
  have hbij : (Finset.univ.filter fun a : Fin m => a.1 ≤ i.1).card =
      (Finset.range (i.1 + 1)).card := by
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
    · intro a₁ _ a₂ _ h; exact Fin.ext h
    · intro x hx
      rw [Finset.mem_range] at hx
      exact ⟨⟨x, by omega⟩, by simp; omega, rfl⟩
  rw [hbij, Finset.card_range]

theorem tracelessMat_trace {m : ℕ} (x : TracelessIdx m) :
    (tracelessMat x).trace = 0 := by
  rcases x with i | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
  · simp only [tracelessMat, trace_diagonal]
    have hi : i.1 + 1 < m := by omega
    let ip1 : Fin m := ⟨i.1 + 1, hi⟩
    have h1 : ∀ a : Fin m,
        (if a.1 ≤ i.1 then (1 : ℂ) else if a.1 = i.1 + 1 then -((i.1 + 1 : ℕ) : ℂ) else 0) =
        (if a.1 ≤ i.1 then (1 : ℂ) else 0) + (if a = ip1 then -((i.1 + 1 : ℕ) : ℂ) else 0) := by
      intro a
      by_cases hle : a.1 ≤ i.1
      · have hne : a ≠ ip1 := by intro h; rw [h] at hle; simp [ip1] at hle
        simp [hle, hne]
      · have hiff : a.1 = i.1 + 1 ↔ a = ip1 := by simp [Fin.ext_iff, ip1]
        simp [hle, hiff]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_boole, card_fin_le i]
    ring
  · have h := trace_offMat_mul (ne_of_lt hab) 1 (1 : Mat (Fin m))
    rw [mul_one] at h
    have hne : a ≠ b := ne_of_lt hab
    simp [tracelessMat, h, hne, hne.symm]
  · have h := trace_offMat_mul (ne_of_lt hab) Complex.I (1 : Mat (Fin m))
    rw [mul_one] at h
    have hne : a ≠ b := ne_of_lt hab
    simp [tracelessMat, h, hne, hne.symm]

theorem tracelessMat_orth {m : ℕ} {x y : TracelessIdx m} (hxy : x ≠ y) :
    (tracelessMat x * tracelessMat y).trace = 0 := by
  have hdiag_off : ∀ (i : Fin (m - 1)) (a b : Fin m) (hab : a < b) (c : ℂ),
      (tracelessMat (Sum.inl i) * offMat a b c).trace = 0 := by
    intro i a b hab c
    rw [Matrix.trace_mul_comm, trace_offMat_mul (ne_of_lt hab) c]
    have hne : a ≠ b := ne_of_lt hab
    simp [tracelessMat, hne, hne.symm]
  have hoff_diag : ∀ (a b : Fin m) (hab : a < b) (c : ℂ) (j : Fin (m - 1)),
      (offMat a b c * tracelessMat (Sum.inl j)).trace = 0 := by
    intro a b hab c j
    rw [Matrix.trace_mul_comm]
    exact hdiag_off j a b hab c
  rcases x with i | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩ <;>
    rcases y with j | ⟨⟨c, d⟩, hcd⟩ | ⟨⟨c, d⟩, hcd⟩
  · have hij : i ≠ j := fun h => hxy (congrArg Sum.inl h)
    have hlt_case : ∀ (i j : Fin (m - 1)), i.1 < j.1 →
        (tracelessMat (Sum.inl i) * tracelessMat (Sum.inl j)).trace = 0 := by
      intro i j hlt
      simp only [tracelessMat, diagonal_mul_diagonal, trace_diagonal]
      have hi : i.1 + 1 < m := by omega
      let ip1 : Fin m := ⟨i.1 + 1, hi⟩
      have hterm : ∀ u : Fin m,
          ((if u.1 ≤ i.1 then (1 : ℂ) else if u.1 = i.1 + 1 then -((i.1 + 1 : ℕ) : ℂ) else 0) *
           (if u.1 ≤ j.1 then (1 : ℂ) else if u.1 = j.1 + 1 then -((j.1 + 1 : ℕ) : ℂ) else 0)) =
          (if u.1 ≤ i.1 then (1 : ℂ) else 0) + (if u = ip1 then -((i.1 + 1 : ℕ) : ℂ) else 0) := by
        intro u
        by_cases hle : u.1 ≤ i.1
        · have hlej : u.1 ≤ j.1 := by omega
          have hne : u ≠ ip1 := by intro h; rw [h] at hle; simp [ip1] at hle
          simp [hle, hlej, hne]
        · by_cases heq : u.1 = i.1 + 1
          · have hlej : u.1 ≤ j.1 := by omega
            have hueq : u = ip1 := Fin.ext heq
            rw [ite_eq_right_iff.mpr (fun h => (hle h).elim),
              ite_eq_left_iff.mpr (fun h => (h heq).elim),
              ite_eq_left_iff.mpr (fun h => (h hlej).elim),
              ite_eq_right_iff.mpr (fun h => (hle h).elim),
              ite_eq_left_iff.mpr (fun h => (h hueq).elim)]
            ring
          · have hne : u ≠ ip1 := fun h => heq (congrArg Fin.val h)
            simp [hle, heq, hne]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_boole, card_fin_le i]
      ring
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt_case i j hlt
    · rw [Matrix.trace_mul_comm]; exact hlt_case j i hgt
  · exact hdiag_off i c d hcd 1
  · exact hdiag_off i c d hcd Complex.I
  · exact hoff_diag a b hab 1 j
  · have hne : (a, b) ≠ (c, d) := fun h => hxy (by congr 2; exact Subtype.ext h)
    rw [tracelessMat, tracelessMat, trace_offMat_mul (ne_of_lt hab) 1]
    simp only [offMat, of_apply]
    have h1 : ¬ (b = c ∧ a = d) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hab hcd
    have h2 : ¬ (a = c ∧ b = d) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    have h3 : ¬ (b = d ∧ a = c) := fun h => h2 ⟨h.2, h.1⟩
    have h4 : ¬ (a = d ∧ b = c) := fun h => h1 ⟨h.2, h.1⟩
    simp [h1, h2, h3, h4]
  · rw [tracelessMat, tracelessMat, trace_offMat_mul (ne_of_lt hab) 1]
    simp only [offMat, of_apply]
    by_cases heq : (a, b) = (c, d)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hne : a ≠ b := ne_of_lt hab
      simp [hne, hne.symm]
    · have h1 : ¬ (b = c ∧ a = d) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hab hcd
      have h2 : ¬ (a = c ∧ b = d) := by rintro ⟨rfl, rfl⟩; exact heq rfl
      have h3 : ¬ (b = d ∧ a = c) := fun h => h2 ⟨h.2, h.1⟩
      have h4 : ¬ (a = d ∧ b = c) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h3, h4]
  · exact hoff_diag a b hab Complex.I j
  · rw [tracelessMat, tracelessMat, trace_offMat_mul (ne_of_lt hab) Complex.I]
    simp only [offMat, of_apply]
    by_cases heq : (a, b) = (c, d)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hne : a ≠ b := ne_of_lt hab
      simp [hne, hne.symm]
    · have h1 : ¬ (b = c ∧ a = d) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hab hcd
      have h2 : ¬ (a = c ∧ b = d) := by rintro ⟨rfl, rfl⟩; exact heq rfl
      have h3 : ¬ (b = d ∧ a = c) := fun h => h2 ⟨h.2, h.1⟩
      have h4 : ¬ (a = d ∧ b = c) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h3, h4]
  · have hne : (a, b) ≠ (c, d) := fun h => hxy (by congr 2; exact Subtype.ext h)
    rw [tracelessMat, tracelessMat, trace_offMat_mul (ne_of_lt hab) Complex.I]
    simp only [offMat, of_apply]
    have h1 : ¬ (b = c ∧ a = d) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hab hcd
    have h2 : ¬ (a = c ∧ b = d) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    have h3 : ¬ (b = d ∧ a = c) := fun h => h2 ⟨h.2, h.1⟩
    have h4 : ¬ (a = d ∧ b = c) := fun h => h1 ⟨h.2, h.1⟩
    simp [h1, h2, h3, h4]

theorem tracelessMat_norm_ne_zero {m : ℕ} (x : TracelessIdx m) :
    (tracelessMat x * tracelessMat x).trace ≠ 0 := by
  rcases x with i | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
  · intro hzero
    have hre : ((tracelessMat (Sum.inl i) * tracelessMat (Sum.inl i)).trace).re = 0 := by
      simp [hzero]
    simp only [tracelessMat, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum] at hre
    let f : Fin m → ℝ := fun u =>
      ((if u.1 ≤ i.1 then (1 : ℂ) else if u.1 = i.1 + 1 then -((i.1 + 1 : ℕ) : ℂ) else 0) *
       (if u.1 ≤ i.1 then (1 : ℂ) else if u.1 = i.1 + 1 then -((i.1 + 1 : ℕ) : ℂ) else 0)).re
    have hnonneg : ∀ u : Fin m, 0 ≤ f u := by
      intro u
      dsimp only [f]
      split_ifs
      · norm_num
      · simp only [neg_mul_neg, ← Nat.cast_mul, Complex.natCast_re]
        exact Nat.cast_nonneg _
      · norm_num
    have hm0 : 0 < m := by have := i.2; omega
    have h0 : f ⟨0, hm0⟩ = 1 := by
      dsimp only [f]; simp
    have hle : f ⟨0, hm0⟩ ≤ ∑ u : Fin m, f u :=
      Finset.single_le_sum (fun u _ => hnonneg u) (Finset.mem_univ _)
    change ∑ u : Fin m, f u = 0 at hre
    linarith
  · rw [tracelessMat, trace_offMat_mul (ne_of_lt hab) 1]
    have hne : a ≠ b := ne_of_lt hab
    simp [offMat, hne, hne.symm]
  · rw [tracelessMat, trace_offMat_mul (ne_of_lt hab) Complex.I]
    have hne : a ≠ b := ne_of_lt hab
    simp [offMat, hne, hne.symm]

/-- The spanning Hermitian matrices for the first `k` rows and columns of `Mat (Fin r)`. -/
def starMat {r k : ℕ} (hk : k ≤ r) : StarIdx r k → Mat (Fin r)
  | Sum.inl i =>
      let ir : Fin r := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
      Matrix.of fun u v => if u = ir ∧ v = ir then (1 : ℂ) else 0
  | Sum.inr (Sum.inl ⟨⟨i, j⟩, _⟩) => offMat ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j 1
  | Sum.inr (Sum.inr ⟨⟨i, j⟩, _⟩) => offMat ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j Complex.I

theorem starMat_isHermitian {r k : ℕ} (hk : k ≤ r) (x : StarIdx r k) :
    (starMat hk x).IsHermitian := by
  rcases x with i | ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
  · ext u v
    simp only [starMat, conjTranspose_apply, of_apply]
    by_cases h : u = ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ ∧ v = ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (v = ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ ∧ u = ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) :=
        fun ⟨hv, hu⟩ => h ⟨hu, hv⟩
      simp [h, h']
  · exact offMat_isHermitian (fun h => ne_of_lt hij (congrArg Fin.val h)) 1
  · exact offMat_isHermitian (fun h => ne_of_lt hij (congrArg Fin.val h)) Complex.I

/-- A Hermitian matrix orthogonal to all `starMat hk x` vanishes on the first `k`
rows and columns. -/
theorem eq_zero_on_star_of_trace_zero {r k : ℕ} (hk : k ≤ r) {X : Mat (Fin r)}
    (hH : X.IsHermitian) (horth : ∀ x : StarIdx r k, (starMat hk x * X).trace = 0)
    {u v : Fin r} (huv : u.1 < k ∨ v.1 < k) : X u v = 0 := by
  have hdiag : ∀ i : Fin k,
      X ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = 0 := by
    intro i
    have h := horth (Sum.inl i)
    let ir : Fin r := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
    have htr : (starMat hk (Sum.inl i) * X).trace = X ir ir := by
      simp only [starMat, trace, diag_apply, mul_apply, of_apply]
      rw [Finset.sum_eq_single ir]
      · rw [Finset.sum_eq_single ir]
        · simp [ir]
        · intro w _ hw; simp [ir, hw]
        · intro hmem; exact (hmem (Finset.mem_univ ir)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero fun w _ => by simp [ir, ha]
      · intro hmem; exact (hmem (Finset.mem_univ ir)).elim
    rw [htr] at h
    exact h
  have hoff : ∀ (i : Fin k) (j : Fin r) (hij : i.1 < j.1),
      X ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j = 0 := by
    intro i j hij
    let ir : Fin r := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
    have hne : ir ≠ j := fun h => ne_of_lt hij (congrArg Fin.val h)
    have h1 := horth (Sum.inr (Sum.inl ⟨⟨i, j⟩, hij⟩))
    have h2 := horth (Sum.inr (Sum.inr ⟨⟨i, j⟩, hij⟩))
    rw [starMat, trace_offMat_mul hne 1] at h1
    rw [starMat, trace_offMat_mul hne Complex.I] at h2
    simp only [one_mul, star_one, Complex.star_def, Complex.conj_I] at h1 h2
    have h3 : (2 * Complex.I) * X ir j = 0 := by linear_combination Complex.I * h1 - h2
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    exact (mul_eq_zero.mp h3).resolve_left h2i
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · have hu : u.1 < k := by omega
    exact hoff ⟨u.1, hu⟩ v hlt
  · have hEq : u = v := Fin.ext heq
    subst hEq
    have hu : u.1 < k := by omega
    exact hdiag ⟨u.1, hu⟩
  · have hv : v.1 < k := by omega
    have h0 := hoff ⟨v.1, hv⟩ u hgt
    have hconj : star (X v u) = X u v := congrFun (congrFun hH.eq u) v
    rw [← hconj, h0, star_zero]

end TruthMines.RuskaiAudenaert
