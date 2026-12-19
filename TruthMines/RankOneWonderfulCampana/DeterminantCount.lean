module

public import TruthMines.RankOneWonderfulCampana.Model
public import TruthMines.RankOneWonderfulCampana.Kloosterman
public import TruthMines.RankOneWonderfulCampana.Archimedean

/-!
# Uniform hyperbolic determinant counting via Kloosterman sums and boxcar smoothing

Proves uniform asymptotics with explicit power-saving error `O(N^{63/32})` across the entire
determinant range `1 ≤ m ≤ 2 N²` for integer and primitive `2 × 2` matrices of height `≤ N`:
* 4-quadrant folding (`abs_allCount_sub_four_quadCount_le`);
* Exact coprime congruence fiber reduction (`quadCount_eq_sum_congCount`) with clamped
  monotone/antitone endpoints `endA`, `endB` of total variation `≤ 3 N`;
* Two-regime modulus split at `Q = ⌊N^{15/16}⌋`: elementary congruence counting for `q ≤ Q`,
  and 2-fold discrete boxcar smoothing (`r = max 1 (q / H)`, `H = max 1 ⌈N^{1/16}⌉`) with
  Parseval kernel bounds and discrete Abel summation by parts against
  `norm_incompleteKloosterman_le` for `Q < q ≤ N / g`;
* Square-divisor Möbius inversion and finite Dirichlet convolution identity
  (`primCount_approx`).
-/

open Finset Real ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.omega

@[expose] public noncomputable section

namespace RankOneWonderfulCampana

/-! ## Section 1: 4-quadrant folding from `allCount` to strictly positive `a, c > 0` -/

/-- Matrices in `allDetSet (m : ℤ) N` lying in the positive quadrant `a > 0 ∧ c > 0`. -/
def quadDetSet (m N : ℕ) : Finset Mat2 :=
  (allDetSet (m : ℤ) N).filter fun M => 0 < M.a ∧ 0 < M.c

/-- Count of integer `2 × 2` matrices in `[-N, N]⁴` with `a > 0, c > 0` and `a d - b c = m`. -/
def quadCount (m N : ℕ) : ℕ := #(quadDetSet m N)

/-- Sign involutions `(a, -b, -c, d)` and `(-a, b, c, -d)` preserving `det` and `height`. -/
private def signPN (M : Mat2) : Mat2 := ⟨M.a, -M.b, -M.c, M.d⟩
private def signNP (M : Mat2) : Mat2 := ⟨-M.a, M.b, M.c, -M.d⟩

/-- Folding `allCount m N` into `4 * quadCount m N` plus `O(τ(m) N)` coordinate-axis matrices. -/
lemma abs_allCount_sub_four_quadCount_le {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    |(allCount m N : ℝ) - 4 * (quadCount m N : ℝ)| ≤
      12 * (m.divisors.card : ℝ) * (N : ℝ) := by
  let All := allDetSet (m : ℤ) N
  let Qpp := All.filter fun M => 0 < M.a ∧ 0 < M.c
  let Qnn := All.filter fun M => M.a < 0 ∧ M.c < 0
  let Qpn := All.filter fun M => 0 < M.a ∧ M.c < 0
  let Qnp := All.filter fun M => M.a < 0 ∧ 0 < M.c
  let Axis := All.filter fun M => M.a = 0 ∨ M.c = 0
  -- Show the 4 open quadrants each have cardinality `quadCount m N`.
  have hnn_eq : #Qnn = quadCount m N := by
    symm; unfold quadCount quadDetSet
    refine card_bij (fun M _ => -M) ?_ ?_ ?_
    · intro M hM
      obtain ⟨hA, ha, hc⟩ := by simpa [and_assoc] using mem_filter.mp hM
      obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, by simp [hdet]⟩, by simp; omega, by simp; omega⟩
      rw [mem_boxMatrices] at hbox ⊢; simpa using hbox
    · intro M₁ _ M₂ _ h
      have := congrArg Neg.neg h; simpa using this
    · intro M hM
      obtain ⟨hA, ha, hc⟩ := by simpa [and_assoc] using mem_filter.mp hM
      obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
      refine ⟨-M, mem_filter.mpr ⟨mem_filter.mpr ⟨?_, by simp [hdet]⟩,
        by simp; omega, by simp; omega⟩, Mat2.neg_neg_self M⟩
      rw [mem_boxMatrices] at hbox ⊢; simpa using hbox
  have hpn_eq : #Qpn = quadCount m N := by
    symm; unfold quadCount quadDetSet
    refine card_bij (fun M _ => signPN M) ?_ ?_ ?_
    · intro M hM
      obtain ⟨hA, ha, hc⟩ := by simpa [and_assoc] using mem_filter.mp hM
      obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, by dsimp [signPN]; omega, by dsimp [signPN]; omega⟩
      · rw [mem_boxMatrices, Mat2.height_le_iff] at hbox ⊢
        simpa [signPN] using hbox
      · dsimp [Mat2.det, signPN] at hdet ⊢; linarith
    · intro M₁ _ M₂ _ h
      cases M₁; cases M₂
      simp only [signPN, Mat2.mk.injEq, neg_inj] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · intro M hM
      obtain ⟨hA, ha, hc⟩ := by simpa [and_assoc] using mem_filter.mp hM
      obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
      refine ⟨signPN M, mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩,
        by dsimp [signPN]; omega, by dsimp [signPN]; omega⟩, ?_⟩
      · rw [mem_boxMatrices, Mat2.height_le_iff] at hbox ⊢
        simpa [signPN] using hbox
      · dsimp [Mat2.det, signPN] at hdet ⊢; linarith
      · cases M; simp [signPN]
  have hnp_eq : #Qnp = quadCount m N := by
    symm; unfold quadCount quadDetSet
    refine card_bij (fun M _ => signNP M) ?_ ?_ ?_
    · intro M hM
      obtain ⟨hA, ha, hc⟩ := by simpa [and_assoc] using mem_filter.mp hM
      obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, by dsimp [signNP]; omega, by dsimp [signNP]; omega⟩
      · rw [mem_boxMatrices, Mat2.height_le_iff] at hbox ⊢
        simpa [signNP] using hbox
      · dsimp [Mat2.det, signNP] at hdet ⊢; linarith
    · intro M₁ _ M₂ _ h
      cases M₁; cases M₂
      simp only [signNP, Mat2.mk.injEq, neg_inj] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · intro M hM
      obtain ⟨hA, ha, hc⟩ := by simpa [and_assoc] using mem_filter.mp hM
      obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
      refine ⟨signNP M, mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩,
        by dsimp [signNP]; omega, by dsimp [signNP]; omega⟩, ?_⟩
      · rw [mem_boxMatrices, Mat2.height_le_iff] at hbox ⊢
        simpa [signNP] using hbox
      · dsimp [Mat2.det, signNP] at hdet ⊢; linarith
      · cases M; simp [signNP]
  -- Partition `All` into `(Qpp ∪ Qnn ∪ Qpn ∪ Qnp)` and `Axis`.
  have hunion : All = (((Qpp ∪ Qnn) ∪ Qpn) ∪ Qnp) ∪ Axis := by
    ext M
    simp only [Qpp, Qnn, Qpn, Qnp, Axis, mem_union, mem_filter]
    constructor
    · intro hA
      rcases lt_trichotomy M.a 0 with ha | ha | ha <;>
        rcases lt_trichotomy M.c 0 with hc | hc | hc
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hA, ha, hc⟩)))
      · exact Or.inr ⟨hA, Or.inr hc⟩
      · exact Or.inl (Or.inr ⟨hA, ha, hc⟩)
      · exact Or.inr ⟨hA, Or.inl ha⟩
      · exact Or.inr ⟨hA, Or.inl ha⟩
      · exact Or.inr ⟨hA, Or.inl ha⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hA, ha, hc⟩))
      · exact Or.inr ⟨hA, Or.inr hc⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hA, ha, hc⟩)))
    · rintro ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint Qpp Qnn := by
    rw [disjoint_left]; intro M h1 h2
    have a1 := (mem_filter.mp h1).2.1; have a2 := (mem_filter.mp h2).2.1; omega
  have hd2 : Disjoint (Qpp ∪ Qnn) Qpn := by
    rw [disjoint_left]; intro M h1 h2
    rcases mem_union.mp h1 with h | h
    · have c1 := (mem_filter.mp h).2.2; have c2 := (mem_filter.mp h2).2.2; omega
    · have a1 := (mem_filter.mp h).2.1; have a2 := (mem_filter.mp h2).2.1; omega
  have hd3 : Disjoint ((Qpp ∪ Qnn) ∪ Qpn) Qnp := by
    rw [disjoint_left]; intro M h1 h2
    simp only [mem_union] at h1
    rcases h1 with (h | h) | h
    · have a1 := (mem_filter.mp h).2.1; have a2 := (mem_filter.mp h2).2.1; omega
    · have c1 := (mem_filter.mp h).2.2; have c2 := (mem_filter.mp h2).2.2; omega
    · have a1 := (mem_filter.mp h).2.1; have a2 := (mem_filter.mp h2).2.1; omega
  have hd4 : Disjoint (((Qpp ∪ Qnn) ∪ Qpn) ∪ Qnp) Axis := by
    rw [disjoint_left]; intro M h1 h2
    have hax := (mem_filter.mp h2).2
    simp only [mem_union] at h1
    rcases h1 with ((h | h) | h) | h <;>
      { have p := (mem_filter.mp h).2; rcases hax with ha | hc <;> omega }
  have hcard_all : allCount m N = 4 * quadCount m N + #Axis := by
    change #All = 4 * #Qpp + #Axis
    rw [hunion, card_union_of_disjoint hd4, card_union_of_disjoint hd3,
      card_union_of_disjoint hd2, card_union_of_disjoint hd1, hnn_eq, hpn_eq, hnp_eq]
    change quadCount m N + _ + _ + _ + _ = 4 * quadCount m N + _
    omega
  -- Bound `#Axis ≤ 4 * τ(m) * (2 N + 1) ≤ 12 * τ(m) * N`!
  let Target := m.divisors ×ˢ (Finset.univ : Finset Bool) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hTarget_card : #Target = m.divisors.card * (2 * (2 * N + 1)) := by
    simp only [Target, card_product, card_univ, Fintype.card_bool, Int.card_Icc]
    have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this]
  have hAxisA : #(All.filter fun M => M.a = 0) ≤ #Target := by
    refine card_le_card_of_injOn (fun M => (M.c.natAbs, decide (0 < M.c), M.d)) ?_ ?_
    · intro M hM
      rw [mem_coe] at hM ⊢
      obtain ⟨hA, ha0⟩ := mem_filter.mp hM
      obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
      obtain ⟨_, _, _, hd⟩ := Mat2.height_le_iff.mp (mem_boxMatrices.mp hbox)
      have hbc : -M.b * M.c = (m : ℤ) := by dsimp [Mat2.det] at hdet; rw [ha0] at hdet; linarith
      have hcdvd : M.c.natAbs ∣ m := by
        have := congrArg Int.natAbs hbc
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact ⟨(-M.b).natAbs, by linarith⟩
      have hd_mem : M.d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hcdvd, by omega⟩,
        mem_product.mpr ⟨mem_univ _, hd_mem⟩⟩
    · intro M₁ h₁ M₂ h₂ heq
      rw [mem_coe] at h₁ h₂
      obtain ⟨hA₁, ha₁⟩ := mem_filter.mp h₁
      obtain ⟨hA₂, ha₂⟩ := mem_filter.mp h₂
      have hdet₁ := (mem_filter.mp hA₁).2
      have hdet₂ := (mem_filter.mp hA₂).2
      dsimp at heq
      obtain ⟨hc_abs, hrest⟩ := Prod.mk.inj heq
      obtain ⟨hc_sgn, hd_eq⟩ := Prod.mk.inj hrest
      have hc₁_ne : M₁.c ≠ 0 := by
        intro hc0; dsimp [Mat2.det] at hdet₁; rw [ha₁, hc0] at hdet₁; omega
      have hc₂_ne : M₂.c ≠ 0 := by
        intro hc0; dsimp [Mat2.det] at hdet₂; rw [ha₂, hc0] at hdet₂; omega
      have hc_eq : M₁.c = M₂.c := by
        by_cases hp1 : 0 < M₁.c
        · have hp2 : 0 < M₂.c := by simpa [hp1] using hc_sgn.symm
          omega
        · have hp2 : ¬ (0 < M₂.c) := by simpa [hp1] using hc_sgn.symm
          omega
      have hb_eq : M₁.b = M₂.b := by
        dsimp [Mat2.det] at hdet₁ hdet₂
        rw [ha₁, zero_mul, zero_sub] at hdet₁
        rw [ha₂, zero_mul, zero_sub, ← hc_eq] at hdet₂
        have : (-M₁.b) * M₁.c = (-M₂.b) * M₁.c := by linarith
        have := mul_right_cancel₀ hc₁_ne this
        omega
      exact Mat2.ext (ha₁.trans ha₂.symm) hb_eq hc_eq hd_eq
  have hAxisC : #(All.filter fun M => M.c = 0) ≤ #Target := by
    refine card_le_card_of_injOn (fun M => (M.a.natAbs, decide (0 < M.a), M.b)) ?_ ?_
    · intro M hM
      rw [mem_coe] at hM ⊢
      obtain ⟨hA, hc0⟩ := mem_filter.mp hM
      obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
      obtain ⟨_, hb, _, _⟩ := Mat2.height_le_iff.mp (mem_boxMatrices.mp hbox)
      have had : M.a * M.d = (m : ℤ) := by dsimp [Mat2.det] at hdet; rw [hc0] at hdet; linarith
      have hadvd : M.a.natAbs ∣ m := by
        have := congrArg Int.natAbs had
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact ⟨M.d.natAbs, by linarith⟩
      have hb_mem : M.b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hadvd, by omega⟩,
        mem_product.mpr ⟨mem_univ _, hb_mem⟩⟩
    · intro M₁ h₁ M₂ h₂ heq
      rw [mem_coe] at h₁ h₂
      obtain ⟨hA₁, hc₁⟩ := mem_filter.mp h₁
      obtain ⟨hA₂, hc₂⟩ := mem_filter.mp h₂
      have hdet₁ := (mem_filter.mp hA₁).2
      have hdet₂ := (mem_filter.mp hA₂).2
      dsimp at heq
      obtain ⟨ha_abs, hrest⟩ := Prod.mk.inj heq
      obtain ⟨ha_sgn, hb_eq⟩ := Prod.mk.inj hrest
      have ha₁_ne : M₁.a ≠ 0 := by
        intro ha0; dsimp [Mat2.det] at hdet₁; rw [ha0, hc₁] at hdet₁; omega
      have ha₂_ne : M₂.a ≠ 0 := by
        intro ha0; dsimp [Mat2.det] at hdet₂; rw [ha0, hc₂] at hdet₂; omega
      have ha_eq : M₁.a = M₂.a := by
        by_cases hp1 : 0 < M₁.a
        · have hp2 : 0 < M₂.a := by simpa [hp1] using ha_sgn.symm
          omega
        · have hp2 : ¬ (0 < M₂.a) := by simpa [hp1] using ha_sgn.symm
          omega
      have hd_eq : M₁.d = M₂.d := by
        dsimp [Mat2.det] at hdet₁ hdet₂
        rw [hc₁, mul_zero, sub_zero] at hdet₁
        rw [hc₂, mul_zero, sub_zero, ← ha_eq] at hdet₂
        exact mul_left_cancel₀ ha₁_ne (hdet₁.trans hdet₂.symm)
      exact Mat2.ext ha_eq hb_eq (hc₁.trans hc₂.symm) hd_eq
  have hAxis_sub : Axis ⊆ (All.filter fun M => M.a = 0) ∪ (All.filter fun M => M.c = 0) := by
    intro M hM
    obtain ⟨hA, ha | hc⟩ := mem_filter.mp hM
    · exact mem_union_left _ (mem_filter.mpr ⟨hA, ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hA, hc⟩)
  have hAxis_le : #Axis ≤ 12 * m.divisors.card * N := by
    have h1 : #Axis ≤ #Target + #Target :=
      (card_le_card hAxis_sub).trans ((card_union_le _ _).trans (Nat.add_le_add hAxisA hAxisC))
    rw [hTarget_card] at h1
    nlinarith
  rw [hcard_all, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_sub_cancel_left,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hAxis_le

/-! ## Section 2: Clamped congruence fibers, endpoint monotonicity, and real comparison -/

/-- Clamped lower endpoint `min(N + 1, max(-N, ⌈(m' - N q) / u⌉))` for `d ∈ [-N, N]`. -/
def endA (m' N q u : ℕ) : ℤ :=
  min ((N : ℤ) + 1) (max (-(N : ℤ)) (((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) / (u : ℤ) + 1))

/-- Clamped upper endpoint `min(N, ⌊(m' + N q) / u⌋)` for `d ∈ [-N, N]`. -/
def endB (m' N q u : ℕ) : ℤ :=
  min (N : ℤ) (((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ))

/-- Number of integers `d ∈ [A, B]` satisfying `(d : ZMod q) = w`. -/
def congCount (q : ℕ) (w : ZMod q) (A B : ℤ) : ℕ :=
  #((Finset.Icc A B).filter fun d : ℤ => (d : ZMod q) = w)

lemma endA_bounds (m' N q u : ℕ) :
    -(N : ℤ) ≤ endA m' N q u ∧ endA m' N q u ≤ (N : ℤ) + 1 := by
  unfold endA
  exact ⟨le_min (by omega) (le_max_left _ _), min_le_left _ _⟩

lemma endB_bounds {m' N q u : ℕ} (hu : 1 ≤ u) :
    0 ≤ endB m' N q u ∧ endB m' N q u ≤ (N : ℤ) := by
  unfold endB
  have hdiv_nn : 0 ≤ ((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ) :=
    Int.ediv_nonneg (by positivity) (by omega)
  exact ⟨le_min (by omega) hdiv_nn, min_le_left _ _⟩

lemma endA_le_endB_add_one {m' N q u : ℕ} (hu : 1 ≤ u) :
    endA m' N q u ≤ endB m' N q u + 1 := by
  unfold endA endB
  rcases le_total (N : ℤ) (((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ)) with hle | hge
  · rw [min_eq_left hle]; exact min_le_left _ _
  · rw [min_eq_right hge]
    have hd_nn : 0 ≤ ((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ) :=
      Int.ediv_nonneg (by positivity) (by omega)
    refine (min_le_right _ _).trans (max_le (by omega) ?_)
    have hnum_le : (m' : ℤ) - (N : ℤ) * (q : ℤ) - 1 ≤ (m' : ℤ) + (N : ℤ) * (q : ℤ) := by
      have : (0 : ℤ) ≤ (N : ℤ) * (q : ℤ) := by positivity
      omega
    have hdiv_le : ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) / (u : ℤ) ≤
        ((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ) :=
      Int.ediv_le_ediv (by omega) hnum_le
    omega

/-- Exact characterization of `d ∈ Icc (endA m' N q u) (endB m' N q u)` (`u ≥ 1`). -/
lemma mem_Icc_endA_endB_iff {m' N q u : ℕ} (hu : 1 ≤ u) (d : ℤ) :
    d ∈ Finset.Icc (endA m' N q u) (endB m' N q u) ↔
      -(N : ℤ) ≤ d ∧ d ≤ (N : ℤ) ∧
        (m' : ℤ) - (N : ℤ) * (q : ℤ) ≤ (u : ℤ) * d ∧
        (u : ℤ) * d ≤ (m' : ℤ) + (N : ℤ) * (q : ℤ) := by
  have hu_pos : (0 : ℤ) < (u : ℤ) := by omega
  rw [mem_Icc]
  unfold endA endB
  have hceil_iff : ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) / (u : ℤ) + 1 ≤ d ↔
      (m' : ℤ) - (N : ℤ) * (q : ℤ) ≤ (u : ℤ) * d := by
    constructor
    · intro hle
      have hlt : ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) / (u : ℤ) < d := by omega
      have hrem := Int.emod_lt_of_pos ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) hu_pos
      have hdiv := Int.mul_ediv_add_emod ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) (u : ℤ)
      have hmul : (u : ℤ) * (((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) / (u : ℤ) + 1) ≤ (u : ℤ) * d :=
        Int.mul_le_mul_of_nonneg_left hle hu_pos.le
      nlinarith
    · intro hge
      by_contra hnot
      have hd_le : d ≤ ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) / (u : ℤ) := by omega
      have hmul : (u : ℤ) * d ≤ (u : ℤ) * (((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) / (u : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left hd_le hu_pos.le
      have hdiv := Int.mul_ediv_add_emod ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) (u : ℤ)
      have hrem_nn := Int.emod_nonneg ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) hu_pos.ne'
      linarith
  have hfloor_iff : d ≤ ((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ) ↔
      (u : ℤ) * d ≤ (m' : ℤ) + (N : ℤ) * (q : ℤ) := by
    rw [mul_comm (u : ℤ) d]
    exact Int.le_ediv_iff_mul_le hu_pos
  constructor
  · rintro ⟨hA, hB⟩
    have hdN : d ≤ (N : ℤ) := hB.trans (min_le_left _ _)
    have hB' : d ≤ ((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ) := hB.trans (min_le_right _ _)
    have hmax_le : max (-(N : ℤ)) (((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) / (u : ℤ) + 1) ≤ d := by
      rcases min_cases ((N : ℤ) + 1)
          (max (-(N : ℤ)) (((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) / (u : ℤ) + 1)) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at hA; omega
      · rwa [heq] at hA
    exact ⟨(le_max_left _ _).trans hmax_le, hdN,
      hceil_iff.mp ((le_max_right _ _).trans hmax_le), hfloor_iff.mp hB'⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(min_le_right _ _).trans (max_le h1 (hceil_iff.mpr h3)), le_min h2 (hfloor_iff.mpr h4)⟩

/-- Total variation bound `≤ 3 N` on `[u₁, u₂]` for `endB + 1` and `endA` (`N ≥ 1`, `1 ≤ u₁`). -/
lemma endpoint_variation_le {m' N q u₁ u₂ : ℕ} (hN : 1 ≤ N) (hu₁ : 1 ≤ u₁) :
    (∑ u ∈ Finset.Icc u₁ (u₂ - 1),
      |((endB m' N q (u + 1) + 1 : ℤ) : ℝ) - ((endB m' N q u + 1 : ℤ) : ℝ)| ≤ 3 * (N : ℝ)) ∧
    (∑ u ∈ Finset.Icc u₁ (u₂ - 1),
      |((endA m' N q (u + 1) : ℤ) : ℝ) - ((endA m' N q u : ℤ) : ℝ)| ≤ 3 * (N : ℝ)) := by
  -- Helper: integer division `X / u` is antitone for `X ≥ 0` and monotone for `X < 0` on `u ≥ 1`.
  have hediv_anti {X : ℤ} (hX : 0 ≤ X) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
      X / (b : ℤ) ≤ X / (a : ℤ) := by
    have hb_pos : (0 : ℤ) < (b : ℤ) := by omega
    have ha_pos : (0 : ℤ) < (a : ℤ) := by omega
    have hk_nn : 0 ≤ X / (b : ℤ) := Int.ediv_nonneg hX hb_pos.le
    rw [Int.le_ediv_iff_mul_le ha_pos]
    calc (X / (b : ℤ)) * (a : ℤ) ≤ (X / (b : ℤ)) * (b : ℤ) :=
          Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hk_nn
      _ ≤ X := by
          linarith [Int.mul_ediv_add_emod X (b : ℤ), Int.emod_nonneg X hb_pos.ne',
            mul_comm (b : ℤ) (X / (b : ℤ))]
  have hediv_mono {X : ℤ} (hX : X < 0) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
      X / (a : ℤ) ≤ X / (b : ℤ) := by
    have ha_pos : (0 : ℤ) < (a : ℤ) := by omega
    have hb_pos : (0 : ℤ) < (b : ℤ) := by omega
    have hk_nonpos : X / (a : ℤ) ≤ 0 := by
      by_contra hgt
      have hk1 : 1 ≤ X / (a : ℤ) := by omega
      have hle_X : (a : ℤ) * (X / (a : ℤ)) ≤ X := by
        linarith [Int.mul_ediv_add_emod X (a : ℤ), Int.emod_nonneg X ha_pos.ne']
      have : (a : ℤ) ≤ X :=
        (by linarith : (a : ℤ) ≤ (a : ℤ) * 1).trans
          ((Int.mul_le_mul_of_nonneg_left hk1 ha_pos.le).trans hle_X)
      omega
    rw [Int.le_ediv_iff_mul_le hb_pos]
    calc (X / (a : ℤ)) * (b : ℤ) ≤ (X / (a : ℤ)) * (a : ℤ) := by
          have : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
          nlinarith
      _ ≤ X := by
          linarith [Int.mul_ediv_add_emod X (a : ℤ), Int.emod_nonneg X ha_pos.ne',
            mul_comm (a : ℤ) (X / (a : ℤ))]
  -- Helper: telescoping variation for monotone or antitone `C : ℕ → ℤ` bounded in `[-(N : ℤ), N + 1]`.
  have hvar_of_mono_or_anti (C : ℕ → ℤ)
      (hbnd : ∀ u : ℕ, 1 ≤ u → -(N : ℤ) ≤ C u ∧ C u ≤ (N : ℤ) + 1)
      (hma : (∀ u : ℕ, 1 ≤ u → C u ≤ C (u + 1)) ∨ (∀ u : ℕ, 1 ≤ u → C (u + 1) ≤ C u)) :
      ∑ u ∈ Finset.Icc u₁ (u₂ - 1), |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| ≤ 3 * (N : ℝ) := by
    by_cases hle : u₁ ≤ u₂ - 1
    · have hu₂_eq : u₂ - 1 + 1 = u₂ := by omega
      have htel_mono (hm : ∀ u : ℕ, 1 ≤ u → C u ≤ C (u + 1)) :
          ∑ u ∈ Finset.Icc u₁ (u₂ - 1), |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| =
            ((C u₂ : ℤ) : ℝ) - ((C u₁ : ℤ) : ℝ) := by
        have hpos_term (u : ℕ) (hu : u ∈ Finset.Icc u₁ (u₂ - 1)) :
            |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| =
              ((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ) := by
          rw [abs_of_nonneg]
          have := hm u (hu₁.trans (mem_Icc.mp hu).1)
          exact sub_nonneg.mpr (by exact_mod_cast this)
        rw [sum_congr rfl hpos_term]
        have htel : ∀ M : ℕ, u₁ ≤ M →
            ∑ u ∈ Finset.Icc u₁ M, (((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)) =
              ((C (M + 1) : ℤ) : ℝ) - ((C u₁ : ℤ) : ℝ) := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega : u₁ ≤ k + 1), ih]; ring
        rw [htel (u₂ - 1) hle, hu₂_eq]
      have htel_anti (ha : ∀ u : ℕ, 1 ≤ u → C (u + 1) ≤ C u) :
          ∑ u ∈ Finset.Icc u₁ (u₂ - 1), |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| =
            ((C u₁ : ℤ) : ℝ) - ((C u₂ : ℤ) : ℝ) := by
        have hneg_term (u : ℕ) (hu : u ∈ Finset.Icc u₁ (u₂ - 1)) :
            |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| =
              ((C u : ℤ) : ℝ) - ((C (u + 1) : ℤ) : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg]
          have := ha u (hu₁.trans (mem_Icc.mp hu).1)
          exact sub_nonneg.mpr (by exact_mod_cast this)
        rw [sum_congr rfl hneg_term]
        have htel : ∀ M : ℕ, u₁ ≤ M →
            ∑ u ∈ Finset.Icc u₁ M, (((C u : ℤ) : ℝ) - ((C (u + 1) : ℤ) : ℝ)) =
              ((C u₁ : ℤ) : ℝ) - ((C (M + 1) : ℤ) : ℝ) := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega : u₁ ≤ k + 1), ih]; ring
        rw [htel (u₂ - 1) hle, hu₂_eq]
      have hb1 := hbnd u₁ hu₁
      have hb2 := hbnd u₂ (by omega)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rcases hma with hm | ha
      · rw [htel_mono hm]
        have h1 : ((C u₂ : ℤ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hb2.2
        have h2 : -(N : ℝ) ≤ ((C u₁ : ℤ) : ℝ) := by exact_mod_cast hb1.1
        linarith
      · rw [htel_anti ha]
        have h1 : ((C u₁ : ℤ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hb1.2
        have h2 : -(N : ℝ) ≤ ((C u₂ : ℤ) : ℝ) := by exact_mod_cast hb2.1
        linarith
    · rw [Finset.Icc_eq_empty hle, sum_empty]
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
  constructor
  · refine hvar_of_mono_or_anti (fun u => endB m' N q u + 1)
      (fun u hu => ⟨by linarith [(endB_bounds (m' := m') (N := N) (q := q) hu).1],
        by linarith [(endB_bounds (m' := m') (N := N) (q := q) hu).2]⟩)
      (Or.inr fun u hu => ?_)
    unfold endB
    linarith [min_le_min_left (N : ℤ) (hediv_anti (X := (m' : ℤ) + (N : ℤ) * (q : ℤ))
      (by positivity) hu (Nat.le_succ u))]
  · refine hvar_of_mono_or_anti (fun u => endA m' N q u)
      (fun u _ => endA_bounds m' N q u) ?_
    by_cases hX : 0 ≤ (m' : ℤ) - (N : ℤ) * (q : ℤ) - 1
    · right
      intro u hu
      unfold endA
      have h1 := hediv_anti hX hu (Nat.le_add_right u 1)
      exact min_le_min_left _ (max_le_max_left _ (by omega))
    · left
      intro u hu
      unfold endA
      have h1 := hediv_mono (lt_of_not_ge hX) hu (Nat.le_add_right u 1)
      exact min_le_min_left _ (max_le_max_left _ (by omega))

/-- Exact decomposition of `quadCount m N` into coprime congruence fiber counts. -/
lemma quadCount_eq_sum_congCount {m N : ℕ} (hm : 1 ≤ m) :
    quadCount m N =
      ∑ g ∈ m.divisors.filter (· ≤ N),
        ∑ q ∈ Finset.Icc 1 (N / g),
          ∑ u ∈ (Finset.Icc 1 (N / g)).filter (fun u => Nat.Coprime u q),
            congCount q (((m / g : ℕ) : ZMod q) * ((u : ZMod q))⁻¹)
              (endA (m / g) N q u) (endB (m / g) N q u) := by
  -- Group `M ∈ quadDetSet m N` by `g = Nat.gcd M.a.toNat M.c.toNat ∈ m.divisors.filter (· ≤ N)`.
  unfold quadCount
  let gOf (M : Mat2) : ℕ := Nat.gcd M.a.toNat M.c.toNat
  have hg_maps : ∀ M ∈ quadDetSet m N, gOf M ∈ m.divisors.filter (· ≤ N) := by
    intro M hM
    obtain ⟨hA, ha_pos, hc_pos⟩ := by simpa [quadDetSet, and_assoc] using mem_filter.mp hM
    obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
    obtain ⟨haN, _, hcN, _⟩ := Mat2.height_le_iff.mp (mem_boxMatrices.mp hbox)
    have ha_eq : (M.a.toNat : ℤ) = M.a := Int.toNat_of_nonneg ha_pos.le
    have hc_eq : (M.c.toNat : ℤ) = M.c := Int.toNat_of_nonneg hc_pos.le
    have hg_pos : 0 < gOf M := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg_le : gOf M ≤ N := (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)).trans (by omega)
    have hg_dvd : gOf M ∣ m := by
      have hd1 : ((gOf M : ℕ) : ℤ) ∣ M.a := by
        rw [← ha_eq]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have hd2 : ((gOf M : ℕ) : ℤ) ∣ M.c := by
        rw [← hc_eq]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have hdm : ((gOf M : ℕ) : ℤ) ∣ (m : ℤ) := by
        rw [← hdet]; exact dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)
      exact Int.natCast_dvd_natCast.mp hdm
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg_dvd, by omega⟩, hg_le⟩
  rw [card_eq_sum_card_fiberwise hg_maps]
  refine sum_congr rfl fun g hg => ?_
  obtain ⟨hg_div, hgN⟩ := mem_filter.mp hg
  have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg_div
  have hg_dvd_m : g ∣ m := Nat.dvd_of_mem_divisors hg_div
  let m' : ℕ := m / g
  have hm_eq : g * m' = m := Nat.mul_div_cancel' hg_dvd_m
  -- Biject `{M ∈ quadDetSet m N : gOf M = g}` with triples `(q, u, d)`!
  let Triples :=
    (Finset.Icc 1 (N / g)).biUnion fun q =>
      ((Finset.Icc 1 (N / g)).filter (fun u => Nat.Coprime u q)).biUnion fun u =>
        ((Finset.Icc (endA m' N q u) (endB m' N q u)).filter fun d : ℤ =>
          (d : ZMod q) = ((m' : ZMod q) * ((u : ZMod q))⁻¹)).map
          ⟨fun d => (q, u, d), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  have hTriples_card : #Triples =
      ∑ q ∈ Finset.Icc 1 (N / g),
        ∑ u ∈ (Finset.Icc 1 (N / g)).filter (fun u => Nat.Coprime u q),
          congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) := by
    dsimp [Triples]
    rw [card_biUnion]
    · refine sum_congr rfl fun q _ => ?_
      rw [card_biUnion]
      · refine sum_congr rfl fun u _ => ?_
        rw [card_map]; rfl
      · intro u₁ _ u₂ _ hne
        rw [Function.onFun, disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_map] at ht1 ht2
        obtain ⟨d₁, _, rfl⟩ := ht1
        obtain ⟨d₂, _, he⟩ := ht2
        exact hne (Prod.mk.inj (Prod.mk.inj he).2).1.symm
    · intro q₁ _ q₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro t ht1 ht2
      rw [mem_biUnion] at ht1 ht2
      obtain ⟨u₁, _, ht1⟩ := ht1
      obtain ⟨u₂, _, ht2⟩ := ht2
      rw [Finset.mem_map] at ht1 ht2
      obtain ⟨d₁, _, rfl⟩ := ht1
      obtain ⟨d₂, _, he⟩ := ht2
      exact hne (Prod.mk.inj he).1.symm
  rw [← hTriples_card]
  refine card_bij (fun M _ => (M.c.toNat / g, M.a.toNat / g, M.d)) ?_ ?_ ?_
  · intro M hM
    obtain ⟨hQ, hg_eq⟩ := mem_filter.mp hM
    obtain ⟨hA, ha_pos, hc_pos⟩ := by simpa [quadDetSet, and_assoc] using mem_filter.mp hQ
    obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
    obtain ⟨haN, hbN, hcN, hdN⟩ := Mat2.height_le_iff.mp (mem_boxMatrices.mp hbox)
    let u := M.a.toNat / g
    let q := M.c.toNat / g
    have ha_div : g ∣ M.a.toNat := by rw [← hg_eq]; exact Nat.gcd_dvd_left _ _
    have hc_div : g ∣ M.c.toNat := by rw [← hg_eq]; exact Nat.gcd_dvd_right _ _
    have ha_mul : M.a = (g : ℤ) * (u : ℤ) := by
      have h1 : g * u = M.a.toNat := Nat.mul_div_cancel' ha_div
      have h2 : (M.a.toNat : ℤ) = M.a := Int.toNat_of_nonneg ha_pos.le
      rw [← h2, ← h1]; push_cast; rfl
    have hc_mul : M.c = (g : ℤ) * (q : ℤ) := by
      have h1 : g * q = M.c.toNat := Nat.mul_div_cancel' hc_div
      have h2 : (M.c.toNat : ℤ) = M.c := Int.toNat_of_nonneg hc_pos.le
      rw [← h2, ← h1]; push_cast; rfl
    have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) ha_div) hg_pos
    have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hc_div) hg_pos
    have hu_le : u ≤ N / g := Nat.div_le_div_right (by omega)
    have hq_le : q ≤ N / g := Nat.div_le_div_right (by omega)
    have hcop_uq : Nat.Coprime u q := by
      have := Nat.gcd_div ha_div hc_div
      dsimp [gOf] at hg_eq
      rw [hg_eq, Nat.div_self hg_pos] at this
      exact this
    have hud_eq : (u : ℤ) * M.d - M.b * (q : ℤ) = (m' : ℤ) := by
      dsimp [Mat2.det] at hdet
      rw [ha_mul, hc_mul, ← hm_eq] at hdet
      push_cast at hdet
      have : (g : ℤ) * ((u : ℤ) * M.d - M.b * (q : ℤ)) = (g : ℤ) * (m' : ℤ) := by linarith
      exact mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) this
    have hd_mem : M.d ∈ Finset.Icc (endA m' N q u) (endB m' N q u) := by
      rw [mem_Icc_endA_endB_iff hu_pos]
      have hb_lo : -(N : ℤ) ≤ M.b := by omega
      have hb_hi : M.b ≤ (N : ℤ) := by omega
      have hq_nn : (0 : ℤ) ≤ (q : ℤ) := by omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have : -(N : ℤ) * (q : ℤ) ≤ M.b * (q : ℤ) := Int.mul_le_mul_of_nonneg_right hb_lo hq_nn
        linarith
      · have : M.b * (q : ℤ) ≤ (N : ℤ) * (q : ℤ) := Int.mul_le_mul_of_nonneg_right hb_hi hq_nn
        linarith
    have hd_mod : (M.d : ZMod q) = (m' : ZMod q) * ((u : ZMod q))⁻¹ := by
      have : NeZero q := ⟨by omega⟩
      have hdvd_q : (q : ℤ) ∣ ((u : ℤ) * M.d - (m' : ℤ)) := ⟨M.b, by linarith⟩
      have hz0 : (((u : ℤ) * M.d - (m' : ℤ) : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd_q
      push_cast at hz0
      have hud_z : (u : ZMod q) * (M.d : ZMod q) = (m' : ZMod q) := sub_eq_zero.mp hz0
      have hu_unit := (ZMod.isUnit_iff_coprime u q).mpr hcop_uq
      rw [← hud_z, mul_comm (u : ZMod q), mul_assoc, ZMod.mul_inv_of_unit _ hu_unit, mul_one]
    dsimp [Triples]
    rw [mem_biUnion]
    refine ⟨q, mem_Icc.mpr ⟨hq_pos, hq_le⟩, ?_⟩
    rw [mem_biUnion]
    refine ⟨u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos, hu_le⟩, hcop_uq⟩, ?_⟩
    rw [Finset.mem_map]
    exact ⟨M.d, mem_filter.mpr ⟨hd_mem, hd_mod⟩, rfl⟩
  · intro M₁ h₁ M₂ h₂ he
    obtain ⟨hQ₁, hg₁⟩ := mem_filter.mp h₁
    obtain ⟨hQ₂, hg₂⟩ := mem_filter.mp h₂
    obtain ⟨hA₁, ha₁_pos, hc₁_pos⟩ := by simpa [quadDetSet, and_assoc] using mem_filter.mp hQ₁
    obtain ⟨hA₂, ha₂_pos, hc₂_pos⟩ := by simpa [quadDetSet, and_assoc] using mem_filter.mp hQ₂
    have hdet₁ := (mem_filter.mp hA₁).2
    have hdet₂ := (mem_filter.mp hA₂).2
    obtain ⟨hq_eq, hrest⟩ := Prod.mk.inj he
    obtain ⟨hu_eq, hd_eq⟩ := Prod.mk.inj hrest
    have ha_eq : M₁.a = M₂.a := by
      have d1 : g ∣ M₁.a.toNat := by rw [← hg₁]; exact Nat.gcd_dvd_left _ _
      have d2 : g ∣ M₂.a.toNat := by rw [← hg₂]; exact Nat.gcd_dvd_left _ _
      have e_nat : M₁.a.toNat = M₂.a.toNat := by
        rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, hu_eq]
      omega
    have hc_eq : M₁.c = M₂.c := by
      have d1 : g ∣ M₁.c.toNat := by rw [← hg₁]; exact Nat.gcd_dvd_right _ _
      have d2 : g ∣ M₂.c.toNat := by rw [← hg₂]; exact Nat.gcd_dvd_right _ _
      have e_nat : M₁.c.toNat = M₂.c.toNat := by
        rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, hq_eq]
      omega
    have hb_eq : M₁.b = M₂.b := by
      dsimp [Mat2.det] at hdet₁ hdet₂
      rw [← ha_eq, ← hc_eq, ← hd_eq] at hdet₂
      have : M₁.b * M₁.c = M₂.b * M₁.c := by linarith
      exact mul_right_cancel₀ hc₁_pos.ne' this
    exact Mat2.ext ha_eq hb_eq hc_eq hd_eq
  · rintro ⟨q, u, d⟩ ht
    dsimp [Triples] at ht
    rw [mem_biUnion] at ht
    obtain ⟨q', hq', ht⟩ := ht
    rw [mem_biUnion] at ht
    obtain ⟨u', hu'_f, ht⟩ := ht
    rw [Finset.mem_map] at ht
    obtain ⟨d', hd'_f, heq⟩ := ht
    obtain ⟨hq'_eq, hrest⟩ := Prod.mk.inj heq
    obtain ⟨hu'_eq, hd'_eq⟩ := Prod.mk.inj hrest
    subst q' u' d'
    obtain ⟨hu', hcop_uq⟩ := mem_filter.mp hu'_f
    obtain ⟨hd_Icc, hd_mod⟩ := mem_filter.mp hd'_f
    rw [mem_Icc] at hq' hu'
    have : NeZero q := ⟨by omega⟩
    obtain ⟨hd_lo, hd_hi, hud_lo, hud_hi⟩ := (mem_Icc_endA_endB_iff hu'.1 d).mp hd_Icc
    -- Reconstruct `b = (u * d - m') / q`!
    have hud_z : (u : ZMod q) * (d : ZMod q) = (m' : ZMod q) := by
      rw [hd_mod, mul_comm (m' : ZMod q), ← mul_assoc]
      have hu_unit := (ZMod.isUnit_iff_coprime u q).mpr hcop_uq
      rw [ZMod.mul_inv_of_unit _ hu_unit, one_mul]
    have hdvd_q : (q : ℤ) ∣ ((u : ℤ) * d - (m' : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; exact sub_eq_zero.mpr hud_z
    let b : ℤ := ((u : ℤ) * d - (m' : ℤ)) / (q : ℤ)
    have hbq : b * (q : ℤ) = (u : ℤ) * d - (m' : ℤ) := by
      dsimp [b]; rw [mul_comm]; exact Int.mul_ediv_cancel' hdvd_q
    have hb_lo : -(N : ℤ) ≤ b := by
      have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
      have : (-(N : ℤ)) * (q : ℤ) ≤ b * (q : ℤ) := by linarith
      exact le_of_mul_le_mul_right this hq_pos
    have hb_hi : b ≤ (N : ℤ) := by
      have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
      have : b * (q : ℤ) ≤ (N : ℤ) * (q : ℤ) := by linarith
      exact le_of_mul_le_mul_right this hq_pos
    let M : Mat2 := ⟨((g * u : ℕ) : ℤ), b, ((g * q : ℕ) : ℤ), d⟩
    refine ⟨M, ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rw [mem_boxMatrices, Mat2.height_le_iff]
        dsimp [M]
        have hgu : g * u ≤ N := (Nat.mul_le_mul_left g hu'.2).trans (Nat.mul_div_le N g)
        have hgq : g * q ≤ N := (Nat.mul_le_mul_left g hq'.2).trans (Nat.mul_div_le N g)
        refine ⟨by rw [← Int.natCast_mul, Int.natAbs_natCast]; exact hgu, by omega,
          by rw [← Int.natCast_mul, Int.natAbs_natCast]; exact hgq, by omega⟩
      · dsimp [Mat2.det, M]
        have hdet_sub : (u : ℤ) * d - b * (q : ℤ) = (m' : ℤ) := by linarith
        have : (g : ℤ) * (u : ℤ) * d - b * ((g : ℤ) * (q : ℤ)) =
            (g : ℤ) * ((u : ℤ) * d - b * (q : ℤ)) := by ring
        have hm_z : (g : ℤ) * (m' : ℤ) = (m : ℤ) := by exact_mod_cast hm_eq
        rw [this, hdet_sub, hm_z]
      · dsimp [M]; exact_mod_cast Nat.mul_pos hg_pos hu'.1
      · dsimp [M]; exact_mod_cast Nat.mul_pos hg_pos hq'.1
      · dsimp [gOf, M]
        rw [← Int.natCast_mul, ← Int.natCast_mul, Int.toNat_natCast, Int.toNat_natCast,
          Nat.gcd_mul_left, hcop_uq.gcd_eq_one, mul_one]
    · dsimp [M]
      rw [← Int.natCast_mul, ← Int.natCast_mul, Int.toNat_natCast, Int.toNat_natCast,
        Nat.mul_div_cancel_left _ hg_pos, Nat.mul_div_cancel_left _ hg_pos]

/-! ## Section 3: Boxcar Fourier smoothing, Abel summation, and `allCount_approx` -/

/-- Unclamped real lower endpoint `max(-N, (m' - N q) / u)` of the determinant fiber. -/
private def realL (m' N q u : ℕ) : ℝ :=
  max (-(N : ℝ)) (((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ))

/-- Unclamped real upper endpoint `min(N, (m' + N q) / u)` of the determinant fiber. -/
private def realR (m' N q u : ℕ) : ℝ :=
  min (N : ℝ) (((m' : ℝ) + (N : ℝ) * (q : ℝ)) / (u : ℝ))

/-- Discrete fiber interval length `endB - endA + 1` differs from `max 0 (realR - realL)` by `≤ 1`. -/
private lemma abs_end_len_sub_real_le {m' N q u : ℕ} (hu : 1 ≤ u) :
    |((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) -
        max 0 (realR m' N q u - realL m' N q u)| ≤ 1 := by
  have hu_pos_z : (0 : ℤ) < (u : ℤ) := by omega
  have hu_pos_r : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  -- Bounds on `endB` vs `realR`:
  have hendB_le : ((endB m' N q u : ℤ) : ℝ) ≤ realR m' N q u := by
    unfold realR
    refine le_min ?_ ?_
    · have : endB m' N q u ≤ (N : ℤ) := min_le_left _ _
      exact_mod_cast this
    · rw [le_div_iff₀ hu_pos_r]
      have h1 : endB m' N q u ≤ ((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ) := min_le_right _ _
      have h2 : (((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ)) * (u : ℤ) ≤
          (m' : ℤ) + (N : ℤ) * (q : ℤ) := by
        linarith [Int.mul_ediv_add_emod ((m' : ℤ) + (N : ℤ) * (q : ℤ)) (u : ℤ),
          Int.emod_nonneg ((m' : ℤ) + (N : ℤ) * (q : ℤ)) hu_pos_z.ne',
          mul_comm (u : ℤ) (((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ))]
      have h3 : endB m' N q u * (u : ℤ) ≤ (m' : ℤ) + (N : ℤ) * (q : ℤ) :=
        (Int.mul_le_mul_of_nonneg_right h1 hu_pos_z.le).trans h2
      exact_mod_cast h3
  have hrealR_lt : realR m' N q u < ((endB m' N q u : ℤ) : ℝ) + 1 := by
    unfold endB realR
    rcases min_cases (N : ℤ) (((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; push_cast
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · rw [heq]
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      rw [div_lt_iff₀ hu_pos_r]
      have hrem := Int.emod_lt_of_pos ((m' : ℤ) + (N : ℤ) * (q : ℤ)) hu_pos_z
      have hdiv := Int.mul_ediv_add_emod ((m' : ℤ) + (N : ℤ) * (q : ℤ)) (u : ℤ)
      have hlt_z : (m' : ℤ) + (N : ℤ) * (q : ℤ) <
          ((((m' : ℤ) + (N : ℤ) * (q : ℤ)) / (u : ℤ)) + 1) * (u : ℤ) := by nlinarith
      exact_mod_cast hlt_z
  -- Bounds on unclamped ceiling `c_u := max (-N) (((m' - N q - 1) / u) + 1)` vs `realL`:
  let c_raw : ℤ := ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) / (u : ℤ) + 1
  have hc_ge : (((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ)) ≤ (c_raw : ℝ) := by
    rw [div_le_iff₀ hu_pos_r]
    have hrem := Int.emod_lt_of_pos ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) hu_pos_z
    have hdiv := Int.mul_ediv_add_emod ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) (u : ℤ)
    have hle_z : (m' : ℤ) - (N : ℤ) * (q : ℤ) ≤ c_raw * (u : ℤ) := by dsimp [c_raw]; nlinarith
    exact_mod_cast hle_z
  have hc_lt : (c_raw : ℝ) < (((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ)) + 1 := by
    have hdiv := Int.mul_ediv_add_emod ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) (u : ℤ)
    have hrem_nn := Int.emod_nonneg ((m' : ℤ) - (N : ℤ) * (q : ℤ) - 1) hu_pos_z.ne'
    have hlt_z : (c_raw - 1) * (u : ℤ) < (m' : ℤ) - (N : ℤ) * (q : ℤ) := by
      dsimp [c_raw]; nlinarith
    have hlt_r : ((c_raw : ℝ) - 1) * (u : ℝ) < (m' : ℝ) - (N : ℝ) * (q : ℝ) := by
      exact_mod_cast hlt_z
    have hdiv_r : (c_raw : ℝ) - 1 < ((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ) :=
      (lt_div_iff₀ hu_pos_r).mpr hlt_r
    linarith
  rcases lt_or_ge (realR m' N q u) (realL m' N q u) with hlt | hge
  · -- Empty real overlap: `max 0 (realR - realL) = 0`, and `endB < endA` so `endB - endA + 1 = 0`.
    have hmax0 : max 0 (realR m' N q u - realL m' N q u) = 0 := max_eq_left (by linarith)
    have hnot_le : ¬ (endA m' N q u ≤ endB m' N q u) := by
      intro hle
      have hmem : endA m' N q u ∈ Finset.Icc (endA m' N q u) (endB m' N q u) :=
        mem_Icc.mpr ⟨le_rfl, hle⟩
      obtain ⟨h1, h2, h3, h4⟩ := (mem_Icc_endA_endB_iff hu _).mp hmem
      have hr1 : -(N : ℝ) ≤ (endA m' N q u : ℝ) := by exact_mod_cast h1
      have hr2 : (endA m' N q u : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      have hr3 : ((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ) ≤ (endA m' N q u : ℝ) := by
        rw [div_le_iff₀ hu_pos_r]
        have : (m' : ℝ) - (N : ℝ) * (q : ℝ) ≤ (u : ℝ) * (endA m' N q u : ℝ) := by
          exact_mod_cast h3
        linarith
      have hr4 : (endA m' N q u : ℝ) ≤ ((m' : ℝ) + (N : ℝ) * (q : ℝ)) / (u : ℝ) := by
        rw [le_div_iff₀ hu_pos_r]
        have : (u : ℝ) * (endA m' N q u : ℝ) ≤ (m' : ℝ) + (N : ℝ) * (q : ℝ) := by
          exact_mod_cast h4
        linarith
      have hL_le : realL m' N q u ≤ (endA m' N q u : ℝ) := max_le hr1 hr3
      have hR_ge : (endA m' N q u : ℝ) ≤ realR m' N q u := le_min hr2 hr4
      linarith
    have hlen0 : endB m' N q u - endA m' N q u + 1 = 0 := by
      have := endA_le_endB_add_one (m' := m') (N := N) (q := q) hu
      omega
    rw [hmax0, hlen0]; norm_num
  · -- Nonempty real overlap: `realL ≤ realR ≤ N`, so `max (-N) c_raw ≤ N` and `endA = max (-N) c_raw`.
    have hmax_pos : max 0 (realR m' N q u - realL m' N q u) = realR m' N q u - realL m' N q u :=
      max_eq_right (by linarith)
    have hR_le_N : realR m' N q u ≤ (N : ℝ) := min_le_left _ _
    have hL_le_N : realL m' N q u ≤ (N : ℝ) := hge.trans hR_le_N
    have hc_max_lt : ((max (-(N : ℤ)) c_raw : ℤ) : ℝ) < realL m' N q u + 1 := by
      push_cast; unfold realL
      refine max_lt ?_ ?_
      · linarith [le_max_left (-(N : ℝ)) (((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ))]
      · linarith [le_max_right (-(N : ℝ)) (((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ)), hc_lt]
    have hc_max_ge : realL m' N q u ≤ ((max (-(N : ℤ)) c_raw : ℤ) : ℝ) := by
      push_cast; unfold realL
      exact max_le_max le_rfl hc_ge
    have hc_le_N1 : max (-(N : ℤ)) c_raw ≤ (N : ℤ) + 1 := by
      have hlt_N1 : ((max (-(N : ℤ)) c_raw : ℤ) : ℝ) < (N : ℝ) + 1 := by linarith
      have hlt_z : max (-(N : ℤ)) c_raw < (N : ℤ) + 1 := by exact_mod_cast hlt_N1
      omega
    have hendA_eq : endA m' N q u = max (-(N : ℤ)) c_raw := by
      unfold endA; exact min_eq_right hc_le_N1
    rw [hmax_pos, hendA_eq]
    push_cast at hendB_le hrealR_lt hc_max_lt hc_max_ge ⊢
    rw [abs_le]
    constructor <;> linarith

/-- Scaling identity linking `max 0 (realR - realL) / q` to `(g : ℝ) * archPhi`. -/
private lemma real_overlap_div_eq_archPhi {m m' g N q u : ℕ}
    (hg : 1 ≤ g) (hN : 1 ≤ N) (hq : 1 ≤ q) (hu : 1 ≤ u) (hm_eq : g * m' = m) :
    max 0 (realR m' N q u - realL m' N q u) / (q : ℝ) =
      (g : ℝ) * archPhi ((m : ℝ) / (N : ℝ) ^ 2)
        (((g * u : ℕ) : ℝ) / (N : ℝ)) (((g * q : ℕ) : ℝ) / (N : ℝ)) := by
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hu_r : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hx_pos : 0 < ((g * u : ℕ) : ℝ) / (N : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos hg hu)) hN_r
  have hz_pos : 0 < ((g * q : ℕ) : ℝ) / (N : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos hg hq)) hN_r
  rw [archPhi_of_pos hx_pos hz_pos]
  unfold archPsi realR realL
  let α : ℝ := (N : ℝ) ^ 2 / ((g : ℝ) * (u : ℝ))
  have hα_pos : 0 < α := by positivity
  have hmono_α : Monotone (fun t : ℝ => α * t) := fun _ _ h =>
    mul_le_mul_of_nonneg_left h hα_pos.le
  have hscale_psi :
      α * max 0 (min (((g * u : ℕ) : ℝ) / (N : ℝ))
          ((m : ℝ) / (N : ℝ) ^ 2 + ((g * q : ℕ) : ℝ) / (N : ℝ)) -
        max (-(((g * u : ℕ) : ℝ) / (N : ℝ)))
          ((m : ℝ) / (N : ℝ) ^ 2 - ((g * q : ℕ) : ℝ) / (N : ℝ))) =
      max 0 (min (N : ℝ) (((m' : ℝ) + (N : ℝ) * (q : ℝ)) / (u : ℝ)) -
        max (-(N : ℝ)) (((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ))) := by
    rw [hmono_α.map_max, mul_zero, mul_sub, hmono_α.map_min, hmono_α.map_max]
    have hm_r : (m : ℝ) = (g : ℝ) * (m' : ℝ) := by exact_mod_cast hm_eq.symm
    have e1 : α * (((g * u : ℕ) : ℝ) / (N : ℝ)) = (N : ℝ) := by
      dsimp [α]; push_cast; field_simp [hg_r.ne', hu_r.ne', hN_r.ne']
    have e2 : α * ((m : ℝ) / (N : ℝ) ^ 2 + ((g * q : ℕ) : ℝ) / (N : ℝ)) =
        ((m' : ℝ) + (N : ℝ) * (q : ℝ)) / (u : ℝ) := by
      dsimp [α]; rw [hm_r]; push_cast; field_simp [hg_r.ne', hu_r.ne', hN_r.ne']
    have e3 : α * (-(((g * u : ℕ) : ℝ) / (N : ℝ))) = -(N : ℝ) := by
      rw [mul_neg, e1]
    have e4 : α * ((m : ℝ) / (N : ℝ) ^ 2 - ((g * q : ℕ) : ℝ) / (N : ℝ)) =
        ((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ) := by
      dsimp [α]; rw [hm_r]; push_cast; field_simp [hg_r.ne', hu_r.ne', hN_r.ne']
    rw [e1, e2, e3, e4]
  rw [← hscale_psi]
  dsimp [α]; push_cast
  field_simp [hg_r.ne', hN_r.ne', hq_r.ne', hu_r.ne']

/-- Comparison between `(endB - endA + 1) / q` and `(g : ℝ) * archPhi`, accurate to `1 / q`. -/
private lemma abs_end_len_div_sub_archPhi_le {m m' g N q u : ℕ}
    (hg : 1 ≤ g) (hN : 1 ≤ N) (hq : 1 ≤ q) (hu : 1 ≤ u) (hm_eq : g * m' = m) :
    |((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ) -
        (g : ℝ) * archPhi ((m : ℝ) / (N : ℝ) ^ 2)
          (((g * u : ℕ) : ℝ) / (N : ℝ)) (((g * q : ℕ) : ℝ) / (N : ℝ))| ≤
      1 / (q : ℝ) := by
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [← real_overlap_div_eq_archPhi hg hN hq hu hm_eq, ← sub_div, abs_div, abs_of_pos hq_r]
  exact div_le_div_of_nonneg_right (abs_end_len_sub_real_le hu) hq_r.le

/-- Elementary congruence counting accuracy `|congCount q w A B - (B - A + 1) / q| ≤ 1` (`A ≤ B + 1`). -/
private lemma abs_congCount_sub_len_div_le {q : ℕ} (hq : 1 ≤ q) (w : ZMod q)
    {A B : ℤ} (hAB : A ≤ B + 1) :
    |(congCount q w A B : ℝ) - ((B - A + 1 : ℤ) : ℝ) / (q : ℝ)| ≤ 1 := by
  have : NeZero q := ⟨by omega⟩
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Helper: any interval `Icc C D` of length `D - C + 1 ≤ q` has `≤ 1` match mod `q`,
  -- and `= 1` match when `D - C + 1 = q`!
  have hshort_le : ∀ C D : ℤ, D - C + 1 ≤ (q : ℤ) → congCount q w C D ≤ 1 := by
    intro C D hlen
    unfold congCount
    refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ => ?_
    obtain ⟨hI₁, hm₁⟩ := mem_filter.mp hd₁
    obtain ⟨hI₂, hm₂⟩ := mem_filter.mp hd₂
    rw [mem_Icc] at hI₁ hI₂
    have hmod_zero : (((d₁ - d₂ : ℤ) : ZMod q)) = 0 := by
      push_cast; rw [hm₁, hm₂, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d₁ - d₂) q).mp hmod_zero
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (q : ℤ) * k ≤ (q : ℤ) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have : (q : ℤ) * 1 ≤ (q : ℤ) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    rw [hk0, mul_zero] at hk
    omega
  have hfull_eq : ∀ C : ℤ, congCount q w C (C + (q : ℤ) - 1) = 1 := by
    intro C
    have hle1 : congCount q w C (C + (q : ℤ) - 1) ≤ 1 := hshort_le C (C + (q : ℤ) - 1) (by omega)
    let r_w : ℕ := (w - (C : ZMod q)).val
    have hr_lt : r_w < q := ZMod.val_lt _
    let d₀ : ℤ := C + (r_w : ℤ)
    have hd₀_mem : d₀ ∈ (Finset.Icc C (C + (q : ℤ) - 1)).filter (fun d : ℤ => (d : ZMod q) = w) := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [d₀]; omega, by dsimp [d₀]; omega⟩, ?_⟩
      dsimp [d₀, r_w]
      push_cast
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    have hge1 : 1 ≤ congCount q w C (C + (q : ℤ) - 1) :=
      Finset.card_pos.mpr ⟨d₀, hd₀_mem⟩
    omega
  let L : ℕ := (B - A + 1).toNat
  have hB_eq : B = A + (L : ℤ) - 1 := by dsimp [L]; omega
  -- By induction on `k = L / q`, prove `k ≤ congCount q w A (A + (k * q + r₀) - 1) ≤ k + 1` for `r₀ < q`.
  have hblock : ∀ k r₀ : ℕ, r₀ < q →
      k ≤ congCount q w A (A + ((k * q + r₀ : ℕ) : ℤ) - 1) ∧
      congCount q w A (A + ((k * q + r₀ : ℕ) : ℤ) - 1) ≤ k + 1 := by
    intro k r₀ hr₀
    induction k with
    | zero =>
      simp only [zero_mul, zero_add, Nat.zero_le, true_and]
      exact hshort_le A (A + (r₀ : ℤ) - 1) (by omega)
    | succ j ih =>
      let M_j : ℤ := A + ((j * q + r₀ : ℕ) : ℤ)
      have hnat_eq : ((j + 1) * q + r₀ : ℕ) = (j * q + r₀) + q := by ring
      have hsplit : Finset.Icc A (A + (((j + 1) * q + r₀ : ℕ) : ℤ) - 1) =
          Finset.Icc A (M_j - 1) ∪ Finset.Icc M_j (M_j + (q : ℤ) - 1) := by
        ext d; simp only [mem_union, mem_Icc, hnat_eq, Nat.cast_add]
        dsimp [M_j]; omega
      have hdisj : Disjoint (Finset.Icc A (M_j - 1)) (Finset.Icc M_j (M_j + (q : ℤ) - 1)) := by
        rw [disjoint_left]; intro d h1 h2; rw [mem_Icc] at h1 h2; omega
      have hadd : congCount q w A (A + (((j + 1) * q + r₀ : ℕ) : ℤ) - 1) =
          congCount q w A (M_j - 1) + congCount q w M_j (M_j + (q : ℤ) - 1) := by
        unfold congCount
        rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
      rw [hadd, hfull_eq M_j]
      change j + 1 ≤ congCount q w A (A + ((j * q + r₀ : ℕ) : ℤ) - 1) + 1 ∧
        congCount q w A (A + ((j * q + r₀ : ℕ) : ℤ) - 1) + 1 ≤ j + 1 + 1
      omega
  have hL_decomp : (L / q) * q + (L % q) = L := by rw [mul_comm]; exact Nat.div_add_mod L q
  have hbounds := hblock (L / q) (L % q) (Nat.mod_lt L hq)
  rw [hL_decomp, ← hB_eq] at hbounds
  have hL_cast : ((B - A + 1 : ℤ) : ℝ) = (L : ℝ) := by dsimp [L]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  rw [hL_cast]
  have hdiv_lo : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hq_r]
    exact_mod_cast Nat.div_mul_le_self L q
  have hdiv_hi : (L : ℝ) / (q : ℝ) < ((L / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hq_r]
    have : L < (L / q + 1) * q := by
      have := Nat.lt_div_mul_add (a := L) (b := q) hq
      linarith [Nat.add_mul (L / q) 1 q, one_mul q]
    exact_mod_cast this
  have hc_lo : ((L / q : ℕ) : ℝ) ≤ (congCount q w A B : ℝ) := by exact_mod_cast hbounds.1
  have hc_hi : (congCount q w A B : ℝ) ≤ ((L / q : ℕ) : ℝ) + 1 := by exact_mod_cast hbounds.2
  rw [abs_le]
  constructor <;> linarith

/-- Submultiplicativity `gcd(a * b, c) ≤ gcd(a, c) * gcd(b, c)` for `c > 0`. -/
private lemma gcd_mul_le (a b : ℕ) {c : ℕ} (hc : 0 < c) :
    Nat.gcd (a * b) c ≤ Nat.gcd a c * Nat.gcd b c := by
  let g₁ := Nat.gcd a c
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_right a hc
  have ha_div : g₁ ∣ a := Nat.gcd_dvd_left a c
  have hc_div : g₁ ∣ c := Nat.gcd_dvd_right a c
  let a' := a / g₁
  let c' := c / g₁
  have ha_eq : a = g₁ * a' := (Nat.mul_div_cancel' ha_div).symm
  have hc_eq : c = g₁ * c' := (Nat.mul_div_cancel' hc_div).symm
  have hcop : Nat.Coprime a' c' := by
    have := Nat.gcd_div ha_div hc_div
    rw [show Nat.gcd a c = g₁ from rfl, Nat.div_self hg₁_pos] at this
    exact this
  have hmul : a * b = g₁ * (a' * b) := by rw [ha_eq, mul_assoc]
  conv_lhs => rw [hmul, hc_eq, Nat.gcd_mul_left, Nat.Coprime.gcd_mul_left_cancel b hcop]
  have hdvd_bc : Nat.gcd b c' ∣ Nat.gcd b c :=
    Nat.dvd_gcd (Nat.gcd_dvd_left b c')
      ((Nat.gcd_dvd_right b c').trans ⟨g₁, by rw [hc_eq, mul_comm]⟩)
  exact Nat.mul_le_mul_left g₁
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right b hc) hdvd_bc)

/-- Weighted harmonic-GCD sum bound `∑_{1 ≤ j ≤ K} gcd(M, j) / j ≤ τ(M) * (1 + log K)`. -/
private lemma sum_gcd_div_le {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Icc 1 K, (Nat.gcd M j : ℝ) / (j : ℝ) ≤
      (M.divisors.card : ℝ) * (1 + Real.log (K : ℝ)) := by
  have hmaps : ∀ j ∈ Finset.Icc 1 K, Nat.gcd M j ∈ M.divisors := fun j _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left M j, by omega⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib (d : ℕ) (hd : d ∈ M.divisors) :
      ∑ j ∈ (Finset.Icc 1 K).filter (fun j => Nat.gcd M j = d),
        ((Nat.gcd M j : ℝ) / (j : ℝ)) ≤
      1 + Real.log (K : ℝ) := by
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_r : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hinj :
        ∑ j ∈ (Finset.Icc 1 K).filter (fun j => Nat.gcd M j = d),
          ((Nat.gcd M j : ℝ) / (j : ℝ)) =
        ∑ k ∈ ((Finset.Icc 1 K).filter (fun j => Nat.gcd M j = d)).image (· / d),
          (k : ℝ)⁻¹ := by
      rw [sum_image]
      · refine sum_congr rfl fun j hj => ?_
        obtain ⟨_, hgcd⟩ := mem_filter.mp hj
        rw [hgcd]
        have hdvd : d ∣ j := by rw [← hgcd]; exact Nat.gcd_dvd_right M j
        obtain ⟨k, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left k hd_pos, Nat.cast_mul]
        field_simp [hd_r]
      · intro j₁ hj₁ j₂ hj₂ he
        have hd₁ : d ∣ j₁ := by rw [← (mem_filter.mp hj₁).2]; exact Nat.gcd_dvd_right M j₁
        have hd₂ : d ∣ j₂ := by rw [← (mem_filter.mp hj₂).2]; exact Nat.gcd_dvd_right M j₂
        dsimp at he
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, he]
    rw [hinj]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans
      (TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log K hK)
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hjI, hgcd⟩ := mem_filter.mp hj
    rw [mem_Icc] at hjI ⊢
    have hdvd : d ∣ j := by rw [← hgcd]; exact Nat.gcd_dvd_right M j
    exact ⟨Nat.div_pos (Nat.le_of_dvd hjI.1 hdvd) hd_pos, (Nat.div_le_self j d).trans hjI.2⟩
  calc
    ∑ d ∈ M.divisors,
        ∑ j ∈ (Finset.Icc 1 K).filter (fun j => Nat.gcd M j = d),
          ((Nat.gcd M j : ℝ) / (j : ℝ))
        ≤ ∑ _d ∈ M.divisors, (1 + Real.log (K : ℝ)) := sum_le_sum hfib
    _ = (M.divisors.card : ℝ) * (1 + Real.log (K : ℝ)) := by rw [sum_const, nsmul_eq_mul]

/-- Symmetric GCD-over-chord sum `∑_{1 ≤ h ≤ q - 1} gcd(h, q) / min(h, q - h) ≤ 2 τ(q) (1 + log q)`. -/
private lemma sum_gcd_div_min_le {q : ℕ} (hq : 2 ≤ q) :
    ∑ h ∈ Finset.Icc 1 (q - 1),
      (Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ) ≤
      2 * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hsplit (h : ℕ) (hh : h ∈ Finset.Icc 1 (q - 1)) :
      (Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ) ≤
        (Nat.gcd q h : ℝ) / (h : ℝ) + (Nat.gcd q (q - h) : ℝ) / ((q - h : ℕ) : ℝ) := by
    rw [mem_Icc] at hh
    have hgcd_sym : Nat.gcd q (q - h) = Nat.gcd h q := by
      rw [Nat.gcd_comm q (q - h)]
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd
          (by
            have h1 := Nat.dvd_sub (Nat.gcd_dvd_right (q - h) q) (Nat.gcd_dvd_left (q - h) q)
            rwa [Nat.sub_sub_self (by omega : h ≤ q)] at h1)
          (Nat.gcd_dvd_right _ _)
      · exact Nat.dvd_gcd
          (Nat.dvd_sub (Nat.gcd_dvd_right h q) (Nat.gcd_dvd_left h q))
          (Nat.gcd_dvd_right _ _)
    rw [hgcd_sym, Nat.gcd_comm q h]
    rcases le_total h (q - h) with hle | hge
    · rw [min_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hge]; exact le_add_of_nonneg_left (by positivity)
  refine (sum_le_sum hsplit).trans ?_
  rw [sum_add_distrib]
  have hrefl : ∑ h ∈ Finset.Icc 1 (q - 1), (Nat.gcd q (q - h) : ℝ) / ((q - h : ℕ) : ℝ) =
      ∑ h ∈ Finset.Icc 1 (q - 1), (Nat.gcd q h : ℝ) / (h : ℝ) := by
    refine sum_bij (fun h _ => q - h) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro h hh; rw [mem_Icc] at hh ⊢; omega
    · intro h₁ hh₁ h₂ hh₂ he; rw [mem_Icc] at hh₁ hh₂; omega
    · intro h hh; rw [mem_Icc] at hh
      exact ⟨q - h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hrefl]
  have hsub : ∑ h ∈ Finset.Icc 1 (q - 1), (Nat.gcd q h : ℝ) / (h : ℝ) ≤
      ∑ h ∈ Finset.Icc 1 q, (Nat.gcd q h : ℝ) / (h : ℝ) :=
    sum_le_sum_of_subset_of_nonneg
      (fun h hh => mem_Icc.mpr ⟨(mem_Icc.mp hh).1, (mem_Icc.mp hh).2.trans (Nat.sub_le q 1)⟩)
      (fun _ _ _ => by positivity)
  linarith [sum_gcd_div_le (M := q) (K := q) (by omega) (by omega)]

/-- Unweighted chord harmonic bound `∑_{1 ≤ h ≤ q - 1} 1 / min(h, q - h) ≤ 2 (1 + log q)`. -/
private lemma sum_inv_min_le {q : ℕ} (hq : 2 ≤ q) :
    ∑ h ∈ Finset.Icc 1 (q - 1), 1 / ((min h (q - h) : ℕ) : ℝ) ≤
      2 * (1 + Real.log (q : ℝ)) := by
  have hsplit (h : ℕ) (_hh : h ∈ Finset.Icc 1 (q - 1)) :
      1 / ((min h (q - h) : ℕ) : ℝ) ≤ (h : ℝ)⁻¹ + ((q - h : ℕ) : ℝ)⁻¹ := by
    rcases le_total h (q - h) with hle | hge
    · rw [min_eq_left hle, one_div]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hge, one_div]; exact le_add_of_nonneg_left (by positivity)
  refine (sum_le_sum hsplit).trans ?_
  rw [sum_add_distrib]
  have hrefl : ∑ h ∈ Finset.Icc 1 (q - 1), ((q - h : ℕ) : ℝ)⁻¹ =
      ∑ h ∈ Finset.Icc 1 (q - 1), (h : ℝ)⁻¹ := by
    refine sum_bij (fun h _ => q - h) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro h hh; rw [mem_Icc] at hh ⊢; omega
    · intro h₁ hh₁ h₂ hh₂ he; rw [mem_Icc] at hh₁ hh₂; omega
    · intro h hh; rw [mem_Icc] at hh
      exact ⟨q - h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hrefl]
  have hsub : ∑ h ∈ Finset.Icc 1 (q - 1), (h : ℝ)⁻¹ ≤ ∑ h ∈ Finset.Icc 1 q, (h : ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg
      (fun h hh => mem_Icc.mpr ⟨(mem_Icc.mp hh).1, (mem_Icc.mp hh).2.trans (Nat.sub_le q 1)⟩)
      (fun _ _ _ => by positivity)
  linarith [TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log q (by omega)]

/-- Normalized discrete boxcar Fourier factor `(1 / r) * ∑_{0 ≤ j < r} e_q(σ * h * j)`. -/
private def boxKer (q r : ℕ) (σ : ℤ) (h : ℕ) : ℂ :=
  (1 / (r : ℂ)) * ∑ j ∈ Finset.range r, eMod q (σ * (h : ℤ) * (j : ℤ))

private lemma norm_boxKer_le_one {q r : ℕ} (hr : 1 ≤ r) (σ : ℤ) (h : ℕ) :
    ‖boxKer q r σ h‖ ≤ 1 := by
  have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  unfold boxKer
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc
    (1 / (r : ℝ)) * ‖∑ j ∈ Finset.range r, eMod q (σ * (h : ℤ) * (j : ℤ))‖
        ≤ (1 / (r : ℝ)) * ∑ j ∈ Finset.range r, ‖eMod q (σ * (h : ℤ) * (j : ℤ))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (1 / (r : ℝ)) * (r : ℝ) := by
          simp_rw [norm_eMod]
          rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    _ = 1 := one_div_mul_cancel hr_r.ne'

private lemma norm_boxKer_le_chord {q r h : ℕ} (hr : 1 ≤ r) (hh1 : 1 ≤ h) (hh2 : h < q)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ‖boxKer q r σ h‖ ≤ (q : ℝ) / (2 * (r : ℝ) * ((min h (q - h) : ℕ) : ℝ)) := by
  have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  unfold boxKer
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hsum_eq : ∑ j ∈ Finset.range r, eMod q (σ * (h : ℤ) * (j : ℤ)) =
      ∑ d ∈ Finset.Icc (0 : ℤ) ((r : ℤ) - 1), eMod q ((σ * (h : ℤ)) * d) := by
    refine sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
    · intro j₁ _ j₂ _ he; exact Int.ofNat.inj he
    · intro d hd; rw [mem_Icc] at hd
      refine ⟨d.toNat, mem_range.mpr (by omega), by omega⟩
  rw [hsum_eq]
  have hgeom : ‖∑ d ∈ Finset.Icc (0 : ℤ) ((r : ℤ) - 1), eMod q ((σ * (h : ℤ)) * d)‖ ≤
      (q : ℝ) / (2 * ((min h (q - h) : ℕ) : ℝ)) := by
    rcases hσ with rfl | rfl
    · simpa [one_mul] using norm_geom_sum_eMod_Icc_le hh1 hh2 0 ((r : ℤ) - 1)
    · simpa using norm_geom_sum_eMod_neg_Icc_le hh1 hh2 0 ((r : ℤ) - 1)
  calc
    (1 / (r : ℝ)) * ‖∑ d ∈ Finset.Icc (0 : ℤ) ((r : ℤ) - 1), eMod q ((σ * (h : ℤ)) * d)‖
        ≤ (1 / (r : ℝ)) * ((q : ℝ) / (2 * ((min h (q - h) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (q : ℝ) / (2 * (r : ℝ) * ((min h (q - h) : ℕ) : ℝ)) := by ring

/-- Parseval L² bound `∑_{1 ≤ h ≤ q - 1} ‖boxKer q r σ h‖² ≤ q / r` for `1 ≤ r ≤ q`. -/
private lemma sum_norm_boxKer_sq_le {q r : ℕ} (hq : 2 ≤ q) (hr1 : 1 ≤ r) (hrq : r ≤ q)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∑ h ∈ Finset.Icc 1 (q - 1), ‖boxKer q r σ h‖ ^ 2 ≤ (q : ℝ) / (r : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  -- Extend sum to all `h ∈ Finset.range q` and evaluate in `ℂ` using `‖z‖² = (z * star z).re`!
  have hsub : ∑ h ∈ Finset.Icc 1 (q - 1), ‖boxKer q r σ h‖ ^ 2 ≤
      ∑ h ∈ Finset.range q, ‖boxKer q r σ h‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg
      (fun h hh => mem_range.mpr (by have := (mem_Icc.mp hh).2; omega))
      (fun _ _ _ => sq_nonneg _)
  refine hsub.trans_eq ?_
  have hnorm_sq (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq, ← Complex.re_sum]
  -- Evaluate the complex Parseval sum `∑ h ∈ range q, boxKer q r σ h * star (boxKer q r σ h)`.
  have hparseval :
      ∑ h ∈ Finset.range q, boxKer q r σ h * star (boxKer q r σ h) = ((q : ℂ) / (r : ℂ)) := by
    unfold boxKer
    simp_rw [star_mul', star_div₀, star_one, star_natCast, star_sum, star_eMod]
    have hpull :
        ∑ h ∈ Finset.range q,
            ((1 / (r : ℂ)) * ∑ j₁ ∈ Finset.range r, eMod q (σ * (h : ℤ) * (j₁ : ℤ))) *
              ((1 / (r : ℂ)) * ∑ j₂ ∈ Finset.range r, eMod q (-(σ * (h : ℤ) * (j₂ : ℤ)))) =
        (1 / ((r : ℂ) ^ 2)) *
          ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
            ∑ hz : ZMod q, eZMod (((σ * ((j₁ : ℤ) - (j₂ : ℤ)) : ℤ) : ZMod q) * hz) := by
      have hfactor (h : ℕ) :
          ((1 / (r : ℂ)) * ∑ j₁ ∈ Finset.range r, eMod q (σ * (h : ℤ) * (j₁ : ℤ))) *
            ((1 / (r : ℂ)) * ∑ j₂ ∈ Finset.range r, eMod q (-(σ * (h : ℤ) * (j₂ : ℤ)))) =
          (1 / ((r : ℂ) ^ 2)) *
            ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
              eMod q (σ * ((j₁ : ℤ) - (j₂ : ℤ)) * (h : ℤ)) := by
        rw [mul_mul_mul_comm, one_div_mul_one_div, ← sq, sum_mul]
        congr 1
        refine sum_congr rfl fun j₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j₂ _ => ?_
        rw [← eMod_add]
        congr 2; ring
      simp_rw [hfactor, ← mul_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun j₁ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j₂ _ => ?_
      refine sum_bij (fun h _ => (h : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro h₁ hh₁ h₂ hh₂ he
        have hv := congrArg ZMod.val he
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hh₁),
          Nat.mod_eq_of_lt (mem_range.mp hh₂)] at hv
      · intro hz _
        exact ⟨hz.val, mem_range.mpr (ZMod.val_lt hz), ZMod.natCast_zmod_val hz⟩
      · intro h _
        rw [← eZMod_intCast]
        push_cast; rfl
    rw [hpull]
    simp_rw [sum_eZMod_mul]
    -- Since `j₁, j₂ ∈ range r` and `r ≤ q`, `σ * (j₁ - j₂) ≡ 0 (mod q) ↔ j₁ = j₂`!
    have hdiag (j₁ : ℕ) (hj₁ : j₁ ∈ Finset.range r) :
        ∑ j₂ ∈ Finset.range r,
          (if ((σ * ((j₁ : ℤ) - (j₂ : ℤ)) : ℤ) : ZMod q) = 0 then (q : ℂ) else 0) = (q : ℂ) := by
      rw [sum_eq_single j₁]
      · simp
      · intro j₂ hj₂ hne
        rw [ite_eq_right]
        intro hz0
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz0
        rw [mem_range] at hj₁ hj₂
        have hk0 : k = 0 := by
          by_contra hkne
          have habs : (q : ℤ) ≤ |σ * ((j₁ : ℤ) - (j₂ : ℤ))| := by
            rw [hk, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (q : ℤ))]
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
            nlinarith
          have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
          rw [abs_mul, hσ_abs, one_mul] at habs
          rcases le_or_gt (j₁ : ℤ) (j₂ : ℤ) with hle | hgt
          · rw [abs_of_nonpos (by omega)] at habs; omega
          · rw [abs_of_pos (by omega)] at habs; omega
        rw [hk0, mul_zero] at hk
        rcases mul_eq_zero.mp hk with hσ0 | hsub0
        · rcases hσ with rfl | rfl <;> norm_num at hσ0
        · apply hne; omega
      · intro hnot; exact False.elim (hnot hj₁)
    rw [sum_congr rfl hdiag, sum_const, card_range, nsmul_eq_mul]
    have hr_c : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hr_c]
  rw [hparseval]
  have : ((q : ℂ) / (r : ℂ)) = (((q : ℝ) / (r : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]

/-- Discrete Abel summation by parts bound on `Finset.Icc u₁ u₂` (`1 ≤ u₁`). -/
private lemma abel_summation_norm_le {u₁ u₂ : ℕ} (hu₁ : 1 ≤ u₁) (a b : ℕ → ℂ)
    {M B₀ V : ℝ} (hM0 : 0 ≤ M) (hB0 : 0 ≤ B₀) (hV0 : 0 ≤ V)
    (hS : ∀ X ≤ u₂, ‖∑ u ∈ Finset.Icc 1 X, a u‖ ≤ M)
    (hb : ∀ u ∈ Finset.Icc u₁ u₂, ‖b u‖ ≤ B₀)
    (hvar : ∑ u ∈ Finset.Icc u₁ (u₂ - 1), ‖b (u + 1) - b u‖ ≤ V) :
    ‖∑ u ∈ Finset.Icc u₁ u₂, a u * b u‖ ≤ M * (2 * B₀ + V) := by
  by_cases hle : u₁ ≤ u₂
  · let S (X : ℕ) : ℂ := ∑ u ∈ Finset.Icc 1 X, a u
    have ha_diff (u : ℕ) (hu : 1 ≤ u) : a u = S u - S (u - 1) := by
      dsimp [S]
      have hu_eq : u - 1 + 1 = u := by omega
      conv_rhs => rw [← hu_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ u - 1 + 1)]
      rw [hu_eq]; ring
    have habel_id : ∀ K : ℕ, u₁ ≤ K →
        ∑ u ∈ Finset.Icc u₁ K, a u * b u =
          S K * b K - S (u₁ - 1) * b u₁ -
            ∑ u ∈ Finset.Icc u₁ (K - 1), S u * (b (u + 1) - b u) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        have hempty : Finset.Icc u₁ (u₁ - 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [Icc_self, sum_singleton, hempty, sum_empty, ha_diff u₁ hu₁]
        ring
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega : u₁ ≤ k + 1), ih, ha_diff (k + 1) (by omega)]
        have hsub_k : k + 1 - 1 = k := by omega
        rw [hsub_k]
        have hsplit_k : Finset.Icc u₁ k = insert k (Finset.Icc u₁ (k - 1)) := by
          ext u; simp only [mem_Icc, mem_insert]; omega
        have hnot_mem : k ∉ Finset.Icc u₁ (k - 1) := by simp only [mem_Icc]; omega
        rw [hsplit_k, sum_insert hnot_mem]
        ring
    rw [habel_id u₂ hle]
    have h1 : ‖S u₂ * b u₂‖ ≤ M * B₀ := by
      rw [norm_mul]
      exact mul_le_mul (hS u₂ le_rfl) (hb u₂ (mem_Icc.mpr ⟨hle, le_rfl⟩)) (norm_nonneg _) hM0
    have h2 : ‖S (u₁ - 1) * b u₁‖ ≤ M * B₀ := by
      rw [norm_mul]
      exact mul_le_mul (hS (u₁ - 1) (by omega)) (hb u₁ (mem_Icc.mpr ⟨le_rfl, hle⟩)) (norm_nonneg _) hM0
    have h3 : ‖∑ u ∈ Finset.Icc u₁ (u₂ - 1), S u * (b (u + 1) - b u)‖ ≤ M * V := by
      calc
        ‖∑ u ∈ Finset.Icc u₁ (u₂ - 1), S u * (b (u + 1) - b u)‖
            ≤ ∑ u ∈ Finset.Icc u₁ (u₂ - 1), ‖S u * (b (u + 1) - b u)‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ Finset.Icc u₁ (u₂ - 1), M * ‖b (u + 1) - b u‖ := by
              refine sum_le_sum fun u hu => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hS u (by have := (mem_Icc.mp hu).2; omega)) (norm_nonneg _)
        _ = M * ∑ u ∈ Finset.Icc u₁ (u₂ - 1), ‖b (u + 1) - b u‖ := by rw [← mul_sum]
        _ ≤ M * V := mul_le_mul_of_nonneg_left hvar hM0
    calc
      ‖S u₂ * b u₂ - S (u₁ - 1) * b u₁ -
          ∑ u ∈ Finset.Icc u₁ (u₂ - 1), S u * (b (u + 1) - b u)‖
          ≤ ‖S u₂ * b u₂ - S (u₁ - 1) * b u₁‖ +
              ‖∑ u ∈ Finset.Icc u₁ (u₂ - 1), S u * (b (u + 1) - b u)‖ := norm_sub_le _ _
      _ ≤ ‖S u₂ * b u₂‖ + ‖S (u₁ - 1) * b u₁‖ +
              ‖∑ u ∈ Finset.Icc u₁ (u₂ - 1), S u * (b (u + 1) - b u)‖ := by
            linarith [norm_sub_le (S u₂ * b u₂) (S (u₁ - 1) * b u₁)]
      _ ≤ M * B₀ + M * B₀ + M * V := by linarith
      _ = M * (2 * B₀ + V) := by ring
  · rw [Finset.Icc_eq_empty hle, sum_empty, norm_zero]
    positivity

/-- Weil–Pólya–Vinogradov incomplete Kloosterman error term at modulus `q`. -/
private def weilErr (q : ℕ) : ℝ :=
  (4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) * (q : ℝ) ^ (3 / 4 : ℝ)

/-- Oscillatory nonzero-frequency error bound at modulus `q` and boxcar width `r`. -/
private def oscErr (m' N K q r : ℕ) : ℝ :=
  2 * (K : ℝ) * ((Nat.gcd m' q : ℝ) / (q : ℝ)) *
      (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) +
    12 * (N : ℝ) * (K : ℝ) * ((Nat.gcd m' q : ℝ) / ((q : ℝ) * (r : ℝ))) *
      (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) +
    2 * (1 + Real.log (q : ℝ)) * weilErr q +
    (12 * (N : ℝ) / (r : ℝ)) * weilErr q

/-- Unified 2-fold boxcar Fourier + Abel summation approximation on `Finset.Icc u₁ u₂` (`s = ±1`). -/
private lemma boxcar_congruence_sum_approx {m' N K q r u₁ u₂ : ℕ}
    (hm' : 1 ≤ m') (hN : 1 ≤ N) (hq : 2 ≤ q) (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hu₁ : 1 ≤ u₁) (hu₂K : u₂ ≤ K) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hnoncross : ∀ u ∈ Finset.Icc u₁ u₂, ∀ j₁ ∈ Finset.range r, ∀ j₂ ∈ Finset.range r,
      endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ)) ≤
        endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ)) + 1) :
    let U := (Finset.Icc u₁ u₂).filter (fun u => Nat.Coprime u q)
    |(∑ u ∈ U, (1 / (r : ℝ) ^ 2) *
        ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
          (congCount q (((m' : ZMod q) * ((u : ZMod q))⁻¹))
            (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ)))
            (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ))) : ℝ)) -
      (∑ u ∈ U,
        ((endB m' N q u - endA m' N q u + 1 + 2 * s * ((r : ℤ) - 1) : ℤ) : ℝ) / (q : ℝ))| ≤
      oscErr m' N K q r := by
  intro U
  have : NeZero q := ⟨by omega⟩
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_c : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hneg_s : -s = 1 ∨ -s = -1 := by
    rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by norm_num)
  -- Step 1: Fourier expansion of `(congCount q w A' B' : ℂ)` for `A' ≤ B' + 1`.
  have hcong_fourier (w : ZMod q) (A' B' : ℤ) (hAB' : A' ≤ B' + 1) :
      ((congCount q w A' B' : ℕ) : ℂ) =
        (((B' - A' + 1 : ℤ) : ℂ) / (q : ℂ)) +
          (1 / (q : ℂ)) * ∑ h ∈ Finset.Icc 1 (q - 1),
            eZMod (-w * (h : ZMod q)) *
              ((eMod q ((h : ℤ) * (B' + 1)) - eMod q ((h : ℤ) * A')) / (eMod q (h : ℤ) - 1)) := by
    unfold congCount
    have hcard_sum : (((#((Finset.Icc A' B').filter fun d : ℤ => (d : ZMod q) = w) : ℕ) : ℂ)) =
        ∑ d ∈ Finset.Icc A' B', (if (d : ZMod q) = w then (1 : ℂ) else 0) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_sum]
    have hind (d : ℤ) : (if (d : ZMod q) = w then (1 : ℂ) else 0) =
        (1 / (q : ℂ)) * ∑ h ∈ Finset.range q, eZMod (((d : ZMod q) - w) * (h : ZMod q)) := by
      have hbij : ∑ h ∈ Finset.range q, eZMod (((d : ZMod q) - w) * (h : ZMod q)) =
          ∑ hz : ZMod q, eZMod (((d : ZMod q) - w) * hz) := by
        refine sum_bij (fun h _ => (h : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro h₁ hh₁ h₂ hh₂ he
          have hv := congrArg ZMod.val he
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hh₁),
            Nat.mod_eq_of_lt (mem_range.mp hh₂)] at hv
        · intro hz _
          exact ⟨hz.val, mem_range.mpr (ZMod.val_lt hz), ZMod.natCast_zmod_val hz⟩
      rw [hbij, sum_eZMod_mul]
      by_cases hdw : (d : ZMod q) = w
      · rw [ite_eq_left hdw, ite_eq_left (sub_eq_zero.mpr hdw), one_div_mul_cancel hq_c]
      · rw [ite_eq_right hdw, ite_eq_right (mt sub_eq_zero.mp hdw), mul_zero]
    simp_rw [hind, ← mul_sum]
    rw [sum_comm]
    have hsplit_q : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext h; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit_q, sum_insert (by simp), mul_add]
    congr 1
    · simp only [Nat.cast_zero, mul_zero, eZMod_zero, sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      have hlen_z : ((B' + 1 - A').toNat : ℤ) = B' - A' + 1 := by omega
      have hlen : ((B' + 1 - A').toNat : ℂ) = ((B' - A' + 1 : ℤ) : ℂ) := by
        exact_mod_cast hlen_z
      rw [hlen]; ring
    · congr 1
      refine sum_congr rfl fun h hh => ?_
      rw [mem_Icc] at hh
      have hchar (d : ℤ) : eZMod (((d : ZMod q) - w) * (h : ZMod q)) =
          eZMod (-w * (h : ZMod q)) * eMod q ((h : ℤ) * d) := by
        have : ((d : ZMod q) - w) * (h : ZMod q) = -w * (h : ZMod q) + ((h : ℤ) * d : ℤ) := by
          push_cast; ring
        rw [this, eZMod_add, eZMod_intCast]
      simp_rw [hchar, ← mul_sum]
      have hne1 : eMod q (h : ℤ) ≠ 1 := by
        intro heq1
        have hpos : (0 : ℝ) < (4 : ℝ) * ((min h (q - h) : ℕ) : ℝ) / (q : ℝ) := by
          have : 0 < min h (q - h) := by omega
          positivity
        have hge := norm_eMod_sub_one_ge (q := q) (h := h) hh.1 (by omega)
        rw [heq1, sub_self, norm_zero] at hge
        linarith
      rw [geom_sum_eMod_Icc (h : ℤ) hAB' hne1]
  -- Step 2: Average over `j₁, j₂ ∈ Finset.range r` in `ℂ`!
  have hrange_sum_r : ∑ j ∈ Finset.range r, (j : ℂ) = ((r : ℂ) * ((r : ℂ) - 1)) / 2 := by
    have hnat_all : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, j = n * (n - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
        cases k with
        | zero => simp
        | succ m =>
          have hsub : m + 1 - 1 = m := by omega
          rw [hsub]; ring
    have hcast : (2 : ℂ) * (∑ j ∈ Finset.range r, (j : ℂ)) = (r : ℂ) * ((r : ℂ) - 1) := by
      have hc := congrArg (Nat.cast : ℕ → ℂ) (hnat_all r)
      push_cast at hc
      rw [Nat.cast_sub hr1] at hc
      simpa using hc
    linear_combination (1 / 2 : ℂ) * hcast
  have hbox_u (u : ℕ) (hu : u ∈ U) :
      ((1 / (r : ℂ) ^ 2) * ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
        ((congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
          (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ)))
          (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ))) : ℕ) : ℂ)) =
      (((endB m' N q u - endA m' N q u + 1 + 2 * s * ((r : ℤ) - 1) : ℤ) : ℂ) / (q : ℂ)) +
        (1 / (q : ℂ)) * ∑ h ∈ Finset.Icc 1 (q - 1),
          eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
            ((eMod q ((h : ℤ) * (endB m' N q u + 1)) * (boxKer q r s h) ^ 2 -
              eMod q ((h : ℤ) * endA m' N q u) * (boxKer q r (-s) h) ^ 2) /
              (eMod q (h : ℤ) - 1)) := by
    have hu_Icc : u ∈ Finset.Icc u₁ u₂ := (mem_filter.mp hu).1
    have hterm (j₁ : ℕ) (hj₁ : j₁ ∈ Finset.range r) (j₂ : ℕ) (hj₂ : j₂ ∈ Finset.range r) :=
      hcong_fourier ((m' : ZMod q) * ((u : ZMod q))⁻¹)
        (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ)))
        (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ)))
        (hnoncross u hu_Icc j₁ hj₁ j₂ hj₂)
    rw [sum_congr rfl fun j₁ hj₁ => sum_congr rfl fun j₂ hj₂ => hterm j₁ hj₁ j₂ hj₂]
    simp_rw [sum_add_distrib]
    rw [mul_add]
    congr 1
    · -- Zero-frequency average:
      have hlen_id (j₁ j₂ : ℕ) :
          (((endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ)) -
              (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ))) + 1 : ℤ) : ℂ) / (q : ℂ)) =
          (((endB m' N q u - endA m' N q u + 1 : ℤ) : ℂ) +
            2 * (s : ℂ) * (j₁ : ℂ) + 2 * (s : ℂ) * (j₂ : ℂ)) / (q : ℂ) := by
        push_cast; ring
      simp_rw [hlen_id, ← sum_div]
      have hsum_j2 (j₁ : ℕ) :
          ∑ j₂ ∈ Finset.range r,
            (((endB m' N q u - endA m' N q u + 1 : ℤ) : ℂ) +
              2 * (s : ℂ) * (j₁ : ℂ) + 2 * (s : ℂ) * (j₂ : ℂ)) =
          (r : ℂ) * (((endB m' N q u - endA m' N q u + 1 : ℤ) : ℂ) + 2 * (s : ℂ) * (j₁ : ℂ)) +
            2 * (s : ℂ) * (((r : ℂ) * ((r : ℂ) - 1)) / 2) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, hrange_sum_r]
      simp_rw [hsum_j2]
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum, hrange_sum_r, sum_const, card_range, nsmul_eq_mul]
      push_cast
      field_simp [hr_c, hq_c]
      ring
    · -- Nonzero frequencies: swap `(j₁, j₂)` inside `h ∈ Icc 1 (q - 1)` and factor `boxKer²`!
      simp_rw [← mul_sum]
      rw [← mul_assoc, mul_comm (1 / (r : ℂ) ^ 2) (1 / (q : ℂ)), mul_assoc]
      congr 1
      have hswap3 :
          (1 / (r : ℂ) ^ 2) *
              (∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r, ∑ h ∈ Finset.Icc 1 (q - 1),
                eZMod (-((m' : ZMod q) * ((u : ZMod q))⁻¹) * (h : ZMod q)) *
                  ((eMod q ((h : ℤ) * (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ)) + 1)) -
                    eMod q ((h : ℤ) * (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ))))) /
                      (eMod q (h : ℤ) - 1))) =
          ∑ h ∈ Finset.Icc 1 (q - 1),
            (1 / (r : ℂ) ^ 2) *
              ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
                eZMod (-((m' : ZMod q) * ((u : ZMod q))⁻¹) * (h : ZMod q)) *
                  ((eMod q ((h : ℤ) * (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ)) + 1)) -
                    eMod q ((h : ℤ) * (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ))))) /
                      (eMod q (h : ℤ) - 1)) := by
        have hs_in : ∀ j₁ : ℕ,
            (∑ j₂ ∈ Finset.range r, ∑ h ∈ Finset.Icc 1 (q - 1),
              eZMod (-((m' : ZMod q) * ((u : ZMod q))⁻¹) * (h : ZMod q)) *
                ((eMod q ((h : ℤ) * (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ)) + 1)) -
                  eMod q ((h : ℤ) * (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ))))) /
                    (eMod q (h : ℤ) - 1))) =
            ∑ h ∈ Finset.Icc 1 (q - 1), ∑ j₂ ∈ Finset.range r,
              eZMod (-((m' : ZMod q) * ((u : ZMod q))⁻¹) * (h : ZMod q)) *
                ((eMod q ((h : ℤ) * (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ)) + 1)) -
                  eMod q ((h : ℤ) * (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ))))) /
                    (eMod q (h : ℤ) - 1)) := fun _ => sum_comm
        simp_rw [hs_in]
        rw [sum_comm, mul_sum]
      rw [hswap3]
      refine sum_congr rfl fun h _ => ?_
      simp_rw [← mul_sum]
      have hw_cast : -((m' : ZMod q) * ((u : ZMod q))⁻¹) * (h : ZMod q) =
          ((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹ := by
        push_cast; ring
      rw [hw_cast]
      have hexp_split (j₁ j₂ : ℕ) :
          (eMod q ((h : ℤ) * (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ)) + 1)) -
            eMod q ((h : ℤ) * (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ))))) /
              (eMod q (h : ℤ) - 1) =
          (eMod q ((h : ℤ) * (endB m' N q u + 1)) *
              (eMod q (s * (h : ℤ) * (j₁ : ℤ)) * eMod q (s * (h : ℤ) * (j₂ : ℤ))) -
            eMod q ((h : ℤ) * endA m' N q u) *
              (eMod q ((-s) * (h : ℤ) * (j₁ : ℤ)) * eMod q ((-s) * (h : ℤ) * (j₂ : ℤ)))) /
              (eMod q (h : ℤ) - 1) := by
        congr 1; congr 1
        · rw [← eMod_add, ← eMod_add]; congr 1; ring
        · rw [← eMod_add, ← eMod_add]; congr 1; ring
      simp_rw [hexp_split, ← sum_div]
      unfold boxKer
      have hker_sq (σ : ℤ) :
          ((1 / (r : ℂ)) * ∑ j ∈ Finset.range r, eMod q (σ * (h : ℤ) * (j : ℤ))) ^ 2 =
          (1 / (r : ℂ) ^ 2) * ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
            (eMod q (σ * (h : ℤ) * (j₁ : ℤ)) * eMod q (σ * (h : ℤ) * (j₂ : ℤ))) := by
        rw [sq (1 / (r : ℂ) * _), mul_mul_mul_comm, ← sq (1 / (r : ℂ)), one_div_pow, sum_mul]
        congr 1
        refine sum_congr rfl fun j₁ _ => by rw [mul_sum]
      rw [hker_sq s, hker_sq (-s)]
      simp_rw [Finset.sum_sub_distrib, ← mul_sum, ← sum_mul]
      field_simp [hr_c]
  -- Step 3: Sum `hbox_u` over `u ∈ U`, swap `u` and `h`, and apply `abel_summation_norm_le`!
  let LHS_r : ℝ :=
    (∑ u ∈ U, (1 / (r : ℝ) ^ 2) *
        ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
          (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
            (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ)))
            (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ))) : ℝ)) -
      (∑ u ∈ U,
        ((endB m' N q u - endA m' N q u + 1 + 2 * s * ((r : ℤ) - 1) : ℤ) : ℝ) / (q : ℝ))
  have hcast_diff : (LHS_r : ℂ) =
      (1 / (q : ℂ)) * ∑ h ∈ Finset.Icc 1 (q - 1),
        (((boxKer q r s h) ^ 2) *
          (∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
            (eMod q ((h : ℤ) * (endB m' N q u + 1)) / (eMod q (h : ℤ) - 1))) -
        ((boxKer q r (-s) h) ^ 2) *
          (∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
            (eMod q ((h : ℤ) * endA m' N q u) / (eMod q (h : ℤ) - 1)))) := by
    have h1 : (LHS_r : ℂ) =
        ∑ u ∈ U,
          (((1 / (r : ℂ) ^ 2) * ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
            ((congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
              (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ)))
              (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ))) : ℕ) : ℂ)) -
          (((endB m' N q u - endA m' N q u + 1 + 2 * s * ((r : ℤ) - 1) : ℤ) : ℂ) / (q : ℂ))) := by
      dsimp [LHS_r]; push_cast; rw [sum_sub_distrib]
    rw [h1]
    have h2 : ∀ u ∈ U,
        (((1 / (r : ℂ) ^ 2) * ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
          ((congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
            (endA m' N q u - s * ((j₁ : ℤ) + (j₂ : ℤ)))
            (endB m' N q u + s * ((j₁ : ℤ) + (j₂ : ℤ))) : ℕ) : ℂ)) -
        (((endB m' N q u - endA m' N q u + 1 + 2 * s * ((r : ℤ) - 1) : ℤ) : ℂ) / (q : ℂ))) =
        (1 / (q : ℂ)) * ∑ h ∈ Finset.Icc 1 (q - 1),
          eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
            ((eMod q ((h : ℤ) * (endB m' N q u + 1)) * (boxKer q r s h) ^ 2 -
              eMod q ((h : ℤ) * endA m' N q u) * (boxKer q r (-s) h) ^ 2) /
              (eMod q (h : ℤ) - 1)) := fun u hu => by
      rw [hbox_u u hu]; ring
    rw [sum_congr rfl h2, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun h _ => ?_
    simp_rw [mul_sum, sub_div, mul_sub]
    rw [sum_sub_distrib]
    congr 1 <;>
    · refine sum_congr rfl fun u _ => ?_
      ring
  -- Bound `|LHS_r| = ‖(LHS_r : ℂ)‖` via Abel summation on each endpoint `C(u)`!
  have habs_eq : |LHS_r| = ‖(LHS_r : ℂ)‖ := (Complex.norm_real LHS_r).symm
  change |LHS_r| ≤ oscErr m' N K q r
  rw [habs_eq, hcast_diff, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hvar_both := endpoint_variation_le (m' := m') (N := N) (q := q) (u₁ := u₁) (u₂ := u₂) hN hu₁
  -- Endpoint Abel bound for any `C : ℕ → ℤ` with variation `≤ 3 N` on `Icc u₁ (u₂ - 1)`:
  have hend_abel (h : ℕ) (hh : h ∈ Finset.Icc 1 (q - 1)) (C : ℕ → ℤ)
      (hC_var : ∑ u ∈ Finset.Icc u₁ (u₂ - 1), |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| ≤ 3 * (N : ℝ)) :
      ‖∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
          (eMod q ((h : ℤ) * C u) / (eMod q (h : ℤ) - 1))‖ ≤
        (((K : ℝ) / (q : ℝ)) * (Nat.gcd h q : ℝ) * (Nat.gcd m' q : ℝ) + weilErr q) *
          ((q : ℝ) / (2 * ((min h (q - h) : ℕ) : ℝ)) + 6 * (N : ℝ)) := by
    rw [mem_Icc] at hh
    let a_h (u : ℕ) : ℂ :=
      if Nat.Coprime u q then eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) else 0
    let b_h (u : ℕ) : ℂ := eMod q ((h : ℤ) * C u) / (eMod q (h : ℤ) - 1)
    have hU_eq : ∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
          (eMod q ((h : ℤ) * C u) / (eMod q (h : ℤ) - 1)) =
        ∑ u ∈ Finset.Icc u₁ u₂, a_h u * b_h u := by
      dsimp [U, a_h, b_h]
      simp_rw [ite_mul, zero_mul]
      rw [sum_filter]
    rw [hU_eq]
    have hmin_pos : (0 : ℝ) < ((min h (q - h) : ℕ) : ℝ) := by
      have : 0 < min h (q - h) := by omega
      exact_mod_cast this
    have hchord_ge := norm_eMod_sub_one_ge (q := q) (h := h) hh.1 (by omega)
    have hden_pos : 0 < ‖eMod q (h : ℤ) - 1‖ := lt_of_lt_of_le (by positivity) hchord_ge
    let M_h : ℝ := ((K : ℝ) / (q : ℝ)) * (Nat.gcd h q : ℝ) * (Nat.gcd m' q : ℝ) + weilErr q
    let B₀_h : ℝ := (q : ℝ) / (4 * ((min h (q - h) : ℕ) : ℝ))
    have hM_nn : 0 ≤ M_h := by
      dsimp [M_h, weilErr]
      have hlog : 0 ≤ 1 + Real.log (q : ℝ) := by
        linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ))]
      positivity
    have hS_bound : ∀ X ≤ u₂, ‖∑ u ∈ Finset.Icc 1 X, a_h u‖ ≤ M_h := by
      intro X hX
      have hinc : ∑ u ∈ Finset.Icc 1 X, a_h u =
          incompleteKloosterman q (-(h : ℤ) * (m' : ℤ)) X := by
        unfold incompleteKloosterman
        dsimp [a_h]; rw [sum_filter]
      rw [hinc]
      refine (norm_incompleteKloosterman_le q (-(h : ℤ) * (m' : ℤ)) X).trans ?_
      dsimp [M_h, weilErr]
      have hXK : (X : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hX.trans hu₂K)
      have habs_hm : (-(h : ℤ) * (m' : ℤ)).natAbs = h * m' := by
        have : -(h : ℤ) * (m' : ℤ) = -((h * m' : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_neg, Int.natAbs_natCast]
      rw [habs_hm]
      have hgcd_le : (Nat.gcd (h * m') q : ℝ) ≤ (Nat.gcd h q : ℝ) * (Nat.gcd m' q : ℝ) := by
        exact_mod_cast gcd_mul_le h m' (c := q) (by omega)
      have h1 : ((X : ℝ) / (q : ℝ)) * (Nat.gcd (h * m') q : ℝ) ≤
          ((K : ℝ) / (q : ℝ)) * ((Nat.gcd h q : ℝ) * (Nat.gcd m' q : ℝ)) :=
        mul_le_mul (div_le_div_of_nonneg_right hXK hq_r.le) hgcd_le (by positivity) (by positivity)
      linarith
    have hb_bound : ∀ u ∈ Finset.Icc u₁ u₂, ‖b_h u‖ ≤ B₀_h := by
      intro u _
      dsimp [b_h, B₀_h]
      rw [norm_div, norm_eMod]
      calc
        1 / ‖eMod q (h : ℤ) - 1‖ ≤ 1 / ((4 : ℝ) * ((min h (q - h) : ℕ) : ℝ) / (q : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hchord_ge
        _ = (q : ℝ) / (4 * ((min h (q - h) : ℕ) : ℝ)) := by field_simp [hq_r.ne', hmin_pos.ne']
    have hvar_bound : ∑ u ∈ Finset.Icc u₁ (u₂ - 1), ‖b_h (u + 1) - b_h u‖ ≤ 6 * (N : ℝ) := by
      have hstep (u : ℕ) : ‖b_h (u + 1) - b_h u‖ ≤
          2 * |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| := by
        dsimp [b_h]
        rw [← sub_div, norm_div]
        have hnum := norm_eMod_mul_sub_le (q := q) (h := h) (by omega) (C (u + 1)) (C u)
        calc
          ‖eMod q ((h : ℤ) * C (u + 1)) - eMod q ((h : ℤ) * C u)‖ / ‖eMod q (h : ℤ) - 1‖
              ≤ (2 * Real.pi * ((min h (q - h) : ℕ) : ℝ) *
                  |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| / (q : ℝ)) /
                ((4 : ℝ) * ((min h (q - h) : ℕ) : ℝ) / (q : ℝ)) :=
                div_le_div₀ (by positivity) hnum (by positivity) hchord_ge
          _ = (Real.pi / 2) * |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| := by
                field_simp [hq_r.ne', hmin_pos.ne']; ring
          _ ≤ 2 * |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| := by
                have hpi := Real.pi_le_four
                exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      calc
        ∑ u ∈ Finset.Icc u₁ (u₂ - 1), ‖b_h (u + 1) - b_h u‖
            ≤ ∑ u ∈ Finset.Icc u₁ (u₂ - 1),
                2 * |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| :=
              sum_le_sum fun u _ => hstep u
        _ = 2 * ∑ u ∈ Finset.Icc u₁ (u₂ - 1), |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| := by
              rw [← mul_sum]
        _ ≤ 2 * (3 * (N : ℝ)) := mul_le_mul_of_nonneg_left hC_var (by norm_num)
        _ = 6 * (N : ℝ) := by ring
    refine (abel_summation_norm_le hu₁ a_h b_h hM_nn (by dsimp [B₀_h]; positivity)
      (by positivity) hS_bound hb_bound hvar_bound).trans_eq ?_
    dsimp [M_h, B₀_h]; ring
  -- Step 4: Sum `hend_abel` over both endpoints and over `h ∈ Finset.Icc 1 (q - 1)`!
  have hsum_end (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (C : ℕ → ℤ)
      (hC_var : ∑ u ∈ Finset.Icc u₁ (u₂ - 1), |((C (u + 1) : ℤ) : ℝ) - ((C u : ℤ) : ℝ)| ≤ 3 * (N : ℝ)) :
      (1 / (q : ℝ)) * ∑ h ∈ Finset.Icc 1 (q - 1),
          ‖boxKer q r σ h‖ ^ 2 *
            ‖∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
              (eMod q ((h : ℤ) * C u) / (eMod q (h : ℤ) - 1))‖ ≤
        (1 / 2 : ℝ) * oscErr m' N K q r := by
    have hlog_q : 0 ≤ 1 + Real.log (q : ℝ) := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ))]
    have hweil_nn : 0 ≤ weilErr q := by dsimp [weilErr]; positivity
    -- Pointwise bound on the `h`-th summand multiplied by `1 / q`:
    have hterm_le (h : ℕ) (hh : h ∈ Finset.Icc 1 (q - 1)) :
        (1 / (q : ℝ)) * (‖boxKer q r σ h‖ ^ 2 *
            ‖∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
              (eMod q ((h : ℤ) * C u) / (eMod q (h : ℤ) - 1))‖) ≤
        ((K : ℝ) * (Nat.gcd m' q : ℝ) / (2 * (q : ℝ))) *
            ((Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ)) +
          (3 * (N : ℝ) * (K : ℝ) * (Nat.gcd m' q : ℝ) / ((q : ℝ) * (r : ℝ))) *
            ((Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ)) +
          (weilErr q / 2) * (1 / ((min h (q - h) : ℕ) : ℝ)) +
          (6 * (N : ℝ) * weilErr q / (q : ℝ)) * ‖boxKer q r σ h‖ ^ 2 := by
      have hhI := mem_Icc.mp hh
      have hab := hend_abel h hh C hC_var
      have hk1 : ‖boxKer q r σ h‖ ^ 2 ≤ 1 := by
        have := norm_boxKer_le_one (q := q) hr1 σ h
        nlinarith [norm_nonneg (boxKer q r σ h)]
      have hk_ch : ‖boxKer q r σ h‖ ^ 2 ≤
          (q : ℝ) / (2 * (r : ℝ) * ((min h (q - h) : ℕ) : ℝ)) := by
        have hh_lt : h < q := by omega
        have h1 := norm_boxKer_le_one (q := q) hr1 σ h
        have h2 := norm_boxKer_le_chord (q := q) hr1 hhI.1 hh_lt hσ
        rw [sq]
        calc ‖boxKer q r σ h‖ * ‖boxKer q r σ h‖
            ≤ 1 * ((q : ℝ) / (2 * (r : ℝ) * ((min h (q - h) : ℕ) : ℝ))) :=
              mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = (q : ℝ) / (2 * (r : ℝ) * ((min h (q - h) : ℕ) : ℝ)) := one_mul _
      have hexp :
          (1 / (q : ℝ)) * (‖boxKer q r σ h‖ ^ 2 *
              ((((K : ℝ) / (q : ℝ)) * (Nat.gcd h q : ℝ) * (Nat.gcd m' q : ℝ) + weilErr q) *
                ((q : ℝ) / (2 * ((min h (q - h) : ℕ) : ℝ)) + 6 * (N : ℝ)))) =
          ((K : ℝ) * (Nat.gcd m' q : ℝ) / (2 * (q : ℝ))) *
              ((Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ)) * ‖boxKer q r σ h‖ ^ 2 +
            (6 * (N : ℝ) * (K : ℝ) * (Nat.gcd m' q : ℝ) / (q : ℝ) ^ 2) *
              (Nat.gcd h q : ℝ) * ‖boxKer q r σ h‖ ^ 2 +
            (weilErr q / 2) * (1 / ((min h (q - h) : ℕ) : ℝ)) * ‖boxKer q r σ h‖ ^ 2 +
            (6 * (N : ℝ) * weilErr q / (q : ℝ)) * ‖boxKer q r σ h‖ ^ 2 := by
        field_simp [hq_r.ne']; ring
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hab (sq_nonneg _)) (by positivity)).trans ?_
      rw [hexp]
      have t1 : ((K : ℝ) * (Nat.gcd m' q : ℝ) / (2 * (q : ℝ))) *
            ((Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ)) * ‖boxKer q r σ h‖ ^ 2 ≤
          ((K : ℝ) * (Nat.gcd m' q : ℝ) / (2 * (q : ℝ))) *
            ((Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ)) :=
        mul_le_of_le_one_right (by positivity) hk1
      have t2 : (6 * (N : ℝ) * (K : ℝ) * (Nat.gcd m' q : ℝ) / (q : ℝ) ^ 2) *
            (Nat.gcd h q : ℝ) * ‖boxKer q r σ h‖ ^ 2 ≤
          (3 * (N : ℝ) * (K : ℝ) * (Nat.gcd m' q : ℝ) / ((q : ℝ) * (r : ℝ))) *
            ((Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ)) := by
        calc
          (6 * (N : ℝ) * (K : ℝ) * (Nat.gcd m' q : ℝ) / (q : ℝ) ^ 2) *
              (Nat.gcd h q : ℝ) * ‖boxKer q r σ h‖ ^ 2
              ≤ (6 * (N : ℝ) * (K : ℝ) * (Nat.gcd m' q : ℝ) / (q : ℝ) ^ 2) *
                  (Nat.gcd h q : ℝ) *
                  ((q : ℝ) / (2 * (r : ℝ) * ((min h (q - h) : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hk_ch (by positivity)
          _ = (3 * (N : ℝ) * (K : ℝ) * (Nat.gcd m' q : ℝ) / ((q : ℝ) * (r : ℝ))) *
                ((Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ)) := by
                field_simp [hq_r.ne', hr_r.ne']; ring
      have t3 : (weilErr q / 2) * (1 / ((min h (q - h) : ℕ) : ℝ)) * ‖boxKer q r σ h‖ ^ 2 ≤
          (weilErr q / 2) * (1 / ((min h (q - h) : ℕ) : ℝ)) :=
        mul_le_of_le_one_right (by positivity) hk1
      linarith
    rw [mul_sum]
    refine (sum_le_sum hterm_le).trans ?_
    simp_rw [sum_add_distrib, ← mul_sum]
    have hs1 := sum_gcd_div_min_le hq
    have hs2 := sum_inv_min_le hq
    have hs3 := sum_norm_boxKer_sq_le hq hr1 hrq hσ
    have b1 : ((K : ℝ) * (Nat.gcd m' q : ℝ) / (2 * (q : ℝ))) *
          (∑ x ∈ Finset.Icc 1 (q - 1), (Nat.gcd x q : ℝ) / ((min x (q - x) : ℕ) : ℝ)) ≤
        (K : ℝ) * ((Nat.gcd m' q : ℝ) / (q : ℝ)) *
          (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left hs1 (by positivity)).trans_eq (by ring)
    have b2 : (3 * (N : ℝ) * (K : ℝ) * (Nat.gcd m' q : ℝ) / ((q : ℝ) * (r : ℝ))) *
          (∑ x ∈ Finset.Icc 1 (q - 1), (Nat.gcd x q : ℝ) / ((min x (q - x) : ℕ) : ℝ)) ≤
        6 * (N : ℝ) * (K : ℝ) * ((Nat.gcd m' q : ℝ) / ((q : ℝ) * (r : ℝ))) *
          (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left hs1 (by positivity)).trans_eq (by ring)
    have b3 : (weilErr q / 2) *
          (∑ x ∈ Finset.Icc 1 (q - 1), 1 / ((min x (q - x) : ℕ) : ℝ)) ≤
        (1 + Real.log (q : ℝ)) * weilErr q := by
      refine (mul_le_mul_of_nonneg_left hs2 (by positivity)).trans_eq (by ring)
    have b4 : (6 * (N : ℝ) * weilErr q / (q : ℝ)) *
          (∑ x ∈ Finset.Icc 1 (q - 1), ‖boxKer q r σ x‖ ^ 2) ≤
        (6 * (N : ℝ) / (r : ℝ)) * weilErr q := by
      refine (mul_le_mul_of_nonneg_left hs3 (by positivity)).trans_eq ?_
      field_simp [hq_r.ne', hr_r.ne']
    have hosc_half : (1 / 2 : ℝ) * oscErr m' N K q r =
        ((K : ℝ) * ((Nat.gcd m' q : ℝ) / (q : ℝ)) *
            (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) +
          6 * (N : ℝ) * (K : ℝ) * ((Nat.gcd m' q : ℝ) / ((q : ℝ) * (r : ℝ))) *
            (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) +
          (1 + Real.log (q : ℝ)) * weilErr q +
          (6 * (N : ℝ) / (r : ℝ)) * weilErr q := by
      unfold oscErr; ring
    rw [hosc_half]
    exact add_le_add (add_le_add (add_le_add b1 b2) b3) b4
  -- Combine `endB + 1` (`σ = s`) and `endA` (`σ = -s`)!
  calc
    (1 / (q : ℝ)) * ‖∑ h ∈ Finset.Icc 1 (q - 1),
        (((boxKer q r s h) ^ 2) *
          (∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
            (eMod q ((h : ℤ) * (endB m' N q u + 1)) / (eMod q (h : ℤ) - 1))) -
        ((boxKer q r (-s) h) ^ 2) *
          (∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
            (eMod q ((h : ℤ) * endA m' N q u) / (eMod q (h : ℤ) - 1))))‖
        ≤ (1 / (q : ℝ)) * ∑ h ∈ Finset.Icc 1 (q - 1),
            (‖(boxKer q r s h) ^ 2 *
                (∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
                  (eMod q ((h : ℤ) * (endB m' N q u + 1)) / (eMod q (h : ℤ) - 1)))‖ +
             ‖(boxKer q r (-s) h) ^ 2 *
                (∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
                  (eMod q ((h : ℤ) * endA m' N q u) / (eMod q (h : ℤ) - 1)))‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
          exact sum_le_sum fun h _ => norm_sub_le _ _
    _ = (1 / (q : ℝ)) * ∑ h ∈ Finset.Icc 1 (q - 1),
          ‖boxKer q r s h‖ ^ 2 *
            ‖∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
              (eMod q ((h : ℤ) * (endB m' N q u + 1)) / (eMod q (h : ℤ) - 1))‖ +
        (1 / (q : ℝ)) * ∑ h ∈ Finset.Icc 1 (q - 1),
          ‖boxKer q r (-s) h‖ ^ 2 *
            ‖∑ u ∈ U, eZMod (((-(h : ℤ) * (m' : ℤ) : ℤ) : ZMod q) * ((u : ZMod q))⁻¹) *
              (eMod q ((h : ℤ) * endA m' N q u) / (eMod q (h : ℤ) - 1))‖ := by
          simp_rw [norm_mul, norm_pow, sum_add_distrib, mul_add]
    _ ≤ (1 / 2 : ℝ) * oscErr m' N K q r + (1 / 2 : ℝ) * oscErr m' N K q r :=
          add_le_add (hsum_end s hs (fun u => endB m' N q u + 1) hvar_both.1)
            (hsum_end (-s) hneg_s (fun u => endA m' N q u) hvar_both.2)
    _ = oscErr m' N K q r := by ring

/-- Convexity of the wide-fiber locus `U_good` inside `Finset.Icc 1 K`. -/
private lemma uGood_eq_Icc (m' N q K r : ℕ) :
    ∃ u₁ u₂ : ℕ, 1 ≤ u₁ ∧ u₂ ≤ K ∧
      (Finset.Icc 1 K).filter (fun u => 4 * (r : ℝ) + 2 ≤ realR m' N q u - realL m' N q u) =
        Finset.Icc u₁ u₂ := by
  let C : ℝ := 4 * (r : ℝ) + 2
  let P (u : ℕ) : Prop := C ≤ realR m' N q u - realL m' N q u
  let Ug := (Finset.Icc 1 K).filter P
  -- Linearization of `P u` for `1 ≤ u`:
  have hlin_iff (u : ℕ) (hu : 1 ≤ u) :
      P u ↔
        (C - 2 * (N : ℝ)) * (u : ℝ) ≤ 0 ∧
        (C - (N : ℝ)) * (u : ℝ) ≤ (N : ℝ) * (q : ℝ) - (m' : ℝ) ∧
        (C - (N : ℝ)) * (u : ℝ) ≤ (m' : ℝ) + (N : ℝ) * (q : ℝ) ∧
        C * (u : ℝ) ≤ 2 * (N : ℝ) * (q : ℝ) := by
    have hu_r : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    dsimp [P, realR, realL]
    have hmin_max (a b c d : ℝ) :
        C ≤ min a b - max c d ↔ C ≤ a - c ∧ C ≤ a - d ∧ C ≤ b - c ∧ C ≤ b - d := by
      constructor
      · intro h
        have ha : min a b ≤ a := min_le_left a b
        have hb : min a b ≤ b := min_le_right a b
        have hc : c ≤ max c d := le_max_left c d
        have hd : d ≤ max c d := le_max_right c d
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩
        rcases min_cases a b with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
          rcases max_cases c d with ⟨hm2, _⟩ | ⟨hm2, _⟩ <;>
          { rw [hm1, hm2]; assumption }
    rw [hmin_max]
    have i1 : C ≤ (N : ℝ) - -(N : ℝ) ↔ (C - 2 * (N : ℝ)) * (u : ℝ) ≤ 0 := by
      constructor
      · intro h; nlinarith
      · intro h
        by_contra hnot; nlinarith
    have i2 : C ≤ (N : ℝ) - (((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ)) ↔
        (C - (N : ℝ)) * (u : ℝ) ≤ (N : ℝ) * (q : ℝ) - (m' : ℝ) := by
      rw [le_sub_comm, div_le_iff₀ hu_r]
      constructor <;> (intro h; linarith)
    have i3 : C ≤ (((m' : ℝ) + (N : ℝ) * (q : ℝ)) / (u : ℝ)) - -(N : ℝ) ↔
        (C - (N : ℝ)) * (u : ℝ) ≤ (m' : ℝ) + (N : ℝ) * (q : ℝ) := by
      rw [sub_neg_eq_add, ← sub_le_iff_le_add, le_div_iff₀ hu_r]
    have i4 : C ≤ (((m' : ℝ) + (N : ℝ) * (q : ℝ)) / (u : ℝ)) -
          (((m' : ℝ) - (N : ℝ) * (q : ℝ)) / (u : ℝ)) ↔
        C * (u : ℝ) ≤ 2 * (N : ℝ) * (q : ℝ) := by
      rw [← sub_div, le_div_iff₀ hu_r]
      constructor <;> (intro h; linarith)
    rw [i1, i2, i3, i4]
  have hconv_lin (α β x₁ x x₂ : ℝ) (h1 : x₁ ≤ x) (h2 : x ≤ x₂)
      (ha : α * x₁ ≤ β) (hb : α * x₂ ≤ β) : α * x ≤ β := by
    rcases le_or_gt 0 α with hα | hα <;> nlinarith
  have hconv : ∀ a ∈ Ug, ∀ b ∈ Ug, ∀ u : ℕ, a ≤ u → u ≤ b → u ∈ Ug := by
    intro a ha b hb u hau hub
    obtain ⟨haI, haP⟩ := mem_filter.mp ha
    obtain ⟨hbI, hbP⟩ := mem_filter.mp hb
    rw [mem_Icc] at haI hbI
    have hu1 : 1 ≤ u := haI.1.trans hau
    have huK : u ≤ K := hub.trans hbI.2
    obtain ⟨a1, a2, a3, a4⟩ := (hlin_iff a haI.1).mp haP
    obtain ⟨b1, b2, b3, b4⟩ := (hlin_iff b hbI.1).mp hbP
    have h1r : (a : ℝ) ≤ (u : ℝ) := by exact_mod_cast hau
    have h2r : (u : ℝ) ≤ (b : ℝ) := by exact_mod_cast hub
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hu1, huK⟩, (hlin_iff u hu1).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · exact hconv_lin _ _ _ _ _ h1r h2r a1 b1
    · exact hconv_lin _ _ _ _ _ h1r h2r a2 b2
    · exact hconv_lin _ _ _ _ _ h1r h2r a3 b3
    · exact hconv_lin _ _ _ _ _ h1r h2r a4 b4
  by_cases hne : Ug.Nonempty
  · refine ⟨Ug.min' hne, Ug.max' hne, ?_, ?_, ?_⟩
    · exact (mem_Icc.mp (mem_filter.mp (Finset.min'_mem Ug hne)).1).1
    · exact (mem_Icc.mp (mem_filter.mp (Finset.max'_mem Ug hne)).1).2
    · ext u
      rw [mem_Icc]
      constructor
      · intro hu; exact ⟨Finset.min'_le Ug u hu, Finset.le_max' Ug u hu⟩
      · rintro ⟨h1, h2⟩
        exact hconv _ (Finset.min'_mem Ug hne) _ (Finset.max'_mem Ug hne) u h1 h2
  · refine ⟨1, 0, le_rfl, Nat.zero_le K, ?_⟩
    change Ug = Finset.Icc 1 0
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.Icc_eq_empty (by omega)]

/-- Two-sided boxcar approximation at a fixed large modulus `q ≥ 2` and smoothing width `1 ≤ r ≤ q`. -/
private lemma regime_two_q_approx {m' N K q r : ℕ}
    (hm' : 1 ≤ m') (hN : 1 ≤ N) (hq : 2 ≤ q) (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    let U_all := (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q)
    |(∑ u ∈ U_all,
        (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ)) -
      (∑ u ∈ U_all, ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ))| ≤
      7 * (K : ℝ) * ((r : ℝ) / (q : ℝ)) + oscErr m' N K q r := by
  intro U_all
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hcard_U : (#U_all : ℝ) ≤ (K : ℝ) := by
    have : #U_all ≤ #(Finset.Icc 1 K) := card_filter_le _ _
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this
  rw [abs_le]
  constructor
  · -- Lower bound via `s = -1` on `U_good = Finset.Icc u₁ u₂`:
    obtain ⟨u₁, u₂, hu₁, hu₂K, hUg_eq⟩ := uGood_eq_Icc m' N q K r
    let Ug_raw := (Finset.Icc 1 K).filter (fun u => 4 * (r : ℝ) + 2 ≤ realR m' N q u - realL m' N q u)
    let U_g := (Finset.Icc u₁ u₂).filter (fun u => Nat.Coprime u q)
    have hnoncross_lo : ∀ u ∈ Finset.Icc u₁ u₂, ∀ j₁ ∈ Finset.range r, ∀ j₂ ∈ Finset.range r,
        endA m' N q u - (-1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ)) ≤
          endB m' N q u + (-1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ)) + 1 := by
      intro u hu j₁ hj₁ j₂ hj₂
      have hu_raw : u ∈ Ug_raw := by dsimp [Ug_raw]; rwa [hUg_eq]
      obtain ⟨huI, hwide⟩ := mem_filter.mp hu_raw
      have hu1 : 1 ≤ u := (mem_Icc.mp huI).1
      have hmax_ge : 4 * (r : ℝ) + 2 ≤ max 0 (realR m' N q u - realL m' N q u) :=
        hwide.trans (le_max_right 0 _)
      have habs := abs_end_len_sub_real_le (m' := m') (N := N) (q := q) hu1
      have hlen_r : 4 * (r : ℝ) + 1 ≤ ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) := by
        linarith [(abs_le.mp habs).1]
      have hlen_z : 4 * (r : ℤ) + 1 ≤ endB m' N q u - endA m' N q u + 1 := by
        exact_mod_cast hlen_r
      rw [mem_range] at hj₁ hj₂
      omega
    have hbox_lo := boxcar_congruence_sum_approx hm' hN hq hr1 hrq hu₁ hu₂K
      (s := -1) (Or.inr rfl) hnoncross_lo
    -- Monotonicity: `boxcar_lo ≤ ∑_{u ∈ U_g} congCount ≤ ∑_{u ∈ U_all} congCount`.
    have hmono_lo :
        (∑ u ∈ U_g, (1 / (r : ℝ) ^ 2) *
          ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
            (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
              (endA m' N q u - (-1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ)))
              (endB m' N q u + (-1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ))) : ℝ)) ≤
        ∑ u ∈ U_all,
          (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ) := by
      have hpt (u : ℕ) (_hu : u ∈ U_g) :
          (1 / (r : ℝ) ^ 2) *
            ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
              (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
                (endA m' N q u - (-1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ)))
                (endB m' N q u + (-1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ))) : ℝ) ≤
          (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ) := by
        have hsub_cc (j₁ j₂ : ℕ) :
            (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
              (endA m' N q u - (-1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ)))
              (endB m' N q u + (-1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ))) : ℝ) ≤
            (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ) := by
          exact_mod_cast card_le_card (fun d hd => by
            obtain ⟨hI, hm⟩ := mem_filter.mp hd
            rw [mem_Icc] at hI
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hm⟩)
        calc
          (1 / (r : ℝ) ^ 2) * ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r, _
              ≤ (1 / (r : ℝ) ^ 2) * ∑ _j₁ ∈ Finset.range r, ∑ _j₂ ∈ Finset.range r,
                  (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
                    (endA m' N q u) (endB m' N q u) : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (sum_le_sum fun j₁ _ => sum_le_sum fun j₂ _ => hsub_cc j₁ j₂) (by positivity)
          _ = (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ) := by
                rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
                field_simp [hr_r.ne']
      have hUg_sub : U_g ⊆ U_all := by
        intro u hu
        obtain ⟨huI, hcop⟩ := mem_filter.mp hu
        have hu_raw : u ∈ Ug_raw := by dsimp [Ug_raw]; rwa [hUg_eq]
        exact mem_filter.mpr ⟨(mem_filter.mp hu_raw).1, hcop⟩
      exact (sum_le_sum hpt).trans
        (sum_le_sum_of_subset_of_nonneg hUg_sub (fun _ _ _ => Nat.cast_nonneg _))
    -- Bound the zero-mode gap between `U_all` and `U_g`:
    have hzero_gap :
        (∑ u ∈ U_all, ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ)) -
          (∑ u ∈ U_g,
            ((endB m' N q u - endA m' N q u + 1 + 2 * (-1 : ℤ) * ((r : ℤ) - 1) : ℤ) : ℝ) / (q : ℝ)) ≤
        7 * (K : ℝ) * ((r : ℝ) / (q : ℝ)) := by
      -- Extend the `U_g` sum to `U_all` with `0` outside `U_g`:
      have hUg_iff (u : ℕ) (hu : u ∈ U_all) : u ∈ U_g ↔ u ∈ Ug_raw := by
        obtain ⟨_, hcop⟩ := mem_filter.mp hu
        dsimp [U_g, Ug_raw]
        rw [hUg_eq, mem_filter]
        exact ⟨fun h => h.1, fun h => ⟨h, hcop⟩⟩
      have hext :
          (∑ u ∈ U_g,
            ((endB m' N q u - endA m' N q u + 1 + 2 * (-1 : ℤ) * ((r : ℤ) - 1) : ℤ) : ℝ) / (q : ℝ)) =
          ∑ u ∈ U_all,
            if u ∈ Ug_raw then
              ((endB m' N q u - endA m' N q u + 1 + 2 * (-1 : ℤ) * ((r : ℤ) - 1) : ℤ) : ℝ) / (q : ℝ)
            else 0 := by
        rw [← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        have hsub_u : Finset.Icc u₁ u₂ ⊆ Finset.Icc 1 K := by
          rw [← hUg_eq]; exact filter_subset _ _
        ext u
        simp only [mem_filter, U_all, U_g, Ug_raw, hUg_eq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hsub_u h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
      rw [hext, ← sum_sub_distrib]
      have hpt_gap (u : ℕ) (hu : u ∈ U_all) :
          ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ) -
            (if u ∈ Ug_raw then
              ((endB m' N q u - endA m' N q u + 1 + 2 * (-1 : ℤ) * ((r : ℤ) - 1) : ℤ) : ℝ) / (q : ℝ)
            else 0) ≤
          7 * ((r : ℝ) / (q : ℝ)) := by
        by_cases hug : u ∈ Ug_raw
        · rw [ite_eq_left hug, ← sub_div]
          have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have hnum : ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) -
              ((endB m' N q u - endA m' N q u + 1 + 2 * (-1 : ℤ) * ((r : ℤ) - 1) : ℤ) : ℝ) ≤
              7 * (r : ℝ) := by
            push_cast; linarith
          exact (div_le_div_of_nonneg_right hnum hq_r.le).trans_eq (by ring)
        · rw [ite_eq_right hug, sub_zero]
          have huI : u ∈ Finset.Icc 1 K := (mem_filter.mp hu).1
          have hu1 : 1 ≤ u := (mem_Icc.mp huI).1
          have hnot_wide : realR m' N q u - realL m' N q u < 4 * (r : ℝ) + 2 := by
            by_contra hge
            exact hug (mem_filter.mpr ⟨huI, le_of_not_gt hge⟩)
          have hmax_le : max 0 (realR m' N q u - realL m' N q u) ≤ 4 * (r : ℝ) + 2 :=
            max_le (by positivity) hnot_wide.le
          have habs := abs_end_len_sub_real_le (m' := m') (N := N) (q := q) hu1
          have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have hlen_le : ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) ≤ 7 * (r : ℝ) := by
            linarith [(abs_le.mp habs).2]
          exact (div_le_div_of_nonneg_right hlen_le hq_r.le).trans_eq (by ring)
      calc
        ∑ u ∈ U_all, _ ≤ ∑ _u ∈ U_all, (7 * ((r : ℝ) / (q : ℝ))) := sum_le_sum hpt_gap
        _ = (#U_all : ℝ) * (7 * ((r : ℝ) / (q : ℝ))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (7 * ((r : ℝ) / (q : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard_U (by positivity)
        _ = 7 * (K : ℝ) * ((r : ℝ) / (q : ℝ)) := by ring
    linarith [(abs_le.mp hbox_lo).1, hmono_lo, hzero_gap]
  · -- Upper bound via `s = 1` on the full interval `Finset.Icc 1 K`:
    have hnoncross_hi : ∀ u ∈ Finset.Icc 1 K, ∀ j₁ ∈ Finset.range r, ∀ j₂ ∈ Finset.range r,
        endA m' N q u - (1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ)) ≤
          endB m' N q u + (1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ)) + 1 := by
      intro u hu _ _ _ _
      have := endA_le_endB_add_one (m' := m') (N := N) (q := q) (mem_Icc.mp hu).1
      omega
    have hbox_hi := boxcar_congruence_sum_approx hm' hN hq hr1 hrq (le_refl 1) (le_refl K)
      (s := 1) (Or.inl rfl) hnoncross_hi
    have hmono_hi :
        ∑ u ∈ U_all,
          (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ) ≤
        ∑ u ∈ U_all, (1 / (r : ℝ) ^ 2) *
          ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
            (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
              (endA m' N q u - (1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ)))
              (endB m' N q u + (1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ))) : ℝ) := by
      refine sum_le_sum fun u _ => ?_
      have hsup_cc (j₁ j₂ : ℕ) :
          (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ) ≤
          (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
            (endA m' N q u - (1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ)))
            (endB m' N q u + (1 : ℤ) * ((j₁ : ℤ) + (j₂ : ℤ))) : ℝ) := by
        exact_mod_cast card_le_card (fun d hd => by
          obtain ⟨hI, hm⟩ := mem_filter.mp hd
          rw [mem_Icc] at hI
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hm⟩)
      calc
        (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ)
            = (1 / (r : ℝ) ^ 2) * ∑ _j₁ ∈ Finset.range r, ∑ _j₂ ∈ Finset.range r,
                (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹)
                  (endA m' N q u) (endB m' N q u) : ℝ) := by
              rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
              field_simp [hr_r.ne']
        _ ≤ (1 / (r : ℝ) ^ 2) * ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r, _ :=
              mul_le_mul_of_nonneg_left
                (sum_le_sum fun j₁ _ => sum_le_sum fun j₂ _ => hsup_cc j₁ j₂) (by positivity)
    have hzero_hi :
        (∑ u ∈ U_all,
          ((endB m' N q u - endA m' N q u + 1 + 2 * (1 : ℤ) * ((r : ℤ) - 1) : ℤ) : ℝ) / (q : ℝ)) -
        (∑ u ∈ U_all, ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ)) ≤
        7 * (K : ℝ) * ((r : ℝ) / (q : ℝ)) := by
      rw [← sum_sub_distrib]
      have hpt_hi (u : ℕ) (_hu : u ∈ U_all) :
          ((endB m' N q u - endA m' N q u + 1 + 2 * (1 : ℤ) * ((r : ℤ) - 1) : ℤ) : ℝ) / (q : ℝ) -
            ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ) ≤
          7 * ((r : ℝ) / (q : ℝ)) := by
        rw [← sub_div]
        have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hnum : ((endB m' N q u - endA m' N q u + 1 + 2 * (1 : ℤ) * ((r : ℤ) - 1) : ℤ) : ℝ) -
            ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) ≤ 7 * (r : ℝ) := by
          push_cast; linarith
        exact (div_le_div_of_nonneg_right hnum hq_r.le).trans_eq (by ring)
      calc
        ∑ u ∈ U_all, _ ≤ ∑ _u ∈ U_all, (7 * ((r : ℝ) / (q : ℝ))) := sum_le_sum hpt_hi
        _ = (#U_all : ℝ) * (7 * ((r : ℝ) / (q : ℝ))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (7 * ((r : ℝ) / (q : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard_U (by positivity)
        _ = 7 * (K : ℝ) * ((r : ℝ) / (q : ℝ)) := by ring
    linarith [(abs_le.mp hbox_hi).2, hmono_hi, hzero_hi]

/-- Summed Regime-2 error bound over `Q + 1 ≤ q ≤ K` for a single divisor fiber (`1 ≤ m' ≤ 2 * N²`). -/
private lemma regime_two_sum_le {m' N K Q H : ℕ} {D₀ L₀ : ℝ}
    (_hD₀_pos : 0 < D₀) (_hL₀_pos : 0 < L₀)
    (hm'1 : 1 ≤ m') (hN : 1 ≤ N) (hm'_le : m' ≤ 2 * N ^ 2)
    (hK1 : 1 ≤ K) (hKN : K ≤ N)
    (hQ1 : 1 ≤ Q) (hQ_gt : (N : ℝ) ^ (15 / 16 : ℝ) < ((Q + 1 : ℕ) : ℝ))
    (hH1 : 1 ≤ H) (hH_ge : (N : ℝ) ^ (1 / 16 : ℝ) ≤ (H : ℝ))
    (hH_le : (H : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 16 : ℝ))
    (hdiv_bound : ∀ {n : ℕ}, 1 ≤ n → n ≤ 2 * N ^ 2 →
      (n.divisors.card : ℝ) ≤ D₀ * (N : ℝ) ^ (1 / 128 : ℝ))
    (hlog_bound : ∀ {n : ℕ}, 1 ≤ n → n ≤ N →
      1 + Real.log (n : ℝ) ≤ L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) :
    |∑ q ∈ Finset.Icc (Q + 1) K,
        ((∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
            (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ)) -
          (∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
            ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ)))| ≤
      ((7 * L₀ + 7) + 2 * D₀ ^ 2 * L₀ ^ 2 + 48 * D₀ ^ 2 * L₀ ^ 2 +
        2 * D₀ ^ 3 * L₀ ^ 2 + 48 * D₀ ^ 3 * L₀) * (N : ℝ) ^ (124 / 64 : ℝ) := by
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hK_r : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
  have hrpow_mono {a b : ℝ} (hab : a ≤ b) : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hN1_r hab
  let F_diff (q : ℕ) : ℝ :=
    (∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
      (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ)) -
    (∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
      ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ))
  change |∑ q ∈ Finset.Icc (Q + 1) K, F_diff q| ≤
    ((7 * L₀ + 7) + 2 * D₀ ^ 2 * L₀ ^ 2 + 48 * D₀ ^ 2 * L₀ ^ 2 +
      2 * D₀ ^ 3 * L₀ ^ 2 + 48 * D₀ ^ 3 * L₀) * (N : ℝ) ^ (124 / 64 : ℝ)
  · · let rOf (q : ℕ) : ℕ := max 1 (q / H)
      have hq2_pt (q : ℕ) (hq : q ∈ Finset.Icc (Q + 1) K) :
          |F_diff q| ≤ 7 * (K : ℝ) * ((rOf q : ℝ) / (q : ℝ)) + oscErr m' N K q (rOf q) := by
        rw [mem_Icc] at hq
        have hq2 : 2 ≤ q := by omega
        have hr1 : 1 ≤ rOf q := le_max_left 1 _
        have hrq : rOf q ≤ q := max_le (by omega) (Nat.div_le_self q H)
        exact regime_two_q_approx hm'1 hN hq2 hr1 hrq
      -- Helper inequalities on `rOf q` and `q` for `q ∈ Icc (Q + 1) K`:
      have hr_div_q (q : ℕ) (hq : q ∈ Finset.Icc (Q + 1) K) :
          (rOf q : ℝ) / (q : ℝ) ≤ 1 / (q : ℝ) + 1 / (H : ℝ) := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hq).1; omega : 0 < q)
        have hH_r : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
        have hmax_le : (rOf q : ℝ) ≤ 1 + (q : ℝ) / (H : ℝ) := by
          dsimp [rOf]; push_cast
          have hdiv_nn : 0 ≤ (q : ℝ) / (H : ℝ) := div_nonneg (Nat.cast_nonneg q) hH_r.le
          refine max_le (by linarith) ?_
          have hdiv_le : ((q / H : ℕ) : ℝ) ≤ (q : ℝ) / (H : ℝ) := by
            rw [le_div_iff₀ hH_r]; exact_mod_cast Nat.div_mul_le_self q H
          linarith
        calc
          (rOf q : ℝ) / (q : ℝ) ≤ (1 + (q : ℝ) / (H : ℝ)) / (q : ℝ) :=
            div_le_div_of_nonneg_right hmax_le hq_pos.le
          _ = 1 / (q : ℝ) + 1 / (H : ℝ) := by field_simp [hq_pos.ne', hH_r.ne']
      have hinv_r (q : ℕ) (hq : q ∈ Finset.Icc (Q + 1) K) :
          1 / (rOf q : ℝ) ≤ 2 * (H : ℝ) / (q : ℝ) := by
        have hq1 : 1 ≤ q := by have := (mem_Icc.mp hq).1; omega
        have hq_le_2Hr : q ≤ 2 * H * rOf q := by
          dsimp [rOf]
          by_cases hlt : q < H
          · have : q / H = 0 := Nat.div_eq_of_lt hlt
            rw [this, max_eq_left (Nat.zero_le 1)]; omega
          · have hge : H ≤ q := le_of_not_gt hlt
            have hqH1 : 1 ≤ q / H := Nat.div_pos hge hH1
            rw [max_eq_right hqH1]
            have hdiv := Nat.lt_div_mul_add (a := q) (b := H) hH1
            nlinarith
        have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hr_r : (0 : ℝ) < (rOf q : ℝ) := by exact_mod_cast (le_max_left 1 (q / H))
        rw [div_le_div_iff₀ hr_r hq_r]
        have : (q : ℝ) ≤ 2 * (H : ℝ) * (rOf q : ℝ) := by exact_mod_cast hq_le_2Hr
        linarith
      have hcard_R2 : (#(Finset.Icc (Q + 1) K) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.card_Icc]
        have : K + 1 - (Q + 1) ≤ N := by omega
        exact_mod_cast this
      have hsub_R2 : Finset.Icc (Q + 1) K ⊆ Finset.Icc 1 K :=
        fun q hq => mem_Icc.mpr ⟨by have := (mem_Icc.mp hq).1; omega, (mem_Icc.mp hq).2⟩
      -- Bound each of the 5 summed pieces over `q ∈ Finset.Icc (Q + 1) K`:
      have hP2a : ∑ q ∈ Finset.Icc (Q + 1) K, 7 * (K : ℝ) * ((rOf q : ℝ) / (q : ℝ)) ≤
          (7 * L₀ + 7) * (N : ℝ) ^ (124 / 64 : ℝ) := by
        calc
          ∑ q ∈ Finset.Icc (Q + 1) K, 7 * (K : ℝ) * ((rOf q : ℝ) / (q : ℝ))
              ≤ ∑ q ∈ Finset.Icc (Q + 1) K, 7 * (N : ℝ) * (1 / (q : ℝ) + 1 / (H : ℝ)) := by
                refine sum_le_sum fun q hq => ?_
                exact mul_le_mul (by linarith) (hr_div_q q hq) (by positivity) (by positivity)
          _ = 7 * (N : ℝ) * ((∑ q ∈ Finset.Icc (Q + 1) K, (q : ℝ)⁻¹) +
                (#(Finset.Icc (Q + 1) K) : ℝ) * (1 / (H : ℝ))) := by
                simp_rw [← mul_sum, sum_add_distrib, one_div, sum_const, nsmul_eq_mul]
          _ ≤ 7 * (N : ℝ) * ((1 + Real.log (N : ℝ)) + (N : ℝ) / (N : ℝ) ^ (1 / 16 : ℝ)) := by
                have h1 : ∑ q ∈ Finset.Icc (Q + 1) K, (q : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) :=
                  (sum_le_sum_of_subset_of_nonneg hsub_R2 (fun _ _ _ => by positivity)).trans
                    ((TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log K hK1).trans
                      (by linarith [Real.log_le_log (by exact_mod_cast hK1) hK_r]))
                have h2 : (#(Finset.Icc (Q + 1) K) : ℝ) * (1 / (H : ℝ)) ≤
                    (N : ℝ) / (N : ℝ) ^ (1 / 16 : ℝ) := by
                  rw [mul_one_div]
                  exact div_le_div₀ hN_pos.le hcard_R2 (by positivity) hH_ge
                nlinarith
          _ ≤ 7 * L₀ * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 128 : ℝ)) +
                7 * ((N : ℝ) ^ (2 : ℝ) / (N : ℝ) ^ (1 / 16 : ℝ)) := by
                have hl := hlog_bound hN le_rfl
                have hN_r1 : (N : ℝ) ^ (1 : ℝ) = (N : ℝ) := Real.rpow_one _
                have hN_r2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) * (N : ℝ) := by
                  rw [Real.rpow_ofNat]; ring
                rw [hN_r1, hN_r2, mul_div_assoc]
                nlinarith
          _ ≤ (7 * L₀ + 7) * (N : ℝ) ^ (124 / 64 : ℝ) := by
                rw [← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
                have e1 : (N : ℝ) ^ ((1 : ℝ) + 1 / 128) ≤ (N : ℝ) ^ (124 / 64 : ℝ) :=
                  hrpow_mono (by norm_num)
                have e2 : (N : ℝ) ^ ((2 : ℝ) - 1 / 16) ≤ (N : ℝ) ^ (124 / 64 : ℝ) :=
                  hrpow_mono (by norm_num)
                nlinarith
      have hgcd_K_sum : ∑ q ∈ Finset.Icc (Q + 1) K, (Nat.gcd m' q : ℝ) / (q : ℝ) ≤
          D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ) := by
        calc
          ∑ q ∈ Finset.Icc (Q + 1) K, (Nat.gcd m' q : ℝ) / (q : ℝ)
              ≤ ∑ q ∈ Finset.Icc 1 K, (Nat.gcd m' q : ℝ) / (q : ℝ) :=
                sum_le_sum_of_subset_of_nonneg hsub_R2 (fun _ _ _ => by positivity)
          _ ≤ (m'.divisors.card : ℝ) * (1 + Real.log (K : ℝ)) := sum_gcd_div_le hm'1 hK1
          _ ≤ (D₀ * (N : ℝ) ^ (1 / 128 : ℝ)) * (L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) :=
                mul_le_mul (hdiv_bound hm'1 hm'_le) (hlog_bound hK1 hKN)
                  (by linarith [Real.log_nonneg (by exact_mod_cast hK1 : (1 : ℝ) ≤ (K : ℝ))])
                  (by positivity)
          _ = D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ) := by
                rw [mul_mul_mul_comm, ← Real.rpow_add hN_pos]; norm_num
      have hP2b : ∑ q ∈ Finset.Icc (Q + 1) K,
            2 * (K : ℝ) * ((Nat.gcd m' q : ℝ) / (q : ℝ)) *
              (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) ≤
          2 * D₀ ^ 2 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) := by
        have hpt (q : ℕ) (hq : q ∈ Finset.Icc (Q + 1) K) :
            2 * (K : ℝ) * ((Nat.gcd m' q : ℝ) / (q : ℝ)) *
              (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) ≤
            (2 * D₀ * L₀ * (N : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ)) *
              ((Nat.gcd m' q : ℝ) / (q : ℝ)) := by
          have hq1 : 1 ≤ q := by have := (mem_Icc.mp hq).1; omega
          have hqN : q ≤ N := (mem_Icc.mp hq).2.trans hKN
          have hd := hdiv_bound hq1 (hqN.trans (by nlinarith))
          have hl := hlog_bound hq1 hqN
          have hprod : (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) ≤
              D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ) := by
            calc (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))
                ≤ (D₀ * (N : ℝ) ^ (1 / 128 : ℝ)) * (L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) :=
                  mul_le_mul hd hl (by linarith [Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))]) (by positivity)
              _ = D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ) := by
                  rw [mul_mul_mul_comm, ← Real.rpow_add hN_pos]; norm_num
          calc
            2 * (K : ℝ) * ((Nat.gcd m' q : ℝ) / (q : ℝ)) *
                (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))
                = (2 * (K : ℝ) * ((q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)))) *
                    ((Nat.gcd m' q : ℝ) / (q : ℝ)) := by ring
            _ ≤ (2 * (N : ℝ) * (D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ))) *
                  ((Nat.gcd m' q : ℝ) / (q : ℝ)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact mul_le_mul (by linarith) hprod (by positivity) (by positivity)
            _ = (2 * D₀ * L₀ * (N : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ)) *
                  ((Nat.gcd m' q : ℝ) / (q : ℝ)) := by ring
        calc
          ∑ q ∈ Finset.Icc (Q + 1) K, _
              ≤ (2 * D₀ * L₀ * (N : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ)) *
                  ∑ q ∈ Finset.Icc (Q + 1) K, (Nat.gcd m' q : ℝ) / (q : ℝ) := by
                rw [mul_sum]; exact sum_le_sum hpt
          _ ≤ (2 * D₀ * L₀ * (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ)) *
                (D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ)) := by
                rw [Real.rpow_one]
                exact mul_le_mul_of_nonneg_left hgcd_K_sum (by positivity)
          _ = 2 * D₀ ^ 2 * L₀ ^ 2 * (N : ℝ) ^ (66 / 64 : ℝ) := by
                have hex : (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ) =
                    (N : ℝ) ^ (66 / 64 : ℝ) := by
                  rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
                calc (2 * D₀ * L₀ * (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ)) *
                      (D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ))
                    = 2 * D₀ ^ 2 * L₀ ^ 2 *
                        ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ)) := by ring
                  _ = 2 * D₀ ^ 2 * L₀ ^ 2 * (N : ℝ) ^ (66 / 64 : ℝ) := by rw [hex]
          _ ≤ 2 * D₀ ^ 2 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) :=
                mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num)) (by positivity)
      have hP2c : ∑ q ∈ Finset.Icc (Q + 1) K,
            12 * (N : ℝ) * (K : ℝ) * ((Nat.gcd m' q : ℝ) / ((q : ℝ) * (rOf q : ℝ))) *
              (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) ≤
          48 * D₀ ^ 2 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) := by
        have hpt (q : ℕ) (hq : q ∈ Finset.Icc (Q + 1) K) :
            12 * (N : ℝ) * (K : ℝ) * ((Nat.gcd m' q : ℝ) / ((q : ℝ) * (rOf q : ℝ))) *
              (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) ≤
            (48 * D₀ * L₀ * (N : ℝ) ^ (73 / 64 : ℝ)) * ((Nat.gcd m' q : ℝ) / (q : ℝ)) := by
          have hq1 : 1 ≤ q := by have := (mem_Icc.mp hq).1; omega
          have hqN : q ≤ N := (mem_Icc.mp hq).2.trans hKN
          have hq_gt : (N : ℝ) ^ (15 / 16 : ℝ) < (q : ℝ) :=
            lt_of_lt_of_le hQ_gt (by exact_mod_cast (mem_Icc.mp hq).1)
          have h1r : 1 / (rOf q : ℝ) ≤ 4 * (N : ℝ) ^ (-7 / 8 : ℝ) := by
            calc 1 / (rOf q : ℝ) ≤ 2 * (H : ℝ) / (q : ℝ) := hinv_r q hq
              _ ≤ 2 * (2 * (N : ℝ) ^ (1 / 16 : ℝ)) / (N : ℝ) ^ (15 / 16 : ℝ) :=
                  div_le_div₀ (by positivity) (by linarith) (by positivity) hq_gt.le
              _ = 4 * ((N : ℝ) ^ (1 / 16 : ℝ) / (N : ℝ) ^ (15 / 16 : ℝ)) := by ring
              _ = 4 * (N : ℝ) ^ (-7 / 8 : ℝ) := by
                  rw [← Real.rpow_sub hN_pos]; norm_num
          have hprod : (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) ≤
              D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ) := by
            calc (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))
                ≤ (D₀ * (N : ℝ) ^ (1 / 128 : ℝ)) * (L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) :=
                  mul_le_mul (hdiv_bound hq1 (hqN.trans (by nlinarith))) (hlog_bound hq1 hqN)
                    (by linarith [Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))]) (by positivity)
              _ = D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ) := by
                  rw [mul_mul_mul_comm, ← Real.rpow_add hN_pos]; norm_num
          have hrw : 12 * (N : ℝ) * (K : ℝ) * ((Nat.gcd m' q : ℝ) / ((q : ℝ) * (rOf q : ℝ))) *
              (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) =
            (12 * (N : ℝ) * (K : ℝ) * (1 / (rOf q : ℝ)) *
              ((q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)))) *
              ((Nat.gcd m' q : ℝ) / (q : ℝ)) := by ring
          rw [hrw]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hNK : (N : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
            rw [Real.rpow_ofNat, sq]; exact mul_le_mul_of_nonneg_left hK_r hN_pos.le
          calc
            12 * (N : ℝ) * (K : ℝ) * (1 / (rOf q : ℝ)) *
                ((q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)))
                ≤ 12 * (N : ℝ) ^ (2 : ℝ) * (4 * (N : ℝ) ^ (-7 / 8 : ℝ)) *
                    (D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ)) := by
                  have m1 : 12 * ((N : ℝ) * (K : ℝ)) ≤ 12 * (N : ℝ) ^ (2 : ℝ) := by linarith
                  have m2 := mul_le_mul m1 h1r (by positivity) (by positivity)
                  rw [← mul_assoc] at m2
                  exact mul_le_mul m2 hprod (by positivity) (by positivity)
            _ = 48 * D₀ * L₀ *
                  ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-7 / 8 : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ)) := by ring
            _ = 48 * D₀ * L₀ * (N : ℝ) ^ (73 / 64 : ℝ) := by
                  rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
        calc
          ∑ q ∈ Finset.Icc (Q + 1) K, _
              ≤ (48 * D₀ * L₀ * (N : ℝ) ^ (73 / 64 : ℝ)) *
                  ∑ q ∈ Finset.Icc (Q + 1) K, (Nat.gcd m' q : ℝ) / (q : ℝ) := by
                rw [mul_sum]; exact sum_le_sum hpt
          _ ≤ (48 * D₀ * L₀ * (N : ℝ) ^ (73 / 64 : ℝ)) * (D₀ * L₀ * (N : ℝ) ^ (2 / 128 : ℝ)) :=
                mul_le_mul_of_nonneg_left hgcd_K_sum (by positivity)
          _ = 48 * D₀ ^ 2 * L₀ ^ 2 * ((N : ℝ) ^ (73 / 64 : ℝ) * (N : ℝ) ^ (2 / 128 : ℝ)) := by ring
          _ = 48 * D₀ ^ 2 * L₀ ^ 2 * (N : ℝ) ^ (74 / 64 : ℝ) := by
                rw [← Real.rpow_add hN_pos]; norm_num
          _ ≤ 48 * D₀ ^ 2 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) :=
                mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num)) (by positivity)
      -- Bound `weilErr q` for `q ∈ Icc (Q + 1) K`:
      have hweil_factor (q : ℕ) (hq : q ∈ Finset.Icc (Q + 1) K) :
          (4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) ≤
            D₀ ^ 3 * L₀ * (N : ℝ) ^ (4 / 128 : ℝ) := by
        have hq1 : 1 ≤ q := by have := (mem_Icc.mp hq).1; omega
        have hqN : q ≤ N := (mem_Icc.mp hq).2.trans hKN
        have h4 : (4 : ℝ) ^ (ω q) ≤ (q.divisors.card : ℝ) ^ 2 := by
          exact_mod_cast four_pow_omega_le_sq_divisors hq1
        have hd := hdiv_bound hq1 (hqN.trans (by nlinarith))
        have hl := hlog_bound hq1 hqN
        have hlog_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
          linarith [Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))]
        calc
          (4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))
              ≤ (q.divisors.card : ℝ) ^ 3 * (1 + Real.log (q : ℝ)) := by
                have hc3 : (4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) ^ 3 := by
                  rw [pow_succ (q.divisors.card : ℝ) 2]
                  exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
                exact mul_le_mul_of_nonneg_right hc3 hlog_nn
          _ ≤ (D₀ * (N : ℝ) ^ (1 / 128 : ℝ)) ^ 3 * (L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) hd 3) hl hlog_nn (by positivity)
          _ = D₀ ^ 3 * L₀ * (((N : ℝ) ^ (1 / 128 : ℝ)) ^ 3 * (N : ℝ) ^ (1 / 128 : ℝ)) := by ring
          _ = D₀ ^ 3 * L₀ * (N : ℝ) ^ (4 / 128 : ℝ) := by
                rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 128 : ℝ)) 3,
                  ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
                norm_num
      have hP2d : ∑ q ∈ Finset.Icc (Q + 1) K, 2 * (1 + Real.log (q : ℝ)) * weilErr q ≤
          2 * D₀ ^ 3 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) := by
        have hpt (q : ℕ) (hq : q ∈ Finset.Icc (Q + 1) K) :
            2 * (1 + Real.log (q : ℝ)) * weilErr q ≤
              2 * D₀ ^ 3 * L₀ ^ 2 * (N : ℝ) ^ (101 / 128 : ℝ) := by
          have hq1 : 1 ≤ q := by have := (mem_Icc.mp hq).1; omega
          have hqN : q ≤ N := (mem_Icc.mp hq).2.trans hKN
          have hl := hlog_bound hq1 hqN
          have hwf := hweil_factor q hq
          have hq34 : (q : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) (by exact_mod_cast hqN) (by norm_num)
          unfold weilErr
          have hrw : 2 * (1 + Real.log (q : ℝ)) *
              ((4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) * (q : ℝ) ^ (3 / 4 : ℝ)) =
            2 * (1 + Real.log (q : ℝ)) *
              ((4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) *
              (q : ℝ) ^ (3 / 4 : ℝ) := by ring
          rw [hrw]
          have m1 : 2 * (1 + Real.log (q : ℝ)) ≤ 2 * (L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) := by linarith
          have m2 := mul_le_mul m1 hwf (by positivity) (by positivity)
          have m3 := mul_le_mul m2 hq34 (by positivity) (by positivity)
          refine m3.trans_eq ?_
          have hex : (N : ℝ) ^ (1 / 128 : ℝ) * (N : ℝ) ^ (4 / 128 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) =
              (N : ℝ) ^ (101 / 128 : ℝ) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
          calc 2 * (L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) * (D₀ ^ 3 * L₀ * (N : ℝ) ^ (4 / 128 : ℝ)) *
                (N : ℝ) ^ (3 / 4 : ℝ)
              = 2 * D₀ ^ 3 * L₀ ^ 2 *
                  ((N : ℝ) ^ (1 / 128 : ℝ) * (N : ℝ) ^ (4 / 128 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) := by ring
            _ = 2 * D₀ ^ 3 * L₀ ^ 2 * (N : ℝ) ^ (101 / 128 : ℝ) := by rw [hex]
        calc
          ∑ q ∈ Finset.Icc (Q + 1) K, _
              ≤ ∑ _q ∈ Finset.Icc (Q + 1) K, (2 * D₀ ^ 3 * L₀ ^ 2 * (N : ℝ) ^ (101 / 128 : ℝ)) :=
                sum_le_sum hpt
          _ = (#(Finset.Icc (Q + 1) K) : ℝ) * (2 * D₀ ^ 3 * L₀ ^ 2 * (N : ℝ) ^ (101 / 128 : ℝ)) := by
                rw [sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) ^ (1 : ℝ) * (2 * D₀ ^ 3 * L₀ ^ 2 * (N : ℝ) ^ (101 / 128 : ℝ)) := by
                rw [Real.rpow_one]
                exact mul_le_mul_of_nonneg_right hcard_R2 (by positivity)
          _ = 2 * D₀ ^ 3 * L₀ ^ 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (101 / 128 : ℝ)) := by ring
          _ = 2 * D₀ ^ 3 * L₀ ^ 2 * (N : ℝ) ^ (229 / 128 : ℝ) := by
                rw [← Real.rpow_add hN_pos]; norm_num
          _ ≤ 2 * D₀ ^ 3 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) :=
                mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num)) (by positivity)
      have hP2e : ∑ q ∈ Finset.Icc (Q + 1) K, (12 * (N : ℝ) / (rOf q : ℝ)) * weilErr q ≤
          48 * D₀ ^ 3 * L₀ * (N : ℝ) ^ (124 / 64 : ℝ) := by
        have hpt (q : ℕ) (hq : q ∈ Finset.Icc (Q + 1) K) :
            (12 * (N : ℝ) / (rOf q : ℝ)) * weilErr q ≤
              48 * D₀ ^ 3 * L₀ * (N : ℝ) ^ (55 / 64 : ℝ) := by
          have hq1 : 1 ≤ q := by have := (mem_Icc.mp hq).1; omega
          have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
          have hq_gt : (N : ℝ) ^ (15 / 16 : ℝ) < (q : ℝ) :=
            lt_of_lt_of_le hQ_gt (by exact_mod_cast (mem_Icc.mp hq).1)
          have hwf := hweil_factor q hq
          have hqr : (1 / (rOf q : ℝ)) * (q : ℝ) ^ (3 / 4 : ℝ) ≤
              4 * (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-15 / 64 : ℝ) := by
            calc
              (1 / (rOf q : ℝ)) * (q : ℝ) ^ (3 / 4 : ℝ)
                  ≤ (2 * (H : ℝ) / (q : ℝ)) * (q : ℝ) ^ (3 / 4 : ℝ) :=
                    mul_le_mul_of_nonneg_right (hinv_r q hq) (by positivity)
              _ ≤ (2 * (2 * (N : ℝ) ^ (1 / 16 : ℝ)) / (q : ℝ)) * (q : ℝ) ^ (3 / 4 : ℝ) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
              _ = 4 * (N : ℝ) ^ (1 / 16 : ℝ) * ((q : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) ^ (1 : ℝ)) := by
                    rw [Real.rpow_one]; ring
              _ = 4 * (N : ℝ) ^ (1 / 16 : ℝ) * ((q : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
                    rw [← Real.rpow_sub hq_pos]
                    have : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
                    rw [this, Real.rpow_neg hq_pos.le]
              _ ≤ 4 * (N : ℝ) ^ (1 / 16 : ℝ) * (((N : ℝ) ^ (15 / 16 : ℝ)) ^ (1 / 4 : ℝ))⁻¹ := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    exact inv_anti₀ (by positivity)
                      (Real.rpow_le_rpow (by positivity) hq_gt.le (by norm_num))
              _ = 4 * (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-15 / 64 : ℝ) := by
                    rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
                    norm_num
          unfold weilErr
          have hrw : (12 * (N : ℝ) / (rOf q : ℝ)) *
              ((4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) * (q : ℝ) ^ (3 / 4 : ℝ)) =
            12 * (N : ℝ) *
              ((4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) *
              ((1 / (rOf q : ℝ)) * (q : ℝ) ^ (3 / 4 : ℝ)) := by ring
          rw [hrw]
          have m1 : 12 * (N : ℝ) *
                ((4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) ≤
              12 * (N : ℝ) ^ (1 : ℝ) * (D₀ ^ 3 * L₀ * (N : ℝ) ^ (4 / 128 : ℝ)) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hwf (by positivity)
          have m2 := mul_le_mul m1 hqr (by positivity) (by positivity)
          refine m2.trans_eq ?_
          have hex : (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (4 / 128 : ℝ) *
                (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-15 / 64 : ℝ) =
              (N : ℝ) ^ (55 / 64 : ℝ) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            norm_num
          calc 12 * (N : ℝ) ^ (1 : ℝ) * (D₀ ^ 3 * L₀ * (N : ℝ) ^ (4 / 128 : ℝ)) *
                (4 * (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-15 / 64 : ℝ))
              = 48 * D₀ ^ 3 * L₀ *
                  ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (4 / 128 : ℝ) *
                    (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-15 / 64 : ℝ)) := by ring
            _ = 48 * D₀ ^ 3 * L₀ * (N : ℝ) ^ (55 / 64 : ℝ) := by rw [hex]
        calc
          ∑ q ∈ Finset.Icc (Q + 1) K, _
              ≤ ∑ _q ∈ Finset.Icc (Q + 1) K, (48 * D₀ ^ 3 * L₀ * (N : ℝ) ^ (55 / 64 : ℝ)) :=
                sum_le_sum hpt
          _ = (#(Finset.Icc (Q + 1) K) : ℝ) * (48 * D₀ ^ 3 * L₀ * (N : ℝ) ^ (55 / 64 : ℝ)) := by
                rw [sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) ^ (1 : ℝ) * (48 * D₀ ^ 3 * L₀ * (N : ℝ) ^ (55 / 64 : ℝ)) := by
                rw [Real.rpow_one]
                exact mul_le_mul_of_nonneg_right hcard_R2 (by positivity)
          _ = 48 * D₀ ^ 3 * L₀ * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (55 / 64 : ℝ)) := by ring
          _ = 48 * D₀ ^ 3 * L₀ * (N : ℝ) ^ (119 / 64 : ℝ) := by
                rw [← Real.rpow_add hN_pos]; norm_num
          _ ≤ 48 * D₀ ^ 3 * L₀ * (N : ℝ) ^ (124 / 64 : ℝ) :=
                mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num)) (by positivity)
      -- Combine the 5 Regime-2 pieces:
      calc
        |∑ q ∈ Finset.Icc (Q + 1) K, F_diff q|
            ≤ ∑ q ∈ Finset.Icc (Q + 1) K,
                (7 * (K : ℝ) * ((rOf q : ℝ) / (q : ℝ)) + oscErr m' N K q (rOf q)) :=
              (abs_sum_le_sum_abs _ _).trans (sum_le_sum hq2_pt)
        _ ≤ (7 * L₀ + 7) * (N : ℝ) ^ (124 / 64 : ℝ) +
              2 * D₀ ^ 2 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) +
              48 * D₀ ^ 2 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) +
              2 * D₀ ^ 3 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) +
              48 * D₀ ^ 3 * L₀ * (N : ℝ) ^ (124 / 64 : ℝ) := by
              have hsum_eq :
                  ∑ q ∈ Finset.Icc (Q + 1) K,
                    (7 * (K : ℝ) * ((rOf q : ℝ) / (q : ℝ)) + oscErr m' N K q (rOf q)) =
                  (∑ q ∈ Finset.Icc (Q + 1) K, 7 * (K : ℝ) * ((rOf q : ℝ) / (q : ℝ))) +
                    (∑ q ∈ Finset.Icc (Q + 1) K,
                      2 * (K : ℝ) * ((Nat.gcd m' q : ℝ) / (q : ℝ)) *
                        (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) +
                    (∑ q ∈ Finset.Icc (Q + 1) K,
                      12 * (N : ℝ) * (K : ℝ) * ((Nat.gcd m' q : ℝ) / ((q : ℝ) * (rOf q : ℝ))) *
                        (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) +
                    (∑ q ∈ Finset.Icc (Q + 1) K, 2 * (1 + Real.log (q : ℝ)) * weilErr q) +
                    (∑ q ∈ Finset.Icc (Q + 1) K, (12 * (N : ℝ) / (rOf q : ℝ)) * weilErr q) := by
                unfold oscErr
                simp_rw [sum_add_distrib]
                ring
              rw [hsum_eq]
              exact add_le_add (add_le_add (add_le_add (add_le_add hP2a hP2b) hP2c) hP2d) hP2e
        _ = ((7 * L₀ + 7) + 2 * D₀ ^ 2 * L₀ ^ 2 + 48 * D₀ ^ 2 * L₀ ^ 2 +
              2 * D₀ ^ 3 * L₀ ^ 2 + 48 * D₀ ^ 3 * L₀) * (N : ℝ) ^ (124 / 64 : ℝ) := by ring

/-- Fiberwise bound for a single divisor `g ≤ N` of `m` (`1 ≤ m ≤ 2 * N²`). -/
private lemma quadCount_fiber_approx {m N g : ℕ} {D₀ L₀ : ℝ}
    (hD₀_pos : 0 < D₀) (hL₀_pos : 0 < L₀)
    (_hm : 1 ≤ m) (hN : 1 ≤ N) (hm_le : m ≤ 2 * N ^ 2)
    (hg : g ∈ m.divisors.filter (· ≤ N))
    (hdiv_bound : ∀ {n : ℕ}, 1 ≤ n → n ≤ 2 * N ^ 2 →
      (n.divisors.card : ℝ) ≤ D₀ * (N : ℝ) ^ (1 / 128 : ℝ))
    (hlog_bound : ∀ {n : ℕ}, 1 ≤ n → n ≤ N →
      1 + Real.log (n : ℝ) ≤ L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) :
    |(∑ q ∈ Finset.Icc 1 (N / g),
        ∑ u ∈ (Finset.Icc 1 (N / g)).filter (fun u => Nat.Coprime u q),
          (congCount q (((m / g : ℕ) : ZMod q) * ((u : ZMod q))⁻¹)
            (endA (m / g) N q u) (endB (m / g) N q u) : ℝ)) -
      ((N : ℝ) ^ 2 / (g : ℝ)) * (6 / Real.pi ^ 2) *
        (archWeight ((m : ℝ) / (N : ℝ) ^ 2) / 4)| ≤
    (1 + (7 * L₀ + 7) + 2 * D₀ ^ 2 * L₀ ^ 2 + 48 * D₀ ^ 2 * L₀ ^ 2 +
      2 * D₀ ^ 3 * L₀ ^ 2 + 48 * D₀ ^ 3 * L₀ + L₀ + 22 * L₀ ^ 2) *
      (N : ℝ) ^ (124 / 64 : ℝ) := by
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrpow_mono {a b : ℝ} (hab : a ≤ b) : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hN1_r hab
  let lam : ℝ := (m : ℝ) / (N : ℝ) ^ 2
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
  let C_fib : ℝ :=
    1 + (7 * L₀ + 7) + 2 * D₀ ^ 2 * L₀ ^ 2 + 48 * D₀ ^ 2 * L₀ ^ 2 +
      2 * D₀ ^ 3 * L₀ ^ 2 + 48 * D₀ ^ 3 * L₀ + L₀ + 22 * L₀ ^ 2
  change _ ≤ C_fib * (N : ℝ) ^ (124 / 64 : ℝ)
  · obtain ⟨hg_div, hgN⟩ := mem_filter.mp hg
    have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg_div
    have hg_dvd : g ∣ m := Nat.dvd_of_mem_divisors hg_div
    let m' : ℕ := m / g
    have hm_eq : g * m' = m := Nat.mul_div_cancel' hg_dvd
    have hm'1 : 1 ≤ m' := by
      have : 0 < g * m' := by omega
      exact Nat.pos_of_mul_pos_left this
    have hm'_le : m' ≤ 2 * N ^ 2 := (Nat.div_le_self m g).trans hm_le
    let K : ℕ := N / g
    have hK1 : 1 ≤ K := Nat.div_pos hgN hg1
    have hKN : K ≤ N := Nat.div_le_self N g
    have hK_r : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
    let Q : ℕ := ⌊(N : ℝ) ^ (15 / 16 : ℝ)⌋₊
    let H : ℕ := max 1 ⌈(N : ℝ) ^ (1 / 16 : ℝ)⌉₊
    have hQ1 : 1 ≤ Q := by
      dsimp [Q]; rw [Nat.one_le_floor_iff]
      exact Real.one_le_rpow hN1_r (by norm_num)
    have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ (15 / 16 : ℝ) := Nat.floor_le (by positivity)
    have hQ_gt : (N : ℝ) ^ (15 / 16 : ℝ) < ((Q + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hH1 : 1 ≤ H := le_max_left 1 _
    have hH_ge : (N : ℝ) ^ (1 / 16 : ℝ) ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(N : ℝ) ^ (1 / 16 : ℝ)⌉₊)
    have hH_le : (H : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 16 : ℝ) := by
      have h1_le_pow : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow hN1_r (by norm_num)
      dsimp [H]; push_cast
      refine max_le (by linarith) ?_
      have hlt := Nat.ceil_lt_add_one (a := (N : ℝ) ^ (1 / 16 : ℝ)) (by positivity)
      linarith
    have hsplit_K : Finset.Icc 1 K = Finset.Icc 1 (min K Q) ∪ Finset.Icc (Q + 1) K := by
      ext q; simp only [mem_union, mem_Icc]
      rcases le_total K Q with hKQ | hQK
      · rw [min_eq_left hKQ]; omega
      · rw [min_eq_right hQK]; omega
    have hdisj_K : Disjoint (Finset.Icc 1 (min K Q)) (Finset.Icc (Q + 1) K) := by
      rw [disjoint_left]; intro q h1 h2; rw [mem_Icc] at h1 h2
      have : min K Q ≤ Q := min_le_right K Q; omega
    let F_diff (q : ℕ) : ℝ :=
      (∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
        (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ)) -
      (∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
        ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ))
    have hReg1 : |∑ q ∈ Finset.Icc 1 (min K Q), F_diff q| ≤ (N : ℝ) ^ (124 / 64 : ℝ) := by
      have hq1_le (q : ℕ) (hq : q ∈ Finset.Icc 1 (min K Q)) : |F_diff q| ≤ (K : ℝ) := by
        have hq_pos : 1 ≤ q := (mem_Icc.mp hq).1
        dsimp [F_diff]
        rw [← sum_sub_distrib]
        calc
          |∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q), _|
              ≤ ∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q), (1 : ℝ) := by
                refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
                exact abs_congCount_sub_len_div_le hq_pos _
                  (endA_le_endB_add_one (mem_Icc.mp (mem_filter.mp hu).1).1)
          _ ≤ (K : ℝ) := by
                rw [sum_const, nsmul_eq_mul, mul_one]
                have : #((Finset.Icc 1 K).filter (fun u => Nat.Coprime u q)) ≤ #(Finset.Icc 1 K) :=
                  card_filter_le _ _
                rw [Nat.card_Icc, Nat.add_sub_cancel] at this
                exact_mod_cast this
      calc
        |∑ q ∈ Finset.Icc 1 (min K Q), F_diff q|
            ≤ ∑ _q ∈ Finset.Icc 1 (min K Q), (K : ℝ) :=
              (abs_sum_le_sum_abs _ _).trans (sum_le_sum hq1_le)
        _ = (#(Finset.Icc 1 (min K Q)) : ℝ) * (K : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (Q : ℝ) * (N : ℝ) := by
              have hcard_min : #(Finset.Icc 1 (min K Q)) ≤ Q := by
                rw [Nat.card_Icc]
                have : min K Q ≤ Q := min_le_right K Q; omega
              exact mul_le_mul (by exact_mod_cast hcard_min) hK_r (Nat.cast_nonneg _) (Nat.cast_nonneg Q)
        _ ≤ (N : ℝ) ^ (15 / 16 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right hQ_le hN_pos.le
        _ = (N : ℝ) ^ (124 / 64 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; norm_num
    have hReg2 : |∑ q ∈ Finset.Icc (Q + 1) K, F_diff q| ≤
        ((7 * L₀ + 7) + 2 * D₀ ^ 2 * L₀ ^ 2 + 48 * D₀ ^ 2 * L₀ ^ 2 +
          2 * D₀ ^ 3 * L₀ ^ 2 + 48 * D₀ ^ 3 * L₀) * (N : ℝ) ^ (124 / 64 : ℝ) :=
      regime_two_sum_le hD₀_pos hL₀_pos hm'1 hN hm'_le hK1 hKN hQ1 hQ_gt hH1 hH_ge hH_le
        hdiv_bound hlog_bound
    -- Step B: Compare `∑_q ∑_u (endB - endA + 1) / q` to `∑_{(u, q)=1} g * archPhi`!
    have hDisc_to_Arch :
        |(∑ q ∈ Finset.Icc 1 K,
            ∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
              ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ)) -
          (∑ uq ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun uq => Nat.Coprime uq.1 uq.2),
            (g : ℝ) * archPhi lam (((g * uq.1 : ℕ) : ℝ) / (N : ℝ))
              (((g * uq.2 : ℕ) : ℝ) / (N : ℝ)))| ≤
        L₀ * (N : ℝ) ^ (124 / 64 : ℝ) := by
      have hprod_eq :
          (∑ uq ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun uq => Nat.Coprime uq.1 uq.2),
            (g : ℝ) * archPhi lam (((g * uq.1 : ℕ) : ℝ) / (N : ℝ))
              (((g * uq.2 : ℕ) : ℝ) / (N : ℝ))) =
          ∑ q ∈ Finset.Icc 1 K,
            ∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
              (g : ℝ) * archPhi lam (((g * u : ℕ) : ℝ) / (N : ℝ))
                (((g * q : ℕ) : ℝ) / (N : ℝ)) := by
        simp_rw [sum_filter]
        rw [sum_product_right]
      rw [hprod_eq, ← sum_sub_distrib]
      have hq_err (q : ℕ) (hq : q ∈ Finset.Icc 1 K) :
          |(∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
              ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ)) -
            (∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
              (g : ℝ) * archPhi lam (((g * u : ℕ) : ℝ) / (N : ℝ))
                (((g * q : ℕ) : ℝ) / (N : ℝ)))| ≤
          (K : ℝ) * (q : ℝ)⁻¹ := by
        rw [← sum_sub_distrib]
        calc
          |∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q), _|
              ≤ ∑ _u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q), (1 / (q : ℝ)) := by
                refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
                exact abs_end_len_div_sub_archPhi_le hg1 hN (mem_Icc.mp hq).1
                  (mem_Icc.mp (mem_filter.mp hu).1).1 hm_eq
          _ ≤ (K : ℝ) * (q : ℝ)⁻¹ := by
                rw [sum_const, nsmul_eq_mul, one_div]
                have hc : #((Finset.Icc 1 K).filter (fun u => Nat.Coprime u q)) ≤ K := by
                  have := card_filter_le (Finset.Icc 1 K) (fun u => Nat.Coprime u q)
                  rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      calc
        |∑ q ∈ Finset.Icc 1 K, _|
            ≤ ∑ q ∈ Finset.Icc 1 K, (K : ℝ) * (q : ℝ)⁻¹ :=
              (abs_sum_le_sum_abs _ _).trans (sum_le_sum hq_err)
        _ = (K : ℝ) * ∑ q ∈ Finset.Icc 1 K, (q : ℝ)⁻¹ := by rw [← mul_sum]
        _ ≤ (N : ℝ) ^ (1 : ℝ) * (L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) := by
              rw [Real.rpow_one]
              exact mul_le_mul hK_r
                ((TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log K hK1).trans (hlog_bound hK1 hKN))
                (sum_nonneg fun _ _ => by positivity) hN_pos.le
        _ = L₀ * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 128 : ℝ)) := by ring
        _ = L₀ * (N : ℝ) ^ (129 / 128 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
        _ ≤ L₀ * (N : ℝ) ^ (124 / 64 : ℝ) :=
              mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num)) hL₀_pos.le
    -- Step C: Apply `coprime_sum_archPhi_approx`!
    have hArch_main :
        |(∑ uq ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun uq => Nat.Coprime uq.1 uq.2),
            (g : ℝ) * archPhi lam (((g * uq.1 : ℕ) : ℝ) / (N : ℝ))
              (((g * uq.2 : ℕ) : ℝ) / (N : ℝ))) -
          ((N : ℝ) ^ 2 / (g : ℝ)) * (6 / Real.pi ^ 2) * (archWeight lam / 4)| ≤
        22 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) := by
      refine (coprime_sum_archPhi_approx hg1 hgN hlam_nn).trans ?_
      have hl := hlog_bound hN le_rfl
      have hl_nn : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hN1_r]
      calc
        22 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2
            ≤ 22 * (N : ℝ) ^ (1 : ℝ) * (L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) ^ 2 := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl_nn hl 2) (by positivity)
        _ = 22 * L₀ ^ 2 * ((N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (1 / 128 : ℝ)) ^ 2) := by ring
        _ = 22 * L₀ ^ 2 * (N : ℝ) ^ (65 / 64 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 128 : ℝ)) 2,
                ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
              norm_num
        _ ≤ 22 * L₀ ^ 2 * (N : ℝ) ^ (124 / 64 : ℝ) :=
              mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num)) (by positivity)
    -- Assemble `F_diff` over `Icc 1 K = Icc 1 (min K Q) ∪ Icc (Q + 1) K`, `hDisc_to_Arch`, `hArch_main`:
    have hF_tot : |∑ q ∈ Finset.Icc 1 K, F_diff q| ≤
        (1 + (7 * L₀ + 7) + 2 * D₀ ^ 2 * L₀ ^ 2 + 48 * D₀ ^ 2 * L₀ ^ 2 +
          2 * D₀ ^ 3 * L₀ ^ 2 + 48 * D₀ ^ 3 * L₀) * (N : ℝ) ^ (124 / 64 : ℝ) := by
      rw [hsplit_K, sum_union hdisj_K]
      refine (abs_add_le _ _).trans ?_
      linarith [hReg1, hReg2]
    have hF_sum_eq : ∑ q ∈ Finset.Icc 1 K, F_diff q =
        (∑ q ∈ Finset.Icc 1 K,
          ∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
            (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ)) -
        (∑ q ∈ Finset.Icc 1 K,
          ∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
            ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ)) := by
      dsimp [F_diff]; rw [sum_sub_distrib]
    rw [hF_sum_eq] at hF_tot
    let S₁ := ∑ q ∈ Finset.Icc 1 K,
      ∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
        (congCount q ((m' : ZMod q) * ((u : ZMod q))⁻¹) (endA m' N q u) (endB m' N q u) : ℝ)
    let S₂ := ∑ q ∈ Finset.Icc 1 K,
      ∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u q),
        ((endB m' N q u - endA m' N q u + 1 : ℤ) : ℝ) / (q : ℝ)
    let S₃ := ∑ uq ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun uq => Nat.Coprime uq.1 uq.2),
      (g : ℝ) * archPhi lam (((g * uq.1 : ℕ) : ℝ) / (N : ℝ)) (((g * uq.2 : ℕ) : ℝ) / (N : ℝ))
    let S₄ := ((N : ℝ) ^ 2 / (g : ℝ)) * (6 / Real.pi ^ 2) * (archWeight lam / 4)
    change |S₁ - S₄| ≤ C_fib * (N : ℝ) ^ (124 / 64 : ℝ)
    have htri : |S₁ - S₄| ≤ |S₁ - S₂| + |S₂ - S₃| + |S₃ - S₄| := by
      have : S₁ - S₄ = (S₁ - S₂) + (S₂ - S₃) + (S₃ - S₄) := by ring
      rw [this]
      linarith [abs_add_le (S₁ - S₂ + (S₂ - S₃)) (S₃ - S₄), abs_add_le (S₁ - S₂) (S₂ - S₃)]
    dsimp [C_fib]
    linarith [htri, hF_tot, hDisc_to_Arch, hArch_main]

/-- Uniform hyperbolic determinant asymptotic for all integer `2 × 2` matrices of height `≤ N`:
for all `m ≥ 1` and `N ≥ 1`, `allCount m N` matches `(6 / π²) * archWeight(m / N²) * N² * σ_{-1}(m)`
within `O(N^{125/64})`. -/
theorem allCount_approx :
    ∃ C_all : ℝ, 0 < C_all ∧ ∀ {m N : ℕ}, 1 ≤ m → 1 ≤ N →
      |(allCount m N : ℝ) -
          (6 / Real.pi ^ 2) * archWeight ((m : ℝ) / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 *
            (∑ g ∈ m.divisors, 1 / (g : ℝ))| ≤
        C_all * (N : ℝ) ^ (125 / 64 : ℝ) := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := divisor_card_le_rpow (ε := (1 / 256 : ℝ)) (by norm_num)
  let D₀ : ℝ := 2 * C_d
  let L₀ : ℝ := 129
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
  have hL₀_pos : 0 < L₀ := by dsimp [L₀]; positivity
  let C_fib : ℝ :=
    1 + (7 * L₀ + 7) + 2 * D₀ ^ 2 * L₀ ^ 2 + 48 * D₀ ^ 2 * L₀ ^ 2 +
      2 * D₀ ^ 3 * L₀ ^ 2 + 48 * D₀ ^ 3 * L₀ + L₀ + 22 * L₀ ^ 2
  let C_all : ℝ := 4 * D₀ * C_fib + 28 * D₀
  refine ⟨C_all, by dsimp [C_all, C_fib]; positivity, ?_⟩
  intro m N hm hN
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrpow_mono {a b : ℝ} (hab : a ≤ b) : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hN1_r hab
  by_cases hm_big : 2 * N ^ 2 < m
  · have hall0 : allCount m N = 0 := by
      unfold allCount allDetSet
      rw [card_eq_zero, filter_eq_empty_iff]
      intro M hbox hdet
      have hle := Mat2.detNat_le_two_mul_sq (mem_boxMatrices.mp hbox)
      have hdn : M.detNat = m := by unfold Mat2.detNat; rw [hdet, Int.natAbs_natCast]
      omega
    have hlam_ge2 : 2 ≤ (m : ℝ) / (N : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : 2 * N ^ 2 ≤ m := by omega
      exact_mod_cast this
    rw [hall0, Nat.cast_zero, archWeight_eq_zero_of_two_le hlam_ge2]
    simp only [mul_zero, zero_mul, sub_zero, abs_zero]
    have : 0 < C_all := by dsimp [C_all, C_fib]; positivity
    positivity
  have hm_le : m ≤ 2 * N ^ 2 := le_of_not_gt hm_big
  have hdiv_bound : ∀ {n : ℕ}, 1 ≤ n → n ≤ 2 * N ^ 2 →
      (n.divisors.card : ℝ) ≤ D₀ * (N : ℝ) ^ (1 / 128 : ℝ) := by
    intro n hn1 hn2
    have h1 := hCd n hn1
    have hn_r : (n : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hn2
    have h2_le : (2 : ℝ) ^ (1 / 256 : ℝ) ≤ 2 :=
      Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have hpow : (n : ℝ) ^ (1 / 256 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 128 : ℝ) := by
      calc
        (n : ℝ) ^ (1 / 256 : ℝ) ≤ (2 * (N : ℝ) ^ 2) ^ (1 / 256 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_r (by norm_num)
        _ = (2 : ℝ) ^ (1 / 256 : ℝ) * ((N : ℝ) ^ 2) ^ (1 / 256 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * ((N : ℝ) ^ (2 : ℝ)) ^ (1 / 256 : ℝ) := by
          rw [Real.rpow_ofNat]
          exact mul_le_mul_of_nonneg_right h2_le (by positivity)
        _ = 2 * (N : ℝ) ^ (1 / 128 : ℝ) := by
          rw [← Real.rpow_mul hN_pos.le]; norm_num
    calc
      (n.divisors.card : ℝ) ≤ C_d * (n : ℝ) ^ (1 / 256 : ℝ) := h1
      _ ≤ C_d * (2 * (N : ℝ) ^ (1 / 128 : ℝ)) := mul_le_mul_of_nonneg_left hpow hCd_pos.le
      _ = D₀ * (N : ℝ) ^ (1 / 128 : ℝ) := by dsimp [D₀]; ring
  have hlog_bound : ∀ {n : ℕ}, 1 ≤ n → n ≤ N →
      1 + Real.log (n : ℝ) ≤ L₀ * (N : ℝ) ^ (1 / 128 : ℝ) := by
    intro n hn1 hnN
    have hln : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
    have hN_log := one_add_log_le_rpow (ε := (1 / 128 : ℝ)) (by norm_num) hN1_r
    have hcoef : (1 + 1 / (1 / 128 : ℝ)) = L₀ := by dsimp [L₀]; norm_num
    rw [hcoef] at hN_log
    linarith
  let lam : ℝ := (m : ℝ) / (N : ℝ) ^ 2
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
  have hfiber_g (g : ℕ) (hg : g ∈ m.divisors.filter (· ≤ N)) :=
    quadCount_fiber_approx hD₀_pos hL₀_pos hm hN hm_le hg hdiv_bound hlog_bound
  -- Now sum `4 * hfiber_g` over `g ∈ m.divisors.filter (· ≤ N)`, add the `g > N` tail and axis error!
  have hquad_approx :
      |4 * (quadCount m N : ℝ) -
          (6 / Real.pi ^ 2) * archWeight lam * (N : ℝ) ^ 2 *
            (∑ g ∈ m.divisors.filter (· ≤ N), 1 / (g : ℝ))| ≤
        4 * D₀ * C_fib * (N : ℝ) ^ (125 / 64 : ℝ) := by
    rw [quadCount_eq_sum_congCount hm, Nat.cast_sum]
    have hmain_rw :
        (6 / Real.pi ^ 2) * archWeight lam * (N : ℝ) ^ 2 *
          (∑ g ∈ m.divisors.filter (· ≤ N), 1 / (g : ℝ)) =
        4 * ∑ g ∈ m.divisors.filter (· ≤ N),
          ((N : ℝ) ^ 2 / (g : ℝ)) * (6 / Real.pi ^ 2) * (archWeight lam / 4) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun g _ => by ring
    rw [hmain_rw, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← sum_sub_distrib]
    calc
      4 * |∑ g ∈ m.divisors.filter (· ≤ N), _|
          ≤ 4 * ∑ _g ∈ m.divisors.filter (· ≤ N), (C_fib * (N : ℝ) ^ (124 / 64 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)) (by norm_num)
            simpa [Nat.cast_sum] using hfiber_g g hg
      _ = 4 * (#(m.divisors.filter (· ≤ N)) : ℝ) * (C_fib * (N : ℝ) ^ (124 / 64 : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * (D₀ * (N : ℝ) ^ (1 / 64 : ℝ)) * (C_fib * (N : ℝ) ^ (124 / 64 : ℝ)) := by
            have hc : (#(m.divisors.filter (· ≤ N)) : ℝ) ≤ (m.divisors.card : ℝ) := by
              exact_mod_cast card_filter_le m.divisors (· ≤ N)
            have hd := (hc.trans (hdiv_bound hm hm_le)).trans
              (mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num : (1 / 128 : ℝ) ≤ 1 / 64)) hD₀_pos.le)
            have hcf : 0 ≤ C_fib * (N : ℝ) ^ (124 / 64 : ℝ) := by dsimp [C_fib]; positivity
            nlinarith
      _ = 4 * D₀ * C_fib * ((N : ℝ) ^ (1 / 64 : ℝ) * (N : ℝ) ^ (124 / 64 : ℝ)) := by ring
      _ = 4 * D₀ * C_fib * (N : ℝ) ^ (125 / 64 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; norm_num
  -- Bound the tail `g ∈ m.divisors` with `g > N`:
  have hgt_tail :
      |(6 / Real.pi ^ 2) * archWeight lam * (N : ℝ) ^ 2 *
          (∑ g ∈ m.divisors.filter (· ≤ N), 1 / (g : ℝ)) -
        (6 / Real.pi ^ 2) * archWeight lam * (N : ℝ) ^ 2 *
          (∑ g ∈ m.divisors, 1 / (g : ℝ))| ≤
      16 * D₀ * (N : ℝ) ^ (125 / 64 : ℝ) := by
    have hpart : m.divisors = m.divisors.filter (· ≤ N) ∪ m.divisors.filter (N < ·) := by
      ext g; simp only [mem_union, mem_filter]; constructor
      · intro h; rcases le_or_gt g N with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (m.divisors.filter (· ≤ N)) (m.divisors.filter (N < ·)) := by
      rw [disjoint_left]; intro g h1 h2
      have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
    have hdiff :
        (6 / Real.pi ^ 2) * archWeight lam * (N : ℝ) ^ 2 *
            (∑ g ∈ m.divisors.filter (· ≤ N), 1 / (g : ℝ)) -
          (6 / Real.pi ^ 2) * archWeight lam * (N : ℝ) ^ 2 *
            (∑ g ∈ m.divisors, 1 / (g : ℝ)) =
        -((6 / Real.pi ^ 2) * archWeight lam *
          ∑ g ∈ m.divisors.filter (N < ·), ((N : ℝ) ^ 2 / (g : ℝ))) := by
      conv_lhs => rw [show ∑ g ∈ m.divisors, 1 / (g : ℝ) =
        (∑ g ∈ m.divisors.filter (· ≤ N), 1 / (g : ℝ)) +
          (∑ g ∈ m.divisors.filter (N < ·), 1 / (g : ℝ)) by rw [← sum_union hdisj, ← hpart]]
      rw [mul_add, sub_add_eq_sub_sub, sub_self, zero_sub, mul_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun g _ => by ring
    rw [hdiff, abs_neg]
    have hpi_ge6 : (6 : ℝ) ≤ Real.pi ^ 2 := by
      have hs := hasSum_zeta_two.summable.sum_le_tsum ({1} : Finset ℕ) (fun _ _ => by positivity)
      rw [hasSum_zeta_two.tsum_eq] at hs
      have h1 : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by simpa using hs
      linarith
    have h6pi_le1 : 6 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hpi_ge6
    have hw_nn : 0 ≤ (6 / Real.pi ^ 2) * archWeight lam :=
      mul_nonneg (by positivity) (archWeight_nonneg hlam_nn)
    have hw_le16 : (6 / Real.pi ^ 2) * archWeight lam ≤ 16 := by
      calc (6 / Real.pi ^ 2) * archWeight lam ≤ 1 * 16 :=
            mul_le_mul h6pi_le1 (archWeight_le_sixteen hlam_nn) (archWeight_nonneg hlam_nn) zero_le_one
        _ = 16 := one_mul 16
    rw [abs_of_nonneg (mul_nonneg hw_nn (sum_nonneg fun _ _ => by positivity))]
    have hterm_g (g : ℕ) (hg : g ∈ m.divisors.filter (N < ·)) :
        (N : ℝ) ^ 2 / (g : ℝ) ≤ (N : ℝ) := by
      have hg_gt : (N : ℝ) < (g : ℝ) := by exact_mod_cast (mem_filter.mp hg).2
      have hg_pos_r : (0 : ℝ) < (g : ℝ) := lt_of_lt_of_le hN_pos hg_gt.le
      rw [div_le_iff₀ hg_pos_r, sq]
      exact mul_le_mul_of_nonneg_left hg_gt.le hN_pos.le
    calc
      (6 / Real.pi ^ 2) * archWeight lam * ∑ g ∈ m.divisors.filter (N < ·), ((N : ℝ) ^ 2 / (g : ℝ))
          ≤ 16 * ∑ _g ∈ m.divisors.filter (N < ·), (N : ℝ) :=
            mul_le_mul hw_le16 (sum_le_sum hterm_g) (sum_nonneg fun _ _ => by positivity) (by norm_num)
      _ = 16 * (#(m.divisors.filter (N < ·)) : ℝ) * (N : ℝ) ^ (1 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, Real.rpow_one]; ring
      _ ≤ 16 * (D₀ * (N : ℝ) ^ (1 / 128 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := by
            have hc : (#(m.divisors.filter (N < ·)) : ℝ) ≤ (m.divisors.card : ℝ) := by
              exact_mod_cast card_filter_le m.divisors (N < ·)
            have hd := hc.trans (hdiv_bound hm hm_le)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)
      _ = 16 * D₀ * ((N : ℝ) ^ (1 / 128 : ℝ) * (N : ℝ) ^ (1 : ℝ)) := by ring
      _ = 16 * D₀ * (N : ℝ) ^ (129 / 128 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      _ ≤ 16 * D₀ * (N : ℝ) ^ (125 / 64 : ℝ) :=
            mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num)) (by positivity)
  -- Axis error from `abs_allCount_sub_four_quadCount_le`:
  have haxis_err :
      |(allCount m N : ℝ) - 4 * (quadCount m N : ℝ)| ≤
        12 * D₀ * (N : ℝ) ^ (125 / 64 : ℝ) := by
    refine (abs_allCount_sub_four_quadCount_le hm hN).trans ?_
    calc
      12 * (m.divisors.card : ℝ) * (N : ℝ)
          ≤ 12 * (D₀ * (N : ℝ) ^ (1 / 128 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            have hd := hdiv_bound hm hm_le
            nlinarith
      _ = 12 * D₀ * ((N : ℝ) ^ (1 / 128 : ℝ) * (N : ℝ) ^ (1 : ℝ)) := by ring
      _ = 12 * D₀ * (N : ℝ) ^ (129 / 128 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      _ ≤ 12 * D₀ * (N : ℝ) ^ (125 / 64 : ℝ) :=
            mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num)) (by positivity)
  -- Final triangle inequality combining `haxis_err`, `hquad_approx`, and `hgt_tail`!
  let M_trunc := (6 / Real.pi ^ 2) * archWeight lam * (N : ℝ) ^ 2 *
    (∑ g ∈ m.divisors.filter (· ≤ N), 1 / (g : ℝ))
  let M_full := (6 / Real.pi ^ 2) * archWeight lam * (N : ℝ) ^ 2 *
    (∑ g ∈ m.divisors, 1 / (g : ℝ))
  change |(allCount m N : ℝ) - M_full| ≤ C_all * (N : ℝ) ^ (125 / 64 : ℝ)
  have htri_all : |(allCount m N : ℝ) - M_full| ≤
      |(allCount m N : ℝ) - 4 * (quadCount m N : ℝ)| +
        |4 * (quadCount m N : ℝ) - M_trunc| + |M_trunc - M_full| := by
    have : (allCount m N : ℝ) - M_full =
        ((allCount m N : ℝ) - 4 * (quadCount m N : ℝ)) +
          (4 * (quadCount m N : ℝ) - M_trunc) + (M_trunc - M_full) := by ring
    rw [this]
    linarith [abs_add_le (((allCount m N : ℝ) - 4 * (quadCount m N : ℝ)) +
        (4 * (quadCount m N : ℝ) - M_trunc)) (M_trunc - M_full),
      abs_add_le ((allCount m N : ℝ) - 4 * (quadCount m N : ℝ))
        (4 * (quadCount m N : ℝ) - M_trunc)]
  dsimp [C_all]
  linarith [htri_all, haxis_err, hquad_approx, hgt_tail]


/-! ## Section 4: Square-divisor Möbius inversion and `primCount_approx` -/

/-- Exact square-divisor Möbius inversion expressing `primCount m N` in terms of `allCount`. -/
lemma primCount_eq_moebius_sum_allCount {m N : ℕ} (hm : 1 ≤ m) :
    (primCount m N : ℝ) =
      ∑ k ∈ m.divisors.filter (fun k => k ^ 2 ∣ m),
        (ArithmeticFunction.moebius k : ℝ) * (allCount (m / k ^ 2) (N / k) : ℝ) := by
  let SqDiv := m.divisors.filter (fun k => k ^ 2 ∣ m)
  -- Helper: `k ∣ M.content ↔ (k : ℤ) ∣ M.a ∧ (k : ℤ) ∣ M.b ∧ (k : ℤ) ∣ M.c ∧ (k : ℤ) ∣ M.d`.
  have hdvd_content_iff (k : ℕ) (M : Mat2) :
      k ∣ M.content ↔ (k : ℤ) ∣ M.a ∧ (k : ℤ) ∣ M.b ∧ (k : ℤ) ∣ M.c ∧ (k : ℤ) ∣ M.d := by
    unfold Mat2.content
    simp only [Nat.dvd_gcd_iff, Int.ofNat_dvd_left]
    tauto
  -- Helper: for every `M ∈ allDetSet (m : ℤ) N`, `M.content ^ 2 ∣ m` and `M.content ≥ 1`.
  have hcontent_sq_dvd (M : Mat2) (hM : M ∈ allDetSet (m : ℤ) N) :
      1 ≤ M.content ∧ M.content ^ 2 ∣ m := by
    have hdet := (mem_filter.mp hM).2
    obtain ⟨da, db, dc, dd⟩ := (hdvd_content_iff M.content M).mp (dvd_refl M.content)
    obtain ⟨a', ha'⟩ := da; obtain ⟨b', hb'⟩ := db
    obtain ⟨c', hc'⟩ := dc; obtain ⟨d', hd'⟩ := dd
    have hdet_mul : (m : ℤ) = ((M.content ^ 2 : ℕ) : ℤ) * (a' * d' - b' * c') := by
      rw [← hdet]; dsimp [Mat2.det]
      rw [ha', hb', hc', hd']; ring
    have hdvd_m : M.content ^ 2 ∣ m := by
      have hz : ((M.content ^ 2 : ℕ) : ℤ) ∣ (m : ℤ) := ⟨a' * d' - b' * c', hdet_mul⟩
      exact Int.natCast_dvd_natCast.mp hz
    have hc_pos : 1 ≤ M.content := by
      by_contra h0
      have hc0 : M.content = 0 := by omega
      rw [hc0, zero_pow (by norm_num), zero_dvd_iff] at hdvd_m
      omega
    exact ⟨hc_pos, hdvd_m⟩
  -- Step 1: Rewrite `(primCount m N : ℝ)` via `∑_{k ∣ M.content} μ(k)` and swap sums!
  have hswap_mob :
      (primCount m N : ℝ) =
        ∑ k ∈ SqDiv,
          (ArithmeticFunction.moebius k : ℝ) *
            (#((allDetSet (m : ℤ) N).filter (fun M => k ∣ M.content)) : ℝ) := by
    have hprim_eq : primDetSet (m : ℤ) N =
        (allDetSet (m : ℤ) N).filter (fun M => M.content = 1) := by
      ext M
      rw [primDetSet, allDetSet, mem_filter, mem_filter, mem_filter, Mat2.IsPrimitive]
      tauto
    unfold primCount
    rw [hprim_eq]
    have hcard : (#((allDetSet (m : ℤ) N).filter (fun M => M.content = 1)) : ℝ) =
        ∑ M ∈ allDetSet (m : ℤ) N, (if M.content = 1 then (1 : ℝ) else 0) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    have hmob_M (M : Mat2) (hM : M ∈ allDetSet (m : ℤ) N) :
        (if M.content = 1 then (1 : ℝ) else 0) =
          ∑ k ∈ SqDiv, if k ∣ M.content then (ArithmeticFunction.moebius k : ℝ) else 0 := by
      obtain ⟨hc1, hc_sq⟩ := hcontent_sq_dvd M hM
      have hdiv_eq : M.content.divisors = SqDiv.filter (fun k => k ∣ M.content) := by
        ext k
        simp only [SqDiv, mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨hkc, _⟩
          have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkc hc1
          have hk_sq : k ^ 2 ∣ m := (pow_dvd_pow_of_dvd hkc 2).trans hc_sq
          have hk_m : k ∣ m := (dvd_pow_self k (by norm_num : 2 ≠ 0)).trans hk_sq
          exact ⟨⟨⟨hk_m, by omega⟩, hk_sq⟩, hkc⟩
        · rintro ⟨_, hkc⟩
          exact ⟨hkc, by omega⟩
      have hmob_id : ∑ k ∈ M.content.divisors, ArithmeticFunction.moebius k =
          if M.content = 1 then 1 else 0 := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
          ArithmeticFunction.one_apply]
      have hmob_r : ∑ k ∈ M.content.divisors, (ArithmeticFunction.moebius k : ℝ) =
          if M.content = 1 then (1 : ℝ) else 0 := by
        have := congrArg (Int.cast : ℤ → ℝ) hmob_id
        push_cast at this
        by_cases h1 : M.content = 1 <;> simp [h1] at this ⊢
        exact this
      rw [← hmob_r, hdiv_eq, sum_filter]
    rw [sum_congr rfl hmob_M, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap_mob]
  refine sum_congr rfl fun k hk => ?_
  congr 2
  -- Biject `(allDetSet (m : ℤ) N).filter (fun M => k ∣ M.content)` with `allDetSet (m / k² : ℤ) (N / k)`.
  obtain ⟨hk_div, hk_sq⟩ := mem_filter.mp hk
  have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk_div
  have hm_eq : k ^ 2 * (m / k ^ 2) = m := Nat.mul_div_cancel' hk_sq
  unfold allCount
  refine card_bij (fun M _ => ⟨M.a / (k : ℤ), M.b / (k : ℤ), M.c / (k : ℤ), M.d / (k : ℤ)⟩)
    ?_ ?_ ?_
  · intro M hM
    obtain ⟨hA, hkc⟩ := mem_filter.mp hM
    obtain ⟨hbox, hdet⟩ := mem_filter.mp hA
    obtain ⟨haN, hbN, hcN, hdN⟩ := Mat2.height_le_iff.mp (mem_boxMatrices.mp hbox)
    obtain ⟨da, db, dc, dd⟩ := (hdvd_content_iff k M).mp hkc
    have hmul_a : (k : ℤ) * (M.a / (k : ℤ)) = M.a := Int.mul_ediv_cancel' da
    have hmul_b : (k : ℤ) * (M.b / (k : ℤ)) = M.b := Int.mul_ediv_cancel' db
    have hmul_c : (k : ℤ) * (M.c / (k : ℤ)) = M.c := Int.mul_ediv_cancel' dc
    have hmul_d : (k : ℤ) * (M.d / (k : ℤ)) = M.d := Int.mul_ediv_cancel' dd
    have habs_div (x : ℤ) (hx : (k : ℤ) * (x / (k : ℤ)) = x) (hxN : x.natAbs ≤ N) :
        (x / (k : ℤ)).natAbs ≤ N / k := by
      rw [Nat.le_div_iff_mul_le hk_pos]
      have := congrArg Int.natAbs hx
      rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at this
      omega
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_boxMatrices, Mat2.height_le_iff]
      exact ⟨habs_div M.a hmul_a haN, habs_div M.b hmul_b hbN,
        habs_div M.c hmul_c hcN, habs_div M.d hmul_d hdN⟩
    · dsimp [Mat2.det] at hdet ⊢
      have hscaled : ((k ^ 2 : ℕ) : ℤ) * ((M.a / (k : ℤ)) * (M.d / (k : ℤ)) -
          (M.b / (k : ℤ)) * (M.c / (k : ℤ))) = ((k ^ 2 : ℕ) : ℤ) * ((m / k ^ 2 : ℕ) : ℤ) := by
        have h1 : ((k ^ 2 : ℕ) : ℤ) * ((M.a / (k : ℤ)) * (M.d / (k : ℤ)) -
            (M.b / (k : ℤ)) * (M.c / (k : ℤ))) =
          ((k : ℤ) * (M.a / (k : ℤ))) * ((k : ℤ) * (M.d / (k : ℤ))) -
            ((k : ℤ) * (M.b / (k : ℤ))) * ((k : ℤ) * (M.c / (k : ℤ))) := by push_cast; ring
        have h2 : ((k ^ 2 : ℕ) : ℤ) * ((m / k ^ 2 : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hm_eq
        rw [h1, hmul_a, hmul_b, hmul_c, hmul_d, hdet, h2]
      exact mul_left_cancel₀ (by positivity : ((k ^ 2 : ℕ) : ℤ) ≠ 0) hscaled
  · intro M₁ h₁ M₂ h₂ he
    obtain ⟨_, hkc₁⟩ := mem_filter.mp h₁
    obtain ⟨_, hkc₂⟩ := mem_filter.mp h₂
    obtain ⟨da₁, db₁, dc₁, dd₁⟩ := (hdvd_content_iff k M₁).mp hkc₁
    obtain ⟨da₂, db₂, dc₂, dd₂⟩ := (hdvd_content_iff k M₂).mp hkc₂
    simp only [Mat2.mk.injEq] at he
    exact Mat2.ext
      (by rw [← Int.mul_ediv_cancel' da₁, ← Int.mul_ediv_cancel' da₂, he.1])
      (by rw [← Int.mul_ediv_cancel' db₁, ← Int.mul_ediv_cancel' db₂, he.2.1])
      (by rw [← Int.mul_ediv_cancel' dc₁, ← Int.mul_ediv_cancel' dc₂, he.2.2.1])
      (by rw [← Int.mul_ediv_cancel' dd₁, ← Int.mul_ediv_cancel' dd₂, he.2.2.2])
  · intro M' hM'
    obtain ⟨hbox', hdet'⟩ := mem_filter.mp hM'
    obtain ⟨ha', hb', hc', hd'⟩ := Mat2.height_le_iff.mp (mem_boxMatrices.mp hbox')
    let M : Mat2 := ⟨(k : ℤ) * M'.a, (k : ℤ) * M'.b, (k : ℤ) * M'.c, (k : ℤ) * M'.d⟩
    have hk_ne : (k : ℤ) ≠ 0 := by omega
    refine ⟨M, mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_boxMatrices, Mat2.height_le_iff]
      have hmul_N (x : ℤ) (hx : x.natAbs ≤ N / k) : ((k : ℤ) * x).natAbs ≤ N := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact (Nat.le_div_iff_mul_le hk_pos).mp hx
      exact ⟨hmul_N M'.a ha', hmul_N M'.b hb', hmul_N M'.c hc', hmul_N M'.d hd'⟩
    · dsimp [Mat2.det, M]
      have hd_sub : M'.a * M'.d - M'.b * M'.c = ((m / k ^ 2 : ℕ) : ℤ) := hdet'
      have h1 : ((k : ℤ) * M'.a) * ((k : ℤ) * M'.d) - ((k : ℤ) * M'.b) * ((k : ℤ) * M'.c) =
          ((k ^ 2 : ℕ) : ℤ) * (M'.a * M'.d - M'.b * M'.c) := by push_cast; ring
      have h2 : ((k ^ 2 : ℕ) : ℤ) * ((m / k ^ 2 : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hm_eq
      rw [h1, hd_sub, h2]
    · rw [hdvd_content_iff]
      exact ⟨⟨M'.a, rfl⟩, ⟨M'.b, rfl⟩, ⟨M'.c, rfl⟩, ⟨M'.d, rfl⟩⟩
    · dsimp [M]
      simp [Int.mul_ediv_cancel_left _ hk_ne]

/-- Square-divisor Möbius sum `∑_{k² ∣ d} μ(k) = 1_{Squarefree d}` for `d ≥ 1`. -/
private lemma sqfree_moebius_sum {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ d.divisors.filter (fun k => k ^ 2 ∣ d), (ArithmeticFunction.moebius k : ℝ) =
      if Squarefree d then 1 else 0 := by
  have hz : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ n.divisors.filter (fun k => k ^ 2 ∣ n), ArithmeticFunction.moebius k =
        if Squarefree n then 1 else 0 := by
    intro n
    refine Nat.recOnPosPrimePosCoprime
      (motive := fun m => 1 ≤ m →
        ∑ k ∈ m.divisors.filter (fun k => k ^ 2 ∣ m), ArithmeticFunction.moebius k =
          if Squarefree m then 1 else 0)
      ?_ ?_ ?_ ?_ n
    · intro p k hp hk _
      rw [Nat.divisors_prime_pow hp, Finset.filter_map, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Function.comp_apply]
      rw [sum_filter]
      by_cases hk1 : k = 1
      · subst hk1
        rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_pow, pow_one]
        have hd0 : (1 : ℕ) ∣ p := one_dvd p
        have hd1 : ¬ (p ^ 2 ∣ p) := by
          intro h
          have hle := Nat.le_of_dvd hp.pos h
          nlinarith [hp.two_le]
        rw [ite_eq_left hd0, ite_eq_right hd1, ArithmeticFunction.moebius_apply_one,
          add_zero, ite_eq_left hp.squarefree]
      · have hk2 : 2 ≤ k := by omega
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
          intro j hj
          simp only [mem_insert, mem_singleton] at hj
          rw [mem_range]
          rcases hj with rfl | rfl <;> omega
        have hzero : ∀ j ∈ Finset.range (k + 1), j ∉ ({0, 1} : Finset ℕ) →
            (if (p ^ j) ^ 2 ∣ p ^ k then ArithmeticFunction.moebius (p ^ j) else 0) = 0 := by
          intro j _ hj_not
          simp only [mem_insert, mem_singleton, not_or] at hj_not
          rw [ArithmeticFunction.moebius_apply_prime_pow hp hj_not.1,
            ite_eq_right hj_not.2, ite_self]
        rw [← Finset.sum_subset hsub hzero, sum_pair (by decide : (0 : ℕ) ≠ 1)]
        have hd0 : (p ^ 0) ^ 2 ∣ p ^ k := by simp
        have hd1 : (p ^ 1) ^ 2 ∣ p ^ k := by rw [pow_one]; exact pow_dvd_pow p hk2
        have hnot_sf : ¬ Squarefree (p ^ k) := by
          intro hsf
          have hpp : p * p ∣ p ^ k := by rw [← sq]; exact pow_dvd_pow p hk2
          exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hpp))
        rw [ite_eq_left hd0, ite_eq_left hd1, pow_zero, pow_one,
          ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
          ite_eq_right hnot_sf]
        norm_num
    · intro h0; omega
    · intro _
      have h1 : (1 : ℕ).divisors.filter (fun k => k ^ 2 ∣ 1) = {1} := by decide
      rw [h1, sum_singleton, ArithmeticFunction.moebius_apply_one, ite_eq_left squarefree_one]
    · intro a b ha hb hcop iha ihb _
      let Sa := a.divisors.filter (fun k => k ^ 2 ∣ a)
      let Sb := b.divisors.filter (fun k => k ^ 2 ∣ b)
      let Sab := (a * b).divisors.filter (fun k => k ^ 2 ∣ a * b)
      have hbij : ∑ k ∈ Sab, ArithmeticFunction.moebius k =
          (∑ k₁ ∈ Sa, ArithmeticFunction.moebius k₁) *
            (∑ k₂ ∈ Sb, ArithmeticFunction.moebius k₂) := by
        rw [sum_mul_sum]
        have hprod_sum : (∑ k₁ ∈ Sa, ∑ k₂ ∈ Sb,
            ArithmeticFunction.moebius k₁ * ArithmeticFunction.moebius k₂) =
          ∑ p ∈ Sa ×ˢ Sb, ArithmeticFunction.moebius p.1 * ArithmeticFunction.moebius p.2 :=
          (sum_product (s := Sa) (t := Sb)
            (f := fun p => ArithmeticFunction.moebius p.1 * ArithmeticFunction.moebius p.2)).symm
        rw [hprod_sum]
        symm
        refine sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
        · rintro ⟨k₁, k₂⟩ hp
          obtain ⟨h1, h2⟩ := mem_product.mp hp
          obtain ⟨hd₁, hsq₁⟩ := mem_filter.mp h1
          obtain ⟨hd₂, hsq₂⟩ := mem_filter.mp h2
          refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul
              (Nat.dvd_of_mem_divisors hd₁) (Nat.dvd_of_mem_divisors hd₂), by positivity⟩,
            by rw [mul_pow]; exact mul_dvd_mul hsq₁ hsq₂⟩
        · rintro ⟨k₁, k₂⟩ hp ⟨k₁', k₂'⟩ hp' heq
          dsimp at heq
          obtain ⟨h1, h2⟩ := mem_product.mp hp
          obtain ⟨h1', h2'⟩ := mem_product.mp hp'
          have hk₁_a : k₁ ∣ a := Nat.dvd_of_mem_divisors (mem_filter.mp h1).1
          have hk₂_b : k₂ ∣ b := Nat.dvd_of_mem_divisors (mem_filter.mp h2).1
          have hk₁'_a : k₁' ∣ a := Nat.dvd_of_mem_divisors (mem_filter.mp h1').1
          have hk₂'_b : k₂' ∣ b := Nat.dvd_of_mem_divisors (mem_filter.mp h2').1
          have hgcd1 : Nat.gcd (k₁ * k₂) a = k₁ := by
            rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel k₁ (hcop.coprime_dvd_right hk₂_b).symm,
              Nat.gcd_eq_left hk₁_a]
          have hgcd2 : Nat.gcd (k₁' * k₂') a = k₁' := by
            rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel k₁' (hcop.coprime_dvd_right hk₂'_b).symm,
              Nat.gcd_eq_left hk₁'_a]
          have he1 : k₁ = k₁' := by rw [← hgcd1, heq, hgcd2]
          subst he1
          have hk₁_pos : 0 < k₁ := Nat.pos_of_mem_divisors (mem_filter.mp h1).1
          exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hk₁_pos heq)
        · intro k hk
          obtain ⟨hdk, hsqk⟩ := mem_filter.mp hk
          have hk_dvd : k ∣ a * b := Nat.dvd_of_mem_divisors hdk
          let k₁ := Nat.gcd k a
          have hk₁_k : k₁ ∣ k := Nat.gcd_dvd_left k a
          have hk₁_a : k₁ ∣ a := Nat.gcd_dvd_right k a
          have hk₁_pos : 0 < k₁ := Nat.gcd_pos_of_pos_right k (by omega)
          let k₂ := k / k₁
          have hk_eq : k₁ * k₂ = k := Nat.mul_div_cancel' hk₁_k
          let a' := a / k₁
          have ha_eq : k₁ * a' = a := Nat.mul_div_cancel' hk₁_a
          have hcop_k2a' : Nat.Coprime k₂ a' := by
            have := Nat.gcd_div hk₁_k hk₁_a
            rw [show Nat.gcd k a = k₁ from rfl, Nat.div_self hk₁_pos] at this
            exact this
          have hk₂_b : k₂ ∣ b := by
            have hmul_dvd : k₁ * k₂ ∣ k₁ * (a' * b) := by
              rw [hk_eq, ← mul_assoc, ha_eq]; exact hk_dvd
            exact hcop_k2a'.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hk₁_pos hmul_dvd)
          have hk₁_sq : k₁ ^ 2 ∣ a := by
            have hd1 : k₁ ^ 2 ∣ a * b := (pow_dvd_pow_of_dvd hk₁_k 2).trans hsqk
            exact ((hcop.coprime_dvd_left hk₁_a).pow_left 2).dvd_of_dvd_mul_right hd1
          have hk₂_sq : k₂ ^ 2 ∣ b := by
            have hk₂_k : k₂ ∣ k := ⟨k₁, by rw [← hk_eq, mul_comm]⟩
            have hd2 : k₂ ^ 2 ∣ b * a := by rw [mul_comm]; exact (pow_dvd_pow_of_dvd hk₂_k 2).trans hsqk
            exact ((hcop.symm.coprime_dvd_left hk₂_b).pow_left 2).dvd_of_dvd_mul_right hd2
          refine ⟨(k₁, k₂), mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk₁_a, by omega⟩, hk₁_sq⟩,
            mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk₂_b, by omega⟩, hk₂_sq⟩⟩, hk_eq⟩
        · rintro ⟨k₁, k₂⟩ hp
          obtain ⟨h1, h2⟩ := mem_product.mp hp
          have hk₁_a : k₁ ∣ a := Nat.dvd_of_mem_divisors (mem_filter.mp h1).1
          have hk₂_b : k₂ ∣ b := Nat.dvd_of_mem_divisors (mem_filter.mp h2).1
          exact (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
            ((hcop.coprime_dvd_left hk₁_a).coprime_dvd_right hk₂_b)).symm
      change ∑ k ∈ Sab, ArithmeticFunction.moebius k = _
      rw [hbij, iha ha.le, ihb hb.le]
      by_cases hsa : Squarefree a <;> by_cases hsb : Squarefree b <;>
        simp [Nat.squarefree_mul hcop, hsa, hsb]
  have hc := congrArg (Int.cast : ℤ → ℝ) (hz d hd)
  push_cast at hc
  by_cases hsf : Squarefree d <;> (simp [hsf] at hc ⊢; try exact hc)

/-- Finite Dirichlet convolution identity collapsing `(μ(k) / k²) * σ_{-1}(m / k²)` to
`∑_{d ∣ m, Squarefree d} (1 / d)`. -/
lemma dirichlet_sqfree_divisor_id {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ m.divisors.filter (fun k => k ^ 2 ∣ m),
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          (∑ g ∈ (m / k ^ 2).divisors, 1 / (g : ℝ)) =
      ∑ d ∈ m.divisors.filter Squarefree, 1 / (d : ℝ) := by
  -- Re-index pairs `(k, g)` with `k² ∣ m` and `g ∣ (m / k²)` to `(d, k)` with `d = k² * g ∣ m` and `k² ∣ d`!
  let LHS_pairs := (m.divisors.filter (fun k => k ^ 2 ∣ m)).sigma fun k => (m / k ^ 2).divisors
  let RHS_pairs := m.divisors.sigma fun d => d.divisors.filter (fun k => k ^ 2 ∣ d)
  have hrew_lhs :
      ∑ k ∈ m.divisors.filter (fun k => k ^ 2 ∣ m),
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
            (∑ g ∈ (m / k ^ 2).divisors, 1 / (g : ℝ)) =
        ∑ p ∈ LHS_pairs, ((ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 ^ 2 * p.2 : ℕ) : ℝ)) := by
    dsimp [LHS_pairs]
    rw [sum_sigma]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    push_cast; ring
  have hbij_pairs :
      ∑ p ∈ LHS_pairs, ((ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 ^ 2 * p.2 : ℕ) : ℝ)) =
        ∑ q ∈ RHS_pairs, (1 / (q.1 : ℝ)) * (ArithmeticFunction.moebius q.2 : ℝ) := by
    refine sum_bij (fun p _ => ⟨p.1 ^ 2 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, g⟩ hp
      obtain ⟨hk, hg⟩ := mem_sigma.mp hp
      obtain ⟨hk_div, hk_sq⟩ := mem_filter.mp hk
      have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk_div
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
      have hg_dvd : g ∣ m / k ^ 2 := Nat.dvd_of_mem_divisors hg
      have hd_dvd_m : k ^ 2 * g ∣ m := by
        obtain ⟨c, hc⟩ := hg_dvd
        refine ⟨c, ?_⟩
        calc m = k ^ 2 * (m / k ^ 2) := (Nat.mul_div_cancel' hk_sq).symm
          _ = k ^ 2 * (g * c) := by rw [hc]
          _ = (k ^ 2 * g) * c := by ring
      have hd_pos : 0 < k ^ 2 * g := by positivity
      have hk_dvd_d : k ∣ k ^ 2 * g := ⟨k * g, by ring⟩
      have hk_sq_d : k ^ 2 ∣ k ^ 2 * g := ⟨g, rfl⟩
      exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_m, by omega⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk_dvd_d, hd_pos.ne'⟩, hk_sq_d⟩⟩
    · rintro ⟨k₁, g₁⟩ hp₁ ⟨k₂, g₂⟩ _ he
      simp only [Sigma.mk.inj_iff] at he
      obtain ⟨hprod, hk_eq⟩ := he
      have hk_eq' : k₁ = k₂ := eq_of_heq hk_eq
      subst hk_eq'
      obtain ⟨hk₁, _⟩ := mem_sigma.mp hp₁
      have hk₁_pos : 0 < k₁ ^ 2 := pow_pos (Nat.pos_of_mem_divisors (mem_filter.mp hk₁).1) 2
      exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left hk₁_pos hprod))
    · rintro ⟨d, k⟩ hq
      obtain ⟨hd, hk⟩ := mem_sigma.mp hq
      obtain ⟨hk_div, hk_sq_d⟩ := mem_filter.mp hk
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk_div
      have hd_dvd_m : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hk_sq_m : k ^ 2 ∣ m := hk_sq_d.trans hd_dvd_m
      have hk_dvd_m : k ∣ m := (Nat.dvd_of_mem_divisors hk_div).trans hd_dvd_m
      let g := d / k ^ 2
      have hkg_eq : k ^ 2 * g = d := Nat.mul_div_cancel' hk_sq_d
      have hg_dvd_mk : g ∣ m / k ^ 2 := by
        obtain ⟨c, hc⟩ := hd_dvd_m
        have hm_eq : k ^ 2 * (m / k ^ 2) = k ^ 2 * (g * c) := by
          rw [Nat.mul_div_cancel' hk_sq_m, ← mul_assoc, hkg_eq, ← hc]
        exact ⟨c, Nat.eq_of_mul_eq_mul_left (pow_pos hk_pos 2) hm_eq⟩
      have hm_mk_ne : m / k ^ 2 ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hm hk_sq_m) (pow_pos hk_pos 2)).ne'
      refine ⟨⟨k, g⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk_dvd_m, by omega⟩, hk_sq_m⟩,
        Nat.mem_divisors.mpr ⟨hg_dvd_mk, hm_mk_ne⟩⟩, ?_⟩
      dsimp; rw [hkg_eq]
    · rintro ⟨k, g⟩ _
      dsimp; ring
  rw [hrew_lhs, hbij_pairs]
  dsimp [RHS_pairs]
  rw [sum_sigma]
  have hterm_d (d : ℕ) (hd : d ∈ m.divisors) :
      (∑ k ∈ d.divisors.filter (fun k => k ^ 2 ∣ d),
        (1 / (d : ℝ)) * (ArithmeticFunction.moebius k : ℝ)) =
      if Squarefree d then 1 / (d : ℝ) else 0 := by
    rw [← mul_sum, sqfree_moebius_sum (Nat.pos_of_mem_divisors hd)]
    by_cases hsf : Squarefree d <;> simp [hsf]
  rw [sum_congr rfl hterm_d, ← sum_filter]

/-- Uniform hyperbolic determinant asymptotic for primitive `2 × 2` matrices of height `≤ N`:
for all `m ≥ 1` and `N ≥ 1`, `primCount m N` matches
`(6 / π²) * archWeight(m / N²) * N² * ∑_{d ∣ m, Squarefree d} (1 / d)` within `O(N^{63/32})`. -/
theorem primCount_approx :
    ∃ C_prim : ℝ, 0 < C_prim ∧ ∀ {m N : ℕ}, 1 ≤ m → 1 ≤ N →
      |(primCount m N : ℝ) -
          (6 / Real.pi ^ 2) * archWeight ((m : ℝ) / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 *
            (∑ d ∈ m.divisors.filter Squarefree, 1 / (d : ℝ))| ≤
        C_prim * (N : ℝ) ^ (63 / 32 : ℝ) := by
  obtain ⟨C_all, hCall_pos, hCall⟩ := allCount_approx
  obtain ⟨C_d, hCd_pos, hCd⟩ := divisor_card_le_rpow (ε := (1 / 256 : ℝ)) (by norm_num)
  let D₀ : ℝ := 2 * C_d
  let L₀ : ℝ := 129
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
  let C_prim : ℝ := D₀ * (C_all + 1008 * L₀ + 16)
  refine ⟨C_prim, by dsimp [C_prim, L₀]; positivity, ?_⟩
  intro m N hm hN
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrpow_mono {a b : ℝ} (hab : a ≤ b) : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hN1_r hab
  -- Case 1: `m > 2 * N²`, where both `primCount m N = 0` and `archWeight(m / N²) = 0`!
  by_cases hm_big : 2 * N ^ 2 < m
  · have hprim0 : primCount m N = 0 := by
      unfold primCount primDetSet
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro M hbox ⟨_, hdet⟩
      have hle := Mat2.detNat_le_two_mul_sq (mem_boxMatrices.mp hbox)
      have hdn : M.detNat = m := by unfold Mat2.detNat; rw [hdet, Int.natAbs_natCast]
      omega
    have hlam_ge2 : 2 ≤ (m : ℝ) / (N : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : 2 * N ^ 2 ≤ m := by omega
      exact_mod_cast this
    rw [hprim0, Nat.cast_zero, archWeight_eq_zero_of_two_le hlam_ge2]
    simp only [mul_zero, zero_mul, sub_zero, abs_zero]
    have : 0 < C_prim := by dsimp [C_prim, L₀]; positivity
    positivity
  -- Case 2: `1 ≤ m ≤ 2 * N²`.
  have hm_le : m ≤ 2 * N ^ 2 := le_of_not_gt hm_big
  have hdiv_m : (m.divisors.card : ℝ) ≤ D₀ * (N : ℝ) ^ (1 / 128 : ℝ) := by
    have h1 := hCd m hm
    have hm_r : (m : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hm_le
    have h2_le : (2 : ℝ) ^ (1 / 256 : ℝ) ≤ 2 :=
      Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have hpow : (m : ℝ) ^ (1 / 256 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 128 : ℝ) := by
      calc (m : ℝ) ^ (1 / 256 : ℝ) ≤ (2 * (N : ℝ) ^ 2) ^ (1 / 256 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg m) hm_r (by norm_num)
        _ = (2 : ℝ) ^ (1 / 256 : ℝ) * ((N : ℝ) ^ 2) ^ (1 / 256 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * ((N : ℝ) ^ (2 : ℝ)) ^ (1 / 256 : ℝ) := by
            rw [Real.rpow_ofNat]; exact mul_le_mul_of_nonneg_right h2_le (by positivity)
        _ = 2 * (N : ℝ) ^ (1 / 128 : ℝ) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
    calc (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ (1 / 256 : ℝ) := h1
      _ ≤ C_d * (2 * (N : ℝ) ^ (1 / 128 : ℝ)) := mul_le_mul_of_nonneg_left hpow hCd_pos.le
      _ = D₀ * (N : ℝ) ^ (1 / 128 : ℝ) := by dsimp [D₀]; ring
  have hlog_N : 1 + Real.log (N : ℝ) ≤ L₀ * (N : ℝ) ^ (1 / 128 : ℝ) := by
    have hN_log := one_add_log_le_rpow (ε := (1 / 128 : ℝ)) (by norm_num) hN1_r
    have hcoef : (1 + 1 / (1 / 128 : ℝ)) = L₀ := by dsimp [L₀]; norm_num
    rwa [hcoef] at hN_log
  have hpi_ge6 : (6 : ℝ) ≤ Real.pi ^ 2 := by
    have hs := hasSum_zeta_two.summable.sum_le_tsum ({1} : Finset ℕ) (fun _ _ => by positivity)
    rw [hasSum_zeta_two.tsum_eq] at hs
    have h1 : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by simpa using hs
    linarith
  have h6pi_le1 : 6 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hpi_ge6
  let SqDiv := m.divisors.filter (fun k => k ^ 2 ∣ m)
  let lam : ℝ := (m : ℝ) / (N : ℝ) ^ 2
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
  have hlam_le2 : lam ≤ 2 := by
    dsimp [lam]; rw [div_le_iff₀ (by positivity)]; exact_mod_cast hm_le
  -- Express difference as a single sum over `k ∈ SqDiv`:
  have hdiff_sum :
      (primCount m N : ℝ) -
        (6 / Real.pi ^ 2) * archWeight lam * (N : ℝ) ^ 2 *
          (∑ d ∈ m.divisors.filter Squarefree, 1 / (d : ℝ)) =
      ∑ k ∈ SqDiv,
        (ArithmeticFunction.moebius k : ℝ) *
          ((allCount (m / k ^ 2) (N / k) : ℝ) -
            (6 / Real.pi ^ 2) * archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) *
              (∑ g ∈ (m / k ^ 2).divisors, 1 / (g : ℝ))) := by
    rw [primCount_eq_moebius_sum_allCount hm, ← dirichlet_sqfree_divisor_id hm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => by ring
  rw [hdiff_sum]
  -- Pointwise bound on each `k ∈ SqDiv`:
  have hk_bound (k : ℕ) (hk : k ∈ SqDiv) :
      |(ArithmeticFunction.moebius k : ℝ) *
          ((allCount (m / k ^ 2) (N / k) : ℝ) -
            (6 / Real.pi ^ 2) * archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) *
              (∑ g ∈ (m / k ^ 2).divisors, 1 / (g : ℝ)))| ≤
        (C_all + 1008 * L₀ + 16) * (N : ℝ) ^ (125 / 64 : ℝ) := by
    obtain ⟨hk_div, hk_sq⟩ := mem_filter.mp hk
    have hk1 : 1 ≤ k := Nat.pos_of_mem_divisors hk_div
    have hmu_le : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
      exact_mod_cast abs_moebius_le_one (n := k)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hmu_le).trans ?_
    let m_k : ℕ := m / k ^ 2
    have hmk_eq : k ^ 2 * m_k = m := Nat.mul_div_cancel' hk_sq
    have hmk1 : 1 ≤ m_k := Nat.div_pos (Nat.le_of_dvd hm hk_sq) (pow_pos hk1 2)
    by_cases hkN : k ≤ N
    · -- `1 ≤ k ≤ N`: `N_k := N / k ≥ 1`!
      let N_k : ℕ := N / k
      have hNk1 : 1 ≤ N_k := Nat.div_pos hkN hk1
      have hNk_le : N_k ≤ N := Nat.div_le_self N k
      have hNk_r : (N_k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNk_le
      have hNk_pos : (0 : ℝ) < (N_k : ℝ) := by exact_mod_cast hNk1
      have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      -- First piece: `allCount_approx` at `(m_k, N_k)`:
      have herr1 : |(allCount m_k N_k : ℝ) -
            (6 / Real.pi ^ 2) * archWeight ((m_k : ℝ) / (N_k : ℝ) ^ 2) * (N_k : ℝ) ^ 2 *
              (∑ g ∈ m_k.divisors, 1 / (g : ℝ))| ≤
          C_all * (N : ℝ) ^ (125 / 64 : ℝ) := by
        refine (hCall hmk1 hNk1).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hNk_pos.le hNk_r (by norm_num)) hCall_pos.le
      -- Second piece: scaling comparison between `(m_k, N_k)` and `(m, N)`!
      let l₂ : ℝ := (m_k : ℝ) / (N_k : ℝ) ^ 2
      have hNk_le_div : (N_k : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_r]
        have : N / k * k ≤ N := Nat.div_mul_le_self N k
        exact_mod_cast this
      have hdiv_lt_Nk1 : (N : ℝ) / (k : ℝ) < (N_k : ℝ) + 1 := by
        rw [div_lt_iff₀ hk_r]
        have hlt := Nat.lt_div_mul_add (a := N) (b := k) hk1
        have : N < (N_k + 1) * k := by dsimp [N_k]; linarith [Nat.add_mul (N / k) 1 k, one_mul k]
        exact_mod_cast this
      have hlam_mk : lam = (m_k : ℝ) / ((N : ℝ) / (k : ℝ)) ^ 2 := by
        dsimp [lam]
        have hm_r : (m : ℝ) = (k : ℝ) ^ 2 * (m_k : ℝ) := by exact_mod_cast hmk_eq.symm
        rw [hm_r]; field_simp [hk_r.ne', hN_pos.ne']
      have hl12 : lam ≤ l₂ := by
        rw [hlam_mk]; dsimp [l₂]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg m_k) (by positivity)
          (pow_le_pow_left₀ hNk_pos.le hNk_le_div 2)
      have hl_diff : l₂ - lam ≤ 6 / (N_k : ℝ) := by
        have hid : l₂ - lam = lam * ((((N : ℝ) / (k : ℝ)) ^ 2 - (N_k : ℝ) ^ 2) / (N_k : ℝ) ^ 2) := by
          rw [hlam_mk]; dsimp [l₂]
          field_simp [hNk_pos.ne', hk_r.ne', hN_pos.ne']
        rw [hid]
        have hsq_diff : ((N : ℝ) / (k : ℝ)) ^ 2 - (N_k : ℝ) ^ 2 ≤ 3 * (N_k : ℝ) := by
          have h1 : (1 : ℝ) ≤ (N_k : ℝ) := by exact_mod_cast hNk1
          nlinarith
        calc
          lam * ((((N : ℝ) / (k : ℝ)) ^ 2 - (N_k : ℝ) ^ 2) / (N_k : ℝ) ^ 2)
              ≤ 2 * ((3 * (N_k : ℝ)) / (N_k : ℝ) ^ 2) := by
                refine mul_le_mul hlam_le2
                  (div_le_div_of_nonneg_right hsq_diff (by positivity))
                  (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hNk_pos.le hNk_le_div 2)) (by positivity))
                  (by norm_num)
          _ = 6 / (N_k : ℝ) := by field_simp [hNk_pos.ne']; norm_num
      have hw_diff : |archWeight l₂ * (N_k : ℝ) ^ 2 - archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2)| ≤
          336 * (N : ℝ) ^ (5 / 3 : ℝ) := by
        have hsplit_w :
            archWeight l₂ * (N_k : ℝ) ^ 2 - archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) =
              -((archWeight lam - archWeight l₂) * (N_k : ℝ) ^ 2 +
                archWeight lam * (((N : ℝ) / (k : ℝ)) ^ 2 - (N_k : ℝ) ^ 2)) := by
          field_simp [hk_r.ne']; ring
        rw [hsplit_w, abs_neg]
        have hw_anti : 0 ≤ archWeight lam - archWeight l₂ :=
          sub_nonneg.mpr (archWeight_antitoneOn hlam_nn (hlam_nn.trans hl12) hl12)
        have hsq_nn : 0 ≤ ((N : ℝ) / (k : ℝ)) ^ 2 - (N_k : ℝ) ^ 2 :=
          sub_nonneg.mpr (pow_le_pow_left₀ hNk_pos.le hNk_le_div 2)
        rw [abs_of_nonneg (add_nonneg (mul_nonneg hw_anti (by positivity))
          (mul_nonneg (archWeight_nonneg hlam_nn) hsq_nn))]
        have hw_sub := archWeight_sub_le hlam_nn hl12
        have h6_pow : (6 : ℝ) ^ (1 / 3 : ℝ) ≤ 6 :=
          Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
        have hpart1 : (archWeight lam - archWeight l₂) * (N_k : ℝ) ^ 2 ≤
            288 * (N : ℝ) ^ (5 / 3 : ℝ) := by
          calc
            (archWeight lam - archWeight l₂) * (N_k : ℝ) ^ 2
                ≤ (48 * (l₂ - lam) ^ (1 / 3 : ℝ)) * (N_k : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hw_sub (by positivity)
            _ ≤ (48 * (6 / (N_k : ℝ)) ^ (1 / 3 : ℝ)) * (N_k : ℝ) ^ 2 := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (sub_nonneg.mpr hl12) hl_diff (by norm_num)) (by norm_num))
                    (by positivity)
            _ = 48 * (6 : ℝ) ^ (1 / 3 : ℝ) *
                  ((N_k : ℝ) ^ (2 : ℝ) / (N_k : ℝ) ^ (1 / 3 : ℝ)) := by
                  rw [Real.div_rpow (by norm_num) hNk_pos.le, Real.rpow_ofNat]; ring
            _ ≤ 48 * 6 * (N_k : ℝ) ^ (5 / 3 : ℝ) := by
                  rw [← Real.rpow_sub hNk_pos]
                  have : (2 : ℝ) - 1 / 3 = 5 / 3 := by norm_num
                  rw [this]
                  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ ≤ 288 * (N : ℝ) ^ (5 / 3 : ℝ) := by
                  have hpow := Real.rpow_le_rpow hNk_pos.le hNk_r (by norm_num : (0 : ℝ) ≤ 5 / 3)
                  linarith
        have hpart2 : archWeight lam * (((N : ℝ) / (k : ℝ)) ^ 2 - (N_k : ℝ) ^ 2) ≤
            48 * (N : ℝ) ^ (5 / 3 : ℝ) := by
          have hsq_diff : ((N : ℝ) / (k : ℝ)) ^ 2 - (N_k : ℝ) ^ 2 ≤ 3 * (N_k : ℝ) := by
            have h1 : (1 : ℝ) ≤ (N_k : ℝ) := by exact_mod_cast hNk1
            nlinarith
          calc
            archWeight lam * (((N : ℝ) / (k : ℝ)) ^ 2 - (N_k : ℝ) ^ 2)
                ≤ 16 * (3 * (N_k : ℝ)) :=
                  mul_le_mul (archWeight_le_sixteen hlam_nn) hsq_diff hsq_nn (by norm_num)
            _ ≤ 48 * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
            _ ≤ 48 * (N : ℝ) ^ (5 / 3 : ℝ) :=
                  mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num)) (by norm_num)
        linarith
      -- Bound `∑ g ∈ m_k.divisors, 1 / g ≤ 3 * L₀ * N^{1/128}`:
      have hdiv_inv_mk : ∑ g ∈ m_k.divisors, 1 / (g : ℝ) ≤ 3 * L₀ * (N : ℝ) ^ (1 / 128 : ℝ) := by
        have hsub : m_k.divisors ⊆ Finset.Icc 1 m_k := fun g hg =>
          mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg, Nat.le_of_dvd hmk1 (Nat.dvd_of_mem_divisors hg)⟩
        have h1 : ∑ g ∈ m_k.divisors, 1 / (g : ℝ) ≤ 1 + Real.log (m_k : ℝ) := by
          simp_rw [one_div]
          exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log m_k hmk1)
        have hmk_le : (m_k : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
          have : m_k ≤ 2 * N ^ 2 := (Nat.div_le_self m (k ^ 2)).trans hm_le
          exact_mod_cast this
        have hlog_mk : 1 + Real.log (m_k : ℝ) ≤ 3 * (1 + Real.log (N : ℝ)) := by
          have hl1 : Real.log (m_k : ℝ) ≤ Real.log (2 * (N : ℝ) ^ 2) :=
            Real.log_le_log (by exact_mod_cast hmk1) hmk_le
          have hl2 : Real.log (2 * (N : ℝ) ^ 2) = Real.log 2 + 2 * Real.log (N : ℝ) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
          have hl_two : Real.log 2 ≤ 1 :=
            (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          have hlN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_r
          linarith
        linarith [hlog_N]
      have herr2 :
          |(6 / Real.pi ^ 2) * archWeight l₂ * (N_k : ℝ) ^ 2 * (∑ g ∈ m_k.divisors, 1 / (g : ℝ)) -
            (6 / Real.pi ^ 2) * archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) *
              (∑ g ∈ m_k.divisors, 1 / (g : ℝ))| ≤
          1008 * L₀ * (N : ℝ) ^ (125 / 64 : ℝ) := by
        have hfact :
            (6 / Real.pi ^ 2) * archWeight l₂ * (N_k : ℝ) ^ 2 * (∑ g ∈ m_k.divisors, 1 / (g : ℝ)) -
              (6 / Real.pi ^ 2) * archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) *
                (∑ g ∈ m_k.divisors, 1 / (g : ℝ)) =
            (6 / Real.pi ^ 2) * (∑ g ∈ m_k.divisors, 1 / (g : ℝ)) *
              (archWeight l₂ * (N_k : ℝ) ^ 2 - archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2)) := by ring
        rw [hfact, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 / Real.pi ^ 2),
          abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
        calc
          (6 / Real.pi ^ 2) * (∑ g ∈ m_k.divisors, 1 / (g : ℝ)) *
              |archWeight l₂ * (N_k : ℝ) ^ 2 - archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2)|
              ≤ 1 * (3 * L₀ * (N : ℝ) ^ (1 / 128 : ℝ)) * (336 * (N : ℝ) ^ (5 / 3 : ℝ)) := by
                refine mul_le_mul (mul_le_mul h6pi_le1 hdiv_inv_mk
                  (sum_nonneg fun _ _ => by positivity) zero_le_one)
                  hw_diff (abs_nonneg _) (by dsimp [L₀]; positivity)
          _ = 1008 * L₀ * ((N : ℝ) ^ (1 / 128 : ℝ) * (N : ℝ) ^ (5 / 3 : ℝ)) := by ring
          _ = 1008 * L₀ * (N : ℝ) ^ (643 / 384 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
          _ ≤ 1008 * L₀ * (N : ℝ) ^ (125 / 64 : ℝ) :=
                mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num)) (by dsimp [L₀]; positivity)
      have htri :
          |(allCount m_k N_k : ℝ) -
              (6 / Real.pi ^ 2) * archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) *
                (∑ g ∈ m_k.divisors, 1 / (g : ℝ))| ≤
          |(allCount m_k N_k : ℝ) -
              (6 / Real.pi ^ 2) * archWeight l₂ * (N_k : ℝ) ^ 2 *
                (∑ g ∈ m_k.divisors, 1 / (g : ℝ))| +
          |(6 / Real.pi ^ 2) * archWeight l₂ * (N_k : ℝ) ^ 2 *
              (∑ g ∈ m_k.divisors, 1 / (g : ℝ)) -
            (6 / Real.pi ^ 2) * archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) *
              (∑ g ∈ m_k.divisors, 1 / (g : ℝ))| := by
        have : (allCount m_k N_k : ℝ) -
            (6 / Real.pi ^ 2) * archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) *
              (∑ g ∈ m_k.divisors, 1 / (g : ℝ)) =
          ((allCount m_k N_k : ℝ) -
            (6 / Real.pi ^ 2) * archWeight l₂ * (N_k : ℝ) ^ 2 *
              (∑ g ∈ m_k.divisors, 1 / (g : ℝ))) +
          ((6 / Real.pi ^ 2) * archWeight l₂ * (N_k : ℝ) ^ 2 *
              (∑ g ∈ m_k.divisors, 1 / (g : ℝ)) -
            (6 / Real.pi ^ 2) * archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) *
              (∑ g ∈ m_k.divisors, 1 / (g : ℝ))) := by ring
        rw [this]; exact abs_add_le _ _
      have h1_pow : (1 : ℝ) ≤ (N : ℝ) ^ (125 / 64 : ℝ) := Real.one_le_rpow hN1_r (by norm_num)
      linarith
    · -- `k > N`: `N / k = 0`, `allCount m_k 0 = 0`, and `m_k = 1`!
      have hk_gt : N < k := lt_of_not_ge hkN
      have hNk0 : N / k = 0 := Nat.div_eq_of_lt hk_gt
      have hall0 : allCount m_k 0 = 0 := by
        unfold allCount allDetSet
        rw [card_eq_zero, filter_eq_empty_iff]
        intro M hbox hdet
        have hle := Mat2.detNat_le_two_mul_sq (mem_boxMatrices.mp hbox)
        have hdn : M.detNat = m_k := by unfold Mat2.detNat; rw [hdet, Int.natAbs_natCast]
        omega
      have hmk_eq1 : m_k = 1 := by
        have hlt2 : k ^ 2 * m_k < k ^ 2 * 2 := by
          rw [hmk_eq]
          have : N + 1 ≤ k := by omega
          nlinarith
        have : m_k < 2 := Nat.lt_of_mul_lt_mul_left hlt2
        omega
      rw [hNk0]
      change |(allCount m_k 0 : ℝ) -
          (6 / Real.pi ^ 2) * archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) *
            (∑ g ∈ m_k.divisors, 1 / (g : ℝ))| ≤ _
      rw [hall0, hmk_eq1, Nat.cast_zero, zero_sub, abs_neg]
      have h1_div : ∑ g ∈ (1 : ℕ).divisors, 1 / (g : ℝ) = 1 := by simp
      rw [h1_div, mul_one]
      have hNk_sq_le1 : (N : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤ 1 := by
        have hkr : (N : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt
        rw [div_le_one (by positivity)]
        exact pow_le_pow_left₀ hN_pos.le hkr.le 2
      have hw16 : (6 / Real.pi ^ 2) * archWeight lam ≤ 16 := by
        calc (6 / Real.pi ^ 2) * archWeight lam ≤ 1 * 16 :=
              mul_le_mul h6pi_le1 (archWeight_le_sixteen hlam_nn) (archWeight_nonneg hlam_nn) zero_le_one
          _ = 16 := one_mul 16
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (archWeight_nonneg hlam_nn)) (by positivity))]
      have h16_le : (6 / Real.pi ^ 2) * archWeight lam * ((N : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤ 16 :=
        (mul_le_of_le_one_right (mul_nonneg (by positivity) (archWeight_nonneg hlam_nn)) hNk_sq_le1).trans hw16
      have h1_pow : (1 : ℝ) ≤ (N : ℝ) ^ (125 / 64 : ℝ) := Real.one_le_rpow hN1_r (by norm_num)
      have hCL_nn : 0 ≤ (C_all + 1008 * L₀) * (N : ℝ) ^ (125 / 64 : ℝ) := by
        dsimp [L₀]; positivity
      linarith
  -- Sum `hk_bound` over `k ∈ SqDiv` (`#SqDiv ≤ #m.divisors ≤ D₀ * N^{1/64}`):
  calc
    |∑ k ∈ SqDiv, _|
        ≤ ∑ _k ∈ SqDiv, ((C_all + 1008 * L₀ + 16) * (N : ℝ) ^ (125 / 64 : ℝ)) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum hk_bound)
    _ = (#SqDiv : ℝ) * ((C_all + 1008 * L₀ + 16) * (N : ℝ) ^ (125 / 64 : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ (D₀ * (N : ℝ) ^ (1 / 64 : ℝ)) * ((C_all + 1008 * L₀ + 16) * (N : ℝ) ^ (125 / 64 : ℝ)) := by
          have hc : (#SqDiv : ℝ) ≤ (m.divisors.card : ℝ) := by
            exact_mod_cast card_filter_le m.divisors (fun k => k ^ 2 ∣ m)
          have hd := (hc.trans hdiv_m).trans
            (mul_le_mul_of_nonneg_left (hrpow_mono (by norm_num : (1 / 128 : ℝ) ≤ 1 / 64)) hD₀_pos.le)
          exact mul_le_mul_of_nonneg_right hd (by dsimp [L₀]; positivity)
    _ = C_prim * ((N : ℝ) ^ (1 / 64 : ℝ) * (N : ℝ) ^ (125 / 64 : ℝ)) := by
          dsimp [C_prim]; ring
    _ = C_prim * (N : ℝ) ^ (63 / 32 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num

end RankOneWonderfulCampana
