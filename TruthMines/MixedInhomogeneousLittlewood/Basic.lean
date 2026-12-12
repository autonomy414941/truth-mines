/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Pseudo-Absolute Values and the Universal Khintchine–Minkowski `1/4` Upper Bound

Foundational definitions and universal upper bounds for the **Mixed Inhomogeneous Littlewood
Conjecture** of Sam Chow and Owen Jones, *A note on the `p`-adic inhomogeneous Littlewood
conjecture* (`arXiv:2610.15809v1`, October 11, 2026, Section 3.2, Conjecture 3.1):

1. **Distance to the Nearest Integer (`distInt`)**:
   Defined via `|x - round x|` and proved equal to `sInf (Set.range fun m : ℤ => |x - (m : ℝ)|)`
   (`distInt_eq_csInf`), with periodicity, symmetry, and `1`-Lipschitz bounds.
2. **`𝒟`-Adic Pseudo-Absolute Value (`IsDividingSeq`, `pseudoAbs`)**:
   For any strictly increasing sequence `d : ℕ → ℕ` of positive integers satisfying
   `∀ ℓ, d ℓ ∣ d (ℓ + 1)`, `pseudoAbs d m` implements `|m|_𝒟 = min { d_ℓ⁻¹ : d_ℓ ∣ m }`
   (defaulting to `1` when `d 0 ∤ m` and `0` at `m = 0`), with exact `sInf` equivalence
   (`IsDividingSeq.pseudoAbs_eq_csInf_insert`, `IsDividingSeq.pseudoAbs_eq_csInf_of_dvd`) and
   unique maximal-level dichotomy (`IsDividingSeq.maxDivisor_dichotomy`).
3. **Universal Khintchine–Minkowski `1/4` Upper Bound
   (`mixed_inhomogeneous_two_sided_exists_lt_one_fourth_add`,
   `mixed_inhomogeneous_two_sided_liminf_le_one_fourth`)**:
   For every irrational `α : ℝ`, every dividing sequence `d : ℕ → ℕ`, every integer shift
   `n₀ : ℤ`, and every non-grid target `γ : ℝ` (`∀ a b : ℤ, γ ≠ a * α + b`), infinitely many
   integers `n : ℤ` with arbitrarily large `|n|` satisfy
   `|n| * |n - n₀|_𝒟 * ‖n * α - γ‖ < 1 / 4 + ε`.
-/

set_option autoImplicit false

namespace TruthMines.MixedInhomogeneousLittlewood

open Finset Filter

/-! ## Section 1: Distance to the Nearest Integer -/

/-- Distance from a real number `x` to the nearest integer `‖x‖ = min_{m ∈ ℤ} |x - m|`. -/
noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x :=
  abs_nonneg _

theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 :=
  abs_sub_round x

theorem exists_int_distInt_eq (x : ℝ) : ∃ m : ℤ, distInt x = |x - (m : ℝ)| :=
  ⟨round x, rfl⟩

theorem distInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distInt x ≤ |x - (m : ℝ)| := by
  unfold distInt
  have hround : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have h1 : -(1 / 2 : ℝ) ≤ x - (round x : ℝ) ∧ x - (round x : ℝ) ≤ 1 / 2 :=
    abs_le.mp hround
  rcases lt_trichotomy m (round x) with hlt | rfl | hgt
  · have hm : (m : ℝ) + 1 ≤ (round x : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hpos : 1 / 2 ≤ x - (m : ℝ) := by linarith
    have habs : |x - (m : ℝ)| = x - (m : ℝ) := abs_of_nonneg (by linarith)
    linarith
  · exact le_rfl
  · have hm : (round x : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hneg : x - (m : ℝ) ≤ -(1 / 2 : ℝ) := by linarith
    have habs : |x - (m : ℝ)| = (m : ℝ) - x := by
      rw [← abs_neg, neg_sub]
      exact abs_of_nonneg (by linarith)
    linarith

theorem distInt_eq_csInf (x : ℝ) :
    distInt x = sInf (Set.range fun m : ℤ => |x - (m : ℝ)|) := by
  apply le_antisymm
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨m, rfl⟩
    exact distInt_le_abs_sub_int x m
  · exact csInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩ ⟨round x, rfl⟩

@[simp]
theorem distInt_intCast (m : ℤ) : distInt (m : ℝ) = 0 := by
  apply le_antisymm _ (distInt_nonneg _)
  simpa using distInt_le_abs_sub_int (m : ℝ) m

theorem distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℤ)) = distInt x := by
  apply le_antisymm
  · calc
      distInt (x + (k : ℤ)) ≤ |(x + (k : ℤ)) - ((round x + k : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int (x + (k : ℤ)) (round x + k)
      _ = distInt x := by unfold distInt; push_cast; ring_nf
  · calc
      distInt x = distInt ((x + (k : ℤ)) + ((-k : ℤ) : ℝ)) := by push_cast; ring_nf
      _ ≤ |((x + (k : ℤ)) + ((-k : ℤ) : ℝ)) - ((round (x + (k : ℤ)) - k : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int _ (round (x + (k : ℤ)) - k)
      _ = distInt (x + (k : ℤ)) := by unfold distInt; push_cast; ring_nf

theorem distInt_sub_int (x : ℝ) (k : ℤ) : distInt (x - (k : ℤ)) = distInt x := by
  have h : x - (k : ℤ) = x + ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [h, distInt_add_int]

@[simp]
theorem distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · calc
      distInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distInt_le_abs_sub_int (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distInt x := abs_neg _
  · calc
      distInt x = distInt (-(-x)) := by rw [neg_neg]
      _ ≤ |-(-x) - ((-round (-x) : ℤ) : ℝ)| := distInt_le_abs_sub_int (-(-x)) (-round (-x))
      _ = |(-(-x - (round (-x) : ℝ)))| := by push_cast; ring_nf
      _ = distInt (-x) := abs_neg _

theorem distInt_neg_sub_half (x : ℝ) : distInt (-x - 1 / 2) = distInt (x - 1 / 2) := by
  have h : -x - (1 / 2 : ℝ) = -(x - 1 / 2) - ((1 : ℤ) : ℝ) := by push_cast; ring
  rw [h, distInt_sub_int, distInt_neg]

theorem abs_distInt_sub_distInt_le (x y : ℝ) : |distInt x - distInt y| ≤ |x - y| := by
  rw [abs_sub_le_iff]
  constructor
  · have h := distInt_le_abs_sub_int x (round y)
    have htri : |x - (round y : ℝ)| ≤ |x - y| + |y - (round y : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - (round y : ℝ))
    unfold distInt at *
    linarith
  · have h := distInt_le_abs_sub_int y (round x)
    have htri : |y - (round x : ℝ)| ≤ |y - x| + |x - (round x : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (y - x) (x - (round x : ℝ))
    rw [abs_sub_comm y x] at htri
    unfold distInt at *
    linarith

theorem distInt_eq_zero_iff (x : ℝ) : distInt x = 0 ↔ ∃ m : ℤ, x = (m : ℝ) := by
  constructor
  · intro h
    refine ⟨round x, ?_⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  · rintro ⟨m, rfl⟩
    exact distInt_intCast m

theorem distInt_pos_iff (x : ℝ) : 0 < distInt x ↔ ∀ m : ℤ, x ≠ (m : ℝ) := by
  rw [lt_iff_le_and_ne]
  simp [distInt_nonneg, eq_comm (a := (0 : ℝ)), distInt_eq_zero_iff]

/-! ## Section 2: Dividing Sequences and `𝒟`-Adic Pseudo-Absolute Values -/

/-- A sequence `d : ℕ → ℕ` is a **dividing sequence** (`𝒟 = (d_ℓ)` in Chow and Jones,
`arXiv:2610.15809v1`, Section 3.2) if it consists of strictly increasing positive integers
with `d ℓ ∣ d (ℓ + 1)` for every `ℓ : ℕ`. -/
def IsDividingSeq (d : ℕ → ℕ) : Prop :=
  (∀ ℓ : ℕ, 0 < d ℓ) ∧ StrictMono d ∧ (∀ ℓ : ℕ, d ℓ ∣ d (ℓ + 1))

theorem IsDividingSeq.pos {d : ℕ → ℕ} (hd : IsDividingSeq d) (ℓ : ℕ) : 0 < d ℓ :=
  hd.1 ℓ

theorem IsDividingSeq.one_le {d : ℕ → ℕ} (hd : IsDividingSeq d) (ℓ : ℕ) : 1 ≤ d ℓ :=
  hd.1 ℓ

theorem IsDividingSeq.strictMono {d : ℕ → ℕ} (hd : IsDividingSeq d) : StrictMono d :=
  hd.2.1

theorem IsDividingSeq.dvd_succ {d : ℕ → ℕ} (hd : IsDividingSeq d) (ℓ : ℕ) :
    d ℓ ∣ d (ℓ + 1) :=
  hd.2.2 ℓ

theorem IsDividingSeq.dvd_of_le {d : ℕ → ℕ} (hd : IsDividingSeq d) {i j : ℕ} (hij : i ≤ j) :
    d i ∣ d j := by
  induction hij with
  | refl => exact dvd_rfl
  | @step k _ ih => exact dvd_trans ih (hd.dvd_succ k)

theorem IsDividingSeq.add_one_le {d : ℕ → ℕ} (hd : IsDividingSeq d) (ℓ : ℕ) :
    ℓ + 1 ≤ d ℓ := by
  induction ℓ with
  | zero => exact hd.one_le 0
  | succ k ih =>
    have hlt : d k < d (k + 1) := hd.strictMono (Nat.lt_succ_self k)
    omega

theorem IsDividingSeq.index_le_natAbs_of_dvd {d : ℕ → ℕ} (hd : IsDividingSeq d) {m : ℤ}
    (hm : m ≠ 0) {ℓ : ℕ} (hdvd : (d ℓ : ℤ) ∣ m) : ℓ < m.natAbs + 1 := by
  have hnat : d ℓ ∣ m.natAbs := Int.natCast_dvd.mp hdvd
  have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hle : d ℓ ≤ m.natAbs := Nat.le_of_dvd hpos hnat
  have hidx : ℓ + 1 ≤ d ℓ := hd.add_one_le ℓ
  omega

/-- Finite candidate index set `{ℓ ≤ |m| : d ℓ ∣ m}` capturing all dividing levels when `m ≠ 0`. -/
def divIndices (d : ℕ → ℕ) (m : ℤ) : Finset ℕ :=
  (Finset.range (m.natAbs + 1)).filter (fun ℓ => ((d ℓ : ℤ) ∣ m))

theorem mem_divIndices_iff {d : ℕ → ℕ} (hd : IsDividingSeq d) {m : ℤ} (hm : m ≠ 0) (ℓ : ℕ) :
    ℓ ∈ divIndices d m ↔ ((d ℓ : ℤ) ∣ m) := by
  simp only [divIndices, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hd.index_le_natAbs_of_dvd hm h, h⟩⟩

/-- Maximal divisor `d_ℓ` of `m` from `d` (returning `1` if `m ≠ 0` and no `d_ℓ` divides `m`,
and `0` if `m = 0`). -/
def maxDivisor (d : ℕ → ℕ) (m : ℤ) : ℕ :=
  if m = 0 then 0
  else if h : (divIndices d m).Nonempty then d ((divIndices d m).max' h)
  else 1

/-- The `𝒟`-adic pseudo-absolute value `|m|_𝒟 = min ({1} ∪ {d_ℓ⁻¹ : d_ℓ ∣ m})` for `m ≠ 0`,
with `|0|_𝒟 = 0` (Chow and Jones, `arXiv:2610.15809v1`, Section 3.2). -/
noncomputable def pseudoAbs (d : ℕ → ℕ) (m : ℤ) : ℝ :=
  if m = 0 then 0 else ((maxDivisor d m : ℝ))⁻¹

@[simp]
theorem pseudoAbs_zero (d : ℕ → ℕ) : pseudoAbs d 0 = 0 := by
  simp [pseudoAbs]

theorem IsDividingSeq.maxDivisor_pos {d : ℕ → ℕ} (hd : IsDividingSeq d) {m : ℤ} (hm : m ≠ 0) :
    0 < maxDivisor d m := by
  unfold maxDivisor
  simp only [hm, ↓reduceIte]
  split_ifs with h
  · exact hd.pos _
  · exact Nat.zero_lt_one

theorem IsDividingSeq.one_le_maxDivisor {d : ℕ → ℕ} (hd : IsDividingSeq d) {m : ℤ} (hm : m ≠ 0) :
    1 ≤ maxDivisor d m :=
  hd.maxDivisor_pos hm

theorem IsDividingSeq.maxDivisor_dvd {d : ℕ → ℕ} (hd : IsDividingSeq d) (m : ℤ) :
    (maxDivisor d m : ℤ) ∣ m := by
  by_cases hm : m = 0
  · subst hm; simp [maxDivisor]
  · unfold maxDivisor
    simp only [hm, ↓reduceIte]
    split_ifs with h
    · have hmem : (divIndices d m).max' h ∈ divIndices d m := Finset.max'_mem _ h
      exact (mem_divIndices_iff hd hm _).mp hmem
    · exact one_dvd m

/-- **Maximal-Level Dichotomy**: For every `m ≠ 0`, either `d 0 ∤ m` and `maxDivisor d m = 1`,
or there is a unique level `ℓ` with `d ℓ ∣ m`, `d (ℓ + 1) ∤ m`, and `maxDivisor d m = d ℓ`. -/
theorem IsDividingSeq.maxDivisor_dichotomy {d : ℕ → ℕ} (hd : IsDividingSeq d) {m : ℤ}
    (hm : m ≠ 0) :
    (¬ ((d 0 : ℤ) ∣ m) ∧ maxDivisor d m = 1 ∧ pseudoAbs d m = 1) ∨
      ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ m) ∧ ¬ ((d (ℓ + 1) : ℤ) ∣ m) ∧
        maxDivisor d m = d ℓ ∧ pseudoAbs d m = ((d ℓ : ℝ))⁻¹ := by
  by_cases h : (divIndices d m).Nonempty
  · right
    let ℓ := (divIndices d m).max' h
    refine ⟨ℓ, ?_, ?_, ?_, ?_⟩
    · exact (mem_divIndices_iff hd hm ℓ).mp (Finset.max'_mem _ h)
    · intro hnext
      have hmem : ℓ + 1 ∈ divIndices d m := (mem_divIndices_iff hd hm (ℓ + 1)).mpr hnext
      have hle : ℓ + 1 ≤ ℓ := Finset.le_max' _ (ℓ + 1) hmem
      omega
    · simp [maxDivisor, hm, h, ℓ]
    · simp [pseudoAbs, maxDivisor, hm, h, ℓ]
  · left
    have hnot : ¬ ((d 0 : ℤ) ∣ m) := by
      intro hd0
      exact h ⟨0, (mem_divIndices_iff hd hm 0).mpr hd0⟩
    refine ⟨hnot, by simp [maxDivisor, hm, h], by simp [pseudoAbs, maxDivisor, hm, h]⟩

theorem IsDividingSeq.pseudoAbs_nonneg {d : ℕ → ℕ} (_hd : IsDividingSeq d) (m : ℤ) :
    0 ≤ pseudoAbs d m := by
  unfold pseudoAbs
  split_ifs
  · exact le_rfl
  · positivity

theorem IsDividingSeq.pseudoAbs_le_one {d : ℕ → ℕ} (hd : IsDividingSeq d) (m : ℤ) :
    pseudoAbs d m ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm]
  · unfold pseudoAbs
    simp only [hm, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ (maxDivisor d m : ℝ) := by exact_mod_cast hd.one_le_maxDivisor hm
    exact inv_le_one_of_one_le₀ h1

@[simp]
theorem pseudoAbs_neg (d : ℕ → ℕ) (m : ℤ) : pseudoAbs d (-m) = pseudoAbs d m := by
  by_cases hm : m = 0
  · simp [hm]
  · have hidx : divIndices d (-m) = divIndices d m := by
      ext ℓ
      simp [divIndices, Int.natAbs_neg, dvd_neg]
    simp [pseudoAbs, maxDivisor, neg_eq_zero, hm, hidx]

/-- Exact equivalence with `sInf ({1} ∪ {d_ℓ⁻¹ : d_ℓ ∣ m})` for all `m ≠ 0`. -/
theorem IsDividingSeq.pseudoAbs_eq_csInf_insert {d : ℕ → ℕ} (hd : IsDividingSeq d) {m : ℤ}
    (hm : m ≠ 0) :
    pseudoAbs d m = sInf (insert (1 : ℝ) { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ m) ∧ x = (d ℓ : ℝ)⁻¹ }) := by
  let S : Set ℝ := insert (1 : ℝ) { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ m) ∧ x = (d ℓ : ℝ)⁻¹ }
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro x (rfl | ⟨ℓ, _, rfl⟩)
    · norm_num
    · positivity
  apply le_antisymm
  · apply le_csInf (Set.insert_nonempty 1 _)
    rintro x (rfl | ⟨ℓ, hdvd, rfl⟩)
    · exact hd.pseudoAbs_le_one m
    · have hmem : ℓ ∈ divIndices d m := (mem_divIndices_iff hd hm ℓ).mpr hdvd
      have hne : (divIndices d m).Nonempty := ⟨ℓ, hmem⟩
      have hle_idx : ℓ ≤ (divIndices d m).max' hne := Finset.le_max' _ ℓ hmem
      have hle_d : (d ℓ : ℝ) ≤ (d ((divIndices d m).max' hne) : ℝ) := by
        exact_mod_cast hd.strictMono.monotone hle_idx
      have hpos : (0 : ℝ) < (d ℓ : ℝ) := by exact_mod_cast hd.pos ℓ
      unfold pseudoAbs maxDivisor
      simp only [hm, hne, ↓reduceIte, ↓reduceDIte]
      exact inv_anti₀ hpos hle_d
  · apply csInf_le hbdd
    rcases hd.maxDivisor_dichotomy hm with ⟨_, _, hp⟩ | ⟨ℓ, hdvd, _, _, hp⟩
    · rw [hp]; exact Set.mem_insert 1 _
    · rw [hp]; exact Set.mem_insert_of_mem 1 ⟨ℓ, hdvd, rfl⟩

/-- Exact equivalence with Chow and Jones's `min {d_ℓ⁻¹ : d_ℓ ∣ m}` whenever at least one `d_ℓ`
divides `m` (in particular for every `m ≠ 0` when `d 0 = 1`, or whenever `d 0 ∣ m`). -/
theorem IsDividingSeq.pseudoAbs_eq_csInf_of_dvd {d : ℕ → ℕ} (hd : IsDividingSeq d) {m : ℤ}
    (hm : m ≠ 0) (hd0 : (d 0 : ℤ) ∣ m) :
    pseudoAbs d m = sInf { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ m) ∧ x = (d ℓ : ℝ)⁻¹ } := by
  let S₀ : Set ℝ := { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ m) ∧ x = (d ℓ : ℝ)⁻¹ }
  have hbdd : BddBelow S₀ := ⟨0, by rintro _ ⟨ℓ, _, rfl⟩; positivity⟩
  have hSne : S₀.Nonempty := ⟨(d 0 : ℝ)⁻¹, ⟨0, hd0, rfl⟩⟩
  have hmem0 : 0 ∈ divIndices d m := (mem_divIndices_iff hd hm 0).mpr hd0
  have hne : (divIndices d m).Nonempty := ⟨0, hmem0⟩
  apply le_antisymm
  · apply le_csInf hSne
    rintro _ ⟨ℓ, hdvd, rfl⟩
    have hmem : ℓ ∈ divIndices d m := (mem_divIndices_iff hd hm ℓ).mpr hdvd
    have hle_idx : ℓ ≤ (divIndices d m).max' hne := Finset.le_max' _ ℓ hmem
    have hle_d : (d ℓ : ℝ) ≤ (d ((divIndices d m).max' hne) : ℝ) := by
      exact_mod_cast hd.strictMono.monotone hle_idx
    have hpos : (0 : ℝ) < (d ℓ : ℝ) := by exact_mod_cast hd.pos ℓ
    unfold pseudoAbs maxDivisor
    simp only [hm, hne, ↓reduceIte, ↓reduceDIte]
    exact inv_anti₀ hpos hle_d
  · apply csInf_le hbdd
    let ℓ := (divIndices d m).max' hne
    have hdvd : (d ℓ : ℤ) ∣ m := (mem_divIndices_iff hd hm ℓ).mp (Finset.max'_mem _ hne)
    refine ⟨ℓ, hdvd, ?_⟩
    unfold pseudoAbs maxDivisor
    simp [hm, hne, ℓ]

/-! ## Section 3: Universal Khintchine–Minkowski `1/4` Upper Bound -/

/-- Helper identity `|(z : ℝ)| = (z.natAbs : ℝ)`. -/
theorem abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp [Int.negSucc_eq]

/-- Elementary minimax lemma underlying Khintchine's `1/4` inhomogeneous approximation bound:
for `x ∈ [0, 1/2]`, `t ∈ [0, 1]`, and `y ∈ [0, 1/2]`,
`min (x * (x * t + y)) ((1 - x) * |(1 - x) * t - y|) ≤ 1 / 4`. -/
theorem khintchine_minimax_le_one_fourth {x t y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    min (x * (x * t + y)) ((1 - x) * |(1 - x) * t - y|) ≤ 1 / 4 := by
  by_cases hcmp : (1 - x) * t ≤ y
  · have habs : |(1 - x) * t - y| = y - (1 - x) * t := by
      rw [← abs_neg, neg_sub]
      exact abs_of_nonneg (by linarith)
    rw [habs]
    by_contra hgt
    push Not at hgt
    have hv1 : 1 / 4 < x * (x * t + y) := (lt_min_iff.mp hgt).1
    have hv2 : 1 / 4 < (1 - x) * (y - (1 - x) * t) := (lt_min_iff.mp hgt).2
    have hw :
        (1 / 4 : ℝ) * ((1 - x) ^ 2 + x ^ 2) <
          (1 - x) ^ 2 * (x * (x * t + y)) + x ^ 2 * ((1 - x) * (y - (1 - x) * t)) := by
      have h1mx : 0 < 1 - x := by linarith
      have hpos1 : 0 < (1 - x) ^ 2 := sq_pos_of_pos h1mx
      have hpos2 : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    have hid :
        (1 - x) ^ 2 * (x * (x * t + y)) + x ^ 2 * ((1 - x) * (y - (1 - x) * t)) =
          x * (1 - x) * y := by
      ring
    rw [hid] at hw
    have hsq : 0 ≤ (1 - 2 * x) ^ 2 := sq_nonneg (1 - 2 * x)
    nlinarith
  · push Not at hcmp
    have habs : |(1 - x) * t - y| = (1 - x) * t - y := abs_of_nonneg (by linarith)
    rw [habs]
    by_contra hgt
    push Not at hgt
    have hv1 : 1 / 4 < x * (x * t + y) := (lt_min_iff.mp hgt).1
    have hv2 : 1 / 4 < (1 - x) * ((1 - x) * t - y) := (lt_min_iff.mp hgt).2
    have hw :
        (1 / 4 : ℝ) * ((1 - x) + x) <
          (1 - x) * (x * (x * t + y)) + x * ((1 - x) * ((1 - x) * t - y)) := by
      nlinarith
    have hid :
        (1 - x) * (x * (x * t + y)) + x * ((1 - x) * ((1 - x) * t - y)) =
          x * (1 - x) * t := by
      ring
    rw [hid] at hw
    have hsq : 0 ≤ (1 - 2 * x) ^ 2 := sq_nonneg (1 - 2 * x)
    nlinarith

/-- Signed two-choice corollary of `khintchine_minimax_le_one_fourth` for `|σ| = 1`,
`x ∈ [0, 1/2]`, `|θ₀| ≤ 1`, and `|η₀| ≤ 1/2`. -/
theorem signed_minimax_le_one_fourth {σ x θ₀ η₀ : ℝ}
    (hσ : |σ| = 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (ht1 : |θ₀| ≤ 1) (hy1 : |η₀| ≤ 1 / 2) :
    min (x * |σ * x * θ₀ - η₀|) ((1 - x) * |σ * (1 - x) * θ₀ + η₀|) ≤ 1 / 4 := by
  by_cases hsign : 0 ≤ (σ * θ₀) * η₀
  · have hcancel : |σ * x * θ₀ - η₀| ≤ 1 / 2 := by
      have h1 : |σ * x * θ₀| = x * |θ₀| := by
        rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg hx0]
      have h1_le : |σ * x * θ₀| ≤ 1 / 2 := by
        rw [h1]
        have ht0 : 0 ≤ |θ₀| := abs_nonneg θ₀
        nlinarith
      by_cases hηz : η₀ = 0
      · simpa [hηz] using h1_le
      · rw [abs_le]
        rcases lt_or_gt_of_ne hηz with hη0_neg | hη0_pos
        · have hστ_np : σ * x * θ₀ ≤ 0 := by
            have hστ0 : σ * θ₀ ≤ 0 := nonpos_of_mul_nonneg_left hsign hη0_neg
            have : σ * x * θ₀ = x * (σ * θ₀) := by ring
            rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hx0 hστ0
          have h1b := (abs_le.mp h1_le).1
          have hη0_le : η₀ ≤ 0 := le_of_lt hη0_neg
          have hη_abs : |η₀| = -η₀ := abs_of_neg hη0_neg
          have hη_ge : -(1 / 2 : ℝ) ≤ η₀ := by linarith
          constructor <;> linarith
        · have hστ_nn : 0 ≤ σ * x * θ₀ := by
            have hστ0 : 0 ≤ σ * θ₀ := nonneg_of_mul_nonneg_left hsign hη0_pos
            have : σ * x * θ₀ = x * (σ * θ₀) := by ring
            rw [this]; exact mul_nonneg hx0 hστ0
          have h1b := (abs_le.mp h1_le).2
          have hη0_nn : 0 ≤ η₀ := le_of_lt hη0_pos
          have hη_abs : |η₀| = η₀ := abs_of_pos hη0_pos
          have hη_le : η₀ ≤ 1 / 2 := by linarith
          constructor <;> linarith
    have hnn : 0 ≤ |σ * x * θ₀ - η₀| := abs_nonneg _
    exact le_trans (min_le_left _ _) (by nlinarith)
  · push Not at hsign
    have heq1 : |σ * x * θ₀ - η₀| = x * |θ₀| + |η₀| := by
      rcases lt_trichotomy η₀ 0 with hη_neg | hη_zero | hη_pos
      · have hστ_pos : 0 < σ * θ₀ := pos_of_mul_neg_left hsign (le_of_lt hη_neg)
        have h1 : |θ₀| = σ * θ₀ := by
          have : |σ * θ₀| = |θ₀| := by rw [abs_mul, hσ, one_mul]
          rw [← this, abs_of_pos hστ_pos]
        have h2 : |η₀| = -η₀ := abs_of_neg hη_neg
        have h3 : 0 ≤ σ * x * θ₀ - η₀ := by
          have : σ * x * θ₀ = x * (σ * θ₀) := by ring
          nlinarith
        rw [abs_of_nonneg h3, h1, h2]; ring
      · exfalso; rw [hη_zero, mul_zero] at hsign; exact lt_irrefl 0 hsign
      · have hστ_neg : σ * θ₀ < 0 := neg_of_mul_neg_left hsign (le_of_lt hη_pos)
        have h1 : |θ₀| = -(σ * θ₀) := by
          have : |σ * θ₀| = |θ₀| := by rw [abs_mul, hσ, one_mul]
          rw [← this, abs_of_neg hστ_neg]
        have h2 : |η₀| = η₀ := abs_of_pos hη_pos
        have h3 : σ * x * θ₀ - η₀ ≤ 0 := by
          have : σ * x * θ₀ = x * (σ * θ₀) := by ring
          nlinarith
        rw [abs_of_nonpos h3, h1, h2]; ring
    have heq2 : |σ * (1 - x) * θ₀ + η₀| = abs ((1 - x) * |θ₀| - |η₀|) := by
      rcases lt_trichotomy η₀ 0 with hη_neg | hη_zero | hη_pos
      · have hστ_pos : 0 < σ * θ₀ := pos_of_mul_neg_left hsign (le_of_lt hη_neg)
        have h1 : |θ₀| = σ * θ₀ := by
          have : |σ * θ₀| = |θ₀| := by rw [abs_mul, hσ, one_mul]
          rw [← this, abs_of_pos hστ_pos]
        have h2 : |η₀| = -η₀ := abs_of_neg hη_neg
        rw [h1, h2]
        congr 1; ring
      · exfalso; rw [hη_zero, mul_zero] at hsign; exact lt_irrefl 0 hsign
      · have hστ_neg : σ * θ₀ < 0 := neg_of_mul_neg_left hsign (le_of_lt hη_pos)
        have h1 : |θ₀| = -(σ * θ₀) := by
          have : |σ * θ₀| = |θ₀| := by rw [abs_mul, hσ, one_mul]
          rw [← this, abs_of_neg hστ_neg]
        have h2 : |η₀| = η₀ := abs_of_pos hη_pos
        rw [h1, h2, ← abs_neg]
        congr 1; ring
    rw [heq1, heq2]
    exact khintchine_minimax_le_one_fourth hx0 hx1 (abs_nonneg θ₀) ht1 (abs_nonneg η₀) hy1

/-- Dirichlet's pigeonhole approximation with coprime numerator and denominator of arbitrarily
large size for an irrational real number `α`. -/
theorem exists_coprime_rat_approx_large_denom {α : ℝ} (hα : Irrational α) (Qmin : ℕ) :
    ∃ (p : ℤ) (q : ℕ), Qmin ≤ q ∧ 1 ≤ q ∧ Int.gcd p (q : ℤ) = 1 ∧
      |(q : ℝ) * α - (p : ℝ)| < 1 / (q : ℝ) := by
  have hpos_dist : ∀ m : ℕ, 1 ≤ m → 0 < distInt ((m : ℝ) * α) := by
    intro m hm
    rw [distInt_pos_iff]
    intro k hk
    apply hα
    refine ⟨(k : ℚ) / (m : ℚ), ?_⟩
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_eq_iff hm0, mul_comm]
    exact hk.symm
  -- Choose Dirichlet parameter Q large enough to force reduced denominator q ≥ Qmin
  obtain ⟨Q, hQ1, hQsmall⟩ :
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ m : ℕ, 1 ≤ m → m < Qmin → 1 / (Q : ℝ) ≤ distInt ((m : ℝ) * α) := by
    by_cases hQm : Qmin ≤ 1
    · exact ⟨1, le_rfl, fun m hm1 hm2 => by omega⟩
    · push Not at hQm
      let S : Finset ℕ := Finset.Ico 1 Qmin
      have hSne : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hQm⟩⟩
      let δ : ℝ := S.inf' hSne (fun m : ℕ => distInt ((m : ℝ) * α))
      have hδ : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro m hmS
        exact hpos_dist m (Finset.mem_Ico.mp hmS).1
      obtain ⟨Q, hQgt⟩ := exists_nat_gt (max 1 (1 / δ))
      have hQ1 : 1 ≤ Q := by
        have h1lt : (1 : ℝ) < (Q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hQgt
        have h0lt : (0 : ℝ) < (Q : ℝ) := by linarith
        have hnat : 0 < Q := Nat.cast_pos.mp h0lt
        omega
      refine ⟨Q, hQ1, fun m hm1 hm2 => ?_⟩
      have hmS : m ∈ S := Finset.mem_Ico.mpr ⟨hm1, hm2⟩
      have hleδ : δ ≤ distInt ((m : ℝ) * α) := Finset.inf'_le _ hmS
      have h1div : 1 / δ < (Q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hQgt
      have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
      have hmul : 1 < (Q : ℝ) * δ := (div_lt_iff₀ hδ).mp h1div
      have hinv : 1 / (Q : ℝ) < δ := (div_lt_iff₀ hQpos).mpr (by linarith)
      exact le_of_lt (lt_of_lt_of_le hinv hleδ)
  -- Pigeonhole on Q + 1 fractional parts in Q bins
  let bin : ℕ → ℕ := fun k => ⌊Int.fract ((k : ℝ) * α) * (Q : ℝ)⌋.toNat
  have hmaps : ∀ k ∈ Finset.range (Q + 1), bin k ∈ Finset.range Q := by
    intro k _
    rw [Finset.mem_range]
    have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hf0 : 0 ≤ Int.fract ((k : ℝ) * α) := Int.fract_nonneg _
    have hf1 : Int.fract ((k : ℝ) * α) < 1 := Int.fract_lt_one _
    have hm0 : 0 ≤ Int.fract ((k : ℝ) * α) * (Q : ℝ) := mul_nonneg hf0 (le_of_lt hQpos)
    have hm1 : Int.fract ((k : ℝ) * α) * (Q : ℝ) < (Q : ℝ) := by nlinarith
    have hfl0 : (0 : ℤ) ≤ ⌊Int.fract ((k : ℝ) * α) * (Q : ℝ)⌋ := Int.floor_nonneg.mpr hm0
    have hfl1 : ⌊Int.fract ((k : ℝ) * α) * (Q : ℝ)⌋ < (Q : ℤ) := Int.floor_lt.mpr hm1
    dsimp [bin]
    omega
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by simp
  obtain ⟨a, ha, b, hb, hab, hbin⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  -- Order the distinct indices k₁ < k₂ ≤ Q
  obtain ⟨k₁, k₂, hk12, hk2Q, hbineq⟩ :
      ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ k₂ ≤ Q ∧ bin k₁ = bin k₂ := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, Nat.lt_succ_iff.mp (Finset.mem_range.mp hb), hbin⟩
    · exact ⟨b, a, hgt, Nat.lt_succ_iff.mp (Finset.mem_range.mp ha), hbin.symm⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hfl_eq :
      ⌊Int.fract ((k₁ : ℝ) * α) * (Q : ℝ)⌋ = ⌊Int.fract ((k₂ : ℝ) * α) * (Q : ℝ)⌋ := by
    have h1 : (0 : ℤ) ≤ ⌊Int.fract ((k₁ : ℝ) * α) * (Q : ℝ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQpos))
    have h2 : (0 : ℤ) ≤ ⌊Int.fract ((k₂ : ℝ) * α) * (Q : ℝ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQpos))
    dsimp [bin] at hbineq
    omega
  let B : ℤ := ⌊Int.fract ((k₁ : ℝ) * α) * (Q : ℝ)⌋
  have hB1_le : (B : ℝ) ≤ Int.fract ((k₁ : ℝ) * α) * (Q : ℝ) := Int.floor_le _
  have hB1_lt : Int.fract ((k₁ : ℝ) * α) * (Q : ℝ) < (B : ℝ) + 1 := Int.lt_floor_add_one _
  have hB2_le : (B : ℝ) ≤ Int.fract ((k₂ : ℝ) * α) * (Q : ℝ) := by
    rw [show B = ⌊Int.fract ((k₂ : ℝ) * α) * (Q : ℝ)⌋ from hfl_eq]
    exact Int.floor_le _
  have hB2_lt : Int.fract ((k₂ : ℝ) * α) * (Q : ℝ) < (B : ℝ) + 1 := by
    rw [show B = ⌊Int.fract ((k₂ : ℝ) * α) * (Q : ℝ)⌋ from hfl_eq]
    exact Int.lt_floor_add_one _
  let q₀ : ℕ := k₂ - k₁
  let p₀ : ℤ := ⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋
  have hq0_pos : 1 ≤ q₀ := by omega
  have hq0_le : q₀ ≤ Q := by omega
  have hdiff_eq :
      (q₀ : ℝ) * α - (p₀ : ℝ) = Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α) := by
    have hk2 : (k₂ : ℝ) = (k₁ : ℝ) + (q₀ : ℝ) := by
      have : k₂ = k₁ + q₀ := by omega
      exact_mod_cast this
    have hmul : (k₂ : ℝ) * α = (k₁ : ℝ) * α + (q₀ : ℝ) * α := by rw [hk2]; ring
    have hf1 := Int.floor_add_fract ((k₁ : ℝ) * α)
    have hf2 := Int.floor_add_fract ((k₂ : ℝ) * α)
    have hp0R : (p₀ : ℝ) = (⌊(k₂ : ℝ) * α⌋ : ℝ) - (⌊(k₁ : ℝ) * α⌋ : ℝ) := by
      dsimp [p₀]; push_cast; rfl
    rw [hp0R]
    linarith
  have habs_q0 : |(q₀ : ℝ) * α - (p₀ : ℝ)| < 1 / (Q : ℝ) := by
    rw [hdiff_eq, lt_div_iff₀ hQpos, ← abs_of_pos hQpos, ← abs_mul, abs_lt]
    constructor <;> linarith
  -- Divide out g = gcd(p₀, q₀) to make (p, q) coprime
  let g : ℕ := Int.gcd p₀ (q₀ : ℤ)
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right p₀ (by positivity)
  have hg_dvd_p : (g : ℤ) ∣ p₀ := Int.gcd_dvd_left p₀ (q₀ : ℤ)
  have hg_dvd_q0 : g ∣ q₀ := Int.natCast_dvd.mp (Int.gcd_dvd_right p₀ (q₀ : ℤ))
  let p : ℤ := p₀ / (g : ℤ)
  let q : ℕ := q₀ / g
  have hp_mul : p * (g : ℤ) = p₀ := Int.ediv_mul_cancel hg_dvd_p
  have hq_mul : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q0
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with hqz | hqp
    · rw [hqz, zero_mul] at hq_mul; omega
    · exact hqp
  have hq_le_Q : q ≤ Q := le_trans (Nat.div_le_self q₀ g) hq0_le
  have hcop : Int.gcd p (q : ℤ) = 1 := by
    have hmul_gcd : Int.gcd (p * (g : ℤ)) ((q : ℤ) * (g : ℤ)) = Int.gcd p (q : ℤ) * g := by
      simpa [Int.natAbs_natCast] using Int.gcd_mul_right p (g : ℤ) (q : ℤ)
    have hqq : (q : ℤ) * (g : ℤ) = (q₀ : ℤ) := by exact_mod_cast hq_mul
    rw [hp_mul, hqq] at hmul_gcd
    have hge : Int.gcd p (q : ℤ) * g = 1 * g := by simpa [g] using hmul_gcd.symm
    exact Nat.eq_of_mul_eq_mul_right hg_pos hge
  have habs_q_Q : |(q : ℝ) * α - (p : ℝ)| < 1 / (Q : ℝ) := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hgR_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    have hscale : (g : ℝ) * ((q : ℝ) * α - (p : ℝ)) = (q₀ : ℝ) * α - (p₀ : ℝ) := by
      have hpR : (p₀ : ℝ) = (p : ℝ) * (g : ℝ) := by exact_mod_cast hp_mul.symm
      have hqR : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
      rw [hpR, hqR]
      ring
    have habs_mul : (g : ℝ) * |(q : ℝ) * α - (p : ℝ)| < 1 / (Q : ℝ) := by
      calc
        (g : ℝ) * |(q : ℝ) * α - (p : ℝ)| = |(g : ℝ) * ((q : ℝ) * α - (p : ℝ))| := by
          rw [abs_mul, abs_of_pos hgR_pos]
        _ = |(q₀ : ℝ) * α - (p₀ : ℝ)| := by rw [hscale]
        _ < 1 / (Q : ℝ) := habs_q0
    have hnn : 0 ≤ |(q : ℝ) * α - (p : ℝ)| := abs_nonneg _
    nlinarith
  have hq_ge : Qmin ≤ q := by
    by_contra hlt
    push Not at hlt
    have hdist_ge : 1 / (Q : ℝ) ≤ distInt ((q : ℝ) * α) := hQsmall q hq_pos hlt
    have hdist_le : distInt ((q : ℝ) * α) ≤ |(q : ℝ) * α - (p : ℝ)| :=
      distInt_le_abs_sub_int ((q : ℝ) * α) p
    linarith
  have habs_q : |(q : ℝ) * α - (p : ℝ)| < 1 / (q : ℝ) := by
    have hq_posR : (0 : ℝ) < (q : ℝ) := by positivity
    have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq_le_Q
    exact lt_of_lt_of_le habs_q_Q (one_div_le_one_div_of_le hq_posR hqQ)
  exact ⟨p, q, hq_ge, hq_pos, hcop, habs_q⟩

/-- **Universal Khintchine–Minkowski `1/4` Upper Bound for Mixed Pseudo-Absolute Values**:
For every irrational `α : ℝ`, every dividing sequence `d : ℕ → ℕ`, every integer shift `n₀ : ℤ`,
every non-grid shift `γ : ℝ` (`∀ a b : ℤ, γ ≠ a * α + b`), and every threshold `N : ℕ`, there
exists an integer `n : ℤ` with `N ≤ n.natAbs` and `n ≠ n₀` such that
`|(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ) ≤ 1 / 4`. -/
theorem mixed_inhomogeneous_two_sided_exists_le_one_fourth
    {α : ℝ} (hα : Irrational α) {d : ℕ → ℕ} (hd : IsDividingSeq d)
    (n₀ : ℤ) {γ : ℝ} (hγ : ∀ a b : ℤ, γ ≠ (a : ℝ) * α + (b : ℝ)) (N : ℕ) :
    ∃ n : ℤ, N ≤ n.natAbs ∧ n ≠ n₀ ∧
      |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ) ≤ 1 / 4 := by
  let M₀ : ℕ := max (max N 1) (n₀.natAbs + 1)
  have hM0_pos : 1 ≤ M₀ := le_trans (le_max_right N 1) (le_max_left _ _)
  -- Minimum of distInt (a * α - γ) over |a| ≤ M₀ is strictly positive since γ ∉ ℤ + α ℤ
  let S : Finset ℤ := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
  have hSne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let η : ℝ := S.inf' hSne (fun a : ℤ => distInt ((a : ℝ) * α - γ))
  have hη : 0 < η := by
    rw [Finset.lt_inf'_iff]
    intro a _
    rw [distInt_pos_iff]
    intro m hm
    apply hγ a (-m)
    push_cast
    linarith
  obtain ⟨Qmin, hQmin_gt⟩ := exists_nat_gt (max (2 * (M₀ : ℝ) + 2) ((2 * (M₀ : ℝ) + 2) / η))
  obtain ⟨p, q, hq_ge, hq_pos, hcop, habs_q⟩ := exists_coprime_rat_approx_large_denom hα Qmin
  have hqR_gt1 : 2 * (M₀ : ℝ) + 2 < (q : ℝ) := by
    have hle : (Qmin : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hQmin_gt hle)
  have hqR_gt2 : (2 * (M₀ : ℝ) + 2) / η < (q : ℝ) := by
    have hle : (Qmin : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hQmin_gt hle)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  -- Build centered solution n₁ ≡ gcdA(p, q) * round(q * γ) (mod q) and opposite lift n₂
  let r₀ : ℤ := round ((q : ℝ) * γ)
  let s : ℤ := Int.gcdA p (q : ℤ) * r₀
  let rem : ℤ := s % (q : ℤ)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
  have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg s (ne_of_gt hqZ_pos)
  have hrem_lt : rem < (q : ℤ) := Int.emod_lt_of_pos s hqZ_pos
  let n₁ : ℤ := if 2 * rem ≤ (q : ℤ) then rem else rem - (q : ℤ)
  have hn1_abs : 2 * |(n₁ : ℝ)| ≤ (q : ℝ) := by
    dsimp [n₁]
    split_ifs with hle
    · have h0 : (0 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem_nonneg
      have h2 : 2 * (rem : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonneg h0]
      linarith
    · push Not at hle
      have hneg : (rem : ℝ) - (q : ℝ) < 0 := by
        have : (rem : ℝ) < (q : ℝ) := by exact_mod_cast hrem_lt
        linarith
      have h2 : (q : ℝ) < 2 * (rem : ℝ) := by exact_mod_cast hle
      push_cast
      rw [abs_of_neg hneg]
      linarith
  have hdvd_n1 : (q : ℤ) ∣ (n₁ * p - r₀) := by
    have hbez : (1 : ℤ) = p * Int.gcdA p (q : ℤ) + (q : ℤ) * Int.gcdB p (q : ℤ) := by
      simpa [hcop] using Int.gcd_eq_gcd_ab p (q : ℤ)
    have hrem_mod : (q : ℤ) ∣ (n₁ - s) := by
      have hs_eq : rem = s - (q : ℤ) * (s / (q : ℤ)) := Int.emod_def s (q : ℤ)
      dsimp [n₁]
      split_ifs
      · refine ⟨-(s / (q : ℤ)), ?_⟩; linarith
      · refine ⟨-(s / (q : ℤ)) - 1, ?_⟩; linarith
    rcases hrem_mod with ⟨k, hk⟩
    refine ⟨k * p - r₀ * Int.gcdB p (q : ℤ), ?_⟩
    calc
      n₁ * p - r₀ = (n₁ - s) * p + r₀ * (p * Int.gcdA p (q : ℤ) - 1) := by
        dsimp [s]; ring
      _ = ((q : ℤ) * k) * p + r₀ * (-(q : ℤ) * Int.gcdB p (q : ℤ)) := by
        rw [hk]
        have : p * Int.gcdA p (q : ℤ) - 1 = -(q : ℤ) * Int.gcdB p (q : ℤ) := by linarith
        rw [this]
      _ = (q : ℤ) * (k * p - r₀ * Int.gcdB p (q : ℤ)) := by ring
  rcases hdvd_n1 with ⟨m₁, hm₁⟩
  -- Verify M₀ ≤ n₁.natAbs (so n₁ ≠ 0 and |n₁| ≥ M₀)
  have hn1_ge_M0 : M₀ ≤ n₁.natAbs := by
    by_contra hlt
    push Not at hlt
    have hn1_mem : n₁ ∈ S := by
      rw [Finset.mem_Icc]
      rcases Int.natAbs_eq n₁ with h | h <;> omega
    have hdist_ge : η ≤ distInt ((n₁ : ℝ) * α - γ) := Finset.inf'_le _ hn1_mem
    have hfrac_eq : (n₁ : ℝ) * ((p : ℝ) / (q : ℝ)) - (m₁ : ℝ) = (r₀ : ℝ) / (q : ℝ) := by
      have hm1R : (n₁ : ℝ) * (p : ℝ) - (r₀ : ℝ) = (q : ℝ) * (m₁ : ℝ) := by exact_mod_cast hm₁
      field_simp
      linarith
    have hround_err : |γ - (r₀ : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
      have hr : |(q : ℝ) * γ - (r₀ : ℝ)| ≤ 1 / 2 := abs_sub_round ((q : ℝ) * γ)
      have hid : γ - (r₀ : ℝ) / (q : ℝ) = ((q : ℝ) * γ - (r₀ : ℝ)) / (q : ℝ) := by
        field_simp
      rw [hid, abs_div, abs_of_pos hqR_pos]
      have : ((1 : ℝ) / 2) / (q : ℝ) = 1 / (2 * (q : ℝ)) := by ring
      rw [← this]
      exact div_le_div_of_nonneg_right hr (le_of_lt hqR_pos)
    have hα_err : |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) ^ 2) := by
      have hid : α - (p : ℝ) / (q : ℝ) = ((q : ℝ) * α - (p : ℝ)) / (q : ℝ) := by
        field_simp
      rw [hid, abs_div, abs_of_pos hqR_pos]
      have : (1 / (q : ℝ)) / (q : ℝ) = 1 / ((q : ℝ) ^ 2) := by ring
      rw [← this]
      exact div_lt_div_of_pos_right habs_q hqR_pos
    have hn1R_le : |(n₁ : ℝ)| ≤ (M₀ : ℝ) := by
      have : n₁.natAbs ≤ M₀ := by omega
      have hcast : (n₁.natAbs : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast this
      rwa [← abs_intCast_eq_natAbs] at hcast
    have htot : |(n₁ : ℝ) * α - γ - (m₁ : ℝ)| ≤ ((M₀ : ℝ) + 1) / (q : ℝ) := by
      have hsplit :
          (n₁ : ℝ) * α - γ - (m₁ : ℝ) =
            (n₁ : ℝ) * (α - (p : ℝ) / (q : ℝ)) + ((r₀ : ℝ) / (q : ℝ) - γ) := by
        linarith
      rw [hsplit]
      have htri := abs_add_le ((n₁ : ℝ) * (α - (p : ℝ) / (q : ℝ))) ((r₀ : ℝ) / (q : ℝ) - γ)
      rw [abs_mul, abs_sub_comm ((r₀ : ℝ) / (q : ℝ)) γ] at htri
      have h1 : |(n₁ : ℝ)| * |α - (p : ℝ) / (q : ℝ)| ≤ (M₀ : ℝ) * (1 / ((q : ℝ) ^ 2)) :=
        mul_le_mul hn1R_le (le_of_lt hα_err) (abs_nonneg _) (by positivity)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith [show (0 : ℝ) ≤ (M₀ : ℝ) by positivity]
      have hqsq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have h2 : (M₀ : ℝ) * (1 / ((q : ℝ) ^ 2)) ≤ (M₀ : ℝ) / (q : ℝ) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) hqR_pos hqsq
      have h3 : (M₀ : ℝ) / (q : ℝ) + 1 / (2 * (q : ℝ)) ≤ ((M₀ : ℝ) + 1) / (q : ℝ) := by
        have : (M₀ : ℝ) / (q : ℝ) + 1 / (2 * (q : ℝ)) = ((M₀ : ℝ) + 1 / 2) / (q : ℝ) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hqR_pos)
      linarith
    have hlt_η : ((M₀ : ℝ) + 1) / (q : ℝ) < η := by
      rw [div_lt_iff₀ hqR_pos]
      have hmul : 2 * (M₀ : ℝ) + 2 < (q : ℝ) * η := (div_lt_iff₀ hη).mp hqR_gt2
      have hMnn : (0 : ℝ) ≤ (M₀ : ℝ) := by positivity
      linarith
    have hdist_le : distInt ((n₁ : ℝ) * α - γ) ≤ |(n₁ : ℝ) * α - γ - (m₁ : ℝ)| :=
      distInt_le_abs_sub_int ((n₁ : ℝ) * α - γ) m₁
    linarith
  -- Now construct n₂ on the opposite side of 0 with |n₂| = q - |n₁| ≥ q / 2 > M₀
  let n₂ : ℤ := if 0 ≤ n₁ then n₁ - (q : ℤ) else n₁ + (q : ℤ)
  let m₂ : ℤ := if 0 ≤ n₁ then m₁ - p else m₁ + p
  let σ : ℝ := if 0 ≤ n₁ then 1 else -1
  let x : ℝ := |(n₁ : ℝ)| / (q : ℝ)
  have hx0 : 0 ≤ x := div_nonneg (abs_nonneg _) (le_of_lt hqR_pos)
  have hx1 : x ≤ 1 / 2 := by
    dsimp [x]
    rw [div_le_iff₀ hqR_pos]
    linarith
  have hn1_repr : (n₁ : ℝ) = σ * x * (q : ℝ) := by
    change (n₁ : ℝ) = σ * (|(n₁ : ℝ)| / (q : ℝ)) * (q : ℝ)
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hqR_pos)]
    dsimp [σ]
    split_ifs with h0
    · have h0R : (0 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast h0
      rw [abs_of_nonneg h0R, one_mul]
    · push Not at h0
      have hnegR : (n₁ : ℝ) < 0 := by exact_mod_cast h0
      rw [abs_of_neg hnegR]
      ring
  have hn2_repr : (n₂ : ℝ) = -σ * (1 - x) * (q : ℝ) := by
    dsimp [n₂, σ, x]
    split_ifs with h0
    · have h0R : (0 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast h0
      push_cast
      rw [abs_of_nonneg h0R]
      field_simp
      ring
    · push Not at h0
      have hnegR : (n₁ : ℝ) < 0 := by exact_mod_cast h0
      push_cast
      rw [abs_of_neg hnegR]
      field_simp
      ring
  have hn2_abs_eq : |(n₂ : ℝ)| = (1 - x) * (q : ℝ) := by
    have h1mx_nn : 0 ≤ 1 - x := by linarith
    have hσ_absneg : |-σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    rw [hn2_repr, mul_assoc, abs_mul, abs_mul, hσ_absneg, one_mul,
      abs_of_nonneg h1mx_nn, abs_of_pos hqR_pos]
  have hn2_ge_M0 : M₀ ≤ n₂.natAbs := by
    have h2 : (M₀ : ℝ) < |(n₂ : ℝ)| := by
      rw [hn2_abs_eq]
      nlinarith
    rw [abs_intCast_eq_natAbs] at h2
    exact le_of_lt (by exact_mod_cast h2)
  -- Express approximation errors at n₁ and n₂
  let θ₀ : ℝ := (q : ℝ) * ((q : ℝ) * α - (p : ℝ))
  let η₀ : ℝ := (q : ℝ) * γ - (r₀ : ℝ)
  have ht0 : 0 ≤ |θ₀| := abs_nonneg _
  have ht1 : |θ₀| ≤ 1 := by
    dsimp [θ₀]
    rw [abs_mul, abs_of_pos hqR_pos]
    have := (lt_div_iff₀ hqR_pos).mp habs_q
    linarith
  have hy0 : 0 ≤ |η₀| := abs_nonneg _
  have hy1 : |η₀| ≤ 1 / 2 := abs_sub_round ((q : ℝ) * γ)
  have hm1R : (n₁ : ℝ) * (p : ℝ) - (r₀ : ℝ) = (q : ℝ) * (m₁ : ℝ) := by exact_mod_cast hm₁
  have hm2R : (n₂ : ℝ) * (p : ℝ) - (r₀ : ℝ) = (q : ℝ) * (m₂ : ℝ) := by
    dsimp [n₂, m₂]
    split_ifs <;> push_cast <;> linarith
  have herr1 :
      |(n₁ : ℝ)| * |(n₁ : ℝ) * α - γ - (m₁ : ℝ)| = x * |σ * x * θ₀ - η₀| := by
    have hid : (n₁ : ℝ) * α - γ - (m₁ : ℝ) = (σ * x * θ₀ - η₀) / (q : ℝ) := by
      dsimp [θ₀, η₀]
      rw [eq_div_iff (ne_of_gt hqR_pos)]
      calc
        ((n₁ : ℝ) * α - γ - (m₁ : ℝ)) * (q : ℝ)
            = (n₁ : ℝ) * ((q : ℝ) * α - (p : ℝ)) + ((n₁ : ℝ) * (p : ℝ) - (q : ℝ) * (m₁ : ℝ)) -
                (q : ℝ) * γ := by ring
        _ = (n₁ : ℝ) * ((q : ℝ) * α - (p : ℝ)) + (r₀ : ℝ) - (q : ℝ) * γ := by linarith
        _ = (σ * x * (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)) + (r₀ : ℝ) - (q : ℝ) * γ := by
              rw [hn1_repr]
        _ = σ * x * ((q : ℝ) * ((q : ℝ) * α - (p : ℝ))) - ((q : ℝ) * γ - (r₀ : ℝ)) := by ring
    have hxn1 : |(n₁ : ℝ)| = x * (q : ℝ) := by dsimp [x]; exact (div_mul_cancel₀ _ (ne_of_gt hqR_pos)).symm
    rw [hxn1, hid, abs_div, abs_of_pos hqR_pos]
    field_simp
  have herr2 :
      |(n₂ : ℝ)| * |(n₂ : ℝ) * α - γ - (m₂ : ℝ)| = (1 - x) * |σ * (1 - x) * θ₀ + η₀| := by
    have hid : (n₂ : ℝ) * α - γ - (m₂ : ℝ) = -(σ * (1 - x) * θ₀ + η₀) / (q : ℝ) := by
      dsimp [θ₀, η₀]
      rw [eq_div_iff (ne_of_gt hqR_pos)]
      calc
        ((n₂ : ℝ) * α - γ - (m₂ : ℝ)) * (q : ℝ)
            = (n₂ : ℝ) * ((q : ℝ) * α - (p : ℝ)) + ((n₂ : ℝ) * (p : ℝ) - (q : ℝ) * (m₂ : ℝ)) -
                (q : ℝ) * γ := by ring
        _ = (n₂ : ℝ) * ((q : ℝ) * α - (p : ℝ)) + (r₀ : ℝ) - (q : ℝ) * γ := by linarith
        _ = (-σ * (1 - x) * (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)) + (r₀ : ℝ) - (q : ℝ) * γ := by
              rw [hn2_repr]
        _ = -(σ * (1 - x) * ((q : ℝ) * ((q : ℝ) * α - (p : ℝ))) + ((q : ℝ) * γ - (r₀ : ℝ))) := by
              ring
    rw [hn2_abs_eq, hid, abs_div, abs_neg, abs_of_pos hqR_pos]
    field_simp
  -- Establish min(prod₁, prod₂) ≤ 1/4
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hmin_le :
      min (|(n₁ : ℝ)| * |(n₁ : ℝ) * α - γ - (m₁ : ℝ)|)
          (|(n₂ : ℝ)| * |(n₂ : ℝ) * α - γ - (m₂ : ℝ)|) ≤ 1 / 4 := by
    rw [herr1, herr2]
    exact signed_minimax_le_one_fourth hσ_abs hx0 hx1 ht1 hy1
  -- Pick whichever of n₁ or n₂ attains ≤ 1/4
  have finish :
      ∀ (n m : ℤ), M₀ ≤ n.natAbs → |(n : ℝ)| * |(n : ℝ) * α - γ - (m : ℝ)| ≤ 1 / 4 →
        N ≤ n.natAbs ∧ n ≠ n₀ ∧
          |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ) ≤ 1 / 4 := by
    intro n m hnM hprod
    have hN : N ≤ n.natAbs :=
      le_trans (le_trans (le_max_left N 1) (le_max_left _ _)) hnM
    have hne : n ≠ n₀ := by
      intro heq
      subst heq
      have : n.natAbs + 1 ≤ n.natAbs := le_trans (le_max_right _ _) hnM
      omega
    have hp0 : 0 ≤ pseudoAbs d (n - n₀) := hd.pseudoAbs_nonneg (n - n₀)
    have hp1 : pseudoAbs d (n - n₀) ≤ 1 := hd.pseudoAbs_le_one (n - n₀)
    have hd0 : 0 ≤ distInt ((n : ℝ) * α - γ) := distInt_nonneg ((n : ℝ) * α - γ)
    have hd_le : distInt ((n : ℝ) * α - γ) ≤ |(n : ℝ) * α - γ - (m : ℝ)| :=
      distInt_le_abs_sub_int ((n : ℝ) * α - γ) m
    refine ⟨hN, hne, ?_⟩
    calc
      |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ)
          ≤ |(n : ℝ)| * 1 * distInt ((n : ℝ) * α - γ) := by
            gcongr
      _ = |(n : ℝ)| * distInt ((n : ℝ) * α - γ) := by ring
      _ ≤ |(n : ℝ)| * |(n : ℝ) * α - γ - (m : ℝ)| := by gcongr
      _ ≤ 1 / 4 := hprod
  rcases min_cases (|(n₁ : ℝ)| * |(n₁ : ℝ) * α - γ - (m₁ : ℝ)|)
      (|(n₂ : ℝ)| * |(n₂ : ℝ) * α - γ - (m₂ : ℝ)|) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
  · exact ⟨n₁, finish n₁ m₁ hn1_ge_M0 (hmin_eq ▸ hmin_le)⟩
  · exact ⟨n₂, finish n₂ m₂ hn2_ge_M0 (hmin_eq ▸ hmin_le)⟩

/-- `Filter.liminf` formulation of the **Universal Khintchine–Minkowski `1/4` Upper Bound**
as `|n| → ∞` (`Filter.comap Int.natAbs Filter.atTop`). -/
theorem mixed_inhomogeneous_two_sided_liminf_le_one_fourth
    {α : ℝ} (hα : Irrational α) {d : ℕ → ℕ} (hd : IsDividingSeq d)
    (n₀ : ℤ) {γ : ℝ} (hγ : ∀ a b : ℤ, γ ≠ (a : ℝ) * α + (b : ℝ)) :
    Filter.liminf
      (fun n : ℤ => |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ))
      (Filter.comap Int.natAbs Filter.atTop) ≤ 1 / 4 := by
  let L : Filter ℤ := Filter.comap Int.natAbs Filter.atTop
  let f : ℤ → ℝ := fun n => |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ)
  rw [Filter.liminf_eq]
  have hne : { a : ℝ | ∀ᶠ n in L, a ≤ f n }.Nonempty := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in L, 0 ≤ f n
    exact Filter.Eventually.of_forall fun n =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (hd.pseudoAbs_nonneg _)) (distInt_nonneg _)
  apply csSup_le hne
  intro a ha
  change ∀ᶠ n in comap Int.natAbs atTop, a ≤ f n at ha
  rw [Filter.eventually_comap, Filter.eventually_atTop] at ha
  rcases ha with ⟨N, hN⟩
  obtain ⟨n, hnN, _, hfn⟩ := mixed_inhomogeneous_two_sided_exists_le_one_fourth hα hd n₀ hγ N
  exact le_trans (hN n.natAbs hnN n rfl) hfn

end TruthMines.MixedInhomogeneousLittlewood
