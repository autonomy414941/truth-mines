/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FrobeniusJordanCrossingWires.Statement
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Simultaneous `GL₄(𝔽₂)` Jordan Block-Diagonalization, Bit-Flip Column Duality, and Threshold Uniqueness

Algebraic foundation for `Claim.frobeniusJordanCrossingFiltrationAndCut`:
1. Bitwise identity `crossingF1 + crossingG1 = [x = v ∧ y = u]` over `ZMod 2`, expanding
   `crossingWire w` across all `2^w` subsets in the crossing algebra.
2. Bit-flip column duality identifying `crossingColOp w 𝓕` with a row/column-permuted copy of
   `crossingRowOp w (dualFamily 𝓕)` and proving `mobiusUp (dualFamily 𝓕) = mobiusDual 𝓕`.
3. Boolean-lattice Möbius threshold characterization, proving nonexistence for `θ + θ' + 1 < w`
   and uniqueness of `𝓕_half` at `(w / 2, (w - 1) / 2)`.
4. Simultaneous `GL₄(𝔽₂)` tensor conjugation `jordanPinvw w * crossingTermMatrix w S * jordanPw w`,
   giving involutive outer-block submatrices `B * B = 1` and the Jordan rank lower bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FrobeniusJordanCrossingWires

open scoped BigOperators

/-! ## Elementary `ZMod 2` and Matrix Rank Helpers -/

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_eq_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact False.elim (h rfl)

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [zmod2_add_self, add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = b := by rw [h, zero_add]

lemma zmod2_two_pow_eq (n : ℕ) : ((2 : ZMod 2) ^ n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [pow_succ', h2]

lemma sum_powerset_one_zmod2 {α : Type*} [DecidableEq α] (A : Finset α) :
    (∑ _T ∈ A.powerset, (1 : ZMod 2)) = if A = ∅ then 1 else 0 := by
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one]
  push_cast
  rw [zmod2_two_pow_eq]
  simp [Finset.card_eq_zero]

/-- Any arbitrary submatrix `M.submatrix r c` factors as `R * M * C`, hence has rank `≤ M.rank`. -/
lemma matrix_rank_submatrix_le {m n α β : Type*} [Fintype m] [Fintype n] [Fintype α] [Fintype β]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n (ZMod 2)) (r : α → m) (c : β → n) :
    (M.submatrix r c).rank ≤ M.rank := by
  let R : Matrix α m (ZMod 2) := Matrix.of fun i p => if p = r i then 1 else 0
  let C : Matrix n β (ZMod 2) := Matrix.of fun q j => if q = c j then 1 else 0
  have hEq : M.submatrix r c = R * M * C := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, R, C, Matrix.of_apply]
    rw [Finset.sum_eq_single (c j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (r i)]
      · simp only [↓reduceIte, one_mul]
      · intro p _ hne
        simp only [hne, ↓reduceIte, zero_mul]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ (r i)))
    · intro q _ hne
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ (c j)))
  rw [hEq]
  exact (Matrix.rank_mul_le_left (R * M) C).trans (Matrix.rank_mul_le_right R M)

/-- Left/right multiplication by matrices with `P * Pinv = 1` preserves `Matrix.rank`. -/
lemma matrix_rank_conj_eq {m : Type*} [Fintype m] [DecidableEq m]
    (P Pinv M : Matrix m m (ZMod 2)) (h2 : P * Pinv = 1) :
    (Pinv * M * P).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left (Pinv * M) P).trans (Matrix.rank_mul_le_right Pinv M)
  · have hM : M = P * (Pinv * M * P) * Pinv := by
      calc
        M = (P * Pinv) * M * (P * Pinv) := by rw [h2, Matrix.one_mul, Matrix.mul_one]
        _ = P * (Pinv * M * P) * Pinv := by simp only [Matrix.mul_assoc]
    calc
      M.rank = (P * (Pinv * M * P) * Pinv).rank := by rw [← hM]
      _ ≤ (P * (Pinv * M * P)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Pinv * M * P).rank := Matrix.rank_mul_le_right _ _

/-- Any finite square matrix `B` over `ZMod 2` satisfying `B * B = 1` has full rank. -/
lemma matrix_rank_of_mul_self_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α (ZMod 2)) (hB : B * B = 1) :
    Fintype.card α ≤ B.rank := by
  calc
    Fintype.card α = (1 : Matrix α α (ZMod 2)).rank := Matrix.rank_one.symm
    _ = (B * B).rank := by rw [hB]
    _ ≤ B.rank := Matrix.rank_mul_le_left B B

/-! ## Bitwise Crossing Expansion and Bit-Flip Column Duality -/

lemma crossingF1_add_crossingG1 (x y u v : ZMod 2) :
    crossingF1 x y u v + crossingG1 x y u v = if x = v ∧ y = u then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;> decide

lemma crossingWire_eq_sum_all (w : ℕ) (x y u v : Fin w → ZMod 2) :
    crossingWire w x y u v =
      ∑ S : Finset (Fin w), crossingTermMatrix w S (x, y) (u, v) := by
  have hprod :
      (∏ i : Fin w, (crossingG1 (x i) (y i) (u i) (v i) + crossingF1 (x i) (y i) (u i) (v i))) =
        crossingWire w x y u v := by
    have hcomm : ∀ i : Fin w,
        crossingG1 (x i) (y i) (u i) (v i) + crossingF1 (x i) (y i) (u i) (v i) =
          if x i = v i ∧ y i = u i then 1 else 0 := by
      intro i
      rw [add_comm, crossingF1_add_crossingG1]
    simp only [hcomm, crossingWire]
    by_cases h : x = v ∧ y = u
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin w, ¬ (x i = v i ∧ y i = u i) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
  rw [← hprod, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [crossingTermMatrix, mul_comm]

/-- Complementary dual family `𝓕* = {T ⊆ Fin w | Tᶜ ∉ 𝓕}` governing `crossingColOp w 𝓕`. -/
def dualFamily {w : ℕ} (𝓕 : Finset (Finset (Fin w))) : Finset (Finset (Fin w)) :=
  Finset.univ.filter fun T => Tᶜ ∉ 𝓕

/-- Left column involution `(x, u) ↦ (x, u + 1)`. -/
def colFlipLeft (w : ℕ) :
    ((Fin w → ZMod 2) × (Fin w → ZMod 2)) ≃ ((Fin w → ZMod 2) × (Fin w → ZMod 2)) where
  toFun p := (p.1, fun i => p.2 i + 1)
  invFun p := (p.1, fun i => p.2 i + 1)
  left_inv p := by
    ext i <;> simp [add_assoc, zmod2_add_self]
  right_inv p := by
    ext i <;> simp [add_assoc, zmod2_add_self]

/-- Right column involution `(y, v) ↦ (y + 1, v)`. -/
def colFlipRight (w : ℕ) :
    ((Fin w → ZMod 2) × (Fin w → ZMod 2)) ≃ ((Fin w → ZMod 2) × (Fin w → ZMod 2)) where
  toFun p := (fun i => p.1 i + 1, p.2)
  invFun p := (fun i => p.1 i + 1, p.2)
  left_inv p := by
    ext i <;> simp [add_assoc, zmod2_add_self]
  right_inv p := by
    ext i <;> simp [add_assoc, zmod2_add_self]

private lemma crossingF1_flip (x y u v : ZMod 2) :
    crossingF1 x y u v = crossingG1 x (u + 1) (y + 1) v := by
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;> decide

private lemma crossingG1_flip (x y u v : ZMod 2) :
    crossingG1 x y u v = crossingF1 x (u + 1) (y + 1) v := by
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;> decide

lemma crossingTermMatrix_flip (w : ℕ) (S : Finset (Fin w))
    (xu yv : (Fin w → ZMod 2) × (Fin w → ZMod 2)) :
    crossingTermMatrix w S (xu.1, yv.1) (xu.2, yv.2) =
      crossingTermMatrix w Sᶜ (colFlipLeft w xu) (colFlipRight w yv) := by
  simp only [crossingTermMatrix, colFlipLeft, colFlipRight, Equiv.coe_fn_mk]
  have h1 : Finset.univ \ Sᶜ = S := by ext i; simp
  have h2 : Finset.univ \ S = Sᶜ := by ext i; simp
  rw [h1, h2, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => crossingG1_flip _ _ _ _
  · refine Finset.prod_congr rfl fun i _ => crossingF1_flip _ _ _ _

lemma crossingColOp_eq_submatrix_dual (w : ℕ) (𝓕 : Finset (Finset (Fin w))) :
    crossingColOp w 𝓕 =
      (crossingRowOp w (dualFamily 𝓕)).submatrix (colFlipLeft w) (colFlipRight w) := by
  ext xu yv
  simp only [crossingColOp, crossingRowOp, Matrix.submatrix_apply, Matrix.sum_apply]
  rw [crossingWire_eq_sum_all]
  have hsplit :
      (∑ S : Finset (Fin w), crossingTermMatrix w S (xu.1, yv.1) (xu.2, yv.2)) =
        (∑ S ∈ 𝓕, crossingTermMatrix w S (xu.1, yv.1) (xu.2, yv.2)) +
          (∑ S ∈ Finset.univ.filter (fun S => S ∉ 𝓕),
            crossingTermMatrix w S (xu.1, yv.1) (xu.2, yv.2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => S ∈ 𝓕)]
    congr 1
    have hf : Finset.univ.filter (fun S => S ∈ 𝓕) = 𝓕 := by ext S; simp
    rw [hf]
  rw [hsplit, add_right_comm, zmod2_add_self, zero_add]
  refine Finset.sum_bij (fun S _ => Sᶜ) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp [dualFamily, hS]
  · intro S₁ _ S₂ _ hEq
    exact compl_inj_iff.mp hEq
  · intro T hT
    simp only [dualFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact ⟨Tᶜ, by simp [hT], compl_compl T⟩
  · intro S _
    exact crossingTermMatrix_flip w S xu yv

lemma crossingColOp_rank_eq_dual (w : ℕ) (𝓕 : Finset (Finset (Fin w))) :
    (crossingColOp w 𝓕).rank = (crossingRowOp w (dualFamily 𝓕)).rank := by
  rw [crossingColOp_eq_submatrix_dual, Matrix.rank_submatrix]

lemma mobiusUp_dualFamily_eq_mobiusDual {w : ℕ} (𝓕 : Finset (Finset (Fin w)))
    (W : Finset (Fin w)) :
    mobiusUp (dualFamily 𝓕) W = mobiusDual 𝓕 W := by
  simp only [mobiusUp, mobiusDual]
  have hbij :
      (∑ _T ∈ (dualFamily 𝓕).filter (fun T => W ⊆ T), (1 : ZMod 2)) =
        ∑ _S ∈ Wᶜ.powerset.filter (fun S => S ∉ 𝓕), (1 : ZMod 2) := by
    refine Finset.sum_bij (fun T _ => Tᶜ) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, dualFamily, Finset.mem_univ, true_and] at hT
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.compl_subset_compl.mpr hT.2, hT.1⟩
    · intro T₁ _ T₂ _ h; exact compl_inj_iff.mp h
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨Sᶜ, ?_, compl_compl S⟩
      simp only [Finset.mem_filter, dualFamily, Finset.mem_univ, true_and, compl_compl]
      exact ⟨hS.2, Finset.compl_subset_compl.mp (by simpa using hS.1)⟩
    · intros; rfl
  rw [hbij]
  have hpart :
      (∑ _S ∈ Wᶜ.powerset, (1 : ZMod 2)) =
        (∑ _S ∈ Wᶜ.powerset.filter (fun S => S ∈ 𝓕), (1 : ZMod 2)) +
          (∑ _S ∈ Wᶜ.powerset.filter (fun S => S ∉ 𝓕), (1 : ZMod 2)) :=
    (Finset.sum_filter_add_sum_filter_not Wᶜ.powerset (fun S => S ∈ 𝓕) _).symm
  have hnot :
      (∑ _S ∈ Wᶜ.powerset.filter (fun S => S ∉ 𝓕), (1 : ZMod 2)) =
        (∑ _S ∈ Wᶜ.powerset, (1 : ZMod 2)) +
          (∑ _S ∈ Wᶜ.powerset.filter (fun S => S ∈ 𝓕), (1 : ZMod 2)) := by
    rw [hpart, add_right_comm, zmod2_add_self, zero_add]
  rw [hnot, sum_powerset_one_zmod2]
  have hW : (Wᶜ = ∅) ↔ (W = Finset.univ) := by
    constructor
    · intro h; rw [← compl_compl W, h, Finset.compl_empty]
    · intro h; simp [h]
  congr 1
  · by_cases h : W = Finset.univ <;> simp [h, hW]
  have hZ : (Finset.univ : Finset (Finset (Fin w))).filter (fun Z => Z ⊆ W) = W.powerset := by
    ext Z; simp
  rw [hZ]
  have hswap :
      (∑ Z ∈ W.powerset, ∑ _S ∈ 𝓕.filter (fun S => Z ⊆ S), (1 : ZMod 2)) =
        ∑ S ∈ 𝓕, ∑ _Z ∈ (W ∩ S).powerset, (1 : ZMod 2) := by
    calc
      (∑ Z ∈ W.powerset, ∑ _S ∈ 𝓕.filter (fun S => Z ⊆ S), (1 : ZMod 2))
          = ∑ Z ∈ W.powerset, ∑ S ∈ 𝓕, if Z ⊆ S then (1 : ZMod 2) else 0 := by
            refine Finset.sum_congr rfl fun Z _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ S ∈ 𝓕, ∑ Z ∈ W.powerset, if Z ⊆ S then (1 : ZMod 2) else 0 := Finset.sum_comm
      _ = ∑ S ∈ 𝓕, ∑ _Z ∈ (W ∩ S).powerset, (1 : ZMod 2) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← Finset.sum_filter]
            congr 1
            ext Z
            simp [Finset.subset_inter_iff]
  rw [hswap]
  symm
  calc
    (∑ S ∈ 𝓕, ∑ _Z ∈ (W ∩ S).powerset, (1 : ZMod 2))
        = ∑ S ∈ 𝓕, if W ∩ S = ∅ then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun S _ => sum_powerset_one_zmod2 (W ∩ S)
    _ = ∑ _S ∈ Wᶜ.powerset.filter (fun S => S ∈ 𝓕), (1 : ZMod 2) := by
          rw [← Finset.sum_filter]
          congr 1
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, ?_⟩⟩
          · intro x hx
            rw [Finset.mem_compl]
            intro hxW
            have : x ∈ W ∩ S := Finset.mem_inter.mpr ⟨hxW, hx⟩
            rw [h2] at this
            exact Finset.notMem_empty x this
          · ext x
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
            rintro ⟨hxW, hxS⟩
            exact (Finset.mem_compl.mp (h1 hxS)) hxW

lemma dualFamily_half (w : ℕ) (hw : 1 ≤ w) :
    dualFamily ((Finset.univ : Finset (Finset (Fin w))).filter (fun S => S.card ≤ w / 2)) =
      (Finset.univ : Finset (Finset (Fin w))).filter (fun T => T.card ≤ (w - 1) / 2) := by
  ext T
  simp only [dualFamily, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : Tᶜ.card = w - T.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hle : T.card ≤ w := by
    simpa using Finset.card_le_univ T
  rw [hcard]
  omega

/-! ## Möbius Threshold Characterization and Uniqueness -/

lemma mobiusUp_vanish_above_iff {w : ℕ} (𝓕 : Finset (Finset (Fin w))) (θ : ℕ) :
    (∀ W : Finset (Fin w), θ < W.card → mobiusUp 𝓕 W = 0) ↔
      (∀ S ∈ 𝓕, S.card ≤ θ) := by
  constructor
  · intro hvan
    by_contra hbad
    push Not at hbad
    let bad := 𝓕.filter (fun S => θ < S.card)
    have hne : bad.Nonempty := by
      rcases hbad with ⟨S, hS, hlt⟩
      exact ⟨S, Finset.mem_filter.mpr ⟨hS, hlt⟩⟩
    rcases Finset.exists_max_image bad Finset.card hne with ⟨S₀, hS₀mem, hS₀max⟩
    have hS₀ : S₀ ∈ 𝓕 ∧ θ < S₀.card := Finset.mem_filter.mp hS₀mem
    have hfilt : 𝓕.filter (fun T => S₀ ⊆ T) = {S₀} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hT, hsub⟩
        have hTlt : θ < T.card := lt_of_lt_of_le hS₀.2 (Finset.card_le_card hsub)
        have hTle : T.card ≤ S₀.card := hS₀max T (Finset.mem_filter.mpr ⟨hT, hTlt⟩)
        exact (Finset.eq_of_subset_of_card_le hsub hTle).symm
      · intro hEq
        rw [hEq]
        exact ⟨hS₀.1, Finset.Subset.refl S₀⟩
    have hone : mobiusUp 𝓕 S₀ = 1 := by
      simp [mobiusUp, hfilt]
    have hzero := hvan S₀ hS₀.2
    rw [hone] at hzero
    exact one_ne_zero hzero
  · intro hle W hW
    have hempty : 𝓕.filter (fun S => W ⊆ S) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hS hsub
      exact not_lt_of_ge ((Finset.card_le_card hsub).trans (hle S hS)) hW
    simp [mobiusUp, hempty]

lemma mobiusDual_vanish_above_iff {w : ℕ} (𝓕 : Finset (Finset (Fin w))) (θ' : ℕ) :
    (∀ W : Finset (Fin w), θ' < W.card → mobiusDual 𝓕 W = 0) ↔
      (∀ S : Finset (Fin w), θ' < w - S.card → S ∈ 𝓕) := by
  have h1 : (∀ W : Finset (Fin w), θ' < W.card → mobiusDual 𝓕 W = 0) ↔
      (∀ W : Finset (Fin w), θ' < W.card → mobiusUp (dualFamily 𝓕) W = 0) := by
    simp only [mobiusUp_dualFamily_eq_mobiusDual]
  rw [h1, mobiusUp_vanish_above_iff]
  constructor
  · intro h S hlt
    by_contra hnot
    have hmem : Sᶜ ∈ dualFamily 𝓕 := by
      simp [dualFamily, hnot]
    have hle := h Sᶜ hmem
    rw [Finset.card_compl, Fintype.card_fin] at hle
    omega
  · intro h T hT
    simp only [dualFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    by_contra hgt
    push Not at hgt
    have hmem : Tᶜ ∈ 𝓕 := by
      apply h Tᶜ
      have hle : T.card ≤ w := by simpa using Finset.card_le_univ T
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    exact hT hmem

/-! ## Simultaneous `GL₄(𝔽₂)` Tensor Jordan Conjugation -/

/-- Single-bit `GL₄(𝔽₂)` Jordan basis matrix `P` indexed by `ZMod 2 × ZMod 2`. -/
def jordanP : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2) :=
  Matrix.of fun p q =>
    if q = (0, 0) then (if p.1 = p.2 then 1 else 0)
    else if q = (0, 1) then (if p = (0, 0) then 1 else 0)
    else if q = (1, 0) then (if p.1 ≠ p.2 then 1 else 0)
    else (if p = (0, 1) then 1 else 0)

/-- Inverse `P⁻¹` of `jordanP` over `ZMod 2`. -/
def jordanPinv : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2) :=
  Matrix.of fun q p =>
    if q = (0, 0) then (if p = (1, 1) then 1 else 0)
    else if q = (0, 1) then (if p.1 = p.2 then 1 else 0)
    else if q = (1, 0) then (if p = (1, 0) then 1 else 0)
    else (if p.1 ≠ p.2 then 1 else 0)

/-- `2 × 2` nilpotent Jordan block `J = [[0, 1], [0, 0]]`. -/
def jordanJ : Matrix (ZMod 2) (ZMod 2) (ZMod 2) :=
  Matrix.of fun a b => if a = 0 ∧ b = 1 then 1 else 0

/-- `2 × 2` involutive unipotent Jordan block `I₂ + J = [[1, 1], [0, 1]]`. -/
def jordanU1 : Matrix (ZMod 2) (ZMod 2) (ZMod 2) :=
  Matrix.of fun a b => (if a = b then 1 else 0) + (if a = 0 ∧ b = 1 then 1 else 0)

/-- Single-bit `F₁` as a `4 × 4` matrix on `ZMod 2 × ZMod 2`. -/
def matrixF1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2) :=
  Matrix.of fun a b => crossingF1 a.1 a.2 b.1 b.2

/-- Single-bit `G₁` as a `4 × 4` matrix on `ZMod 2 × ZMod 2`. -/
def matrixG1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2) :=
  Matrix.of fun a b => crossingG1 a.1 a.2 b.1 b.2

lemma jordanPinv_mul_jordanP : jordanPinv * jordanP = 1 := by
  ext p q; fin_cases p <;> fin_cases q <;> decide

lemma jordanP_mul_jordanPinv : jordanP * jordanPinv = 1 := by
  ext p q; fin_cases p <;> fin_cases q <;> decide

lemma jordanU1_mul_self : jordanU1 * jordanU1 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> decide

private lemma jordan_conj_F1 (q q' : ZMod 2 × ZMod 2) :
    ((jordanPinv * matrixF1 * jordanP) q q') =
      (if q.1 = 0 ∧ q'.1 = 0 then 1 else 0) * jordanJ q.2 q'.2 := by
  fin_cases q <;> fin_cases q' <;> decide

private lemma jordan_conj_G1 (q q' : ZMod 2 × ZMod 2) :
    ((jordanPinv * matrixG1 * jordanP) q q') =
      (if q.1 = q'.1 then 1 else 0) * jordanU1 q.2 q'.2 := by
  fin_cases q <;> fin_cases q' <;> decide

/-- `w`-fold tensor product `P^{\otimes w}` on `((Fin w → ZMod 2) × (Fin w → ZMod 2))`. -/
def jordanPw (w : ℕ) :
    Matrix ((Fin w → ZMod 2) × (Fin w → ZMod 2))
      ((Fin w → ZMod 2) × (Fin w → ZMod 2)) (ZMod 2) :=
  Matrix.of fun ab st => ∏ i : Fin w, jordanP (ab.1 i, ab.2 i) (st.1 i, st.2 i)

/-- `w`-fold tensor product `(P⁻¹)^{\otimes w}` on `((Fin w → ZMod 2) × (Fin w → ZMod 2))`. -/
def jordanPinvw (w : ℕ) :
    Matrix ((Fin w → ZMod 2) × (Fin w → ZMod 2))
      ((Fin w → ZMod 2) × (Fin w → ZMod 2)) (ZMod 2) :=
  Matrix.of fun st ab => ∏ i : Fin w, jordanPinv (st.1 i, st.2 i) (ab.1 i, ab.2 i)

private def pairPiEquiv (w : ℕ) :
    ((Fin w → ZMod 2) × (Fin w → ZMod 2)) ≃ (Fin w → ZMod 2 × ZMod 2) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma tensor_mul_apply (w : ℕ)
    (A B : Fin w → Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2))
    (p q : (Fin w → ZMod 2) × (Fin w → ZMod 2)) :
    (∑ m : (Fin w → ZMod 2) × (Fin w → ZMod 2),
        (∏ i : Fin w, A i (p.1 i, p.2 i) (m.1 i, m.2 i)) *
          (∏ i : Fin w, B i (m.1 i, m.2 i) (q.1 i, q.2 i))) =
      ∏ i : Fin w, ((A i * B i) (p.1 i, p.2 i) (q.1 i, q.2 i)) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Equiv.sum_comp (pairPiEquiv w).symm]
  simpa [pairPiEquiv, Matrix.mul_apply] using
    (Fintype.prod_sum (fun (i : Fin w) (mi : ZMod 2 × ZMod 2) =>
      A i (p.1 i, p.2 i) mi * B i mi (q.1 i, q.2 i))).symm

lemma jordanPinvw_mul_jordanPw (w : ℕ) : jordanPinvw w * jordanPw w = 1 := by
  ext p q
  simp only [Matrix.mul_apply, jordanPinvw, jordanPw, Matrix.of_apply]
  rw [tensor_mul_apply]
  simp only [jordanPinv_mul_jordanP, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin w, (p.1 i, p.2 i) ≠ (q.1 i, q.2 i) := by
      by_contra hall
      push Not at hall
      apply h
      ext i
      · exact (Prod.mk.inj (hall i)).1
      · exact (Prod.mk.inj (hall i)).2
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])

lemma jordanPw_mul_jordanPinvw (w : ℕ) : jordanPw w * jordanPinvw w = 1 := by
  ext p q
  simp only [Matrix.mul_apply, jordanPinvw, jordanPw, Matrix.of_apply]
  rw [tensor_mul_apply]
  simp only [jordanP_mul_jordanPinv, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin w, (p.1 i, p.2 i) ≠ (q.1 i, q.2 i) := by
      by_contra hall
      push Not at hall
      apply h
      ext i
      · exact (Prod.mk.inj (hall i)).1
      · exact (Prod.mk.inj (hall i)).2
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])

/-- Support subset `{i : Fin w | s i = 1}` of an outer block vector `s : Fin w → ZMod 2`. -/
def outerSupp {w : ℕ} (s : Fin w → ZMod 2) : Finset (Fin w) :=
  Finset.univ.filter fun i => s i = 1

/-- Exact tensor-conjugated entry of `crossingTermMatrix w S` in the Jordan basis. -/
lemma jordan_conj_crossingTermMatrix (w : ℕ) (S : Finset (Fin w))
    (st st' : (Fin w → ZMod 2) × (Fin w → ZMod 2)) :
    ((jordanPinvw w * crossingTermMatrix w S * jordanPw w) st st') =
      (if st.1 = st'.1 ∧ outerSupp st.1 ⊆ S then 1 else 0) *
        (∏ i ∈ S, jordanU1 (st.2 i) (st'.2 i)) *
        (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (st'.2 i)) := by
  let M_mid : Fin w → Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2) :=
    fun i => if i ∈ S then matrixG1 else matrixF1
  have hterm : ∀ ab cd : (Fin w → ZMod 2) × (Fin w → ZMod 2),
      crossingTermMatrix w S ab cd = ∏ i : Fin w, M_mid i (ab.1 i, ab.2 i) (cd.1 i, cd.2 i) := by
    intro ab cd
    simp only [crossingTermMatrix]
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp only [M_mid, hnot, ↓reduceIte, matrixF1, Matrix.of_apply]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [M_mid, hi, ↓reduceIte, matrixG1, Matrix.of_apply]
  have hmul1 : ∀ st₀ cd : (Fin w → ZMod 2) × (Fin w → ZMod 2),
      (jordanPinvw w * crossingTermMatrix w S) st₀ cd =
        ∏ i : Fin w, ((jordanPinv * M_mid i) (st₀.1 i, st₀.2 i) (cd.1 i, cd.2 i)) := by
    intro st₀ cd
    rw [Matrix.mul_apply]
    simp_rw [hterm, jordanPinvw, Matrix.of_apply]
    exact tensor_mul_apply w (fun _ => jordanPinv) M_mid st₀ cd
  rw [Matrix.mul_apply]
  simp_rw [hmul1]
  have hPw : ∀ x : (Fin w → ZMod 2) × (Fin w → ZMod 2),
      jordanPw w x st' = ∏ i : Fin w, jordanP (x.1 i, x.2 i) (st'.1 i, st'.2 i) :=
    fun _ => rfl
  simp_rw [hPw]
  rw [tensor_mul_apply w (fun i => jordanPinv * M_mid i) (fun _ => jordanP) st st']
  rw [← Finset.prod_sdiff (Finset.subset_univ S)]
  have hOut :
      (∏ i ∈ Finset.univ \ S,
          ((jordanPinv * M_mid i * jordanP) (st.1 i, st.2 i) (st'.1 i, st'.2 i))) =
        (∏ i ∈ Finset.univ \ S, (if st.1 i = 0 ∧ st'.1 i = 0 then 1 else 0)) *
          (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (st'.2 i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
    simp only [M_mid, hnot, ↓reduceIte]
    exact jordan_conj_F1 _ _
  have hIn :
      (∏ i ∈ S, ((jordanPinv * M_mid i * jordanP) (st.1 i, st.2 i) (st'.1 i, st'.2 i))) =
        (∏ i ∈ S, (if st.1 i = st'.1 i then 1 else 0)) *
          (∏ i ∈ S, jordanU1 (st.2 i) (st'.2 i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [M_mid, hi, ↓reduceIte]
    exact jordan_conj_G1 _ _
  rw [hOut, hIn]
  have hgate :
      (∏ i ∈ Finset.univ \ S, (if st.1 i = 0 ∧ st'.1 i = 0 then 1 else (0 : ZMod 2))) *
          (∏ i ∈ S, (if st.1 i = st'.1 i then 1 else (0 : ZMod 2))) =
        if st.1 = st'.1 ∧ outerSupp st.1 ⊆ S then 1 else 0 := by
    by_cases hcond : st.1 = st'.1 ∧ outerSupp st.1 ⊆ S
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      rcases hcond with ⟨heq, hsub⟩
      have hp1 : (∏ i ∈ Finset.univ \ S,
          (if st.1 i = 0 ∧ st'.1 i = 0 then 1 else (0 : ZMod 2))) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hne1 : st.1 i ≠ 1 := fun h1 => hnot (hsub (by simp [outerSupp, h1]))
        have h0 : st.1 i = 0 := zmod2_eq_zero_of_ne_one hne1
        rw [← heq]
        simp only [h0, and_self, ↓reduceIte]
      have hp2 : (∏ i ∈ S, (if st.1 i = st'.1 i then 1 else (0 : ZMod 2))) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        simp only [heq, ↓reduceIte]
      rw [hp1, hp2, mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      by_cases hsub : outerSupp st.1 ⊆ S
      · have hne : st.1 ≠ st'.1 := fun h => hcond ⟨h, hsub⟩
        have hex : ∃ i : Fin w, st.1 i ≠ st'.1 i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        by_cases hiS : i₀ ∈ S
        · have hz : (∏ i ∈ S, (if st.1 i = st'.1 i then 1 else (0 : ZMod 2))) = 0 :=
            Finset.prod_eq_zero hiS (by simp only [hi₀, ↓reduceIte])
          rw [hz, mul_zero]
        · have hne1 : st.1 i₀ ≠ 1 := fun h1 => hiS (hsub (by simp [outerSupp, h1]))
          have h0 : st.1 i₀ = 0 := zmod2_eq_zero_of_ne_one hne1
          have hbad : ¬ (st.1 i₀ = 0 ∧ st'.1 i₀ = 0) := fun ⟨_, h0'⟩ => hi₀ (h0.trans h0'.symm)
          have hz : (∏ i ∈ Finset.univ \ S,
              (if st.1 i = 0 ∧ st'.1 i = 0 then 1 else (0 : ZMod 2))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hiS⟩)
              (by simp only [hbad, ↓reduceIte])
          rw [hz, zero_mul]
      · have hex : ∃ i₀ ∈ outerSupp st.1, i₀ ∉ S := Finset.not_subset.mp hsub
        rcases hex with ⟨i₀, hi₀supp, hi₀not⟩
        have h1 : st.1 i₀ = 1 := (Finset.mem_filter.mp hi₀supp).2
        have hbad : ¬ (st.1 i₀ = 0 ∧ st'.1 i₀ = 0) :=
          fun ⟨h0, _⟩ => one_ne_zero (h1.symm.trans h0)
        have hz : (∏ i ∈ Finset.univ \ S,
            (if st.1 i = 0 ∧ st'.1 i = 0 then 1 else (0 : ZMod 2))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀not⟩)
            (by simp only [hbad, ↓reduceIte])
        rw [hz, zero_mul]
  calc
    ((∏ i ∈ Finset.univ \ S, (if st.1 i = 0 ∧ st'.1 i = 0 then 1 else 0)) *
        (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (st'.2 i))) *
      ((∏ i ∈ S, (if st.1 i = st'.1 i then 1 else 0)) *
        (∏ i ∈ S, jordanU1 (st.2 i) (st'.2 i)))
        = ((∏ i ∈ Finset.univ \ S, (if st.1 i = 0 ∧ st'.1 i = 0 then 1 else 0)) *
            (∏ i ∈ S, (if st.1 i = st'.1 i then 1 else 0))) *
          (∏ i ∈ S, jordanU1 (st.2 i) (st'.2 i)) *
          (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (st'.2 i)) := by ring
    _ = (if st.1 = st'.1 ∧ outerSupp st.1 ⊆ S then 1 else 0) *
          (∏ i ∈ S, jordanU1 (st.2 i) (st'.2 i)) *
          (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (st'.2 i)) := by rw [hgate]

/-! ## Jordan Outer-Block Rank Lower Bounds -/

lemma crossingRowOp_outer_rank_lower {w : ℕ} (𝓕 : Finset (Finset (Fin w))) (θ : ℕ)
    (hvan : ∀ W : Finset (Fin w), θ < W.card → mobiusUp 𝓕 W = 0) :
    ((Finset.univ : Finset (Finset (Fin w))).filter
        (fun W => W.card = θ ∧ mobiusUp 𝓕 W ≠ 0)).card * 2 ^ θ ≤
      (crossingRowOp w 𝓕).rank := by
  have hle : ∀ S ∈ 𝓕, S.card ≤ θ := (mobiusUp_vanish_above_iff 𝓕 θ).mp hvan
  let 𝒢 := (Finset.univ : Finset (Finset (Fin w))).filter
    (fun W => W.card = θ ∧ mobiusUp 𝓕 W ≠ 0)
  let SubIdx := Σ W : 𝒢, ({i : Fin w // i ∈ W.1} → ZMod 2)
  let sVec (W : Finset (Fin w)) : Fin w → ZMod 2 := fun i => if i ∈ W then 1 else 0
  have hsupp : ∀ W : Finset (Fin w), outerSupp (sVec W) = W := by
    intro W; ext i; simp [outerSupp, sVec]
  let rEmb (x : SubIdx) : (Fin w → ZMod 2) × (Fin w → ZMod 2) :=
    (sVec x.1.1, fun i => if h : i ∈ x.1.1 then x.2 ⟨i, h⟩ else 0)
  let cEmb (y : SubIdx) : (Fin w → ZMod 2) × (Fin w → ZMod 2) :=
    (sVec y.1.1, fun i => if h : i ∈ y.1.1 then y.2 ⟨i, h⟩ else 1)
  let MJ := jordanPinvw w * crossingRowOp w 𝓕 * jordanPw w
  have hMJ_rank : MJ.rank = (crossingRowOp w 𝓕).rank :=
    matrix_rank_conj_eq (jordanPw w) (jordanPinvw w) (crossingRowOp w 𝓕)
      (jordanPw_mul_jordanPinvw w)
  let B : Matrix SubIdx SubIdx (ZMod 2) := MJ.submatrix rEmb cEmb
  have hMJ_sum : MJ = ∑ S ∈ 𝓕, (jordanPinvw w * crossingTermMatrix w S * jordanPw w) := by
    simp only [MJ, crossingRowOp, Matrix.mul_sum, Matrix.sum_mul]
  have hB_entry : ∀ x y : SubIdx,
      B x y = if hW : x.1 = y.1 then
        ∏ i : {i : Fin w // i ∈ x.1.1}, jordanU1 (x.2 i) (y.2 ⟨i.1, hW ▸ i.2⟩)
      else 0 := by
    intro x y
    change MJ (rEmb x) (cEmb y) = _
    rw [hMJ_sum, Matrix.sum_apply]
    have hterm_simp : ∀ S ∈ 𝓕,
        (jordanPinvw w * crossingTermMatrix w S * jordanPw w) (rEmb x) (cEmb y) =
          if hEq : x.1 = y.1 ∧ S = x.1.1 then
            ∏ i : {i : Fin w // i ∈ x.1.1}, jordanU1 (x.2 i) (y.2 ⟨i.1, hEq.1 ▸ i.2⟩)
          else 0 := by
      intro S hS
      rw [jordan_conj_crossingTermMatrix]
      by_cases hW : x.1 = y.1
      · cases x with | mk W u =>
        cases y with | mk W' v =>
        dsimp at hW
        subst hW
        have hWcard : W.1.card = θ := (Finset.mem_filter.mp W.2).2.1
        by_cases hSW : S = W.1
        · subst hSW
          rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]
          have hcond : (rEmb ⟨W, u⟩).1 = (cEmb ⟨W, v⟩).1 ∧ outerSupp (rEmb ⟨W, u⟩).1 ⊆ W.1 := by
            refine ⟨rfl, ?_⟩
            dsimp [rEmb]; rw [hsupp]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), one_mul]
          have hJ1 : (∏ i ∈ Finset.univ \ W.1,
              jordanJ ((rEmb ⟨W, u⟩).2 i) ((cEmb ⟨W, v⟩).2 i)) = 1 := by
            apply Finset.prod_eq_one
            intro i hi
            have hnot : i ∉ W.1 := (Finset.mem_sdiff.mp hi).2
            dsimp [rEmb, cEmb, jordanJ]
            simp [hnot]
          rw [hJ1, mul_one, ← Finset.prod_coe_sort W.1
            (fun i => jordanU1 ((rEmb ⟨W, u⟩).2 i) ((cEmb ⟨W, v⟩).2 i))]
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp [rEmb, cEmb]
          simp [i.2]
        · have hEqfalse : ¬ ((⟨W, u⟩ : SubIdx).1 = (⟨W, v⟩ : SubIdx).1 ∧ S = W.1) :=
            fun h => hSW h.2
          rw [dite_eq_right_of_eq_false (eq_false hEqfalse)]
          have hnsub : ¬ outerSupp (rEmb ⟨W, u⟩).1 ⊆ S := by
            dsimp [rEmb]; rw [hsupp]
            intro hsub
            have hcardle : S.card ≤ W.1.card := hWcard ▸ hle S hS
            exact hSW (Finset.eq_of_subset_of_card_le hsub hcardle).symm
          have hcondfalse : ¬ ((rEmb ⟨W, u⟩).1 = (cEmb ⟨W, v⟩).1 ∧
              outerSupp (rEmb ⟨W, u⟩).1 ⊆ S) := fun h => hnsub h.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcondfalse), zero_mul, zero_mul]
      · have hEqfalse : ¬ (x.1 = y.1 ∧ S = x.1.1) := fun h => hW h.1
        rw [dite_eq_right_of_eq_false (eq_false hEqfalse)]
        have hsNe : (rEmb x).1 ≠ (cEmb y).1 := by
          intro hEq
          have h1 := congrArg outerSupp hEq
          dsimp [rEmb, cEmb] at h1
          rw [hsupp, hsupp] at h1
          exact hW (Subtype.ext h1)
        have hcondfalse : ¬ ((rEmb x).1 = (cEmb y).1 ∧ outerSupp (rEmb x).1 ⊆ S) :=
          fun h => hsNe h.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcondfalse), zero_mul, zero_mul]
    rw [Finset.sum_congr rfl hterm_simp]
    by_cases hW : x.1 = y.1
    · rw [dite_eq_left_of_eq_true (eq_true hW)]
      have hWmem : x.1.1 ∈ 𝓕 := by
        have hmob : mobiusUp 𝓕 x.1.1 ≠ 0 := (Finset.mem_filter.mp x.1.2).2.2
        have hWcard : x.1.1.card = θ := (Finset.mem_filter.mp x.1.2).2.1
        by_contra hnot
        have hempty : 𝓕.filter (fun S => x.1.1 ⊆ S) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hS hsub
          have hEq := Finset.eq_of_subset_of_card_le hsub (hWcard ▸ hle S hS)
          exact hnot (hEq ▸ hS)
        exact hmob (by simp [mobiusUp, hempty])
      rw [Finset.sum_eq_single x.1.1]
      · rw [dite_eq_left_of_eq_true (eq_true ⟨hW, rfl⟩)]
      · intro S _ hne
        have hfalse : ¬ (x.1 = y.1 ∧ S = x.1.1) := fun h => hne h.2
        rw [dite_eq_right_of_eq_false (eq_false hfalse)]
      · intro hnot
        exact False.elim (hnot hWmem)
    · rw [dite_eq_right_of_eq_false (eq_false hW)]
      apply Finset.sum_eq_zero
      intro S _
      have hfalse : ¬ (x.1 = y.1 ∧ S = x.1.1) := fun h => hW h.1
      rw [dite_eq_right_of_eq_false (eq_false hfalse)]
  have hB_sq : B * B = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsplit : (∑ y : SubIdx, B x y * B y z) =
        ∑ u : ({i : Fin w // i ∈ x.1.1} → ZMod 2), B x ⟨x.1, u⟩ * B ⟨x.1, u⟩ z := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single x.1]
      · intro W' _ hne
        apply Finset.sum_eq_zero
        intro u _
        have hne' : x.1 ≠ W' := Ne.symm hne
        have h0 : B x ⟨W', u⟩ = 0 := by
          rw [hB_entry]
          simp only [hne', ↓reduceDIte]
        rw [h0, zero_mul]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ x.1))
    rw [hsplit]
    by_cases hxz : x.1 = z.1
    · cases x with | mk W ux =>
      cases z with | mk Wz uz =>
      dsimp at hxz
      subst hxz
      have hinner : ∀ u : ({i : Fin w // i ∈ W.1} → ZMod 2),
          B ⟨W, ux⟩ ⟨W, u⟩ * B ⟨W, u⟩ ⟨W, uz⟩ =
            ∏ i : {i : Fin w // i ∈ W.1}, (jordanU1 (ux i) (u i) * jordanU1 (u i) (uz i)) := by
        intro u
        rw [hB_entry ⟨W, ux⟩ ⟨W, u⟩, hB_entry ⟨W, u⟩ ⟨W, uz⟩]
        simp only [↓reduceDIte, ← Finset.prod_mul_distrib]
      simp_rw [hinner]
      have hpsum :
          (∑ u : ({i : Fin w // i ∈ W.1} → ZMod 2),
              ∏ i : {i : Fin w // i ∈ W.1}, (jordanU1 (ux i) (u i) * jordanU1 (u i) (uz i))) =
            ∏ i : {i : Fin w // i ∈ W.1},
              ∑ a : ZMod 2, (jordanU1 (ux i) a * jordanU1 a (uz i)) :=
        (Fintype.prod_sum (fun (i : {i : Fin w // i ∈ W.1}) (a : ZMod 2) =>
          jordanU1 (ux i) a * jordanU1 a (uz i))).symm
      rw [hpsum]
      have hU : ∀ i : {i : Fin w // i ∈ W.1},
          (∑ a : ZMod 2, jordanU1 (ux i) a * jordanU1 a (uz i)) =
            if ux i = uz i then 1 else 0 := by
        intro i
        have := congrFun (congrFun jordanU1_mul_self (ux i)) (uz i)
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      simp_rw [hU]
      by_cases heq : ux = uz
      · subst heq; simp
      · have hneSigma : (⟨W, ux⟩ : SubIdx) ≠ ⟨W, uz⟩ :=
          fun h => heq (eq_of_heq (Sigma.mk.inj h).2)
        simp only [hneSigma, ↓reduceIte]
        have hex : ∃ i, ux i ≠ uz i := by
          by_contra hall; push Not at hall; exact heq (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
    · have hneSigma : x ≠ z := fun h => hxz (congrArg Sigma.fst h)
      simp only [hneSigma, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro u _
      have h0 : B ⟨x.1, u⟩ z = 0 := by
        rw [hB_entry]
        simp only [hxz, ↓reduceDIte]
      rw [h0, mul_zero]
  have hcard : Fintype.card SubIdx = 𝒢.card * 2 ^ θ := by
    rw [Fintype.card_sigma]
    have hconst : ∀ W : 𝒢,
        Fintype.card ({i : Fin w // i ∈ W.1} → ZMod 2) = 2 ^ θ := by
      intro W
      have hWcard : W.1.card = θ := (Finset.mem_filter.mp W.2).2.1
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hWcard]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  calc
    𝒢.card * 2 ^ θ = Fintype.card SubIdx := hcard.symm
    _ ≤ B.rank := matrix_rank_of_mul_self_eq_one B hB_sq
    _ ≤ MJ.rank := matrix_rank_submatrix_le MJ rEmb cEmb
    _ = (crossingRowOp w 𝓕).rank := hMJ_rank

/-- Complete proof of part 2 of `Claim.frobeniusJordanCrossingFiltrationAndCut`. -/
theorem claim1_part2_holds {w : ℕ} (hw : 1 ≤ w) :
    (∀ (𝓕 : Finset (Finset (Fin w))) (θ : ℕ),
      (∀ W : Finset (Fin w), θ < W.card → mobiusUp 𝓕 W = 0) →
      ((Finset.univ : Finset (Finset (Fin w))).filter
          (fun W => W.card = θ ∧ mobiusUp 𝓕 W ≠ 0)).card * 2 ^ θ ≤
        (crossingRowOp w 𝓕).rank) ∧
    (∀ (𝓕 : Finset (Finset (Fin w))) (θ' : ℕ),
      (∀ W : Finset (Fin w), θ' < W.card → mobiusDual 𝓕 W = 0) →
      ((Finset.univ : Finset (Finset (Fin w))).filter
          (fun W => W.card = θ' ∧ mobiusDual 𝓕 W ≠ 0)).card * 2 ^ θ' ≤
        (crossingColOp w 𝓕).rank) ∧
    (∀ (𝓕 : Finset (Finset (Fin w))) (θ θ' : ℕ),
      θ + θ' + 1 < w →
      ¬ ((∀ W : Finset (Fin w), θ < W.card → mobiusUp 𝓕 W = 0) ∧
         (∀ W : Finset (Fin w), θ' < W.card → mobiusDual 𝓕 W = 0))) ∧
    (∀ 𝓕 : Finset (Finset (Fin w)),
      ((∀ W : Finset (Fin w), w / 2 < W.card → mobiusUp 𝓕 W = 0) ∧
       (∀ W : Finset (Fin w), (w - 1) / 2 < W.card → mobiusDual 𝓕 W = 0)) ↔
      𝓕 = (Finset.univ : Finset (Finset (Fin w))).filter (fun S => S.card ≤ w / 2)) := by
  refine ⟨fun 𝓕 θ h => crossingRowOp_outer_rank_lower 𝓕 θ h, ?_, ?_, ?_⟩
  · intro 𝓕 θ' h
    rw [crossingColOp_rank_eq_dual]
    have h' : ∀ W : Finset (Fin w), θ' < W.card → mobiusUp (dualFamily 𝓕) W = 0 := by
      intro W hW
      rw [mobiusUp_dualFamily_eq_mobiusDual]
      exact h W hW
    have hlow := crossingRowOp_outer_rank_lower (dualFamily 𝓕) θ' h'
    simpa only [mobiusUp_dualFamily_eq_mobiusDual] using hlow
  · intro 𝓕 θ θ' hlt ⟨h1, h2⟩
    have hle := (mobiusUp_vanish_above_iff 𝓕 θ).mp h1
    have hge := (mobiusDual_vanish_above_iff 𝓕 θ').mp h2
    have hsub_le : θ + 1 ≤ (Finset.univ : Finset (Fin w)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_subset_card_eq hsub_le with ⟨S, _, hScard⟩
    have hSin : S ∈ 𝓕 := by
      apply hge
      omega
    have hSle := hle S hSin
    omega
  · intro 𝓕
    rw [mobiusUp_vanish_above_iff, mobiusDual_vanish_above_iff]
    constructor
    · rintro ⟨h1, h2⟩
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hS => h1 S hS
      · intro hSle
        have hScard : S.card ≤ w := by simpa using Finset.card_le_univ S
        apply h2 S
        omega
    · rintro rfl
      constructor
      · intro S hS
        exact (Finset.mem_filter.mp hS).2
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hScard : S.card ≤ w := by simpa using Finset.card_le_univ S
        omega

end TruthMines.Results.FrobeniusJordanCrossingWires
