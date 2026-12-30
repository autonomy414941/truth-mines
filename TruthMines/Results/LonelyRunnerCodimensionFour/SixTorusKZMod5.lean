module

public import TruthMines.Core.Geometry.UnitCircleDistance

public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusKZSoundness

open TruthMines.Core.Geometry.UnitCircleDistance

set_option autoImplicit false

/-!
# `𝔽_5` Quotient Projections, Base-`7` Bijections, RREF Sublattices, and Depth-`0` Root Soundness

This module establishes the finite-field (`ZMod 5`), combinatorial base-`7` (`19608`), projective
sublattice (`checkSublat4`, `checkSublat3`), and Depth `0 → 1` root-exhaustion (`allDepth0Roots`,
`checkNodeD1Split`, `checkDepth0To1`) soundness theorems for `SixTorusKZVerifier.lean`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators Matrix

open TruthMines.LonelyRunnerCodimensionThree

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma ite_bool_true {α : Type} {b : Bool} (hb : b = true) (t e : α) :
    (if b = true then t else e) = t := by
  rw [hb]; simp

private lemma ite_bool_false {α : Type} {b : Bool} (hb : b = false) (t e : α) :
    (if b = true then t else e) = e := by
  rw [hb]; simp

/-! ### Section 1: Pairwise Column Independence over `ZMod 5` -/

/-- All `15` column pairs `j₁ ≠ j₂` of `U5 : 2 × 6` over `ZMod 5` have nonzero `2 × 2` determinant
(equivalently, the `6` columns are nonzero and biject onto `ℙ^1(𝔽_5)`). -/
def ColsPairwiseIndepMod5 (U5 : Matrix (Fin 2) (Fin 6) (ZMod 5)) : Prop :=
  ∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → U5 0 j₁ * U5 1 j₂ - U5 1 j₁ * U5 0 j₂ ≠ 0

def intMatToZMod5 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) (ZMod 5) :=
  Matrix.of fun i j ↦ (M i j : ZMod 5)

def intVecToZMod5 {m : ℕ} (v : Fin m → ℤ) : Fin m → ZMod 5 :=
  fun i ↦ (v i : ZMod 5)

lemma intMatToZMod5_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    intMatToZMod5 M i j = (M i j : ZMod 5) := rfl

lemma intMatToZMod5_mul {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) :
    intMatToZMod5 (A * B) = intMatToZMod5 A * intMatToZMod5 B := by
  ext i j; simp [intMatToZMod5, Matrix.mul_apply]

lemma intVecToZMod5_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    intVecToZMod5 (A *ᵥ v) = intMatToZMod5 A *ᵥ intVecToZMod5 v := by
  ext i; simp [intVecToZMod5, intMatToZMod5, Matrix.mulVec, dotProduct]

lemma intVecToZMod5_ne_zero_of_primitive {d : ℕ} {c : Fin d → ℤ}
    (hc : IsPrimitiveIntVec c) : intVecToZMod5 c ≠ 0 := by
  intro h0
  have hdvd : ∀ i : Fin d, 5 ∣ (c i).natAbs := by
    intro i
    have hi : (c i : ZMod 5) = 0 := congrFun h0 i
    have h5z : (5 : ℤ) ∣ c i := (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) 5).mp hi
    exact Int.ofNat_dvd_left.mp h5z
  have hgcd_dvd : 5 ∣ Finset.univ.gcd (fun i : Fin d ↦ (c i).natAbs) :=
    Finset.dvd_gcd fun i _ ↦ hdvd i
  rw [finset_gcd_eq_one_of_isPrimitiveIntVec hc] at hgcd_dvd
  omega

lemma isPrimitiveIntVec_of_mulVec {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    {x : Fin n → ℤ} (hMx : IsPrimitiveIntVec (M *ᵥ x)) :
    IsPrimitiveIntVec x := by
  apply isPrimitiveIntVec_of_finset_gcd_eq_one
  set g : ℕ := Finset.univ.gcd (fun j : Fin n ↦ (x j).natAbs)
  have hdvd_x : ∀ j : Fin n, (g : ℤ) ∣ x j := fun j ↦
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ j))
  have hdvd_Mx : ∀ i : Fin m, g ∣ ((M *ᵥ x) i).natAbs := by
    intro i
    apply Int.ofNat_dvd_left.mp
    dsimp [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hdvd_x j) (M i j)
  have hg1 : g ∣ Finset.univ.gcd (fun i : Fin m ↦ ((M *ᵥ x) i).natAbs) :=
    Finset.dvd_gcd fun i _ ↦ hdvd_Mx i
  rw [finset_gcd_eq_one_of_isPrimitiveIntVec hMx] at hg1
  exact Nat.eq_one_of_dvd_one hg1

lemma ColsPairwiseIndepMod5.col_ne_zero {U5 : Matrix (Fin 2) (Fin 6) (ZMod 5)}
    (h : ColsPairwiseIndepMod5 U5) (j : Fin 6) :
    U5 0 j ≠ 0 ∨ U5 1 j ≠ 0 := by
  by_contra hboth
  push Not at hboth
  let j' : Fin 6 := if j = 0 then 1 else 0
  have hne : j ≠ j' := by
    dsimp [j']; split_ifs with hj0
    · rw [hj0]; decide
    · exact hj0
  apply h j j' hne
  rw [hboth.1, hboth.2]; ring

lemma det_col_mul_left_2x2 (G : Matrix (Fin 2) (Fin 2) (ZMod 5))
    (U5 : Matrix (Fin 2) (Fin 6) (ZMod 5)) (j₁ j₂ : Fin 6) :
    (G * U5) 0 j₁ * (G * U5) 1 j₂ - (G * U5) 1 j₁ * (G * U5) 0 j₂ =
      (G 0 0 * G 1 1 - G 0 1 * G 1 0) * (U5 0 j₁ * U5 1 j₂ - U5 1 j₁ * U5 0 j₂) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma ColsPairwiseIndepMod5.of_mul_left {G : Matrix (Fin 2) (Fin 2) (ZMod 5)}
    {U5 : Matrix (Fin 2) (Fin 6) (ZMod 5)}
    (h : ColsPairwiseIndepMod5 (G * U5)) :
    ColsPairwiseIndepMod5 U5 := by
  intro j₁ j₂ hne h0
  apply h j₁ j₂ hne
  rw [det_col_mul_left_2x2, h0, mul_zero]

lemma ColsPairwiseIndepMod5.mul_left_of_det_ne_zero {G : Matrix (Fin 2) (Fin 2) (ZMod 5)}
    {U5 : Matrix (Fin 2) (Fin 6) (ZMod 5)}
    (hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0) (h : ColsPairwiseIndepMod5 U5) :
    ColsPairwiseIndepMod5 (G * U5) := by
  intro j₁ j₂ hne
  rw [det_col_mul_left_2x2]
  exact mul_ne_zero hdet (h j₁ j₂ hne)

lemma ColsPairwiseIndepMod5.mul_signedPermMat {u : Matrix (Fin 2) (Fin 6) ℤ}
    (hu : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (σ : Fin 6 ≃ Fin 6) {ε : Fin 6 → ℤ} (hε : ∀ k : Fin 6, ε k = 1 ∨ ε k = -1) :
    ColsPairwiseIndepMod5 (intMatToZMod5 (u * signedPermMat σ ε)) := by
  intro k₁ k₂ hne
  simp only [intMatToZMod5_apply, mul_signedPermMat_apply, Int.cast_mul]
  have h1 : (u 0 (σ k₁) : ZMod 5) * (ε k₁ : ZMod 5) * ((u 1 (σ k₂) : ZMod 5) * (ε k₂ : ZMod 5)) -
      (u 1 (σ k₁) : ZMod 5) * (ε k₁ : ZMod 5) * ((u 0 (σ k₂) : ZMod 5) * (ε k₂ : ZMod 5)) =
      (ε k₁ : ZMod 5) * (ε k₂ : ZMod 5) *
        ((u 0 (σ k₁) : ZMod 5) * (u 1 (σ k₂) : ZMod 5) -
         (u 1 (σ k₁) : ZMod 5) * (u 0 (σ k₂) : ZMod 5)) := by ring
  rw [h1]
  have hε_nz : ∀ k, (ε k : ZMod 5) ≠ 0 := by
    intro k; rcases hε k with h | h <;> rw [h] <;> decide
  exact mul_ne_zero (mul_ne_zero (hε_nz k₁) (hε_nz k₂)) (hu (σ k₁) (σ k₂) (σ.injective.ne hne))

/-! ### Section 2: Base-`7` `19608` Bijection, `validPerm6`, `p1Weight5`, & `q4AdmMod5` -/

def W7 : Finset ℕ := {1, 7, 49, 343, 2401, 16807}
def W70 : Finset ℕ := {0, 1, 7, 49, 343, 2401, 16807}

private lemma sum_sub_of_unique_ge {S : Finset (Fin 6)} {w : Fin 6 → ℕ} {hi lo rem : ℕ}
    (hhi_all : ∀ i ∈ S, w i ≤ hi)
    (hstep : ∀ i ∈ S, w i < hi → w i ≤ lo)
    (hsum : ∑ i ∈ S, w i = hi + rem)
    (hlo : S.card * lo < hi + rem)
    (h2 : rem < hi) :
    ∃ i₀ ∈ S, w i₀ = hi ∧ (∀ i ∈ S.erase i₀, w i ≤ lo) ∧ ∑ i ∈ S.erase i₀, w i = rem := by
  have hex : ∃ i₀ ∈ S, w i₀ = hi := by
    by_contra hall_ne
    push Not at hall_ne
    have hle : ∑ i ∈ S, w i ≤ ∑ _i ∈ S, lo :=
      Finset.sum_le_sum fun i hiS ↦ hstep i hiS (lt_of_le_of_ne (hhi_all i hiS) (hall_ne i hiS))
    rw [Finset.sum_const, smul_eq_mul, hsum] at hle
    omega
  rcases hex with ⟨i₀, hi₀S, hw₀⟩
  have herase_sum : ∑ i ∈ S.erase i₀, w i = rem := by
    have hadd := Finset.add_sum_erase S w hi₀S
    rw [hw₀, hsum] at hadd
    omega
  refine ⟨i₀, hi₀S, hw₀, fun i hiE ↦ ?_, herase_sum⟩
  have hi_le_rem : w i ≤ rem := by
    rw [← herase_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hiE
  exact hstep i (Finset.mem_of_mem_erase hiE) (lt_of_le_of_lt hi_le_rem h2)

lemma base7_sum_19608_iff (w : Fin 6 → ℕ) (hw : ∀ i : Fin 6, w i ∈ W70) :
    (∑ i : Fin 6, w i) = 19608 ↔ (∀ i : Fin 6, w i ≠ 0) ∧ Function.Injective w := by
  constructor
  · intro hsum
    have hmax0 : ∀ y ∈ W70, y ≤ 16807 := by decide
    have hst5 : ∀ y ∈ W70, y < 16807 → y ≤ 2401 := by decide
    have hst4 : ∀ y ∈ W70, y < 2401 → y ≤ 343 := by decide
    have hst3 : ∀ y ∈ W70, y < 343 → y ≤ 49 := by decide
    have hst2 : ∀ y ∈ W70, y < 49 → y ≤ 7 := by decide
    have hst1 : ∀ y ∈ W70, y < 7 → y ≤ 1 := by decide
    have hst0 : ∀ y ∈ W70, y < 1 → y ≤ 0 := by decide
    let S6 : Finset (Fin 6) := Finset.univ
    have hc6 : S6.card = 6 := by simp [S6]
    rcases sum_sub_of_unique_ge (S := S6) (hi := 16807) (lo := 2401) (rem := 2801)
        (fun i _ ↦ hmax0 (w i) (hw i)) (fun i _ ↦ hst5 (w i) (hw i))
        (by simpa [S6] using hsum) (by rw [hc6]; omega) (by omega) with
      ⟨i₅, hi₅, hw₅, hle5, hsum5⟩
    let S5 := S6.erase i₅
    have hc5 : S5.card = 5 := by rw [Finset.card_erase_of_mem hi₅, hc6]
    rcases sum_sub_of_unique_ge (S := S5) (hi := 2401) (lo := 343) (rem := 400)
        hle5 (fun i _ ↦ hst4 (w i) (hw i)) hsum5 (by rw [hc5]; omega) (by omega) with
      ⟨i₄, hi₄, hw₄, hle4, hsum4⟩
    let S4 := S5.erase i₄
    have hc4 : S4.card = 4 := by rw [Finset.card_erase_of_mem hi₄, hc5]
    rcases sum_sub_of_unique_ge (S := S4) (hi := 343) (lo := 49) (rem := 57)
        hle4 (fun i _ ↦ hst3 (w i) (hw i)) hsum4 (by rw [hc4]; omega) (by omega) with
      ⟨i₃, hi₃, hw₃, hle3, hsum3⟩
    let S3 := S4.erase i₃
    have hc3 : S3.card = 3 := by rw [Finset.card_erase_of_mem hi₃, hc4]
    rcases sum_sub_of_unique_ge (S := S3) (hi := 49) (lo := 7) (rem := 8)
        hle3 (fun i _ ↦ hst2 (w i) (hw i)) hsum3 (by rw [hc3]; omega) (by omega) with
      ⟨i₂, hi₂, hw₂, hle2, hsum2⟩
    let S2 := S3.erase i₂
    have hc2 : S2.card = 2 := by rw [Finset.card_erase_of_mem hi₂, hc3]
    rcases sum_sub_of_unique_ge (S := S2) (hi := 7) (lo := 1) (rem := 1)
        hle2 (fun i _ ↦ hst1 (w i) (hw i)) hsum2 (by rw [hc2]; omega) (by omega) with
      ⟨i₁, hi₁, hw₁, hle1, hsum1⟩
    let S1 := S2.erase i₁
    have hc1 : S1.card = 1 := by rw [Finset.card_erase_of_mem hi₁, hc2]
    rcases sum_sub_of_unique_ge (S := S1) (hi := 1) (lo := 0) (rem := 0)
        hle1 (fun i _ ↦ hst0 (w i) (hw i)) hsum1 (by rw [hc1]; omega) (by omega) with
      ⟨i₀, _, hw₀, _, _⟩
    have hsub : W7 ⊆ Finset.univ.image w := by
      intro x hx
      simp only [W7, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, hw₀⟩
      · exact Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, hw₁⟩
      · exact Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, hw₂⟩
      · exact Finset.mem_image.mpr ⟨i₃, Finset.mem_univ _, hw₃⟩
      · exact Finset.mem_image.mpr ⟨i₄, Finset.mem_univ _, hw₄⟩
      · exact Finset.mem_image.mpr ⟨i₅, Finset.mem_univ _, hw₅⟩
    have hW7_card : W7.card = 6 := by decide
    have himg_le : (Finset.univ.image w).card ≤ 6 :=
      le_trans Finset.card_image_le (by simp)
    have himg_ge : 6 ≤ (Finset.univ.image w).card := by
      have hle := Finset.card_le_card hsub
      omega
    have himg_card : (Finset.univ.image w).card = (Finset.univ : Finset (Fin 6)).card := by
      simp; omega
    have hinj : Function.Injective w := by
      have hci := Finset.card_image_iff.mp himg_card
      intro a b hab
      exact hci (Finset.mem_univ a) (Finset.mem_univ b) hab
    have himg_eq : W7 = Finset.univ.image w :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hW7_card]; omega)
    have h0_not : (0 : ℕ) ∉ W7 := by decide
    refine ⟨fun i h0 ↦ h0_not ?_, hinj⟩
    rw [himg_eq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h0⟩
  · rintro ⟨hnz, hinj⟩
    have hsub : Finset.univ.image w ⊆ W7 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      have hmem0 := hw i
      have hne0 := hnz i
      simp only [W70, W7, Finset.mem_insert, Finset.mem_singleton] at hmem0 ⊢
      rcases hmem0 with h0 | h1
      · exact False.elim (hne0 h0)
      · exact h1
    have hW7_card : W7.card = 6 := by decide
    have himg_card : (Finset.univ.image w).card = 6 := by
      rw [Finset.card_image_of_injective _ hinj]; simp
    have himg_eq : Finset.univ.image w = W7 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hW7_card, himg_card])
    have hsum_img : ∑ x ∈ Finset.univ.image w, x = ∑ i : Fin 6, w i :=
      Finset.sum_image fun a _ b _ hab ↦ hinj hab
    rw [← hsum_img, himg_eq]
    decide

private lemma permWeight6_mem (k : ℕ) : permWeight6 k ∈ W70 := by
  unfold permWeight6
  by_cases h0 : k = 0; · subst h0; decide
  by_cases h1 : k = 1; · subst h1; decide
  by_cases h2 : k = 2; · subst h2; decide
  by_cases h3 : k = 3; · subst h3; decide
  by_cases h4 : k = 4; · subst h4; decide
  by_cases h5 : k = 5; · subst h5; decide
  have hb0 : Nat.beq k 0 = false := nat_beq_false_iff.mpr h0
  have hb1 : Nat.beq k 1 = false := nat_beq_false_iff.mpr h1
  have hb2 : Nat.beq k 2 = false := nat_beq_false_iff.mpr h2
  have hb3 : Nat.beq k 3 = false := nat_beq_false_iff.mpr h3
  have hb4 : Nat.beq k 4 = false := nat_beq_false_iff.mpr h4
  have hb5 : Nat.beq k 5 = false := nat_beq_false_iff.mpr h5
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, Bool.false_eq_true, ↓reduceIte]
  decide

private lemma permWeight6_ne_zero_lt6 {k : ℕ} (h : permWeight6 k ≠ 0) : k < 6 := by
  by_contra hge
  apply h
  unfold permWeight6
  have hb0 : Nat.beq k 0 = false := nat_beq_false_iff.mpr (by omega)
  have hb1 : Nat.beq k 1 = false := nat_beq_false_iff.mpr (by omega)
  have hb2 : Nat.beq k 2 = false := nat_beq_false_iff.mpr (by omega)
  have hb3 : Nat.beq k 3 = false := nat_beq_false_iff.mpr (by omega)
  have hb4 : Nat.beq k 4 = false := nat_beq_false_iff.mpr (by omega)
  have hb5 : Nat.beq k 5 = false := nat_beq_false_iff.mpr (by omega)
  simp [hb0, hb1, hb2, hb3, hb4, hb5]

lemma validPerm6_spec {j0 j1 j2 j3 j4 j5 : Nat}
    (h : validPerm6 j0 j1 j2 j3 j4 j5 = true) :
    ∃ σ : Equiv.Perm (Fin 6),
      (σ 0).val = j0 ∧ (σ 1).val = j1 ∧ (σ 2).val = j2 ∧
      (σ 3).val = j3 ∧ (σ 4).val = j4 ∧ (σ 5).val = j5 := by
  unfold validPerm6 at h
  rw [nat_beq_iff] at h
  simp only [nat_add_eq] at h
  let js : Fin 6 → ℕ := ![j0, j1, j2, j3, j4, j5]
  let w : Fin 6 → ℕ := fun i ↦ permWeight6 (js i)
  have hsum : (∑ i : Fin 6, w i) = 19608 := by
    rw [Fin.sum_univ_six]; simpa [w, js, add_assoc] using h
  have ⟨hnz, hinj⟩ := (base7_sum_19608_iff w (fun i ↦ permWeight6_mem (js i))).mp hsum
  have hlt : ∀ i : Fin 6, js i < 6 := fun i ↦ permWeight6_ne_zero_lt6 (hnz i)
  let f : Fin 6 → Fin 6 := fun i ↦ ⟨js i, hlt i⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply hinj
    dsimp [w]
    have hv : (f a).val = (f b).val := congrArg Fin.val hab
    dsimp [f] at hv
    rw [hv]
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact ⟨σ, rfl, rfl, rfl, rfl, rfl, rfl⟩

def Col2Nat.toZMod5 (c : Col2Nat) : Fin 2 → ZMod 5 := ![(c.r0 : ZMod 5), (c.r1 : ZMod 5)]
def Col3Nat.toZMod5 (c : Col3Nat) : Fin 3 → ZMod 5 :=
  ![(c.r0 : ZMod 5), (c.r1 : ZMod 5), (c.r2 : ZMod 5)]
def Col4Nat.toZMod5 (c : Col4Nat) : Fin 4 → ZMod 5 :=
  ![(c.r0 : ZMod 5), (c.r1 : ZMod 5), (c.r2 : ZMod 5), (c.r3 : ZMod 5)]
def Col5Nat.toZMod5 (c : Col5Nat) : Fin 5 → ZMod 5 :=
  ![(c.r0 : ZMod 5), (c.r1 : ZMod 5), (c.r2 : ZMod 5), (c.r3 : ZMod 5), (c.r4 : ZMod 5)]

def Mat2x6Cols.col (M : Mat2x6Cols) (j : Nat) : Col2Nat :=
  if Nat.beq j 0 then M.c0 else if Nat.beq j 1 then M.c1 else if Nat.beq j 2 then M.c2
  else if Nat.beq j 3 then M.c3 else if Nat.beq j 4 then M.c4 else M.c5

def Mat2x6Cols.toZMod5 (M : Mat2x6Cols) : Matrix (Fin 2) (Fin 6) (ZMod 5) :=
  Matrix.of fun r j ↦ (M.col j.val).toZMod5 r
def Mat3x6Cols.toZMod5 (M : Mat3x6Cols) : Matrix (Fin 3) (Fin 6) (ZMod 5) :=
  Matrix.of fun r j ↦ (M.col j.val).toZMod5 r
def Mat4x6Cols.toZMod5 (M : Mat4x6Cols) : Matrix (Fin 4) (Fin 6) (ZMod 5) :=
  Matrix.of fun r j ↦ (M.col j.val).toZMod5 r
def Mat5x6Cols.toZMod5 (M : Mat5x6Cols) : Matrix (Fin 5) (Fin 6) (ZMod 5) :=
  Matrix.of fun r j ↦ (M.col j.val).toZMod5 r

def Col2Nat.Lt5 (c : Col2Nat) : Prop := c.r0 < 5 ∧ c.r1 < 5
def Col3Nat.Lt5 (c : Col3Nat) : Prop := c.r0 < 5 ∧ c.r1 < 5 ∧ c.r2 < 5
def Col4Nat.Lt5 (c : Col4Nat) : Prop := c.r0 < 5 ∧ c.r1 < 5 ∧ c.r2 < 5 ∧ c.r3 < 5

def Mat2x6Cols.Lt5 (M : Mat2x6Cols) : Prop := ∀ j : Fin 6, (M.col j.val).Lt5
def Mat3x6Cols.Lt5 (M : Mat3x6Cols) : Prop := ∀ j : Fin 6, (M.col j.val).Lt5
def Mat4x6Cols.Lt5 (M : Mat4x6Cols) : Prop := ∀ j : Fin 6, (M.col j.val).Lt5

private lemma p1Weight5_val_mem : ∀ x y : ZMod 5, p1Weight5 x.val y.val ∈ W70 := by decide

private lemma p1Weight5_ne_iff_det : ∀ x₁ y₁ x₂ y₂ : ZMod 5,
    (p1Weight5 x₁.val y₁.val ≠ 0 ∧ p1Weight5 x₂.val y₂.val ≠ 0 ∧
     p1Weight5 x₁.val y₁.val ≠ p1Weight5 x₂.val y₂.val) ↔
    x₁ * y₂ - y₁ * x₂ ≠ 0 := by decide

lemma sum_p1Weight5_eq_19608_iff (U5 : Matrix (Fin 2) (Fin 6) (ZMod 5)) :
    (∑ j : Fin 6, p1Weight5 (U5 0 j).val (U5 1 j).val) = 19608 ↔
      ColsPairwiseIndepMod5 U5 := by
  rw [base7_sum_19608_iff (fun j ↦ p1Weight5 (U5 0 j).val (U5 1 j).val)
    (fun j ↦ p1Weight5_val_mem _ _)]
  constructor
  · rintro ⟨hnz, hinj⟩ j₁ j₂ hne
    exact (p1Weight5_ne_iff_det _ _ _ _).mp
      ⟨hnz j₁, hnz j₂, fun heq ↦ hne (hinj heq)⟩
  · intro hind
    refine ⟨fun j ↦ ?_, fun j₁ j₂ heq ↦ ?_⟩
    · let j' : Fin 6 := if j = 0 then 1 else 0
      have hne : j ≠ j' := by
        dsimp [j']; split_ifs with h0; · rw [h0]; decide
        · exact h0
      exact ((p1Weight5_ne_iff_det _ _ _ _).mpr (hind j j' hne)).1
    · by_contra hne
      exact ((p1Weight5_ne_iff_det _ _ _ _).mpr (hind j₁ j₂ hne)).2.2 heq

lemma isAdmMod5_2x6_iff {M : Mat2x6Cols} (hM : M.Lt5) :
    isAdmMod5_2x6 M = true ↔ ColsPairwiseIndepMod5 M.toZMod5 := by
  rcases M with ⟨c0, c1, c2, c3, c4, c5⟩
  unfold isAdmMod5_2x6
  rw [nat_beq_iff]
  simp only [nat_add_eq]
  rw [← sum_p1Weight5_eq_19608_iff, Fin.sum_univ_six]
  have hcol : ∀ j : Fin 6,
      p1Weight5 (((Mat2x6Cols.mk c0 c1 c2 c3 c4 c5).toZMod5 0 j).val)
        (((Mat2x6Cols.mk c0 c1 c2 c3 c4 c5).toZMod5 1 j).val) =
      p1Weight5 (((Mat2x6Cols.mk c0 c1 c2 c3 c4 c5).col j.val).r0)
        (((Mat2x6Cols.mk c0 c1 c2 c3 c4 c5).col j.val).r1) := by
    intro j
    have hj := hM j
    dsimp [Mat2x6Cols.toZMod5, Col2Nat.toZMod5]
    rw [ZMod.val_natCast_of_lt hj.1, ZMod.val_natCast_of_lt hj.2]
  rw [hcol 0, hcol 1, hcol 2, hcol 3, hcol 4, hcol 5]
  dsimp [Mat2x6Cols.col]
  simp only [add_assoc]

def Rref2x4.toZMod5 (q : Rref2x4) : Matrix (Fin 2) (Fin 4) (ZMod 5) :=
  !![(q.a00 : ZMod 5), (q.a01 : ZMod 5), (q.a02 : ZMod 5), (q.a03 : ZMod 5);
     (q.a10 : ZMod 5), (q.a11 : ZMod 5), (q.a12 : ZMod 5), (q.a13 : ZMod 5)]

private lemma q4ColW_eq (M : Mat4x6Cols) (q : Rref2x4) (j : Fin 6) :
    q4ColW (M.col j.val) q.a00 q.a01 q.a02 q.a03 q.a10 q.a11 q.a12 q.a13 =
      p1Weight5 (((q.toZMod5 * M.toZMod5) 0 j).val) (((q.toZMod5 * M.toZMod5) 1 j).val) := by
  rcases hcj : M.col j.val with ⟨r0, r1, r2, r3⟩
  unfold q4ColW; dsimp only
  simp only [nat_mod_eq, nat_add_eq, nat_mul_eq]
  have h0 : ((q.toZMod5 * M.toZMod5) 0 j).val =
      (q.a00 * r0 + q.a01 * r1 + q.a02 * r2 + q.a03 * r3) % 5 := by
    have hval : (q.toZMod5 * M.toZMod5) 0 j =
        ((q.a00 * r0 + q.a01 * r1 + q.a02 * r2 + q.a03 * r3 : ℕ) : ZMod 5) := by
      simp [Rref2x4.toZMod5, Mat4x6Cols.toZMod5, hcj, Col4Nat.toZMod5,
        Matrix.mul_apply, Fin.sum_univ_four]
    rw [hval, ZMod.val_natCast]
  have h1 : ((q.toZMod5 * M.toZMod5) 1 j).val =
      (q.a10 * r0 + q.a11 * r1 + q.a12 * r2 + q.a13 * r3) % 5 := by
    have hval : (q.toZMod5 * M.toZMod5) 1 j =
        ((q.a10 * r0 + q.a11 * r1 + q.a12 * r2 + q.a13 * r3 : ℕ) : ZMod 5) := by
      simp [Rref2x4.toZMod5, Mat4x6Cols.toZMod5, hcj, Col4Nat.toZMod5,
        Matrix.mul_apply, Fin.sum_univ_four]
    rw [hval, ZMod.val_natCast]
  rw [h0, h1]

lemma q4AdmMod5_iff (M : Mat4x6Cols) (q : Rref2x4) :
    q4AdmMod5 M q.a00 q.a01 q.a02 q.a03 q.a10 q.a11 q.a12 q.a13 = true ↔
      ColsPairwiseIndepMod5 (q.toZMod5 * M.toZMod5) := by
  let U5 := q.toZMod5 * M.toZMod5
  have h0 := q4ColW_eq M q 0
  have h1 := q4ColW_eq M q 1
  have h2 := q4ColW_eq M q 2
  have h3 := q4ColW_eq M q 3
  have h4 := q4ColW_eq M q 4
  have h5 := q4ColW_eq M q 5
  rcases M with ⟨c0, c1, c2, c3, c4, c5⟩
  dsimp [Mat4x6Cols.col] at h0 h1 h2 h3 h4 h5
  unfold q4AdmMod5
  simp only [forceNat_eq, h0, h1, h2, h3, h4, h5, nat_add_eq]
  set w0 := p1Weight5 (U5 0 0).val (U5 1 0).val
  set w1 := p1Weight5 (U5 0 1).val (U5 1 1).val
  set w2 := p1Weight5 (U5 0 2).val (U5 1 2).val
  set w3 := p1Weight5 (U5 0 3).val (U5 1 3).val
  set w4 := p1Weight5 (U5 0 4).val (U5 1 4).val
  set w5 := p1Weight5 (U5 0 5).val (U5 1 5).val
  constructor
  · intro h
    cases hw0 : Nat.beq w0 0
    · rw [hw0, ite_bool_false rfl] at h
      cases hw1 : (Nat.beq w1 0 || Nat.beq w1 w0)
      · rw [hw1, ite_bool_false rfl, nat_beq_iff] at h
        apply (sum_p1Weight5_eq_19608_iff U5).mp
        rw [Fin.sum_univ_six]; simpa [w0, w1, w2, w3, w4, w5, add_assoc] using h
      · rw [hw1, ite_bool_true rfl] at h; cases h
    · rw [hw0, ite_bool_true rfl] at h; cases h
  · intro hind
    have hsum := (sum_p1Weight5_eq_19608_iff U5).mpr hind
    have ⟨hnz, hinj⟩ := (base7_sum_19608_iff
      (fun j ↦ p1Weight5 (U5 0 j).val (U5 1 j).val) (fun j ↦ p1Weight5_val_mem _ _)).mp hsum
    have hw0 : Nat.beq w0 0 = false := nat_beq_false_iff.mpr (hnz 0)
    have hw1_0 : Nat.beq w1 0 = false := nat_beq_false_iff.mpr (hnz 1)
    have hw1_w0 : Nat.beq w1 w0 = false :=
      nat_beq_false_iff.mpr (fun heq ↦ (by decide : (1 : Fin 6) ≠ 0) (hinj heq))
    rw [hw0, ite_bool_false rfl, hw1_0, hw1_w0]
    simp only [Bool.false_or]
    rw [ite_bool_false rfl, nat_beq_iff]
    rw [Fin.sum_univ_six] at hsum
    simpa [w0, w1, w2, w3, w4, w5, add_assoc] using hsum

/-! ### Section 3: `𝔽_5` Quotient Projections `piC{5,4,3}Mat`, `isAdmMod5`, & `2 × 4` RREF -/

private lemma invMod5_mul_eq_one {cp : ℕ} (h1 : 1 ≤ cp) (h5 : cp < 5) :
    (cp : ZMod 5) * (invMod5 cp : ZMod 5) = 1 := by
  interval_cases cp <;> decide

private lemma nat_mod5_sub_cast (br bp invp cm : ℕ) (hcm : cm < 5) :
    ((br + 25 - bp * invp % 5 * cm : ℕ) : ZMod 5) =
      (br : ZMod 5) - (bp : ZMod 5) * (invp : ZMod 5) * (cm : ZMod 5) := by
  have hlam : bp * invp % 5 < 5 := Nat.mod_lt _ (by decide)
  have hle : bp * invp % 5 * cm ≤ br + 25 := by nlinarith
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
  have h25 : ((25 : ℕ) : ZMod 5) = 0 := by decide
  rw [h25, add_zero]

private lemma projCol5to4_spec (b : Col5Nat) {p cm0 cm1 cm2 cm3 cm4 : ℕ}
    (hp : p < 5) (hc0 : cm0 < 5) (hc1 : cm1 < 5) (hc2 : cm2 < 5) (hc3 : cm3 < 5) (hc4 : cm4 < 5)
    (hcp1 : 1 ≤ ![cm0, cm1, cm2, cm3, cm4] ⟨p, hp⟩) :
    let cp := ![cm0, cm1, cm2, cm3, cm4] ⟨p, hp⟩
    let b' := projCol5to4 b p (invMod5 cp) cm0 cm1 cm2 cm3 cm4
    let pFin : Fin 5 := ⟨p, hp⟩
    let E : Matrix (Fin 5) (Fin 4) (ZMod 5) :=
      Matrix.of fun i k ↦ if i = pFin.succAbove k then 1 else 0
    b'.Lt5 ∧ ∃ lam : ZMod 5, ∀ i : Fin 5,
      (E *ᵥ b'.toZMod5) i =
        b.toZMod5 i - lam * (![(cm0 : ZMod 5), (cm1 : ZMod 5), (cm2 : ZMod 5),
          (cm3 : ZMod 5), (cm4 : ZMod 5)] i) := by
  rcases b with ⟨br0, br1, br2, br3, br4⟩
  have hcp5 : ![cm0, cm1, cm2, cm3, cm4] ⟨p, hp⟩ < 5 := by
    interval_cases p <;> simpa
  have hinv := invMod5_mul_eq_one hcp1 hcp5
  have hlt5 : ∀ x : ℕ, Nat.mod x 5 < 5 := fun x ↦ Nat.mod_lt x (by decide)
  have hdiag : ∀ (br cm : ℕ), (cm : ZMod 5) * (invMod5 cm : ZMod 5) = 1 →
      (0 : ZMod 5) = (br : ZMod 5) - (br : ZMod 5) * (invMod5 cm : ZMod 5) * (cm : ZMod 5) := by
    intro br cm hi
    calc (0 : ZMod 5) = (br : ZMod 5) * (1 - (cm : ZMod 5) * (invMod5 cm : ZMod 5)) := by
            rw [hi, sub_self, mul_zero]
      _ = _ := by ring
  interval_cases p
  · dsimp [projCol5to4, forceNat, Col4Nat.Lt5, Col4Nat.toZMod5, Col5Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _, hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br0 (invMod5 cm0)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> simp +decide [nat_mod_eq]
    · exact hdiag br0 cm0 hinv
    · exact nat_mod5_sub_cast br1 br0 _ cm1 hc1
    · exact nat_mod5_sub_cast br2 br0 _ cm2 hc2
    · exact nat_mod5_sub_cast br3 br0 _ cm3 hc3
    · exact nat_mod5_sub_cast br4 br0 _ cm4 hc4
  · dsimp [projCol5to4, forceNat, Col4Nat.Lt5, Col4Nat.toZMod5, Col5Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _, hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br1 (invMod5 cm1)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> simp +decide [nat_mod_eq]
    · exact nat_mod5_sub_cast br0 br1 _ cm0 hc0
    · exact hdiag br1 cm1 hinv
    · exact nat_mod5_sub_cast br2 br1 _ cm2 hc2
    · exact nat_mod5_sub_cast br3 br1 _ cm3 hc3
    · exact nat_mod5_sub_cast br4 br1 _ cm4 hc4
  · dsimp [projCol5to4, forceNat, Col4Nat.Lt5, Col4Nat.toZMod5, Col5Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _, hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br2 (invMod5 cm2)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> simp +decide [nat_mod_eq]
    · exact nat_mod5_sub_cast br0 br2 _ cm0 hc0
    · exact nat_mod5_sub_cast br1 br2 _ cm1 hc1
    · exact hdiag br2 cm2 hinv
    · exact nat_mod5_sub_cast br3 br2 _ cm3 hc3
    · exact nat_mod5_sub_cast br4 br2 _ cm4 hc4
  · dsimp [projCol5to4, forceNat, Col4Nat.Lt5, Col4Nat.toZMod5, Col5Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _, hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br3 (invMod5 cm3)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> simp +decide [nat_mod_eq]
    · exact nat_mod5_sub_cast br0 br3 _ cm0 hc0
    · exact nat_mod5_sub_cast br1 br3 _ cm1 hc1
    · exact nat_mod5_sub_cast br2 br3 _ cm2 hc2
    · exact hdiag br3 cm3 hinv
    · exact nat_mod5_sub_cast br4 br3 _ cm4 hc4
  · dsimp [projCol5to4, forceNat, Col4Nat.Lt5, Col4Nat.toZMod5, Col5Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _, hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br4 (invMod5 cm4)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> simp +decide [nat_mod_eq]
    · exact nat_mod5_sub_cast br0 br4 _ cm0 hc0
    · exact nat_mod5_sub_cast br1 br4 _ cm1 hc1
    · exact nat_mod5_sub_cast br2 br4 _ cm2 hc2
    · exact nat_mod5_sub_cast br3 br4 _ cm3 hc3
    · exact hdiag br4 cm4 hinv

private lemma projCol4to3_spec (b : Col4Nat) {p cm0 cm1 cm2 cm3 : ℕ}
    (hp : p < 4) (hc0 : cm0 < 5) (hc1 : cm1 < 5) (hc2 : cm2 < 5) (hc3 : cm3 < 5)
    (hcp1 : 1 ≤ ![cm0, cm1, cm2, cm3] ⟨p, hp⟩) :
    let cp := ![cm0, cm1, cm2, cm3] ⟨p, hp⟩
    let b' := projCol4to3 b p (invMod5 cp) cm0 cm1 cm2 cm3
    let pFin : Fin 4 := ⟨p, hp⟩
    let E : Matrix (Fin 4) (Fin 3) (ZMod 5) :=
      Matrix.of fun i k ↦ if i = pFin.succAbove k then 1 else 0
    b'.Lt5 ∧ ∃ lam : ZMod 5, ∀ i : Fin 4,
      (E *ᵥ b'.toZMod5) i =
        b.toZMod5 i - lam * (![(cm0 : ZMod 5), (cm1 : ZMod 5), (cm2 : ZMod 5), (cm3 : ZMod 5)] i) := by
  rcases b with ⟨br0, br1, br2, br3⟩
  have hcp5 : ![cm0, cm1, cm2, cm3] ⟨p, hp⟩ < 5 := by interval_cases p <;> simpa
  have hinv := invMod5_mul_eq_one hcp1 hcp5
  have hlt5 : ∀ x : ℕ, Nat.mod x 5 < 5 := fun x ↦ Nat.mod_lt x (by decide)
  have hdiag : ∀ (br cm : ℕ), (cm : ZMod 5) * (invMod5 cm : ZMod 5) = 1 →
      (0 : ZMod 5) = (br : ZMod 5) - (br : ZMod 5) * (invMod5 cm : ZMod 5) * (cm : ZMod 5) := by
    intro br cm hi
    calc (0 : ZMod 5) = (br : ZMod 5) * (1 - (cm : ZMod 5) * (invMod5 cm : ZMod 5)) := by
            rw [hi, sub_self, mul_zero]
      _ = _ := by ring
  interval_cases p
  · dsimp [projCol4to3, forceNat, Col3Nat.Lt5, Col3Nat.toZMod5, Col4Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br0 (invMod5 cm0)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> simp +decide [nat_mod_eq]
    · exact hdiag br0 cm0 hinv
    · exact nat_mod5_sub_cast br1 br0 _ cm1 hc1
    · exact nat_mod5_sub_cast br2 br0 _ cm2 hc2
    · exact nat_mod5_sub_cast br3 br0 _ cm3 hc3
  · dsimp [projCol4to3, forceNat, Col3Nat.Lt5, Col3Nat.toZMod5, Col4Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br1 (invMod5 cm1)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> simp +decide [nat_mod_eq]
    · exact nat_mod5_sub_cast br0 br1 _ cm0 hc0
    · exact hdiag br1 cm1 hinv
    · exact nat_mod5_sub_cast br2 br1 _ cm2 hc2
    · exact nat_mod5_sub_cast br3 br1 _ cm3 hc3
  · dsimp [projCol4to3, forceNat, Col3Nat.Lt5, Col3Nat.toZMod5, Col4Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br2 (invMod5 cm2)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> simp +decide [nat_mod_eq]
    · exact nat_mod5_sub_cast br0 br2 _ cm0 hc0
    · exact nat_mod5_sub_cast br1 br2 _ cm1 hc1
    · exact hdiag br2 cm2 hinv
    · exact nat_mod5_sub_cast br3 br2 _ cm3 hc3
  · dsimp [projCol4to3, forceNat, Col3Nat.Lt5, Col3Nat.toZMod5, Col4Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br3 (invMod5 cm3)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> simp +decide [nat_mod_eq]
    · exact nat_mod5_sub_cast br0 br3 _ cm0 hc0
    · exact nat_mod5_sub_cast br1 br3 _ cm1 hc1
    · exact nat_mod5_sub_cast br2 br3 _ cm2 hc2
    · exact hdiag br3 cm3 hinv

private lemma projCol3to2_spec (b : Col3Nat) {p cm0 cm1 cm2 : ℕ}
    (hp : p < 3) (hc0 : cm0 < 5) (hc1 : cm1 < 5) (hc2 : cm2 < 5)
    (hcp1 : 1 ≤ ![cm0, cm1, cm2] ⟨p, hp⟩) :
    let cp := ![cm0, cm1, cm2] ⟨p, hp⟩
    let b' := projCol3to2 b p (invMod5 cp) cm0 cm1 cm2
    let pFin : Fin 3 := ⟨p, hp⟩
    let E : Matrix (Fin 3) (Fin 2) (ZMod 5) :=
      Matrix.of fun i k ↦ if i = pFin.succAbove k then 1 else 0
    b'.Lt5 ∧ ∃ lam : ZMod 5, ∀ i : Fin 3,
      (E *ᵥ b'.toZMod5) i =
        b.toZMod5 i - lam * (![(cm0 : ZMod 5), (cm1 : ZMod 5), (cm2 : ZMod 5)] i) := by
  rcases b with ⟨br0, br1, br2⟩
  have hcp5 : ![cm0, cm1, cm2] ⟨p, hp⟩ < 5 := by interval_cases p <;> simpa
  have hinv := invMod5_mul_eq_one hcp1 hcp5
  have hlt5 : ∀ x : ℕ, Nat.mod x 5 < 5 := fun x ↦ Nat.mod_lt x (by decide)
  have hdiag : ∀ (br cm : ℕ), (cm : ZMod 5) * (invMod5 cm : ZMod 5) = 1 →
      (0 : ZMod 5) = (br : ZMod 5) - (br : ZMod 5) * (invMod5 cm : ZMod 5) * (cm : ZMod 5) := by
    intro br cm hi
    calc (0 : ZMod 5) = (br : ZMod 5) * (1 - (cm : ZMod 5) * (invMod5 cm : ZMod 5)) := by
            rw [hi, sub_self, mul_zero]
      _ = _ := by ring
  interval_cases p
  · dsimp [projCol3to2, forceNat, Col2Nat.Lt5, Col2Nat.toZMod5, Col3Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br0 (invMod5 cm0)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> simp +decide [nat_mod_eq]
    · exact hdiag br0 cm0 hinv
    · exact nat_mod5_sub_cast br1 br0 _ cm1 hc1
    · exact nat_mod5_sub_cast br2 br0 _ cm2 hc2
  · dsimp [projCol3to2, forceNat, Col2Nat.Lt5, Col2Nat.toZMod5, Col3Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br1 (invMod5 cm1)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> simp +decide [nat_mod_eq]
    · exact nat_mod5_sub_cast br0 br1 _ cm0 hc0
    · exact hdiag br1 cm1 hinv
    · exact nat_mod5_sub_cast br2 br1 _ cm2 hc2
  · dsimp [projCol3to2, forceNat, Col2Nat.Lt5, Col2Nat.toZMod5, Col3Nat.toZMod5] at hinv ⊢
    refine ⟨⟨hlt5 _, hlt5 _⟩,
      (((Nat.mod (Nat.mul br2 (invMod5 cm2)) 5 : ℕ)) : ZMod 5), fun i ↦ ?_⟩
    fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> simp +decide [nat_mod_eq]
    · exact nat_mod5_sub_cast br0 br2 _ cm0 hc0
    · exact nat_mod5_sub_cast br1 br2 _ cm1 hc1
    · exact hdiag br2 cm2 hinv

@[simp] private lemma forceCol4_eq {α : Type} (c : Col4Nat) (k : Col4Nat → α) :
    forceCol4 c k = k c := by rcases c; rfl
@[simp] private lemma forceMat4x6Cols_eq {α : Type} (M : Mat4x6Cols) (k : Mat4x6Cols → α) :
    forceMat4x6Cols M k = k M := by rcases M with ⟨⟨⟩,⟨⟩,⟨⟩,⟨⟩,⟨⟩,⟨⟩⟩; rfl
@[simp] private lemma forceCol3_eq {α : Type} (c : Col3Nat) (k : Col3Nat → α) :
    forceCol3 c k = k c := by rcases c; rfl
@[simp] private lemma forceMat3x6Cols_eq {α : Type} (M : Mat3x6Cols) (k : Mat3x6Cols → α) :
    forceMat3x6Cols M k = k M := by rcases M with ⟨⟨⟩,⟨⟩,⟨⟩,⟨⟩,⟨⟩,⟨⟩⟩; rfl
@[simp] private lemma forceMat2x6Cols_eq {α : Type} (M : Mat2x6Cols) (k : Mat2x6Cols → α) :
    forceMat2x6Cols M k = k M := by rcases M with ⟨⟨⟩,⟨⟩,⟨⟩,⟨⟩,⟨⟩,⟨⟩⟩; rfl

lemma piC5Mat_eq_some_spec {bm5 : Mat5x6Cols} {B : Matrix (Fin 5) (Fin 6) ℤ}
    (hbm5 : bm5.toZMod5 = intMatToZMod5 B)
    {A : Matrix (Fin 2) (Fin 5) ℤ} {c : Fin 5 → ℤ}
    (hAc : A *ᵥ c = 0) (hind : ColsPairwiseIndepMod5 (intMatToZMod5 (A * B)))
    {cm0 cm1 cm2 cm3 cm4 : ℕ} {m4 : Mat4x6Cols}
    (hc0 : cm0 < 5 ∧ (cm0 : ZMod 5) = (c 0 : ZMod 5))
    (hc1 : cm1 < 5 ∧ (cm1 : ZMod 5) = (c 1 : ZMod 5))
    (hc2 : cm2 < 5 ∧ (cm2 : ZMod 5) = (c 2 : ZMod 5))
    (hc3 : cm3 < 5 ∧ (cm3 : ZMod 5) = (c 3 : ZMod 5))
    (hc4 : cm4 < 5 ∧ (cm4 : ZMod 5) = (c 4 : ZMod 5))
    (hpi : piC5Mat bm5 cm0 cm1 cm2 cm3 cm4 = some m4) :
    m4.Lt5 ∧ ∃ A4 : Matrix (Fin 2) (Fin 4) (ZMod 5),
      A4 * m4.toZMod5 = intMatToZMod5 (A * B) ∧ ColsPairwiseIndepMod5 (A4 * m4.toZMod5) := by
  have hp_cases :
      ∃ (p cp : ℕ) (hp : p < 5),
        cp = ![cm0, cm1, cm2, cm3, cm4] ⟨p, hp⟩ ∧
        1 ≤ cp ∧
        m4 = Mat4x6Cols.mk
          (projCol5to4 bm5.c0 p (invMod5 cp) cm0 cm1 cm2 cm3 cm4)
          (projCol5to4 bm5.c1 p (invMod5 cp) cm0 cm1 cm2 cm3 cm4)
          (projCol5to4 bm5.c2 p (invMod5 cp) cm0 cm1 cm2 cm3 cm4)
          (projCol5to4 bm5.c3 p (invMod5 cp) cm0 cm1 cm2 cm3 cm4)
          (projCol5to4 bm5.c4 p (invMod5 cp) cm0 cm1 cm2 cm3 cm4)
          (projCol5to4 bm5.c5 p (invMod5 cp) cm0 cm1 cm2 cm3 cm4) := by
    rcases bm5 with ⟨b0, b1, b2, b3, b4, b5⟩
    unfold piC5Mat at hpi
    cases h0 : Nat.beq cm0 0
    · simp only [h0, Bool.not_false, ↓reduceIte, forceNat_eq, forceMat4x6Cols_eq] at hpi
      dsimp [Nat.beq] at hpi
      have hnz := nat_beq_false_iff.mp h0
      exact ⟨0, cm0, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
    · cases h1 : Nat.beq cm1 0
      · simp only [h0, h1, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          forceNat_eq, forceMat4x6Cols_eq] at hpi
        dsimp [Nat.beq] at hpi
        have hnz := nat_beq_false_iff.mp h1
        exact ⟨1, cm1, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
      · cases h2 : Nat.beq cm2 0
        · simp only [h0, h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            forceNat_eq, forceMat4x6Cols_eq] at hpi
          dsimp [Nat.beq] at hpi
          have hnz := nat_beq_false_iff.mp h2
          exact ⟨2, cm2, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
        · cases h3 : Nat.beq cm3 0
          · simp only [h0, h1, h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte, forceNat_eq, forceMat4x6Cols_eq] at hpi
            dsimp [Nat.beq] at hpi
            have hnz := nat_beq_false_iff.mp h3
            exact ⟨3, cm3, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
          · cases h4 : Nat.beq cm4 0
            · simp only [h0, h1, h2, h3, h4, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                ↓reduceIte, forceNat_eq, forceMat4x6Cols_eq] at hpi
              dsimp [Nat.beq] at hpi
              have hnz := nat_beq_false_iff.mp h4
              exact ⟨4, cm4, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
            · simp [h0, h1, h2, h3, h4] at hpi
  rcases hp_cases with ⟨p, cp, hp, hcp_eq, hcp1, hm4_def⟩
  let pFin : Fin 5 := ⟨p, hp⟩
  let E : Matrix (Fin 5) (Fin 4) (ZMod 5) :=
    Matrix.of fun i k ↦ if i = pFin.succAbove k then 1 else 0
  have hcol_spec : ∀ j : Fin 6,
      (m4.col j.val).Lt5 ∧
      ∃ lam : ZMod 5, ∀ i : Fin 5,
        (E *ᵥ (m4.col j.val).toZMod5) i =
          (bm5.col j.val).toZMod5 i - lam * (intVecToZMod5 c i) := by
    intro j
    have hcm_vec : ![(cm0 : ZMod 5), (cm1 : ZMod 5), (cm2 : ZMod 5),
        (cm3 : ZMod 5), (cm4 : ZMod 5)] = intVecToZMod5 c := by
      ext i; fin_cases i
      · exact hc0.2
      · exact hc1.2
      · exact hc2.2
      · exact hc3.2
      · exact hc4.2
    rw [← hcm_vec, hm4_def, hcp_eq]
    rw [hcp_eq] at hcp1
    fin_cases j <;>
      simpa [Mat4x6Cols.col, Mat5x6Cols.col] using
        projCol5to4_spec _ hp hc0.1 hc1.1 hc2.1 hc3.1 hc4.1 hcp1
  have hEq : (intMatToZMod5 A * E) * m4.toZMod5 = intMatToZMod5 (A * B) := by
    have hAc5 : intMatToZMod5 A *ᵥ intVecToZMod5 c = 0 := by
      rw [← intVecToZMod5_mulVec, hAc]; rfl
    rw [Matrix.mul_assoc]
    ext r j
    rcases (hcol_spec j).2 with ⟨lam, hlam⟩
    have hAr0 : ∑ i : Fin 5, intMatToZMod5 A r i * intVecToZMod5 c i = 0 := congrFun hAc5 r
    rw [Matrix.mul_apply]
    calc
      ∑ i : Fin 5, intMatToZMod5 A r i * (E * m4.toZMod5) i j
          = ∑ i : Fin 5, intMatToZMod5 A r i *
              (bm5.toZMod5 i j - lam * intVecToZMod5 c i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            have := hlam i
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Mat4x6Cols.toZMod5,
              Mat5x6Cols.toZMod5] using this
      _ = (intMatToZMod5 A * bm5.toZMod5) r j -
            lam * (∑ i : Fin 5, intMatToZMod5 A r i * intVecToZMod5 c i) := by
            simp only [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = intMatToZMod5 (A * B) r j := by
            rw [hAr0, mul_zero, sub_zero, hbm5, ← intMatToZMod5_mul]
  exact ⟨fun j ↦ (hcol_spec j).1, intMatToZMod5 A * E, hEq, hEq.symm ▸ hind⟩

lemma piC4Mat_eq_some_spec {bm5 : Mat4x6Cols} {B : Matrix (Fin 4) (Fin 6) ℤ}
    (hbm5 : bm5.toZMod5 = intMatToZMod5 B)
    {A : Matrix (Fin 2) (Fin 4) ℤ} {c : Fin 4 → ℤ}
    (hAc : A *ᵥ c = 0) (hind : ColsPairwiseIndepMod5 (intMatToZMod5 (A * B)))
    {cm0 cm1 cm2 cm3 : ℕ} {m3 : Mat3x6Cols}
    (hc0 : cm0 < 5 ∧ (cm0 : ZMod 5) = (c 0 : ZMod 5))
    (hc1 : cm1 < 5 ∧ (cm1 : ZMod 5) = (c 1 : ZMod 5))
    (hc2 : cm2 < 5 ∧ (cm2 : ZMod 5) = (c 2 : ZMod 5))
    (hc3 : cm3 < 5 ∧ (cm3 : ZMod 5) = (c 3 : ZMod 5))
    (hpi : piC4Mat bm5 cm0 cm1 cm2 cm3 = some m3) :
    m3.Lt5 ∧ ∃ A3 : Matrix (Fin 2) (Fin 3) (ZMod 5),
      A3 * m3.toZMod5 = intMatToZMod5 (A * B) ∧ ColsPairwiseIndepMod5 (A3 * m3.toZMod5) := by
  have hp_cases :
      ∃ (p cp : ℕ) (hp : p < 4),
        cp = ![cm0, cm1, cm2, cm3] ⟨p, hp⟩ ∧
        1 ≤ cp ∧
        m3 = Mat3x6Cols.mk
          (projCol4to3 bm5.c0 p (invMod5 cp) cm0 cm1 cm2 cm3)
          (projCol4to3 bm5.c1 p (invMod5 cp) cm0 cm1 cm2 cm3)
          (projCol4to3 bm5.c2 p (invMod5 cp) cm0 cm1 cm2 cm3)
          (projCol4to3 bm5.c3 p (invMod5 cp) cm0 cm1 cm2 cm3)
          (projCol4to3 bm5.c4 p (invMod5 cp) cm0 cm1 cm2 cm3)
          (projCol4to3 bm5.c5 p (invMod5 cp) cm0 cm1 cm2 cm3) := by
    rcases bm5 with ⟨b0, b1, b2, b3, b4, b5⟩
    unfold piC4Mat at hpi
    cases h0 : Nat.beq cm0 0
    · simp only [h0, Bool.not_false, ↓reduceIte, forceNat_eq, forceMat3x6Cols_eq] at hpi
      dsimp [Nat.beq] at hpi
      have hnz := nat_beq_false_iff.mp h0
      exact ⟨0, cm0, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
    · cases h1 : Nat.beq cm1 0
      · simp only [h0, h1, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          forceNat_eq, forceMat3x6Cols_eq] at hpi
        dsimp [Nat.beq] at hpi
        have hnz := nat_beq_false_iff.mp h1
        exact ⟨1, cm1, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
      · cases h2 : Nat.beq cm2 0
        · simp only [h0, h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            forceNat_eq, forceMat3x6Cols_eq] at hpi
          dsimp [Nat.beq] at hpi
          have hnz := nat_beq_false_iff.mp h2
          exact ⟨2, cm2, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
        · cases h3 : Nat.beq cm3 0
          · simp only [h0, h1, h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte, forceNat_eq, forceMat3x6Cols_eq] at hpi
            dsimp [Nat.beq] at hpi
            have hnz := nat_beq_false_iff.mp h3
            exact ⟨3, cm3, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
          · simp [h0, h1, h2, h3] at hpi
  rcases hp_cases with ⟨p, cp, hp, hcp_eq, hcp1, hm3_def⟩
  let pFin : Fin 4 := ⟨p, hp⟩
  let E : Matrix (Fin 4) (Fin 3) (ZMod 5) :=
    Matrix.of fun i k ↦ if i = pFin.succAbove k then 1 else 0
  have hcol_spec : ∀ j : Fin 6,
      (m3.col j.val).Lt5 ∧
      ∃ lam : ZMod 5, ∀ i : Fin 4,
        (E *ᵥ (m3.col j.val).toZMod5) i =
          (bm5.col j.val).toZMod5 i - lam * (intVecToZMod5 c i) := by
    intro j
    have hcm_vec : ![(cm0 : ZMod 5), (cm1 : ZMod 5), (cm2 : ZMod 5), (cm3 : ZMod 5)] =
        intVecToZMod5 c := by
      ext i; fin_cases i
      · exact hc0.2
      · exact hc1.2
      · exact hc2.2
      · exact hc3.2
    rw [← hcm_vec, hm3_def, hcp_eq]
    rw [hcp_eq] at hcp1
    fin_cases j <;>
      simpa [Mat3x6Cols.col, Mat4x6Cols.col] using
        projCol4to3_spec _ hp hc0.1 hc1.1 hc2.1 hc3.1 hcp1
  have hEq : (intMatToZMod5 A * E) * m3.toZMod5 = intMatToZMod5 (A * B) := by
    have hAc5 : intMatToZMod5 A *ᵥ intVecToZMod5 c = 0 := by
      rw [← intVecToZMod5_mulVec, hAc]; rfl
    rw [Matrix.mul_assoc]
    ext r j
    rcases (hcol_spec j).2 with ⟨lam, hlam⟩
    have hAr0 : ∑ i : Fin 4, intMatToZMod5 A r i * intVecToZMod5 c i = 0 := congrFun hAc5 r
    rw [Matrix.mul_apply]
    calc
      ∑ i : Fin 4, intMatToZMod5 A r i * (E * m3.toZMod5) i j
          = ∑ i : Fin 4, intMatToZMod5 A r i *
              (bm5.toZMod5 i j - lam * intVecToZMod5 c i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            have := hlam i
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Mat3x6Cols.toZMod5,
              Mat4x6Cols.toZMod5] using this
      _ = (intMatToZMod5 A * bm5.toZMod5) r j -
            lam * (∑ i : Fin 4, intMatToZMod5 A r i * intVecToZMod5 c i) := by
            simp only [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = intMatToZMod5 (A * B) r j := by
            rw [hAr0, mul_zero, sub_zero, hbm5, ← intMatToZMod5_mul]
  exact ⟨fun j ↦ (hcol_spec j).1, intMatToZMod5 A * E, hEq, hEq.symm ▸ hind⟩

lemma piC3Mat_eq_some_spec {bm5 : Mat3x6Cols} {B : Matrix (Fin 3) (Fin 6) ℤ}
    (hbm5 : bm5.toZMod5 = intMatToZMod5 B)
    {A : Matrix (Fin 2) (Fin 3) ℤ} {c : Fin 3 → ℤ}
    (hAc : A *ᵥ c = 0) (hind : ColsPairwiseIndepMod5 (intMatToZMod5 (A * B)))
    {cm0 cm1 cm2 : ℕ} {m2 : Mat2x6Cols}
    (hc0 : cm0 < 5 ∧ (cm0 : ZMod 5) = (c 0 : ZMod 5))
    (hc1 : cm1 < 5 ∧ (cm1 : ZMod 5) = (c 1 : ZMod 5))
    (hc2 : cm2 < 5 ∧ (cm2 : ZMod 5) = (c 2 : ZMod 5))
    (hpi : piC3Mat bm5 cm0 cm1 cm2 = some m2) :
    m2.Lt5 ∧ ColsPairwiseIndepMod5 m2.toZMod5 ∧ isAdmMod5_2x6 m2 = true := by
  have hp_cases :
      ∃ (p cp : ℕ) (hp : p < 3),
        cp = ![cm0, cm1, cm2] ⟨p, hp⟩ ∧
        1 ≤ cp ∧
        m2 = Mat2x6Cols.mk
          (projCol3to2 bm5.c0 p (invMod5 cp) cm0 cm1 cm2)
          (projCol3to2 bm5.c1 p (invMod5 cp) cm0 cm1 cm2)
          (projCol3to2 bm5.c2 p (invMod5 cp) cm0 cm1 cm2)
          (projCol3to2 bm5.c3 p (invMod5 cp) cm0 cm1 cm2)
          (projCol3to2 bm5.c4 p (invMod5 cp) cm0 cm1 cm2)
          (projCol3to2 bm5.c5 p (invMod5 cp) cm0 cm1 cm2) := by
    rcases bm5 with ⟨b0, b1, b2, b3, b4, b5⟩
    unfold piC3Mat at hpi
    cases h0 : Nat.beq cm0 0
    · simp only [h0, Bool.not_false, ↓reduceIte, forceNat_eq, forceMat2x6Cols_eq] at hpi
      dsimp [Nat.beq] at hpi
      have hnz := nat_beq_false_iff.mp h0
      exact ⟨0, cm0, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
    · cases h1 : Nat.beq cm1 0
      · simp only [h0, h1, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          forceNat_eq, forceMat2x6Cols_eq] at hpi
        dsimp [Nat.beq] at hpi
        have hnz := nat_beq_false_iff.mp h1
        exact ⟨1, cm1, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
      · cases h2 : Nat.beq cm2 0
        · simp only [h0, h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            forceNat_eq, forceMat2x6Cols_eq] at hpi
          dsimp [Nat.beq] at hpi
          have hnz := nat_beq_false_iff.mp h2
          exact ⟨2, cm2, by decide, rfl, by omega, (Option.some.inj hpi).symm⟩
        · simp [h0, h1, h2] at hpi
  rcases hp_cases with ⟨p, cp, hp, hcp_eq, hcp1, hm2_def⟩
  let pFin : Fin 3 := ⟨p, hp⟩
  let E : Matrix (Fin 3) (Fin 2) (ZMod 5) :=
    Matrix.of fun i k ↦ if i = pFin.succAbove k then 1 else 0
  have hcol_spec : ∀ j : Fin 6,
      (m2.col j.val).Lt5 ∧
      ∃ lam : ZMod 5, ∀ i : Fin 3,
        (E *ᵥ (m2.col j.val).toZMod5) i =
          (bm5.col j.val).toZMod5 i - lam * (intVecToZMod5 c i) := by
    intro j
    have hcm_vec : ![(cm0 : ZMod 5), (cm1 : ZMod 5), (cm2 : ZMod 5)] = intVecToZMod5 c := by
      ext i; fin_cases i
      · exact hc0.2
      · exact hc1.2
      · exact hc2.2
    rw [← hcm_vec, hm2_def, hcp_eq]
    rw [hcp_eq] at hcp1
    fin_cases j <;>
      simpa [Mat2x6Cols.col, Mat3x6Cols.col] using
        projCol3to2_spec _ hp hc0.1 hc1.1 hc2.1 hcp1
  have hEq : (intMatToZMod5 A * E) * m2.toZMod5 = intMatToZMod5 (A * B) := by
    have hAc5 : intMatToZMod5 A *ᵥ intVecToZMod5 c = 0 := by
      rw [← intVecToZMod5_mulVec, hAc]; rfl
    rw [Matrix.mul_assoc]
    ext r j
    rcases (hcol_spec j).2 with ⟨lam, hlam⟩
    have hAr0 : ∑ i : Fin 3, intMatToZMod5 A r i * intVecToZMod5 c i = 0 := congrFun hAc5 r
    rw [Matrix.mul_apply]
    calc
      ∑ i : Fin 3, intMatToZMod5 A r i * (E * m2.toZMod5) i j
          = ∑ i : Fin 3, intMatToZMod5 A r i *
              (bm5.toZMod5 i j - lam * intVecToZMod5 c i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            have := hlam i
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Mat2x6Cols.toZMod5,
              Mat3x6Cols.toZMod5] using this
      _ = (intMatToZMod5 A * bm5.toZMod5) r j -
            lam * (∑ i : Fin 3, intMatToZMod5 A r i * intVecToZMod5 c i) := by
            simp only [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = intMatToZMod5 (A * B) r j := by
            rw [hAr0, mul_zero, sub_zero, hbm5, ← intMatToZMod5_mul]
  have hLt5 : m2.Lt5 := fun j ↦ (hcol_spec j).1
  have hind2 : ColsPairwiseIndepMod5 m2.toZMod5 :=
    ColsPairwiseIndepMod5.of_mul_left (hEq.symm ▸ hind)
  exact ⟨hLt5, hind2, (isAdmMod5_2x6_iff hLt5).mpr hind2⟩

private lemma col4Nz_of_indep {A4 : Matrix (Fin 2) (Fin 4) (ZMod 5)} {M : Mat4x6Cols}
    (hind : ColsPairwiseIndepMod5 (A4 * M.toZMod5)) (j : Fin 6) :
    col4Nz (M.col j.val) = true := by
  by_contra hfalse
  have hf : col4Nz (M.col j.val) = false := Bool.eq_false_iff.mpr hfalse
  rcases hcj : M.col j.val with ⟨r0, r1, r2, r3⟩
  rw [hcj] at hf
  unfold col4Nz at hf
  simp only [Bool.not_eq_false', Bool.and_eq_true, nat_beq_iff] at hf
  rcases hf with ⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩
  have hcol0 : ∀ i : Fin 4, M.toZMod5 i j = 0 := by
    intro i; dsimp [Mat4x6Cols.toZMod5]; rw [hcj]
    fin_cases i <;> simp [Col4Nat.toZMod5, hr0, hr1, hr2, hr3]
  have hAcol0 : ∀ r : Fin 2, (A4 * M.toZMod5) r j = 0 := by
    intro r; simp [Matrix.mul_apply, hcol0]
  rcases hind.col_ne_zero j with h | h <;> exact h (hAcol0 _)

private lemma col4NonProp_of_indep {A4 : Matrix (Fin 2) (Fin 4) (ZMod 5)} {M : Mat4x6Cols}
    (hind : ColsPairwiseIndepMod5 (A4 * M.toZMod5)) {j₁ j₂ : Fin 6} (hne : j₁ ≠ j₂) :
    col4NonProp (M.col j₁.val) (M.col j₂.val) = true := by
  have hC : ∀ mu : ℕ, col4NonPropC (M.col j₁.val) (M.col j₂.val) mu = true := by
    intro mu
    by_contra hfalse
    have hf : col4NonPropC (M.col j₁.val) (M.col j₂.val) mu = false := Bool.eq_false_iff.mpr hfalse
    rcases hc1 : M.col j₁.val with ⟨u0, u1, u2, u3⟩
    rcases hc2 : M.col j₂.val with ⟨v0, v1, v2, v3⟩
    rw [hc1, hc2] at hf
    unfold col4NonPropC at hf
    simp only [Bool.not_eq_false', Bool.and_eq_true, nat_beq_iff, nat_mod_eq, nat_mul_eq] at hf
    rcases hf with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have hprop : ∀ i : Fin 4, M.toZMod5 i j₁ = (mu : ZMod 5) * M.toZMod5 i j₂ := by
      intro i; dsimp [Mat4x6Cols.toZMod5]; rw [hc1, hc2]
      fin_cases i
      · dsimp [Col4Nat.toZMod5]; rw [h0, ZMod.natCast_mod, Nat.cast_mul]
      · dsimp [Col4Nat.toZMod5]; rw [h1, ZMod.natCast_mod, Nat.cast_mul]
      · dsimp [Col4Nat.toZMod5]; rw [h2, ZMod.natCast_mod, Nat.cast_mul]
      · dsimp [Col4Nat.toZMod5]; rw [h3, ZMod.natCast_mod, Nat.cast_mul]
    have hAprop : ∀ r : Fin 2, (A4 * M.toZMod5) r j₁ = (mu : ZMod 5) * (A4 * M.toZMod5) r j₂ := by
      intro r; simp only [Matrix.mul_apply, hprop, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    apply hind j₁ j₂ hne
    rw [hAprop 0, hAprop 1]; ring
  unfold col4NonProp
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hC 1, hC 2⟩, hC 3⟩, hC 4⟩

lemma isAdmMod5_4x6_of_colsPairwiseIndep {A4 : Matrix (Fin 2) (Fin 4) (ZMod 5)} {M : Mat4x6Cols}
    (hind : ColsPairwiseIndepMod5 (A4 * M.toZMod5)) :
    isAdmMod5_4x6 M = true := by
  have hz0 := col4Nz_of_indep hind 0; have hz1 := col4Nz_of_indep hind 1
  have hz2 := col4Nz_of_indep hind 2; have hz3 := col4Nz_of_indep hind 3
  have hz4 := col4Nz_of_indep hind 4; have hz5 := col4Nz_of_indep hind 5
  have hp01 := col4NonProp_of_indep hind (j₁ := 0) (j₂ := 1) (by decide)
  have hp02 := col4NonProp_of_indep hind (j₁ := 0) (j₂ := 2) (by decide)
  have hp03 := col4NonProp_of_indep hind (j₁ := 0) (j₂ := 3) (by decide)
  have hp04 := col4NonProp_of_indep hind (j₁ := 0) (j₂ := 4) (by decide)
  have hp05 := col4NonProp_of_indep hind (j₁ := 0) (j₂ := 5) (by decide)
  have hp12 := col4NonProp_of_indep hind (j₁ := 1) (j₂ := 2) (by decide)
  have hp13 := col4NonProp_of_indep hind (j₁ := 1) (j₂ := 3) (by decide)
  have hp14 := col4NonProp_of_indep hind (j₁ := 1) (j₂ := 4) (by decide)
  have hp15 := col4NonProp_of_indep hind (j₁ := 1) (j₂ := 5) (by decide)
  have hp23 := col4NonProp_of_indep hind (j₁ := 2) (j₂ := 3) (by decide)
  have hp24 := col4NonProp_of_indep hind (j₁ := 2) (j₂ := 4) (by decide)
  have hp25 := col4NonProp_of_indep hind (j₁ := 2) (j₂ := 5) (by decide)
  have hp34 := col4NonProp_of_indep hind (j₁ := 3) (j₂ := 4) (by decide)
  have hp35 := col4NonProp_of_indep hind (j₁ := 3) (j₂ := 5) (by decide)
  have hp45 := col4NonProp_of_indep hind (j₁ := 4) (j₂ := 5) (by decide)
  rcases M with ⟨c0, c1, c2, c3, c4, c5⟩
  dsimp [Mat4x6Cols.col] at *
  unfold isAdmMod5_4x6
  simp [*]

private lemma col3Nz_of_indep {A3 : Matrix (Fin 2) (Fin 3) (ZMod 5)} {M : Mat3x6Cols}
    (hind : ColsPairwiseIndepMod5 (A3 * M.toZMod5)) (j : Fin 6) :
    col3Nz (M.col j.val) = true := by
  by_contra hfalse
  have hf : col3Nz (M.col j.val) = false := Bool.eq_false_iff.mpr hfalse
  rcases hcj : M.col j.val with ⟨r0, r1, r2⟩
  rw [hcj] at hf
  unfold col3Nz at hf
  simp only [Bool.not_eq_false', Bool.and_eq_true, nat_beq_iff] at hf
  rcases hf with ⟨⟨hr0, hr1⟩, hr2⟩
  have hcol0 : ∀ i : Fin 3, M.toZMod5 i j = 0 := by
    intro i; dsimp [Mat3x6Cols.toZMod5]; rw [hcj]
    fin_cases i <;> simp [Col3Nat.toZMod5, hr0, hr1, hr2]
  have hAcol0 : ∀ r : Fin 2, (A3 * M.toZMod5) r j = 0 := by
    intro r; simp [Matrix.mul_apply, hcol0]
  rcases hind.col_ne_zero j with h | h <;> exact h (hAcol0 _)

private lemma col3NonProp_of_indep {A3 : Matrix (Fin 2) (Fin 3) (ZMod 5)} {M : Mat3x6Cols}
    (hind : ColsPairwiseIndepMod5 (A3 * M.toZMod5)) {j₁ j₂ : Fin 6} (hne : j₁ ≠ j₂) :
    col3NonProp (M.col j₁.val) (M.col j₂.val) = true := by
  have hC : ∀ mu : ℕ, col3NonPropC (M.col j₁.val) (M.col j₂.val) mu = true := by
    intro mu
    by_contra hfalse
    have hf : col3NonPropC (M.col j₁.val) (M.col j₂.val) mu = false := Bool.eq_false_iff.mpr hfalse
    rcases hc1 : M.col j₁.val with ⟨u0, u1, u2⟩
    rcases hc2 : M.col j₂.val with ⟨v0, v1, v2⟩
    rw [hc1, hc2] at hf
    unfold col3NonPropC at hf
    simp only [Bool.not_eq_false', Bool.and_eq_true, nat_beq_iff, nat_mod_eq, nat_mul_eq] at hf
    rcases hf with ⟨⟨h0, h1⟩, h2⟩
    have hprop : ∀ i : Fin 3, M.toZMod5 i j₁ = (mu : ZMod 5) * M.toZMod5 i j₂ := by
      intro i; dsimp [Mat3x6Cols.toZMod5]; rw [hc1, hc2]
      fin_cases i
      · dsimp [Col3Nat.toZMod5]; rw [h0, ZMod.natCast_mod, Nat.cast_mul]
      · dsimp [Col3Nat.toZMod5]; rw [h1, ZMod.natCast_mod, Nat.cast_mul]
      · dsimp [Col3Nat.toZMod5]; rw [h2, ZMod.natCast_mod, Nat.cast_mul]
    have hAprop : ∀ r : Fin 2, (A3 * M.toZMod5) r j₁ = (mu : ZMod 5) * (A3 * M.toZMod5) r j₂ := by
      intro r; simp only [Matrix.mul_apply, hprop, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    apply hind j₁ j₂ hne
    rw [hAprop 0, hAprop 1]; ring
  unfold col3NonProp
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hC 1, hC 2⟩, hC 3⟩, hC 4⟩

lemma isAdmMod5_3x6_of_colsPairwiseIndep {A3 : Matrix (Fin 2) (Fin 3) (ZMod 5)} {M : Mat3x6Cols}
    (hind : ColsPairwiseIndepMod5 (A3 * M.toZMod5)) :
    isAdmMod5_3x6 M = true := by
  have hz0 := col3Nz_of_indep hind 0; have hz1 := col3Nz_of_indep hind 1
  have hz2 := col3Nz_of_indep hind 2; have hz3 := col3Nz_of_indep hind 3
  have hz4 := col3Nz_of_indep hind 4; have hz5 := col3Nz_of_indep hind 5
  have hp01 := col3NonProp_of_indep hind (j₁ := 0) (j₂ := 1) (by decide)
  have hp02 := col3NonProp_of_indep hind (j₁ := 0) (j₂ := 2) (by decide)
  have hp03 := col3NonProp_of_indep hind (j₁ := 0) (j₂ := 3) (by decide)
  have hp04 := col3NonProp_of_indep hind (j₁ := 0) (j₂ := 4) (by decide)
  have hp05 := col3NonProp_of_indep hind (j₁ := 0) (j₂ := 5) (by decide)
  have hp12 := col3NonProp_of_indep hind (j₁ := 1) (j₂ := 2) (by decide)
  have hp13 := col3NonProp_of_indep hind (j₁ := 1) (j₂ := 3) (by decide)
  have hp14 := col3NonProp_of_indep hind (j₁ := 1) (j₂ := 4) (by decide)
  have hp15 := col3NonProp_of_indep hind (j₁ := 1) (j₂ := 5) (by decide)
  have hp23 := col3NonProp_of_indep hind (j₁ := 2) (j₂ := 3) (by decide)
  have hp24 := col3NonProp_of_indep hind (j₁ := 2) (j₂ := 4) (by decide)
  have hp25 := col3NonProp_of_indep hind (j₁ := 2) (j₂ := 5) (by decide)
  have hp34 := col3NonProp_of_indep hind (j₁ := 3) (j₂ := 4) (by decide)
  have hp35 := col3NonProp_of_indep hind (j₁ := 3) (j₂ := 5) (by decide)
  have hp45 := col3NonProp_of_indep hind (j₁ := 4) (j₂ := 5) (by decide)
  rcases M with ⟨c0, c1, c2, c3, c4, c5⟩
  dsimp [Mat3x6Cols.col] at *
  unfold isAdmMod5_3x6
  simp [*]

/-! #### `2 × 4` RREF Reduction over `ZMod 5` -/

private lemma val_mem_vals5 (x : ZMod 5) : x.val ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
  have h := x.val_lt
  interval_cases x.val <;> simp

private lemma all5_eq_true {f : ℕ → Bool} (h : all5 f = true) {k : ℕ}
    (hk : k ∈ ([0, 1, 2, 3, 4] : List ℕ)) : f k = true := by
  unfold all5 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> assumption

private def rrefPivotInv (A4 : Matrix (Fin 2) (Fin 4) (ZMod 5)) (p₁ p₂ : Fin 4) :
    Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  let d := A4 0 p₁ * A4 1 p₂ - A4 1 p₁ * A4 0 p₂
  !![d⁻¹ * A4 1 p₂, -(d⁻¹ * A4 0 p₂); -(d⁻¹ * A4 1 p₁), d⁻¹ * A4 0 p₁]

private lemma rrefPivotInv_det_ne_zero {A4 : Matrix (Fin 2) (Fin 4) (ZMod 5)} {p₁ p₂ : Fin 4}
    (hd : A4 0 p₁ * A4 1 p₂ - A4 1 p₁ * A4 0 p₂ ≠ 0) :
    let G := rrefPivotInv A4 p₁ p₂
    G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0 := by
  dsimp [rrefPivotInv]
  set d := A4 0 p₁ * A4 1 p₂ - A4 1 p₁ * A4 0 p₂
  have hid : (d⁻¹ * A4 1 p₂) * (d⁻¹ * A4 0 p₁) - -(d⁻¹ * A4 0 p₂) * -(d⁻¹ * A4 1 p₁) =
      d⁻¹ * (d⁻¹ * d) := by ring
  rw [hid, inv_mul_cancel₀ hd, mul_one]
  exact inv_ne_zero hd

private lemma rrefPivotInv_pivots {A4 : Matrix (Fin 2) (Fin 4) (ZMod 5)} {p₁ p₂ : Fin 4}
    (hd : A4 0 p₁ * A4 1 p₂ - A4 1 p₁ * A4 0 p₂ ≠ 0) :
    (rrefPivotInv A4 p₁ p₂ * A4) 0 p₁ = 1 ∧
    (rrefPivotInv A4 p₁ p₂ * A4) 1 p₁ = 0 ∧
    (rrefPivotInv A4 p₁ p₂ * A4) 0 p₂ = 0 ∧
    (rrefPivotInv A4 p₁ p₂ * A4) 1 p₂ = 1 := by
  dsimp [rrefPivotInv]
  set d := A4 0 p₁ * A4 1 p₂ - A4 1 p₁ * A4 0 p₂
  have hd_inv : d⁻¹ * d = 1 := inv_mul_cancel₀ hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp
    calc d⁻¹ * A4 1 p₂ * A4 0 p₁ + -(d⁻¹ * A4 0 p₂) * A4 1 p₁ = d⁻¹ * d := by ring
      _ = 1 := hd_inv
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp
    calc -(d⁻¹ * A4 1 p₁) * A4 0 p₂ + d⁻¹ * A4 0 p₁ * A4 1 p₂ = d⁻¹ * d := by ring
      _ = 1 := hd_inv

lemma exists_rref2x4_of_colsPairwiseIndep
    {A4 : Matrix (Fin 2) (Fin 4) (ZMod 5)} {M4 : Matrix (Fin 4) (Fin 6) (ZMod 5)}
    (hind : ColsPairwiseIndepMod5 (A4 * M4)) :
    ∃ (G : Matrix (Fin 2) (Fin 2) (ZMod 5)) (q : Rref2x4),
      q ∈ allRref2x4 ∧
      (G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0) ∧
      q.toZMod5 = G * A4 ∧
      ColsPairwiseIndepMod5 (q.toZMod5 * M4) := by
  let detA (i j : Fin 4) : ZMod 5 := A4 0 i * A4 1 j - A4 1 i * A4 0 j
  have hex_minor : detA 0 1 ≠ 0 ∨ detA 0 2 ≠ 0 ∨ detA 0 3 ≠ 0 ∨
      detA 1 2 ≠ 0 ∨ detA 1 3 ≠ 0 ∨ detA 2 3 ≠ 0 := by
    by_contra hall0
    push Not at hall0
    rcases hall0 with ⟨h01, h02, h03, h12, h13, h23⟩
    have hdet_all : ∀ k₁ k₂ : Fin 4, detA k₁ k₂ = 0 := by
      intro k₁ k₂
      fin_cases k₁ <;> fin_cases k₂ <;>
        first | (dsimp [detA]; ring) | exact h01 | exact h02 | exact h03
              | exact h12 | exact h13 | exact h23
              | (dsimp [detA] at *; linear_combination -h01)
              | (dsimp [detA] at *; linear_combination -h02)
              | (dsimp [detA] at *; linear_combination -h03)
              | (dsimp [detA] at *; linear_combination -h12)
              | (dsimp [detA] at *; linear_combination -h13)
              | (dsimp [detA] at *; linear_combination -h23)
    apply hind 0 1 (by decide)
    have hcb : (A4 * M4) 0 0 * (A4 * M4) 1 1 - (A4 * M4) 1 0 * (A4 * M4) 0 1 =
        ∑ k₁ : Fin 4, ∑ k₂ : Fin 4, detA k₁ k₂ * (M4 k₁ 0 * M4 k₂ 1) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four, detA]; ring
    rw [hcb]
    simp [hdet_all]
  -- Helper packaging `(G, q)` once `q ∈ allRref2x4` and `q.toZMod5 = G * A4`:
  suffices hmain : ∃ (G : Matrix (Fin 2) (Fin 2) (ZMod 5)) (q : Rref2x4),
      q ∈ allRref2x4 ∧ (G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0) ∧ q.toZMod5 = G * A4 by
    rcases hmain with ⟨G, q, hq_mem, hG, hq_eq⟩
    refine ⟨G, q, hq_mem, hG, hq_eq, ?_⟩
    rw [hq_eq, Matrix.mul_assoc]
    exact hind.mul_left_of_det_ne_zero hG
  by_cases hc0 : A4 0 0 ≠ 0 ∨ A4 1 0 ≠ 0
  · -- First nonzero column is `p₁ = 0`: at least one of `detA 0 1`, `detA 0 2`, `detA 0 3` is `≠ 0`.
    have h0_has : detA 0 1 ≠ 0 ∨ detA 0 2 ≠ 0 ∨ detA 0 3 ≠ 0 := by
      by_contra hno
      push Not at hno
      rcases hno with ⟨h01, h02, h03⟩
      have hprop : ∀ j : Fin 4, ∃ μ : ZMod 5, A4 0 j = μ * A4 0 0 ∧ A4 1 j = μ * A4 1 0 := by
        intro j
        have hdj : A4 0 0 * A4 1 j - A4 1 0 * A4 0 j = 0 := by
          fin_cases j
          · change A4 0 0 * A4 1 0 - A4 1 0 * A4 0 0 = 0; ring
          · exact h01
          · exact h02
          · exact h03
        rcases hc0 with h00 | h10
        · refine ⟨A4 0 j * (A4 0 0)⁻¹, by rw [mul_assoc, inv_mul_cancel₀ h00, mul_one], ?_⟩
          apply mul_left_cancel₀ h00
          calc A4 0 0 * A4 1 j = A4 1 0 * A4 0 j := sub_eq_zero.mp hdj
            _ = A4 0 0 * (A4 0 j * (A4 0 0)⁻¹ * A4 1 0) := by
                rw [show A4 0 0 * (A4 0 j * (A4 0 0)⁻¹ * A4 1 0) =
                  (A4 0 0 * (A4 0 0)⁻¹) * (A4 1 0 * A4 0 j) by ring,
                  mul_inv_cancel₀ h00, one_mul]
        · refine ⟨A4 1 j * (A4 1 0)⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel₀ h10, mul_one]⟩
          apply mul_left_cancel₀ h10
          calc A4 1 0 * A4 0 j = A4 0 0 * A4 1 j := (sub_eq_zero.mp hdj).symm
            _ = A4 1 0 * (A4 1 j * (A4 1 0)⁻¹ * A4 0 0) := by
                rw [show A4 1 0 * (A4 1 j * (A4 1 0)⁻¹ * A4 0 0) =
                  (A4 1 0 * (A4 1 0)⁻¹) * (A4 0 0 * A4 1 j) by ring,
                  mul_inv_cancel₀ h10, one_mul]
      have hall_z : ∀ i j : Fin 4, detA i j = 0 := by
        intro i j
        rcases hprop i with ⟨μ₁, hi0, hi1⟩
        rcases hprop j with ⟨μ₂, hj0, hj1⟩
        dsimp [detA]; rw [hi0, hi1, hj0, hj1]; ring
      rcases hex_minor with h | h | h | h | h | h <;> exact h (hall_z _ _)
    by_cases h01 : detA 0 1 ≠ 0
    · -- Pivots `(0, 1)`
      let G := rrefPivotInv A4 0 1
      let Q := G * A4
      have hpiv := rrefPivotInv_pivots h01
      let q : Rref2x4 := ⟨1, 0, (Q 0 2).val, (Q 0 3).val, 0, 1, (Q 1 2).val, (Q 1 3).val⟩
      refine ⟨G, q, ?_, rrefPivotInv_det_ne_zero h01, ?_⟩
      · unfold allRref2x4
        simp only [List.mem_append, List.mem_flatMap, List.mem_map]
        left; left; left; left; left
        exact ⟨(Q 0 2).val, val_mem_vals5 _, (Q 0 3).val, val_mem_vals5 _,
               (Q 1 2).val, val_mem_vals5 _, (Q 1 3).val, val_mem_vals5 _, rfl⟩
      · dsimp [q, Q, G, Rref2x4.toZMod5] at *
        ext r k; fin_cases r <;> fin_cases k <;>
          simp [hpiv.1, hpiv.2.1, hpiv.2.2.1, hpiv.2.2.2]
    · push Not at h01
      by_cases h02 : detA 0 2 ≠ 0
      · -- Pivots `(0, 2)` (`detA 0 1 = 0`, so `(Q 1 1) = 0`)
        let G := rrefPivotInv A4 0 2
        let Q := G * A4
        have hpiv := rrefPivotInv_pivots h02
        have hQ11 : Q 1 1 = 0 := by
          dsimp [Q, G, rrefPivotInv]
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp
          have hd : detA 0 1 = 0 := h01
          dsimp [detA] at hd
          linear_combination (A4 0 0 * A4 1 2 - A4 1 0 * A4 0 2)⁻¹ * hd
        let q : Rref2x4 := ⟨1, (Q 0 1).val, 0, (Q 0 3).val, 0, 0, 1, (Q 1 3).val⟩
        refine ⟨G, q, ?_, rrefPivotInv_det_ne_zero h02, ?_⟩
        · unfold allRref2x4
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; left; left; right
          exact ⟨(Q 0 1).val, val_mem_vals5 _, (Q 0 3).val, val_mem_vals5 _,
                 (Q 1 3).val, val_mem_vals5 _, rfl⟩
        · dsimp [q, Q, G, Rref2x4.toZMod5] at *
          ext r k; fin_cases r <;> fin_cases k <;>
            simp [hpiv.1, hpiv.2.1, hpiv.2.2.1, hpiv.2.2.2, hQ11]
      · push Not at h02
        have h03 : detA 0 3 ≠ 0 := by
          rcases h0_has with h | h | h
          · exact False.elim (h h01)
          · exact False.elim (h h02)
          · exact h
        -- Pivots `(0, 3)` (`detA 0 1 = 0` and `detA 0 2 = 0`)
        let G := rrefPivotInv A4 0 3
        let Q := G * A4
        have hpiv := rrefPivotInv_pivots h03
        have hQ11 : Q 1 1 = 0 := by
          dsimp [Q, G, rrefPivotInv]
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp
          dsimp [detA] at h01
          linear_combination (A4 0 0 * A4 1 3 - A4 1 0 * A4 0 3)⁻¹ * h01
        have hQ12 : Q 1 2 = 0 := by
          dsimp [Q, G, rrefPivotInv]
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp
          dsimp [detA] at h02
          linear_combination (A4 0 0 * A4 1 3 - A4 1 0 * A4 0 3)⁻¹ * h02
        let q : Rref2x4 := ⟨1, (Q 0 1).val, (Q 0 2).val, 0, 0, 0, 0, 1⟩
        refine ⟨G, q, ?_, rrefPivotInv_det_ne_zero h03, ?_⟩
        · unfold allRref2x4
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; left; right
          exact ⟨(Q 0 1).val, val_mem_vals5 _, (Q 0 2).val, val_mem_vals5 _, rfl⟩
        · dsimp [q, Q, G, Rref2x4.toZMod5] at *
          ext r k; fin_cases r <;> fin_cases k <;>
            simp [hpiv.1, hpiv.2.1, hpiv.2.2.1, hpiv.2.2.2, hQ11, hQ12]
  · push Not at hc0
    by_cases hc1 : A4 0 1 ≠ 0 ∨ A4 1 1 ≠ 0
    · -- `col 0 = 0`, first nonzero column is `p₁ = 1`
      have h1_has : detA 1 2 ≠ 0 ∨ detA 1 3 ≠ 0 := by
        by_contra hno
        push Not at hno
        rcases hno with ⟨h12, h13⟩
        have h0z : ∀ j : Fin 4, detA 0 j = 0 := by
          intro j; dsimp [detA]; rw [hc0.1, hc0.2]; ring
        have h23 : detA 2 3 = 0 := by
          rcases hc1 with h01 | h11
          · have h2 : A4 1 2 = A4 0 2 * (A4 0 1)⁻¹ * A4 1 1 := by
              apply mul_left_cancel₀ h01
              dsimp [detA] at h12
              calc A4 0 1 * A4 1 2 = A4 1 1 * A4 0 2 := sub_eq_zero.mp h12
                _ = A4 0 1 * (A4 0 2 * (A4 0 1)⁻¹ * A4 1 1) := by
                    rw [show A4 0 1 * (A4 0 2 * (A4 0 1)⁻¹ * A4 1 1) =
                      (A4 0 1 * (A4 0 1)⁻¹) * (A4 1 1 * A4 0 2) by ring,
                      mul_inv_cancel₀ h01, one_mul]
            have h3 : A4 1 3 = A4 0 3 * (A4 0 1)⁻¹ * A4 1 1 := by
              apply mul_left_cancel₀ h01
              dsimp [detA] at h13
              calc A4 0 1 * A4 1 3 = A4 1 1 * A4 0 3 := sub_eq_zero.mp h13
                _ = A4 0 1 * (A4 0 3 * (A4 0 1)⁻¹ * A4 1 1) := by
                    rw [show A4 0 1 * (A4 0 3 * (A4 0 1)⁻¹ * A4 1 1) =
                      (A4 0 1 * (A4 0 1)⁻¹) * (A4 1 1 * A4 0 3) by ring,
                      mul_inv_cancel₀ h01, one_mul]
            dsimp [detA]; rw [h2, h3]; ring
          · have h2 : A4 0 2 = A4 1 2 * (A4 1 1)⁻¹ * A4 0 1 := by
              apply mul_left_cancel₀ h11
              dsimp [detA] at h12
              calc A4 1 1 * A4 0 2 = A4 0 1 * A4 1 2 := (sub_eq_zero.mp h12).symm
                _ = A4 1 1 * (A4 1 2 * (A4 1 1)⁻¹ * A4 0 1) := by
                    rw [show A4 1 1 * (A4 1 2 * (A4 1 1)⁻¹ * A4 0 1) =
                      (A4 1 1 * (A4 1 1)⁻¹) * (A4 0 1 * A4 1 2) by ring,
                      mul_inv_cancel₀ h11, one_mul]
            have h3 : A4 0 3 = A4 1 3 * (A4 1 1)⁻¹ * A4 0 1 := by
              apply mul_left_cancel₀ h11
              dsimp [detA] at h13
              calc A4 1 1 * A4 0 3 = A4 0 1 * A4 1 3 := (sub_eq_zero.mp h13).symm
                _ = A4 1 1 * (A4 1 3 * (A4 1 1)⁻¹ * A4 0 1) := by
                    rw [show A4 1 1 * (A4 1 3 * (A4 1 1)⁻¹ * A4 0 1) =
                      (A4 1 1 * (A4 1 1)⁻¹) * (A4 0 1 * A4 1 3) by ring,
                      mul_inv_cancel₀ h11, one_mul]
            dsimp [detA]; rw [h2, h3]; ring
        rcases hex_minor with h | h | h | h | h | h
        · exact h (h0z 1)
        · exact h (h0z 2)
        · exact h (h0z 3)
        · exact h h12
        · exact h h13
        · exact h h23
      by_cases h12 : detA 1 2 ≠ 0
      · -- Pivots `(1, 2)`
        let G := rrefPivotInv A4 1 2
        let Q := G * A4
        have hpiv := rrefPivotInv_pivots h12
        have hQ00 : Q 0 0 = 0 := by simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hc0.1, hc0.2]
        have hQ10 : Q 1 0 = 0 := by simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hc0.1, hc0.2]
        let q : Rref2x4 := ⟨0, 1, 0, (Q 0 3).val, 0, 0, 1, (Q 1 3).val⟩
        refine ⟨G, q, ?_, rrefPivotInv_det_ne_zero h12, ?_⟩
        · unfold allRref2x4
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; right
          exact ⟨(Q 0 3).val, val_mem_vals5 _, (Q 1 3).val, val_mem_vals5 _, rfl⟩
        · dsimp [q, Q, G, Rref2x4.toZMod5] at *
          ext r k; fin_cases r <;> fin_cases k <;>
            simp [hpiv.1, hpiv.2.1, hpiv.2.2.1, hpiv.2.2.2, hQ00, hQ10]
      · push Not at h12
        have h13 : detA 1 3 ≠ 0 := by
          rcases h1_has with h | h
          · exact False.elim (h h12)
          · exact h
        -- Pivots `(1, 3)`
        let G := rrefPivotInv A4 1 3
        let Q := G * A4
        have hpiv := rrefPivotInv_pivots h13
        have hQ00 : Q 0 0 = 0 := by simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hc0.1, hc0.2]
        have hQ10 : Q 1 0 = 0 := by simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hc0.1, hc0.2]
        have hQ12 : Q 1 2 = 0 := by
          dsimp [Q, G, rrefPivotInv]
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp
          dsimp [detA] at h12
          linear_combination (A4 0 1 * A4 1 3 - A4 1 1 * A4 0 3)⁻¹ * h12
        let q : Rref2x4 := ⟨0, 1, (Q 0 2).val, 0, 0, 0, 0, 1⟩
        refine ⟨G, q, ?_, rrefPivotInv_det_ne_zero h13, ?_⟩
        · unfold allRref2x4
          simp only [List.mem_append, List.mem_map]
          left; right
          exact ⟨(Q 0 2).val, val_mem_vals5 _, rfl⟩
        · dsimp [q, Q, G, Rref2x4.toZMod5] at *
          ext r k; fin_cases r <;> fin_cases k <;>
            simp [hpiv.1, hpiv.2.1, hpiv.2.2.1, hpiv.2.2.2, hQ00, hQ10, hQ12]
    · -- `col 0 = 0` and `col 1 = 0`: pivots must be `(2, 3)`
      push Not at hc1
      have h23 : detA 2 3 ≠ 0 := by
        have h0z : ∀ j : Fin 4, detA 0 j = 0 := fun j ↦ by dsimp [detA]; rw [hc0.1, hc0.2]; ring
        have h1z : ∀ j : Fin 4, detA 1 j = 0 := fun j ↦ by dsimp [detA]; rw [hc1.1, hc1.2]; ring
        rcases hex_minor with h | h | h | h | h | h
        · exact False.elim (h (h0z 1))
        · exact False.elim (h (h0z 2))
        · exact False.elim (h (h0z 3))
        · exact False.elim (h (h1z 2))
        · exact False.elim (h (h1z 3))
        · exact h
      let G := rrefPivotInv A4 2 3
      let Q := G * A4
      have hpiv := rrefPivotInv_pivots h23
      have hQ00 : Q 0 0 = 0 := by simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hc0.1, hc0.2]
      have hQ10 : Q 1 0 = 0 := by simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hc0.1, hc0.2]
      have hQ01 : Q 0 1 = 0 := by simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hc1.1, hc1.2]
      have hQ11 : Q 1 1 = 0 := by simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hc1.1, hc1.2]
      let q : Rref2x4 := ⟨0, 0, 1, 0, 0, 0, 0, 1⟩
      refine ⟨G, q, ?_, rrefPivotInv_det_ne_zero h23, ?_⟩
      · unfold allRref2x4
        simp only [List.mem_append, List.mem_singleton]
        right; rfl
      · dsimp [q, Q, G, Rref2x4.toZMod5] at *
        ext r k; fin_cases r <;> fin_cases k <;>
          simp [hpiv.1, hpiv.2.1, hpiv.2.2.1, hpiv.2.2.2, hQ00, hQ10, hQ01, hQ11]

lemma noValidQ4Mod5_eq_false_of_colsPairwiseIndep
    {A4 : Matrix (Fin 2) (Fin 4) (ZMod 5)} {M : Mat4x6Cols}
    (hind : ColsPairwiseIndepMod5 (A4 * M.toZMod5)) :
    noValidQ4Mod5 M = false := by
  by_contra hnot
  have htrue : noValidQ4Mod5 M = true := Bool.eq_true_of_not_eq_false hnot
  unfold noValidQ4Mod5 at htrue
  simp only [Bool.and_eq_true] at htrue
  rcases htrue with ⟨⟨⟨⟨⟨hp01, hp02⟩, hp03⟩, hp12⟩, hp13⟩, hp23⟩
  rcases exists_rref2x4_of_colsPairwiseIndep hind with ⟨_, q, hq_mem, _, _, hq_ind⟩
  have hq_ok : q4AdmMod5 M q.a00 q.a01 q.a02 q.a03 q.a10 q.a11 q.a12 q.a13 = true :=
    (q4AdmMod5_iff M q).mpr hq_ind
  unfold allRref2x4 at hq_mem
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at hq_mem
  rcases hq_mem with ((((h | h) | h) | h) | h) | rfl
  · rcases h with ⟨x0, hx0, x1, hx1, y0, hy0, y1, hy1, rfl⟩
    have hf := all5_eq_true (all5_eq_true (all5_eq_true (all5_eq_true hp01 hx0) hx1) hy0) hy1
    rw [hq_ok] at hf; cases hf
  · rcases h with ⟨x0, hx0, x1, hx1, y1, hy1, rfl⟩
    have hf := all5_eq_true (all5_eq_true (all5_eq_true hp02 hx0) hx1) hy1
    rw [hq_ok] at hf; cases hf
  · rcases h with ⟨x0, hx0, x1, hx1, rfl⟩
    have hf := all5_eq_true (all5_eq_true hp03 hx0) hx1
    rw [hq_ok] at hf; cases hf
  · rcases h with ⟨x1, hx1, y1, hy1, rfl⟩
    have hf := all5_eq_true (all5_eq_true hp12 hx1) hy1
    rw [hq_ok] at hf; cases hf
  · rcases h with ⟨x1, hx1, rfl⟩
    have hf := all5_eq_true hp13 hx1
    rw [hq_ok] at hf; cases hf
  · rw [hq_ok] at hp23; cases hp23

/-! ### Section 4: `validD2Lines`, `validD3Lines`, `checkSublat4`, & `checkSublat3` Soundness -/

lemma mat4x6Mod5Of_toZMod5 (B : Mat4x6) :
    (mat4x6Mod5Of B).toZMod5 = intMatToZMod5 B.toMat := by
  ext r j
  fin_cases r <;> fin_cases j <;>
    simpa [mat4x6Mod5Of, Mat4x6Cols.toZMod5, Mat4x6Cols.col, Col4Nat.toZMod5,
      Mat4x6.toMat, Mat4x6.row, Vec6.toFin, Vec6.get, intMatToZMod5] using intModNat_cast_zmod5 _

lemma validD2Lines_complete
    {B : Mat4x6} {A : Matrix (Fin 2) (Fin 4) ℤ} {cOrig : Fin 4 → ℤ}
    (hc_prim : IsPrimitiveIntVec cOrig) (hAc : A *ᵥ cOrig = 0)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 (A * B.toMat))) :
    ∃ w ∈ validD2Lines B, ∃ z : Fin 4 → ℤ, (lineBasis4 w).toMat *ᵥ z = cOrig := by
  let c5 := intVecToZMod5 cOrig
  have hc5_nz : c5 ≠ 0 := intVecToZMod5_ne_zero_of_primitive hc_prim
  have hex_w : ∃ (w : ℕ × ℕ × ℕ × ℕ) (μ : ZMod 5),
      w ∈ allP3Lines ∧ μ ≠ 0 ∧
      ![(w.1 : ZMod 5), (w.2.1 : ZMod 5), (w.2.2.1 : ZMod 5), (w.2.2.2 : ZMod 5)] = μ⁻¹ • c5 ∧
      ∃ z : Fin 4 → ℤ, (lineBasis4 w).toMat *ᵥ z = cOrig := by
    have hdvd5_gen : ∀ (a c_p : ℤ) (b : ℕ), (a : ZMod 5) = (b : ZMod 5) * (c_p : ZMod 5) →
        ∃ k : ℤ, (b : ℤ) * c_p + 5 * k = a := by
      intro a c_p b hmod
      have h0 : ((a - (b : ℤ) * c_p : ℤ) : ZMod 5) = 0 := by push_cast; rw [hmod]; ring
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0 with ⟨k, hk⟩
      push_cast at hk
      exact ⟨k, by linarith⟩
    have hmul_cancel : ∀ {x y : ZMod 5}, x ≠ 0 → (x⁻¹ * y) * x = y := by
      intro x y hx
      calc (x⁻¹ * y) * x = y * (x⁻¹ * x) := by ring
        _ = y := by rw [inv_mul_cancel₀ hx, mul_one]
    by_cases h0 : c5 0 ≠ 0
    · let v := (c5 0)⁻¹ • c5
      let w : ℕ × ℕ × ℕ × ℕ := (1, (v 1).val, (v 2).val, (v 3).val)
      have hv0 : v 0 = 1 := inv_mul_cancel₀ h0
      rcases hdvd5_gen (cOrig 1) (cOrig 0) (v 1).val (by
        rw [ZMod.natCast_zmod_val]; exact (hmul_cancel h0).symm) with ⟨z1, hz1⟩
      rcases hdvd5_gen (cOrig 2) (cOrig 0) (v 2).val (by
        rw [ZMod.natCast_zmod_val]; exact (hmul_cancel h0).symm) with ⟨z2, hz2⟩
      rcases hdvd5_gen (cOrig 3) (cOrig 0) (v 3).val (by
        rw [ZMod.natCast_zmod_val]; exact (hmul_cancel h0).symm) with ⟨z3, hz3⟩
      refine ⟨w, c5 0, ?_, h0, ?_, ![cOrig 0, z1, z2, z3], ?_⟩
      · unfold allP3Lines
        simp only [List.mem_append, List.mem_flatMap, List.mem_map]
        left; left; left
        exact ⟨(v 1).val, val_mem_vals5 _, (v 2).val, val_mem_vals5 _,
               (v 3).val, val_mem_vals5 _, rfl⟩
      · ext i; fin_cases i <;> simp [w, v, hv0]
      · ext i; fin_cases i <;>
          simp [w, lineBasis4, Mat4x4.toMat, Vec4.toFin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        · simpa using hz1
        · simpa using hz2
        · simpa using hz3
    · push Not at h0
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (cOrig 0) 5).mp h0 with ⟨k0, hk0⟩
      push_cast at hk0
      by_cases h1 : c5 1 ≠ 0
      · let v := (c5 1)⁻¹ • c5
        let w : ℕ × ℕ × ℕ × ℕ := (0, 1, (v 2).val, (v 3).val)
        have hv0 : v 0 = 0 := by dsimp [v]; rw [h0, mul_zero]
        have hv1 : v 1 = 1 := inv_mul_cancel₀ h1
        rcases hdvd5_gen (cOrig 2) (cOrig 1) (v 2).val (by
          rw [ZMod.natCast_zmod_val]; exact (hmul_cancel h1).symm) with ⟨z2, hz2⟩
        rcases hdvd5_gen (cOrig 3) (cOrig 1) (v 3).val (by
          rw [ZMod.natCast_zmod_val]; exact (hmul_cancel h1).symm) with ⟨z3, hz3⟩
        refine ⟨w, c5 1, ?_, h1, ?_, ![cOrig 1, k0, z2, z3], ?_⟩
        · unfold allP3Lines
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; right
          exact ⟨(v 2).val, val_mem_vals5 _, (v 3).val, val_mem_vals5 _, rfl⟩
        · ext i; fin_cases i <;> simp [w, v, hv0, hv1]
        · ext i; fin_cases i <;>
            simp [w, lineBasis4, Mat4x4.toMat, Vec4.toFin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          · linarith
          · simpa using hz2
          · simpa using hz3
      · push Not at h1
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (cOrig 1) 5).mp h1 with ⟨k1, hk1⟩
        push_cast at hk1
        by_cases h2 : c5 2 ≠ 0
        · let v := (c5 2)⁻¹ • c5
          let w : ℕ × ℕ × ℕ × ℕ := (0, 0, 1, (v 3).val)
          have hv0 : v 0 = 0 := by dsimp [v]; rw [h0, mul_zero]
          have hv1 : v 1 = 0 := by dsimp [v]; rw [h1, mul_zero]
          have hv2 : v 2 = 1 := inv_mul_cancel₀ h2
          rcases hdvd5_gen (cOrig 3) (cOrig 2) (v 3).val (by
            rw [ZMod.natCast_zmod_val]; exact (hmul_cancel h2).symm) with ⟨z3, hz3⟩
          refine ⟨w, c5 2, ?_, h2, ?_, ![cOrig 2, k0, k1, z3], ?_⟩
          · unfold allP3Lines
            simp only [List.mem_append, List.mem_map]
            left; right
            exact ⟨(v 3).val, val_mem_vals5 _, rfl⟩
          · ext i; fin_cases i <;> simp [w, v, hv0, hv1, hv2]
          · ext i; fin_cases i <;>
              simp [w, lineBasis4, Mat4x4.toMat, Vec4.toFin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            · linarith
            · linarith
            · simpa using hz3
        · push Not at h2
          rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (cOrig 2) 5).mp h2 with ⟨k2, hk2⟩
          push_cast at hk2
          have h3 : c5 3 ≠ 0 := by
            intro h3
            apply hc5_nz
            ext i; fin_cases i
            · exact h0
            · exact h1
            · exact h2
            · exact h3
          let v := (c5 3)⁻¹ • c5
          let w : ℕ × ℕ × ℕ × ℕ := (0, 0, 0, 1)
          have hv0 : v 0 = 0 := by dsimp [v]; rw [h0, mul_zero]
          have hv1 : v 1 = 0 := by dsimp [v]; rw [h1, mul_zero]
          have hv2 : v 2 = 0 := by dsimp [v]; rw [h2, mul_zero]
          have hv3 : v 3 = 1 := inv_mul_cancel₀ h3
          refine ⟨w, c5 3, ?_, h3, ?_, ![cOrig 3, k0, k1, k2], ?_⟩
          · unfold allP3Lines
            simp only [List.mem_append, List.mem_singleton]
            right; rfl
          · ext i; fin_cases i <;> simp [w, v, hv0, hv1, hv2, hv3]
          · ext i; fin_cases i <;>
              simp [w, lineBasis4, Mat4x4.toMat, Vec4.toFin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            · linarith
            · linarith
            · linarith
  rcases hex_w with ⟨w, μ, hw_mem, _, hw_vec, z, hz⟩
  refine ⟨w, ?_, z, hz⟩
  have hindM : ColsPairwiseIndepMod5 (intMatToZMod5 A * (mat4x6Mod5Of B).toZMod5) := by
    rwa [mat4x6Mod5Of_toZMod5, ← intMatToZMod5_mul]
  rcases exists_rref2x4_of_colsPairwiseIndep hindM with ⟨G, q, hq_all, _, hq_eq, hq_ind⟩
  have hq_adm : q4AdmMod5 (mat4x6Mod5Of B) q.a00 q.a01 q.a02 q.a03 q.a10 q.a11 q.a12 q.a13 = true :=
    (q4AdmMod5_iff _ q).mpr hq_ind
  unfold validD2Lines
  let qs := allRref2x4.filter fun q' =>
    q4AdmMod5 (mat4x6Mod5Of B) q'.a00 q'.a01 q'.a02 q'.a03 q'.a10 q'.a11 q'.a12 q'.a13
  have hq_qs : q ∈ qs := List.mem_filter.mpr ⟨hq_all, hq_adm⟩
  have hqs_ne : qs.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hq_qs)
  change w ∈ if qs.isEmpty then [] else _
  rw [hqs_ne, ite_bool_false rfl]
  rw [List.mem_filter]
  refine ⟨hw_mem, ?_⟩
  rcases w with ⟨w0, w1, w2, w3⟩
  rw [List.any_eq_true]
  refine ⟨q, hq_qs, ?_⟩
  have hAc5 : intMatToZMod5 A *ᵥ c5 = 0 := by
    dsimp [c5]; rw [← intVecToZMod5_mulVec, hAc]; rfl
  have hqw : q.toZMod5 *ᵥ ![(w0 : ZMod 5), (w1 : ZMod 5), (w2 : ZMod 5), (w3 : ZMod 5)] = 0 := by
    rw [hw_vec, hq_eq, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hAc5, Matrix.mulVec_zero,
      smul_zero]
  have hrow0 : ((q.a00 * w0 + q.a01 * w1 + q.a02 * w2 + q.a03 * w3 : ℕ) : ZMod 5) = 0 := by
    have h0 := congrFun hqw 0
    simpa [Rref2x4.toZMod5, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h0
  have hrow1 : ((q.a10 * w0 + q.a11 * w1 + q.a12 * w2 + q.a13 * w3 : ℕ) : ZMod 5) = 0 := by
    have h1 := congrFun hqw 1
    simpa [Rref2x4.toZMod5, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h1
  have hm0 : Nat.mod (q.a00 * w0 + q.a01 * w1 + q.a02 * w2 + q.a03 * w3) 5 = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 5).mp hrow0)
  have hm1 : Nat.mod (q.a10 * w0 + q.a11 * w1 + q.a12 * w2 + q.a13 * w3) 5 = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 5).mp hrow1)
  simp [hm0, hm1]

lemma validD3Lines_complete
    {B : Mat3x6} {A : Matrix (Fin 2) (Fin 3) ℤ} {cOrig : Fin 3 → ℤ}
    (hc_prim : IsPrimitiveIntVec cOrig) (hAc : A *ᵥ cOrig = 0)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 (A * B.toMat))) :
    ∃ w ∈ validD3Lines B, ∃ z : Fin 3 → ℤ, (lineBasis3 w).toMat *ᵥ z = cOrig := by
  let c5 := intVecToZMod5 cOrig
  have hc5_nz : c5 ≠ 0 := intVecToZMod5_ne_zero_of_primitive hc_prim
  have hdvd5_gen : ∀ (a c_p : ℤ) (b : ℕ), (a : ZMod 5) = (b : ZMod 5) * (c_p : ZMod 5) →
      ∃ k : ℤ, (b : ℤ) * c_p + 5 * k = a := by
    intro a c_p b hmod
    have h0 : ((a - (b : ℤ) * c_p : ℤ) : ZMod 5) = 0 := by push_cast; rw [hmod]; ring
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0 with ⟨k, hk⟩
    push_cast at hk
    exact ⟨k, by linarith⟩
  have hmul_cancel : ∀ {x y : ZMod 5}, x ≠ 0 → (x⁻¹ * y) * x = y := by
    intro x y hx
    calc (x⁻¹ * y) * x = y * (x⁻¹ * x) := by ring
      _ = y := by rw [inv_mul_cancel₀ hx, mul_one]
  have hex_w : ∃ (w : ℕ × ℕ × ℕ) (μ : ZMod 5),
      w ∈ allP2Lines ∧ w.1 < 5 ∧ w.2.1 < 5 ∧ w.2.2 < 5 ∧
      (w.1 = 1 ∨ (w.1 = 0 ∧ w.2.1 = 1) ∨ (w.1 = 0 ∧ w.2.1 = 0 ∧ w.2.2 = 1)) ∧
      ![(w.1 : ZMod 5), (w.2.1 : ZMod 5), (w.2.2 : ZMod 5)] = μ⁻¹ • c5 ∧
      ∃ z : Fin 3 → ℤ, (lineBasis3 w).toMat *ᵥ z = cOrig := by
    by_cases h0 : c5 0 ≠ 0
    · let v := (c5 0)⁻¹ • c5
      let w : ℕ × ℕ × ℕ := (1, (v 1).val, (v 2).val)
      have hv0 : v 0 = 1 := inv_mul_cancel₀ h0
      rcases hdvd5_gen (cOrig 1) (cOrig 0) (v 1).val (by
        rw [ZMod.natCast_zmod_val]; exact (hmul_cancel h0).symm) with ⟨z1, hz1⟩
      rcases hdvd5_gen (cOrig 2) (cOrig 0) (v 2).val (by
        rw [ZMod.natCast_zmod_val]; exact (hmul_cancel h0).symm) with ⟨z2, hz2⟩
      refine ⟨w, c5 0, ?_, by dsimp [w]; decide, (v 1).val_lt, (v 2).val_lt, Or.inl rfl, ?_,
        ![cOrig 0, z1, z2], ?_⟩
      · unfold allP2Lines
        simp only [List.mem_append, List.mem_flatMap, List.mem_map]
        left; left
        exact ⟨(v 1).val, val_mem_vals5 _, (v 2).val, val_mem_vals5 _, rfl⟩
      · ext i; fin_cases i <;> simp [w, v, hv0]
      · ext i; fin_cases i <;>
          simp [w, lineBasis3, Mat3x3.toMat, Vec3.toFin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · simpa using hz1
        · simpa using hz2
    · push Not at h0
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (cOrig 0) 5).mp h0 with ⟨k0, hk0⟩
      push_cast at hk0
      by_cases h1 : c5 1 ≠ 0
      · let v := (c5 1)⁻¹ • c5
        let w : ℕ × ℕ × ℕ := (0, 1, (v 2).val)
        have hv0 : v 0 = 0 := by dsimp [v]; rw [h0, mul_zero]
        have hv1 : v 1 = 1 := inv_mul_cancel₀ h1
        rcases hdvd5_gen (cOrig 2) (cOrig 1) (v 2).val (by
          rw [ZMod.natCast_zmod_val]; exact (hmul_cancel h1).symm) with ⟨z2, hz2⟩
        refine ⟨w, c5 1, ?_, by dsimp [w]; decide, by dsimp [w]; decide, (v 2).val_lt,
          Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ![cOrig 1, k0, z2], ?_⟩
        · unfold allP2Lines
          simp only [List.mem_append, List.mem_map]
          left; right
          exact ⟨(v 2).val, val_mem_vals5 _, rfl⟩
        · ext i; fin_cases i <;> simp [w, v, hv0, hv1]
        · ext i; fin_cases i <;>
            simp [w, lineBasis3, Mat3x3.toMat, Vec3.toFin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · linarith
          · simpa using hz2
      · push Not at h1
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (cOrig 1) 5).mp h1 with ⟨k1, hk1⟩
        push_cast at hk1
        have h2 : c5 2 ≠ 0 := by
          intro h2; apply hc5_nz; ext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
        let v := (c5 2)⁻¹ • c5
        let w : ℕ × ℕ × ℕ := (0, 0, 1)
        have hv0 : v 0 = 0 := by dsimp [v]; rw [h0, mul_zero]
        have hv1 : v 1 = 0 := by dsimp [v]; rw [h1, mul_zero]
        have hv2 : v 2 = 1 := inv_mul_cancel₀ h2
        refine ⟨w, c5 2, ?_, by dsimp [w]; decide, by dsimp [w]; decide, by dsimp [w]; decide,
          Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), ?_, ![cOrig 2, k0, k1], ?_⟩
        · unfold allP2Lines
          simp only [List.mem_append, List.mem_singleton]
          right; rfl
        · ext i; fin_cases i <;> simp [w, v, hv0, hv1, hv2]
        · ext i; fin_cases i <;>
            simp [w, lineBasis3, Mat3x3.toMat, Vec3.toFin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · linarith
          · linarith
  rcases hex_w with ⟨⟨a, b, c⟩, μ, hw_mem, ha5, hb5, hc5, hnorm, hw_vec, z, hz⟩
  refine ⟨(a, b, c), ?_, z, hz⟩
  dsimp at ha5 hb5 hc5 hnorm hw_vec
  unfold validD3Lines
  rw [List.mem_filter]
  refine ⟨hw_mem, ?_⟩
  let A3 := intMatToZMod5 A
  let B3 := intMatToZMod5 B.toMat
  have hAB : A3 * B3 = intMatToZMod5 (A * B.toMat) := (intMatToZMod5_mul A B.toMat).symm
  have hAw : A3 *ᵥ ![(a : ZMod 5), (b : ZMod 5), (c : ZMod 5)] = 0 := by
    rw [hw_vec, Matrix.mulVec_smul]
    have hAc5 : A3 *ᵥ c5 = 0 := by dsimp [A3, c5]; rw [← intVecToZMod5_mulVec, hAc]; rfl
    rw [hAc5, smul_zero]
  have hAw0 : A3 0 0 * (a : ZMod 5) + A3 0 1 * (b : ZMod 5) + A3 0 2 * (c : ZMod 5) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAw 0
  have hAw1 : A3 1 0 * (a : ZMod 5) + A3 1 1 * (b : ZMod 5) + A3 1 2 * (c : ZMod 5) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAw 1
  let col (j : Nat) : Nat × Nat × Nat :=
    (intModNat (B.r0.get j) 5, intModNat (B.r1.get j) 5, intModNat (B.r2.get j) 5)
  let detNz (ci cj : Nat × Nat × Nat) (a' b' c' : Nat) : Bool :=
    let d := 125 + ci.1 * (25 + cj.2.1 * c' - cj.2.2 * b')
                 + (5 - ci.2.1) * (25 + cj.1 * c' - cj.2.2 * a')
                 + ci.2.2 * (25 + cj.1 * b' - cj.2.1 * a')
    !Nat.beq (Nat.mod d 5) 0
  have hpair : ∀ i j : Fin 6, i ≠ j → detNz (col i.val) (col j.val) a b c = true := by
    intro i j hne
    dsimp [detNz]
    set ci := col i.val
    set cj := col j.val
    have hci1 : ci.1 < 5 := intModNat_lt _ (by decide)
    have hci2 : ci.2.1 < 5 := intModNat_lt _ (by decide)
    have hci3 : ci.2.2 < 5 := intModNat_lt _ (by decide)
    have hcj1 : cj.1 < 5 := intModNat_lt _ (by decide)
    have hcj2 : cj.2.1 < 5 := intModNat_lt _ (by decide)
    have hcj3 : cj.2.2 < 5 := intModNat_lt _ (by decide)
    set dNat := 125 + ci.1 * (25 + cj.2.1 * c - cj.2.2 * b)
                    + (5 - ci.2.1) * (25 + cj.1 * c - cj.2.2 * a)
                    + ci.2.2 * (25 + cj.1 * b - cj.2.1 * a)
    have hd_cast : (dNat : ZMod 5) =
        B3 0 i * (B3 1 j * (c : ZMod 5) - B3 2 j * (b : ZMod 5)) -
        B3 1 i * (B3 0 j * (c : ZMod 5) - B3 2 j * (a : ZMod 5)) +
        B3 2 i * (B3 0 j * (b : ZMod 5) - B3 1 j * (a : ZMod 5)) := by
      dsimp [dNat]
      have hs1 : cj.2.2 * b ≤ 25 + cj.2.1 * c := by nlinarith
      have hs2 : cj.2.2 * a ≤ 25 + cj.1 * c := by nlinarith
      have hs3 : cj.2.1 * a ≤ 25 + cj.1 * b := by nlinarith
      have hs4 : ci.2.1 ≤ 5 := by omega
      push_cast [Nat.cast_sub hs1, Nat.cast_sub hs2, Nat.cast_sub hs3, Nat.cast_sub hs4]
      have hci_eq : ((ci.1 : ℕ) : ZMod 5) = B3 0 i ∧
          ((ci.2.1 : ℕ) : ZMod 5) = B3 1 i ∧ ((ci.2.2 : ℕ) : ZMod 5) = B3 2 i := by
        dsimp [ci, col, B3, intMatToZMod5]
        rw [intModNat_cast_zmod5, intModNat_cast_zmod5, intModNat_cast_zmod5]
        fin_cases i <;> simp [Mat3x6.toMat, Mat3x6.row, Vec6.get, Vec6.toFin]
      have hcj_eq : ((cj.1 : ℕ) : ZMod 5) = B3 0 j ∧
          ((cj.2.1 : ℕ) : ZMod 5) = B3 1 j ∧ ((cj.2.2 : ℕ) : ZMod 5) = B3 2 j := by
        dsimp [cj, col, B3, intMatToZMod5]
        rw [intModNat_cast_zmod5, intModNat_cast_zmod5, intModNat_cast_zmod5]
        fin_cases j <;> simp [Mat3x6.toMat, Mat3x6.row, Vec6.get, Vec6.toFin]
      rw [hci_eq.1, hci_eq.2.1, hci_eq.2.2, hcj_eq.1, hcj_eq.2.1, hcj_eq.2.2]
      have h5z : ((5 : ℕ) : ZMod 5) = 0 := by decide
      have h25z : ((25 : ℕ) : ZMod 5) = 0 := by decide
      have h125z : ((125 : ℕ) : ZMod 5) = 0 := by decide
      simp only [Nat.cast_ofNat] at *
      change (125 : ZMod 5) + B3 0 i * ((25 : ZMod 5) + B3 1 j * ↑c - B3 2 j * ↑b) +
        ((5 : ZMod 5) - B3 1 i) * ((25 : ZMod 5) + B3 0 j * ↑c - B3 2 j * ↑a) +
        B3 2 i * ((25 : ZMod 5) + B3 0 j * ↑b - B3 1 j * ↑a) = _
      rw [h5z, h25z, h125z]
      ring
    have hd_nz : (dNat : ZMod 5) ≠ 0 := by
      intro hd0
      apply hind i j hne
      rw [← hAB]
      rcases hnorm with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have h0 : A3 0 0 = -(A3 0 1 * (b : ZMod 5) + A3 0 2 * (c : ZMod 5)) := by
          linear_combination hAw0
        have h1 : A3 1 0 = -(A3 1 1 * (b : ZMod 5) + A3 1 2 * (c : ZMod 5)) := by
          linear_combination hAw1
        have hfac : (A3 * B3) 0 i * (A3 * B3) 1 j - (A3 * B3) 1 i * (A3 * B3) 0 j =
            (A3 0 1 * A3 1 2 - A3 1 1 * A3 0 2) * (dNat : ZMod 5) := by
          rw [hd_cast]
          simp only [Matrix.mul_apply, Fin.sum_univ_three]
          rw [h0, h1]; push_cast; ring
        rw [hfac, hd0, mul_zero]
      · have h0 : A3 0 1 = -(A3 0 2 * (c : ZMod 5)) := by
          push_cast at hAw0; linear_combination hAw0
        have h1 : A3 1 1 = -(A3 1 2 * (c : ZMod 5)) := by
          push_cast at hAw1; linear_combination hAw1
        have hfac : (A3 * B3) 0 i * (A3 * B3) 1 j - (A3 * B3) 1 i * (A3 * B3) 0 j =
            (A3 1 0 * A3 0 2 - A3 0 0 * A3 1 2) * (dNat : ZMod 5) := by
          rw [hd_cast]
          simp only [Matrix.mul_apply, Fin.sum_univ_three]
          rw [h0, h1]; push_cast; ring
        rw [hfac, hd0, mul_zero]
      · have h0 : A3 0 2 = 0 := by push_cast at hAw0; linear_combination hAw0
        have h1 : A3 1 2 = 0 := by push_cast at hAw1; linear_combination hAw1
        have hfac : (A3 * B3) 0 i * (A3 * B3) 1 j - (A3 * B3) 1 i * (A3 * B3) 0 j =
            (A3 0 0 * A3 1 1 - A3 1 0 * A3 0 1) * (dNat : ZMod 5) := by
          rw [hd_cast]
          simp only [Matrix.mul_apply, Fin.sum_univ_three]
          rw [h0, h1]; push_cast; ring
        rw [hfac, hd0, mul_zero]
    have hmod_nz : Nat.mod dNat 5 ≠ 0 := by
      intro hm0
      apply hd_nz
      rw [← ZMod.natCast_mod dNat 5, ← nat_mod_eq dNat 5, hm0]
      rfl
    simp [nat_beq_false_iff.mpr hmod_nz]
  have h01 := hpair 0 1 (by decide); have h02 := hpair 0 2 (by decide)
  have h03 := hpair 0 3 (by decide); have h04 := hpair 0 4 (by decide)
  have h05 := hpair 0 5 (by decide); have h12 := hpair 1 2 (by decide)
  have h13 := hpair 1 3 (by decide); have h14 := hpair 1 4 (by decide)
  have h15 := hpair 1 5 (by decide); have h23 := hpair 2 3 (by decide)
  have h24 := hpair 2 4 (by decide); have h25 := hpair 2 5 (by decide)
  have h34 := hpair 3 4 (by decide); have h35 := hpair 3 5 (by decide)
  have h45 := hpair 4 5 (by decide)
  dsimp [col, detNz] at *
  simp [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]

lemma checkSublat4_sound {w : ℕ × ℕ × ℕ × ℕ} {Mw : Mat4x4} {cOrig z : Fin 4 → ℤ}
    (hok : checkSublat4 w Mw = true)
    (hc_prim : IsPrimitiveIntVec cOrig)
    (hz : (lineBasis4 w).toMat *ᵥ z = cOrig) :
    ∃ cSub : Fin 4 → ℤ, IsPrimitiveIntVec cSub ∧ Mw.toMat *ᵥ cSub = cOrig := by
  have hmat : Mw.toMat * (invSmall4 (divLineBasis4 w Mw)).toMat = (lineBasis4 w).toMat := by
    rw [← mul4x4_toMat]; exact mat4Eq_toMat hok
  let cSub : Fin 4 → ℤ := (invSmall4 (divLineBasis4 w Mw)).toMat *ᵥ z
  have hmul : Mw.toMat *ᵥ cSub = cOrig := by
    dsimp [cSub]; rw [Matrix.mulVec_mulVec, hmat, hz]
  exact ⟨cSub, isPrimitiveIntVec_of_mulVec (hmul.symm ▸ hc_prim), hmul⟩

lemma checkSublat3_sound {w : ℕ × ℕ × ℕ} {Mw : Mat3x3} {cOrig z : Fin 3 → ℤ}
    (hok : checkSublat3 w Mw = true)
    (hc_prim : IsPrimitiveIntVec cOrig)
    (hz : (lineBasis3 w).toMat *ᵥ z = cOrig) :
    ∃ cSub : Fin 3 → ℤ, IsPrimitiveIntVec cSub ∧ Mw.toMat *ᵥ cSub = cOrig := by
  have hmat : Mw.toMat * (invSmall3 (divLineBasis3 w Mw)).toMat = (lineBasis3 w).toMat := by
    rw [← mul3x3_toMat]; exact mat3Eq_toMat hok
  let cSub : Fin 3 → ℤ := (invSmall3 (divLineBasis3 w Mw)).toMat *ᵥ z
  have hmul : Mw.toMat *ᵥ cSub = cOrig := by
    dsimp [cSub]; rw [Matrix.mulVec_mulVec, hmat, hz]
  exact ⟨cSub, isPrimitiveIntVec_of_mulVec (hmul.symm ▸ hc_prim), hmul⟩

/-! ### Section 5: Depth `0 → 1` Root Normalization & Unimodular Split Soundness -/

private lemma exists_perm_monotone :
    ∀ (n : ℕ) (f : Fin n → ℕ), ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → f (σ i) ≤ f (σ j)
  | 0, _ => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | n + 1, f => by
    rcases Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1))) f
        ⟨0, Finset.mem_univ 0⟩ with ⟨m_idx, _, hmin⟩
    let τ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 m_idx
    have hτ₀_zero : τ₀ 0 = m_idx := Equiv.swap_apply_left 0 m_idx
    rcases exists_perm_monotone n (fun i : Fin n ↦ f (τ₀ i.succ)) with ⟨σ', hσ'⟩
    let τ₁ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun i ↦ (σ' i).succ)
        invFun := Fin.cases 0 (fun i ↦ (σ'.symm i).succ)
        left_inv := fun x ↦ by
          refine Fin.cases ?_ (fun i ↦ ?_) x
          · simp
          · simp
        right_inv := fun x ↦ by
          refine Fin.cases ?_ (fun i ↦ ?_) x
          · simp
          · simp }
    refine ⟨τ₀ * τ₁, fun i j ↦ ?_⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · intro _
      change f (τ₀ (τ₁ 0)) ≤ f (τ₀ (τ₁ j))
      have h10 : τ₁ 0 = 0 := rfl
      rw [h10, hτ₀_zero]
      exact hmin _ (Finset.mem_univ _)
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro hij
        exfalso; exact Nat.not_succ_le_zero i'.val (Fin.le_def.mp hij)
      · intro hij
        have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
        exact hσ' i' j' hij'

private lemma distInt_half_eq : distInt ((1 : ℝ) / 2) = 1 / 2 := by
  rw [distInt_eq_of_abs_sub_le_half (z := 0) (by norm_num)]
  norm_num

lemma allDepth0Roots_complete
    {u : Matrix (Fin 2) (Fin 6) ℤ} {R_u : Matrix (Fin 6) (Fin 2) ℤ}
    (hR_inv : u * R_u = 1)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j)) :
    ∃ (u' : Matrix (Fin 2) (Fin 6) ℤ) (R' : Matrix (Fin 6) (Fin 2) ℤ) (h : Vec6),
      h ∈ allDepth0Roots ∧
      IsSignedCoordPerm (subtorusFromGenerators u) (subtorusFromGenerators u') ∧
      u' * R' = 1 ∧
      ColsPairwiseIndepMod5 (intMatToZMod5 u') ∧
      (¬ ∃ x ∈ subtorusFromGenerators u', ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j)) ∧
      IsPrimitiveIntVec h.toFin ∧
      u' *ᵥ h.toFin = 0 ∧
      (∀ c' : Fin 6 → ℤ, c' ≠ 0 → u' *ᵥ c' = 0 → h.toFin ⬝ᵥ h.toFin ≤ c' ⬝ᵥ c') := by
  have hg6 : ValidGram 6 (1 : Matrix (Fin 6) (Fin 6) ℤ) (1 : Matrix (Fin 6) (Fin 6) ℤ)
      (1 : Matrix (Fin 6) (Fin 6) ℤ) 1 := by
    refine ⟨?_, by omega, Matrix.det_one, ?_, ?_, Matrix.transpose_one⟩
    · rw [Matrix.transpose_one, Matrix.mul_one]
    · rw [Matrix.mul_one, one_smul]
    · rw [Matrix.mul_one, one_smul]
  rcases hg6.exists_shortest_primitive_kernel (by omega) hR_inv with
    ⟨c, m₁, hm₁_ge1, hc_prim, huc, hm₁_eq_one, hmin_one⟩
  rw [Matrix.one_mulVec] at hm₁_eq_one
  have hmin_c : ∀ c' : Fin 6 → ℤ, c' ≠ 0 → u *ᵥ c' = 0 → (m₁ : ℤ) ≤ c' ⬝ᵥ c' := by
    intro c' hc' huc'
    have := hmin_one c' hc' huc'
    rwa [Matrix.one_mulVec] at this
  rcases exists_perm_monotone 6 (fun j ↦ (c j).natAbs) with ⟨σ, hmono⟩
  let ε : Fin 6 → ℤ := fun k ↦ if 0 ≤ c (σ k) then 1 else -1
  have hε : ∀ k : Fin 6, ε k = 1 ∨ ε k = -1 := by
    intro k; dsimp [ε]; split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr rfl
  let P := signedPermMat σ ε
  have hPPt : P * Pᵀ = 1 := signedPermMat_mul_transpose σ ε hε
  have hPtP : Pᵀ * P = 1 := transpose_mul_signedPermMat σ ε hε
  let u' : Matrix (Fin 2) (Fin 6) ℤ := u * P
  let R' : Matrix (Fin 6) (Fin 2) ℤ := Pᵀ * R_u
  let a : Fin 6 → ℕ := fun k ↦ (c (σ k)).natAbs
  let h : Vec6 := ⟨(a 0 : ℤ), (a 1 : ℤ), (a 2 : ℤ), (a 3 : ℤ), (a 4 : ℤ), (a 5 : ℤ)⟩
  have hh_eq : h.toFin = Pᵀ *ᵥ c := by
    ext k
    have hk_lhs : h.toFin k = (a k : ℤ) := by fin_cases k <;> rfl
    rw [hk_lhs]
    have hk_rhs : (Pᵀ *ᵥ c) k = ε k * c (σ k) := by
      simp [P, signedPermMat, Matrix.mulVec, dotProduct]
    rw [hk_rhs]
    dsimp [a, ε]
    split_ifs with hnn
    · rw [one_mul]; exact Int.natAbs_of_nonneg hnn
    · have hneg : c (σ k) < 0 := lt_of_not_ge hnn
      have : ((c (σ k)).natAbs : ℤ) = -c (σ k) := by omega
      rw [this]; ring
  have hPh : P *ᵥ h.toFin = c := by
    rw [hh_eq, Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec]
  have hu'R' : u' * R' = 1 := by
    dsimp [u', R']
    calc u * P * (Pᵀ * R_u) = u * ((P * Pᵀ) * R_u) := by simp only [Matrix.mul_assoc]
      _ = u * R_u := by rw [hPPt, Matrix.one_mul]
      _ = 1 := hR_inv
  have hu'h : u' *ᵥ h.toFin = 0 := by
    dsimp [u']; rw [← Matrix.mulVec_mulVec, hPh, huc]
  have hh_prim : IsPrimitiveIntVec h.toFin :=
    isPrimitiveIntVec_of_mulVec (hPh.symm ▸ hc_prim)
  have hh_dot : h.toFin ⬝ᵥ h.toFin = (m₁ : ℤ) := by
    have h1 : h.toFin ⬝ᵥ h.toFin = ∑ k : Fin 6, (c (σ k)) * (c (σ k)) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : h.toFin k = (a k : ℤ) := by fin_cases k <;> rfl
      rw [hk]; dsimp [a]
      exact Int.natAbs_mul_self
    rw [h1, Equiv.sum_comp σ (fun j ↦ c j * c j)]
    exact hm₁_eq_one
  have hmin' : ∀ c' : Fin 6 → ℤ, c' ≠ 0 → u' *ᵥ c' = 0 → h.toFin ⬝ᵥ h.toFin ≤ c' ⬝ᵥ c' := by
    intro c' hc'_nz hu'c'
    rw [hh_dot]
    let v : Fin 6 → ℤ := P *ᵥ c'
    have hPtv : Pᵀ *ᵥ v = c' := by
      dsimp [v]; rw [Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
    have hv_nz : v ≠ 0 := fun h0 ↦ hc'_nz (by rw [← hPtv, h0, Matrix.mulVec_zero])
    have huv : u *ᵥ v = 0 := by
      dsimp [v]; rw [Matrix.mulVec_mulVec]; exact hu'c'
    have hv_dot : v ⬝ᵥ v = c' ⬝ᵥ c' := by
      have h1 : ∀ u0 w0 : Fin 6 → ℤ, (P *ᵥ u0) ⬝ᵥ w0 = u0 ⬝ᵥ (Pᵀ *ᵥ w0) := fun u0 w0 ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp [v]
      rw [h1 c' (P *ᵥ c'), Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
    rw [← hv_dot]
    exact hmin_c v hv_nz huv
  have hind' : ColsPairwiseIndepMod5 (intMatToZMod5 u') :=
    hind.mul_signedPermMat σ hε
  have hperm : IsSignedCoordPerm (subtorusFromGenerators u) (subtorusFromGenerators u') :=
    isSignedCoordPerm_subtorusFromGenerators_mul_signedPermMat u σ ε hε
  have hno_pt' : ¬ ∃ x ∈ subtorusFromGenerators u', ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) := by
    rintro ⟨x', ⟨θ, z', hx'_eq⟩, hx'⟩
    apply hno_pt
    let x : Fin 6 → ℝ := fun j ↦ ∑ r : Fin 2, θ r * (u r j : ℝ)
    refine ⟨x, ⟨θ, 0, fun j ↦ by simp [x]⟩, fun j ↦ ?_⟩
    let k : Fin 6 := σ.symm j
    have hσk : σ k = j := σ.apply_symm_apply j
    have hk_bound := hx' k
    rw [hx'_eq k] at hk_bound
    have hx'k : (∑ r : Fin 2, θ r * (u' r k : ℝ)) + (z' k : ℝ) =
        (ε k : ℝ) * x j + (z' k : ℝ) := by
      dsimp [x, u', P]
      simp only [mul_signedPermMat_apply, Int.cast_mul, hσk, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hx'k, distInt_add_int] at hk_bound
    rcases hε k with h1 | hm1
    · rw [h1, Int.cast_one, one_mul] at hk_bound; exact hk_bound
    · rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul, distInt_neg] at hk_bound; exact hk_bound
  -- Apply `exists_approx_d6_id` at `θ₀ = (1/2, ..., 1/2)` to bound `m₁`:
  let θ₀ : Fin 6 → ℝ := fun _ ↦ (1 : ℝ) / 2
  have hmin'_m1 : ∀ c' : Fin 6 → ℤ, c' ≠ 0 → u' *ᵥ c' = 0 → (m₁ : ℤ) ≤ c' ⬝ᵥ c' := by
    intro c' hc' h0; rw [← hh_dot]; exact hmin' c' hc' h0
  rcases exists_approx_d6_id hu'R' hh_prim (by omega : 0 < (m₁ : ℤ)) hu'h hh_dot hmin'_m1 θ₀ with
    ⟨φ, z, _, hη_sum⟩
  have hsum_gt : (9 : ℝ) / 100 <
      ((distInt (vecIntToReal h.toFin ⬝ᵥ θ₀)) ^ 2 + 37 / 27) / (m₁ : ℝ) := by
    by_contra hle
    push Not at hle
    have hsum_le : ∑ j : Fin 6, ((θ₀ - (matIntToReal u')ᵀ *ᵥ φ - vecIntToReal z) j) ^ 2 ≤
        (3 / 10) ^ 2 := by
      calc _ ≤ ((distInt (vecIntToReal h.toFin ⬝ᵥ θ₀)) ^ 2 + 37 / 27) / (m₁ : ℝ) := hη_sum
        _ ≤ 9 / 100 := hle
        _ = (3 / 10) ^ 2 := by norm_num
    apply hno_pt'
    apply exists_fifth_point_of_col_bounds (B := (1 : Matrix (Fin 6) (Fin 6) ℤ))
      (by rw [Matrix.mul_one]) θ₀ φ z
    intro j
    dsimp only
    have hcol : (fun i : Fin 6 ↦ ((1 : Matrix (Fin 6) (Fin 6) ℤ) i j : ℝ)) ⬝ᵥ
        (θ₀ - (matIntToReal u')ᵀ *ᵥ φ - vecIntToReal z) =
        (θ₀ - (matIntToReal u')ᵀ *ᵥ φ - vecIntToReal z) j := by
      simp [dotProduct, Matrix.one_apply]
    have hcol_θ : (fun i : Fin 6 ↦ ((1 : Matrix (Fin 6) (Fin 6) ℤ) i j : ℝ)) ⬝ᵥ θ₀ = 1 / 2 := by
      simp [dotProduct, Matrix.one_apply, θ₀]
    rw [hcol, hcol_θ, distInt_half_eq]
    have hsq_j : ((θ₀ - (matIntToReal u')ᵀ *ᵥ φ - vecIntToReal z) j) ^ 2 ≤ (3 / 10) ^ 2 :=
      le_trans (Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)) hsum_le
    have habs : |(θ₀ - (matIntToReal u')ᵀ *ᵥ φ - vecIntToReal z) j| ≤ 3 / 10 := by
      have h1 := sq_le_sq.mp hsq_j
      rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10)] at h1
    linarith
  have hm₁R_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hm₁_le18 : m₁ ≤ 18 := by
    have hd_half : distInt (vecIntToReal h.toFin ⬝ᵥ θ₀) ≤ 1 / 2 := distInt_le_half _
    have hd_nn : 0 ≤ distInt (vecIntToReal h.toFin ⬝ᵥ θ₀) := by
      rcases exists_abs_sub_int_eq_distInt (vecIntToReal h.toFin ⬝ᵥ θ₀) with ⟨k, hk⟩
      rw [← hk]; exact abs_nonneg _
    have hnum_le : (distInt (vecIntToReal h.toFin ⬝ᵥ θ₀)) ^ 2 + 37 / 27 ≤ 175 / 108 := by
      nlinarith
    have hmul : (9 / 100) * (m₁ : ℝ) < 175 / 108 := by
      have h1 := (lt_div_iff₀ hm₁R_pos).mp hsum_gt
      linarith
    have hmR : (m₁ : ℝ) < 19 := by linarith
    by_contra hgt
    have : (19 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (by omega : 19 ≤ m₁)
    linarith
  have hm₁_nat : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + a 3 * a 3 + a 4 * a 4 + a 5 * a 5 = m₁ := by
    have hcast : ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + a 3 * a 3 + a 4 * a 4 + a 5 * a 5 : ℕ) : ℤ) =
        h.toFin ⬝ᵥ h.toFin := by
      simp [h, Vec6.toFin, dotProduct, Fin.sum_univ_six]
    rw [hh_dot] at hcast
    exact_mod_cast hcast
  let sNat : ℕ := a 0 + a 1 + a 2 + a 3 + a 4 + a 5
  have hm₁_even : sNat % 2 = 0 → m₁ ≤ 15 := by
    intro heven
    have hd0 : distInt (vecIntToReal h.toFin ⬝ᵥ θ₀) = 0 := by
      have h2dvd : 2 ∣ sNat := Nat.dvd_of_mod_eq_zero heven
      rcases h2dvd with ⟨k, hk⟩
      have hdot : vecIntToReal h.toFin ⬝ᵥ θ₀ = ((k : ℤ) : ℝ) := by
        have hsR : ((sNat : ℕ) : ℝ) = 2 * (k : ℝ) := by rw [hk]; push_cast; ring
        have h1 : vecIntToReal h.toFin ⬝ᵥ θ₀ = ((sNat : ℕ) : ℝ) / 2 := by
          simp [h, Vec6.toFin, vecIntToReal, θ₀, sNat, dotProduct, Fin.sum_univ_six]
          ring
        rw [h1, hsR]; push_cast; ring
      rw [hdot, distInt_eq_of_abs_sub_le_half (z := (k : ℤ)) (by norm_num)]
      norm_num
    rw [hd0] at hsum_gt
    have h1 := (lt_div_iff₀ hm₁R_pos).mp hsum_gt
    have hmR : (m₁ : ℝ) < 16 := by linarith
    by_contra hgt
    have : (16 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (by omega : 16 ≤ m₁)
    linarith
  have ha01 : a 0 ≤ a 1 := hmono 0 1 (by decide)
  have ha12 : a 1 ≤ a 2 := hmono 1 2 (by decide)
  have ha23 : a 2 ≤ a 3 := hmono 2 3 (by decide)
  have ha34 : a 3 ≤ a 4 := hmono 3 4 (by decide)
  have ha45 : a 4 ≤ a 5 := hmono 4 5 (by decide)
  have ha5_le4 : a 5 ≤ 4 := by nlinarith
  have ha3_ne0 : a 3 ≠ 0 := by
    intro ha3
    have ha0 : a 0 = 0 := by omega
    have ha1 : a 1 = 0 := by omega
    have ha2 : a 2 = 0 := by omega
    have ha5_pos : 1 ≤ a 5 := by nlinarith
    have ha5_z5 : ((a 5 : ℕ) : ZMod 5) ≠ 0 := by
      interval_cases ha5 : a 5 <;> decide
    have hrow0 : intMatToZMod5 u' 0 4 * (a 4 : ZMod 5) +
        intMatToZMod5 u' 0 5 * (a 5 : ZMod 5) = 0 := by
      have hr0 := congrArg (fun z : ℤ ↦ (z : ZMod 5)) (congrFun hu'h 0)
      simp [h, Vec6.toFin, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        ha0, ha1, ha2, ha3] at hr0
      exact hr0
    have hrow1 : intMatToZMod5 u' 1 4 * (a 4 : ZMod 5) +
        intMatToZMod5 u' 1 5 * (a 5 : ZMod 5) = 0 := by
      have hr1 := congrArg (fun z : ℤ ↦ (z : ZMod 5)) (congrFun hu'h 1)
      simp [h, Vec6.toFin, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        ha0, ha1, ha2, ha3] at hr1
      exact hr1
    have hdet_mul : (a 5 : ZMod 5) *
        (intMatToZMod5 u' 0 4 * intMatToZMod5 u' 1 5 -
         intMatToZMod5 u' 1 4 * intMatToZMod5 u' 0 5) = 0 := by
      linear_combination intMatToZMod5 u' 0 4 * hrow1 - intMatToZMod5 u' 1 4 * hrow0
    exact mul_ne_zero ha5_z5 (hind' 4 5 (by decide)) hdet_mul
  refine ⟨u', R', h, ?_, hperm, hu'R', hind', hno_pt', hh_prim, hu'h, hmin'⟩
  -- Prove `h ∈ allDepth0Roots`:
  unfold allDepth0Roots
  simp only [List.mem_flatMap, List.mem_filter, List.mem_filterMap, nat_ble_iff]
  have hmem5 : ∀ x : ℕ, x ≤ 4 → x ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    intro x hx; interval_cases x <;> simp
  refine ⟨a 0, hmem5 _ (by omega), a 1, ⟨hmem5 _ (by omega), ha01⟩,
          a 2, ⟨hmem5 _ (by omega), ha12⟩, a 3, ⟨hmem5 _ (by omega), ha23⟩,
          a 4, ⟨hmem5 _ (by omega), ha34⟩, a 5, ⟨hmem5 _ ha5_le4, ha45⟩, ?_⟩
  rw [hm₁_nat]
  have hm1_0 : Nat.beq m₁ 0 = false := nat_beq_false_iff.mpr (by omega)
  have hm1_18 : Nat.ble m₁ 18 = true := nat_ble_iff.mpr hm₁_le18
  rw [hm1_0, hm1_18]
  have heven_guard : (Nat.beq (Nat.mod sNat 2) 0 && !Nat.ble m₁ 15) = false := by
    cases hs : Nat.beq (Nat.mod sNat 2) 0
    · rfl
    · have hm15 : m₁ ≤ 15 := hm₁_even (nat_beq_iff.mp hs)
      simp [nat_ble_iff.mpr hm15]
  change (if (Nat.beq (Nat.mod sNat 2) 0 && !Nat.ble m₁ 15) then none else _) = some h
  rw [heven_guard, ite_bool_false rfl, nat_beq_false_iff.mpr ha3_ne0, ite_bool_false rfl]
  have hgcd : gcd6Opt (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = some 1 := by
    rw [gcd6Opt_le4 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      (by omega) (by omega) (by omega) (by omega) ha5_le4]
    congr 1
    have h1 := gcd6_eq_finset_gcd h.toFin
    have h2 := finset_gcd_eq_one_of_isPrimitiveIntVec hh_prim
    rw [h2] at h1
    simpa [h, Vec6.toFin] using h1
  rw [hgcd]; rfl

lemma checkNodeD1Split_sound {nd : NodeD1} (hok : checkNodeD1Split nd = true) :
    nd.B.toMat *ᵥ nd.h1.toFin = 0 ∧
    nd.s1.toFin ⬝ᵥ nd.h1.toFin = 1 ∧
    nd.B.toMat * nd.W1.toMat = 1 ∧
    nd.W1.toMat * nd.B.toMat +
      Matrix.of (fun p q : Fin 6 ↦ nd.h1.toFin p * nd.s1.toFin q) = 1 := by
  unfold checkNodeD1Split at hok
  simp only [Bool.and_eq_true, intEq_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hs1⟩, hBW⟩, hWB⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · rw [dot6_eq] at hr0; simpa [Mat5x6.toMat, Matrix.mulVec, dotProduct, Vec6.toFin] using hr0
    · rw [dot6_eq] at hr1; simpa [Mat5x6.toMat, Matrix.mulVec, dotProduct, Vec6.toFin] using hr1
    · rw [dot6_eq] at hr2; simpa [Mat5x6.toMat, Matrix.mulVec, dotProduct, Vec6.toFin] using hr2
    · rw [dot6_eq] at hr3; simpa [Mat5x6.toMat, Matrix.mulVec, dotProduct, Vec6.toFin] using hr3
    · rw [dot6_eq] at hr4; simpa [Mat5x6.toMat, Matrix.mulVec, dotProduct, Vec6.toFin] using hr4
  · rwa [dot6_eq] at hs1
  · ext i j
    have hi : i.val ∈ ([0, 1, 2, 3, 4] : List ℕ) := by fin_cases i <;> simp
    have hj : j.val ∈ ([0, 1, 2, 3, 4] : List ℕ) := by fin_cases j <;> simp
    have hij := intEq_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hBW i.val hi) j.val hj)
    rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      (dsimp [Mat5x6.toMat, Mat6x5.toMat, Mat5x6.row, Vec5.get, Vec5.toFin, Vec6.toFin, dot6,
        Nat.beq] at hij ⊢
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
       omega)
  · ext p q
    have hp : p.val ∈ ([0, 1, 2, 3, 4, 5] : List ℕ) := by fin_cases p <;> simp
    have hq : q.val ∈ ([0, 1, 2, 3, 4, 5] : List ℕ) := by fin_cases q <;> simp
    have hpq := intEq_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hWB p.val hp) q.val hq)
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply, Matrix.one_apply]
    fin_cases p <;> fin_cases q <;>
      (dsimp [Mat5x6.toMat, Mat6x5.toMat, Mat6x5.row, Vec6.get, Vec5.toFin, Vec6.toFin, dot5,
        Nat.beq] at hpq ⊢
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq ⊢
       omega)

private lemma zip_mem_of_eq_length {α β : Type} :
    ∀ (xs : List α) (ys : List β),
      xs.length = ys.length →
      ∀ {y : β}, y ∈ ys → ∃ x ∈ xs, (x, y) ∈ xs.zip ys
  | [], [], _, _, hy => by cases hy
  | x :: xs, y₀ :: ys, hlen, y, hy => by
    simp only [List.length_cons] at hlen
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact ⟨x, List.mem_cons_self, List.mem_cons_self⟩
    · rcases zip_mem_of_eq_length xs ys (by omega) hrest with ⟨x', hx', hzip⟩
      exact ⟨x', List.mem_cons_of_mem x hx', List.mem_cons_of_mem (x, y₀) hzip⟩

lemma checkDepth0To1_sound {d1List : List NodeD1} {h : Vec6}
    (hok : checkDepth0To1 d1List = true) (hh : h ∈ allDepth0Roots) :
    ∃ nd ∈ d1List,
      nd.h1 = h ∧
      nd.B.toMat *ᵥ h.toFin = 0 ∧
      nd.s1.toFin ⬝ᵥ h.toFin = 1 ∧
      nd.B.toMat * nd.W1.toMat = 1 ∧
      nd.W1.toMat * nd.B.toMat +
        Matrix.of (fun p q : Fin 6 ↦ h.toFin p * nd.s1.toFin q) = 1 := by
  unfold checkDepth0To1 at hok
  rw [Bool.and_eq_true, nat_beq_iff] at hok
  rcases hok with ⟨hlen, hall⟩
  rcases zip_mem_of_eq_length d1List allDepth0Roots hlen hh with ⟨nd, hnd_mem, hzip⟩
  have hitem := List.all_eq_true.mp hall (nd, h) hzip
  dsimp only at hitem
  rw [Bool.and_eq_true, vec6Eq_eq_true] at hitem
  rcases hitem with ⟨hh1, hsplit⟩
  have ⟨h1, h2, h3, h4⟩ := checkNodeD1Split_sound hsplit
  rw [hh1] at h1 h2 h4
  exact ⟨nd, hnd_mem, hh1, h1, h2, h3, h4⟩

end TruthMines.LonelyRunnerCodimensionFour
