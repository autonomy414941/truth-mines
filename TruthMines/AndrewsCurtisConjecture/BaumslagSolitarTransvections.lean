import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Baumslag–Solitar `BS(n, n + 1)` Transvection Invariance in Andrews–Curtis Theory

This module establishes the elementary Andrews–Curtis move calculus on balanced presentations
and proves the Baumslag–Solitar `BS(n, n + 1)` transvection invariance:

For every integer `n : ℤ`, every second relator `W : FreeGroup (Fin 2)`, and all `a b : ℤ`, the
automorphism `ψ_{a, b} ∈ Aut⁺(F₂)` sending `x ↦ y^a * x * y^b` and `y ↦ y` is realized by
elementary Andrews–Curtis moves on `![x⁻¹ * y^n * x * (y^(n + 1))⁻¹, W]`:

  `ACEquiv (applyAut (psiAutX a b) ![x⁻¹ * y^n * x * (y^(n + 1))⁻¹, W])`
  `        ![x⁻¹ * y^n * x * (y^(n + 1))⁻¹, W]`.

In particular, every Miller–Schupp presentation `MS(n, w) = ⟨x, y | x⁻¹ y^n x = y^(n+1), x = w⟩`
is Andrews–Curtis equivalent to `ψ_{a, b}(MS(n, w))` for all `n a b : ℤ` and `w : FreeGroup (Fin 2)`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: Minimal Elementary Andrews–Curtis Move Calculus -/

/-- A balanced `r`-generator, `r`-relator group presentation represented as an `r`-tuple of words
in `FreeGroup (Fin r)`. -/
abbrev BalancedPresentation (r : ℕ) : Type :=
  Fin r → FreeGroup (Fin r)

/-- The canonical trivial balanced presentation `⟨x_0, …, x_{r-1} | x_0, …, x_{r-1}⟩`. -/
def trivialPresentation (r : ℕ) : BalancedPresentation r :=
  fun i => FreeGroup.of i

/-- Signed generator `FreeGroup.of k` (`sgn = true`) or `(FreeGroup.of k)⁻¹` (`sgn = false`). -/
def signedGen {r : ℕ} (k : Fin r) (sgn : Bool) : FreeGroup (Fin r) :=
  if sgn then FreeGroup.of k else (FreeGroup.of k)⁻¹

@[simp]
lemma signedGen_inv {r : ℕ} (k : Fin r) (sgn : Bool) :
    (signedGen k sgn)⁻¹ = signedGen k (!sgn) := by
  cases sgn <;> simp [signedGen]

/-- Pointwise update of slot `i` in a balanced presentation `P`. -/
def updateRelator {r : ℕ} (P : BalancedPresentation r) (i : Fin r) (w : FreeGroup (Fin r)) :
    BalancedPresentation r :=
  Function.update P i w

@[simp]
lemma updateRelator_same {r : ℕ} (P : BalancedPresentation r) (i : Fin r) (w : FreeGroup (Fin r)) :
    updateRelator P i w i = w := by
  unfold updateRelator
  exact Function.update_self i w P

lemma updateRelator_other {r : ℕ} (P : BalancedPresentation r) {i j : Fin r}
    (w : FreeGroup (Fin r)) (h : j ≠ i) :
    updateRelator P i w j = P j := by
  unfold updateRelator
  exact Function.update_of_ne h w P

lemma updateRelator_twice {r : ℕ} (P : BalancedPresentation r) (i : Fin r)
    (u v : FreeGroup (Fin r)) :
    updateRelator (updateRelator P i u) i v = updateRelator P i v := by
  funext j
  by_cases h : j = i
  · subst h; simp [updateRelator]
  · simp [updateRelator, h]

lemma updateRelator_noop {r : ℕ} (P : BalancedPresentation r) (i : Fin r) :
    updateRelator P i (P i) = P := by
  funext j
  by_cases h : j = i
  · subst h; simp [updateRelator]
  · simp [updateRelator, h]

/-- Minimal textbook elementary Andrews–Curtis move on `BalancedPresentation r`:
- `invert`: replace `R_i` by `(R_i)⁻¹` (AC1),
- `mulRight`: replace `R_i` by `R_i * R_j` for `i ≠ j` (AC2),
- `conjGen`: replace `R_i` by `g * R_i * g⁻¹` for a signed generator `g = x_k^{±1}` (AC3). -/
inductive ACStep {r : ℕ} : BalancedPresentation r → BalancedPresentation r → Prop
  | invert (P : BalancedPresentation r) (i : Fin r) :
      ACStep P (updateRelator P i (P i)⁻¹)
  | mulRight (P : BalancedPresentation r) (i j : Fin r) (hij : i ≠ j) :
      ACStep P (updateRelator P i (P i * P j))
  | conjGen (P : BalancedPresentation r) (i k : Fin r) (sgn : Bool) :
      ACStep P (updateRelator P i (signedGen k sgn * P i * (signedGen k sgn)⁻¹))

/-- Unstabilized Andrews–Curtis equivalence: reflexive-transitive closure of `ACStep`. -/
inductive ACEquiv {r : ℕ} : BalancedPresentation r → BalancedPresentation r → Prop
  | refl (P : BalancedPresentation r) : ACEquiv P P
  | step {P Q R : BalancedPresentation r} : ACStep P Q → ACEquiv Q R → ACEquiv P R

lemma ACEquiv.single {r : ℕ} {P Q : BalancedPresentation r} (h : ACStep P Q) : ACEquiv P Q :=
  ACEquiv.step h (ACEquiv.refl Q)

lemma ACEquiv.trans {r : ℕ} {P Q R : BalancedPresentation r}
    (hPQ : ACEquiv P Q) (hQR : ACEquiv Q R) : ACEquiv P R := by
  induction hPQ with
  | refl _ => exact hQR
  | step hs _ ih => exact ACEquiv.step hs (ih hQR)

/-- Unstabilized Andrews–Curtis trivializability (`P ~_{AC} ⟨x_0, …, x_{r-1} | x_0, …, x_{r-1}⟩`). -/
def ACTrivial {r : ℕ} (P : BalancedPresentation r) : Prop :=
  ACEquiv P (trivialPresentation r)

/-- Right-multiplying `R_i` by `(R_j)⁻¹` (`i ≠ j`) via three elementary moves. -/
lemma acEquiv_mulRightInv {r : ℕ} (P : BalancedPresentation r) {i j : Fin r} (hij : i ≠ j) :
    ACEquiv P (updateRelator P i (P i * (P j)⁻¹)) := by
  let PA := updateRelator P j (P j)⁻¹
  let PB := updateRelator PA i (PA i * PA j)
  let PC := updateRelator PB j (PB j)⁻¹
  have hA : ACEquiv P PA := ACEquiv.single (ACStep.invert P j)
  have hB : ACEquiv PA PB := ACEquiv.single (ACStep.mulRight PA i j hij)
  have hC : ACEquiv PB PC := ACEquiv.single (ACStep.invert PB j)
  have hEq : PC = updateRelator P i (P i * (P j)⁻¹) := by
    funext m
    by_cases hmi : m = i
    · subst hmi; simp [PC, PB, PA, updateRelator, hij, hij.symm]
    · by_cases hmj : m = j
      · subst hmj; simp [PC, PB, PA, updateRelator, hij, hij.symm]
      · simp [PC, PB, PA, updateRelator, hmi, hmj]
  rw [← hEq]
  exact hA.trans (hB.trans hC)

/-- Every elementary `ACStep` is invertible in `ACEquiv`. -/
lemma ACStep.symm_acEquiv {r : ℕ} {P Q : BalancedPresentation r} (h : ACStep P Q) :
    ACEquiv Q P := by
  cases h with
  | invert i =>
    have hInv := ACEquiv.single (ACStep.invert (updateRelator P i (P i)⁻¹) i)
    have hEq : updateRelator (updateRelator P i (P i)⁻¹) i ((updateRelator P i (P i)⁻¹ i)⁻¹) = P := by
      rw [updateRelator_same, inv_inv, updateRelator_twice, updateRelator_noop]
    rwa [hEq] at hInv
  | mulRight i j hij =>
    have hInv := acEquiv_mulRightInv (updateRelator P i (P i * P j)) hij
    have hEq :
        updateRelator (updateRelator P i (P i * P j)) i
          (updateRelator P i (P i * P j) i * (updateRelator P i (P i * P j) j)⁻¹) = P := by
      rw [updateRelator_same, updateRelator_other _ _ hij.symm, mul_inv_cancel_right,
        updateRelator_twice, updateRelator_noop]
    rwa [hEq] at hInv
  | conjGen i k sgn =>
    have hInv := ACEquiv.single
      (ACStep.conjGen (updateRelator P i (signedGen k sgn * P i * (signedGen k sgn)⁻¹)) i k (!sgn))
    have hEq :
        updateRelator (updateRelator P i (signedGen k sgn * P i * (signedGen k sgn)⁻¹)) i
          (signedGen k (!sgn) *
            updateRelator P i (signedGen k sgn * P i * (signedGen k sgn)⁻¹) i *
            (signedGen k (!sgn))⁻¹) = P := by
      rw [updateRelator_same, updateRelator_twice]
      have hgrp :
          signedGen k (!sgn) * (signedGen k sgn * P i * (signedGen k sgn)⁻¹) *
              (signedGen k (!sgn))⁻¹ = P i := by
        cases sgn <;> simp [signedGen, mul_assoc]
      rw [hgrp, updateRelator_noop]
    rwa [hEq] at hInv

/-- `ACEquiv` is symmetric, making it an equivalence relation on `BalancedPresentation r`. -/
theorem ACEquiv.symm {r : ℕ} {P Q : BalancedPresentation r} (h : ACEquiv P Q) : ACEquiv Q P := by
  induction h with
  | refl P => exact ACEquiv.refl P
  | step hs _ ih => exact ih.trans hs.symm_acEquiv

/-- Conjugating relator `R_i` by an arbitrary free-group word `w : FreeGroup (Fin r)`. -/
theorem acEquiv_conjWord {r : ℕ} (P : BalancedPresentation r) (i : Fin r)
    (w : FreeGroup (Fin r)) :
    ACEquiv P (updateRelator P i (w * P i * w⁻¹)) := by
  have hList : ∀ L : List (Fin r × Bool),
      ∀ Q : BalancedPresentation r,
        ACEquiv Q (updateRelator Q i (FreeGroup.mk L * Q i * (FreeGroup.mk L)⁻¹)) := by
    intro L
    induction L with
    | nil =>
      intro Q
      have hOne : FreeGroup.mk ([] : List (Fin r × Bool)) = 1 := FreeGroup.one_eq_mk.symm
      rw [hOne, one_mul, inv_one, mul_one, updateRelator_noop]
      exact ACEquiv.refl Q
    | cons hd tl ih =>
      intro Q
      let QA := updateRelator Q i (FreeGroup.mk tl * Q i * (FreeGroup.mk tl)⁻¹)
      have hA : ACEquiv Q QA := ih Q
      have hB : ACEquiv QA
          (updateRelator QA i (signedGen hd.1 hd.2 * QA i * (signedGen hd.1 hd.2)⁻¹)) :=
        ACEquiv.single (ACStep.conjGen QA i hd.1 hd.2)
      have hmk : FreeGroup.mk (hd :: tl) = signedGen hd.1 hd.2 * FreeGroup.mk tl := by
        have hhd : signedGen hd.1 hd.2 = FreeGroup.mk [hd] := by
          rcases hd with ⟨k, b⟩
          cases b <;> rfl
        rw [hhd, FreeGroup.mul_mk]
        rfl
      have hEq :
          updateRelator QA i (signedGen hd.1 hd.2 * QA i * (signedGen hd.1 hd.2)⁻¹) =
            updateRelator Q i (FreeGroup.mk (hd :: tl) * Q i * (FreeGroup.mk (hd :: tl))⁻¹) := by
        dsimp only [QA]
        rw [updateRelator_same, updateRelator_twice, hmk, mul_inv_rev]
        simp [mul_assoc]
      rw [← hEq]
      exact hA.trans hB
  rcases w with ⟨L⟩
  rw [FreeGroup.quot_mk_eq_mk]
  exact hList L P

/-- Right-multiplying `R_i` by a conjugate `c * R_j * c⁻¹` (`i ≠ j`). -/
lemma acEquiv_mulRightConj {r : ℕ} (P : BalancedPresentation r) {i j : Fin r} (hij : i ≠ j)
    (c : FreeGroup (Fin r)) :
    ACEquiv P (updateRelator P i (P i * (c * P j * c⁻¹))) := by
  let PA := updateRelator P j (c * P j * c⁻¹)
  let PB := updateRelator PA i (PA i * PA j)
  let PC := updateRelator PB j (c⁻¹ * PB j * (c⁻¹)⁻¹)
  have hA : ACEquiv P PA := acEquiv_conjWord P j c
  have hB : ACEquiv PA PB := ACEquiv.single (ACStep.mulRight PA i j hij)
  have hC : ACEquiv PB PC := acEquiv_conjWord PB j c⁻¹
  have hEq : PC = updateRelator P i (P i * (c * P j * c⁻¹)) := by
    funext m
    by_cases hmi : m = i
    · subst hmi
      dsimp only [PC, PB, PA]
      rw [updateRelator_other _ _ hij, updateRelator_same, updateRelator_other _ _ hij,
        updateRelator_same, updateRelator_same]
    · by_cases hmj : m = j
      · subst hmj
        dsimp only [PC, PB, PA]
        rw [updateRelator_same, updateRelator_other _ _ hij.symm, updateRelator_same,
          updateRelator_other _ _ hij.symm]
        group
      · dsimp only [PC, PB, PA]
        simp [updateRelator_other, hmi, hmj]
  rw [← hEq]
  exact hA.trans (hB.trans hC)

/-- Right-multiplying `R_i` by an inverted conjugate `c * (R_j)⁻¹ * c⁻¹` (`i ≠ j`). -/
lemma acEquiv_mulRightConjInv {r : ℕ} (P : BalancedPresentation r) {i j : Fin r} (hij : i ≠ j)
    (c : FreeGroup (Fin r)) :
    ACEquiv P (updateRelator P i (P i * (c * (P j)⁻¹ * c⁻¹))) := by
  let PA := updateRelator P j (P j)⁻¹
  have hA : ACEquiv P PA := ACEquiv.single (ACStep.invert P j)
  have hB : ACEquiv PA (updateRelator PA i (PA i * (c * PA j * c⁻¹))) :=
    acEquiv_mulRightConj PA hij c
  let PC := updateRelator (updateRelator PA i (PA i * (c * PA j * c⁻¹))) j
    ((updateRelator PA i (PA i * (c * PA j * c⁻¹)) j)⁻¹)
  have hC : ACEquiv (updateRelator PA i (PA i * (c * PA j * c⁻¹))) PC :=
    ACEquiv.single (ACStep.invert _ j)
  have hEq : PC = updateRelator P i (P i * (c * (P j)⁻¹ * c⁻¹)) := by
    funext m
    by_cases hmi : m = i
    · subst hmi
      dsimp only [PC, PA]
      rw [updateRelator_other _ _ hij, updateRelator_same, updateRelator_other _ _ hij,
        updateRelator_same, updateRelator_same]
    · by_cases hmj : m = j
      · subst hmj
        dsimp only [PC, PA]
        rw [updateRelator_same, updateRelator_other _ _ hij.symm, updateRelator_same, inv_inv,
          updateRelator_other _ _ hij.symm]
      · dsimp only [PC, PA]
        simp [updateRelator_other, hmi, hmj]
  rw [← hEq]
  exact hA.trans (hB.trans hC)

/-- Six-move relator swap `(R_i ↔ R_j)` derived purely from `AC1`, `AC2`, and `AC3`. -/
theorem acEquiv_swap {r : ℕ} (P : BalancedPresentation r) {i j : Fin r} (hij : i ≠ j) :
    ACEquiv P (updateRelator (updateRelator P i (P j)) j (P i)) := by
  let PA := updateRelator P i (P i * P j)
  let PB := updateRelator PA j (PA j)⁻¹
  let PC := updateRelator PB j (PB j * PB i)
  let PD := updateRelator PC j (P j * PC j * (P j)⁻¹)
  let PE := updateRelator PD i (PD i * (PD j)⁻¹)
  let PF := updateRelator PE i ((PE j)⁻¹ * PE i * PE j)
  have hA : ACEquiv P PA := ACEquiv.single (ACStep.mulRight P i j hij)
  have hB : ACEquiv PA PB := ACEquiv.single (ACStep.invert PA j)
  have hC : ACEquiv PB PC := ACEquiv.single (ACStep.mulRight PB j i hij.symm)
  have hD : ACEquiv PC PD := acEquiv_conjWord PC j (P j)
  have hE : ACEquiv PD PE := acEquiv_mulRightInv PD hij
  have hF : ACEquiv PE PF := by
    simpa [inv_inv] using acEquiv_conjWord PE i (PE j)⁻¹
  have hPDj : PD j = P i := by
    dsimp only [PD, PC, PB, PA]
    rw [updateRelator_same, updateRelator_same, updateRelator_same,
      updateRelator_other _ _ hij, updateRelator_other _ _ hij.symm, updateRelator_same]
    group
  have hPDi : PD i = P i * P j := by
    dsimp only [PD, PC, PB, PA]
    rw [updateRelator_other _ _ hij, updateRelator_other _ _ hij,
      updateRelator_other _ _ hij, updateRelator_same]
  have hPEj : PE j = P i := by
    dsimp only [PE]
    rw [updateRelator_other _ _ hij.symm, hPDj]
  have hPEi : PE i = P i * P j * (P i)⁻¹ := by
    dsimp only [PE]
    rw [updateRelator_same, hPDi, hPDj]
  have hEq : PF = updateRelator (updateRelator P i (P j)) j (P i) := by
    funext m
    by_cases hmi : m = i
    · subst hmi
      dsimp only [PF]
      rw [updateRelator_same, updateRelator_other _ _ hij, updateRelator_same, hPEj, hPEi]
      group
    · by_cases hmj : m = j
      · subst hmj
        dsimp only [PF]
        rw [updateRelator_other _ _ hij.symm, updateRelator_same, hPEj]
      · dsimp only [PF, PE, PD, PC, PB, PA]
        simp [updateRelator_other, hmi, hmj]
  rw [← hEq]
  exact hA.trans (hB.trans (hC.trans (hD.trans (hE.trans hF))))

/-! ### Section 2: Free-Group Endomorphism Equivariance and Nielsen Automorphisms on `F₂` -/

/-- Action of a group endomorphism (or automorphism) `φ` of `FreeGroup (Fin r)` on a balanced
presentation `P`. -/
def applyHom {r : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin r))
    (P : BalancedPresentation r) : BalancedPresentation r :=
  fun i => φ (P i)

/-- Action of a group automorphism `φ : MulAut (FreeGroup (Fin r))` on a balanced presentation. -/
def applyAut {r : ℕ} (φ : MulAut (FreeGroup (Fin r)))
    (P : BalancedPresentation r) : BalancedPresentation r :=
  fun i => φ (P i)

@[simp]
lemma applyAut_one {r : ℕ} (P : BalancedPresentation r) :
    applyAut (1 : MulAut (FreeGroup (Fin r))) P = P :=
  rfl

@[simp]
lemma applyAut_mul {r : ℕ} (φ ψ : MulAut (FreeGroup (Fin r))) (P : BalancedPresentation r) :
    applyAut (φ * ψ) P = applyAut φ (applyAut ψ P) :=
  rfl

lemma applyHom_updateRelator {r : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin r))
    (P : BalancedPresentation r) (i : Fin r) (w : FreeGroup (Fin r)) :
    applyHom φ (updateRelator P i w) = updateRelator (applyHom φ P) i (φ w) := by
  funext j
  by_cases h : j = i
  · subst h; simp [applyHom, updateRelator]
  · simp [applyHom, updateRelator, h]

/-- Every endomorphism of `FreeGroup (Fin r)` transports `ACEquiv` paths to `ACEquiv` paths! -/
theorem acEquiv_applyHom {r : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin r))
    {P Q : BalancedPresentation r} (h : ACEquiv P Q) :
    ACEquiv (applyHom φ P) (applyHom φ Q) := by
  induction h with
  | refl P₀ => exact ACEquiv.refl _
  | @step P₀ Q₀ R₀ hs _ ih =>
    refine ACEquiv.trans ?_ ih
    cases hs with
    | invert i =>
      rw [applyHom_updateRelator, map_inv]
      exact ACEquiv.single (ACStep.invert (applyHom φ P₀) i)
    | mulRight i j hij =>
      rw [applyHom_updateRelator, map_mul]
      exact ACEquiv.single (ACStep.mulRight (applyHom φ P₀) i j hij)
    | conjGen i k sgn =>
      rw [applyHom_updateRelator, map_mul, map_mul, map_inv]
      exact acEquiv_conjWord (applyHom φ P₀) i (φ (signedGen k sgn))

/-- Every automorphism `φ ∈ MulAut (FreeGroup (Fin r))` preserves `ACEquiv` in both directions. -/
theorem acEquiv_applyAut {r : ℕ} (φ : MulAut (FreeGroup (Fin r)))
    {P Q : BalancedPresentation r} (h : ACEquiv P Q) :
    ACEquiv (applyAut φ P) (applyAut φ Q) :=
  acEquiv_applyHom φ.toMonoidHom h

/-- Inner conjugation `g ↦ c * g * c⁻¹` as an element of `MulAut (FreeGroup (Fin r))`. -/
def innerAut {r : ℕ} (c : FreeGroup (Fin r)) : MulAut (FreeGroup (Fin r)) :=
  MulAut.conj c

@[simp]
lemma innerAut_apply {r : ℕ} (c x : FreeGroup (Fin r)) :
    innerAut c x = c * x * c⁻¹ :=
  rfl

/-- Every inner automorphism `MulAut.conj c` is realized by `AC3` conjugations on every slot of `P`. -/
theorem acEquiv_innerAut {r : ℕ} (c : FreeGroup (Fin r)) (P : BalancedPresentation r) :
    ACEquiv (applyAut (innerAut c) P) P := by
  have hSub : ∀ (k : ℕ) (hk : k ≤ r),
      ACEquiv P (fun j : Fin r => if (j : ℕ) < k then c * P j * c⁻¹ else P j) := by
    intro k hk
    induction k with
    | zero =>
      simpa using ACEquiv.refl P
    | succ m ih =>
      have hm : m ≤ r := Nat.le_of_succ_le hk
      let Pm : BalancedPresentation r :=
        fun j : Fin r => if (j : ℕ) < m then c * P j * c⁻¹ else P j
      have h1 : ACEquiv P Pm := ih hm
      let idx : Fin r := ⟨m, hk⟩
      have hPm_idx : Pm idx = P idx := by
        simp [Pm, idx]
      have h2 : ACEquiv Pm (updateRelator Pm idx (c * Pm idx * c⁻¹)) :=
        acEquiv_conjWord Pm idx c
      have hEq :
          updateRelator Pm idx (c * Pm idx * c⁻¹) =
            (fun j : Fin r => if (j : ℕ) < m + 1 then c * P j * c⁻¹ else P j) := by
        funext j
        by_cases hj : j = idx
        · subst hj
          rw [updateRelator_same, hPm_idx]
          simp [idx]
        · rw [updateRelator_other _ _ hj]
          have hne : (j : ℕ) ≠ m := fun hval => hj (Fin.ext hval)
          by_cases hlt : (j : ℕ) < m
          · have hlt' : (j : ℕ) < m + 1 := Nat.lt_succ_of_lt hlt
            simp [Pm, hlt, hlt']
          · have hlt' : ¬ (j : ℕ) < m + 1 := by omega
            simp [Pm, hlt, hlt']
      rw [hEq] at h2
      exact h1.trans h2
  have hAll := (hSub r le_rfl).symm
  have hEq : (fun j : Fin r => if (j : ℕ) < r then c * P j * c⁻¹ else P j) =
      applyAut (innerAut c) P := by
    funext j
    simp [j.isLt, applyAut, innerAut, MulAut.conj_apply]
  rwa [hEq] at hAll

/-- If a set of automorphisms `S` stabilizes `P` up to `ACEquiv`, then the entire subgroup
`Subgroup.closure S ≤ MulAut (FreeGroup (Fin r))` stabilizes `P` up to `ACEquiv`! -/
theorem acEquiv_of_mem_closure {r : ℕ} {S : Set (MulAut (FreeGroup (Fin r)))}
    {P : BalancedPresentation r}
    (hS : ∀ φ ∈ S, ACEquiv (applyAut φ P) P)
    {φ : MulAut (FreeGroup (Fin r))} (hφ : φ ∈ Subgroup.closure S) :
    ACEquiv (applyAut φ P) P := by
  induction hφ using Subgroup.closure_induction with
  | mem ψ hψ => exact hS ψ hψ
  | one => exact ACEquiv.refl P
  | mul ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    rw [applyAut_mul]
    exact (acEquiv_applyAut ψ₁ ih₂).trans ih₁
  | inv ψ _ ih =>
    have h1 : ACEquiv (applyAut ψ⁻¹ (applyAut ψ P)) (applyAut ψ⁻¹ P) :=
      acEquiv_applyAut ψ⁻¹ ih
    have hEq : applyAut ψ⁻¹ (applyAut ψ P) = P := by
      rw [← applyAut_mul, inv_mul_cancel, applyAut_one]
    rw [hEq] at h1
    exact h1.symm

/-! ### Rank-2 Generators and Elementary Nielsen Automorphisms -/

/-- First generator `x = x_0` of `FreeGroup (Fin 2)`. -/
def genX : FreeGroup (Fin 2) := FreeGroup.of 0

/-- Second generator `y = x_1` of `FreeGroup (Fin 2)`. -/
def genY : FreeGroup (Fin 2) := FreeGroup.of 1

/-- Construct a `FreeGroup (Fin 2)` endomorphism sending `x ↦ ux` and `y ↦ uy`. -/
def liftTwo (ux uy : FreeGroup (Fin 2)) : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![ux, uy]

@[simp]
lemma liftTwo_genX (ux uy : FreeGroup (Fin 2)) : liftTwo ux uy genX = ux := by
  simp [liftTwo, genX]

@[simp]
lemma liftTwo_genY (ux uy : FreeGroup (Fin 2)) : liftTwo ux uy genY = uy := by
  simp [liftTwo, genY]

/-- Construct a group automorphism `MulAut G` from mutually inverse `MonoidHom`s. -/
def mkMulAut {G : Type*} [Group G] (f g : G →* G)
    (hfg : f.comp g = MonoidHom.id G) (hgf : g.comp f = MonoidHom.id G) : MulAut G where
  toFun := f
  invFun := g
  left_inv x := DFunLike.congr_fun hgf x
  right_inv x := DFunLike.congr_fun hfg x
  map_mul' := f.map_mul

@[simp]
lemma mkMulAut_apply {G : Type*} [Group G] (f g : G →* G)
    (hfg : f.comp g = MonoidHom.id G) (hgf : g.comp f = MonoidHom.id G) (x : G) :
    mkMulAut f g hfg hgf x = f x :=
  rfl

@[simp]
lemma mkMulAut_inv_apply {G : Type*} [Group G] (f g : G →* G)
    (hfg : f.comp g = MonoidHom.id G) (hgf : g.comp f = MonoidHom.id G) (x : G) :
    (mkMulAut f g hfg hgf)⁻¹ x = g x :=
  rfl

@[simp]
lemma mkMulAut_symm_apply {G : Type*} [Group G] (f g : G →* G)
    (hfg : f.comp g = MonoidHom.id G) (hgf : g.comp f = MonoidHom.id G) (x : G) :
    (mkMulAut f g hfg hgf).symm x = g x :=
  rfl

lemma mulAut_f2_ext {φ ψ : MulAut (FreeGroup (Fin 2))}
    (hX : φ genX = ψ genX) (hY : φ genY = ψ genY) : φ = ψ := by
  apply MulEquiv.ext
  have hHom : φ.toMonoidHom = ψ.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · simpa [genX] using hX
    · simpa [genY] using hY
  exact fun w => DFunLike.congr_fun hHom w

lemma liftTwo_comp_id {ux uy vx vy : FreeGroup (Fin 2)}
    (hX : liftTwo ux uy vx = genX) (hY : liftTwo ux uy vy = genY) :
    (liftTwo ux uy).comp (liftTwo vx vy) = MonoidHom.id (FreeGroup (Fin 2)) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · simpa [liftTwo, genX] using hX
  · simpa [liftTwo, genY] using hY

/-- Transvection `θ̃ : (x, y) ↦ (x * y, y)` in `MulAut (FreeGroup (Fin 2))`. -/
def autTransvectionX : MulAut (FreeGroup (Fin 2)) :=
  mkMulAut
    (liftTwo (genX * genY) genY)
    (liftTwo (genX * genY⁻¹) genY)
    (liftTwo_comp_id (by simp) (by simp))
    (liftTwo_comp_id (by simp) (by simp))

/-- Transvection `θ : (x, y) ↦ (x, y * x)` in `MulAut (FreeGroup (Fin 2))`. -/
def autTransvectionY : MulAut (FreeGroup (Fin 2)) :=
  mkMulAut
    (liftTwo genX (genY * genX))
    (liftTwo genX (genY * genX⁻¹))
    (liftTwo_comp_id (by simp) (by simp))
    (liftTwo_comp_id (by simp) (by simp))

/-- Generator swap `τ : (x, y) ↦ (y, x)` in `MulAut (FreeGroup (Fin 2))`. -/
def autSwap : MulAut (FreeGroup (Fin 2)) :=
  mkMulAut
    (liftTwo genY genX)
    (liftTwo genY genX)
    (liftTwo_comp_id (by simp) (by simp))
    (liftTwo_comp_id (by simp) (by simp))

/-- First-generator reflection `σ_x : (x, y) ↦ (x⁻¹, y)` in `MulAut (FreeGroup (Fin 2))`. -/
def autInvertX : MulAut (FreeGroup (Fin 2)) :=
  mkMulAut
    (liftTwo genX⁻¹ genY)
    (liftTwo genX⁻¹ genY)
    (liftTwo_comp_id (by simp) (by simp))
    (liftTwo_comp_id (by simp) (by simp))

/-- Second-generator reflection `σ_y : (x, y) ↦ (x, y⁻¹)` in `MulAut (FreeGroup (Fin 2))`. -/
def autInvertY : MulAut (FreeGroup (Fin 2)) :=
  mkMulAut
    (liftTwo genX genY⁻¹)
    (liftTwo genX genY⁻¹)
    (liftTwo_comp_id (by simp) (by simp))
    (liftTwo_comp_id (by simp) (by simp))

/-- Simultaneous generator inversion `ι : (x, y) ↦ (x⁻¹, y⁻¹)` in `MulAut (FreeGroup (Fin 2))`. -/
def autInvertBoth : MulAut (FreeGroup (Fin 2)) :=
  autInvertX * autInvertY

/-- Two-sided `y`-transvection-conjugation `ψ_{a, b} : (x, y) ↦ (y^a * x * y^b, y)`. -/
def psiAutX (a b : ℤ) : MulAut (FreeGroup (Fin 2)) :=
  innerAut (genY ^ a) * autTransvectionX ^ (a + b)

/-- The orientation-preserving Nielsen subgroup `Aut⁺(F₂) = ⟨θ̃, θ⟩` together with all inner
automorphisms `Inn(F₂)`. -/
def AutPlusF2 : Subgroup (MulAut (FreeGroup (Fin 2))) :=
  Subgroup.closure ({autTransvectionX, autTransvectionY} ∪ Set.range innerAut)

/-- The full Nielsen automorphism group `Aut(F₂) = ⟨τ, σ_x, σ_y, θ̃, θ, Inn(F₂)⟩`. -/
def NielsenAutF2 : Subgroup (MulAut (FreeGroup (Fin 2))) :=
  Subgroup.closure
    ({autSwap, autInvertX, autInvertY, autTransvectionX, autTransvectionY} ∪ Set.range innerAut)

@[simp]
lemma autTransvectionX_genX : autTransvectionX genX = genX * genY := by
  simp [autTransvectionX]

@[simp]
lemma autTransvectionX_genY : autTransvectionX genY = genY := by
  simp [autTransvectionX]

@[simp]
lemma autTransvectionX_inv_genX : autTransvectionX⁻¹ genX = genX * genY⁻¹ := by
  simp [autTransvectionX]

@[simp]
lemma autTransvectionX_inv_genY : autTransvectionX⁻¹ genY = genY := by
  simp [autTransvectionX]

@[simp]
lemma autTransvectionY_genX : autTransvectionY genX = genX := by
  simp [autTransvectionY]

@[simp]
lemma autTransvectionY_genY : autTransvectionY genY = genY * genX := by
  simp [autTransvectionY]

@[simp]
lemma autTransvectionY_inv_genX : autTransvectionY⁻¹ genX = genX := by
  simp [autTransvectionY]

@[simp]
lemma autTransvectionY_inv_genY : autTransvectionY⁻¹ genY = genY * genX⁻¹ := by
  simp [autTransvectionY]

@[simp]
lemma autSwap_genX : autSwap genX = genY := by
  simp [autSwap]

@[simp]
lemma autSwap_genY : autSwap genY = genX := by
  simp [autSwap]

@[simp]
lemma autInvertX_genX : autInvertX genX = genX⁻¹ := by
  simp [autInvertX]

@[simp]
lemma autInvertX_genY : autInvertX genY = genY := by
  simp [autInvertX]

@[simp]
lemma autInvertY_genX : autInvertY genX = genX := by
  simp [autInvertY]

@[simp]
lemma autInvertY_genY : autInvertY genY = genY⁻¹ := by
  simp [autInvertY]

@[simp]
lemma autInvertBoth_genX : autInvertBoth genX = genX⁻¹ := by
  simp [autInvertBoth]

@[simp]
lemma autInvertBoth_genY : autInvertBoth genY = genY⁻¹ := by
  simp [autInvertBoth]

lemma autTransvectionX_zpow_genY (m : ℤ) : (autTransvectionX ^ m) genY = genY := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, MulAut.mul_apply, autTransvectionX_genY, ih]
  | pred k ih =>
    have hsub : -(↑k : ℤ) - 1 = -(↑k : ℤ) + (-1) := rfl
    rw [hsub, zpow_add, MulAut.mul_apply, zpow_neg_one, autTransvectionX_inv_genY, ih]

@[simp]
lemma psiAutX_genY (a b : ℤ) : psiAutX a b genY = genY := by
  simp only [psiAutX, MulAut.mul_apply, autTransvectionX_zpow_genY, innerAut_apply]
  group

/-- Explicit formula `(ψ_{a, b})(x) = y^a * x * y^b` and `(ψ_{a, b})(y) = y`. -/
lemma psiAutX_genX (a b : ℤ) : psiAutX a b genX = genY ^ a * genX * genY ^ b := by
  have hpow : ∀ m : ℤ, (autTransvectionX ^ m) genX = genX * genY ^ m := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, MulAut.mul_apply, autTransvectionX_genX, map_mul, ih,
        autTransvectionX_zpow_genY]
      group
    | pred k ih =>
      have hsub : -(↑k : ℤ) - 1 = -(↑k : ℤ) + (-1) := rfl
      rw [hsub, zpow_add, MulAut.mul_apply, zpow_neg_one, autTransvectionX_inv_genX,
        map_mul, map_inv, ih, autTransvectionX_zpow_genY]
      group
  simp only [psiAutX, MulAut.mul_apply, hpow, innerAut_apply]
  group

/-- The orientation-preserving quarter-turn `S : (x, y) ↦ (y⁻¹, x)` inside `Aut⁺(F₂)`. -/
def autBraidS : MulAut (FreeGroup (Fin 2)) :=
  innerAut genY⁻¹ * autTransvectionX⁻¹ * autTransvectionY * autTransvectionX⁻¹

@[simp]
lemma autBraidS_genX : autBraidS genX = genY⁻¹ := by
  simp only [autBraidS, MulAut.mul_apply, autTransvectionX_inv_genX, map_mul, map_inv,
    autTransvectionY_genX, autTransvectionY_genY, autTransvectionX_inv_genY, innerAut_apply]
  group

@[simp]
lemma autBraidS_genY : autBraidS genY = genX := by
  simp only [autBraidS, MulAut.mul_apply, autTransvectionX_inv_genY,
    autTransvectionY_genY, map_mul, autTransvectionX_inv_genX, innerAut_apply]
  group

lemma autBraidS_mem_autPlusF2 : autBraidS ∈ AutPlusF2 := by
  have hInn : innerAut genY⁻¹ ∈ AutPlusF2 :=
    Subgroup.subset_closure (Or.inr ⟨genY⁻¹, rfl⟩)
  have hTX : autTransvectionX ∈ AutPlusF2 :=
    Subgroup.subset_closure (Or.inl (Set.mem_insert _ _))
  have hTY : autTransvectionY ∈ AutPlusF2 :=
    Subgroup.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ hInn (Subgroup.inv_mem _ hTX)) hTY)
    (Subgroup.inv_mem _ hTX)

lemma autInvertBoth_eq_braidS_sq : autInvertBoth = autBraidS * autBraidS := by
  apply mulAut_f2_ext
  · simp
  · simp

lemma autInvertBoth_mem_autPlusF2 : autInvertBoth ∈ AutPlusF2 := by
  rw [autInvertBoth_eq_braidS_sq]
  exact Subgroup.mul_mem _ autBraidS_mem_autPlusF2 autBraidS_mem_autPlusF2

lemma autSwap_mul_autSwap : autSwap * autSwap = 1 := by
  apply mulAut_f2_ext <;> simp

lemma autTransvectionY_eq_conj_autSwap :
    autTransvectionY = autSwap * autTransvectionX * autSwap := by
  apply mulAut_f2_ext <;> simp

lemma autInvertY_eq_braidS_mul_autSwap : autInvertY = autBraidS * autSwap := by
  apply mulAut_f2_ext <;> simp

lemma autInvertX_eq_autSwap_mul_braidS : autInvertX = autSwap * autBraidS := by
  apply mulAut_f2_ext <;> simp

lemma autSwap_eq_braidS_inv_mul_autInvertY : autSwap = autBraidS⁻¹ * autInvertY := by
  rw [autInvertY_eq_braidS_mul_autSwap, inv_mul_cancel_left]

lemma autPlusF2_le_nielsenAutF2 : AutPlusF2 ≤ NielsenAutF2 := by
  refine Subgroup.closure_mono ?_
  intro φ hφ
  rcases hφ with hpair | hinn
  · rcases hpair with rfl | hty
    · exact Or.inl (by simp)
    · rw [Set.mem_singleton_iff] at hty
      subst hty
      exact Or.inl (by simp)
  · exact Or.inr hinn

/-- Two-generator criterion for `Aut⁺(F₂)`-invariance: since `Inn(F₂)` is automatically AC-realized
on every presentation, AC-realizing `θ̃` and `θ` suffices for all of `Aut⁺(F₂)`. -/
theorem acEquiv_of_autPlusF2 {P : BalancedPresentation 2}
    (hX : ACEquiv (applyAut autTransvectionX P) P)
    (hY : ACEquiv (applyAut autTransvectionY P) P)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ AutPlusF2) :
    ACEquiv (applyAut φ P) P := by
  refine acEquiv_of_mem_closure ?_ hφ
  intro ψ hψ
  rcases hψ with hpair | ⟨c, rfl⟩
  · rcases hpair with rfl | hty
    · exact hX
    · rw [Set.mem_singleton_iff] at hty
      subst hty
      exact hY
  · exact acEquiv_innerAut c P

/-- Minimal two-generator criterion for full `Aut(F₂)`-invariance: AC-realizing just `θ̃`
(`autTransvectionX`) and `τ` (`autSwap`) automatically AC-realizes the entire `NielsenAutF2`! -/
theorem acEquiv_of_nielsenAutF2_of_swap {P : BalancedPresentation 2}
    (hX : ACEquiv (applyAut autTransvectionX P) P)
    (hSwap : ACEquiv (applyAut autSwap P) P)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ NielsenAutF2) :
    ACEquiv (applyAut φ P) P := by
  let G : Subgroup (MulAut (FreeGroup (Fin 2))) :=
    Subgroup.closure ({autTransvectionX, autSwap} ∪ Set.range innerAut)
  have hG : ∀ ψ ∈ G, ACEquiv (applyAut ψ P) P := by
    intro ψ hψ
    refine acEquiv_of_mem_closure ?_ hψ
    intro ξ hξ
    rcases hξ with hpair | ⟨c, rfl⟩
    · rcases hpair with rfl | hsw
      · exact hX
      · rw [Set.mem_singleton_iff] at hsw
        subst hsw
        exact hSwap
    · exact acEquiv_innerAut c P
  have hTX_G : autTransvectionX ∈ G :=
    Subgroup.subset_closure (Or.inl (Set.mem_insert _ _))
  have hSw_G : autSwap ∈ G :=
    Subgroup.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hTY_G : autTransvectionY ∈ G := by
    rw [autTransvectionY_eq_conj_autSwap]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hSw_G hTX_G) hSw_G
  have hPlus_le_G : AutPlusF2 ≤ G := by
    rw [AutPlusF2, Subgroup.closure_le]
    intro ξ hξ
    rcases hξ with hpair | hinn
    · rcases hpair with rfl | hty
      · exact hTX_G
      · rw [Set.mem_singleton_iff] at hty
        subst hty
        exact hTY_G
    · exact Subgroup.subset_closure (Or.inr hinn)
  have hS_G : autBraidS ∈ G := hPlus_le_G autBraidS_mem_autPlusF2
  have hIY_G : autInvertY ∈ G := by
    rw [autInvertY_eq_braidS_mul_autSwap]
    exact Subgroup.mul_mem _ hS_G hSw_G
  have hIX_G : autInvertX ∈ G := by
    rw [autInvertX_eq_autSwap_mul_braidS]
    exact Subgroup.mul_mem _ hSw_G hS_G
  have hLe : NielsenAutF2 ≤ G := by
    rw [NielsenAutF2, Subgroup.closure_le]
    intro ξ hξ
    rcases hξ with hgen | hinn
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
      rcases hgen with rfl | rfl | rfl | rfl | rfl
      · exact hSw_G
      · exact hIX_G
      · exact hIY_G
      · exact hTX_G
      · exact hTY_G
    · exact Subgroup.subset_closure (Or.inr hinn)
  exact hG φ (hLe hφ)

/-- Criterion for full `Aut(F₂)`-invariance from `Aut⁺(F₂)`-invariance plus `σ_y` (`autInvertY`). -/
theorem acEquiv_of_nielsenAutF2_of_autPlus_and_invertY {P : BalancedPresentation 2}
    (hPlus : ∀ ψ ∈ AutPlusF2, ACEquiv (applyAut ψ P) P)
    (hIY : ACEquiv (applyAut autInvertY P) P)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ NielsenAutF2) :
    ACEquiv (applyAut φ P) P := by
  have hTX : ACEquiv (applyAut autTransvectionX P) P :=
    hPlus autTransvectionX (Subgroup.subset_closure (Or.inl (Set.mem_insert _ _)))
  have hSinv : ACEquiv (applyAut autBraidS⁻¹ P) P :=
    hPlus autBraidS⁻¹ (Subgroup.inv_mem _ autBraidS_mem_autPlusF2)
  have hSw : ACEquiv (applyAut autSwap P) P := by
    rw [autSwap_eq_braidS_inv_mul_autInvertY, applyAut_mul]
    exact (acEquiv_applyAut autBraidS⁻¹ hIY).trans hSinv
  exact acEquiv_of_nielsenAutF2_of_swap hTX hSw hφ

/-- Transporting full `Aut(F₂)`-invariance along an `ACEquiv` equivalence `P ~_{AC} Q` or an
`Aut(F₂)`-orbit equivalence `P ~_{AC} ψ(Q)`. -/
theorem acEquiv_nielsenAutF2_of_applyAut {P Q : BalancedPresentation 2}
    {ψ : MulAut (FreeGroup (Fin 2))} (hψ : ψ ∈ NielsenAutF2)
    (hPQ : ACEquiv P (applyAut ψ Q))
    (hQ : ∀ ξ ∈ NielsenAutF2, ACEquiv (applyAut ξ Q) Q)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ NielsenAutF2) :
    ACEquiv (applyAut φ P) P := by
  have h1 : ACEquiv (applyAut φ P) (applyAut φ (applyAut ψ Q)) :=
    acEquiv_applyAut φ hPQ
  have hConjMem : ψ⁻¹ * φ * ψ ∈ NielsenAutF2 :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hψ) hφ) hψ
  have h2 : ACEquiv (applyAut ψ (applyAut (ψ⁻¹ * φ * ψ) Q)) (applyAut ψ Q) :=
    acEquiv_applyAut ψ (hQ (ψ⁻¹ * φ * ψ) hConjMem)
  have hEq : applyAut ψ (applyAut (ψ⁻¹ * φ * ψ) Q) = applyAut φ (applyAut ψ Q) := by
    simp only [← applyAut_mul]
    group
  rw [hEq] at h2
  exact h1.trans (h2.trans hPQ.symm)

theorem acEquiv_nielsenAutF2_of_acEquiv {P Q : BalancedPresentation 2}
    (hPQ : ACEquiv P Q)
    (hQ : ∀ ξ ∈ NielsenAutF2, ACEquiv (applyAut ξ Q) Q)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ NielsenAutF2) :
    ACEquiv (applyAut φ P) P :=
  acEquiv_nielsenAutF2_of_applyAut (Subgroup.one_mem _) (by simpa using hPQ) hQ hφ

/-- The trivial rank-2 presentation `⟨x, y | x, y⟩` is invariant under all of `NielsenAutF2`, and
hence so is every AC-trivial rank-2 presentation. -/
theorem acEquiv_nielsenAutF2_trivialPresentation
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ NielsenAutF2) :
    ACEquiv (applyAut φ (trivialPresentation 2)) (trivialPresentation 2) := by
  refine acEquiv_of_nielsenAutF2_of_swap ?_ ?_ hφ
  · have hm := ACEquiv.single (ACStep.mulRight (trivialPresentation 2) 0 1 (by decide))
    have hEq : updateRelator (trivialPresentation 2) 0
        (trivialPresentation 2 0 * trivialPresentation 2 1) =
        applyAut autTransvectionX (trivialPresentation 2) := by
      funext i; fin_cases i
      · change updateRelator (trivialPresentation 2) 0
          (trivialPresentation 2 0 * trivialPresentation 2 1) 0 =
          autTransvectionX genX
        rw [updateRelator_same]
        change genX * genY = autTransvectionX genX
        simp
      · change updateRelator (trivialPresentation 2) 0
          (trivialPresentation 2 0 * trivialPresentation 2 1) 1 =
          autTransvectionX genY
        rw [updateRelator_other _ _ (by decide)]
        change genY = autTransvectionX genY
        simp
    exact (hEq ▸ hm).symm
  · have hs := acEquiv_swap (trivialPresentation 2) (by decide : (0 : Fin 2) ≠ 1)
    have hEq : updateRelator (updateRelator (trivialPresentation 2) 0 (trivialPresentation 2 1))
        1 (trivialPresentation 2 0) =
        applyAut autSwap (trivialPresentation 2) := by
      funext i; fin_cases i
      · change updateRelator (updateRelator (trivialPresentation 2) 0 (trivialPresentation 2 1))
          1 (trivialPresentation 2 0) 0 = autSwap genX
        rw [updateRelator_other _ _ (by decide), updateRelator_same]
        change genY = autSwap genX
        simp
      · change updateRelator (updateRelator (trivialPresentation 2) 0 (trivialPresentation 2 1))
          1 (trivialPresentation 2 0) 1 = autSwap genY
        rw [updateRelator_same]
        change genX = autSwap genY
        simp
    exact (hEq ▸ hs).symm

/-! ### Section 3: Baumslag–Solitar `BS(n, n + 1)` Transvection Invariance -/

/-- The Baumslag–Solitar relator `x⁻¹ * y^n * x * (y^(n + 1))⁻¹`. -/
def baumslagSolitarRelator (n : ℤ) : FreeGroup (Fin 2) :=
  genX⁻¹ * genY ^ n * genX * (genY ^ (n + 1))⁻¹

/-- The Miller–Schupp presentation `MS(n, w) = ⟨x, y | x⁻¹ y^n x (y^(n+1))⁻¹, x⁻¹ w⟩`. -/
def millerSchupp (n : ℤ) (w : FreeGroup (Fin 2)) : BalancedPresentation 2 :=
  ![baumslagSolitarRelator n, genX⁻¹ * w]

/-- Core letter-by-letter transvection lemma: with `r₁ = x⁻¹ y^n x (y^(n+1))⁻¹` fixed in slot `0`,
elementary AC moves transform `pref * (y^n * W * y⁻ⁿ)` into `pref * θ̃(W)` in slot `1` for every
word `W : FreeGroup (Fin 2)`! -/
lemma acEquiv_bsTransvection_slot1_aux (n : ℤ) :
    ∀ (L : List (Fin 2 × Bool)) (pref : FreeGroup (Fin 2)),
      ACEquiv
        ![baumslagSolitarRelator n, pref * (genY ^ n * FreeGroup.mk L * (genY ^ n)⁻¹)]
        ![baumslagSolitarRelator n, pref * autTransvectionX (FreeGroup.mk L)] := by
  intro L
  induction L with
  | nil =>
    intro pref
    have hOne : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := FreeGroup.one_eq_mk.symm
    rw [hOne, map_one]
    have hgrp : pref * (genY ^ n * (1 : FreeGroup (Fin 2)) * (genY ^ n)⁻¹) = pref * 1 := by group
    rw [hgrp]
    exact ACEquiv.refl _
  | cons hd tl ih =>
    intro pref
    rcases hd with ⟨k, b⟩
    have hmk : FreeGroup.mk ((k, b) :: tl) = signedGen k b * FreeGroup.mk tl := by
      have hhd : signedGen k b = FreeGroup.mk [(k, b)] := by
        cases b <;> rfl
      rw [hhd, FreeGroup.mul_mk]
      rfl
    let tailConj : FreeGroup (Fin 2) := genY ^ n * FreeGroup.mk tl * (genY ^ n)⁻¹
    have hSplit :
        pref * (genY ^ n * FreeGroup.mk ((k, b) :: tl) * (genY ^ n)⁻¹) =
          pref * (genY ^ n * signedGen k b * (genY ^ n)⁻¹) * tailConj := by
      rw [hmk]
      dsimp only [tailConj]
      group
    rw [hSplit, hmk, map_mul]
    -- Step 1: conjugate slot 1 by `tailConj` to expose `y^n * signedGen k b * y⁻ⁿ` on the right
    let P0 : BalancedPresentation 2 :=
      ![baumslagSolitarRelator n, pref * (genY ^ n * signedGen k b * (genY ^ n)⁻¹) * tailConj]
    let P1 : BalancedPresentation 2 :=
      ![baumslagSolitarRelator n, tailConj * pref * (genY ^ n * signedGen k b * (genY ^ n)⁻¹)]
    have hConj1 : ACEquiv P0 P1 := by
      have hc := acEquiv_conjWord P0 1 tailConj
      have hEq : updateRelator P0 1 (tailConj * P0 1 * tailConj⁻¹) = P1 := by
        funext j; fin_cases j
        · rw [updateRelator_other _ _ (by decide)]; rfl
        · change updateRelator P0 1 (tailConj * P0 1 * tailConj⁻¹) 1 = P1 1
          rw [updateRelator_same]
          dsimp only [P0, P1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; group
      rwa [hEq] at hc
    -- Step 2: transform `y^n * signedGen k b * y⁻ⁿ` into `autTransvectionX (signedGen k b)`
    let P2 : BalancedPresentation 2 :=
      ![baumslagSolitarRelator n, tailConj * pref * autTransvectionX (signedGen k b)]
    have hLetter : ACEquiv P1 P2 := by
      fin_cases k
      · cases b
        · -- `x⁻¹`: multiply on the right by `genX * baumslagSolitarRelator n * genX⁻¹`
          have hm := acEquiv_mulRightConj P1 (by decide : (1 : Fin 2) ≠ 0) genX
          have hEq : updateRelator P1 1 (P1 1 * (genX * P1 0 * genX⁻¹)) = P2 := by
            funext j; fin_cases j
            · rw [updateRelator_other _ _ (by decide)]; rfl
            · change updateRelator P1 1 (P1 1 * (genX * P1 0 * genX⁻¹)) 1 = P2 1
              rw [updateRelator_same]
              have hsg : signedGen (0 : Fin 2) false = genX⁻¹ := rfl
              change tailConj * pref * (genY ^ n * signedGen (0 : Fin 2) false * (genY ^ n)⁻¹) *
                (genX * baumslagSolitarRelator n * genX⁻¹) =
                tailConj * pref * autTransvectionX (signedGen (0 : Fin 2) false)
              rw [hsg, map_inv, autTransvectionX_genX]
              dsimp only [baumslagSolitarRelator]
              group
          rwa [hEq] at hm
        · -- `x`: multiply on the right by `genY⁻¹ * (baumslagSolitarRelator n)⁻¹ * genY`
          have hm := acEquiv_mulRightConjInv P1 (by decide : (1 : Fin 2) ≠ 0) genY⁻¹
          have hEq : updateRelator P1 1 (P1 1 * (genY⁻¹ * (P1 0)⁻¹ * (genY⁻¹)⁻¹)) = P2 := by
            funext j; fin_cases j
            · rw [updateRelator_other _ _ (by decide)]; rfl
            · change updateRelator P1 1 (P1 1 * (genY⁻¹ * (P1 0)⁻¹ * (genY⁻¹)⁻¹)) 1 = P2 1
              rw [updateRelator_same]
              have hsg : signedGen (0 : Fin 2) true = genX := rfl
              change tailConj * pref * (genY ^ n * signedGen (0 : Fin 2) true * (genY ^ n)⁻¹) *
                (genY⁻¹ * (baumslagSolitarRelator n)⁻¹ * (genY⁻¹)⁻¹) =
                tailConj * pref * autTransvectionX (signedGen (0 : Fin 2) true)
              rw [hsg, autTransvectionX_genX]
              dsimp only [baumslagSolitarRelator]
              group
          rwa [hEq] at hm
      · -- `y` or `y⁻¹`: `y^n * y^{±1} * y⁻ⁿ = y^{±1} = autTransvectionX (y^{±1})` identically!
        have hEq : P1 = P2 := by
          cases b
          · funext j; fin_cases j
            · rfl
            · have hsg : signedGen (1 : Fin 2) false = genY⁻¹ := rfl
              change tailConj * pref * (genY ^ n * signedGen (1 : Fin 2) false * (genY ^ n)⁻¹) =
                tailConj * pref * autTransvectionX (signedGen (1 : Fin 2) false)
              rw [hsg, map_inv, autTransvectionX_genY]
              group
          · funext j; fin_cases j
            · rfl
            · have hsg : signedGen (1 : Fin 2) true = genY := rfl
              change tailConj * pref * (genY ^ n * signedGen (1 : Fin 2) true * (genY ^ n)⁻¹) =
                tailConj * pref * autTransvectionX (signedGen (1 : Fin 2) true)
              rw [hsg, autTransvectionX_genY]
              group
        rw [hEq]
        exact ACEquiv.refl P2
    -- Step 3: conjugate slot 1 back by `tailConj⁻¹` and apply the induction hypothesis `ih`!
    let P3 : BalancedPresentation 2 :=
      ![baumslagSolitarRelator n, (pref * autTransvectionX (signedGen k b)) * tailConj]
    have hConj2 : ACEquiv P2 P3 := by
      have hc := acEquiv_conjWord P2 1 tailConj⁻¹
      have hEq : updateRelator P2 1 (tailConj⁻¹ * P2 1 * (tailConj⁻¹)⁻¹) = P3 := by
        funext j; fin_cases j
        · rw [updateRelator_other _ _ (by decide)]; rfl
        · change updateRelator P2 1 (tailConj⁻¹ * P2 1 * (tailConj⁻¹)⁻¹) 1 = P3 1
          rw [updateRelator_same]
          dsimp only [P2, P3]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; group
      rwa [hEq] at hc
    have hRec := ih (pref * autTransvectionX (signedGen k b))
    have hTarget :
        ![baumslagSolitarRelator n,
          (pref * autTransvectionX (signedGen k b)) * autTransvectionX (FreeGroup.mk tl)] =
        ![baumslagSolitarRelator n,
          pref * (autTransvectionX (signedGen k b) * autTransvectionX (FreeGroup.mk tl))] := by
      funext j; fin_cases j <;> simp [mul_assoc]
    rw [hTarget] at hRec
    exact hConj1.trans (hLetter.trans (hConj2.trans hRec))

/-- The transvection `θ̃ : (x, y) ↦ (x * y, y)` is realized by elementary Andrews–Curtis moves on
`![baumslagSolitarRelator n, W]` for every `n : ℤ` and every `W : FreeGroup (Fin 2)`. -/
theorem acEquiv_autTransvectionX_baumslagSolitar (n : ℤ) (W : FreeGroup (Fin 2)) :
    ACEquiv
      (applyAut autTransvectionX ![baumslagSolitarRelator n, W])
      ![baumslagSolitarRelator n, W] := by
  -- Step A: conjugate `![r₁, W]` in slot 1 by `y^n`
  let P := (![baumslagSolitarRelator n, W] : BalancedPresentation 2)
  have hConjW : ACEquiv P ![baumslagSolitarRelator n, genY ^ n * W * (genY ^ n)⁻¹] := by
    have hc := acEquiv_conjWord P 1 (genY ^ n)
    have hEq : updateRelator P 1 (genY ^ n * P 1 * (genY ^ n)⁻¹) =
        ![baumslagSolitarRelator n, genY ^ n * W * (genY ^ n)⁻¹] := by
      funext j; fin_cases j
      · rw [updateRelator_other _ _ (by decide)]; rfl
      · change updateRelator P 1 (genY ^ n * P 1 * (genY ^ n)⁻¹) 1 = genY ^ n * W * (genY ^ n)⁻¹
        rw [updateRelator_same]; rfl
    rwa [hEq] at hc
  -- Step B: apply `acEquiv_bsTransvection_slot1_aux` with `pref = 1`
  have hSlot1 : ACEquiv
      ![baumslagSolitarRelator n, genY ^ n * W * (genY ^ n)⁻¹]
      ![baumslagSolitarRelator n, autTransvectionX W] := by
    rcases W with ⟨L⟩
    rw [FreeGroup.quot_mk_eq_mk]
    have hAux := acEquiv_bsTransvection_slot1_aux n L 1
    simpa [one_mul] using hAux
  -- Step C: conjugate slot 0 by `y⁻¹` since `θ̃(r₁) = y⁻¹ * r₁ * y`
  let Q := (![baumslagSolitarRelator n, autTransvectionX W] : BalancedPresentation 2)
  have hSlot0 : ACEquiv Q (applyAut autTransvectionX P) := by
    have hc := acEquiv_conjWord Q 0 genY⁻¹
    have hEq : updateRelator Q 0 (genY⁻¹ * Q 0 * (genY⁻¹)⁻¹) = applyAut autTransvectionX P := by
      funext j; fin_cases j
      · change updateRelator Q 0 (genY⁻¹ * Q 0 * (genY⁻¹)⁻¹) 0 =
          autTransvectionX (baumslagSolitarRelator n)
        rw [updateRelator_same]
        dsimp only [Q, baumslagSolitarRelator]
        simp only [Matrix.cons_val_zero, map_mul, map_inv, map_zpow,
          autTransvectionX_genX, autTransvectionX_genY]
        group
      · change updateRelator Q 0 (genY⁻¹ * Q 0 * (genY⁻¹)⁻¹) 1 = autTransvectionX W
        rw [updateRelator_other _ _ (by decide)]; rfl
    rwa [hEq] at hc
  exact (hConjW.trans (hSlot1.trans hSlot0)).symm

/-- Baumslag–Solitar `BS(n, n + 1)` transvection invariance:
For every integer `n : ℤ`, every second relator `W : FreeGroup (Fin 2)`, and all `a b : ℤ`,
the automorphism `ψ_{a, b} : (x, y) ↦ (y^a * x * y^b, y)` is realized by elementary Andrews–Curtis
moves on `![baumslagSolitarRelator n, W]`. -/
theorem acEquiv_bsTransvection (n a b : ℤ) (W : FreeGroup (Fin 2)) :
    ACEquiv
      (applyAut (psiAutX a b) ![baumslagSolitarRelator n, W])
      ![baumslagSolitarRelator n, W] := by
  let S : Set (MulAut (FreeGroup (Fin 2))) := {autTransvectionX} ∪ Set.range innerAut
  have hS : ∀ φ ∈ S, ACEquiv (applyAut φ ![baumslagSolitarRelator n, W])
      ![baumslagSolitarRelator n, W] := by
    intro φ hφ
    rcases hφ with htx | ⟨c, rfl⟩
    · rw [Set.mem_singleton_iff] at htx
      subst htx
      exact acEquiv_autTransvectionX_baumslagSolitar n W
    · exact acEquiv_innerAut c _
  have hMem : psiAutX a b ∈ Subgroup.closure S := by
    refine Subgroup.mul_mem _ ?_ ?_
    · exact Subgroup.subset_closure (Or.inr ⟨genY ^ a, rfl⟩)
    · have hTX : autTransvectionX ∈ Subgroup.closure S :=
        Subgroup.subset_closure (Or.inl (Set.mem_singleton _))
      exact zpow_mem hTX (a + b)
  exact acEquiv_of_mem_closure hS hMem

/-- **Universal Miller–Schupp Two-Sided Transvection Corollary**:
Every Miller–Schupp presentation `MS(n, w)` is Andrews–Curtis equivalent to `ψ_{a, b}(MS(n, w))`
for all `n a b : ℤ` and `w : FreeGroup (Fin 2)`. -/
theorem acEquiv_millerSchupp_psi (n a b : ℤ) (w : FreeGroup (Fin 2)) :
    ACEquiv (applyAut (psiAutX a b) (millerSchupp n w)) (millerSchupp n w) :=
  acEquiv_bsTransvection n a b (genX⁻¹ * w)

/-- The swapped Baumslag–Solitar relator `y⁻¹ * x^m * y * (x^(m + 1))⁻¹`. -/
def baumslagSolitarRelatorY (m : ℤ) : FreeGroup (Fin 2) :=
  genY⁻¹ * genX ^ m * genY * (genX ^ (m + 1))⁻¹

lemma autSwap_baumslagSolitarRelator (m : ℤ) :
    autSwap (baumslagSolitarRelator m) = baumslagSolitarRelatorY m := by
  simp [baumslagSolitarRelator, baumslagSolitarRelatorY]

lemma autSwap_baumslagSolitarRelatorY (m : ℤ) :
    autSwap (baumslagSolitarRelatorY m) = baumslagSolitarRelator m := by
  simp [baumslagSolitarRelator, baumslagSolitarRelatorY]

/-- Helper for two-relator slot swap `![u, v] ~_{AC} ![v, u]`. -/
lemma acEquiv_swap_pair (u v : FreeGroup (Fin 2)) :
    ACEquiv ![u, v] ![v, u] := by
  have hs := acEquiv_swap (![u, v] : BalancedPresentation 2) (by decide : (0 : Fin 2) ≠ 1)
  have hEq : updateRelator (updateRelator (![u, v] : BalancedPresentation 2) 0 ((![u, v] : BalancedPresentation 2) 1))
      1 ((![u, v] : BalancedPresentation 2) 0) = ![v, u] := by
    funext i; fin_cases i
    · change updateRelator (updateRelator (![u, v] : BalancedPresentation 2) 0 v) 1 u 0 = v
      rw [updateRelator_other _ _ (by decide), updateRelator_same]
    · change updateRelator (updateRelator (![u, v] : BalancedPresentation 2) 0 v) 1 u 1 = u
      rw [updateRelator_same]
  rwa [hEq] at hs

/-- Transvection `θ : (x, y) ↦ (x, y * x)` is AC-realized whenever `baumslagSolitarRelatorY m`
appears in slot `0`. -/
theorem acEquiv_autTransvectionY_baumslagSolitarY_slot0 (m : ℤ) (W : FreeGroup (Fin 2)) :
    ACEquiv
      (applyAut autTransvectionY ![baumslagSolitarRelatorY m, W])
      ![baumslagSolitarRelatorY m, W] := by
  have hBase := acEquiv_autTransvectionX_baumslagSolitar m (autSwap W)
  have hImg := acEquiv_applyAut autSwap hBase
  have hRHS : applyAut autSwap ![baumslagSolitarRelator m, autSwap W] =
      ![baumslagSolitarRelatorY m, W] := by
    funext i; fin_cases i
    · exact autSwap_baumslagSolitarRelator m
    · change (autSwap * autSwap) W = W
      rw [autSwap_mul_autSwap]; rfl
  have hComm : autSwap * autTransvectionX = autTransvectionY * autSwap := by
    apply mulAut_f2_ext <;> simp
  have hLHS : applyAut autSwap (applyAut autTransvectionX ![baumslagSolitarRelator m, autSwap W]) =
      applyAut autTransvectionY ![baumslagSolitarRelatorY m, W] := by
    rw [← hRHS, ← applyAut_mul, ← applyAut_mul, hComm]
  rwa [hLHS, hRHS] at hImg

/-- Transvection `θ : (x, y) ↦ (x, y * x)` is AC-realized whenever `baumslagSolitarRelatorY m`
appears in slot `1`. -/
theorem acEquiv_autTransvectionY_baumslagSolitarY_slot1 (m : ℤ) (W : FreeGroup (Fin 2)) :
    ACEquiv
      (applyAut autTransvectionY ![W, baumslagSolitarRelatorY m])
      ![W, baumslagSolitarRelatorY m] := by
  have hSw1 : ACEquiv
      (applyAut autTransvectionY ![W, baumslagSolitarRelatorY m])
      (applyAut autTransvectionY ![baumslagSolitarRelatorY m, W]) :=
    acEquiv_applyAut autTransvectionY (acEquiv_swap_pair W (baumslagSolitarRelatorY m))
  have hMid := acEquiv_autTransvectionY_baumslagSolitarY_slot0 m W
  have hSw2 := acEquiv_swap_pair (baumslagSolitarRelatorY m) W
  exact hSw1.trans (hMid.trans hSw2)

end TruthMines.AndrewsCurtisConjecture
