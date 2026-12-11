import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import TruthMines.RotaBasisConjecture.LatinSquaresAndHuangRotaOnn

set_option autoImplicit false

namespace TruthMines.RotaBasisConjecture

/-!
# Isotopy Factorization of Alon–Tarsi Numbers, Exact Rank-4 Resolution, Odd-Rank Isotopy Barrier, and Flag-Compatible Bases

This module establishes four structural results complementing `GlynnPrimeMinusOneTheorem`:

1. **Universal Symbol-Relabeling Factorization (`alonTarsiNumber_eq_factorial_mul_normalized`)**:
   For **every** `m : ℕ` (both even and odd order `m + 1`), permuting symbols multiplies both
   `latinRowSign` and `latinColSign` by `(sign γ)^(m + 1)`, preserving `latinSign` identically and
   yielding `alonTarsiNumber (m + 1) = ((m + 1)! : ℤ) * normalizedAlonTarsiNumber m`.
2. **Even-Order Reduced Isotopy Factorization (`alonTarsiNumber_eq_factorial_mul_reduced`)**:
   When `Even (m + 1)`, permuting rows `1, ..., m` also preserves `latinSign`, giving
   `alonTarsiNumber (m + 1) = ((m + 1)! : ℤ) * (m! : ℤ) * reducedAlonTarsiNumber m`, where
   `reducedAlonTarsiNumber m` sums over only `(m!)^m` tuples `ψ : Fin m → Equiv.Perm (Fin m)` via
   `Equiv.Perm.decomposeFin`.
3. **Exact Kernel Values at `n = 2, 3, 4`, Unconditional All-Char-`∉ {2, 3}` Rank-4 `RBC`, and
   Zappa/Stones–Wanless Odd-Order Isotopy Breakdown**:
   - `alonTarsiNumber 2 = 2` (`evenLatinSquareCount 2 = 2`, `oddLatinSquareCount 2 = 0`),
   - `reducedAlonTarsiNumber 2 = 1` (`n = 3`) while `alonTarsiNumber 3 = 0` (proving that reduced
     Latin-square non-vanishing does **not** lift to `AT(n) ≠ 0` in odd rank `n = 3`),
   - `alonTarsiNumber 4 = 576` (`evenLatinSquareCount 4 = 576`, `oddLatinSquareCount 4 = 0`),
     establishing `RotaVectorSpaceConjecture K 4` over **every** field `K` with `(2 : K) ≠ 0` and
     `(3 : K) ≠ 0` (extending Glynn's `p = 5` result from `char K ∈ {0, 5}` to all characteristics
     `p ∉ {2, 3}`).
4. **All-Characteristic Flag-Compatible Rota Theorem (`isRotaTransversal_of_upperTriangular_and_latin`)**:
   Over every field `K` (including `𝔽_2` and `𝔽_3`) and every dimension `n` (even or odd), every
   Latin square `π` simultaneously decomposes any `n`-tuple of upper-triangular (flag-compatible)
   bases of `K^n` into `n` rainbow bases.
-/

/-! ## Part 1: Symbol-Relabeling Normalization and Reduced Isotopy Factorization -/

/-- A Latin square of order `m + 1` is **normalized** if its `0`-th row is the identity permutation. -/
def IsNormalizedLatinSucc {m : ℕ} (τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) : Prop :=
  IsLatinRowTuple τ ∧ τ 0 = 1

instance instDecidableIsNormalizedLatinSucc {m : ℕ} :
    DecidablePred (@IsNormalizedLatinSucc m) := by
  intro τ; unfold IsNormalizedLatinSucc; infer_instance

/-- Signed count of normalized `(m + 1) × (m + 1)` Latin squares. -/
def normalizedAlonTarsiNumber (m : ℕ) : ℤ :=
  ∑ τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)),
    if h : IsNormalizedLatinSucc τ then latinSign h.1 else 0

/-- Embed an `m`-tuple `ψ : Fin m → Equiv.Perm (Fin m)` as a reduced `(m + 1) × (m + 1)` row-tuple
with row `0` equal to `1` and `τ (k.succ) 0 = k.succ` via `Equiv.Perm.decomposeFin`. -/
def expandReducedRows {m : ℕ} (ψ : Fin m → Equiv.Perm (Fin m)) :
    Fin (m + 1) → Equiv.Perm (Fin (m + 1)) :=
  Fin.cases 1 (fun k => Equiv.Perm.decomposeFin.symm (k.succ, ψ k))

@[simp]
theorem expandReducedRows_zero {m : ℕ} (ψ : Fin m → Equiv.Perm (Fin m)) :
    expandReducedRows ψ 0 = 1 := by
  simp [expandReducedRows]

@[simp]
theorem expandReducedRows_succ {m : ℕ} (ψ : Fin m → Equiv.Perm (Fin m)) (k : Fin m) :
    expandReducedRows ψ k.succ = Equiv.Perm.decomposeFin.symm (k.succ, ψ k) := by
  simp [expandReducedRows]

theorem expandReducedRows_apply_zero {m : ℕ} (ψ : Fin m → Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    expandReducedRows ψ i 0 = i := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro k; simp

/-- Signed count of **reduced** `(m + 1) × (m + 1)` Latin squares (`row 0 = id` and `col 0 = id`),
parameterized directly over `Fin m → Equiv.Perm (Fin m)` (`(m!)^m` candidates). -/
def reducedAlonTarsiNumber (m : ℕ) : ℤ :=
  ∑ ψ : Fin m → Equiv.Perm (Fin m), latinSignExt (expandReducedRows ψ)

/-- Count of all reduced `(m + 1) × (m + 1)` Latin squares (unsigned). -/
def reducedLatinSquareCount (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun ψ : Fin m → Equiv.Perm (Fin m) =>
    IsLatinRowTuple (expandReducedRows ψ))).card

theorem decomposeFin_fst_eq_apply_zero {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (Equiv.Perm.decomposeFin σ).1 = σ 0 := by
  conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply σ]
  exact (Equiv.Perm.decomposeFin_symm_apply_zero _ _).symm

/-- Permuting symbols `τ i ↦ γ * τ i` preserves `latinSignExt` in **every** dimension `n` (even or odd). -/
theorem latinSignExt_mul_left {n : ℕ} (γ : Equiv.Perm (Fin n))
    (τ : Fin n → Equiv.Perm (Fin n)) :
    latinSignExt (fun i => γ * τ i) = latinSignExt τ := by
  have hlat_iff : IsLatinRowTuple (fun i => γ * τ i) ↔ IsLatinRowTuple τ := by
    constructor
    · intro h j i₁ i₂ heq
      dsimp only at heq
      exact h j (by change γ (τ i₁ j) = γ (τ i₂ j); rw [heq])
    · intro h j i₁ i₂ heq
      exact h j (γ.injective heq)
  by_cases hτ : IsLatinRowTuple τ
  · have hτ' : IsLatinRowTuple (fun i => γ * τ i) := hlat_iff.mpr hτ
    simp only [latinSignExt, hτ, hτ', ↓reduceDIte, latinSign]
    have hrow : latinRowSign (fun i => γ * τ i) =
        ((Equiv.Perm.sign γ : ℤ) ^ n) * latinRowSign τ := by
      unfold latinRowSign
      have hstep : ∀ i : Fin n, (Equiv.Perm.sign (γ * τ i) : ℤ) =
          (Equiv.Perm.sign γ : ℤ) * (Equiv.Perm.sign (τ i) : ℤ) := by
        intro i; rw [map_mul, Units.val_mul]
      simp_rw [hstep]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcol : latinColSign hτ' =
        ((Equiv.Perm.sign γ : ℤ) ^ n) * latinColSign hτ := by
      unfold latinColSign
      have hcol_eq : ∀ j : Fin n, colPermOfLatin hτ' j = γ * colPermOfLatin hτ j := by
        intro j; apply Equiv.ext; intro i; rfl
      simp_rw [hcol_eq, map_mul, Units.val_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsq : ((Equiv.Perm.sign γ : ℤ) ^ n) * ((Equiv.Perm.sign γ : ℤ) ^ n) = 1 := by
      rw [← mul_pow]
      have hu : (Equiv.Perm.sign γ : ℤ) * (Equiv.Perm.sign γ : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign γ) with h1 | hm1
        · simp [h1]
        · simp [hm1]
      rw [hu, one_pow]
    calc
      latinRowSign (fun i => γ * τ i) * latinColSign hτ'
          = (((Equiv.Perm.sign γ : ℤ) ^ n) * ((Equiv.Perm.sign γ : ℤ) ^ n)) *
              (latinRowSign τ * latinColSign hτ) := by rw [hrow, hcol]; ring
      _ = latinRowSign τ * latinColSign hτ := by rw [hsq, one_mul]
  · have hτ' : ¬ IsLatinRowTuple (fun i => γ * τ i) := fun h => hτ (hlat_iff.mp h)
    simp [latinSignExt, hτ, hτ']

/-- **Universal First-Row Normalization (`AT(m + 1) = (m + 1)! * AT_norm(m + 1)`)**:
Valid for every `m : ℕ` regardless of parity. -/
theorem alonTarsiNumber_eq_factorial_mul_normalized (m : ℕ) :
    alonTarsiNumber (m + 1) = (((m + 1).factorial : ℕ) : ℤ) * normalizedAlonTarsiNumber m := by
  let splitSym : (Equiv.Perm (Fin (m + 1)) ×
      { τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) // τ 0 = 1 }) ≃
      (Fin (m + 1) → Equiv.Perm (Fin (m + 1))) :=
    { toFun := fun ⟨γ, τ⟩ i => γ * τ.1 i
      invFun := fun τ => (τ 0, ⟨fun i => (τ 0)⁻¹ * τ i, inv_mul_cancel (τ 0)⟩)
      left_inv := fun ⟨γ, τ⟩ => by
        apply Prod.ext
        · dsimp; rw [τ.2, mul_one]
        · apply Subtype.ext; apply funext; intro i; apply Equiv.ext; intro x
          change ((γ * τ.1 0)⁻¹ * (γ * τ.1 i)) x = τ.1 i x
          have h0 : γ * τ.1 0 = γ := by rw [τ.2, mul_one]
          rw [h0]
          exact γ.symm_apply_apply (τ.1 i x)
      right_inv := fun τ => by
        apply funext; intro i; apply Equiv.ext; intro x
        exact (τ 0).apply_symm_apply (τ i x) }
  unfold alonTarsiNumber
  have hsum_eq := Fintype.sum_equiv splitSym
    (fun q => latinSignExt (splitSym q))
    latinSignExt
    (fun _ => rfl)
  rw [← hsum_eq, Fintype.sum_prod_type]
  have hconst : ∀ γ : Equiv.Perm (Fin (m + 1)),
      (∑ τ : { τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) // τ 0 = 1 },
        latinSignExt (splitSym (γ, τ))) =
      normalizedAlonTarsiNumber m := by
    intro γ
    have hinv_γ : ∀ τ : { τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) // τ 0 = 1 },
        latinSignExt (splitSym (γ, τ)) = latinSignExt τ.1 :=
      fun τ => latinSignExt_mul_left γ τ.1
    simp_rw [hinv_γ]
    unfold normalizedAlonTarsiNumber
    have hfilt : (∑ τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)),
        if h : IsNormalizedLatinSucc τ then latinSign h.1 else 0) =
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) => τ 0 = 1),
          latinSignExt τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h0 : τ 0 = 1
      · by_cases hlat : IsLatinRowTuple τ
        · have hn : IsNormalizedLatinSucc τ := ⟨hlat, h0⟩
          simp [hn, h0, latinSignExt, hlat]
        · have hn : ¬ IsNormalizedLatinSucc τ := fun h => hlat h.1
          simp [hn, h0, latinSignExt, hlat]
      · have hn : ¬ IsNormalizedLatinSucc τ := fun h => h0 h.2
        simp [hn, h0]
    rw [hfilt]
    exact (Finset.sum_subtype
      (p := fun τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) => τ 0 = 1)
      (F := inferInstance)
      (Finset.univ.filter (fun τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) => τ 0 = 1))
      (fun τ => by simp)
      latinSignExt).symm
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Permuting rows by `α ∈ S_n` transforms `latinSignExt` by `(sign α)^n`; hence when `Even n`,
permuting rows preserves `latinSignExt`. -/
theorem latinSignExt_comp_rows_even {n : ℕ} (heven : Even n)
    (α : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin n)) :
    latinSignExt (fun i => τ (α i)) = latinSignExt τ := by
  have hlat_iff : IsLatinRowTuple (fun i => τ (α i)) ↔ IsLatinRowTuple τ := by
    constructor
    · intro h j i₁ i₂ heq
      have h1 : α⁻¹ i₁ = α⁻¹ i₂ := h j (by simp [heq])
      exact α.symm.injective h1
    · intro h j i₁ i₂ heq
      exact α.injective (h j heq)
  by_cases hτ : IsLatinRowTuple τ
  · have hτ' : IsLatinRowTuple (fun i => τ (α i)) := hlat_iff.mpr hτ
    simp only [latinSignExt, hτ, hτ', ↓reduceDIte, latinSign]
    have hrow : latinRowSign (fun i => τ (α i)) = latinRowSign τ := by
      unfold latinRowSign
      exact Fintype.prod_equiv α _ _ (fun _ => rfl)
    have hcol : latinColSign hτ' = latinColSign hτ := by
      unfold latinColSign
      have hcol_eq : ∀ j : Fin n, colPermOfLatin hτ' j = (colPermOfLatin hτ j) * α := by
        intro j; apply Equiv.ext; intro i; rfl
      simp_rw [hcol_eq, map_mul, Units.val_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpow1 : (Equiv.Perm.sign α : ℤ) ^ n = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign α) with h1 | hm1
        · simp [h1]
        · simp [hm1, heven.neg_one_pow]
      rw [hpow1, mul_one]
    rw [hrow, hcol]
  · have hτ' : ¬ IsLatinRowTuple (fun i => τ (α i)) := fun h => hτ (hlat_iff.mp h)
    simp [latinSignExt, hτ, hτ']

/-- Embed `β : Equiv.Perm (Fin m)` into `Equiv.Perm (Fin (m + 1))` fixing `0` (`0 ↦ 0`, `k.succ ↦ (β k).succ`). -/
def liftPermFixingZero {m : ℕ} (β : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, β)

@[simp]
theorem liftPermFixingZero_zero {m : ℕ} (β : Equiv.Perm (Fin m)) :
    liftPermFixingZero β 0 = 0 := by
  simp [liftPermFixingZero]

@[simp]
theorem liftPermFixingZero_succ {m : ℕ} (β : Equiv.Perm (Fin m)) (k : Fin m) :
    liftPermFixingZero β k.succ = (β k).succ := by
  simp [liftPermFixingZero]

/-- **Even-Order Reduced Isotopy Factorization (`AT(m + 1) = (m + 1)! * m! * AT_red(m + 1)`)**:
When `Even (m + 1)`, every normalized Latin square factors uniquely into a row permutation
`β : Equiv.Perm (Fin m)` fixing row `0` and a reduced Latin square `expandReducedRows ψ`. -/
theorem normalizedAlonTarsiNumber_eq_factorial_mul_reduced {m : ℕ} (heven : Even (m + 1)) :
    normalizedAlonTarsiNumber m = ((m.factorial : ℕ) : ℤ) * reducedAlonTarsiNumber m := by
  let NormLatin := { τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) // IsNormalizedLatinSucc τ }
  let RedLatin := { ψ : Fin m → Equiv.Perm (Fin m) // IsLatinRowTuple (expandReducedRows ψ) }
  have hbij_to : ∀ p : Equiv.Perm (Fin m) × RedLatin,
      IsNormalizedLatinSucc (fun i => expandReducedRows p.2.1 (liftPermFixingZero p.1 i)) := by
    rintro ⟨β, ⟨ψ, hψ⟩⟩
    refine ⟨?_, by simp⟩
    intro j i₁ i₂ heq
    exact (liftPermFixingZero β).injective (hψ j heq)
  let extractBeta : NormLatin → Equiv.Perm (Fin m) := fun x =>
    (Equiv.Perm.decomposeFin (colPermOfLatin x.2.1 0)).2
  have hcol0_zero : ∀ x : NormLatin, colPermOfLatin x.2.1 0 0 = 0 := by
    rintro ⟨τ, ⟨hlat, h0⟩⟩
    change τ 0 0 = 0
    rw [h0]; rfl
  have hcol0_eq_lift : ∀ x : NormLatin,
      colPermOfLatin x.2.1 0 = liftPermFixingZero (extractBeta x) := by
    intro x
    unfold liftPermFixingZero extractBeta
    conv_lhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply (colPermOfLatin x.2.1 0)]
    congr 1
    apply Prod.ext
    · rw [decomposeFin_fst_eq_apply_zero, hcol0_zero x]
    · rfl
  let extractPsi : NormLatin → Fin m → Equiv.Perm (Fin m) := fun x k =>
    (Equiv.Perm.decomposeFin (x.1 ((liftPermFixingZero (extractBeta x)).symm k.succ))).2
  have hexpand_extract : ∀ x : NormLatin,
      expandReducedRows (extractPsi x) =
        fun i => x.1 ((liftPermFixingZero (extractBeta x)).symm i) := by
    intro x
    ext i j
    refine Fin.cases ?_ ?_ i
    · have hsymm0 : (liftPermFixingZero (extractBeta x)).symm 0 = 0 := by
        apply (liftPermFixingZero (extractBeta x)).injective
        simp
      rw [hsymm0, x.2.2]
      rfl
    · intro k
      dsimp [expandReducedRows, extractPsi]
      set r := (liftPermFixingZero (extractBeta x)).symm k.succ
      have hr0 : x.1 r 0 = k.succ := by
        change colPermOfLatin x.2.1 0 r = k.succ
        rw [hcol0_eq_lift x]
        exact (liftPermFixingZero (extractBeta x)).apply_symm_apply k.succ
      have hperm_eq : Equiv.Perm.decomposeFin.symm
          (k.succ, (Equiv.Perm.decomposeFin (x.1 r)).2) = x.1 r := by
        conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply (x.1 r)]
        congr 1
        apply Prod.ext
        · rw [decomposeFin_fst_eq_apply_zero, hr0]
        · rfl
      rw [hperm_eq]
  have hpsi_latin : ∀ x : NormLatin, IsLatinRowTuple (expandReducedRows (extractPsi x)) := by
    intro x
    rw [hexpand_extract x]
    intro j i₁ i₂ heq
    exact (liftPermFixingZero (extractBeta x)).symm.injective (x.2.1 j heq)
  let equivNorm : (Equiv.Perm (Fin m) × RedLatin) ≃ NormLatin :=
    { toFun := fun p => ⟨fun i => expandReducedRows p.2.1 (liftPermFixingZero p.1 i), hbij_to p⟩
      invFun := fun x => (extractBeta x, ⟨extractPsi x, hpsi_latin x⟩)
      left_inv := fun ⟨β, ⟨ψ, hψ⟩⟩ => by
        set y : NormLatin := ⟨fun i => expandReducedRows ψ (liftPermFixingZero β i), hbij_to ⟨β, ⟨ψ, hψ⟩⟩⟩
        have hcol_y : colPermOfLatin y.2.1 0 = liftPermFixingZero β := by
          apply Equiv.ext
          intro i
          change expandReducedRows ψ (liftPermFixingZero β i) 0 = liftPermFixingZero β i
          exact expandReducedRows_apply_zero ψ _
        have hbeta_eq : extractBeta y = β := by
          unfold extractBeta
          rw [hcol_y]
          unfold liftPermFixingZero
          simp
        apply Prod.ext
        · exact hbeta_eq
        · apply Subtype.ext
          apply funext
          intro k
          have hexp := congrFun (hexpand_extract y) k.succ
          dsimp [y] at hexp
          rw [hbeta_eq, Equiv.apply_symm_apply] at hexp
          rw [expandReducedRows_succ, expandReducedRows_succ] at hexp
          have hpair := congrArg Equiv.Perm.decomposeFin hexp
          simp only [Equiv.apply_symm_apply] at hpair
          exact (Prod.mk.inj hpair).2
      right_inv := fun x => by
        apply Subtype.ext
        ext i j
        have hexp := congrFun (hexpand_extract x) (liftPermFixingZero (extractBeta x) i)
        dsimp at hexp ⊢
        rw [hexp, Equiv.symm_apply_apply] }
  have hnorm_sum : normalizedAlonTarsiNumber m = ∑ x : NormLatin, latinSignExt x.1 := by
    unfold normalizedAlonTarsiNumber
    have hfilt : (∑ τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)),
        if h : IsNormalizedLatinSucc τ then latinSign h.1 else 0) =
        ∑ τ ∈ Finset.univ.filter (IsNormalizedLatinSucc (m := m)), latinSignExt τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : IsNormalizedLatinSucc τ
      · simp [h, latinSignExt, h.1]
      · simp [h]
    rw [hfilt]
    exact Finset.sum_subtype (p := IsNormalizedLatinSucc (m := m)) (F := inferInstance)
      (Finset.univ.filter (IsNormalizedLatinSucc (m := m))) (fun τ => by simp) latinSignExt
  have hred_sum : reducedAlonTarsiNumber m = ∑ r : RedLatin, latinSignExt (expandReducedRows r.1) := by
    unfold reducedAlonTarsiNumber
    have hfilt : (∑ ψ : Fin m → Equiv.Perm (Fin m), latinSignExt (expandReducedRows ψ)) =
        ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin m → Equiv.Perm (Fin m) =>
          IsLatinRowTuple (expandReducedRows ψ)), latinSignExt (expandReducedRows ψ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      by_cases h : IsLatinRowTuple (expandReducedRows ψ) <;> simp [latinSignExt, h]
    rw [hfilt]
    exact Finset.sum_subtype
      (p := fun ψ : Fin m → Equiv.Perm (Fin m) => IsLatinRowTuple (expandReducedRows ψ))
      (F := inferInstance)
      (Finset.univ.filter (fun ψ : Fin m → Equiv.Perm (Fin m) =>
        IsLatinRowTuple (expandReducedRows ψ)))
      (fun ψ => by simp)
      (fun ψ => latinSignExt (expandReducedRows ψ))
  rw [hnorm_sum, hred_sum]
  have hsum_eq := Fintype.sum_equiv equivNorm
    (fun p : Equiv.Perm (Fin m) × RedLatin => latinSignExt (equivNorm p).1)
    (fun x : NormLatin => latinSignExt x.1)
    (fun _ => rfl)
  rw [← hsum_eq, Fintype.sum_prod_type]
  have hinv_row : ∀ (β : Equiv.Perm (Fin m)) (r : RedLatin),
      latinSignExt (equivNorm (β, r)).1 = latinSignExt (expandReducedRows r.1) :=
    fun β r => latinSignExt_comp_rows_even heven (liftPermFixingZero β) (expandReducedRows r.1)
  simp_rw [hinv_row, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Master Even-Order Isotopy Factorization (`AT(m + 1) = (m + 1)! * m! * AT_red(m + 1)`)**. -/
theorem alonTarsiNumber_eq_factorial_mul_reduced {m : ℕ} (heven : Even (m + 1)) :
    alonTarsiNumber (m + 1) =
      (((m + 1).factorial : ℕ) : ℤ) * ((m.factorial : ℕ) : ℤ) * reducedAlonTarsiNumber m := by
  rw [alonTarsiNumber_eq_factorial_mul_normalized m,
    normalizedAlonTarsiNumber_eq_factorial_mul_reduced heven, mul_assoc]

/-! ## Part 2: Exact Small-Order Constants (`n = 2, 3, 4`), Rank-4 `RBC`, and Odd-Rank Isotopy Barrier -/

theorem reducedAlonTarsiNumber_one : reducedAlonTarsiNumber 1 = 1 := by decide

theorem reducedAlonTarsiNumber_two : reducedAlonTarsiNumber 2 = 1 := by decide

theorem reducedAlonTarsiNumber_three : reducedAlonTarsiNumber 3 = 4 := by
  unfold reducedAlonTarsiNumber
  let e3 : (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ≃
      (Fin 3 → Equiv.Perm (Fin 3)) :=
    { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
      invFun := fun ψ => (ψ 0, ψ 1, ψ 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ψ => by ext i; fin_cases i <;> rfl }
  have hsum := Fintype.sum_equiv e3
    (fun t => latinSignExt (expandReducedRows (e3 t)))
    (fun ψ => latinSignExt (expandReducedRows ψ))
    (fun _ => rfl)
  rw [← hsum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  decide

/-- Exact value `AT(2) = 2`. -/
theorem alonTarsiNumber_two : alonTarsiNumber 2 = 2 := by
  rw [alonTarsiNumber_eq_factorial_mul_reduced (m := 1) ⟨1, rfl⟩, reducedAlonTarsiNumber_one]
  decide

/-- **Zappa / Stones–Wanless Odd-Order Isotopy Breakdown at `n = 3`**:
Although the unique reduced `3 × 3` Latin square has positive sign (`reducedAlonTarsiNumber 2 = 1`),
the full Alon–Tarsi constant vanishes (`alonTarsiNumber 3 = 0`), because odd-order row permutations
flip `latinColSign` and cancel the `3! * 2! = 12` isotopic copies in pairs (`6` even, `6` odd). -/
theorem odd_order_reduced_vs_full_alonTarsi_barrier_three :
    reducedAlonTarsiNumber 2 = 1 ∧ alonTarsiNumber 3 = 0 ∧
      evenLatinSquareCount 3 = oddLatinSquareCount 3 := by
  obtain ⟨h0, heo⟩ := alonTarsiNumber_eq_zero_of_odd (n := 3) (by decide) ⟨1, by ring⟩
  exact ⟨reducedAlonTarsiNumber_two, h0, heo⟩

/-- **Exact Value `AT(4) = 576 = 2^6 * 3^2`**:
All `576` Latin squares of order `4` are even (`OLS(4) = 0`). -/
theorem alonTarsiNumber_four : alonTarsiNumber 4 = 576 := by
  rw [alonTarsiNumber_eq_factorial_mul_reduced (m := 3) ⟨2, rfl⟩, reducedAlonTarsiNumber_three]
  decide

/-- **Unconditional Rank-4 Rota's Basis Conjecture for All Characteristics `∉ {2, 3}`**:
Over every field `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0` (covering characteristic `0` and every
prime characteristic `p ≥ 5`), `RotaVectorSpaceConjecture K 4` holds unconditionally. -/
theorem rotaVectorSpaceConjecture_four_of_two_ne_zero_of_three_ne_zero
    (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    RotaVectorSpaceConjecture K 4 := by
  refine rotaVectorSpaceConjecture_of_alonTarsi_cast_ne_zero K 4 ?_
  rw [alonTarsiNumber_four]
  have h576 : ((576 : ℤ) : K) = (2 : K) ^ 6 * (3 : K) ^ 2 := by norm_num
  rw [h576]
  exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 2 h3)

/-! ## Part 3: All-Characteristic Flag-Compatible Rota Theorem (Every Dimension `n`, Every Field `K`) -/

/-- An `n × n` matrix `M` is upper triangular if `M r c = 0` whenever `c < r`. -/
def IsUpperTriangular {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ r c : Fin n, c < r → M r c = 0

/-- **All-Characteristic Flag-Compatible Rota's Basis Theorem**:
Over every commutative ring `R` and every dimension `n : ℕ` (including characteristic `2`,
characteristic `3`, and odd dimensions `n` where `AT(n) = 0`), if `A_0, ..., A_{n-1}` are
upper-triangular matrices whose diagonal entries are units (bases adapted to a common complete
flag), then **every** `n × n` Latin square `π` is simultaneously a valid Rota transversal
(`IsRotaTransversal A π`). -/
theorem isRotaTransversal_of_upperTriangular_and_latin {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Matrix (Fin n) (Fin n) R)
    (hupper : ∀ i : Fin n, IsUpperTriangular (A i))
    (hdiag : ∀ i k : Fin n, IsUnit (A i k k))
    {π : Fin n → Equiv.Perm (Fin n)} (hπ : IsLatinRowTuple π) :
    IsRotaTransversal A π := by
  intro j
  set σ := colPermOfLatin hπ j
  let U : Matrix (Fin n) (Fin n) R := (transversalMatrix A π j).submatrix σ.symm id
  have hU_tri : U.BlockTriangular id := by
    intro r c hcr
    change A (σ.symm r) (π (σ.symm r) j) c = 0
    have hrow_eq : π (σ.symm r) j = r := by
      change σ (σ.symm r) = r
      exact σ.apply_symm_apply r
    rw [hrow_eq]
    exact hupper (σ.symm r) r c hcr
  have hU_det : U.det = ∏ k : Fin n, A (σ.symm k) k k := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_congr rfl fun k _ => ?_
    change A (σ.symm k) (π (σ.symm k) j) k = A (σ.symm k) k k
    have hrow_eq : π (σ.symm k) j = k := σ.apply_symm_apply k
    rw [hrow_eq]
  have hrel : transversalMatrix A π j = U.submatrix σ id := by
    ext i k
    change A i (π i j) k = A (σ.symm (σ i)) (π (σ.symm (σ i)) j) k
    rw [σ.symm_apply_apply]
  rw [hrel, Matrix.det_permute, hU_det]
  have hsign_unit : IsUnit ((Equiv.Perm.sign σ : ℤ) : R) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · simp [h1]
    · simp [hm1]
  refine hsign_unit.mul ?_
  have hprod_unit : ∀ S : Finset (Fin n), IsUnit (∏ k ∈ S, A (σ.symm k) k k) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S' hk_not ih =>
        rw [Finset.prod_insert hk_not]
        exact (hdiag (σ.symm k) k).mul ih
  exact hprod_unit Finset.univ

end TruthMines.RotaBasisConjecture
