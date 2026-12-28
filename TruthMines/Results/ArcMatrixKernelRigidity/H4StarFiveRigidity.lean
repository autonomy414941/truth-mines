module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.ArcMatrixKernelRigidity.ArcAndNrc
public import TruthMines.Results.ArcMatrixKernelRigidity.ChowdhuryMatrix
public import TruthMines.Results.FanSystemConicRigidity.FanKernelRigidity

/-!
# Exact Characteristic-3 Kernel Rigidity of Chowdhury's Matrix `M_v^{↑1}` at `k = 5, m = 8` (`H4*(5)`)

This module proves the complete characterization of left-kernel rigidity of Chowdhury's matrix
`M_v^{↑1}` for `8`-arcs `v : Fin 8 → Fin 5 → K` in `PG(4, K)`:

1. **All-characteristic rigidity (`char ≠ 2`)** (`h4star5_rigidity_any_char_ne_two`):
   if `(2 : K) ≠ 0` and an `8`-arc `v` in `PG(4, K)` has a nonzero left-kernel vector
   `y ∈ InChowdhuryLeftKernel v 1`, then `v` lies on a degree-4 normal rational curve
   (`LiesOnNRC v`).
   Proof: pick 3 distinct points in the support of `y`, apply `chowdhury_double_projection_to_fan_and_chowdhury`
   to all three pairs to obtain three conic double-projections via `FanSystemConicRigidity`, then
   glue twice at `k = 4, m = 7` and once at `k = 5, m = 8` via `nrc_gluing_of_two_projections`.
2. **Full row rank outside characteristics 2 and 3** (`h4star5_full_row_rank_char_ne_two_three`):
   if `(2 : K) ≠ 0` and `(3 : K) ≠ 0`, then `M_v^{↑1}` has trivial left kernel (`y C = 0` for all
   4-subsets `C`) on every `8`-arc in `PG(4, K)`.
3. **Exact characteristic-3 characterization** (`h4star5_char_three_iff`):
   over any field `K` with `[CharP K 3]`, an `8`-arc `v` in `PG(4, K)` has a nonzero left-kernel
   vector in `M_v^{↑1}` if and only if `v` lies on a normal rational curve (`LiesOnNRC v`).
-/

@[expose] public section

namespace TruthMines.ArcMatrixKernelRigidity

open Finset Matrix
open TruthMines.FanSystemConicRigidity

section FanD21Bridge

variable {K : Type*} [Field K]

/-- On `Fin 6 → Fin 3 → K`, `detRow w u {i, j}` (`i ≠ j`) equals `det3 (w u) (w (min i j)) (w (max i j))`. -/
theorem detRow_pair_eq_det3 (w : Fin 6 → Fin 3 → K) (u : Fin 6) {i j : Fin 6} (hij : i ≠ j) :
    detRow w u ({i, j} : Finset (Fin 6)) = det3 (w u) (w (min i j)) (w (max i j)) := by
  have hC : ({i, j} : Finset (Fin 6)).card = 2 := Finset.card_pair hij
  simp only [detRow, dif_pos hC]
  have hlt : min i j < max i j := by
    rcases lt_or_gt_of_ne hij with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, h]
    · simp [min_eq_right h.le, max_eq_left h.le, h]
  let f : Fin 2 → Fin 6 := ![min i j, max i j]
  have hf_mono : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (lt_irrefl _ hab).elim
    · exact hlt
    · exact (not_lt_of_ge (by decide : (0 : Fin 2) ≤ 1) hab).elim
    · exact (lt_irrefl _ hab).elim
  have hemb : (({i, j} : Finset (Fin 6)).orderEmbOfFin hC : Fin 2 → Fin 6) = f := by
    apply strictMono_eq_of_range_eq (({i, j} : Finset (Fin 6)).orderEmbOfFin hC).strictMono hf_mono
    intro x
    constructor
    · rintro ⟨t, rfl⟩
      set x := (({i, j} : Finset (Fin 6)).orderEmbOfFin hC) t
      have hmem : x ∈ ({i, j} : Finset (Fin 6)) :=
        Finset.orderEmbOfFin_mem ({i, j} : Finset (Fin 6)) hC t
      rcases Finset.mem_insert.mp hmem with hxi | hmem'
      · rw [hxi]
        rcases le_total i j with hle | hle
        · exact ⟨0, by simp [f, min_eq_left hle]⟩
        · exact ⟨1, by simp [f, max_eq_left hle]⟩
      · rw [Finset.mem_singleton] at hmem'
        rw [hmem']
        rcases le_total i j with hle | hle
        · exact ⟨1, by simp [f, max_eq_right hle]⟩
        · exact ⟨0, by simp [f, min_eq_right hle]⟩
    · rintro ⟨t, rfl⟩
      have hmem : f t ∈ ({i, j} : Finset (Fin 6)) := by
        fin_cases t
        · simp only [f, Matrix.cons_val_zero]
          rcases le_total i j with hle | hle
          · simp [min_eq_left hle]
          · simp [min_eq_right hle]
        · simp only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rcases le_total i j with hle | hle
          · simp [max_eq_right hle]
          · simp [max_eq_left hle]
      have hrange : f t ∈ Set.range (({i, j} : Finset (Fin 6)).orderEmbOfFin hC) := by
        rw [Finset.range_orderEmbOfFin]; exact hmem
      exact hrange
  have hmat :
      Matrix.of (Fin.cons (w u) (fun t : Fin 2 => w (({i, j} : Finset (Fin 6)).orderEmbOfFin hC t))) =
      Matrix.of ![w u, w (min i j), w (max i j)] := by
    ext r c
    rw [hemb]
    fin_cases r <;> rfl
  rw [hmat, ← det3_eq_matrix_det]

/-- Evaluating a sum over `Fin 2 → Bool` explicitly into its 4 terms. -/
private theorem sum_fin2_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ σ : Fin 2 → Bool, g σ =
      g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun σ => (σ 0, σ 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun σ => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e g]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  abel

/-- Any `y ∈ InFanKernelD w 1` on `w : Fin 6 → Fin 3 → K` satisfies `InFanKernelD21Ordered w (fun i j => y {i, j})`. -/
theorem inFanKernelD_to_ordered {w : Fin 6 → Fin 3 → K} {y : Finset (Fin 6) → K}
    (hy : InFanKernelD w 1 y) :
    InFanKernelD21Ordered w (fun i j => y {i, j}) := by
  intro u a b c d hau hbu hcu hdu hab hac had hbc hbd hcd
  let p : Fin 2 → Fin 6 × Fin 6 := ![(a, b), (c, d)]
  have hp : IsMatchingIn (Finset.univ \ ({u} : Finset (Fin 6))) p := by
    constructor
    · intro t
      fin_cases t
      · simp [p, hau, hbu, hab]
      · simp [p, hcu, hdu, hcd]
    · intro t₁ t₂ ht
      fin_cases t₁ <;> fin_cases t₂
      · exact (ht rfl).elim
      · simp [p, hac, had, hbc, hbd]
      · simp [p, hac.symm, hbc.symm, had.symm, hbd.symm]
      · exact (ht rfl).elim
  have hsum := hy {u} p (Finset.card_singleton u) hp
  rw [sum_fin2_bool] at hsum
  have htr00 : matchingTransversal p ![false, false] = ({a, c} : Finset (Fin 6)) := by
    ext x
    simp only [matchingTransversal, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
      p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true,
      ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm),
      fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
  have htr01 : matchingTransversal p ![false, true] = ({a, d} : Finset (Fin 6)) := by
    ext x
    simp only [matchingTransversal, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
      p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true,
      ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm),
      fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
  have htr10 : matchingTransversal p ![true, false] = ({b, c} : Finset (Fin 6)) := by
    ext x
    simp only [matchingTransversal, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
      p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true,
      ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm),
      fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
  have htr11 : matchingTransversal p ![true, true] = ({b, d} : Finset (Fin 6)) := by
    ext x
    simp only [matchingTransversal, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
      p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true,
      ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm),
      fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
  have hs00 : matchingSign (K := K) ![false, false] = 1 := by
    have : (Finset.univ.filter (fun t : Fin 2 => (![false, false] : Fin 2 → Bool) t = true)).card = 0 := by decide
    simp [matchingSign, this]
  have hs01 : matchingSign (K := K) ![false, true] = -1 := by
    have : (Finset.univ.filter (fun t : Fin 2 => (![false, true] : Fin 2 → Bool) t = true)).card = 1 := by decide
    simp [matchingSign, this]
  have hs10 : matchingSign (K := K) ![true, false] = -1 := by
    have : (Finset.univ.filter (fun t : Fin 2 => (![true, false] : Fin 2 → Bool) t = true)).card = 1 := by decide
    simp [matchingSign, this]
  have hs11 : matchingSign (K := K) ![true, true] = 1 := by
    have : (Finset.univ.filter (fun t : Fin 2 => (![true, true] : Fin 2 → Bool) t = true)).card = 2 := by decide
    simp [matchingSign, this]
  have hpair_min_max : ∀ x z : Fin 6, ({min x z, max x z} : Finset (Fin 6)) = {x, z} := by
    intro x z
    rcases le_total x z with hle | hle
    · simp [min_eq_left hle, max_eq_right hle]
    · simp [min_eq_right hle, max_eq_left hle, Finset.pair_comm]
  simp only [htr00, htr01, htr10, htr11, hs00, hs01, hs10, hs11, Finset.prod_singleton] at hsum
  rw [detRow_pair_eq_det3 w u hac, detRow_pair_eq_det3 w u had,
    detRow_pair_eq_det3 w u hbc, detRow_pair_eq_det3 w u hbd] at hsum
  simp only [fanTermOrdered, hpair_min_max]
  linear_combination hsum

/-- A nonzero vector in `InFanKernelD w 1` on a 6-arc `w : Fin 6 → Fin 3 → K` (`(2 : K) ≠ 0`)
forces `LiesOnNRC w`. -/
theorem inFanKernelD_nonzero_implies_liesOnNRC (h2 : (2 : K) ≠ 0)
    {w : Fin 6 → Fin 3 → K} (hw : IsArc w)
    {y : Finset (Fin 6) → K} (hy : InFanKernelD w 1 y)
    {A₀ : Finset (Fin 6)} (hA₀ : A₀.card = 2) (hyA₀ : y A₀ ≠ 0) :
    LiesOnNRC w := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA₀
  have hlt : min a b < max a b := by
    rcases lt_or_gt_of_ne hab with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, h]
    · simp [min_eq_right h.le, max_eq_left h.le, h]
  have hpair : ({min a b, max a b} : Finset (Fin 6)) = {a, b} := by
    rcases le_total a b with hle | hle
    · simp [min_eq_left hle, max_eq_right hle]
    · simp [min_eq_right hle, max_eq_left hle, Finset.pair_comm]
  have hex_ord : ∃ yOrd : Fin 6 → Fin 6 → K,
      InFanKernelD21Ordered w yOrd ∧ ∃ i j : Fin 6, i < j ∧ yOrd i j ≠ 0 :=
    ⟨fun i j => y {i, j}, inFanKernelD_to_ordered hy, min a b, max a b, hlt,
      by dsimp only; rw [hpair]; exact hyA₀⟩
  obtain ⟨x, hx, i₀, j₀, hne⟩ := (exists_nonzero_inFanKernelD21_iff_ordered w).mpr hex_ord
  have hconic := fanKernelD21_nonzero_implies_liesOnConic h2 (isArc_iff_isArc6.mp hw) hx ⟨i₀, j₀, hne⟩
  exact (liesOnConic_iff_liesOnNRC hw).mp hconic

end FanD21Bridge

section RigidityAndFullRowRank

variable {K : Type*} [Field K]

/-- Helper: given `C₀ : Finset (Fin 8)` of card `4` with `y C₀ ≠ 0` and `InChowdhuryLeftKernel v 1 y`,
for any distinct `a, b ∈ C₀`, writing `b = a.succAbove b'`, the double projection
`projectFrom (projectFrom v a) b'` lies on a conic (`LiesOnNRC`). -/
private theorem doubleProj_liesOnNRC_of_mem (h2 : (2 : K) ≠ 0)
    {v : Fin 8 → Fin 5 → K} (hv : IsArc v)
    {y : Finset (Fin 8) → K} (hy : InChowdhuryLeftKernel v 1 y)
    {C₀ : Finset (Fin 8)} (hC₀ : C₀.card = 4) (hyC₀ : y C₀ ≠ 0)
    {a : Fin 8} (ha : a ∈ C₀) {b' : Fin 7} (hb : a.succAbove b' ∈ C₀) :
    LiesOnNRC (projectFrom (projectFrom v a) b') := by
  let b : Fin 8 := a.succAbove b'
  have hab : a ≠ b := (Fin.succAbove_ne a b').symm
  obtain ⟨y₂, _, hfan_fn, hnz⟩ :=
    chowdhury_double_projection_to_fan_and_chowdhury (m := 6) (r := 1) (e := 1) (by omega) hv a b' hy
  have hfan : InFanKernelD (projectFrom (projectFrom v a) b') 1 y₂ := hfan_fn h2 rfl
  let emb : Fin 6 ↪o Fin 8 := b'.succAboveOrderEmb.trans a.succAboveOrderEmb
  let rem : Finset (Fin 8) := (C₀.erase a).erase b
  have hrem_sub : ∀ x ∈ rem, x ∈ Set.range emb := by
    intro x hx
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    obtain ⟨x₁, rfl⟩ := Fin.exists_succAbove_eq hxa
    have hx₁b' : x₁ ≠ b' := fun h => hxb (congrArg a.succAbove h)
    obtain ⟨x₂, rfl⟩ := Fin.exists_succAbove_eq hx₁b'
    exact ⟨x₂, rfl⟩
  let A₀ : Finset (Fin 6) := rem.preimage emb emb.injective.injOn
  have hA₀_map : A₀.map emb.toEmbedding = rem := by
    ext x
    simp only [A₀, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact Finset.mem_preimage.mp hj
    · intro hx
      obtain ⟨j, rfl⟩ := hrem_sub x hx
      exact ⟨j, Finset.mem_preimage.mpr hx, rfl⟩
  have hA₀_card : A₀.card = 2 := by
    have hrem_card : rem.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hC₀]
    rw [← Finset.card_map emb.toEmbedding, hA₀_map, hrem_card]
  have hC₀_eq : insert a (insert b (A₀.map emb.toEmbedding)) = C₀ := by
    rw [hA₀_map]
    simp only [rem]
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Finset.insert_erase ha]
  have hy₂_ne : y₂ A₀ ≠ 0 := by
    rw [hnz A₀, hC₀_eq]
    exact hyC₀
  have hv₁ : IsArc (projectFrom v a) := isArc_projectFrom (by omega) hv a
  have hv₂ : IsArc (projectFrom (projectFrom v a) b') := isArc_projectFrom (by omega) hv₁ b'
  exact inFanKernelD_nonzero_implies_liesOnNRC h2 hv₂ hfan hA₀_card hy₂_ne

/-- **H4*(5) All-Characteristic Rigidity (`char ≠ 2`)**:
Over any field `K` with `(2 : K) ≠ 0`, if an `8`-arc `v : Fin 8 → Fin 5 → K` in `PG(4, K)` has a
nonzero left-kernel vector in Chowdhury's matrix `M_v^{↑1}`, then `v` lies on a degree-4 normal
rational curve (`LiesOnNRC v`). -/
theorem h4star5_rigidity_any_char_ne_two (h2 : (2 : K) ≠ 0)
    {v : Fin 8 → Fin 5 → K} (hv : IsArc v)
    {y : Finset (Fin 8) → K} (hy : InChowdhuryLeftKernel v 1 y)
    (hsupp : ∃ C₀ : Finset (Fin 8), C₀.card = 4 ∧ y C₀ ≠ 0) :
    LiesOnNRC v := by
  obtain ⟨C₀, hC₀, hyC₀⟩ := hsupp
  -- Pick three distinct points `x₀, x₁, x₂ ∈ C₀`.
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < C₀.card)
  have h1_pos : 0 < (C₀.erase x₀).card := by rw [Finset.card_erase_of_mem hx₀, hC₀]; omega
  obtain ⟨x₁, hx₁'⟩ := Finset.card_pos.mp h1_pos
  obtain ⟨hx₁₀, hx₁⟩ := Finset.mem_erase.mp hx₁'
  have h2_pos : 0 < ((C₀.erase x₀).erase x₁).card := by
    rw [Finset.card_erase_of_mem hx₁', Finset.card_erase_of_mem hx₀, hC₀]; omega
  obtain ⟨x₂, hx₂'⟩ := Finset.card_pos.mp h2_pos
  obtain ⟨hx₂₁, hx₂''⟩ := Finset.mem_erase.mp hx₂'
  obtain ⟨hx₂₀, hx₂⟩ := Finset.mem_erase.mp hx₂''
  -- Step 1: `projectFrom v x₀` lies on a twisted cubic in `PG(3, K)` via two double-projections.
  obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq hx₁₀
  obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq hx₂₀
  have hp12 : p₁ ≠ p₂ := fun h => hx₂₁ (by rw [← hp₂, ← hp₁, h])
  have hconic_01 : LiesOnNRC (projectFrom (projectFrom v x₀) p₁) :=
    doubleProj_liesOnNRC_of_mem h2 hv hy hC₀ hyC₀ hx₀ (hp₁.symm ▸ hx₁)
  have hconic_02 : LiesOnNRC (projectFrom (projectFrom v x₀) p₂) :=
    doubleProj_liesOnNRC_of_mem h2 hv hy hC₀ hyC₀ hx₀ (hp₂.symm ▸ hx₂)
  have hv0_arc : IsArc (projectFrom v x₀) := isArc_projectFrom (by omega) hv x₀
  have hproj0 : LiesOnNRC (projectFrom v x₀) :=
    nrc_gluing_of_two_projections (k := 3) (m := 6) (by omega) (by omega) hv0_arc hp12 hconic_01 hconic_02
  -- Step 2: `projectFrom v x₁` lies on a twisted cubic in `PG(3, K)` via two double-projections.
  obtain ⟨q₀, hq₀⟩ := Fin.exists_succAbove_eq hx₁₀.symm
  obtain ⟨q₂, hq₂⟩ := Fin.exists_succAbove_eq hx₂₁
  have hq02 : q₀ ≠ q₂ := fun h => hx₂₀ (by rw [← hq₂, ← hq₀, h])
  have hconic_10 : LiesOnNRC (projectFrom (projectFrom v x₁) q₀) :=
    doubleProj_liesOnNRC_of_mem h2 hv hy hC₀ hyC₀ hx₁ (hq₀.symm ▸ hx₀)
  have hconic_12 : LiesOnNRC (projectFrom (projectFrom v x₁) q₂) :=
    doubleProj_liesOnNRC_of_mem h2 hv hy hC₀ hyC₀ hx₁ (hq₂.symm ▸ hx₂)
  have hv1_arc : IsArc (projectFrom v x₁) := isArc_projectFrom (by omega) hv x₁
  have hproj1 : LiesOnNRC (projectFrom v x₁) :=
    nrc_gluing_of_two_projections (k := 3) (m := 6) (by omega) (by omega) hv1_arc hq02 hconic_10 hconic_12
  -- Step 3: Glue `projectFrom v x₀` and `projectFrom v x₁` at `k = 5, m = 8`!
  exact nrc_gluing_of_two_projections (k := 4) (m := 7) (by omega) (by omega) hv hx₁₀.symm hproj0 hproj1

/-- **H4*(5) Full Row Rank outside characteristics 2 and 3**:
Over any field `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0`, Chowdhury's matrix `M_v^{↑1}` has
trivial left kernel on every `8`-arc `v : Fin 8 → Fin 5 → K`. -/
theorem h4star5_full_row_rank_char_ne_two_three (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {v : Fin 8 → Fin 5 → K} (hv : IsArc v)
    {y : Finset (Fin 8) → K} (hy : InChowdhuryLeftKernel v 1 y) :
    ∀ C : Finset (Fin 8), C.card = 4 → y C = 0 := by
  intro C₀ hC₀
  by_contra hyC₀
  -- Pick two distinct points `a ≠ b ∈ C₀` and double-project to `w : Fin 6 → Fin 3 → K`.
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < C₀.card)
  have hb_pos : 0 < (C₀.erase a).card := by rw [Finset.card_erase_of_mem ha, hC₀]; omega
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp hb_pos
  obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb'
  obtain ⟨b', hb'eq⟩ := Fin.exists_succAbove_eq hba
  obtain ⟨y₂, hy₂_chow, hfan_fn, hnz⟩ :=
    chowdhury_double_projection_to_fan_and_chowdhury (m := 6) (r := 1) (e := 1) (by omega) hv a b' hy
  have hy₂_fan : InFanKernelD (projectFrom (projectFrom v a) b') 1 y₂ := hfan_fn h2 rfl
  let w : Fin 6 → Fin 3 → K := projectFrom (projectFrom v a) b'
  have hw_arc : IsArc w := isArc_projectFrom (by omega) (isArc_projectFrom (by omega) hv a) b'
  -- Reconstruct `A₀ : Finset (Fin 6)` of card `2` with `y₂ A₀ ≠ 0`.
  let emb : Fin 6 ↪o Fin 8 := b'.succAboveOrderEmb.trans a.succAboveOrderEmb
  let rem : Finset (Fin 8) := (C₀.erase a).erase b
  have hrem_sub : ∀ x ∈ rem, x ∈ Set.range emb := by
    intro x hx
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    obtain ⟨x₁, rfl⟩ := Fin.exists_succAbove_eq hxa
    have hx₁b' : x₁ ≠ b' := fun h => hxb (by rw [← hb'eq, h])
    obtain ⟨x₂, rfl⟩ := Fin.exists_succAbove_eq hx₁b'
    exact ⟨x₂, rfl⟩
  let A₀ : Finset (Fin 6) := rem.preimage emb emb.injective.injOn
  have hA₀_map : A₀.map emb.toEmbedding = rem := by
    ext x
    simp only [A₀, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact Finset.mem_preimage.mp hj
    · intro hx; obtain ⟨j, rfl⟩ := hrem_sub x hx; exact ⟨j, Finset.mem_preimage.mpr hx, rfl⟩
  have hA₀_card : A₀.card = 2 := by
    have hrem_card : rem.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hb⟩),
        Finset.card_erase_of_mem ha, hC₀]
    rw [← Finset.card_map emb.toEmbedding, hA₀_map, hrem_card]
  have hC₀_eq : insert a (insert (a.succAbove b') (A₀.map emb.toEmbedding)) = C₀ := by
    rw [hA₀_map, hb'eq]
    simp only [rem]
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hba, hb⟩), Finset.insert_erase ha]
  have hy₂_ne : y₂ A₀ ≠ 0 := by rw [hnz A₀, hC₀_eq]; exact hyC₀
  -- Choose `u ∈ Fin 6 \ A₀`.
  have hu_pos : 0 < (Finset.univ \ A₀).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A₀), Finset.card_univ, Fintype.card_fin, hA₀_card]
    omega
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hu_pos
  have huA₀ : u ∉ A₀ := (Finset.mem_sdiff.mp hu_mem).2
  -- Define symmetric `f i j = y₂ {i, j} * detRow w u {i, j}` on `Fin 6 \ {u}`:
  -- `hy₂_fan` gives `f i j = b_vec i + b_vec j`, and `hy₂_chow` gives `3 * b_vec i + T = 0`.
  let f : Fin 6 → Fin 6 → K := fun i j => if i = j then 0 else y₂ {i, j} * detRow w u {i, j}
  have hf_symm : ∀ i j : Fin 6, f j i = f i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp [f, hij, Ne.symm hij, Finset.pair_comm]
  have hord := inFanKernelD_to_ordered hy₂_fan
  have hf_match : ∀ x₁ x₂ x₃ x₄ : Fin 6,
      x₁ ≠ u → x₂ ≠ u → x₃ ≠ u → x₄ ≠ u →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
      f x₁ x₃ - f x₁ x₄ - f x₂ x₃ + f x₂ x₄ = 0 := by
    intro x₁ x₂ x₃ x₄ h1u h2u h3u h4u h12 h13 h14 h23 h24 h34
    have hterm : ∀ p q : Fin 6, p ≠ q → f p q = fanTermOrdered w (fun i j => y₂ {i, j}) u p q := by
      intro p q hpq
      simp only [f, if_neg hpq, fanTermOrdered, detRow_pair_eq_det3 w u hpq]
      have hpm : ({min p q, max p q} : Finset (Fin 6)) = {p, q} := by
        rcases le_total p q with hle | hle
        · simp [min_eq_left hle, max_eq_right hle]
        · simp [min_eq_right hle, max_eq_left hle, Finset.pair_comm]
      rw [hpm]
    rw [hterm x₁ x₃ h13, hterm x₁ x₄ h14, hterm x₂ x₃ h23, hterm x₂ x₄ h24]
    exact hord u x₁ x₂ x₃ x₄ h1u h2u h3u h4u h12 h13 h14 h23 h24 h34
  obtain ⟨bv, hbv⟩ := exists_additive_of_matching_zero h2 u f hf_symm hf_match
  let U5 : Finset (Fin 6) := Finset.univ.erase u
  have hU5_card : U5.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  let T : K := ∑ j ∈ U5, bv j
  have h3bv : ∀ i ∈ U5, (3 : K) * bv i + T = 0 := by
    intro i hi
    have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
    have hchow := hy₂_chow {i} {u} (Finset.card_singleton i) (Finset.card_singleton u)
      (Finset.disjoint_singleton.mpr hiu)
    have hdom : Finset.univ \ ({i} : Finset (Fin 6)) = insert u (U5.erase i) := by
      ext z
      simp only [U5, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.mem_insert, Finset.mem_erase]
      by_cases hzu : z = u
      · subst hzu; simp [hiu.symm]
      · simp [hzu]
    have hu_not : u ∉ U5.erase i := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    rw [hdom, Finset.sum_insert hu_not] at hchow
    have hu_term : y₂ (insert u {i}) * ∏ x ∈ ({u} : Finset (Fin 6)), detRow w x (insert u {i}) = 0 := by
      rw [Finset.prod_singleton, detRow_of_mem w (Finset.mem_insert_self u {i}), mul_zero]
    rw [hu_term, zero_add] at hchow
    have hrew : ∑ j ∈ U5.erase i,
        y₂ (insert j {i}) * ∏ x ∈ ({u} : Finset (Fin 6)), detRow w x (insert j {i}) =
        ∑ j ∈ U5.erase i, (bv i + bv j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [Finset.prod_singleton]
      have hpair : insert j ({i} : Finset (Fin 6)) = {i, j} := by
        rw [Finset.pair_comm]
      rw [hpair, ← hbv i j hiu hju hji.symm]
      simp [f, hji.symm]
    rw [hrew, Finset.sum_add_distrib, Finset.sum_const] at hchow
    have hcard4 : (U5.erase i).card = 4 := by
      rw [Finset.card_erase_of_mem hi, hU5_card]
    have hsum_erase : ∑ j ∈ U5.erase i, bv j = T - bv i := by
      have := Finset.add_sum_erase U5 bv hi
      linear_combination this
    rw [hcard4, nsmul_eq_mul, hsum_erase] at hchow
    push_cast at hchow
    linear_combination hchow
  -- Sum `3 * bv i + T = 0` over the 5 elements of `U5`: `8 * T = 0`, hence `T = 0`, hence `bv i = 0`.
  have h8T : (8 : K) * T = 0 := by
    have hsum5 : ∑ i ∈ U5, ((3 : K) * bv i + T) = 0 := Finset.sum_eq_zero h3bv
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hU5_card, nsmul_eq_mul] at hsum5
    push_cast at hsum5
    linear_combination hsum5
  have h8_ne : (8 : K) ≠ 0 := by
    have : (8 : K) = (2 : K) * (2 : K) * (2 : K) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hT0 : T = 0 := (mul_eq_zero.mp h8T).resolve_left h8_ne
  have hbv0 : ∀ i ∈ U5, bv i = 0 := by
    intro i hi
    have h := h3bv i hi
    rw [hT0, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left h3
  -- Evaluate at `A₀ = {p₀, q₀}` to get `y₂ A₀ = 0`, contradiction!
  obtain ⟨p₀, q₀, hpq₀, hA₀_eq⟩ := Finset.card_eq_two.mp hA₀_card
  rw [hA₀_eq] at huA₀ hy₂_ne
  have hp₀u : p₀ ≠ u := fun h => huA₀ (by subst h; exact Finset.mem_insert_self p₀ _)
  have hq₀u : q₀ ≠ u := fun h => huA₀ (by subst h; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₀))
  have hf0 : f p₀ q₀ = 0 := by
    rw [hbv p₀ q₀ hp₀u hq₀u hpq₀, hbv0 p₀ (Finset.mem_erase.mpr ⟨hp₀u, Finset.mem_univ _⟩),
      hbv0 q₀ (Finset.mem_erase.mpr ⟨hq₀u, Finset.mem_univ _⟩), add_zero]
  simp only [f, if_neg hpq₀] at hf0
  have hdet_ne : detRow w u ({p₀, q₀} : Finset (Fin 6)) ≠ 0 :=
    detRow_ne_zero_of_isArc hw_arc (Finset.card_pair hpq₀) huA₀
  exact hy₂_ne ((mul_eq_zero.mp hf0).resolve_right hdet_ne)

end RigidityAndFullRowRank

section CharacteristicThreeExactCharacterization

variable {K : Type*} [Field K]

/-- Product of `w a * w b` over all `0 ≤ a < b < k` equals `∏ r, (w r) ^ (k - 1)`. -/
private theorem prod_pairs_mul {k : ℕ} (w : Fin k → K) :
    (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (w a * w b)) = ∏ r : Fin k, (w r) ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    -- Split `a = 0` term: `∏ b ∈ Ioi 0, w 0 * w b = (w 0) ^ n * ∏ b' : Fin n, w b'.succ`.
    have h0 : ∏ b ∈ Finset.Ioi (0 : Fin (n + 1)), (w 0 * w b) =
        (w 0) ^ n * ∏ b' : Fin n, w b'.succ := by
      have hIoi : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, Fin.succEmb,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hx)
          exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩
          exact Fin.succ_pos j
      rw [hIoi, Finset.prod_map, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rfl
    -- Split `a = a'.succ` term via `ih`.
    have hsucc : ∏ a' : Fin n, ∏ b ∈ Finset.Ioi a'.succ, (w a'.succ * w b) =
        ∏ r' : Fin n, (w r'.succ) ^ (n - 1) := by
      have hre : ∀ a' : Fin n, ∏ b ∈ Finset.Ioi a'.succ, (w a'.succ * w b) =
          ∏ b' ∈ Finset.Ioi a', (w a'.succ * w b'.succ) := by
        intro a'
        have hIoi : Finset.Ioi a'.succ = (Finset.Ioi a').map (Fin.succEmb n) := by
          ext x
          simp only [Finset.mem_Ioi, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk]
          constructor
          · intro hx
            have hne0 : x ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hx)
            obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne0
            exact ⟨j, Fin.succ_lt_succ_iff.mp hx, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            exact Fin.succ_lt_succ_iff.mpr hj
        rw [hIoi, Finset.prod_map]
        rfl
      rw [Finset.prod_congr rfl fun a' _ => hre a']
      exact ih (fun j => w j.succ)
    rw [h0, hsucc]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun r' _ => ?_
      rw [← pow_succ']

/-- Homogeneous Vandermonde determinant formula for `homMomentVec k`:
under pairwise non-proportionality (so at most one `w r` vanishes),
`det(r, c ↦ u r ^ c * w r ^ (k - 1 - c)) = ∏_{a < b} (u b * w a - u a * w b)`. -/
theorem det_homMomentVec {k : ℕ} (u w : Fin k → K)
    (hpd : ∀ a b : Fin k, a ≠ b → u a * w b - u b * w a ≠ 0) :
    (Matrix.of fun r : Fin k => homMomentVec k (u r) (w r)).det =
      ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (u b * w a - u a * w b) := by
  have hall_nonzero : ∀ (n : ℕ) (u' w' : Fin n → K), (∀ r, w' r ≠ 0) →
      (Matrix.of fun r : Fin n => homMomentVec n (u' r) (w' r)).det =
        ∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (u' b * w' a - u' a * w' b) := by
    intro n u' w' hw'
    have hmat : (Matrix.of fun r : Fin n => homMomentVec n (u' r) (w' r)) =
        Matrix.diagonal (fun r => (w' r) ^ (n - 1)) * Matrix.vandermonde (fun r => u' r * (w' r)⁻¹) := by
      ext r c
      simp only [Matrix.of_apply, homMomentVec, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.vandermonde_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hcle : (c : ℕ) ≤ n - 1 := by omega
      rw [mul_pow, inv_pow]
      have hpow : (w' r) ^ (n - 1) = (w' r) ^ (n - 1 - (c : ℕ)) * (w' r) ^ (c : ℕ) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have hwc : (w' r) ^ (c : ℕ) ≠ 0 := pow_ne_zero _ (hw' r)
      field_simp [hwc]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde, ← prod_pairs_mul w',
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hwa := hw' a
    have hwb := hw' b
    field_simp [hwa, hwb]
  by_cases hw : ∀ r : Fin k, w r ≠ 0
  · exact hall_nonzero k u w hw
  · push Not at hw
    obtain ⟨r₀, hr₀⟩ := hw
    cases k with
    | zero => exact (Fin.elim0 r₀)
    | succ n =>
      have hw_other : ∀ j : Fin n, w (r₀.succAbove j) ≠ 0 := by
        intro j h0
        have hne := hpd r₀ (r₀.succAbove j) (Fin.succAbove_ne r₀ j).symm
        rw [hr₀, h0, mul_zero, mul_zero, sub_self] at hne
        exact hne rfl
      -- Expand `det` along row `r₀`: only column `Fin.last n` is nonzero!
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
        Matrix.of fun r : Fin (n + 1) => homMomentVec (n + 1) (u r) (w r)
      change M.det = _
      rw [Matrix.det_succ_row M r₀]
      have hrow_r₀ : ∀ c : Fin (n + 1), c ≠ Fin.last n → M r₀ c = 0 := by
        intro c hc
        have hpos : 0 < n - (c : ℕ) := by
          have : (c : ℕ) ≠ n := fun h => hc (Fin.ext h)
          omega
        simp [M, homMomentVec, hr₀, zero_pow (Nat.ne_of_gt hpos)]
      rw [Finset.sum_eq_single (Fin.last n)]
      · have hlast : M r₀ (Fin.last n) = (u r₀) ^ n := by
          simp [M, homMomentVec]
        rw [hlast]
        -- Compute the minor `M.submatrix r₀.succAbove (Fin.last n).succAbove` via `hall_nonzero`.
        have hsub : M.submatrix r₀.succAbove (Fin.last n).succAbove =
            Matrix.diagonal (fun j : Fin n => w (r₀.succAbove j)) *
              Matrix.of (fun j : Fin n => homMomentVec n (u (r₀.succAbove j)) (w (r₀.succAbove j))) := by
          ext j c
          simp only [Matrix.submatrix_apply, M, Matrix.of_apply, homMomentVec, Fin.succAbove_last,
            Fin.val_castSucc, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Nat.add_sub_cancel]
          have hpow : n - (c : ℕ) = (n - 1 - (c : ℕ)) + 1 := by omega
          rw [hpow, pow_succ]
          ring
        rw [hsub, Matrix.det_mul, Matrix.det_diagonal,
          hall_nonzero n (fun j => u (r₀.succAbove j)) (fun j => w (r₀.succAbove j)) hw_other]
        -- Split the RHS product over `a < b` into pairs involving `r₀` and pairs not involving `r₀`.
        have hrhs :
            (∏ a : Fin (n + 1), ∏ b ∈ Finset.Ioi a, (u b * w a - u a * w b)) =
              ((-1 : K) ^ ((r₀ : ℕ) + n) * (u r₀) ^ n * ∏ j : Fin n, w (r₀.succAbove j)) *
                ∏ a' : Fin n, ∏ b' ∈ Finset.Ioi a',
                  (u (r₀.succAbove b') * w (r₀.succAbove a') -
                   u (r₀.succAbove a') * w (r₀.succAbove b')) := by
          -- Split outer product at `a = r₀` vs `a = r₀.succAbove a'`.
          rw [Fin.prod_univ_succAbove _ r₀]
          -- For `a = r₀`: `∏ b ∈ Ioi r₀, (u b * 0 - u r₀ * w b) = ∏_{r₀ < b} (-u r₀ * w b)`.
          have hIoi_r₀ : ∏ b ∈ Finset.Ioi r₀, (u b * w r₀ - u r₀ * w b) =
              ∏ j ∈ Finset.univ.filter (fun j : Fin n => r₀ < r₀.succAbove j),
                (-(u r₀ * w (r₀.succAbove j))) := by
            refine Finset.prod_bij (fun b hb => ?_) ?_ ?_ ?_ ?_
            · exact (Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_Ioi.mp hb))).choose
            · intro b hb
              have heq := (Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_Ioi.mp hb))).choose_spec
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]
              exact Finset.mem_Ioi.mp hb
            · intro b₁ hb₁ b₂ hb₂ heq
              have h1 := (Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_Ioi.mp hb₁))).choose_spec
              have h2 := (Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_Ioi.mp hb₂))).choose_spec
              rw [← h1, ← h2, heq]
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨r₀.succAbove j, Finset.mem_Ioi.mpr hj, ?_⟩
              have hspec := (Fin.exists_succAbove_eq (ne_of_gt hj)).choose_spec
              exact Fin.succAbove_right_injective hspec
            · intro b hb
              have heq := (Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_Ioi.mp hb))).choose_spec
              simp [hr₀, heq]
          -- For `a = r₀.succAbove a'`: separate `b = r₀` (iff `r₀.succAbove a' < r₀`) from `b = r₀.succAbove b'`.
          have hother : ∀ a' : Fin n,
              ∏ b ∈ Finset.Ioi (r₀.succAbove a'), (u b * w (r₀.succAbove a') - u (r₀.succAbove a') * w b) =
                (if r₀.succAbove a' < r₀ then u r₀ * w (r₀.succAbove a') else 1) *
                ∏ b' ∈ Finset.Ioi a',
                  (u (r₀.succAbove b') * w (r₀.succAbove a') -
                   u (r₀.succAbove a') * w (r₀.succAbove b')) := by
            intro a'
            have hIoi_other :
                (Finset.Ioi (r₀.succAbove a')).erase r₀ =
                  (Finset.Ioi a').map r₀.succAboveOrderEmb.toEmbedding := by
              ext x
              simp only [Finset.mem_erase, Finset.mem_Ioi, Finset.mem_map,
                RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
              constructor
              · rintro ⟨hxr₀, hxgt⟩
                obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxr₀
                exact ⟨j, r₀.succAboveOrderEmb.strictMono.lt_iff_lt.mp hxgt, rfl⟩
              · rintro ⟨j, hj, rfl⟩
                exact ⟨Fin.succAbove_ne r₀ j, r₀.succAboveOrderEmb.strictMono hj⟩
            by_cases hlt : r₀.succAbove a' < r₀
            · rw [if_pos hlt]
              have hr₀_mem : r₀ ∈ Finset.Ioi (r₀.succAbove a') := Finset.mem_Ioi.mpr hlt
              rw [← Finset.mul_prod_erase _ _ hr₀_mem, hIoi_other, Finset.prod_map]
              simp [hr₀]
            · rw [if_neg hlt, one_mul]
              have hr₀_not : r₀ ∉ Finset.Ioi (r₀.succAbove a') := by simpa using hlt
              have heq : Finset.Ioi (r₀.succAbove a') = (Finset.Ioi (r₀.succAbove a')).erase r₀ :=
                (Finset.erase_eq_of_notMem hr₀_not).symm
              rw [heq, hIoi_other, Finset.prod_map]
              rfl
          rw [hIoi_r₀, Finset.prod_congr rfl fun a' _ => hother a', Finset.prod_mul_distrib]
          -- Combine the `r₀ < r₀.succAbove j` and `r₀.succAbove j < r₀` products!
          let S_gt : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => r₀ < r₀.succAbove j)
          let S_lt : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => r₀.succAbove j < r₀)
          have hdisj : Disjoint S_gt S_lt := by
            rw [Finset.disjoint_left]
            intro j h1 h2
            simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact lt_asymm h1 h2
          have hunion : S_gt ∪ S_lt = Finset.univ := by
            ext j
            simp only [S_gt, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            exact lt_or_gt_of_ne (Fin.succAbove_ne r₀ j).symm
          have hcard_lt : S_lt.card = r₀.val := by
            refine (Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_).trans (Finset.card_range r₀.val)
            · intro j hj
              simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [Finset.mem_range]
              by_contra hge
              push Not at hge
              have hle : r₀ ≤ j.castSucc := Fin.le_def.mpr hge
              rw [Fin.succAbove_of_le_castSucc r₀ j hle] at hj
              exact absurd (Fin.lt_def.mp hj) (by simp; omega)
            · intro a _ b _ hab; exact Fin.ext hab
            · intro k hk
              rw [Finset.mem_range] at hk
              refine ⟨⟨k, by omega⟩, ?_, rfl⟩
              simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
              have hlt : (⟨k, by omega⟩ : Fin n).castSucc < r₀ := Fin.lt_def.mpr hk
              rw [Fin.succAbove_of_castSucc_lt r₀ _ hlt]
              exact hlt
          have hcard_gt : S_gt.card = n - r₀.val := by
            have := Finset.card_union_of_disjoint hdisj
            rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_lt] at this
            omega
          have hprod_lt : (∏ a' : Fin n, if r₀.succAbove a' < r₀ then u r₀ * w (r₀.succAbove a') else 1) =
              ∏ j ∈ S_lt, (u r₀ * w (r₀.succAbove j)) := by
            rw [← Finset.prod_filter]
          have hprod_gt : (∏ j ∈ S_gt, (-(u r₀ * w (r₀.succAbove j)))) =
              (-1 : K) ^ S_gt.card * ∏ j ∈ S_gt, (u r₀ * w (r₀.succAbove j)) := by
            have hneg : ∀ j ∈ S_gt, -(u r₀ * w (r₀.succAbove j)) = (-1 : K) * (u r₀ * w (r₀.succAbove j)) :=
              fun _ _ => by ring
            rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
          have hprod_all : (∏ j ∈ S_gt, (u r₀ * w (r₀.succAbove j))) *
              (∏ j ∈ S_lt, (u r₀ * w (r₀.succAbove j))) =
              (u r₀) ^ n * ∏ j : Fin n, w (r₀.succAbove j) := by
            rw [← Finset.prod_union hdisj, hunion, Finset.prod_mul_distrib, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin]
          have hsign_eq : (-1 : K) ^ S_gt.card = (-1 : K) ^ ((r₀ : ℕ) + n) := by
            rw [hcard_gt]
            have hadd : (r₀ : ℕ) + n = (n - (r₀ : ℕ)) + 2 * (r₀ : ℕ) := by omega
            rw [hadd, pow_add, pow_mul]
            norm_num
          rw [hprod_lt, hprod_gt, hsign_eq]
          calc ((-1 : K) ^ ((r₀ : ℕ) + n) * ∏ j ∈ S_gt, (u r₀ * w (r₀.succAbove j))) *
                ((∏ j ∈ S_lt, (u r₀ * w (r₀.succAbove j))) *
                  ∏ a' : Fin n, ∏ b' ∈ Finset.Ioi a',
                    (u (r₀.succAbove b') * w (r₀.succAbove a') -
                     u (r₀.succAbove a') * w (r₀.succAbove b')))
              = (-1 : K) ^ ((r₀ : ℕ) + n) *
                  ((∏ j ∈ S_gt, (u r₀ * w (r₀.succAbove j))) *
                    (∏ j ∈ S_lt, (u r₀ * w (r₀.succAbove j)))) *
                  ∏ a' : Fin n, ∏ b' ∈ Finset.Ioi a',
                    (u (r₀.succAbove b') * w (r₀.succAbove a') -
                     u (r₀.succAbove a') * w (r₀.succAbove b')) := by ring
            _ = ((-1 : K) ^ ((r₀ : ℕ) + n) * (u r₀) ^ n * ∏ j : Fin n, w (r₀.succAbove j)) *
                  ∏ a' : Fin n, ∏ b' ∈ Finset.Ioi a',
                    (u (r₀.succAbove b') * w (r₀.succAbove a') -
                     u (r₀.succAbove a') * w (r₀.succAbove b')) := by rw [hprod_all]; ring
        rw [hrhs]
        simp only [Fin.val_last]
        ring
      · intro c _ hc
        rw [hrow_r₀ c hc, mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ (Fin.last n))).elim

/-- Ordered homogeneous Vandermonde product `Δ_hom(C)` for a 4-subset `C ⊆ Fin 8`. -/
noncomputable def deltaHom4 (u w : Fin 8 → K) (C : Finset (Fin 8)) : K :=
  if hC : C.card = 4 then
    ∏ a : Fin 4, ∏ b ∈ Finset.Ioi a,
      (u (C.orderEmbOfFin hC b) * w (C.orderEmbOfFin hC a) -
       u (C.orderEmbOfFin hC a) * w (C.orderEmbOfFin hC b))
  else 1

theorem deltaHom4_ne_zero {u w : Fin 8 → K}
    (hpd : ∀ i j : Fin 8, i ≠ j → u i * w j - u j * w i ≠ 0) (C : Finset (Fin 8)) :
    deltaHom4 u w C ≠ 0 := by
  by_cases hC : C.card = 4
  · simp only [deltaHom4, dif_pos hC]
    refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
    have hab : a ≠ b := ne_of_lt (Finset.mem_Ioi.mp hb)
    exact hpd _ _ ((C.orderEmbOfFin hC).injective.ne hab.symm)
  · simp [deltaHom4, hC]

/-- Exact factorization of `detRow (homMomentVec 5) x C` (`|C| = 4`) as
`deltaHom4 u w C * ∏ c ∈ C, (u c * w x - u x * w c)`. -/
theorem detRow_homMomentVec5 {u w : Fin 8 → K}
    (hpd : ∀ i j : Fin 8, i ≠ j → u i * w j - u j * w i ≠ 0)
    (x : Fin 8) {C : Finset (Fin 8)} (hC : C.card = 4) :
    detRow (fun i => homMomentVec 5 (u i) (w i)) x C =
      deltaHom4 u w C * ∏ c ∈ C, (u c * w x - u x * w c) := by
  by_cases hxC : x ∈ C
  · rw [detRow_of_mem _ hxC]
    have h0 : ∏ c ∈ C, (u c * w x - u x * w c) = 0 :=
      Finset.prod_eq_zero hxC (by ring)
    rw [h0, mul_zero]
  · simp only [detRow, deltaHom4, hC, ↓reduceDIte]
    let idx : Fin 5 → Fin 8 := Fin.cons x (fun j => C.orderEmbOfFin hC j)
    have hidx : Function.Injective idx := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [idx, Fin.cons_zero, Fin.cons_succ] at hab
          exact (hxC (hab ▸ Finset.orderEmbOfFin_mem C hC j)).elim
      | succ j =>
        cases b using Fin.cases with
        | zero =>
          simp only [idx, Fin.cons_zero, Fin.cons_succ] at hab
          exact (hxC (hab.symm ▸ Finset.orderEmbOfFin_mem C hC j)).elim
        | succ j' => exact congrArg Fin.succ ((C.orderEmbOfFin hC).injective hab)
    have hmat :
        Matrix.of (Fin.cons (homMomentVec 5 (u x) (w x))
          (fun j : Fin 4 => homMomentVec 5 (u (C.orderEmbOfFin hC j)) (w (C.orderEmbOfFin hC j)))) =
        Matrix.of (fun r : Fin 5 => homMomentVec 5 (u (idx r)) (w (idx r))) := by
      ext r c; cases r using Fin.cases <;> rfl
    rw [hmat, det_homMomentVec (fun r => u (idx r)) (fun r => w (idx r))
      (fun a b hab => hpd _ _ (hidx.ne hab)), Fin.prod_univ_succ]
    -- Split `a = 0` factor and `a = a'.succ` factor!
    have h0 : ∏ b ∈ Finset.Ioi (0 : Fin 5),
        (u (idx b) * w (idx 0) - u (idx 0) * w (idx b)) =
        ∏ c ∈ C, (u c * w x - u x * w c) := by
      have hIoi : Finset.Ioi (0 : Fin 5) = Finset.univ.map (Fin.succEmb 4) := by
        ext t
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, Fin.succEmb,
          Function.Embedding.coeFn_mk]
        constructor
        · intro ht; obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt ht); exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩; exact Fin.succ_pos j
      rw [hIoi, Finset.prod_map]
      simpa [idx] using prod_orderEmbOfFin hC (fun c => u c * w x - u x * w c)
    have hsucc : ∏ a' : Fin 4, ∏ b ∈ Finset.Ioi a'.succ,
        (u (idx b) * w (idx a'.succ) - u (idx a'.succ) * w (idx b)) =
        ∏ a' : Fin 4, ∏ b' ∈ Finset.Ioi a',
          (u (C.orderEmbOfFin hC b') * w (C.orderEmbOfFin hC a') -
           u (C.orderEmbOfFin hC a') * w (C.orderEmbOfFin hC b')) := by
      refine Finset.prod_congr rfl fun a' _ => ?_
      have hIoi : Finset.Ioi a'.succ = (Finset.Ioi a').map (Fin.succEmb 4) := by
        ext t
        simp only [Finset.mem_Ioi, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk]
        constructor
        · intro ht
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) ht))
          exact ⟨j, Fin.succ_lt_succ_iff.mp ht, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hj
      rw [hIoi, Finset.prod_map]
      rfl
    rw [h0, hsucc, mul_comm]

/-- Degree-2 homogeneous elementary symmetric polynomial `e2Hom u w D` on `D : Finset (Fin 8)`:
`∑_{A ⊆ D, |A| = 2} (∏_{a ∈ A} u a) * (∏_{b ∈ D \ A} w b)`. -/
def e2Hom (u w : Fin 8 → K) (D : Finset (Fin 8)) : K :=
  ∑ A ∈ D.powersetCard 2, (∏ a ∈ A, u a) * (∏ b ∈ D \ A, w b)

/-- In characteristic 3, on any 5-subset `R ⊆ Fin 8`, `∑ i ∈ R, e2Hom u w (R.erase i) * u i = 0`. -/
private theorem sum_e2Hom_mul_u_eq_zero [CharP K 3] (u w : Fin 8 → K)
    {R : Finset (Fin 8)} (hR : R.card = 5) :
    ∑ i ∈ R, e2Hom u w (R.erase i) * u i = 0 := by
  have hrew : ∑ i ∈ R, e2Hom u w (R.erase i) * u i =
      ∑ B ∈ R.powersetCard 3,
        ((B.card : K) * ((∏ a ∈ B, u a) * (∏ b ∈ R \ B, w b))) := by
    simp only [e2Hom, Finset.sum_mul]
    have hLHS : ∑ i ∈ R, ∑ A ∈ (R.erase i).powersetCard 2,
          ((∏ a ∈ A, u a) * (∏ b ∈ (R.erase i) \ A, w b)) * u i =
        ∑ p ∈ R.sigma (fun i => (R.erase i).powersetCard 2),
          ((∏ a ∈ p.2, u a) * (∏ b ∈ (R.erase p.1) \ p.2, w b)) * u p.1 :=
      (Finset.sum_sigma R (fun i => (R.erase i).powersetCard 2)
        (fun p => ((∏ a ∈ p.2, u a) * (∏ b ∈ (R.erase p.1) \ p.2, w b)) * u p.1)).symm
    rw [hLHS]
    have hRHS : ∑ B ∈ R.powersetCard 3, (B.card : K) * ((∏ a ∈ B, u a) * (∏ b ∈ R \ B, w b)) =
        ∑ p ∈ (R.powersetCard 3).sigma (fun B => B),
          (∏ a ∈ p.1, u a) * (∏ b ∈ R \ p.1, w b) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun B _ => ?_
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hRHS]
    refine Finset.sum_bij (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, A⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
      obtain ⟨hiR, hAsub, hAcard⟩ := hp
      have hiA : i ∉ A := fun h => (Finset.notMem_erase i R) (hAsub h)
      refine ⟨⟨Finset.insert_subset hiR (hAsub.trans (Finset.erase_subset i R)), ?_⟩,
        Finset.mem_insert_self i A⟩
      rw [Finset.card_insert_of_notMem hiA, hAcard]
    · rintro ⟨i₁, A₁⟩ hp₁ ⟨i₂, A₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hins, rfl⟩ := heq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
      have hi1 : i₁ ∉ A₁ := fun h => (Finset.notMem_erase i₁ R) (hp₁.2.1 h)
      have hi2 : i₁ ∉ A₂ := fun h => (Finset.notMem_erase i₁ R) (hp₂.2.1 h)
      have hAeq : A₁ = A₂ := by
        have := congrArg (fun S => S.erase i₁) hins
        rwa [Finset.erase_insert hi1, Finset.erase_insert hi2] at this
      subst hAeq; rfl
    · rintro ⟨B, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      obtain ⟨⟨hBR, hBcard⟩, hiB⟩ := hp
      refine ⟨⟨i, B.erase i⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
        refine ⟨hBR hiB, Finset.erase_subset_erase i hBR, ?_⟩
        rw [Finset.card_erase_of_mem hiB, hBcard]
      · simp [Finset.insert_erase hiB]
    · rintro ⟨i, A⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      have hiA : i ∉ A := fun h => (Finset.notMem_erase i R) (hp.2.1 h)
      have hsdiff : (R.erase i) \ A = R \ insert i A := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [Finset.prod_insert hiA, ← hsdiff]
      ring
  rw [hrew]
  refine Finset.sum_eq_zero fun B hB => ?_
  have hBcard : B.card = 3 := (Finset.mem_powersetCard.mp hB).2
  rw [hBcard]
  have h3 : ((3 : ℕ) : K) = 0 := CharP.cast_eq_zero K 3
  rw [h3, zero_mul]

/-- In characteristic 3, on any 5-subset `R ⊆ Fin 8`, `∑ i ∈ R, e2Hom u w (R.erase i) * w i = 0`. -/
private theorem sum_e2Hom_mul_w_eq_zero [CharP K 3] (u w : Fin 8 → K)
    {R : Finset (Fin 8)} (hR : R.card = 5) :
    ∑ i ∈ R, e2Hom u w (R.erase i) * w i = 0 := by
  have hrew : ∑ i ∈ R, e2Hom u w (R.erase i) * w i =
      ∑ A ∈ R.powersetCard 2,
        (((R \ A).card : K) * ((∏ a ∈ A, u a) * (∏ b ∈ R \ A, w b))) := by
    simp only [e2Hom, Finset.sum_mul]
    have hLHS : ∑ i ∈ R, ∑ A ∈ (R.erase i).powersetCard 2,
          ((∏ a ∈ A, u a) * (∏ b ∈ (R.erase i) \ A, w b)) * w i =
        ∑ p ∈ R.sigma (fun i => (R.erase i).powersetCard 2),
          ((∏ a ∈ p.2, u a) * (∏ b ∈ (R.erase p.1) \ p.2, w b)) * w p.1 :=
      (Finset.sum_sigma R (fun i => (R.erase i).powersetCard 2)
        (fun p => ((∏ a ∈ p.2, u a) * (∏ b ∈ (R.erase p.1) \ p.2, w b)) * w p.1)).symm
    rw [hLHS]
    have hRHS : ∑ A ∈ R.powersetCard 2, ((R \ A).card : K) * ((∏ a ∈ A, u a) * (∏ b ∈ R \ A, w b)) =
        ∑ p ∈ (R.powersetCard 2).sigma (fun A => R \ A),
          (∏ a ∈ p.1, u a) * (∏ b ∈ R \ p.1, w b) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun A _ => ?_
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hRHS]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, A⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
      obtain ⟨hiR, hAsub, hAcard⟩ := hp
      have hiA : i ∉ A := fun h => (Finset.notMem_erase i R) (hAsub h)
      exact ⟨⟨hAsub.trans (Finset.erase_subset i R), hAcard⟩, hiR, hiA⟩
    · rintro ⟨i₁, A₁⟩ _ ⟨i₂, A₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq; rfl
    · rintro ⟨A, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
      obtain ⟨⟨hAR, hAcard⟩, hiR, hiA⟩ := hp
      refine ⟨⟨i, A⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨hiR, fun z hz => Finset.mem_erase.mpr ⟨fun heq => hiA (heq ▸ hz), hAR hz⟩, hAcard⟩
    · rintro ⟨i, A⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      obtain ⟨hiR, hAsub, _⟩ := hp
      have hiA : i ∉ A := fun h => (Finset.notMem_erase i R) (hAsub h)
      have hiRA : i ∈ R \ A := Finset.mem_sdiff.mpr ⟨hiR, hiA⟩
      have hsdiff : (R \ A).erase i = (R.erase i) \ A := by
        ext z; simp only [Finset.mem_erase, Finset.mem_sdiff]; tauto
      have hprod_w : (∏ b ∈ (R.erase i) \ A, w b) * w i = ∏ b ∈ R \ A, w b := by
        rw [← hsdiff, mul_comm, Finset.mul_prod_erase _ _ hiRA]
      rw [mul_assoc, hprod_w]
  rw [hrew]
  refine Finset.sum_eq_zero fun A hA => ?_
  obtain ⟨hAR, hAcard⟩ := Finset.mem_powersetCard.mp hA
  have hcard3 : (R \ A).card = 3 := by
    rw [Finset.card_sdiff_of_subset hAR, hR, hAcard]
  rw [hcard3]
  have h3 : ((3 : ℕ) : K) = 0 := CharP.cast_eq_zero K 3
  rw [h3, zero_mul]

/-- Explicit nonvanishing of `e2Hom u w` on some 4-subset `D ⊆ Fin 8` whenever `(u_i : w_i)` are
8 distinct points of `PG(1, K)` (valid in every characteristic). -/
private theorem exists_e2Hom_ne_zero {u w : Fin 8 → K}
    (hpd : ∀ i j : Fin 8, i ≠ j → u i * w j - u j * w i ≠ 0) :
    ∃ D : Finset (Fin 8), D.card = 4 ∧ e2Hom u w D ≠ 0 := by
  classical
  -- At most one index in `Fin 8` can have `w i = 0`, so at least 7 (hence ≥ 6) have `w i ≠ 0`.
  let W : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => w i ≠ 0)
  have hW_ge : 6 ≤ W.card := by
    by_contra hlt
    have hcomp : 3 ≤ (Finset.univ \ W).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ W).card)
    have hwi : w i = 0 := by simpa [W] using (Finset.mem_sdiff.mp hi).2
    have hwj : w j = 0 := by simpa [W] using (Finset.mem_sdiff.mp hj).2
    have hne := hpd i j hij
    rw [hwi, hwj, mul_zero, mul_zero, sub_self] at hne
    exact hne rfl
  obtain ⟨S6, hS6W, hS6_card⟩ := Finset.exists_subset_card_eq hW_ge
  let seq : Fin 6 → Fin 8 := fun j => S6.orderEmbOfFin hS6_card j
  have hseq_inj : Function.Injective seq := (S6.orderEmbOfFin hS6_card).injective
  have hw_seq : ∀ j : Fin 6, w (seq j) ≠ 0 := fun j =>
    (Finset.mem_filter.mp (hS6W (Finset.orderEmbOfFin_mem S6 hS6_card j))).2
  let t : Fin 6 → K := fun j => u (seq j) * (w (seq j))⁻¹
  have ht_inj : Function.Injective t := by
    intro a b hab
    by_contra hne
    have hnp := hpd (seq a) (seq b) (hseq_inj.ne hne)
    have hwa := hw_seq a
    have hwb := hw_seq b
    apply hnp
    have hmul := congrArg (fun x => x * (w (seq a) * w (seq b))) hab
    dsimp only [t] at hmul
    field_simp [hwa, hwb] at hmul
    linear_combination hmul
  -- Formula for `e2Hom u w` on any 4 distinct indices from `seq`.
  have he2_quad : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      e2Hom u w ({seq a, seq b, seq c, seq d} : Finset (Fin 8)) =
        (w (seq a) * w (seq b) * w (seq c) * w (seq d)) *
          (t a * t b + t a * t c + t a * t d + t b * t c + t b * t d + t c * t d) := by
    intro a b c d hab hac had hbc hbd hcd
    set x := seq a
    set y := seq b
    set z := seq c
    set r := seq d
    have hxy : x ≠ y := hseq_inj.ne hab
    have hxz : x ≠ z := hseq_inj.ne hac
    have hxr : x ≠ r := hseq_inj.ne had
    have hyz : y ≠ z := hseq_inj.ne hbc
    have hyr : y ≠ r := hseq_inj.ne hbd
    have hzr : z ≠ r := hseq_inj.ne hcd
    let Q : Finset (Fin 8) := {x, y, z, r}
    have hpow : Q.powersetCard 2 = ({{x, y}, {x, z}, {x, r}, {y, z}, {y, r}, {z, r}} : Finset (Finset (Fin 8))) := by
      ext A
      simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton, Q]
      constructor
      · rintro ⟨hsub, hcard⟩
        obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
        have hp := hsub (Finset.mem_insert_self p {q})
        have hq := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Finset.pair_comm y x)
        · exact (hpq rfl).elim
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inl (Finset.pair_comm z x))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm z y))))
        · exact (hpq rfl).elim
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm r x)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm r y)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.pair_comm r z)))))
        · exact (hpq rfl).elim
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨by intro s hs; simp at hs ⊢; tauto, Finset.card_pair hxy⟩
        · exact ⟨by intro s hs; simp at hs ⊢; tauto, Finset.card_pair hxz⟩
        · exact ⟨by intro s hs; simp at hs ⊢; tauto, Finset.card_pair hxr⟩
        · exact ⟨by intro s hs; simp at hs ⊢; tauto, Finset.card_pair hyz⟩
        · exact ⟨by intro s hs; simp at hs ⊢; tauto, Finset.card_pair hyr⟩
        · exact ⟨by intro s hs; simp at hs ⊢; tauto, Finset.card_pair hzr⟩
    have hnot1 : ({x, y} : Finset (Fin 8)) ∉ ({{x, z}, {x, r}, {y, z}, {y, r}, {z, r}} : Finset (Finset (Fin 8))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.ext_iff]
      refine ⟨fun h => hyz ?_, fun h => hyr ?_, fun h => hxz ?_, fun h => hxr ?_, fun h => hxz ?_⟩
      · have := (h y).mp (by simp); simp [hxy.symm] at this; exact this
      · have := (h y).mp (by simp); simp [hxy.symm] at this; exact this
      · have := (h x).mp (by simp); simp [hxy] at this; exact this
      · have := (h x).mp (by simp); simp [hxy] at this; exact this
      · have := (h x).mp (by simp); simp [hxr] at this; exact this
    have hnot2 : ({x, z} : Finset (Fin 8)) ∉ ({{x, r}, {y, z}, {y, r}, {z, r}} : Finset (Finset (Fin 8))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.ext_iff]
      refine ⟨fun h => hzr ?_, fun h => hxy ?_, fun h => hxy ?_, fun h => hxr ?_⟩
      · have := (h z).mp (by simp); simp [hxz.symm] at this; exact this
      · have := (h x).mp (by simp); simp [hxz] at this; exact this
      · have := (h x).mp (by simp); simp [hxr] at this; exact this
      · have := (h x).mp (by simp); simp [hxz] at this; exact this
    have hnot3 : ({x, r} : Finset (Fin 8)) ∉ ({{y, z}, {y, r}, {z, r}} : Finset (Finset (Fin 8))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.ext_iff]
      refine ⟨fun h => hxy ?_, fun h => hxy ?_, fun h => hxz ?_⟩
      · have := (h x).mp (by simp); simp [hxz] at this; exact this
      · have := (h x).mp (by simp); simp [hxr] at this; exact this
      · have := (h x).mp (by simp); simp [hxr] at this; exact this
    have hnot4 : ({y, z} : Finset (Fin 8)) ∉ ({{y, r}, {z, r}} : Finset (Finset (Fin 8))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.ext_iff]
      refine ⟨fun h => hzr ?_, fun h => hyr ?_⟩
      · have := (h z).mp (by simp); simp [hyz.symm] at this; exact this
      · have := (h y).mp (by simp); simp [hyz] at this; exact this
    have hnot5 : ({y, r} : Finset (Fin 8)) ∉ ({{z, r}} : Finset (Finset (Fin 8))) := by
      simp only [Finset.mem_singleton, Finset.ext_iff]
      intro h; have := (h y).mp (by simp); simp [hyr] at this; exact hyz this
    have hs1 : Q \ {x, y} = {z, r} := by
      ext s; simp only [Q, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · rintro (rfl | rfl) <;> simp [hxz.symm, hyz.symm, hxr.symm, hyr.symm]
    have hs2 : Q \ {x, z} = {y, r} := by
      ext s; simp only [Q, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · rintro (rfl | rfl) <;> simp [hxy.symm, hyz, hxr.symm, hzr.symm]
    have hs3 : Q \ {x, r} = {y, z} := by
      ext s; simp only [Q, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · rintro (rfl | rfl) <;> simp [hxy.symm, hyr, hxz.symm, hzr]
    have hs4 : Q \ {y, z} = {x, r} := by
      ext s; simp only [Q, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · rintro (rfl | rfl) <;> simp [hxy, hxz, hyr.symm, hzr.symm]
    have hs5 : Q \ {y, r} = {x, z} := by
      ext s; simp only [Q, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · rintro (rfl | rfl) <;> simp [hxy, hxr, hyz.symm, hzr]
    have hs6 : Q \ {z, r} = {x, y} := by
      ext s; simp only [Q, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · rintro (rfl | rfl) <;> simp [hxz, hxr, hyz, hyr]
    simp only [e2Hom]
    change ∑ A ∈ Q.powersetCard 2, (∏ i ∈ A, u i) * (∏ j ∈ Q \ A, w j) = _
    rw [hpow, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
      Finset.sum_insert hnot4, Finset.sum_insert hnot5, Finset.sum_singleton,
      hs1, hs2, hs3, hs4, hs5, hs6]
    simp only [Finset.prod_pair hxy, Finset.prod_pair hxz, Finset.prod_pair hxr,
      Finset.prod_pair hyz, Finset.prod_pair hyr, Finset.prod_pair hzr]
    have hwa := hw_seq a; have hwb := hw_seq b; have hwc := hw_seq c; have hwd := hw_seq d
    simp only [t, x, y, z, r]
    field_simp [hwa, hwb, hwc, hwd]
    ring
  -- Now by contradiction: if `e2Hom` vanishes on all 4-subsets, compare `{0,1,2,4}, {0,1,2,5}, {0,1,3,4}, {0,1,3,5}`!
  by_contra hall
  push Not at hall
  have hzero_quad : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      t a * t b + t a * t c + t a * t d + t b * t c + t b * t d + t c * t d = 0 := by
    intro a b c d hab hac had hbc hbd hcd
    have hcard : ({seq a, seq b, seq c, seq d} : Finset (Fin 8)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hseq_inj.ne hcd]
      · simp [hseq_inj.ne hbc, hseq_inj.ne hbd]
      · simp [hseq_inj.ne hab, hseq_inj.ne hac, hseq_inj.ne had]
    have h0 := hall _ hcard
    rw [he2_quad a b c d hab hac had hbc hbd hcd] at h0
    have hw4 : w (seq a) * w (seq b) * w (seq c) * w (seq d) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hw_seq a) (hw_seq b)) (hw_seq c)) (hw_seq d)
    exact (mul_eq_zero.mp h0).resolve_left hw4
  have q1 := hzero_quad 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := hzero_quad 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q3 := hzero_quad 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q4 := hzero_quad 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht45 : t 4 - t 5 ≠ 0 := sub_ne_zero.mpr (ht_inj.ne (by decide))
  have hsum2 : t 0 + t 1 + t 2 = 0 := by
    have hmul : (t 0 + t 1 + t 2) * (t 4 - t 5) = 0 := by linear_combination q1 - q2
    exact (mul_eq_zero.mp hmul).resolve_right ht45
  have hsum3 : t 0 + t 1 + t 3 = 0 := by
    have hmul : (t 0 + t 1 + t 3) * (t 4 - t 5) = 0 := by linear_combination q3 - q4
    exact (mul_eq_zero.mp hmul).resolve_right ht45
  have ht23 : t 2 = t 3 := by linear_combination hsum2 - hsum3
  exact (by decide : (2 : Fin 6) ≠ 3) (ht_inj ht23)

/-- Explicit characteristic-3 left-kernel vector of `M_{homMomentVec 5}^{↑1}` on any 8 distinct
points of the degree-4 rational normal curve. -/
theorem homMomentVec5_chowdhury_kernel_nonzero [CharP K 3] {u w : Fin 8 → K}
    (hpd : ∀ i j : Fin 8, i ≠ j → u i * w j - u j * w i ≠ 0) :
    ∃ y : Finset (Fin 8) → K,
      (∃ C : Finset (Fin 8), C.card = 4 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel (fun i => homMomentVec 5 (u i) (w i)) 1 y := by
  let y : Finset (Fin 8) → K := fun C => (deltaHom4 u w C)⁻¹ * e2Hom u w (Finset.univ \ C)
  refine ⟨y, ?_, ?_⟩
  · obtain ⟨D, hD, he2_ne⟩ := exists_e2Hom_ne_zero hpd
    let C : Finset (Fin 8) := Finset.univ \ D
    have hC : C.card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin, hD]
    have hcomp : Finset.univ \ C = D := by
      ext x; simp [C]
    refine ⟨C, hC, ?_⟩
    simp only [y, hcomp]
    exact mul_ne_zero (inv_ne_zero (deltaHom4_ne_zero hpd C)) he2_ne
  · intro S U hS hU hdisj
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hU
    let R : Finset (Fin 8) := Finset.univ \ S
    have hR : R.card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
    let pref : K := ∏ s ∈ S, (u s * w x - u x * w s)
    have hterm : ∀ i ∈ R,
        y (insert i S) * ∏ t ∈ ({x} : Finset (Fin 8)),
          detRow (fun j => homMomentVec 5 (u j) (w j)) t (insert i S) =
        pref * (w x * (e2Hom u w (R.erase i) * u i) - u x * (e2Hom u w (R.erase i) * w i)) := by
      intro i hi
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hC : (insert i S).card = 4 := by rw [Finset.card_insert_of_notMem hiS, hS]
      have hcomp : Finset.univ \ insert i S = R.erase i := by
        ext z; simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, not_or]
      rw [Finset.prod_singleton, detRow_homMomentVec5 hpd x hC, Finset.prod_insert hiS]
      simp only [y, hcomp, pref]
      have hd_ne : deltaHom4 u w (insert i S) ≠ 0 := deltaHom4_ne_zero hpd (insert i S)
      field_simp [hd_ne]
    change ∑ i ∈ R, y (insert i S) * ∏ t ∈ ({x} : Finset (Fin 8)),
      detRow (fun j => homMomentVec 5 (u j) (w j)) t (insert i S) = 0
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      sum_e2Hom_mul_u_eq_zero u w hR, sum_e2Hom_mul_w_eq_zero u w hR]
    ring

/-- **H4*(5) Exact Characteristic-3 Characterization**:
Over any field `K` with `[CharP K 3]`, an `8`-arc `v : Fin 8 → Fin 5 → K` in `PG(4, K)` has a
nonzero left-kernel vector in Chowdhury's matrix `M_v^{↑1}` if and only if `v` lies on a
degree-4 normal rational curve (`LiesOnNRC v`). -/
theorem h4star5_char_three_iff [CharP K 3] {v : Fin 8 → Fin 5 → K} (hv : IsArc v) :
    (∃ y : Finset (Fin 8) → K,
        (∃ C : Finset (Fin 8), C.card = 4 ∧ y C ≠ 0) ∧
        InChowdhuryLeftKernel v 1 y) ↔
      LiesOnNRC v := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h2' : ((2 : ℕ) : K) = 0 := by simpa using h
    have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp h2'
    omega
  constructor
  · rintro ⟨y, hsupp, hy⟩
    exact h4star5_rigidity_any_char_ne_two h2 hv hy hsupp
  · rintro ⟨P, s, u, w, hP, hs, hpd, heq⟩
    have hv_eq : (fun i => s i • P.mulVec (v i)) = (fun i => homMomentVec 5 (u i) (w i)) :=
      funext heq
    rw [← inChowdhuryLeftKernel_transform_iff hP hs 1, hv_eq]
    exact homMomentVec5_chowdhury_kernel_nonzero hpd

end CharacteristicThreeExactCharacterization

end TruthMines.ArcMatrixKernelRigidity
