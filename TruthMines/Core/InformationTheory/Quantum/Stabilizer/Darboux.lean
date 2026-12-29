/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.ElementaryFrameClifford
import all TruthMines.Core.InformationTheory.Quantum.Stabilizer.FrameReduction

/-!
# Exact Clifford normal forms for binary symplectic frames

The original complete Darboux-pair and maximal isotropic-frame theorems: a single actual Clifford carries each signed operator to the canonical positive Z or X wire operator.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.InformationTheory.Quantum

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open TruthMines.Core

/-- Any `m₀ ≤ u` symplectic Darboux pairs of signed `u`-qubit Pauli operators map under a single
global Clifford `C ∈ Clif(u)` to `(+ Z_a, + X_a)_{a < m₀}` on the first `m₀` qubits. -/
theorem darboux_pairs_to_clifford {m₀ u : ℕ} (hm : m₀ ≤ u)
    (sM sH : Fin m₀ → Bool) (pM pH : Fin m₀ → Fin u → Fin 4)
    (hMM : ∀ a b : Fin m₀, sympForm (pM a) (pM b) = 0)
    (hHH : ∀ a b : Fin m₀, sympForm (pH a) (pH b) = 0)
    (hMH : ∀ a b : Fin m₀, sympForm (pM a) (pH b) = if a = b then 1 else 0) :
    ∃ C : Matrix (QubitBasis u) (QubitBasis u) ℂ,
      IsCliffordUnitary u C ∧
      (∀ a : Fin m₀,
        C * ((if sM a then (-1 : ℂ) else 1) • pauliString (pM a)) * Cᴴ =
          pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3) ∧
        C * ((if sH a then (-1 : ℂ) else 1) • pauliString (pH a)) * Cᴴ =
          pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1)) := by
  suffices hstep : ∀ k : ℕ, k ≤ m₀ →
      ∃ C : Matrix (QubitBasis u) (QubitBasis u) ℂ,
        IsCliffordUnitary u C ∧
        (∀ a : Fin m₀, a.1 < k →
          C * ((if sM a then (-1 : ℂ) else 1) • pauliString (pM a)) * Cᴴ =
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3) ∧
          C * ((if sH a then (-1 : ℂ) else 1) • pauliString (pH a)) * Cᴴ =
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1)) by
    rcases hstep m₀ le_rfl with ⟨C, hC, hall⟩
    exact ⟨C, hC, fun a => hall a a.2⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, isCliffordUnitary_one u, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk_le
    rcases ih (Nat.le_of_succ_le hk_le) with ⟨C, hC, hall⟩
    have hku : k < u := Nat.lt_of_lt_of_le hk_le hm
    let ak : Fin m₀ := ⟨k, hk_le⟩
    let qk : Fin u := ⟨k, hku⟩
    rcases hC.2 (pM ak) with ⟨sM', qM, hqM⟩
    rcases hC.2 (pH ak) with ⟨sH', qH, hqH⟩
    -- Helper transforming `C * ((if s then -1 else 1) • P) * Cᴴ = pauliString r` to `C * P * Cᴴ = (if s then -1 else 1) • pauliString r`
    have hraw_lt : ∀ a : Fin m₀, a.1 < k →
        C * pauliString (pM a) * Cᴴ =
          (if sM a then (-1 : ℂ) else 1) •
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3) ∧
        C * pauliString (pH a) * Cᴴ =
          (if sH a then (-1 : ℂ) else 1) •
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1) := by
      intro a ha
      rcases hall a ha with ⟨h1, h2⟩
      rw [conj_smul_pauliString] at h1 h2
      refine ⟨?_, ?_⟩
      · have := congr_arg (fun X => (if sM a then (-1 : ℂ) else 1) • X) h1
        rw [smul_smul] at this
        have hss : (if sM a then (-1 : ℂ) else 1) * (if sM a then (-1 : ℂ) else 1) = 1 := by
          cases sM a <;> norm_num
        rwa [hss, one_smul] at this
      · have := congr_arg (fun X => (if sH a then (-1 : ℂ) else 1) • X) h2
        rw [smul_smul] at this
        have hss : (if sH a then (-1 : ℂ) else 1) * (if sH a then (-1 : ℂ) else 1) = 1 := by
          cases sH a <;> norm_num
        rwa [hss, one_smul] at this
    -- `qM` vanishes on all wires `< k`
    have hqM_lt : ∀ a : Fin u, a.1 < k → qM a = 0 := by
      intro a ha
      let am : Fin m₀ := ⟨a.1, by omega⟩
      have ham_eq : (⟨am.1, Nat.lt_of_lt_of_le am.2 hm⟩ : Fin u) = a := Fin.ext rfl
      have hX0 : pauliXVec qM a = 0 := by
        rw [← sympForm_singleSitePauli_three_left, ← ham_eq,
          clifford_conj_sympForm hC.1 (hraw_lt am ha).1 hqM, hMM am ak]
      have hZ0 : pauliZVec qM a = 0 := by
        rw [← sympForm_singleSitePauli_one_left, ← ham_eq,
          clifford_conj_sympForm hC.1 (hraw_lt am ha).2 hqM, sympForm_comm_zmod2, hMH ak am]
        have hne : ak ≠ am := by intro hc; have := congr_arg Fin.val hc; dsimp [ak, am] at this; omega
        simp [hne]
      simp only [pauliXVec, pauliZVec] at hX0 hZ0
      have hp : pauliSympPair (qM a) = (0, 0) := Prod.ext hX0 hZ0
      rw [← sympPairToPauli_left_inv (qM a), hp]
      rfl
    -- Since `sympForm qM qH = 1`, `qM i₀ ≠ 0` for some `i₀ ≥ k`
    have hsym_MH : sympForm qM qH = 1 := by
      rw [clifford_conj_sympForm hC.1 hqM hqH, hMH ak ak]
      simp
    have hi₀_ex : ∃ i₀ : Fin u, k ≤ i₀.1 ∧ qM i₀ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hqM0 : ∀ i : Fin u, qM i = 0 := fun i =>
        if hi : i.1 < k then hqM_lt i hi else hall0 i (by omega)
      have h0 : sympForm qM qH = 0 := by
        unfold sympForm
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hqM0 i, pauliSympPair, sympForm1]
      rw [hsym_MH] at h0
      exact absurd h0 (by decide)
    -- Step 1: align `(xor (sM ak) sM', qM)` to `+ Z_k`
    rcases align_single_z_above_k hku (xor (sM ak) sM') qM
      (fun a ha => by simp [pauliXVec, hqM_lt a ha, pauliSympPair]) hi₀_ex with
      ⟨U₁, hU₁, hU₁_fixZ, hU₁_fixX_imp, hU₁_target⟩
    have hU₁_fixX := hU₁_fixX_imp hqM_lt
    -- Now examine `U₁ * ((if xor (sH ak) sH' then -1 else 1) • pauliString qH) * U₁ᴴ`
    rcases hU₁.2 qH with ⟨sH'', qH', hqH'⟩
    have hC₁ : IsCliffordUnitary u (U₁ * C) := isCliffordUnitary_mul hU₁ hC
    have hC₁_M_ak : (U₁ * C) * pauliString (pM ak) * (U₁ * C)ᴴ =
        (if sM ak then (-1 : ℂ) else 1) • pauliString (singleSitePauli u qk 3) := by
      have h1 : (U₁ * C) * ((if sM ak then (-1 : ℂ) else 1) • pauliString (pM ak)) * (U₁ * C)ᴴ =
          pauliString (singleSitePauli u qk 3) := by
        calc (U₁ * C) * ((if sM ak then (-1 : ℂ) else 1) • pauliString (pM ak)) * (U₁ * C)ᴴ
            = U₁ * (C * ((if sM ak then (-1 : ℂ) else 1) • pauliString (pM ak)) * Cᴴ) * U₁ᴴ := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = U₁ * ((if xor (sM ak) sM' then (-1 : ℂ) else 1) • pauliString qM) * U₁ᴴ := by
                rw [conj_smul_pauliString, hqM, smul_smul]
                congr 2
                cases sM ak <;> cases sM' <;> norm_num
          _ = pauliString (singleSitePauli u qk 3) := hU₁_target
      rw [conj_smul_pauliString] at h1
      have := congr_arg (fun X => (if sM ak then (-1 : ℂ) else 1) • X) h1
      rw [smul_smul] at this
      have hss : (if sM ak then (-1 : ℂ) else 1) * (if sM ak then (-1 : ℂ) else 1) = 1 := by
        cases sM ak <;> norm_num
      rwa [hss, one_smul] at this
    have hC₁_H_ak : (U₁ * C) * pauliString (pH ak) * (U₁ * C)ᴴ =
        (if xor sH' sH'' then (-1 : ℂ) else 1) • pauliString qH' := by
      calc (U₁ * C) * pauliString (pH ak) * (U₁ * C)ᴴ
          = U₁ * (C * pauliString (pH ak) * Cᴴ) * U₁ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (if xor sH' sH'' then (-1 : ℂ) else 1) • pauliString qH' := by
              rw [hqH, conj_smul_pauliString, hqH', smul_smul]
              congr 1; cases sH' <;> cases sH'' <;> norm_num
    have hC₁_lt : ∀ a : Fin m₀, a.1 < k →
        (U₁ * C) * pauliString (pM a) * (U₁ * C)ᴴ =
          (if sM a then (-1 : ℂ) else 1) •
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3) ∧
        (U₁ * C) * pauliString (pH a) * (U₁ * C)ᴴ =
          (if sH a then (-1 : ℂ) else 1) •
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1) := by
      intro a ha
      have hau : (⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ : Fin u).1 < k := ha
      refine ⟨?_, ?_⟩
      · calc (U₁ * C) * pauliString (pM a) * (U₁ * C)ᴴ
            = U₁ * (C * pauliString (pM a) * Cᴴ) * U₁ᴴ := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [(hraw_lt a ha).1, conj_smul_pauliString, hU₁_fixZ _ hau]
      · calc (U₁ * C) * pauliString (pH a) * (U₁ * C)ᴴ
            = U₁ * (C * pauliString (pH a) * Cᴴ) * U₁ᴴ := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [(hraw_lt a ha).2, conj_smul_pauliString, hU₁_fixX _ hau]
    have hqH'_lt : ∀ a : Fin u, a.1 < k → qH' a = 0 := by
      intro a ha
      let am : Fin m₀ := ⟨a.1, by omega⟩
      have ham_eq : (⟨am.1, Nat.lt_of_lt_of_le am.2 hm⟩ : Fin u) = a := Fin.ext rfl
      have hX0 : pauliXVec qH' a = 0 := by
        rw [← sympForm_singleSitePauli_three_left, ← ham_eq,
          clifford_conj_sympForm hC₁.1 (hC₁_lt am ha).1 hC₁_H_ak, hMH am ak]
        have hne : am ≠ ak := by intro hc; have := congr_arg Fin.val hc; dsimp [am, ak] at this; omega
        simp [hne]
      have hZ0 : pauliZVec qH' a = 0 := by
        rw [← sympForm_singleSitePauli_one_left, ← ham_eq,
          clifford_conj_sympForm hC₁.1 (hC₁_lt am ha).2 hC₁_H_ak, hHH am ak]
      simp only [pauliXVec, pauliZVec] at hX0 hZ0
      have hp : pauliSympPair (qH' a) = (0, 0) := Prod.ext hX0 hZ0
      rw [← sympPairToPauli_left_inv (qH' a), hp]
      rfl
    have hqH'_Xqk : pauliXVec qH' qk = 1 := by
      rw [← sympForm_singleSitePauli_three_left,
        clifford_conj_sympForm hC₁.1 hC₁_M_ak hC₁_H_ak, hMH ak ak]
      simp
    -- Step 2: align `(xor (sH ak) (xor sH' sH''), qH')` to `+ X_k` while fixing `+ Z_k` and `< k`
    rcases align_partner_x_at_k hku (xor (sH ak) (xor sH' sH'')) qH' hqH'_lt hqH'_Xqk with
      ⟨U₂, hU₂, hU₂_fix_lt, hU₂_fix_Zk, hU₂_target⟩
    refine ⟨U₂ * (U₁ * C), isCliffordUnitary_mul hU₂ hC₁, ?_⟩
    intro a ha_succ
    by_cases ha_lt : a.1 < k
    · rcases hall a ha_lt with ⟨hm_lt, hh_lt⟩
      have hau : (⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ : Fin u).1 < k := ha_lt
      refine ⟨?_, ?_⟩
      · calc (U₂ * (U₁ * C)) * ((if sM a then (-1 : ℂ) else 1) • pauliString (pM a)) *
              (U₂ * (U₁ * C))ᴴ
            = U₂ * (U₁ * (C * ((if sM a then (-1 : ℂ) else 1) • pauliString (pM a)) * Cᴴ) * U₁ᴴ) *
                U₂ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3) := by
                rw [hm_lt, hU₁_fixZ _ hau, (hU₂_fix_lt _ hau).1]
      · calc (U₂ * (U₁ * C)) * ((if sH a then (-1 : ℂ) else 1) • pauliString (pH a)) *
              (U₂ * (U₁ * C))ᴴ
            = U₂ * (U₁ * (C * ((if sH a then (-1 : ℂ) else 1) • pauliString (pH a)) * Cᴴ) * U₁ᴴ) *
                U₂ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1) := by
                rw [hh_lt, hU₁_fixX _ hau, (hU₂_fix_lt _ hau).2]
    · have hak : a = ak := Fin.ext (by dsimp [ak]; omega)
      subst hak
      have hqk_eq : (⟨ak.1, Nat.lt_of_lt_of_le ak.2 hm⟩ : Fin u) = qk := Fin.ext rfl
      rw [hqk_eq]
      refine ⟨?_, ?_⟩
      · calc (U₂ * (U₁ * C)) * ((if sM ak then (-1 : ℂ) else 1) • pauliString (pM ak)) *
              (U₂ * (U₁ * C))ᴴ
            = U₂ * ((if sM ak then (-1 : ℂ) else 1) •
                ((U₁ * C) * pauliString (pM ak) * (U₁ * C)ᴴ)) * U₂ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_assoc]
          _ = pauliString (singleSitePauli u qk 3) := by
                rw [hC₁_M_ak, smul_smul]
                have hss : (if sM ak then (-1 : ℂ) else 1) * (if sM ak then (-1 : ℂ) else 1) = 1 := by
                  cases sM ak <;> norm_num
                rw [hss, one_smul, hU₂_fix_Zk]
      · calc (U₂ * (U₁ * C)) * ((if sH ak then (-1 : ℂ) else 1) • pauliString (pH ak)) *
              (U₂ * (U₁ * C))ᴴ
            = U₂ * ((if sH ak then (-1 : ℂ) else 1) •
                ((U₁ * C) * pauliString (pH ak) * (U₁ * C)ᴴ)) * U₂ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_assoc]
          _ = pauliString (singleSitePauli u qk 1) := by
                rw [hC₁_H_ak, smul_smul]
                have hss : (if sH ak then (-1 : ℂ) else 1) *
                    (if xor sH' sH'' then (-1 : ℂ) else 1) =
                    (if xor (sH ak) (xor sH' sH'') then (-1 : ℂ) else 1) := by
                  cases sH ak <;> cases sH' <;> cases sH'' <;> norm_num
                rw [hss]
                exact hU₂_target

private theorem list_prod_conj_unitary {u : ℕ}
    {C : Matrix (QubitBasis u) (QubitBasis u) ℂ}
    (hCC : C * Cᴴ = 1) (hC'C : Cᴴ * C = 1)
    (L : List (Matrix (QubitBasis u) (QubitBasis u) ℂ)) :
    Cᴴ * L.prod * C = (L.map fun A => Cᴴ * A * C).prod := by
  induction L with
  | nil =>
    simp [hC'C]
  | cons A L ih =>
    simp only [List.prod_cons, List.map_cons, ← ih]
    calc Cᴴ * (A * L.prod) * C
        = Cᴴ * A * (C * Cᴴ) * L.prod * C := by
            rw [hCC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Cᴴ * A * C) * (Cᴴ * L.prod * C) := by simp only [Matrix.mul_assoc]

private theorem list_prod_singleSite_three {u : ℕ} (L : List (Fin u)) (hnd : L.Nodup) :
    (L.map fun a => pauliString (singleSitePauli u a 3)).prod =
      pauliString (fun i : Fin u => if i ∈ L then 3 else 0) := by
  induction L with
  | nil =>
    simpa using (pauliString_zero u).symm
  | cons a L ih =>
    rcases List.nodup_cons.mp hnd with ⟨haL, hndL⟩
    simp only [List.map_cons, List.prod_cons, ih hndL, pauliString_mul_eq]
    have hph : (∏ i : Fin u, pauliMulPhase (singleSitePauli u a 3 i)
        (if i ∈ L then 3 else 0)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      unfold singleSitePauli
      by_cases hia : i = a
      · subst hia; simp [haL, pauliMulPhase]
      · simp [Function.update_of_ne hia, pauliMulPhase]
    have hid : (fun i : Fin u => pauliMulIdx (singleSitePauli u a 3 i)
        (if i ∈ L then 3 else 0)) =
        fun i : Fin u => if i ∈ a :: L then 3 else 0 := by
      funext i
      unfold singleSitePauli
      by_cases hia : i = a
      · subst hia; simp [haL, pauliMulIdx]
      · by_cases hiL : i ∈ L <;> simp [hia, hiL, pauliMulIdx]
    rw [hph, hid, one_smul]

private theorem list_prod_signed_pauli_symp {u : ℕ} (L : List (Fin u))
    (s : Fin u → Bool) (p : Fin u → Fin u → Fin 4) :
    ∃ (c : ℂ) (r : Fin u → Fin 4),
      (L.map fun a => (if s a then (-1 : ℂ) else 1) • pauliString (p a)).prod =
        c • pauliString r ∧
      (fun i : Fin u => pauliSympPair (r i)) =
        (L.map fun a => fun i : Fin u => pauliSympPair (p a i)).sum := by
  induction L with
  | nil =>
    refine ⟨1, fun _ => 0, ?_, ?_⟩
    · simp [pauliString_zero]
    · funext i; simp [pauliSympPair]
  | cons a L ih =>
    rcases ih with ⟨c, r, hprod, hsym⟩
    refine ⟨((if s a then (-1 : ℂ) else 1) * c) *
      ∏ i : Fin u, pauliMulPhase (p a i) (r i),
      fun i => pauliMulIdx (p a i) (r i), ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, hprod, smul_mul_smul_comm,
        pauliString_mul_eq, smul_smul]
    · funext i
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, sympPair_pauliMulIdx]
      rw [← hsym]

/-- Any `u` pairwise-commuting signed `u`-qubit Pauli operators whose symplectic vectors are
`𝔽₂`-linearly independent map under a single global Clifford `C ∈ Clif(u)` to
`+ Z_0, ..., + Z_{u-1}`. -/
theorem isotropic_frame_to_clifford {u : ℕ}
    (s : Fin u → Bool) (p : Fin u → Fin u → Fin 4)
    (hcomm : ∀ a b : Fin u, sympForm (p a) (p b) = 0)
    (hind : LinearIndependent (ZMod 2) (fun a : Fin u => fun i : Fin u => pauliSympPair (p a i))) :
    ∃ C : Matrix (QubitBasis u) (QubitBasis u) ℂ,
      IsCliffordUnitary u C ∧
      ∀ a : Fin u,
        C * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * Cᴴ =
          pauliString (singleSitePauli u a 3) := by
  suffices hstep : ∀ k : ℕ, k ≤ u →
      ∃ C : Matrix (QubitBasis u) (QubitBasis u) ℂ,
        IsCliffordUnitary u C ∧
        ∀ a : Fin u, a.1 < k →
          C * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * Cᴴ =
            pauliString (singleSitePauli u a 3) by
    rcases hstep u le_rfl with ⟨C, hC, hall⟩
    exact ⟨C, hC, fun a => hall a a.2⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, isCliffordUnitary_one u, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk_le
    rcases ih (Nat.le_of_succ_le hk_le) with ⟨C, hC, hall⟩
    let qk : Fin u := ⟨k, hk_le⟩
    rcases hC.2 (p qk) with ⟨sk', q, hq⟩
    have hraw_lt : ∀ a : Fin u, a.1 < k →
        C * pauliString (p a) * Cᴴ =
          (if s a then (-1 : ℂ) else 1) • pauliString (singleSitePauli u a 3) := by
      intro a ha
      have h1 := hall a ha
      rw [conj_smul_pauliString] at h1
      have := congr_arg (fun X => (if s a then (-1 : ℂ) else 1) • X) h1
      rw [smul_smul] at this
      have hss : (if s a then (-1 : ℂ) else 1) * (if s a then (-1 : ℂ) else 1) = 1 := by
        cases s a <;> norm_num
      rwa [hss, one_smul] at this
    have hx_lt : ∀ a : Fin u, a.1 < k → pauliXVec q a = 0 := by
      intro a ha
      rw [← sympForm_singleSitePauli_three_left,
        clifford_conj_sympForm hC.1 (hraw_lt a ha) hq, hcomm a qk]
    have hCC : C * Cᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hC.1)
    have hC'C : Cᴴ * C = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hC.1)
    have hi₀_ex : ∃ i₀ : Fin u, k ≤ i₀.1 ∧ q i₀ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      let S : Finset (Fin u) := Finset.univ.filter fun a : Fin u => a.1 < k ∧ q a = 3
      let L : List (Fin u) := S.toList
      have hnd : L.Nodup := Finset.nodup_toList S
      have hq_eq : q = fun i : Fin u => if i ∈ L then 3 else 0 := by
        funext i
        have hmem : i ∈ L ↔ i.1 < k ∧ q i = 3 := by
          simp [L, S]
        by_cases hik : i.1 < k
        · have hx0 := hx_lt i hik
          simp only [pauliXVec] at hx0
          have h03 : q i = 0 ∨ q i = 3 := by
            generalize q i = b at hx0 ⊢
            fin_cases b
            · exact Or.inl rfl
            · simp [pauliSympPair] at hx0
            · simp [pauliSympPair] at hx0
            · exact Or.inr rfl
          rcases h03 with h0 | h3
          · have hnot : i ∉ L := fun hm => by rw [(hmem.mp hm).2] at h0; exact absurd h0 (by decide)
            simp [hnot, h0]
          · have hin : i ∈ L := hmem.mpr ⟨hik, h3⟩
            simp [hin, h3]
        · have h0 := hall0 i (by omega)
          have hnot : i ∉ L := fun hm => hik (hmem.mp hm).1
          simp [hnot, h0]
      have hprodZ : (L.map fun a => pauliString (singleSitePauli u a 3)).prod = pauliString q := by
        rw [list_prod_singleSite_three L hnd, ← hq_eq]
      have hconj_back : ∀ a : Fin u, a.1 < k →
          Cᴴ * pauliString (singleSitePauli u a 3) * C =
            (if s a then (-1 : ℂ) else 1) • pauliString (p a) := by
        intro a ha
        rw [← hall a ha]
        calc Cᴴ * (C * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * Cᴴ) * C
            = (Cᴴ * C) * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * (Cᴴ * C) := by
                simp only [Matrix.mul_assoc]
          _ = (if s a then (-1 : ℂ) else 1) • pauliString (p a) := by
                rw [hC'C, Matrix.one_mul, Matrix.mul_one]
      have hconj_qk : Cᴴ * pauliString q * C =
          (if sk' then (-1 : ℂ) else 1) • pauliString (p qk) := by
        have h1 : Cᴴ * ((if sk' then (-1 : ℂ) else 1) • pauliString q) * C = pauliString (p qk) := by
          rw [← hq]
          calc Cᴴ * (C * pauliString (p qk) * Cᴴ) * C
              = (Cᴴ * C) * pauliString (p qk) * (Cᴴ * C) := by simp only [Matrix.mul_assoc]
            _ = pauliString (p qk) := by rw [hC'C, Matrix.one_mul, Matrix.mul_one]
        rw [Matrix.mul_smul, Matrix.smul_mul] at h1
        have := congr_arg (fun X => (if sk' then (-1 : ℂ) else 1) • X) h1
        rw [smul_smul] at this
        have hss : (if sk' then (-1 : ℂ) else 1) * (if sk' then (-1 : ℂ) else 1) = 1 := by
          cases sk' <;> norm_num
        rwa [hss, one_smul] at this
      have hback := list_prod_conj_unitary hCC hC'C
        (L.map fun a => pauliString (singleSitePauli u a 3))
      rw [hprodZ, hconj_qk, List.map_map] at hback
      have hmap_congr : List.map ((fun A => Cᴴ * A * C) ∘ fun a => pauliString (singleSitePauli u a 3)) L =
          List.map (fun a => (if s a then (-1 : ℂ) else 1) • pauliString (p a)) L := by
        refine List.map_congr_left fun a ha => ?_
        have hlt : a.1 < k := by
          have : a ∈ S := Finset.mem_toList.mp ha
          exact (Finset.mem_filter.mp this).2.1
        exact hconj_back a hlt
      rw [hmap_congr] at hback
      rcases list_prod_signed_pauli_symp L s p with ⟨c, r, hr_prod, hr_sym⟩
      rw [hr_prod] at hback
      have hp_eq_r : p qk = r := by
        have hsm : pauliString (p qk) =
            ((if sk' then (-1 : ℂ) else 1) * c) • pauliString r := by
          have := congr_arg (fun X => (if sk' then (-1 : ℂ) else 1) • X) hback
          simp only [smul_smul] at this
          have hss : (if sk' then (-1 : ℂ) else 1) * (if sk' then (-1 : ℂ) else 1) = 1 := by
            cases sk' <;> norm_num
          rwa [hss, one_smul] at this
        exact eq_pauliIdx_of_pauliString_eq_smul hsm
      have hsum_finset : (L.map fun a => fun i : Fin u => pauliSympPair (p a i)).sum =
          ∑ a ∈ S, (fun i : Fin u => pauliSympPair (p a i)) := by
        rw [← List.sum_toFinset _ hnd]
        have htf : L.toFinset = S := Finset.toList_toFinset S
        rw [htf]
      have hlin_dep : ∑ a : Fin u,
          (if a = qk then (1 : ZMod 2) else if a ∈ S then (1 : ZMod 2) else 0) •
            (fun i : Fin u => pauliSympPair (p a i)) = 0 := by
        have hqk_notS : qk ∉ S := by
          simp [S, qk]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ qk)]
        simp only [↓reduceIte, one_smul]
        have herase : (∑ x ∈ Finset.univ.erase qk,
            (if x = qk then (1 : ZMod 2) else if x ∈ S then 1 else 0) •
              (fun i : Fin u => pauliSympPair (p x i))) =
            ∑ a ∈ S, (fun i : Fin u => pauliSympPair (p a i)) := by
          have hsub : S ⊆ Finset.univ.erase qk := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => hqk_notS (h ▸ hx), Finset.mem_univ x⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hne : x ≠ qk := fun h => hqk_notS (h ▸ hx)
            simp [hne, hx]
          · intro x hx hnot
            have hne : x ≠ qk := (Finset.mem_erase.mp hx).1
            simp [hne, hnot]
        rw [herase, ← hsum_finset, ← hr_sym, ← hp_eq_r]
        ext i <;> exact CharTwo.add_self_eq_zero _
      have hcoeff0 := Fintype.linearIndependent_iff.mp hind
        (fun a : Fin u => if a = qk then (1 : ZMod 2) else if a ∈ S then 1 else 0) hlin_dep qk
      simp at hcoeff0
    rcases align_single_z_above_k hk_le (xor (s qk) sk') q hx_lt hi₀_ex with
      ⟨U₁, hU₁, hU₁_fixZ, _, hU₁_target⟩
    refine ⟨U₁ * C, isCliffordUnitary_mul hU₁ hC, ?_⟩
    intro a ha_succ
    by_cases ha_lt : a.1 < k
    · calc (U₁ * C) * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * (U₁ * C)ᴴ
          = U₁ * (C * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * Cᴴ) * U₁ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = pauliString (singleSitePauli u a 3) := by
              rw [hall a ha_lt, hU₁_fixZ a ha_lt]
    · have hak : a = qk := Fin.ext (by dsimp [qk]; omega)
      subst hak
      calc (U₁ * C) * ((if s qk then (-1 : ℂ) else 1) • pauliString (p qk)) * (U₁ * C)ᴴ
          = U₁ * ((if s qk then (-1 : ℂ) else 1) • (C * pauliString (p qk) * Cᴴ)) * U₁ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
        _ = U₁ * ((if xor (s qk) sk' then (-1 : ℂ) else 1) • pauliString q) * U₁ᴴ := by
              rw [hq, smul_smul]
              congr 2
              cases s qk <;> cases sk' <;> norm_num
        _ = pauliString (singleSitePauli u qk 3) := hU₁_target

end TruthMines.Core.InformationTheory.Quantum
