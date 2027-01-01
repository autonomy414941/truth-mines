-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.MonicShiftReduction
import Mathlib.RingTheory.Polynomial.Basic

/-!
# `: ϖ` Colon-Child Lifts and Monic Enumeration

Establishes the Hermite-normal-form-free `: ϖ` child fiber bijection for finite-colength ideals
`J ◁ R[X]` over an arbitrary discrete valuation ring `R` with finite residue field `κ` of size
`q = residueCard R`:

1. Exact enumeration of monic degree-`s` polynomials over `κ`, refined by `eval 0 = 0` vs
   `eval 0 ≠ 0`.
2. Valuation bounds `constVal (colonUniformizer ϖ J') ≤ constVal J' ≤
   constVal (colonUniformizer ϖ J') + 1`, splitting every finite-colength ideal into State 1
   (`constVal J' = constVal (J' : ϖ) + 1`) and State 2 (`constVal J' = constVal (J' : ϖ)`).
3. Child lift construction preparing the bijection between `{J ◁ R[X] : |R[X] ⧸ J| = q ^ (k' + D) ∧ monicDeg J = D ∧
   colonUniformizer ϖ J = J'}` and pairs `(ubar, v)` in `κ[X] × (J' ⧸ ϖ J')` lifting `ubar * gbar`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open TruthMines.Core.NumberTheory.Arith.Local

open Polynomial
open scoped BigOperators Classical Polynomial

/-! ### 1. Monic Polynomial Enumeration Stratified by Constant Term -/

/-- The first coefficients of a monic polynomial, using the native degree equivalences. -/
private def monicOfDegEquiv (A : Type*) [CommRing A] [Nontrivial A] (s : ℕ) :
    {u : A[X] // u.Monic ∧ u.natDegree = s} ≃ (Fin s → A) :=
  (Polynomial.monicEquivDegreeLT (R := A) s).trans (Polynomial.degreeLTEquiv A s).toEquiv

private theorem monicOfDegEquiv_apply (A : Type*) [CommRing A] [Nontrivial A] (s : ℕ)
    (u : {u : A[X] // u.Monic ∧ u.natDegree = s}) (i : Fin s) :
    monicOfDegEquiv A s u i = u.1.coeff (i : ℕ) := by
  change u.1.eraseLead.coeff (i : ℕ) = u.1.coeff (i : ℕ)
  exact Polynomial.eraseLead_coeff_of_ne _ (by rw [u.2.2]; exact Nat.ne_of_lt i.isLt)

theorem card_monic_of_natDegree (A : Type*) [CommRing A] [Nontrivial A] [Finite A] (s : ℕ) :
    Nat.card {u : A[X] // u.Monic ∧ u.natDegree = s} = (Nat.card A) ^ s := by
  rw [Nat.card_congr (monicOfDegEquiv A s), Nat.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem card_monic_evalZero_eq_zero (A : Type*) [CommRing A] [Nontrivial A] [Finite A]
    {s : ℕ} (hs : 1 ≤ s) :
    Nat.card {u : A[X] // u.Monic ∧ u.natDegree = s ∧ u.eval 0 = 0} =
      (Nat.card A) ^ (s - 1) := by
  let e1 : {u : A[X] // u.Monic ∧ u.natDegree = s ∧ u.eval 0 = 0} ≃
      {c : Fin s → A // c ⟨0, hs⟩ = 0} :=
    { toFun := fun u =>
        ⟨monicOfDegEquiv A s ⟨u.1, ⟨u.2.1, u.2.2.1⟩⟩,
          by
            rw [monicOfDegEquiv_apply]
            change u.1.coeff 0 = 0
            rw [Polynomial.coeff_zero_eq_eval_zero]
            exact u.2.2.2⟩
      invFun := fun c =>
        let u := (monicOfDegEquiv A s).symm c.1
        ⟨u.1, ⟨u.2.1, u.2.2, by
          rw [← Polynomial.coeff_zero_eq_eval_zero, ← monicOfDegEquiv_apply A s u ⟨0, hs⟩]
          rw [Equiv.apply_symm_apply]
          exact c.2⟩⟩
      left_inv := fun u => by
        have h1 := congrArg Subtype.val ((monicOfDegEquiv A s).left_inv ⟨u.1, ⟨u.2.1, u.2.2.1⟩⟩)
        exact Subtype.ext h1
      right_inv := fun c => by
        apply Subtype.ext
        exact (monicOfDegEquiv A s).right_inv c.1 }
  let e2 : {c : Fin s → A // c ⟨0, hs⟩ = 0} ≃ (Fin (s - 1) → A) :=
    { toFun := fun c i => c.1 ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
      invFun := fun d =>
        ⟨fun j => if hj : (j : ℕ) = 0 then 0 else d ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩,
          by simp⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext j
        dsimp only
        by_cases hj : (j : ℕ) = 0
        · have hjeq : j = ⟨0, hs⟩ := Fin.ext hj
          simp only [hj, ↓reduceDIte]
          rw [hjeq, c.2]
        · simp only [hj, ↓reduceDIte]
          exact congrArg c.1 (Fin.ext (by dsimp only; omega))
      right_inv := fun d => by
        funext i
        dsimp only
        simp only [Nat.add_one_ne_zero, ↓reduceDIte]
        exact congrArg d (Fin.ext (by dsimp only; omega)) }
  rw [Nat.card_congr (e1.trans e2), Nat.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem card_monic_evalZero_ne_zero (A : Type*) [CommRing A] [Nontrivial A] [Finite A]
    {s : ℕ} (hs : 1 ≤ s) :
    Nat.card {u : A[X] // u.Monic ∧ u.natDegree = s ∧ u.eval 0 ≠ 0} =
      (Nat.card A - 1) * (Nat.card A) ^ (s - 1) := by
  have : Finite {u : A[X] // u.Monic ∧ u.natDegree = s} :=
    Finite.of_equiv _ (monicOfDegEquiv A s).symm
  let S0 := {u : A[X] // u.Monic ∧ u.natDegree = s ∧ u.eval 0 = 0}
  let S1 := {u : A[X] // u.Monic ∧ u.natDegree = s ∧ u.eval 0 ≠ 0}
  have : Finite S0 := Finite.of_injective (fun u : S0 => (⟨u.1, ⟨u.2.1, u.2.2.1⟩⟩ :
    {u : A[X] // u.Monic ∧ u.natDegree = s})) (fun x y h => by
      have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  have : Finite S1 := Finite.of_injective (fun u : S1 => (⟨u.1, ⟨u.2.1, u.2.2.1⟩⟩ :
    {u : A[X] // u.Monic ∧ u.natDegree = s})) (fun x y h => by
      have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  have hsum_equiv : {u : A[X] // u.Monic ∧ u.natDegree = s} ≃ (S0 ⊕ S1) :=
    { toFun := fun u =>
        if h0 : u.1.eval 0 = 0 then Sum.inl ⟨u.1, ⟨u.2.1, u.2.2, h0⟩⟩
        else Sum.inr ⟨u.1, ⟨u.2.1, u.2.2, h0⟩⟩
      invFun := fun x =>
        match x with
        | Sum.inl u => ⟨u.1, ⟨u.2.1, u.2.2.1⟩⟩
        | Sum.inr u => ⟨u.1, ⟨u.2.1, u.2.2.1⟩⟩
      left_inv := fun u => by dsimp only; split_ifs <;> rfl
      right_inv := fun x => by
        rcases x with u | u
        · dsimp only; have h0 := u.2.2.2; simp [h0]
        · dsimp only; have h0 := u.2.2.2; simp [h0] }
  have htot := Nat.card_congr hsum_equiv
  rw [card_monic_of_natDegree A s, Nat.card_sum, card_monic_evalZero_eq_zero A hs] at htot
  have hpow : (Nat.card A) ^ s = (Nat.card A) * (Nat.card A) ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']
  have h1 : (Nat.card A) * (Nat.card A) ^ (s - 1) =
      1 * (Nat.card A) ^ (s - 1) + ((Nat.card A - 1) * (Nat.card A) ^ (s - 1)) := by
    have hA_pos : 1 ≤ Nat.card A := by
      have h2 : 2 ≤ Nat.card A := Finite.one_lt_card
      omega
    rw [← add_mul, show 1 + (Nat.card A - 1) = Nat.card A from by omega]
  rw [hpow, h1, one_mul] at htot
  dsimp only [S1] at htot
  omega

/-! ### 2. Constant-Valuation Bounds & Two-State Dichotomy under `: ϖ` -/

theorem mem_evalZeroIdeal_iff {R : Type*} [CommRing R] {I : Ideal R[X]} {x : R} :
    x ∈ evalZeroIdeal I ↔ ∃ f ∈ I, f.eval 0 = x := by
  exact Ideal.mem_map_iff_of_surjective (Polynomial.evalRingHom (0 : R))
    (fun r => ⟨C r, Polynomial.eval_C⟩)

private theorem maxIdeal_pow_ne_bot {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (m : ℕ) : (IsLocalRing.maximalIdeal R) ^ m ≠ ⊥ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  intro hbot
  have hmem : ϖ ^ m ∈ (IsLocalRing.maximalIdeal R) ^ m := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.subset_span rfl
  rw [hbot, Submodule.mem_bot] at hmem
  exact pow_ne_zero m hϖ.ne_zero hmem

theorem constVal_eq_of_evalZeroIdeal_eq {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {J : Ideal R[X]} {k m : ℕ} (hcard : Nat.card (R[X] ⧸ J) = (residueCard R) ^ k)
    (heq : evalZeroIdeal J = (IsLocalRing.maximalIdeal R) ^ m) :
    constVal J = m :=
  (dvr_ideal_eq_maxIdeal_pow_unique (by rw [heq]; exact maxIdeal_pow_ne_bot m)).unique
    (evalZeroIdeal_eq_maxIdeal_pow hcard).1 heq

theorem evalZeroIdeal_scaleUniformizer {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {J' : Ideal R[X]} {k' : ℕ}
    (hcard' : Nat.card (R[X] ⧸ J') = (residueCard R) ^ k') :
    evalZeroIdeal (scaleUniformizer ϖ J') =
      (IsLocalRing.maximalIdeal R) ^ (constVal J' + 1) := by
  have hev' : evalZeroIdeal J' = (IsLocalRing.maximalIdeal R) ^ constVal J' :=
    (evalZeroIdeal_eq_maxIdeal_pow hcard').1
  ext x
  rw [mem_evalZeroIdeal_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_scaleUniformizer_iff] at hg
    rcases hg with ⟨h, hhJ', rfl⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, pow_succ']
    have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal R := by
      rw [hϖ.maximalIdeal_eq]; exact Ideal.subset_span rfl
    have hh_mem : h.eval 0 ∈ (IsLocalRing.maximalIdeal R) ^ constVal J' := by
      rw [← hev']; exact mem_evalZeroIdeal_iff.mpr ⟨h, hhJ', rfl⟩
    exact Submodule.mul_mem_mul hϖ_mem hh_mem
  · intro hx
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    have hy_mem : ϖ ^ constVal J' * r ∈ evalZeroIdeal J' := by
      rw [hev', hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩
    obtain ⟨h, hhJ', hh_ev⟩ := mem_evalZeroIdeal_iff.mp hy_mem
    refine ⟨C ϖ * h, mem_scaleUniformizer_iff.mpr ⟨h, hhJ', rfl⟩, ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, hh_ev, pow_succ', mul_assoc]

/-- Fundamental properties of `colonUniformizer ϖ J` for a finite-colength ideal `J ◁ R[X]`. -/
theorem colonUniformizer_props_of_card {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {J : Ideal R[X]} {k : ℕ}
    (hcard : Nat.card (R[X] ⧸ J) = (residueCard R) ^ k) :
    monicDeg J ≤ k ∧
      Nat.card (R[X] ⧸ colonUniformizer ϖ J) = (residueCard R) ^ (k - monicDeg J) ∧
      monicDeg (colonUniformizer ϖ J) ≤ monicDeg J ∧
      constVal (colonUniformizer ϖ J) ≤ constVal J ∧
      constVal J ≤ constVal (colonUniformizer ϖ J) + 1 := by
  have hq1 : 1 < residueCard R := by
    unfold residueCard
    exact Finite.one_lt_card
  have hq_pos : 0 < residueCard R := by omega
  have hfin : Finite (R[X] ⧸ J) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hq_pos k).ne')
  have hcol := card_quot_eq_pow_monicDeg_mul_colon hϖ hfin
  rw [hcard] at hcol
  have hcol_pos : 0 < Nat.card (R[X] ⧸ colonUniformizer ϖ J) := by
    by_contra h0
    have hz : Nat.card (R[X] ⧸ colonUniformizer ϖ J) = 0 := by omega
    rw [hz, mul_zero] at hcol
    exact (pow_pos hq_pos k).ne' hcol
  have hdeg_le_k : monicDeg J ≤ k := by
    by_contra hgt
    have hlt : (residueCard R) ^ k < (residueCard R) ^ monicDeg J :=
      Nat.pow_lt_pow_right hq1 (by omega)
    have hle_mul : (residueCard R) ^ monicDeg J ≤
        (residueCard R) ^ monicDeg J * Nat.card (R[X] ⧸ colonUniformizer ϖ J) :=
      Nat.le_mul_of_pos_right _ hcol_pos
    omega
  have hcard' : Nat.card (R[X] ⧸ colonUniformizer ϖ J) = (residueCard R) ^ (k - monicDeg J) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq_pos (monicDeg J))
    rw [← hcol, ← pow_add, Nat.add_sub_of_le hdeg_le_k]
  have hfin' : Finite (R[X] ⧸ colonUniformizer ϖ J) :=
    Nat.finite_of_card_ne_zero (by rw [hcard']; exact (pow_pos hq_pos _).ne')
  have hdeg' : monicDeg (colonUniformizer ϖ J) ≤ monicDeg J := by
    obtain ⟨_, gbar, hmon, hdeg, hspan⟩ := exists_monic_resIdeal_gen hfin
    obtain ⟨_, gbar', hmon', hdeg', hspan'⟩ := exists_monic_resIdeal_gen hfin'
    have hsub : resIdeal J ≤ resIdeal (colonUniformizer ϖ J) :=
      Ideal.map_mono (le_colonUniformizer ϖ J)
    have hmem : gbar ∈ Ideal.span {gbar'} := by
      rw [← hspan']
      apply hsub
      rw [hspan]
      exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hmem
    rw [← hdeg', ← hdeg]
    exact Polynomial.natDegree_le_of_dvd hmem hmon.ne_zero
  have hev : evalZeroIdeal J = (IsLocalRing.maximalIdeal R) ^ constVal J :=
    (evalZeroIdeal_eq_maxIdeal_pow hcard).1
  have hev' : evalZeroIdeal (colonUniformizer ϖ J) =
      (IsLocalRing.maximalIdeal R) ^ constVal (colonUniformizer ϖ J) :=
    (evalZeroIdeal_eq_maxIdeal_pow hcard').1
  have hcv_le : constVal (colonUniformizer ϖ J) ≤ constVal J := by
    rw [← (maxIdeal_pow_le_iff (R := R)), ← hev, ← hev']
    exact Ideal.map_mono (le_colonUniformizer ϖ J)
  have hcv_ub : constVal J ≤ constVal (colonUniformizer ϖ J) + 1 := by
    rw [← (maxIdeal_pow_le_iff (R := R)), ← hev]
    have hmem : ϖ ^ constVal (colonUniformizer ϖ J) ∈ evalZeroIdeal (colonUniformizer ϖ J) := by
      rw [hev', hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.subset_span rfl
    obtain ⟨h, hh, hh0⟩ := mem_evalZeroIdeal_iff.mp hmem
    have hCh : C ϖ * h ∈ J := mem_colonUniformizer_iff.mp hh
    have hev_Ch : ϖ ^ (constVal (colonUniformizer ϖ J) + 1) ∈ evalZeroIdeal J := by
      refine mem_evalZeroIdeal_iff.mpr ⟨C ϖ * h, hCh, ?_⟩
      rw [Polynomial.eval_mul, Polynomial.eval_C, hh0, pow_succ']
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact hev_Ch
  exact ⟨hdeg_le_k, hcard', hdeg', hcv_le, hcv_ub⟩

/-! ### 3. Child Span-Sup Construction & Uniqueness Modulo `scaleUniformizer ϖ J'` -/

theorem ideal_eq_of_le_of_card_eq {A : Type*} [CommRing A]
    {I J : Ideal A} (hle : I ≤ J) {M : ℕ} (hM : 0 < M)
    (hI : Nat.card (A ⧸ I) = M) (hJ : Nat.card (A ⧸ J) = M) :
    I = J := by
  apply le_antisymm hle
  let W : Ideal (A ⧸ I) := Ideal.map (Ideal.Quotient.mk I) J
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W.toAddSubgroup
  have hquot : Nat.card ((A ⧸ I) ⧸ W.toAddSubgroup) = M := by
    have heq : Nat.card ((A ⧸ I) ⧸ W.toAddSubgroup) = Nat.card ((A ⧸ I) ⧸ W) := rfl
    rw [heq, Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hle).toEquiv, hJ]
  rw [hI, hquot] at hlag
  have hW1 : Nat.card W.toAddSubgroup = 1 :=
    Nat.eq_of_mul_eq_mul_left hM (by rw [← hlag, mul_one])
  let : Subsingleton W.toAddSubgroup := (Nat.card_eq_one_iff_unique.mp hW1).1
  intro x hxJ
  have hx0 : Ideal.Quotient.mk I x = 0 :=
    congrArg Subtype.val (Subsingleton.elim
      (⟨Ideal.Quotient.mk I x, Ideal.mem_map_of_mem _ hxJ⟩ : W.toAddSubgroup) 0)
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx0

/-- Properties of a child ideal `J = Ideal.span {F} ⊔ scaleUniformizer ϖ J'` constructed from
`F ∈ J'` whose mod-`𝔪_R` reduction `resPolyHom R F` is monic of degree `D`. -/
theorem childSpanSup_properties {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {J' : Ideal R[X]} {k' D : ℕ}
    (hcard' : Nat.card (R[X] ⧸ J') = (residueCard R) ^ k')
    {F : R[X]} (hFJ' : F ∈ J') (hF_res_mon : (resPolyHom R F).Monic)
    (hF_res_deg : (resPolyHom R F).natDegree = D) :
    colonUniformizer ϖ (Ideal.span {F} ⊔ scaleUniformizer ϖ J') = J' ∧
      Nat.card (R[X] ⧸ (Ideal.span {F} ⊔ scaleUniformizer ϖ J')) =
        (residueCard R) ^ (k' + D) ∧
      monicDeg (Ideal.span {F} ⊔ scaleUniformizer ϖ J') = D ∧
      constVal (Ideal.span {F} ⊔ scaleUniformizer ϖ J') =
        if F.eval 0 ∈ (IsLocalRing.maximalIdeal R) ^ (constVal J' + 1) then
          constVal J' + 1
        else
          constVal J' := by
  let J := Ideal.span {F} ⊔ scaleUniformizer ϖ J'
  obtain ⟨_, hcolon, hM_card, hdegJ⟩ :=
    span_sup_scale_properties_of_res_monic hϖ hF_res_mon hFJ' hcard'
  rw [hF_res_deg] at hM_card hdegJ
  -- Evaluate `constVal J`
  have hevJ' : evalZeroIdeal J =
      Ideal.span {F.eval 0} ⊔ (IsLocalRing.maximalIdeal R) ^ (constVal J' + 1) := by
    have h1 : evalZeroIdeal J =
        Ideal.map (Polynomial.evalRingHom 0) (Ideal.span {F}) ⊔
          evalZeroIdeal (scaleUniformizer ϖ J') := by
      unfold evalZeroIdeal
      exact Ideal.map_sup _ _ _
    rw [h1, Ideal.map_span, Set.image_singleton, evalZeroIdeal_scaleUniformizer hϖ hcard']
    rfl
  have hF0_mem : F.eval 0 ∈ (IsLocalRing.maximalIdeal R) ^ constVal J' := by
    rw [← (evalZeroIdeal_eq_maxIdeal_pow hcard').1]
    exact mem_evalZeroIdeal_iff.mpr ⟨F, hFJ', rfl⟩
  have hcvJ : constVal J =
      if F.eval 0 ∈ (IsLocalRing.maximalIdeal R) ^ (constVal J' + 1) then
        constVal J' + 1
      else
        constVal J' := by
    split_ifs with hmem1
    · refine constVal_eq_of_evalZeroIdeal_eq hM_card ?_
      rw [hevJ', sup_eq_right]
      exact (Ideal.span_singleton_le_iff_mem _).mpr hmem1
    · refine constVal_eq_of_evalZeroIdeal_eq hM_card ?_
      have hF0_ne : F.eval 0 ≠ 0 := by
        intro h0; apply hmem1; rw [h0]; exact Submodule.zero_mem _
      have hmult := dvr_multiplicity_maxIdeal_span_singleton hϖ hF0_ne
      have hge : constVal J' ≤ multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {F.eval 0}) :=
        (hmult.2 (constVal J')).mp hF0_mem
      have hlt : ¬ constVal J' + 1 ≤
          multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {F.eval 0}) :=
        fun hle => hmem1 ((hmult.2 (constVal J' + 1)).mpr hle)
      have heq_m : multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {F.eval 0}) =
          constVal J' := by omega
      have hspan_eq : Ideal.span {F.eval 0} = (IsLocalRing.maximalIdeal R) ^ constVal J' := by
        rw [hmult.1, heq_m]
      rw [hevJ', hspan_eq, sup_eq_left]
      exact Ideal.pow_le_pow_right (Nat.le_succ _)
  exact ⟨hcolon, hM_card, hdegJ, hcvJ⟩

/-- Uniqueness of the generator mod `scaleUniformizer ϖ J'`: if `F₁, F₂ ∈ J'` have monic
mod-`𝔪_R` reductions and generate the same child ideal `Ideal.span {F₁} ⊔ scaleUniformizer ϖ J' =
Ideal.span {F₂} ⊔ scaleUniformizer ϖ J'`, then `resPolyHom R F₁ = resPolyHom R F₂` and
`F₂ - F₁ ∈ scaleUniformizer ϖ J'`. -/
theorem childSpanSup_inj {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) {J' : Ideal R[X]}
    {F₁ F₂ : R[X]} (hF₁ : F₁ ∈ J') (_hF₂ : F₂ ∈ J')
    (hmon₁ : (resPolyHom R F₁).Monic) (hmon₂ : (resPolyHom R F₂).Monic)
    (heq : Ideal.span {F₁} ⊔ scaleUniformizer ϖ J' =
      Ideal.span {F₂} ⊔ scaleUniformizer ϖ J') :
    resPolyHom R F₁ = resPolyHom R F₂ ∧ F₂ - F₁ ∈ scaleUniformizer ϖ J' := by
  have hscale0 : Ideal.map (resPolyHom R) (scaleUniformizer ϖ J') = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, ker_resPolyHom_eq_span_C hϖ]
    exact scaleUniformizer_le_span ϖ J'
  have hspan_res :
      Ideal.span {resPolyHom R F₁} = Ideal.span {resPolyHom R F₂} := by
    have hmap := congrArg (Ideal.map (resPolyHom R)) heq
    rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, hscale0, sup_bot_eq, sup_bot_eq] at hmap
    exact hmap
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_res
  have hu_deg0 : (u : (IsLocalRing.ResidueField R)[X]).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu_mon : (u : (IsLocalRing.ResidueField R)[X]).Monic := by
    rw [Polynomial.Monic.def]
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [Polynomial.leadingCoeff_mul, hmon₁.leadingCoeff, hmon₂.leadingCoeff, one_mul] at hlc
    exact hlc
  have hu1 : (u : (IsLocalRing.ResidueField R)[X]) = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero hu_mon hu_deg0
  rw [hu1, mul_one] at hu
  refine ⟨hu, ?_⟩
  have hF₂_mem : F₂ ∈ Ideal.span {F₁} ⊔ scaleUniformizer ϖ J' := by
    rw [heq]; exact Submodule.mem_sup_left (Ideal.subset_span rfl)
  rw [Submodule.mem_sup] at hF₂_mem
  rcases hF₂_mem with ⟨p_part, hp, s_part, hs, hsum⟩
  rw [Ideal.mem_span_singleton] at hp
  rcases hp with ⟨Q, rfl⟩
  rw [mem_scaleUniformizer_iff] at hs
  rcases hs with ⟨j', hj'J', rfl⟩
  have hCϖ_res : resPolyHom R (C ϖ) = 0 := by
    rw [← RingHom.mem_ker, ker_resPolyHom_eq_span_C hϖ]
    exact Ideal.subset_span rfl
  have hres := congrArg (resPolyHom R) hsum
  rw [map_add, map_mul, map_mul, hCϖ_res, zero_mul, add_zero, ← hu] at hres
  have hQ1_res : resPolyHom R (Q - 1) = 0 := by
    rw [map_sub, map_one]
    apply mul_left_cancel₀ hmon₁.ne_zero
    rw [mul_sub, mul_one, mul_zero, hres, sub_self]
  have hQ1_span : Q - 1 ∈ Ideal.span {C ϖ} := by
    rw [← ker_resPolyHom_eq_span_C hϖ]; exact hQ1_res
  rw [Ideal.mem_span_singleton] at hQ1_span
  rcases hQ1_span with ⟨H, hH⟩
  rw [mem_scaleUniformizer_iff]
  refine ⟨F₁ * H + j', J'.add_mem (J'.mul_mem_right H hF₁) hj'J', ?_⟩
  have hQ_eq : Q = 1 + C ϖ * H := by linear_combination hH
  calc
    F₂ - F₁ = (F₁ * Q + C ϖ * j') - F₁ := by rw [hsum]
    _ = F₁ * (1 + C ϖ * H) + C ϖ * j' - F₁ := by rw [hQ_eq]
    _ = C ϖ * (F₁ * H + j') := by ring

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
