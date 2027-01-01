-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.LocalPolynomialIdeals
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Finite-colength monogenic ideal counts: polynomial quotient comparison, colon decomposition, quotient-fiber pullback, and reduced coefficient averages. -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open Polynomial
open TruthMines.Core.NumberTheory.Arith.Local
open scoped BigOperators Classical Polynomial

/-! ### 1. Identification of `MonogenicOrder` with `R[X] ⧸ (P_{a,c})` & Uniformizer Scaling -/

/-- Exact rewriting of `localIdealCount R n a c k` as the number of ideals `J ◁ R[X]` containing
`steinbergCharPoly n a c` of quotient cardinality `q ^ k`. -/
theorem localIdealCount_eq_polyIdeal_card {R : Type*} [CommRing R] [IsLocalRing R]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) (k : ℕ) :
    localIdealCount R n a c k =
      Nat.card {J : Ideal R[X] //
        steinbergCharPoly n a c ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k} := by
  unfold localIdealCount MonogenicOrder
  let P := steinbergCharPoly n a c
  change Nat.card {I : Ideal (R[X] ⧸ Ideal.span {P}) //
      Nat.card ((R[X] ⧸ Ideal.span {P}) ⧸ I) = (residueCard R) ^ k} = _
  have h2 := Nat.card_congr
    (idealAboveCardEquivQuotIdeal (Ideal.span {P}) ((residueCard R) ^ k)).symm
  rw [h2]
  refine Nat.card_congr
    { toFun := fun J => ⟨J.1, ⟨J.2.1 (Ideal.subset_span rfl), J.2.2⟩⟩
      invFun := fun J => ⟨J.1, ⟨by rw [Ideal.span_singleton_le_iff_mem]; exact J.2.1, J.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The scaled ideal `C ϖ · J' = {C ϖ * h | h ∈ J'}` inside `R[X]`. -/
def scaleUniformizer {R : Type*} [CommRing R] (ϖ : R) (J' : Ideal R[X]) : Ideal R[X] :=
  Ideal.span {C ϖ} * J'

@[simp]
theorem mem_scaleUniformizer_iff {R : Type*} [CommRing R] {ϖ : R} {J' : Ideal R[X]} {g : R[X]} :
    g ∈ scaleUniformizer ϖ J' ↔ ∃ h ∈ J', g = C ϖ * h := by
  rw [scaleUniformizer, Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨h, hh, heq⟩
    exact ⟨h, hh, heq.symm⟩
  · rintro ⟨h, hh, heq⟩
    exact ⟨h, hh, heq.symm⟩

theorem scaleUniformizer_le_self {R : Type*} [CommRing R] (ϖ : R) (J' : Ideal R[X]) :
    scaleUniformizer ϖ J' ≤ J' := Ideal.mul_le_right

theorem scaleUniformizer_le_span {R : Type*} [CommRing R] (ϖ : R) (J' : Ideal R[X]) :
    scaleUniformizer ϖ J' ≤ Ideal.span {C ϖ} := Ideal.mul_le_left

/-! ### 2. Piece 1 (`monicDeg J = P.natDegree`): Exact `: ϖ` Colon Bijection -/

/-- If `J ◁ R[X]` contains a monic polynomial `P` of degree `n`, has `|R[X] ⧸ J| = q ^ k`, and
satisfies `monicDeg J = n`, then `n ≤ k`, `|R[X] ⧸ (J : ϖ)| = q ^ (k - n)`, and
`J = (P) ⊔ C ϖ · (J : ϖ)`. -/
theorem eq_span_sup_scale_colon_of_monicDeg_eq {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {P : R[X]} (hP : P.Monic) {J : Ideal R[X]} {k : ℕ}
    (hPJ : P ∈ J) (hcard : Nat.card (R[X] ⧸ J) = (residueCard R) ^ k)
    (hdeg : monicDeg J = P.natDegree) :
    P.natDegree ≤ k ∧
      Nat.card (R[X] ⧸ colonUniformizer ϖ J) = (residueCard R) ^ (k - P.natDegree) ∧
      J = Ideal.span {P} ⊔ scaleUniformizer ϖ (colonUniformizer ϖ J) := by
  let n := P.natDegree
  have hq1 : 1 < residueCard R := residueCard_one_lt R
  have hq_pos : 0 < residueCard R := residueCard_pos R
  have hfin : Finite (R[X] ⧸ J) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hq_pos k).ne')
  have hcolon_eq := card_quot_eq_pow_monicDeg_mul_colon hϖ hfin
  rw [hcard, hdeg] at hcolon_eq
  have hcolon_pos : 0 < Nat.card (R[X] ⧸ colonUniformizer ϖ J) := by
    by_contra h0
    have hz : Nat.card (R[X] ⧸ colonUniformizer ϖ J) = 0 := by omega
    rw [hz, mul_zero] at hcolon_eq
    exact (pow_pos hq_pos k).ne' hcolon_eq
  have hnk : n ≤ k := by
    by_contra hlt
    have hpow_lt : (residueCard R) ^ k < (residueCard R) ^ P.natDegree :=
      Nat.pow_lt_pow_right hq1 (by dsimp only [n] at hlt; omega)
    have hle_mul : (residueCard R) ^ P.natDegree ≤
        (residueCard R) ^ P.natDegree * Nat.card (R[X] ⧸ colonUniformizer ϖ J) :=
      Nat.le_mul_of_pos_right _ hcolon_pos
    omega
  have hcolon_card : Nat.card (R[X] ⧸ colonUniformizer ϖ J) = (residueCard R) ^ (k - n) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq_pos n)
    rw [← hcolon_eq, ← pow_add, Nat.add_sub_of_le hnk]
  refine ⟨hnk, hcolon_card, le_antisymm ?_ ?_⟩
  · -- First show `resIdeal J = Ideal.span {resPolyHom R P}`
    obtain ⟨_, gbar, hgbar_mon, hgbar_deg, hgbar_span⟩ := exists_monic_resIdeal_gen hfin
    have hP_res_mon : (resPolyHom R P).Monic := hP.map (IsLocalRing.residue R)
    have hP_res_deg : (resPolyHom R P).natDegree = n := hP.natDegree_map (IsLocalRing.residue R)
    have hP_res_mem : resPolyHom R P ∈ Ideal.span {gbar} := by
      rw [← hgbar_span]; exact Ideal.mem_map_of_mem (resPolyHom R) hPJ
    rw [Ideal.mem_span_singleton] at hP_res_mem
    rcases hP_res_mem with ⟨qbar, hqbar⟩
    have hqbar_ne : qbar ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hqbar; exact hP_res_mon.ne_zero hqbar
    have hdeg_sum : (resPolyHom R P).natDegree = gbar.natDegree + qbar.natDegree := by
      rw [hqbar, Polynomial.natDegree_mul hgbar_mon.ne_zero hqbar_ne]
    have hqbar_deg0 : qbar.natDegree = 0 := by
      rw [hP_res_deg, hgbar_deg, hdeg] at hdeg_sum
      omega
    have hqbar_mon : qbar.Monic := by
      rw [Polynomial.Monic.def]
      have hlc := congrArg Polynomial.leadingCoeff hqbar
      rw [hP_res_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hgbar_mon.leadingCoeff,
        one_mul] at hlc
      exact hlc.symm
    have hqbar1 : qbar = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqbar_mon hqbar_deg0
    rw [hqbar1, mul_one] at hqbar
    have hres_eq : resIdeal J = Ideal.span {resPolyHom R P} := by
      rw [hgbar_span, hqbar]
    -- Now divide any `f ∈ J` by monic `P`
    intro f hfJ
    have hdiv := Polynomial.modByMonic_add_div f P
    have hrem_J : f %ₘ P ∈ J := by
      have heq_rem : f %ₘ P = f - P * (f /ₘ P) := by linear_combination hdiv
      rw [heq_rem]
      exact J.sub_mem hfJ (J.mul_mem_right _ hPJ)
    have hrem_res0 : resPolyHom R (f %ₘ P) = 0 := by
      by_contra hne0
      have hmem_res : resPolyHom R (f %ₘ P) ∈ Ideal.span {resPolyHom R P} := by
        rw [← hres_eq]; exact Ideal.mem_map_of_mem (resPolyHom R) hrem_J
      rw [Ideal.mem_span_singleton] at hmem_res
      have hdeg_le := Polynomial.natDegree_le_of_dvd hmem_res hne0
      have hrem_ne : f %ₘ P ≠ 0 := fun h0 => hne0 (by rw [h0, map_zero])
      have hlt_deg := Polynomial.degree_modByMonic_lt f hP
      rw [Polynomial.degree_eq_natDegree hrem_ne, Polynomial.degree_eq_natDegree hP.ne_zero] at hlt_deg
      have hnat_lt : (f %ₘ P).natDegree < n := Nat.cast_lt.mp hlt_deg
      have hmap_le : (resPolyHom R (f %ₘ P)).natDegree ≤ (f %ₘ P).natDegree := by
        unfold resPolyHom
        rw [Polynomial.coe_mapRingHom]
        exact Polynomial.natDegree_map_le
      omega
    have hrem_ker : f %ₘ P ∈ Ideal.span {C ϖ} := by
      rw [← ker_resPolyHom_eq_span_C hϖ]; exact hrem_res0
    rw [Ideal.mem_span_singleton] at hrem_ker
    rcases hrem_ker with ⟨h, hh⟩
    have hh_colon : h ∈ colonUniformizer ϖ J := by
      rw [mem_colonUniformizer_iff, ← hh]
      exact hrem_J
    have hrem_scale : f %ₘ P ∈ scaleUniformizer ϖ (colonUniformizer ϖ J) :=
      mem_scaleUniformizer_iff.mpr ⟨h, hh_colon, hh⟩
    have hquot_span : P * (f /ₘ P) ∈ Ideal.span {P} :=
      Ideal.mem_span_singleton.mpr ⟨f /ₘ P, rfl⟩
    rw [← hdiv, add_comm]
    exact Submodule.add_mem_sup hquot_span hrem_scale
  · refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]; exact hPJ
    · intro f hf
      obtain ⟨h, hh, rfl⟩ := mem_scaleUniformizer_iff.mp hf
      exact mem_colonUniformizer_iff.mp hh

/-- Span-and-scale reconstruction for any generator whose residue polynomial is monic.
The quotient cardinality and monic degree depend on the residue degree; monicity of
the original lift is not required. -/
theorem span_sup_scale_properties_of_res_monic {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {P : R[X]} (hP_res_mon : (resPolyHom R P).Monic) {J' : Ideal R[X]} {m : ℕ}
    (hPJ' : P ∈ J') (hcard' : Nat.card (R[X] ⧸ J') = (residueCard R) ^ m) :
    let J := Ideal.span {P} ⊔ scaleUniformizer ϖ J'
    P ∈ J ∧
      colonUniformizer ϖ J = J' ∧
      Nat.card (R[X] ⧸ J) = (residueCard R) ^ (m + (resPolyHom R P).natDegree) ∧
      monicDeg J = (resPolyHom R P).natDegree := by
  let J := Ideal.span {P} ⊔ scaleUniformizer ϖ J'
  have hPJ : P ∈ J := Submodule.mem_sup_left (Ideal.subset_span rfl)
  have hcolon : colonUniformizer ϖ J = J' := by
    apply le_antisymm
    · intro f hf
      rw [mem_colonUniformizer_iff] at hf
      change C ϖ * f ∈ Ideal.span {P} ⊔ scaleUniformizer ϖ J' at hf
      rw [Submodule.mem_sup] at hf
      rcases hf with ⟨p_part, hp, s_part, hs, hsum⟩
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨Q, rfl⟩
      rcases mem_scaleUniformizer_iff.mp hs with ⟨h, hhJ', rfl⟩
      -- Apply `resPolyHom R` to `(P * Q) + C ϖ * h = C ϖ * f`
      have hres0 : resPolyHom R (P * Q + C ϖ * h) = resPolyHom R (C ϖ * f) :=
        congrArg (resPolyHom R) hsum
      have hCϖ0 : resPolyHom R (C ϖ) = 0 := by
        rw [← RingHom.mem_ker, ker_resPolyHom_eq_span_C hϖ]
        exact Ideal.subset_span rfl
      rw [map_add, map_mul, map_mul, map_mul, hCϖ0, zero_mul, zero_mul, add_zero] at hres0
      have hP_res_ne : resPolyHom R P ≠ 0 := hP_res_mon.ne_zero
      have hQ_res0 : resPolyHom R Q = 0 :=
        (mul_eq_zero.mp hres0).resolve_left hP_res_ne
      have hQ_span : Q ∈ Ideal.span {C ϖ} := by
        rw [← ker_resPolyHom_eq_span_C hϖ]; exact hQ_res0
      rw [Ideal.mem_span_singleton] at hQ_span
      rcases hQ_span with ⟨Q', rfl⟩
      have hC_ne : (C ϖ : R[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hϖ.ne_zero
      have hf_eq : f = P * Q' + h := by
        apply mul_left_cancel₀ hC_ne
        calc
          C ϖ * f = P * (C ϖ * Q') + C ϖ * h := hsum.symm
          _ = C ϖ * (P * Q' + h) := by ring
      rw [hf_eq]
      exact J'.add_mem (J'.mul_mem_right Q' hPJ') hhJ'
    · intro h hhJ'
      rw [mem_colonUniformizer_iff]
      exact Submodule.mem_sup_right (mem_scaleUniformizer_iff.mpr ⟨h, hhJ', rfl⟩)
  have hres_J : resIdeal J = Ideal.span {resPolyHom R P} := by
    unfold resIdeal
    dsimp only [J]
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    have hscale0 : Ideal.map (resPolyHom R) (scaleUniformizer ϖ J') = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, ker_resPolyHom_eq_span_C hϖ]
      exact scaleUniformizer_le_span ϖ J'
    rw [hscale0, sup_bot_eq]
  -- Compute `Nat.card (R[X] ⧸ J)` via Lagrange on `W = Ideal.map (mk J) (J ⊔ Ideal.span {C ϖ})`
  let M := R[X] ⧸ J
  let W : Ideal M := Ideal.map (Ideal.Quotient.mk J) (J ⊔ Ideal.span {C ϖ})
  have hle : J ≤ J ⊔ Ideal.span {C ϖ} := le_sup_left
  have hMW_card : Nat.card (M ⧸ W) = (residueCard R) ^ (resPolyHom R P).natDegree := by
    have heq1 := DoubleQuot.quotQuotEquivQuotOfLE hle
    have heq2 := quotSupUniformizerEquivResQuot hϖ J
    have hcard_res :
        Nat.card ((IsLocalRing.ResidueField R)[X] ⧸ resIdeal J) =
          (residueCard R) ^ (resPolyHom R P).natDegree := by
      rw [hres_J, card_quot_monic_span hP_res_mon]
      rfl
    exact (Nat.card_congr (heq1.trans heq2).toEquiv).trans hcard_res
  have hW_card : Nat.card W = (residueCard R) ^ m := by
    rw [Nat.card_congr (colonUniformizerQuotEquivImage ϖ J).symm, hcolon, hcard']
  have hM_card : Nat.card (R[X] ⧸ J) = (residueCard R) ^ (m + (resPolyHom R P).natDegree) := by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W.toAddSubgroup
    have hq_eq : Nat.card (M ⧸ W.toAddSubgroup) = Nat.card (M ⧸ W) := rfl
    have hw_eq : Nat.card W.toAddSubgroup = Nat.card W := rfl
    rw [hlag, hq_eq, hw_eq, hMW_card, hW_card, ← pow_add, add_comm]
  have hfin_J : Finite (R[X] ⧸ J) :=
    Nat.finite_of_card_ne_zero (by
      rw [hM_card]; exact (pow_pos (residueCard_pos R) _).ne')
  have hdeg_J : monicDeg J = (resPolyHom R P).natDegree := by
    have h1 := card_resQuot_eq_pow_monicDeg hfin_J
    rw [hres_J, card_quot_monic_span hP_res_mon] at h1
    exact Nat.pow_right_injective (residueCard_one_lt R) h1.symm
  exact ⟨hPJ, hcolon, hM_card, hdeg_J⟩

/-- Converse of `eq_span_sup_scale_colon_of_monicDeg_eq`: for any `J' ◁ R[X]` containing monic `P`
with `|R[X] ⧸ J'| = q ^ m`, `J = (P) ⊔ C ϖ · J'` satisfies `(J : ϖ) = J'`,
`|R[X] ⧸ J| = q ^ (m + P.natDegree)`, and `monicDeg J = P.natDegree`. -/
theorem span_sup_scale_properties {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {P : R[X]} (hP : P.Monic) {J' : Ideal R[X]} {m : ℕ}
    (hPJ' : P ∈ J') (hcard' : Nat.card (R[X] ⧸ J') = (residueCard R) ^ m) :
    let J := Ideal.span {P} ⊔ scaleUniformizer ϖ J'
    P ∈ J ∧
      colonUniformizer ϖ J = J' ∧
      Nat.card (R[X] ⧸ J) = (residueCard R) ^ (m + P.natDegree) ∧
      monicDeg J = P.natDegree := by
  have hdegree : (resPolyHom R P).natDegree = P.natDegree :=
    hP.natDegree_map (IsLocalRing.residue R)
  simpa only [hdegree] using
    (span_sup_scale_properties_of_res_monic hϖ (hP.map (IsLocalRing.residue R)) hPJ' hcard')

/-- Exact cardinality split of `{J ◁ R[X] : P ∈ J ∧ |R[X] ⧸ J| = q ^ k}` into
`monicDeg J ≤ P.natDegree - 1` and `monicDeg J = P.natDegree` (bijective with `k - P.natDegree`). -/
theorem polyIdealCard_monic_split {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {P : R[X]} (hP : P.Monic) (hn1 : 1 ≤ P.natDegree) (k : ℕ) :
    Nat.card {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k} =
      Nat.card {J : Ideal R[X] //
          P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J ≤ P.natDegree - 1} +
        if P.natDegree ≤ k then
          Nat.card {J' : Ideal R[X] //
            P ∈ J' ∧ Nat.card (R[X] ⧸ J') = (residueCard R) ^ (k - P.natDegree)}
        else 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let n := P.natDegree
  have hfin_all : ∀ m : ℕ,
      Finite {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ m} := by
    intro m
    have := finite_polyIdeals_of_card_monicDeg (R := R) m n
    let embM : {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ m} →
        {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = (residueCard R) ^ m ∧ monicDeg J ≤ n} :=
      fun J =>
        ⟨J.1, ⟨J.2.2, by
          have hfinJ : Finite (R[X] ⧸ J.1) :=
            Nat.finite_of_card_ne_zero (by rw [J.2.2]; exact (pow_pos (residueCard_pos R) m).ne')
          exact monicDeg_le_of_monic_mem hfinJ J.2.1 hP⟩⟩
    refine Finite.of_injective embM ?_
    intro x y h
    have h1 := congrArg Subtype.val h
    exact Subtype.ext h1
  have := hfin_all k
  -- Partition `{J // P ∈ J ∧ card = q ^ k}` by `monicDeg J ≤ n - 1` vs `monicDeg J = n`
  let S_le := {J : Ideal R[X] //
    P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J ≤ n - 1}
  let S_eq := {J : Ideal R[X] //
    P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J = n}
  have hequiv_sum :
      {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k} ≃ (S_le ⊕ S_eq) :=
    { toFun := fun J =>
        if hle : monicDeg J.1 ≤ n - 1 then
          Sum.inl ⟨J.1, ⟨J.2.1, J.2.2, hle⟩⟩
        else
          Sum.inr ⟨J.1, ⟨J.2.1, J.2.2, by
            have hfinJ : Finite (R[X] ⧸ J.1) :=
              Nat.finite_of_card_ne_zero (by rw [J.2.2]; exact (pow_pos (residueCard_pos R) k).ne')
            have h1 := monicDeg_le_of_monic_mem hfinJ J.2.1 hP
            omega⟩⟩
      invFun := fun s =>
        match s with
        | Sum.inl J => ⟨J.1, ⟨J.2.1, J.2.2.1⟩⟩
        | Sum.inr J => ⟨J.1, ⟨J.2.1, J.2.2.1⟩⟩
      left_inv := fun J => by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun s => by
        rcases s with J | J
        · dsimp only
          split_ifs with h
          · rfl
          · exact (h J.2.2.2).elim
        · dsimp only
          have hnot : ¬ monicDeg J.1 ≤ n - 1 := by have := J.2.2.2; omega
          by_cases hle : monicDeg J.1 ≤ n - 1
          · exact (hnot hle).elim
          · simp [hle] }
  let embLe : S_le → {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k} :=
    fun J => ⟨J.1, ⟨J.2.1, J.2.2.1⟩⟩
  have : Finite S_le := Finite.of_injective embLe (by
    intro x y h; have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  let embEq : S_eq → {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k} :=
    fun J => ⟨J.1, ⟨J.2.1, J.2.2.1⟩⟩
  have : Finite S_eq := Finite.of_injective embEq (by
    intro x y h; have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  rw [Nat.card_congr hequiv_sum, Nat.card_sum]
  congr 1
  split_ifs with hnk
  · refine Nat.card_congr
      { toFun := fun J =>
          ⟨colonUniformizer ϖ J.1,
            ⟨le_colonUniformizer ϖ J.1 J.2.1,
              (eq_span_sup_scale_colon_of_monicDeg_eq hϖ hP J.2.1 J.2.2.1 J.2.2.2).2.1⟩⟩
        invFun := fun J' =>
          let hprops := span_sup_scale_properties hϖ hP J'.2.1 J'.2.2
          ⟨Ideal.span {P} ⊔ scaleUniformizer ϖ J'.1,
            ⟨hprops.1, by simpa [n, Nat.sub_add_cancel hnk] using hprops.2.2.1, hprops.2.2.2⟩⟩
        left_inv := fun J => by
          apply Subtype.ext
          exact (eq_span_sup_scale_colon_of_monicDeg_eq hϖ hP J.2.1 J.2.2.1 J.2.2.2).2.2.symm
        right_inv := fun J' => by
          apply Subtype.ext
          exact (span_sup_scale_properties hϖ hP J'.2.1 J'.2.2).2.1 }
  · have hEmpty : IsEmpty S_eq :=
      ⟨fun J => hnk (eq_span_sup_scale_colon_of_monicDeg_eq hϖ hP J.2.1 J.2.2.1 J.2.2.2).1⟩
    exact @Nat.card_of_isEmpty S_eq hEmpty

/-! ### 3. Quotient Fiber Pullback and Reduced Coefficient Average -/

/-- Summing a function of `Fin m → (R ⧸ 𝔪_R ^ k)` pulled back along the canonical surjection
`(R ⧸ 𝔪_R ^ K) → (R ⧸ 𝔪_R ^ k)` (`k ≤ K`) multiplies the sum by `q ^ (m * (K - k))`. -/
theorem sum_pullback_quot_maxIdeal_pow {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (m : ℕ) {k K : ℕ} (hkK : k ≤ K)
    (F : (Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k)) → ℂ) :
    let factorHom := Ideal.Quotient.factor (Ideal.pow_le_pow_right hkK :
      (IsLocalRing.maximalIdeal R) ^ K ≤ (IsLocalRing.maximalIdeal R) ^ k)
    letI : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ K) := Fintype.ofFinite _
    letI : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) := Fintype.ofFinite _
    (∑ α : Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ K), F (fun i => factorHom (α i))) =
      ((residueCard R : ℂ) ^ (m * (K - k))) *
        (∑ β : Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k), F β) := by
  intro factorHom
  let _ : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ K) := Fintype.ofFinite _
  let _ : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) := Fintype.ofFinite _
  let πm : (Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ K)) →+
      (Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k)) :=
    { toFun := fun α i => factorHom (α i)
      map_zero' := by funext i; exact map_zero factorHom
      map_add' := fun α₁ α₂ => by funext i; exact map_add factorHom (α₁ i) (α₂ i) }
  have hπ_surj : Function.Surjective πm := by
    intro β
    have hfac_surj : Function.Surjective factorHom :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right hkK)
    choose g hg using fun i => hfac_surj (β i)
    exact ⟨g, funext hg⟩
  have hker_card : Fintype.card {α : Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ K) // πm α = 0} =
      (residueCard R) ^ (m * (K - k)) := by
    rw [← Nat.card_eq_fintype_card]
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup πm.ker
    have hdom : Nat.card (Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ K)) =
        (residueCard R) ^ (m * K) := by
      rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        card_quot_maxIdeal_pow R K, ← pow_mul, mul_comm]
    have hcod : Nat.card ((Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ K)) ⧸ πm.ker) =
        (residueCard R) ^ (m * k) := by
      have hiso := QuotientAddGroup.quotientKerEquivOfSurjective πm hπ_surj
      rw [Nat.card_congr hiso.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, card_quot_maxIdeal_pow R k, ← pow_mul, mul_comm]
    rw [hdom, hcod] at hlag
    have hker_eq : Nat.card πm.ker = (residueCard R) ^ (m * (K - k)) := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (residueCard_pos R) (m * k))
      rw [← hlag, ← pow_add, ← mul_add, Nat.add_sub_of_le hkK]
    exact hker_eq
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α => πm α)
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hsum_const :
      (∑ α ∈ Finset.univ.filter (fun α => πm α = β), F (fun i => factorHom (α i))) =
        ((Finset.univ.filter (fun α => πm α = β)).card : ℂ) * F β := by
    calc
      (∑ α ∈ Finset.univ.filter (fun α => πm α = β), F (fun i => factorHom (α i)))
        = ∑ _α ∈ Finset.univ.filter (fun α => πm α = β), F β :=
            Finset.sum_congr rfl (fun α hα => congrArg F (Finset.mem_filter.mp hα).2)
      _ = ((Finset.univ.filter (fun α => πm α = β)).card : ℂ) * F β := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_const]
  congr 1
  obtain ⟨α₀, hα₀⟩ := hπ_surj β
  have hcard_fib :
      (Finset.univ.filter (fun α => πm α = β)).card =
        Fintype.card {α // πm α = 0} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun α => ⟨α.1 - α₀, by
          have h1 : πm α.1 = β := (Finset.mem_filter.mp α.2).2
          rw [map_sub, h1, hα₀, sub_self]⟩
        invFun := fun z => ⟨z.1 + α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, z.2, zero_add, hα₀]⟩⟩
        left_inv := fun α => Subtype.ext (sub_add_cancel α.1 α₀)
        right_inv := fun z => Subtype.ext (add_sub_cancel_right z.1 α₀) }
  rw [hcard_fib, hker_card]
  push_cast
  rfl

/-- Normalized residue-class average of the reduced local ideal coefficient. -/
def averagedLocalReducedIdealCoeff (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (n : ℕ) (c : R)
    (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R) (k : ℕ) : ℂ :=
  (((residueCard R : ℂ) ^ ((n - 1) * k))⁻¹) *
    ∑' α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      (localReducedIdealCoeff R n (fun i => rep k (α i)) c k : ℂ)

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
