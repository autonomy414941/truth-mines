-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.ColonChildLifts
import Mathlib.RingTheory.Polynomial.Basic

/-! # Finite colon-child fiber bijection and exact jump and flat counts -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open TruthMines.Core.NumberTheory.Arith.Local
open Polynomial
open scoped BigOperators Classical Polynomial

/-! ### 4. The `: ϖ` Child Fiber Bijection & Two-State Fiber Counts -/

private lemma card_maxIdeal_pow_step_quot {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (m : ℕ) :
    Nat.card (Ideal.map (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ (m + 1)))
      ((IsLocalRing.maximalIdeal R) ^ m)) = residueCard R := by
  let I1 := (IsLocalRing.maximalIdeal R) ^ (m + 1)
  let I0 := (IsLocalRing.maximalIdeal R) ^ m
  have hle : I1 ≤ I0 := Ideal.pow_le_pow_right (Nat.le_succ m)
  let W0 : Ideal (R ⧸ I1) := Ideal.map (Ideal.Quotient.mk I1) I0
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W0.toAddSubgroup
  have hquot : Nat.card ((R ⧸ I1) ⧸ W0.toAddSubgroup) = (residueCard R) ^ m := by
    have heq : Nat.card ((R ⧸ I1) ⧸ W0.toAddSubgroup) = Nat.card ((R ⧸ I1) ⧸ W0) := rfl
    rw [heq, Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hle).toEquiv,
      card_quot_maxIdeal_pow R m]
  rw [card_quot_maxIdeal_pow R (m + 1), hquot, pow_succ] at hlag
  have hW_eq : Nat.card W0.toAddSubgroup = Nat.card W0 := rfl
  rw [hW_eq] at hlag
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (residueCard_pos R) m) hlag.symm

private def childFromQuot {R : Type*} [CommRing R] (ϖ : R) (J' : Ideal R[X])
    (v : R[X] ⧸ scaleUniformizer ϖ J') : Ideal R[X] :=
  Ideal.comap (Ideal.Quotient.mk (scaleUniformizer ϖ J')) (Ideal.span {v})

private lemma childFromQuot_mk {R : Type*} [CommRing R] (ϖ : R) (J' : Ideal R[X]) (F : R[X]) :
    childFromQuot ϖ J' (Ideal.Quotient.mk (scaleUniformizer ϖ J') F) =
      Ideal.span {F} ⊔ scaleUniformizer ϖ J' := by
  ext g
  change Ideal.Quotient.mk (scaleUniformizer ϖ J') g ∈
    Ideal.span {Ideal.Quotient.mk (scaleUniformizer ϖ J') F} ↔ _
  constructor
  · rw [Ideal.mem_span_singleton]
    rintro ⟨qbar, hq⟩
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective qbar
    rw [← map_mul, Ideal.Quotient.eq] at hq
    refine Submodule.mem_sup.mpr
      ⟨F * Q, Ideal.mem_span_singleton.mpr ⟨Q, rfl⟩, g - F * Q, hq, by ring⟩
  · rw [Submodule.mem_sup]
    rintro ⟨p, hp, s, hs, rfl⟩
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨Q, rfl⟩
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hs, add_zero]
    exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ Q, rfl⟩

/-- Both Jump (`constVal J = constVal J' + 1`) and Flat (`constVal J = constVal J'`) `: ϖ` child
fiber cardinalities over a fixed finite-colength parent ideal `J' ◁ R[X]` with
`monicDeg J' ≤ D` (`1 ≤ D`). -/
theorem childFiberCard_jump_and_flat {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {J' : Ideal R[X]} {k' D : ℕ}
    (hD : 1 ≤ D) (hcard' : Nat.card (R[X] ⧸ J') = (residueCard R) ^ k')
    (hr : monicDeg J' ≤ D) :
    (Nat.card {J : Ideal R[X] //
        Nat.card (R[X] ⧸ J) = (residueCard R) ^ (k' + D) ∧
          monicDeg J = D ∧ colonUniformizer ϖ J = J' ∧
          constVal J = constVal J' + 1} =
      if constVal J' = constVal (colonUniformizer ϖ J') + 1 ∨ monicDeg J' < D then
        (residueCard R) ^ (D - 1)
      else 0) ∧
    (Nat.card {J : Ideal R[X] //
        Nat.card (R[X] ⧸ J) = (residueCard R) ^ (k' + D) ∧
          monicDeg J = D ∧ colonUniformizer ϖ J = J' ∧
          constVal J = constVal J'} =
      if constVal J' = constVal (colonUniformizer ϖ J') + 1 ∨ monicDeg J' < D then
        (residueCard R - 1) * (residueCard R) ^ (D - 1)
      else (residueCard R) ^ D) := by
  let q := residueCard R
  have hq1 : 1 < q := by unfold q residueCard; exact Finite.one_lt_card
  have hq_pos : 0 < q := by omega
  have hfin' : Finite (R[X] ⧸ J') :=
    Nat.finite_of_card_ne_zero (by rw [hcard']; exact (pow_pos hq_pos k').ne')
  obtain ⟨_, gbar, hgbar_mon, hgbar_deg, hgbar_span⟩ := exists_monic_resIdeal_gen hfin'
  let r := monicDeg J'
  let m' := constVal J'
  let m'' := constVal (colonUniformizer ϖ J')
  have hprops' := colonUniformizer_props_of_card hϖ hcard'
  let S := scaleUniformizer ϖ J'
  let V : Ideal (R[X] ⧸ S) := Ideal.map (Ideal.Quotient.mk S) J'
  have hmk_V : ∀ f : R[X], Ideal.Quotient.mk S f ∈ V ↔ f ∈ J' := by
    intro f
    change f ∈ Ideal.comap (Ideal.Quotient.mk S) (Ideal.map (Ideal.Quotient.mk S) J') ↔ f ∈ J'
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr (scaleUniformizer_le_self ϖ J')]
  let π_res : (R[X] ⧸ S) →+* (IsLocalRing.ResidueField R)[X] :=
    Ideal.Quotient.lift S (resPolyHom R) (fun f hf => by
      rw [← RingHom.mem_ker, ker_resPolyHom_eq_span_C hϖ]
      exact scaleUniformizer_le_span ϖ J' hf)
  let I_m1 : Ideal R := (IsLocalRing.maximalIdeal R) ^ (m' + 1)
  let I_m0 : Ideal R := (IsLocalRing.maximalIdeal R) ^ m'
  let ε₀ : (R[X] ⧸ S) →+* (R ⧸ I_m1) :=
    Ideal.Quotient.lift S ((Ideal.Quotient.mk I_m1).comp (Polynomial.evalRingHom 0))
      (fun f hf => by
        change Ideal.Quotient.mk I_m1 (f.eval 0) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        dsimp only [I_m1, m']
        rw [← evalZeroIdeal_scaleUniformizer hϖ hcard']
        exact mem_evalZeroIdeal_iff.mpr ⟨f, hf, rfl⟩)
  let W0 : Ideal (R ⧸ I_m1) := Ideal.map (Ideal.Quotient.mk I_m1) I_m0
  have hW0_card : Nat.card W0 = q := card_maxIdeal_pow_step_quot m'
  have hε_V : ∀ v : V, ε₀ v.1 ∈ W0 := by
    rintro ⟨v, hv⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective v
    have hfJ' : f ∈ J' := (hmk_V f).mp hv
    change Ideal.Quotient.mk I_m1 (f.eval 0) ∈ W0
    refine Ideal.mem_map_of_mem _ ?_
    dsimp only [I_m0, m']
    rw [← (evalZeroIdeal_eq_maxIdeal_pow hcard').1]
    exact mem_evalZeroIdeal_iff.mpr ⟨f, hfJ', rfl⟩
  -- Kernel subgroup `K_ideal = V ⊓ ker π_res` of cardinality `q ^ r`
  let K_ideal : Ideal (R[X] ⧸ S) := V ⊓ RingHom.ker π_res
  have hK_card : Nat.card K_ideal = q ^ r := by
    let U' : Ideal (R[X] ⧸ J') := Ideal.map (Ideal.Quotient.mk J') (colonUniformizer ϖ J')
    have hU'_card : Nat.card U' = q ^ r := by
      have hle_c : J' ≤ colonUniformizer ϖ J' := le_colonUniformizer ϖ J'
      have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup U'.toAddSubgroup
      have hquot : Nat.card ((R[X] ⧸ J') ⧸ U'.toAddSubgroup) = q ^ (k' - r) := by
        have heq : Nat.card ((R[X] ⧸ J') ⧸ U'.toAddSubgroup) =
            Nat.card ((R[X] ⧸ J') ⧸ U') := rfl
        rw [heq, Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hle_c).toEquiv]
        exact hprops'.2.1
      have hU_eq : Nat.card U'.toAddSubgroup = Nat.card U' := rfl
      rw [hcard', hquot, hU_eq] at hlag
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hq_pos (k' - r))
      rw [← hlag, ← pow_add, Nat.sub_add_cancel hprops'.1]
    -- Bijection `(colonUniformizer ϖ J') / J' = U' ≃ K_ideal` via `mk J' h ↦ mk S (C ϖ * h)`
    have hmk_U' : ∀ h : R[X], Ideal.Quotient.mk J' h ∈ U' ↔ h ∈ colonUniformizer ϖ J' := by
      intro h
      change h ∈ Ideal.comap (Ideal.Quotient.mk J') (Ideal.map (Ideal.Quotient.mk J') _) ↔ _
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        sup_eq_left.mpr (le_colonUniformizer ϖ J')]
    let θ_raw : R[X] →+ (R[X] ⧸ S) :=
      { toFun := fun h => Ideal.Quotient.mk S (C ϖ * h)
        map_zero' := by simp
        map_add' := fun a b => by rw [mul_add, map_add] }
    have hθ_ker : ∀ h : R[X], θ_raw h = 0 ↔ h ∈ J' := by
      intro h
      change Ideal.Quotient.mk S (C ϖ * h) = 0 ↔ h ∈ J'
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_scaleUniformizer_iff]
      constructor
      · rintro ⟨j', hj', heq⟩
        have hC_ne : (C ϖ : R[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hϖ.ne_zero
        have hhj : h = j' := mul_left_cancel₀ hC_ne heq
        rwa [hhj]
      · intro hh; exact ⟨h, hh, rfl⟩
    let θ_quot : (R[X] ⧸ J') → (R[X] ⧸ S) :=
      QuotientAddGroup.lift J'.toAddSubgroup θ_raw (fun h hh => (hθ_ker h).mpr hh)
    let θ : U' → K_ideal := fun u =>
      ⟨θ_quot u.1, by
        obtain ⟨h, hmk_eq⟩ := Ideal.Quotient.mk_surjective u.1
        have hh_col : h ∈ colonUniformizer ϖ J' := (hmk_U' h).mp (hmk_eq ▸ u.2)
        have hval : θ_quot u.1 = Ideal.Quotient.mk S (C ϖ * h) := by
          rw [← hmk_eq]; rfl
        rw [hval]
        refine ⟨(hmk_V (C ϖ * h)).mpr (mem_colonUniformizer_iff.mp hh_col), ?_⟩
        change resPolyHom R (C ϖ * h) = 0
        rw [map_mul]
        have h0 : resPolyHom R (C ϖ) = 0 := by
          rw [← RingHom.mem_ker, ker_resPolyHom_eq_span_C hϖ]; exact Ideal.subset_span rfl
        rw [h0, zero_mul]⟩
    have hθ_bij : Function.Bijective θ := by
      refine ⟨?_, ?_⟩
      · intro u₁ u₂ hEq
        apply Subtype.ext
        obtain ⟨h₁, hh₁⟩ := Ideal.Quotient.mk_surjective u₁.1
        obtain ⟨h₂, hh₂⟩ := Ideal.Quotient.mk_surjective u₂.1
        rw [← hh₁, ← hh₂]
        have hval := congrArg Subtype.val hEq
        have hval' : Ideal.Quotient.mk S (C ϖ * h₁) = Ideal.Quotient.mk S (C ϖ * h₂) := by
          change θ_quot u₁.1 = θ_quot u₂.1 at hval
          rw [← hh₁, ← hh₂] at hval
          exact hval
        rw [← sub_eq_zero, ← map_sub, ← mul_sub] at hval'
        rw [Ideal.Quotient.eq]
        exact (hθ_ker (h₁ - h₂)).mp hval'
      · rintro ⟨x, hxV, hx_ker⟩
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hfJ' : f ∈ J' := (hmk_V f).mp hxV
        have hf_res : resPolyHom R f = 0 := hx_ker
        have hf_span : f ∈ Ideal.span {C ϖ} := by
          rw [← ker_resPolyHom_eq_span_C hϖ]; exact hf_res
        rw [Ideal.mem_span_singleton] at hf_span
        rcases hf_span with ⟨h, rfl⟩
        have hh_col : h ∈ colonUniformizer ϖ J' := mem_colonUniformizer_iff.mpr hfJ'
        refine ⟨⟨Ideal.Quotient.mk J' h, (hmk_U' h).mpr hh_col⟩, ?_⟩
        apply Subtype.ext
        rfl
    exact (Nat.card_congr (Equiv.ofBijective θ hθ_bij).symm).trans hU'_card
  have hfinK : Finite K_ideal :=
    Nat.finite_of_card_ne_zero (by rw [hK_card]; exact (pow_pos hq_pos r).ne')
  -- Pick a fixed lift `f₀ ∈ J'` of `gbar`
  have hf₀_exists : ∃ f₀ ∈ J', resPolyHom R f₀ = gbar := by
    have hgbar_mem : gbar ∈ resIdeal J' := by rw [hgbar_span]; exact Ideal.subset_span rfl
    exact (Ideal.mem_map_iff_of_surjective (resPolyHom R) (resPolyHom_surjective R)).mp hgbar_mem
  obtain ⟨f₀, hf₀J', hf₀_res⟩ := hf₀_exists
  -- Bijections between `ChildIdealsJump` / `ChildIdealsFlat` and Sigma-fibers over monic `u`
  let MonicDiff := {u : (IsLocalRing.ResidueField R)[X] // u.Monic ∧ u.natDegree = D - r}
  have : Finite MonicDiff :=
    Finite.of_equiv _ ((Polynomial.monicEquivDegreeLT (R := IsLocalRing.ResidueField R) (D - r)).trans
      (Polynomial.degreeLTEquiv (IsLocalRing.ResidueField R) (D - r)).toEquiv).symm
  let SigmaJump := Σ u : MonicDiff, {v : V // π_res v.1 = u.1 * gbar ∧ ε₀ v.1 = 0}
  let SigmaFlat := Σ u : MonicDiff, {v : V // π_res v.1 = u.1 * gbar ∧ ε₀ v.1 ≠ 0}
  -- Surjectivity helper: every child ideal `J` comes from some `(u, v)`
  have hchild_surj : ∀ J : Ideal R[X],
      Nat.card (R[X] ⧸ J) = q ^ (k' + D) →
      monicDeg J = D →
      colonUniformizer ϖ J = J' →
      ∃ (u : MonicDiff) (v : V),
        π_res v.1 = u.1 * gbar ∧
        childFromQuot ϖ J' v.1 = J ∧
        (constVal J = m' + 1 ↔ ε₀ v.1 = 0) ∧
        (constVal J = m' ↔ ε₀ v.1 ≠ 0) := by
    intro J hJ_card hJ_deg hJ_col
    have hfinJ : Finite (R[X] ⧸ J) :=
      Nat.finite_of_card_ne_zero (by rw [hJ_card]; exact (pow_pos hq_pos _).ne')
    obtain ⟨_, gbarJ, hgJ_mon, hgJ_deg, hgJ_span⟩ := exists_monic_resIdeal_gen hfinJ
    have hJ_le_J' : J ≤ J' := by rw [← hJ_col]; exact le_colonUniformizer ϖ J
    have hgbarJ_mem : gbarJ ∈ Ideal.span {gbar} := by
      rw [← hgbar_span]
      apply Ideal.map_mono hJ_le_J'
      change gbarJ ∈ resIdeal J
      rw [hgJ_span]; exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hgbarJ_mem
    rcases hgbarJ_mem with ⟨ubar, hubar_eq⟩
    rw [mul_comm] at hubar_eq
    have hubar_ne : ubar ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hubar_eq; exact hgJ_mon.ne_zero hubar_eq
    have hubar_deg : ubar.natDegree = D - r := by
      have hd := congrArg Polynomial.natDegree hubar_eq
      rw [hgJ_deg, hJ_deg, Polynomial.natDegree_mul hubar_ne hgbar_mon.ne_zero,
        hgbar_deg] at hd
      dsimp only [r]
      omega
    have hubar_mon : ubar.Monic := by
      rw [Polynomial.Monic.def]
      have hlc := congrArg Polynomial.leadingCoeff hubar_eq
      rw [hgJ_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hgbar_mon.leadingCoeff,
        mul_one] at hlc
      exact hlc.symm
    -- Lift `gbarJ` to `F ∈ J`
    have hgbarJ_mem : gbarJ ∈ resIdeal J := by
      rw [hgJ_span]
      exact Ideal.subset_span rfl
    obtain ⟨F, hFJ, hF_raw⟩ :=
      (Ideal.mem_map_iff_of_surjective (resPolyHom R) (resPolyHom_surjective R)).mp hgbarJ_mem
    have hFJ' : F ∈ J' := hJ_le_J' hFJ
    have hF_mon : (resPolyHom R F).Monic := by rw [hF_raw]; exact hgJ_mon
    have hF_deg : (resPolyHom R F).natDegree = D := by rw [hF_raw, hgJ_deg, hJ_deg]
    have hcprops := childSpanSup_properties hϖ hcard' hFJ' hF_mon hF_deg
    have hS_le_J : S ≤ J := by
      intro f hf
      obtain ⟨h, hhJ', rfl⟩ := mem_scaleUniformizer_iff.mp hf
      rw [← hJ_col, mem_colonUniformizer_iff] at hhJ'
      exact hhJ'
    have hJ0_le_J : Ideal.span {F} ⊔ S ≤ J :=
      sup_le ((Ideal.span_singleton_le_iff_mem J).mpr hFJ) hS_le_J
    have hJ0_eq_J : Ideal.span {F} ⊔ S = J :=
      ideal_eq_of_le_of_card_eq hJ0_le_J (pow_pos hq_pos (k' + D)) hcprops.2.1 hJ_card
    let v : V := ⟨Ideal.Quotient.mk S F, (hmk_V F).mpr hFJ'⟩
    refine ⟨⟨ubar, ⟨hubar_mon, hubar_deg⟩⟩, v, ?_, ?_, ?_, ?_⟩
    · change resPolyHom R F = ubar * gbar
      rw [hF_raw, hubar_eq]
    · dsimp only [v]
      rw [childFromQuot_mk, hJ0_eq_J]
    · have hcv := hcprops.2.2.2
      rw [hJ0_eq_J] at hcv
      have hε_iff : ε₀ v.1 = 0 ↔ F.eval 0 ∈ (IsLocalRing.maximalIdeal R) ^ (constVal J' + 1) := by
        change Ideal.Quotient.mk I_m1 (F.eval 0) = 0 ↔ _
        exact Ideal.Quotient.eq_zero_iff_mem
      rw [hε_iff, hcv]
      dsimp only [m']
      split_ifs with hm1
      · simp [hm1]
      · simp [hm1]
    · have hcv := hcprops.2.2.2
      rw [hJ0_eq_J] at hcv
      have hε_iff : ε₀ v.1 = 0 ↔ F.eval 0 ∈ (IsLocalRing.maximalIdeal R) ^ (constVal J' + 1) := by
        change Ideal.Quotient.mk I_m1 (F.eval 0) = 0 ↔ _
        exact Ideal.Quotient.eq_zero_iff_mem
      rw [ne_eq, hε_iff, hcv]
      dsimp only [m']
      split_ifs with hm1
      · simp [hm1]
      · simp [hm1]
  -- Forward map helper from `(u, v)` to child properties
  have hchild_fwd : ∀ (u : MonicDiff) (v : V),
      π_res v.1 = u.1 * gbar →
      let J := childFromQuot ϖ J' v.1
      Nat.card (R[X] ⧸ J) = q ^ (k' + D) ∧
        monicDeg J = D ∧
        colonUniformizer ϖ J = J' ∧
        (ε₀ v.1 = 0 → constVal J = m' + 1) ∧
        (ε₀ v.1 ≠ 0 → constVal J = m') := by
    intro u v hπ
    obtain ⟨F, hF_mk⟩ := Ideal.Quotient.mk_surjective v.1
    have hFJ' : F ∈ J' := (hmk_V F).mp (hF_mk ▸ v.2)
    have hF_res : resPolyHom R F = u.1 * gbar := by
      change π_res (Ideal.Quotient.mk S F) = u.1 * gbar
      rw [hF_mk]; exact hπ
    have hF_mon : (resPolyHom R F).Monic := by
      rw [hF_res]; exact u.2.1.mul hgbar_mon
    have hF_deg : (resPolyHom R F).natDegree = D := by
      rw [hF_res, u.2.1.natDegree_mul hgbar_mon, u.2.2, hgbar_deg]
      dsimp only [r]; omega
    have hcprops := childSpanSup_properties hϖ hcard' hFJ' hF_mon hF_deg
    have hJ_eq : childFromQuot ϖ J' v.1 = Ideal.span {F} ⊔ S := by
      rw [← hF_mk, childFromQuot_mk]
    have hε_iff : ε₀ v.1 = 0 ↔ F.eval 0 ∈ (IsLocalRing.maximalIdeal R) ^ (constVal J' + 1) := by
      rw [← hF_mk]
      change Ideal.Quotient.mk I_m1 (F.eval 0) = 0 ↔ _
      exact Ideal.Quotient.eq_zero_iff_mem
    refine ⟨by rw [hJ_eq]; exact hcprops.2.1,
      by rw [hJ_eq]; exact hcprops.2.2.1,
      by rw [hJ_eq]; exact hcprops.1,
      fun h0 => by
        rw [hJ_eq, hcprops.2.2.2]
        have hm1 : F.eval 0 ∈ (IsLocalRing.maximalIdeal R) ^ (constVal J' + 1) := hε_iff.mp h0
        simp [hm1, m'],
      fun hne0 => by
        rw [hJ_eq, hcprops.2.2.2]
        have hm1 : F.eval 0 ∉ (IsLocalRing.maximalIdeal R) ^ (constVal J' + 1) :=
          fun hm => hne0 (hε_iff.mpr hm)
        simp [hm1, m']⟩
  -- Injectivity helper on `(u, v)`
  have hchild_inj : ∀ (u₁ u₂ : MonicDiff) (v₁ v₂ : V),
      π_res v₁.1 = u₁.1 * gbar →
      π_res v₂.1 = u₂.1 * gbar →
      childFromQuot ϖ J' v₁.1 = childFromQuot ϖ J' v₂.1 →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂ hπ₁ hπ₂ hJeq
    obtain ⟨F₁, hF₁_mk⟩ := Ideal.Quotient.mk_surjective v₁.1
    obtain ⟨F₂, hF₂_mk⟩ := Ideal.Quotient.mk_surjective v₂.1
    have hF₁J' : F₁ ∈ J' := (hmk_V F₁).mp (hF₁_mk ▸ v₁.2)
    have hF₂J' : F₂ ∈ J' := (hmk_V F₂).mp (hF₂_mk ▸ v₂.2)
    have hF₁_res : resPolyHom R F₁ = u₁.1 * gbar := by
      change π_res (Ideal.Quotient.mk S F₁) = u₁.1 * gbar; rw [hF₁_mk]; exact hπ₁
    have hF₂_res : resPolyHom R F₂ = u₂.1 * gbar := by
      change π_res (Ideal.Quotient.mk S F₂) = u₂.1 * gbar; rw [hF₂_mk]; exact hπ₂
    have hsp_eq : Ideal.span {F₁} ⊔ S = Ideal.span {F₂} ⊔ S := by
      rw [← childFromQuot_mk, ← childFromQuot_mk, hF₁_mk, hF₂_mk]; exact hJeq
    have hinj := childSpanSup_inj hϖ hF₁J' hF₂J'
      (by rw [hF₁_res]; exact u₁.2.1.mul hgbar_mon)
      (by rw [hF₂_res]; exact u₂.2.1.mul hgbar_mon) hsp_eq
    have hu_eq : u₁ = u₂ := by
      apply Subtype.ext
      have hmul_eq : u₁.1 * gbar = u₂.1 * gbar := by
        rw [← hF₁_res, ← hF₂_res]; exact hinj.1
      exact mul_right_cancel₀ hgbar_mon.ne_zero hmul_eq
    have hv_eq : v₁ = v₂ := by
      apply Subtype.ext
      rw [← hF₁_mk, ← hF₂_mk, eq_comm, Ideal.Quotient.eq]
      exact hinj.2
    exact ⟨hu_eq, hv_eq⟩
  -- Build bijections `SigmaJump ≃ ChildIdealsJump` and `SigmaFlat ≃ ChildIdealsFlat`
  let φJump : SigmaJump → {J : Ideal R[X] //
      Nat.card (R[X] ⧸ J) = q ^ (k' + D) ∧ monicDeg J = D ∧
        colonUniformizer ϖ J = J' ∧ constVal J = m' + 1} :=
    fun p =>
      let hfw := hchild_fwd p.1 p.2.1 p.2.2.1
      ⟨childFromQuot ϖ J' p.2.1.1, ⟨hfw.1, hfw.2.1, hfw.2.2.1, hfw.2.2.2.1 p.2.2.2⟩⟩
  have hφJump_bij : Function.Bijective φJump := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u₁, v₁, hv₁⟩ ⟨u₂, v₂, hv₂⟩ hEq
      have hJeq := congrArg Subtype.val hEq
      obtain ⟨rfl, hv_eq⟩ := hchild_inj u₁ u₂ v₁ v₂ hv₁.1 hv₂.1 hJeq
      subst hv_eq
      rfl
    · intro J
      obtain ⟨u, v, hπ, hJeq, hiff1, _⟩ := hchild_surj J.1 J.2.1 J.2.2.1 J.2.2.2.1
      refine ⟨⟨u, ⟨v, ⟨hπ, hiff1.mp J.2.2.2.2⟩⟩⟩, ?_⟩
      apply Subtype.ext
      exact hJeq
  let φFlat : SigmaFlat → {J : Ideal R[X] //
      Nat.card (R[X] ⧸ J) = q ^ (k' + D) ∧ monicDeg J = D ∧
        colonUniformizer ϖ J = J' ∧ constVal J = m'} :=
    fun p =>
      let hfw := hchild_fwd p.1 p.2.1 p.2.2.1
      ⟨childFromQuot ϖ J' p.2.1.1, ⟨hfw.1, hfw.2.1, hfw.2.2.1, hfw.2.2.2.2 p.2.2.2⟩⟩
  have hφFlat_bij : Function.Bijective φFlat := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u₁, v₁, hv₁⟩ ⟨u₂, v₂, hv₂⟩ hEq
      have hJeq := congrArg Subtype.val hEq
      obtain ⟨rfl, hv_eq⟩ := hchild_inj u₁ u₂ v₁ v₂ hv₁.1 hv₂.1 hJeq
      subst hv_eq
      rfl
    · intro J
      obtain ⟨u, v, hπ, hJeq, _, hiff2⟩ := hchild_surj J.1 J.2.1 J.2.2.1 J.2.2.2.1
      refine ⟨⟨u, ⟨v, ⟨hπ, hiff2.mp J.2.2.2.2⟩⟩⟩, ?_⟩
      apply Subtype.ext
      exact hJeq
  -- For each `u : MonicDiff`, pick a canonical lift `U_u` and basepoint `v_u ∈ V`
  have hU_lift : ∀ u : MonicDiff, ∃ U : R[X],
      resPolyHom R U = u.1 ∧ IsLocalRing.residue R (U.eval 0) = u.1.eval 0 := by
    intro u
    obtain ⟨U, hU⟩ := resPolyHom_surjective R u.1
    refine ⟨U, hU, ?_⟩
    rw [← hU]
    unfold resPolyHom
    rw [Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_at_zero,
      Polynomial.coeff_zero_eq_eval_zero]
  choose U_of hU_res hU_ev0 using hU_lift
  let v_of (u : MonicDiff) : V :=
    ⟨Ideal.Quotient.mk S (U_of u * f₀), (hmk_V _).mpr (J'.mul_mem_left (U_of u) hf₀J')⟩
  have hv_of_res : ∀ u : MonicDiff, π_res (v_of u).1 = u.1 * gbar := by
    intro u
    change resPolyHom R (U_of u * f₀) = u.1 * gbar
    rw [map_mul, hU_res u, hf₀_res]
  -- Coset translation equivalences for each `u : MonicDiff`
  let ψ : K_ideal →+ W0 :=
    { toFun := fun z => ⟨ε₀ z.1, hε_V ⟨z.1, z.2.1⟩⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun a b => by apply Subtype.ext; exact map_add ε₀ a.1 b.1 }
  let fibJumpEquiv (u : MonicDiff) :
      {v : V // π_res v.1 = u.1 * gbar ∧ ε₀ v.1 = 0} ≃
        {z : K_ideal // ψ z = -⟨ε₀ (v_of u).1, hε_V (v_of u)⟩} :=
    { toFun := fun v =>
        ⟨⟨v.1.1 - (v_of u).1,
          ⟨V.sub_mem v.1.2 (v_of u).2, by
            change π_res (v.1.1 - (v_of u).1) = 0
            rw [map_sub, v.2.1, hv_of_res u, sub_self]⟩⟩,
          by
            apply Subtype.ext
            change ε₀ (v.1.1 - (v_of u).1) = -ε₀ (v_of u).1
            rw [map_sub, v.2.2, zero_sub]⟩
      invFun := fun z =>
        ⟨⟨(v_of u).1 + z.1.1, V.add_mem (v_of u).2 z.1.2.1⟩,
          ⟨by
            change π_res ((v_of u).1 + z.1.1) = u.1 * gbar
            have hz0 : π_res z.1.1 = 0 := z.1.2.2
            rw [map_add, hv_of_res u, hz0, add_zero],
           by
            change ε₀ ((v_of u).1 + z.1.1) = 0
            have hz_ev : ε₀ z.1.1 = -ε₀ (v_of u).1 := congrArg Subtype.val z.2
            rw [map_add, hz_ev, add_neg_cancel]⟩⟩
      left_inv := fun v => by
        apply Subtype.ext; apply Subtype.ext; dsimp only; exact add_sub_cancel _ _
      right_inv := fun z => by
        apply Subtype.ext; apply Subtype.ext; dsimp only; exact add_sub_cancel_left _ _ }
  let fibFlatEquiv (u : MonicDiff) :
      {v : V // π_res v.1 = u.1 * gbar ∧ ε₀ v.1 ≠ 0} ≃
        {z : K_ideal // ψ z ≠ -⟨ε₀ (v_of u).1, hε_V (v_of u)⟩} :=
    { toFun := fun v =>
        ⟨⟨v.1.1 - (v_of u).1,
          ⟨V.sub_mem v.1.2 (v_of u).2, by
            change π_res (v.1.1 - (v_of u).1) = 0
            rw [map_sub, v.2.1, hv_of_res u, sub_self]⟩⟩,
          by
            intro hEq
            apply v.2.2
            have hval : ε₀ (v.1.1 - (v_of u).1) = -ε₀ (v_of u).1 := congrArg Subtype.val hEq
            rw [map_sub] at hval
            linear_combination hval⟩
      invFun := fun z =>
        ⟨⟨(v_of u).1 + z.1.1, V.add_mem (v_of u).2 z.1.2.1⟩,
          ⟨by
            change π_res ((v_of u).1 + z.1.1) = u.1 * gbar
            have hz0 : π_res z.1.1 = 0 := z.1.2.2
            rw [map_add, hv_of_res u, hz0, add_zero],
           by
            intro h0
            apply z.2
            apply Subtype.ext
            change ε₀ z.1.1 = -ε₀ (v_of u).1
            rw [map_add] at h0
            linear_combination h0⟩⟩
      left_inv := fun v => by
        apply Subtype.ext; apply Subtype.ext; dsimp only; exact add_sub_cancel _ _
      right_inv := fun z => by
        apply Subtype.ext; apply Subtype.ext; dsimp only; exact add_sub_cancel_left _ _ }
  -- Finiteness of all fiber types
  have hfin_fibJ : ∀ u : MonicDiff, Finite {v : V // π_res v.1 = u.1 * gbar ∧ ε₀ v.1 = 0} := by
    intro u
    have : Finite {z : K_ideal // ψ z = -⟨ε₀ (v_of u).1, hε_V (v_of u)⟩} := Subtype.finite
    exact Finite.of_equiv _ (fibJumpEquiv u).symm
  have hfin_fibF : ∀ u : MonicDiff, Finite {v : V // π_res v.1 = u.1 * gbar ∧ ε₀ v.1 ≠ 0} := by
    intro u
    have : Finite {z : K_ideal // ψ z ≠ -⟨ε₀ (v_of u).1, hε_V (v_of u)⟩} := Subtype.finite
    exact Finite.of_equiv _ (fibFlatEquiv u).symm
  let _ : Fintype MonicDiff := Fintype.ofFinite MonicDiff
  have hcard_Jump_eq :
      Nat.card {J : Ideal R[X] //
        Nat.card (R[X] ⧸ J) = q ^ (k' + D) ∧ monicDeg J = D ∧
          colonUniformizer ϖ J = J' ∧ constVal J = m' + 1} =
      ∑ u : MonicDiff, Nat.card {z : K_ideal // ψ z = -⟨ε₀ (v_of u).1, hε_V (v_of u)⟩} := by
    rw [← Nat.card_congr (Equiv.ofBijective φJump hφJump_bij)]
    let _ : ∀ u : MonicDiff, Fintype {v : V // π_res v.1 = u.1 * gbar ∧ ε₀ v.1 = 0} :=
      fun u => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (fibJumpEquiv u)
  have hcard_Flat_eq :
      Nat.card {J : Ideal R[X] //
        Nat.card (R[X] ⧸ J) = q ^ (k' + D) ∧ monicDeg J = D ∧
          colonUniformizer ϖ J = J' ∧ constVal J = m'} =
      ∑ u : MonicDiff, Nat.card {z : K_ideal // ψ z ≠ -⟨ε₀ (v_of u).1, hε_V (v_of u)⟩} := by
    rw [← Nat.card_congr (Equiv.ofBijective φFlat hφFlat_bij)]
    let _ : ∀ u : MonicDiff, Fintype {v : V // π_res v.1 = u.1 * gbar ∧ ε₀ v.1 ≠ 0} :=
      fun u => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (fibFlatEquiv u)
  -- Case split on State 1 (`m' = m'' + 1`) vs State 2 (`m' = m''`)
  have hstate_dich : m' = m'' + 1 ∨ m' = m'' := by
    have h1 := hprops'.2.2.2.1
    have h2 := hprops'.2.2.2.2
    omega
  rcases hstate_dich with hstate1 | hstate2
  · -- STATE 1: `m' = m'' + 1`, `ψ : K_ideal →+ W0` is surjective onto `W0`!
    have hcond_true : m' = m'' + 1 ∨ r < D := Or.inl hstate1
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨w, hw⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
      have hx_mem : x ∈ I_m0 := by
        have hc : x ∈ Ideal.comap (Ideal.Quotient.mk I_m1) (Ideal.map (Ideal.Quotient.mk I_m1) I_m0) := hw
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
          sup_eq_left.mpr (Ideal.pow_le_pow_right (Nat.le_succ m'))] at hc
        exact hc
      have hx_m'' : x ∈ (IsLocalRing.maximalIdeal R) ^ (m'' + 1) := by
        dsimp only [I_m0] at hx_mem
        rwa [hstate1] at hx_mem
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx_m''
      rcases hx_m'' with ⟨t, rfl⟩
      have hy_ev : ϖ ^ m'' * t ∈ evalZeroIdeal (colonUniformizer ϖ J') := by
        rw [(evalZeroIdeal_eq_maxIdeal_pow hprops'.2.1).1, hϖ.maximalIdeal_eq,
          Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr ⟨t, rfl⟩
      obtain ⟨h, hh_col, hh_ev⟩ := mem_evalZeroIdeal_iff.mp hy_ev
      have hCh_J' : C ϖ * h ∈ J' := mem_colonUniformizer_iff.mp hh_col
      let z : K_ideal :=
        ⟨Ideal.Quotient.mk S (C ϖ * h),
          ⟨(hmk_V _).mpr hCh_J', by
            change resPolyHom R (C ϖ * h) = 0
            rw [map_mul]
            have h0 : resPolyHom R (C ϖ) = 0 := by
              rw [← RingHom.mem_ker, ker_resPolyHom_eq_span_C hϖ]; exact Ideal.subset_span rfl
            rw [h0, zero_mul]⟩⟩
      refine ⟨z, ?_⟩
      apply Subtype.ext
      change Ideal.Quotient.mk I_m1 ((C ϖ * h).eval 0) = Ideal.Quotient.mk I_m1 (ϖ ^ (m'' + 1) * t)
      rw [Polynomial.eval_mul, Polynomial.eval_C, hh_ev, pow_succ', mul_assoc]
    have hlag_ψ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
    have hquot_ψ : Nat.card (K_ideal ⧸ ψ.ker) = q := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv]
      exact hW0_card
    rw [hK_card, hquot_ψ] at hlag_ψ
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hrz : r = 0 := by omega
      rw [hrz, pow_zero] at hlag_ψ
      have hker_pos : 0 < Nat.card ψ.ker := by
        have : Finite ψ.ker := Subtype.finite
        exact Nat.card_pos
      have hq_le1 : q ≤ 1 := by
        have hm := Nat.le_mul_of_pos_right q hker_pos
        omega
      omega
    have hker_card : Nat.card ψ.ker = q ^ (r - 1) := by
      apply Nat.eq_of_mul_eq_mul_left hq_pos
      rw [← hlag_ψ]
      conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ']
    have hfib_eq_card : ∀ t : W0, Nat.card {z : K_ideal // ψ z = t} = q ^ (r - 1) := by
      intro t
      obtain ⟨z₀, hz₀⟩ := hψ_surj t
      have heq_t : {z : K_ideal // ψ z = t} ≃ ψ.ker :=
        { toFun := fun z => ⟨z.1 - z₀, by rw [AddMonoidHom.mem_ker, map_sub, z.2, hz₀, sub_self]⟩
          invFun := fun k => ⟨k.1 + z₀, by
            have hk0 : ψ k.1 = 0 := k.2
            rw [map_add, hk0, zero_add, hz₀]⟩
          left_inv := fun z => Subtype.ext (sub_add_cancel z.1 z₀)
          right_inv := fun k => Subtype.ext (add_sub_cancel_right k.1 z₀) }
      rw [Nat.card_congr heq_t, hker_card]
    have hfib_ne_card : ∀ t : W0, Nat.card {z : K_ideal // ψ z ≠ t} = (q - 1) * q ^ (r - 1) := by
      intro t
      have hpart : K_ideal ≃ ({z : K_ideal // ψ z = t} ⊕ {z : K_ideal // ψ z ≠ t}) :=
        { toFun := fun z => if h : ψ z = t then Sum.inl ⟨z, h⟩ else Sum.inr ⟨z, h⟩
          invFun := fun s => match s with | Sum.inl z => z.1 | Sum.inr z => z.1
          left_inv := fun z => by dsimp only; split_ifs <;> rfl
          right_inv := fun s => by
            rcases s with z | z
            · dsimp only; have h := z.2; simp [h]
            · dsimp only; have h := z.2; simp [h] }
      have h1 := Nat.card_congr hpart
      have : Finite {z : K_ideal // ψ z = t} := Subtype.finite
      have : Finite {z : K_ideal // ψ z ≠ t} := Subtype.finite
      rw [hK_card, Nat.card_sum, hfib_eq_card t] at h1
      have hpow : q ^ r = 1 * q ^ (r - 1) + (q - 1) * q ^ (r - 1) := by
        rw [← add_mul, show 1 + (q - 1) = q from by omega]
        conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ']
      rw [hpow, one_mul] at h1
      omega
    have hMon_card : Fintype.card MonicDiff = q ^ (D - r) := by
      rw [← Nat.card_eq_fintype_card, card_monic_of_natDegree]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hcard_Jump_eq]
      have hite : (if m' = m'' + 1 ∨ r < D then q ^ (D - 1) else 0) = q ^ (D - 1) := by
        simp [hcond_true]
      rw [hite]
      simp_rw [hfib_eq_card]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hMon_card, ← pow_add]
      congr 1
      omega
    · rw [hcard_Flat_eq]
      have hite : (if m' = m'' + 1 ∨ r < D then (q - 1) * q ^ (D - 1) else q ^ D) =
          (q - 1) * q ^ (D - 1) := by
        simp [hcond_true]
      rw [hite]
      simp_rw [hfib_ne_card]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hMon_card]
      calc
        q ^ (D - r) * ((q - 1) * q ^ (r - 1))
          = (q - 1) * (q ^ (D - r) * q ^ (r - 1)) := by ring
        _ = (q - 1) * q ^ (D - 1) := by
            rw [← pow_add]
            congr 2
            omega
  · -- STATE 2: `m' = m''`, `ψ = 0` identically on `K_ideal`, and `f₀(0) ∈ 𝔪_R^{m'} \ 𝔪_R^{m'+1}`!
    have hψ_zero : ∀ z : K_ideal, ψ z = 0 := by
      rintro ⟨z, hzV, hz_ker⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hfJ' : f ∈ J' := (hmk_V f).mp hzV
      have hf_res : resPolyHom R f = 0 := hz_ker
      have hf_span : f ∈ Ideal.span {C ϖ} := by
        rw [← ker_resPolyHom_eq_span_C hϖ]; exact hf_res
      rw [Ideal.mem_span_singleton] at hf_span
      rcases hf_span with ⟨h, rfl⟩
      have hh_col : h ∈ colonUniformizer ϖ J' := mem_colonUniformizer_iff.mpr hfJ'
      have hh_ev : h.eval 0 ∈ (IsLocalRing.maximalIdeal R) ^ m'' := by
        rw [← (evalZeroIdeal_eq_maxIdeal_pow hprops'.2.1).1]
        exact mem_evalZeroIdeal_iff.mpr ⟨h, hh_col, rfl⟩
      apply Subtype.ext
      change Ideal.Quotient.mk I_m1 ((C ϖ * h).eval 0) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Polynomial.eval_mul, Polynomial.eval_C]
      dsimp only [I_m1]
      rw [hstate2, pow_succ']
      have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal R := by
        rw [hϖ.maximalIdeal_eq]; exact Ideal.subset_span rfl
      exact Submodule.mul_mem_mul hϖ_mem hh_ev
    -- Prove `f₀.eval 0 ∉ I_m1`
    have hf₀_not_m1 : f₀.eval 0 ∉ I_m1 := by
      intro hf₀_in
      have hev_sub : evalZeroIdeal J' ≤ I_m1 := by
        intro x hx
        obtain ⟨h₀, hh₀J', rfl⟩ := mem_evalZeroIdeal_iff.mp hx
        have hh₀_res_mem : resPolyHom R h₀ ∈ Ideal.span {gbar} := by
          rw [← hgbar_span]; exact Ideal.mem_map_of_mem (resPolyHom R) hh₀J'
        rw [Ideal.mem_span_singleton] at hh₀_res_mem
        rcases hh₀_res_mem with ⟨qbar, hqbar⟩
        obtain ⟨Q, hQ⟩ := resPolyHom_surjective R qbar
        have hdiff_ker : h₀ - Q * f₀ ∈ RingHom.ker (resPolyHom R) := by
          rw [RingHom.mem_ker, map_sub, map_mul, hqbar, hQ, hf₀_res, mul_comm, sub_self]
        rw [ker_resPolyHom_eq_span_C hϖ, Ideal.mem_span_singleton] at hdiff_ker
        rcases hdiff_ker with ⟨htilde, hhtilde⟩
        have hCht_J' : C ϖ * htilde ∈ J' := by
          rw [← hhtilde]; exact J'.sub_mem hh₀J' (J'.mul_mem_left Q hf₀J')
        have hht_ev : htilde.eval 0 ∈ (IsLocalRing.maximalIdeal R) ^ m'' := by
          rw [← (evalZeroIdeal_eq_maxIdeal_pow hprops'.2.1).1]
          exact mem_evalZeroIdeal_iff.mpr ⟨htilde, mem_colonUniformizer_iff.mpr hCht_J', rfl⟩
        have hh₀_eq : h₀ = Q * f₀ + C ϖ * htilde := by linear_combination hhtilde
        rw [hh₀_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_C]
        refine I_m1.add_mem (I_m1.mul_mem_left _ hf₀_in) ?_
        dsimp only [I_m1]
        rw [hstate2, pow_succ']
        have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal R := by
          rw [hϖ.maximalIdeal_eq]; exact Ideal.subset_span rfl
        exact Submodule.mul_mem_mul hϖ_mem hht_ev
      rw [(evalZeroIdeal_eq_maxIdeal_pow hcard').1] at hev_sub
      have hle_bad : m' + 1 ≤ m' := maxIdeal_pow_le_iff.mp hev_sub
      omega
    have hf₀_in_m0 : f₀.eval 0 ∈ I_m0 := by
      dsimp only [I_m0, m']
      rw [← (evalZeroIdeal_eq_maxIdeal_pow hcard').1]
      exact mem_evalZeroIdeal_iff.mpr ⟨f₀, hf₀J', rfl⟩
    -- Write `f₀.eval 0 = ϖ ^ m' * u₀` with `IsUnit u₀`
    have hε_v_of_iff : ∀ u : MonicDiff,
        -⟨ε₀ (v_of u).1, hε_V (v_of u)⟩ = (0 : W0) ↔ u.1.eval 0 = 0 := by
      intro u
      rw [neg_eq_zero, Subtype.ext_iff]
      change Ideal.Quotient.mk I_m1 ((U_of u * f₀).eval 0) = 0 ↔ u.1.eval 0 = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Polynomial.eval_mul, ← hU_ev0 u]
      change (U_of u).eval 0 * f₀.eval 0 ∈ I_m1 ↔
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) ((U_of u).eval 0) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hmul_in
        by_contra hnot_max
        have hunit : IsUnit ((U_of u).eval 0) := IsLocalRing.notMem_maximalIdeal.mp hnot_max
        obtain ⟨uU, huU⟩ := hunit
        apply hf₀_not_m1
        have heq_f : f₀.eval 0 = ↑uU⁻¹ * ((U_of u).eval 0 * f₀.eval 0) := by
          rw [← huU, ← mul_assoc, Units.inv_mul, one_mul]
        rw [heq_f]
        exact I_m1.mul_mem_left _ hmul_in
      · intro hin_max
        dsimp only [I_m1]
        rw [pow_succ']
        exact Submodule.mul_mem_mul hin_max hf₀_in_m0
    have hfibJ_u : ∀ u : MonicDiff,
        Nat.card {z : K_ideal // ψ z = -⟨ε₀ (v_of u).1, hε_V (v_of u)⟩} =
          if u.1.eval 0 = 0 then q ^ r else 0 := by
      intro u
      simp_rw [hψ_zero, eq_comm (a := (0 : W0)), hε_v_of_iff u]
      split_ifs with hu0
      · have htriv : {z : K_ideal // u.1.eval 0 = 0} ≃ K_ideal :=
          { toFun := fun z => z.1
            invFun := fun z => ⟨z, hu0⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr htriv, hK_card]
      · have hempty : IsEmpty {z : K_ideal // u.1.eval 0 = 0} := ⟨fun z => hu0 z.2⟩
        exact @Nat.card_of_isEmpty _ hempty
    have hfibF_u : ∀ u : MonicDiff,
        Nat.card {z : K_ideal // ψ z ≠ -⟨ε₀ (v_of u).1, hε_V (v_of u)⟩} =
          if u.1.eval 0 ≠ 0 then q ^ r else 0 := by
      intro u
      simp_rw [hψ_zero, ne_eq, eq_comm (a := (0 : W0)), hε_v_of_iff u]
      by_cases hu0 : u.1.eval 0 = 0
      · simp only [hu0, not_true_eq_false, ↓reduceIte]
        have hempty : IsEmpty {z : K_ideal // False} := ⟨fun z => z.2⟩
        exact @Nat.card_of_isEmpty _ hempty
      · simp only [hu0, not_false_eq_true, ↓reduceIte]
        have htriv : {z : K_ideal // True} ≃ K_ideal :=
          { toFun := fun z => z.1
            invFun := fun z => ⟨z, trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr htriv, hK_card]
    by_cases hrlt : r < D
    · have hcond_true : m' = m'' + 1 ∨ r < D := Or.inr hrlt
      have hs1 : 1 ≤ D - r := by omega
      have hcard_u0 : (Finset.univ.filter (fun u : MonicDiff => u.1.eval 0 = 0)).card =
          q ^ (D - r - 1) := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        have heq0 : {u : MonicDiff // u ∈ Finset.univ.filter (fun u : MonicDiff => u.1.eval 0 = 0)} ≃
            {u : (IsLocalRing.ResidueField R)[X] //
              u.Monic ∧ u.natDegree = D - r ∧ u.eval 0 = 0} :=
          { toFun := fun u => ⟨u.1.1, ⟨u.1.2.1, u.1.2.2, (Finset.mem_filter.mp u.2).2⟩⟩
            invFun := fun u => ⟨⟨u.1, ⟨u.2.1, u.2.2.1⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2.2.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr heq0, card_monic_evalZero_eq_zero _ hs1]
        rfl
      have hcard_u1 : (Finset.univ.filter (fun u : MonicDiff => u.1.eval 0 ≠ 0)).card =
          (q - 1) * q ^ (D - r - 1) := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        have heq1 : {u : MonicDiff // u ∈ Finset.univ.filter (fun u : MonicDiff => u.1.eval 0 ≠ 0)} ≃
            {u : (IsLocalRing.ResidueField R)[X] //
              u.Monic ∧ u.natDegree = D - r ∧ u.eval 0 ≠ 0} :=
          { toFun := fun u => ⟨u.1.1, ⟨u.1.2.1, u.1.2.2, (Finset.mem_filter.mp u.2).2⟩⟩
            invFun := fun u => ⟨⟨u.1, ⟨u.2.1, u.2.2.1⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2.2.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr heq1, card_monic_evalZero_ne_zero _ hs1]
        rfl
      refine ⟨?_, ?_⟩
      · rw [hcard_Jump_eq]
        have hite : (if m' = m'' + 1 ∨ r < D then q ^ (D - 1) else 0) = q ^ (D - 1) := by
          simp [hcond_true]
        rw [hite]
        simp_rw [hfibJ_u]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcard_u0, ← pow_add]
        congr 1
        omega
      · rw [hcard_Flat_eq]
        have hite : (if m' = m'' + 1 ∨ r < D then (q - 1) * q ^ (D - 1) else q ^ D) =
            (q - 1) * q ^ (D - 1) := by
          simp [hcond_true]
        rw [hite]
        simp_rw [hfibF_u]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcard_u1, mul_assoc, ← pow_add]
        congr 2
        omega
    · have hreq : r = D := by omega
      have hcond_false : ¬ (m' = m'' + 1 ∨ r < D) := by
        rintro (h1 | h2) <;> omega
      have hu_eq1 : ∀ u : MonicDiff, u.1 = 1 := by
        intro u
        have hdeg0 : u.1.natDegree = 0 := by rw [u.2.2, hreq, Nat.sub_self]
        exact Polynomial.eq_one_of_monic_natDegree_zero u.2.1 hdeg0
      have hu_ev1 : ∀ u : MonicDiff, u.1.eval 0 ≠ 0 := by
        intro u
        rw [hu_eq1 u, Polynomial.eval_one]
        exact one_ne_zero
      have hMon_card1 : Fintype.card MonicDiff = 1 := by
        rw [← Nat.card_eq_fintype_card, card_monic_of_natDegree, hreq, Nat.sub_self, pow_zero]
      refine ⟨?_, ?_⟩
      · rw [hcard_Jump_eq]
        have hite : (if m' = m'' + 1 ∨ r < D then q ^ (D - 1) else 0) = 0 := by
          simp [hcond_false]
        rw [hite]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [hfibJ_u u]
        have hne := hu_ev1 u
        simp [hne]
      · rw [hcard_Flat_eq]
        have hite : (if m' = m'' + 1 ∨ r < D then (q - 1) * q ^ (D - 1) else q ^ D) = q ^ D := by
          simp [hcond_false]
        rw [hite]
        have hsum : (∑ u : MonicDiff, Nat.card {z : K_ideal // ψ z ≠ -⟨ε₀ (v_of u).1, hε_V (v_of u)⟩}) =
            ∑ _u : MonicDiff, q ^ r := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hfibF_u u]
          have hne := hu_ev1 u
          simp [hne]
        rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, hMon_card1, one_mul, hreq]

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
