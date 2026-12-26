module

public import TruthMines.Results.MarkmanWeilSecantHochschild.CoordinateBridge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate Pullback, Bilinear `(1, 1)`-Form, IVHS Matrix, and Orlov Integration Bridge

Internal proof module establishing:
1. Degree-`k` alternating covector extraction `dolbeaultToAlt` and total Dolbeault extensionality.
2. Unified coordinate `(1, 1)`-form representation for `thetaDolbeault`, `rmThetaDolbeault`,
   `weilPolarizationDolbeault`, and `poincareDolbeaultOnTriple`.
3. Coordinate pullback `coordPullback` intertwining `torusTotalDolbeaultPullback` and the exact
   matrix commutator equation `F * M = M * F.map (starRingEnd ℂ)` for `KodairaSpencerPreservesEndo`.
4. Coordinate fiber integration `fiberIntegrateFourTorus` and 4-slot Orlov factorization for
   `orlovCohomologicalFM` and `markmanCheckPhi`.
-/

@[expose] public section

namespace TruthMines.Results.MarkmanWeilSecantHochschild

open Complex Set Bundle
open scoped BigOperators DirectSum ExteriorAlgebra
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols
open TruthMines.Core.Geometry.Hodge.TorusLefschetzWedge
open TruthMines.QuarticCMHochschildRank
open scoped TruthMines.Core.Geometry.Hodge.TorusHochschildShortcuts Manifold

noncomputable section

/-! ### 1. Degree-`k` alternating covector extraction and Dolbeault extensionality -/

section DolbeaultToAlt

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

/-- Degree-`k` translation-invariant alternating covector extraction on `TorusTotalDolbeault Λ`. -/
def dolbeaultToAlt (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    TorusTotalDolbeault Λ →ₗ[ℂ] Alt k W :=
  (torusDeRhamEquiv Λ k).symm.toLinearMap.comp (totalDolbeaultToDeRham Λ k)

theorem deRhamToTotalDolbeault_comp_totalDolbeaultToDeRham
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (z : TorusTotalDolbeault Λ) :
    deRhamToTotalDolbeault Λ k (totalDolbeaultToDeRham Λ k z) =
      dolbeaultTotalDegreePart Λ k z := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | of pq α =>
    rw [← DirectSum.lof_eq_of ℂ]
    change deRhamToTotalDolbeault Λ k
        (totalDolbeaultToDeRham Λ k (torusTotalDolbeaultLof Λ pq.1 pq.2 α)) =
      dolbeaultTotalDegreePart Λ k (torusTotalDolbeaultLof Λ pq.1 pq.2 α)
    unfold totalDolbeaultToDeRham dolbeaultTotalDegreePart torusTotalDolbeaultLof
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    by_cases h : pq.1 + pq.2 = k
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      unfold deRhamToTotalDolbeault
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, DirectSum.toModule_lof]
      exact torusTotalDolbeaultLof_castEquiv Λ rfl (by omega) α
    · simp only [h, ↓reduceDIte, ↓reduceIte, LinearMap.zero_apply, map_zero]

theorem dolbeaultTotalDegreePart_apply_self
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (p q : ℕ) (z : TorusTotalDolbeault Λ) :
    (dolbeaultTotalDegreePart Λ (p + q) z) (p, q) = z (p, q) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | of rs α =>
    rw [← DirectSum.lof_eq_of ℂ]
    unfold dolbeaultTotalDegreePart
    rw [DirectSum.toModule_lof]
    by_cases h : rs.1 + rs.2 = p + q
    · rw [ite_eq_left h]
      rfl
    · rw [ite_eq_right h, LinearMap.zero_apply]
      have hne : rs ≠ (p, q) := by
        rintro rfl; exact h rfl
      rw [DirectSum.lof_eq_of, DFinsupp.zero_apply, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)]

theorem torusTotalDolbeault_ext_alt
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (x y : TorusTotalDolbeault Λ) :
    x = y ↔ ∀ k : ℕ, dolbeaultToAlt Λ k x = dolbeaultToAlt Λ k y := by
  constructor
  · rintro rfl _; rfl
  · intro h
    suffices hz : x - y = 0 from sub_eq_zero.mp hz
    ext ⟨p, q⟩
    rw [DFinsupp.zero_apply, ← dolbeaultTotalDegreePart_apply_self Λ p q (x - y),
      ← deRhamToTotalDolbeault_comp_totalDolbeaultToDeRham Λ (p + q) (x - y)]
    have h0 : dolbeaultToAlt Λ (p + q) (x - y) = 0 := by
      rw [map_sub, h (p + q), sub_self]
    have hdr : totalDolbeaultToDeRham Λ (p + q) (x - y) = 0 :=
      (torusDeRhamEquiv Λ (p + q)).symm.injective
        (h0.trans (torusDeRhamEquiv Λ (p + q)).symm.map_zero.symm)
    rw [hdr, map_zero, DFinsupp.zero_apply]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem alt_eq_zero_of_finrank_lt {k : ℕ} (hk : Module.finrank ℝ W < k) (ω : Alt k W) :
    ω = 0 := by
  let b := Module.finBasis ℝ W
  rw [← TorusLefschetzCoefficients.sum_coeffLinear_smul_complexBasisCovector b ω]
  refine Finset.sum_eq_zero fun s _ => ?_
  exfalso
  have hcard : s.1.card = k := s.2
  have hle : s.1.card ≤ Fintype.card (Fin (Module.finrank ℝ W)) := s.1.card_le_univ
  rw [Fintype.card_fin] at hle
  omega

theorem totalDolbeaultToDeRham_comp_deRhamToTotalDolbeault
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k m : ℕ) (c : TorusDeRhamCohomology Λ k) :
    totalDolbeaultToDeRham Λ m (deRhamToTotalDolbeault Λ k c) =
      if h : k = m then h ▸ c else 0 := by
  let u := (torusDolbeaultHodgeDecomposition Λ k).symm c
  have hc : c = torusDolbeaultHodgeDecomposition Λ k u :=
    ((torusDolbeaultHodgeDecomposition Λ k).apply_symm_apply c).symm
  change totalDolbeaultToDeRham Λ m
    (DirectSum.toModule ℂ (Fin (k + 1)) (TorusTotalDolbeault Λ)
      (fun p => torusTotalDolbeaultLof Λ p.val (k - p.val)) u) = _
  rw [hc]
  induction u using DirectSum.induction_on with
  | zero =>
    simp only [map_zero]
    split_ifs with h
    · subst h; rfl
    · rfl
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, ih₁, ih₂]
    split_ifs with h
    · subst h; rfl
    · simp
  | of j α =>
    rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof]
    unfold totalDolbeaultToDeRham torusTotalDolbeaultLof
    rw [DirectSum.toModule_lof]
    have hj_sum : j.val + (k - j.val) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
    by_cases hkm : k = m
    · subst hkm
      simp only [hj_sum, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rfl
    · have hne : j.val + (k - j.val) ≠ m := fun h => hkm (hj_sum.symm.trans h)
      simp only [hne, hkm, ↓reduceDIte, LinearMap.zero_apply]

theorem dolbeaultToAlt_deRhamToTotalDolbeault_same
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (ω : Alt k W) :
    dolbeaultToAlt Λ k (deRhamToTotalDolbeault Λ k (torusDeRhamEquiv Λ k ω)) = ω := by
  unfold dolbeaultToAlt
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    totalDolbeaultToDeRham_comp_deRhamToTotalDolbeault, ↓reduceDIte,
    LinearEquiv.symm_apply_apply]

theorem dolbeaultToAlt_deRhamToTotalDolbeault_of_ne
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {k m : ℕ} (h : k ≠ m) (c : TorusDeRhamCohomology Λ k) :
    dolbeaultToAlt Λ m (deRhamToTotalDolbeault Λ k c) = 0 := by
  unfold dolbeaultToAlt
  simp only [LinearMap.comp_apply,
    totalDolbeaultToDeRham_comp_deRhamToTotalDolbeault, h, ↓reduceDIte, map_zero]

theorem dolbeaultToAlt_lof_class_same
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (p q : ℕ) (a : torusPureCovectors (E := W) p q) :
    dolbeaultToAlt Λ (p + q) (torusTotalDolbeaultLof Λ p q (torusDolbeaultClass Λ p q a)) =
      a.val := by
  unfold dolbeaultToAlt totalDolbeaultToDeRham torusTotalDolbeaultLof
  rw [LinearMap.comp_apply, DirectSum.toModule_lof]
  simp only [↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hgen : ∀ (q' : ℕ) (hq : p + q' = p + q) (b : torusPureCovectors (E := W) p q'),
      (torusDeRhamEquiv Λ (p + q)).symm
        (torusDolbeaultHodgeDecomposition Λ (p + q)
          (DirectSum.lof ℂ (Fin (p + q + 1))
            (fun j => TorusDolbeaultCohomology Λ j.val ((p + q) - j.val))
            ⟨p, by omega⟩
            (torusDolbeaultCastEquiv Λ rfl (by omega : q' = (p + q) - p)
              (torusDolbeaultClass Λ p q' b)))) =
      hq ▸ b.val := by
    intro q' hq b
    have hqq' : q' = q := Nat.add_left_cancel hq
    subst hqq'
    have hsub : (p + q') - p = q' := Nat.add_sub_cancel_left p q'
    have haux : ∀ (k : ℕ) (hk : p + q' = k) (hm : q' = k - p),
        (torusDeRhamEquiv Λ k).symm
          (torusDolbeaultHodgeDecomposition Λ k
            (DirectSum.lof ℂ (Fin (k + 1))
              (fun j => TorusDolbeaultCohomology Λ j.val (k - j.val))
              ⟨p, by omega⟩
              (torusDolbeaultCastEquiv Λ rfl hm (torusDolbeaultClass Λ p q' b)))) =
        hk ▸ b.val := by
      intro k hk hm
      subst hk
      rw [torusDolbeaultHodgeDecomposition_lof, pureClassesCastEquiv_val]
      have hcls : ∀ (m : ℕ) (hm' : q' = m) (hem : p + m = p + q'),
          (torusDeRhamEquiv Λ (p + q')).symm
            (cast (congrArg (TorusDeRhamCohomology Λ) hem)
              (torusDolbeaultDeRhamEquiv Λ p m
                (torusDolbeaultCastEquiv Λ rfl hm' (torusDolbeaultClass Λ p q' b))).val) =
          b.val := by
        intro m hm' hem
        subst hm'
        have hcid : torusDolbeaultCastEquiv Λ (rfl : p = p) (rfl : q' = q')
            (torusDolbeaultClass Λ p q' b) = torusDolbeaultClass Λ p q' b := rfl
        rw [hcid, torusDolbeaultDeRhamEquiv_class]
        exact (torusDeRhamEquiv Λ (p + q')).symm_apply_apply b.val
      exact hcls ((p + q') - p) hm (Nat.add_sub_of_le (Nat.le_add_right p q'))
    exact haux (p + q') rfl hsub.symm
  exact hgen q rfl a

theorem dolbeaultToAlt_lof_of_ne
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {p q k : ℕ} (h : p + q ≠ k) (α : TorusDolbeaultCohomology Λ p q) :
    dolbeaultToAlt Λ k (torusTotalDolbeaultLof Λ p q α) = 0 := by
  unfold dolbeaultToAlt totalDolbeaultToDeRham torusTotalDolbeaultLof
  rw [LinearMap.comp_apply, DirectSum.toModule_lof]
  simp only [h, ↓reduceDIte, LinearMap.zero_apply, map_zero]

theorem dolbeaultToAlt_unit_zero
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    dolbeaultToAlt Λ 0 (torusTotalUnit Λ) = (torusPureUnitCovector (E := W)).val := by
  unfold torusTotalUnit
  exact dolbeaultToAlt_lof_class_same Λ 0 0 (torusPureUnitCovector (E := W))

theorem dolbeaultToAlt_unit_of_ne
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {k : ℕ} (hk : k ≠ 0) :
    dolbeaultToAlt Λ k (torusTotalUnit Λ) = 0 := by
  unfold torusTotalUnit
  exact dolbeaultToAlt_lof_of_ne Λ hk.symm (torusDolbeaultUnit Λ)

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] in
private lemma castForm_constant' (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (b : Alt k₁ W) :
    TorusSmoothForm.castForm Λ h (TorusSmoothForm.constant Λ k₁ b) =
      TorusSmoothForm.constant Λ k₂ (h ▸ b) := by
  subst h
  exact TorusSmoothForm.castForm_rfl Λ _

theorem dolbeaultToAlt_oneWedge_zero
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m : TorusInvOneForms W) (y : TorusTotalDolbeault Λ) :
    dolbeaultToAlt Λ 0 (torusTotalOneWedge Λ m y) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | of pq α =>
    rw [← DirectSum.lof_eq_of ℂ]
    change dolbeaultToAlt Λ 0
      (torusTotalHoloWedge Λ m.1 (torusTotalDolbeaultLof Λ pq.1 pq.2 α) +
        torusTotalAntiWedge Λ m.2 (torusTotalDolbeaultLof Λ pq.1 pq.2 α)) = 0
    rw [map_add, torusTotalHoloWedge_lof, torusTotalAntiWedge_lof,
      dolbeaultToAlt_lof_of_ne Λ (by omega), dolbeaultToAlt_lof_of_ne Λ (by omega), add_zero]

theorem dolbeaultToAlt_oneWedge_succ
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m : TorusInvOneForms W) (k : ℕ) (y : TorusTotalDolbeault Λ) :
    dolbeaultToAlt Λ (k + 1) (torusTotalOneWedge Λ m y) =
      leftWedge (oneCovectorToCLM m.1.val + oneCovectorToCLM m.2.val)
        (dolbeaultToAlt Λ k y) := by
  induction y using DirectSum.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    ext v; simp [leftWedge_apply]
  | add y₁ y₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, ih₁, ih₂]
    ext v; simp [leftWedge_apply, mul_add, Finset.sum_add_distrib]
  | of pq α =>
    rcases pq with ⟨p, q⟩
    rw [← DirectSum.lof_eq_of ℂ]
    obtain ⟨a, rfl⟩ : ∃ a : torusPureCovectors (E := W) p q, torusDolbeaultClass Λ p q a = α :=
      ⟨(torusDolbeaultEquiv Λ p q).symm α, by
        rw [← torusDolbeaultEquiv_apply]
        exact (torusDolbeaultEquiv Λ p q).apply_symm_apply α⟩
    change dolbeaultToAlt Λ (k + 1)
        (torusTotalHoloWedge Λ m.1 (torusTotalDolbeaultLof Λ p q (torusDolbeaultClass Λ p q a)) +
          torusTotalAntiWedge Λ m.2 (torusTotalDolbeaultLof Λ p q (torusDolbeaultClass Λ p q a))) =
      leftWedge (oneCovectorToCLM m.1.val + oneCovectorToCLM m.2.val)
        (dolbeaultToAlt Λ k (torusTotalDolbeaultLof Λ p q (torusDolbeaultClass Λ p q a)))
    rw [map_add, torusTotalHoloWedge_lof, torusTotalAntiWedge_lof]
    by_cases hpk : p + q = k
    · subst hpk
      rw [dolbeaultToAlt_lof_class_same]
      have hbAnti_mem :
          leftWedge (oneCovectorToCLM m.2.val) a.val ∈ torusPureCovectors p (q + 1) := by
        have hmem := (torusDolbeaultClosedAntiWedge Λ p q m.2
          (dolbeaultConstantClosed Λ p q a)).2
        rw [torusDolbeaultClosedAntiWedge_val] at hmem
        change wedgeOneForm Λ (oneCovectorToCLM m.2.val)
          (TorusSmoothForm.constant Λ (p + q) a.val) ∈ torusDolbeaultClosed Λ p (q + 1) at hmem
        rw [wedgeOne_constant] at hmem
        have hp := (mem_torusPureForms_iff Λ p _).1
          (((mem_torusDolbeaultClosed_iff Λ p (q + 1) _).1 hmem).1) 0
        have hl :
            (TorusSmoothForm.constant Λ (p + (q + 1))
              (leftWedge (oneCovectorToCLM m.2.val) a.val)).lift 0 =
              leftWedge (oneCovectorToCLM m.2.val) a.val :=
          congrFun (TorusSmoothForm.lift_constant (k := p + (q + 1)) Λ
            (leftWedge (oneCovectorToCLM m.2.val) a.val)) 0
        change TorusHodge.K ((TorusSmoothForm.constant Λ (p + (q + 1))
              (leftWedge (oneCovectorToCLM m.2.val) a.val)).lift 0) =
            TorusHodge.Spectral.weight (p + (q + 1)) p •
              (TorusSmoothForm.constant Λ (p + (q + 1))
                (leftWedge (oneCovectorToCLM m.2.val) a.val)).lift 0 at hp
        rw [hl] at hp
        exact (mem_torusPureCovectors_iff p (q + 1) _).2 hp
      have hclass_anti :
          torusDolbeaultAntiWedge Λ p q m.2 (torusDolbeaultClass Λ p q a) =
            torusDolbeaultClass Λ p (q + 1)
              ⟨leftWedge (oneCovectorToCLM m.2.val) a.val, hbAnti_mem⟩ := by
        rw [torusDolbeaultClass_eq_mkQ_dolbeaultConstantClosed Λ p q a,
          torusDolbeaultAntiWedge_mkQ,
          torusDolbeaultClass_eq_mkQ_dolbeaultConstantClosed Λ p (q + 1)
            ⟨leftWedge (oneCovectorToCLM m.2.val) a.val, hbAnti_mem⟩]
        congr 1; apply Subtype.ext
        change (torusDolbeaultClosedAntiWedge Λ p q m.2 (dolbeaultConstantClosed Λ p q a)).val =
          TorusSmoothForm.constant Λ (p + (q + 1)) (leftWedge (oneCovectorToCLM m.2.val) a.val)
        rw [torusDolbeaultClosedAntiWedge_val]
        exact wedgeOne_constant Λ (p + q) (oneCovectorToCLM m.2.val) a.val
      let bCov : Alt ((p + q) + 1) W := leftWedge (oneCovectorToCLM m.1.val) a.val
      let e_deg : (p + 1) + q = (p + q) + 1 := Nat.add_right_comm p 1 q
      let bCast : Alt ((p + 1) + q) W := e_deg.symm ▸ bCov
      have hcast_const :
          TorusSmoothForm.castForm Λ e_deg.symm (TorusSmoothForm.constant Λ ((p + q) + 1) bCov) =
            TorusSmoothForm.constant Λ ((p + 1) + q) bCast :=
        castForm_constant' Λ e_deg.symm bCov
      have hbCast_mem : bCast ∈ torusPureCovectors (p + 1) q := by
        have hmem := (torusDolbeaultClosedHoloWedge Λ p q m.1
          (dolbeaultConstantClosed Λ p q a)).2
        rw [torusDolbeaultClosedHoloWedge_val] at hmem
        change TorusSmoothForm.castForm Λ e_deg.symm
          (wedgeOneForm Λ (oneCovectorToCLM m.1.val) (TorusSmoothForm.constant Λ (p + q) a.val)) ∈
          torusDolbeaultClosed Λ (p + 1) q at hmem
        rw [wedgeOne_constant, hcast_const] at hmem
        have hp := (mem_torusPureForms_iff Λ (p + 1) _).1
          (((mem_torusDolbeaultClosed_iff Λ (p + 1) q _).1 hmem).1) 0
        have hl : (TorusSmoothForm.constant Λ ((p + 1) + q) bCast).lift 0 = bCast :=
          congrFun (TorusSmoothForm.lift_constant (k := (p + 1) + q) Λ bCast) 0
        change TorusHodge.K ((TorusSmoothForm.constant Λ ((p + 1) + q) bCast).lift 0) =
            TorusHodge.Spectral.weight ((p + 1) + q) (p + 1) •
              (TorusSmoothForm.constant Λ ((p + 1) + q) bCast).lift 0 at hp
        rw [hl] at hp
        exact (mem_torusPureCovectors_iff (p + 1) q _).2 hp
      have hclass_holo :
          torusDolbeaultHoloWedge Λ p q m.1 (torusDolbeaultClass Λ p q a) =
            torusDolbeaultClass Λ (p + 1) q ⟨bCast, hbCast_mem⟩ := by
        rw [torusDolbeaultClass_eq_mkQ_dolbeaultConstantClosed Λ p q a,
          torusDolbeaultHoloWedge_mkQ,
          torusDolbeaultClass_eq_mkQ_dolbeaultConstantClosed Λ (p + 1) q ⟨bCast, hbCast_mem⟩]
        congr 1; apply Subtype.ext
        change (torusDolbeaultClosedHoloWedge Λ p q m.1 (dolbeaultConstantClosed Λ p q a)).val =
          TorusSmoothForm.constant Λ ((p + 1) + q) bCast
        rw [torusDolbeaultClosedHoloWedge_val]
        exact (congrArg (TorusSmoothForm.castForm Λ e_deg.symm)
          (wedgeOne_constant Λ (p + q) (oneCovectorToCLM m.1.val) a.val)).trans hcast_const
      rw [hclass_holo, hclass_anti]
      have h1 : dolbeaultToAlt Λ ((p + q) + 1)
          (torusTotalDolbeaultLof Λ (p + 1) q (torusDolbeaultClass Λ (p + 1) q ⟨bCast, hbCast_mem⟩)) =
          bCov := by
        have haux : ∀ (mdeg : ℕ) (hm : (p + 1) + q = mdeg) (c : Alt mdeg W)
            (hc : hm.symm ▸ c ∈ torusPureCovectors (E := W) (p + 1) q),
            dolbeaultToAlt Λ mdeg
              (torusTotalDolbeaultLof Λ (p + 1) q
                (torusDolbeaultClass Λ (p + 1) q ⟨hm.symm ▸ c, hc⟩)) = c := by
          intro mdeg hm c hc
          subst hm
          exact dolbeaultToAlt_lof_class_same Λ (p + 1) q ⟨c, hc⟩
        exact haux ((p + q) + 1) e_deg bCov hbCast_mem
      have h2 : dolbeaultToAlt Λ ((p + q) + 1)
          (torusTotalDolbeaultLof Λ p (q + 1)
            (torusDolbeaultClass Λ p (q + 1)
              ⟨leftWedge (oneCovectorToCLM m.2.val) a.val, hbAnti_mem⟩)) =
          leftWedge (oneCovectorToCLM m.2.val) a.val :=
        dolbeaultToAlt_lof_class_same Λ p (q + 1) _
      rw [h1, h2]
      ext v
      simp only [bCov, ContinuousAlternatingMap.add_apply, leftWedge_apply,
        _root_.add_apply, add_mul, zsmul_add, Finset.sum_add_distrib]
    · rw [dolbeaultToAlt_lof_of_ne Λ (by omega), dolbeaultToAlt_lof_of_ne Λ (by omega),
        dolbeaultToAlt_lof_of_ne Λ hpk, add_zero]
      ext v; simp [leftWedge_apply]

end DolbeaultToAlt

/-! ### 2. Unified coordinate `(1, 1)`-form representation for Riemann and Poincaré classes -/

section BilinearOneOneBridge

/-- Normalized holomorphic `(1, 0)` generator `u_a = (i / 2) dz_a` in `DolbeaultCohomology ℂ d`. -/
def normHolo (d : ℕ) (a : Fin d) : DolbeaultCohomology ℂ d :=
  (Complex.I / 2) • ExteriorAlgebra.ι ℂ (Pi.single a (1 : ℂ), (0 : Fin d → ℂ))

/-- Normalized antiholomorphic `(0, 1)` generator `v̄_b = dzBar_b` in `DolbeaultCohomology ℂ d`. -/
def normAnti (d : ℕ) (b : Fin d) : DolbeaultCohomology ℂ d :=
  ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), Pi.single b (1 : ℂ))

/-- Diagonal normalized `(1, 1)` generator `ω_a = u_a * v̄_a = (i / 2) dz_a ∧ dzBar_a` evaluating to
`+1` on `![B a, I • B a]`. -/
def normOmega (d : ℕ) (a : Fin d) : DolbeaultCohomology ℂ d :=
  normHolo d a * normAnti d a

lemma coordDolbeaultEquiv_ι_mul {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (p : CotangentSpace ℂ d) (y : DolbeaultCohomology ℂ d) :
    coordDolbeaultEquiv Λ B (ExteriorAlgebra.ι ℂ p * y) =
      torusTotalOneWedge Λ (coordPairToInvOneFormsEquiv B p) (coordDolbeaultEquiv Λ B y) := by
  simp only [coordDolbeaultEquiv_apply]
  change torusExteriorToDolbeault Λ (coordToInvExterior B (ExteriorAlgebra.ι ℂ p * y)) = _
  rw [map_mul]
  have hι : coordToInvExterior B (ExteriorAlgebra.ι ℂ p) =
      ExteriorAlgebra.ι ℂ (coordPairToInvOneFormsEquiv B p) := by
    simp [coordToInvExterior, coordToInvExteriorEquiv, exteriorAlgebraMapEquiv]
    rfl
  rw [hι, torusExteriorToDolbeault_ι_mul']
  rfl

lemma oneCovectorToCLM_coordPair {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (p : CotangentSpace ℂ d) :
    oneCovectorToCLM (coordPairToInvOneFormsEquiv B p).1.val +
      oneCovectorToCLM (coordPairToInvOneFormsEquiv B p).2.val =
      (∑ i : Fin d, p.1 i • TorusLefschetz.holomorphicCoordinate B i) +
        (∑ i : Fin d, p.2 i • TorusLefschetz.conjugateCoordinate B i) := by
  have hp : coordPairToInvOneFormsEquiv B p = (coordHoloCovector B p.1, coordAntiCovector B p.2) := by
    simp [coordPairToInvOneFormsEquiv]
  rw [hp]
  dsimp only
  rw [coordHoloCovector_val, coordAntiCovector_val,
    oneCovectorToCLM_clmToOneCovector, oneCovectorToCLM_clmToOneCovector]

lemma dolbeaultToAlt_normHolo_mul_normAnti {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (a b : Fin d) :
    (∀ k : ℕ, k ≠ 2 →
      dolbeaultToAlt Λ k (coordDolbeaultEquiv Λ B (normHolo d a * normAnti d b)) = 0) ∧
    (∀ w₁ w₂ : W,
      dolbeaultToAlt Λ 2 (coordDolbeaultEquiv Λ B (normHolo d a * normAnti d b)) ![w₁, w₂] =
        (Complex.I / 2) *
          (B.repr w₁ a * starRingEnd ℂ (B.repr w₂ b) -
            B.repr w₂ a * starRingEnd ℂ (B.repr w₁ b))) := by
  let pHolo : CotangentSpace ℂ d := (Pi.single a (1 : ℂ), (0 : Fin d → ℂ))
  let pAnti : CotangentSpace ℂ d := ((0 : Fin d → ℂ), Pi.single b (1 : ℂ))
  have hexpr : coordDolbeaultEquiv Λ B (normHolo d a * normAnti d b) =
      (Complex.I / 2) •
        torusTotalOneWedge Λ (coordPairToInvOneFormsEquiv B pHolo)
          (torusTotalOneWedge Λ (coordPairToInvOneFormsEquiv B pAnti)
            (torusTotalUnit Λ)) := by
    change coordDolbeaultEquiv Λ B
      (((Complex.I / 2) • ExteriorAlgebra.ι ℂ pHolo) * ExteriorAlgebra.ι ℂ pAnti) = _
    have h1 : ExteriorAlgebra.ι ℂ pAnti = ExteriorAlgebra.ι ℂ pAnti * 1 := (mul_one _).symm
    rw [smul_mul_assoc, map_smul, coordDolbeaultEquiv_ι_mul, h1,
      coordDolbeaultEquiv_ι_mul, coordDolbeaultEquiv_one]
  have hl_holo : oneCovectorToCLM (coordPairToInvOneFormsEquiv B pHolo).1.val +
      oneCovectorToCLM (coordPairToInvOneFormsEquiv B pHolo).2.val =
      TorusLefschetz.holomorphicCoordinate B a := by
    rw [oneCovectorToCLM_coordPair]
    ext w
    simp only [pHolo, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia
      rw [Pi.single_eq_of_ne hia, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hl_anti : oneCovectorToCLM (coordPairToInvOneFormsEquiv B pAnti).1.val +
      oneCovectorToCLM (coordPairToInvOneFormsEquiv B pAnti).2.val =
      TorusLefschetz.conjugateCoordinate B b := by
    rw [oneCovectorToCLM_coordPair]
    ext w
    simp only [pAnti, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hib
      rw [Pi.single_eq_of_ne hib, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hexpr]
  constructor
  · intro k hk2
    rw [map_smul]
    cases k with
    | zero =>
      rw [dolbeaultToAlt_oneWedge_zero, smul_zero]
    | succ k =>
      cases k with
      | zero =>
        rw [dolbeaultToAlt_oneWedge_succ, dolbeaultToAlt_oneWedge_zero]
        ext v; simp [leftWedge_apply]
      | succ k =>
        have hkne0 : k ≠ 0 := by omega
        rw [dolbeaultToAlt_oneWedge_succ, dolbeaultToAlt_oneWedge_succ,
          dolbeaultToAlt_unit_of_ne Λ hkne0]
        ext v; simp [leftWedge_apply]
  · intro w₁ w₂
    rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    congr 1
    rw [dolbeaultToAlt_oneWedge_succ, dolbeaultToAlt_oneWedge_succ,
      dolbeaultToAlt_unit_zero, hl_holo, hl_anti]
    have hunit : (torusPureUnitCovector (E := W)).val = TorusLefschetz.unitCov := rfl
    rw [hunit, TorusLefschetz.leftWedge_pair_unit]
    simp [TorusLefschetz.holomorphicCoordinate, TorusLefschetz.conjugateCoordinate,
      Module.Basis.coord_apply]

/-- Master coordinate representation theorem for any alternating real bilinear form `Bil` whose
values on a complex basis `B` satisfy `Bil(B i, B j) = 0`, `Bil(I • B i, I • B j) = 0`, and
`Bil(B i, I • B j) = H i j` for a real symmetric matrix `H`. -/
theorem coordDolbeaultEquiv_altTwoOfBilin_symm {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (Bil : LinearMap.BilinForm ℝ W) (hAlt : Bil.IsAlt)
    (H : Matrix (Fin d) (Fin d) ℝ) (hSymm : ∀ i j : Fin d, H i j = H j i)
    (hBB : ∀ i j : Fin d, Bil (B i) (B j) = 0)
    (hBI : ∀ i j : Fin d, Bil (B i) (Complex.I • B j) = H i j)
    (hII : ∀ i j : Fin d, Bil (Complex.I • B i) (Complex.I • B j) = 0) :
    deRhamToTotalDolbeault Λ 2 (torusDeRhamEquiv Λ 2 (altTwoOfBilin Bil)) =
      coordDolbeaultEquiv Λ B
        (∑ a : Fin d, ∑ b : Fin d, (H a b : ℂ) • (normHolo d a * normAnti d b)) := by
  rw [torusTotalDolbeault_ext_alt]
  intro k
  let F : DolbeaultCohomology ℂ d →ₗ[ℂ] Alt k W :=
    (dolbeaultToAlt Λ k).comp (coordDolbeaultEquiv Λ B).toLinearMap
  change dolbeaultToAlt Λ k (deRhamToTotalDolbeault Λ 2 (torusDeRhamEquiv Λ 2 (altTwoOfBilin Bil))) =
    F (∑ a : Fin d, ∑ b : Fin d, (H a b : ℂ) • (normHolo d a * normAnti d b))
  by_cases hk : k = 2
  · subst hk
    rw [dolbeaultToAlt_deRhamToTotalDolbeault_same]
    let RFrame : Module.Basis (Fin (d * 2)) ℝ W := TorusLefschetzFrame.realFrame B
    let ePair : (Fin d × Bool) ≃ Fin (d * 2) := TorusLefschetzFrame.pairIndex d
    have hR_eval : ∀ (i : Fin d) (b : Bool),
        RFrame (ePair (i, b)) = if b then Complex.I • B i else B i := by
      intro i b
      have he : finProdFinEquiv.symm (ePair (i, b)) = (i, TorusLefschetzFrame.boolToFin b) :=
        finProdFinEquiv.symm_apply_apply (i, TorusLefschetzFrame.boolToFin b)
      change (TorusLefschetzFrame.realFrame B) (ePair (i, b)) = _
      rw [TorusLefschetzFrame.realFrame, Module.Basis.reindex_apply, he,
        Module.Basis.smulTower'_apply]
      cases b <;> simp [TorusLefschetzFrame.boolToFin]
    let rhsAlt : Alt 2 W :=
      F (∑ a : Fin d, ∑ b : Fin d, (H a b : ℂ) • (normHolo d a * normAnti d b))
    change altTwoOfBilin Bil = rhsAlt
    have hA : (altTwoOfBilin Bil).toAlternatingMap = rhsAlt.toAlternatingMap := by
      apply RFrame.ext_alternating
      intro f _
      have hf_tuple : RFrame ∘ f = ![RFrame (f 0), RFrame (f 1)] := by
        funext t; fin_cases t <;> rfl
      change (altTwoOfBilin Bil) (RFrame ∘ f) = rhsAlt (RFrame ∘ f)
      dsimp only [rhsAlt]
      rw [hf_tuple, altTwoOfBilin_apply_of_isAlt Bil hAlt,
        map_sum F, ContinuousAlternatingMap.sum_apply]
      have hinner : ∀ a : Fin d,
          (F (∑ b : Fin d, (H a b : ℂ) • (normHolo d a * normAnti d b)))
            ![RFrame (f 0), RFrame (f 1)] =
          ∑ b : Fin d, (H a b : ℂ) *
            ((Complex.I / 2) *
              (B.repr (RFrame (f 0)) a * starRingEnd ℂ (B.repr (RFrame (f 1)) b) -
                B.repr (RFrame (f 1)) a * starRingEnd ℂ (B.repr (RFrame (f 0)) b))) := by
        intro a
        rw [map_sum F, ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul F, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        congr 1
        exact (dolbeaultToAlt_normHolo_mul_normAnti Λ B a b).2 (RFrame (f 0)) (RFrame (f 1))
      simp_rw [hinner]
      obtain ⟨⟨i, b₁⟩, hi⟩ := ePair.surjective (f 0)
      obtain ⟨⟨j, b₂⟩, hj⟩ := ePair.surjective (f 1)
      rw [← hi, ← hj, hR_eval i b₁, hR_eval j b₂]
      have hIB : Bil (Complex.I • B i) (B j) = -H i j := by
        rw [← hAlt.neg_eq (B j) (Complex.I • B i), hBI j i, hSymm j i]
      have hrepr_B : ∀ x y : Fin d, B.repr (B x) y = if x = y then 1 else 0 := by
        intro x y; rw [B.repr_self, Finsupp.single_apply]
      have hrepr_IB : ∀ x y : Fin d, B.repr (Complex.I • B x) y = if x = y then Complex.I else 0 := by
        intro x y
        rw [map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        split_ifs <;> simp
      cases b₁ <;> cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte, hBB, Complex.ofReal_zero, hrepr_B]
        have h1 : ∀ a : Fin d,
            ∑ b : Fin d, (H a b : ℂ) * ((Complex.I / 2) *
              ((if i = a then (1 : ℂ) else 0) * (starRingEnd ℂ) (if j = b then (1 : ℂ) else 0) -
                (if j = a then (1 : ℂ) else 0) * (starRingEnd ℂ) (if i = b then (1 : ℂ) else 0))) =
            (if i = a then (H a j : ℂ) * (Complex.I / 2) else 0) -
              (if j = a then (H a i : ℂ) * (Complex.I / 2) else 0) := by
          intro a
          have hterm : ∀ b : Fin d,
              (H a b : ℂ) * ((Complex.I / 2) *
                ((if i = a then (1 : ℂ) else 0) * (starRingEnd ℂ) (if j = b then (1 : ℂ) else 0) -
                  (if j = a then (1 : ℂ) else 0) * (starRingEnd ℂ) (if i = b then (1 : ℂ) else 0))) =
              (if b = j then (if i = a then (H a j : ℂ) * (Complex.I / 2) else 0) else 0) -
                (if b = i then (if j = a then (H a i : ℂ) * (Complex.I / 2) else 0) else 0) := by
            intro b
            rw [mul_sub, mul_sub]
            congr 1
            · by_cases hbj : b = j
              · subst hbj; by_cases hia : i = a <;> simp [hia]
              · have hjb : j ≠ b := Ne.symm hbj; simp [hbj, hjb]
            · by_cases hbi : b = i
              · subst hbi; by_cases hja : j = a <;> simp [hja]
              · have hib : i ≠ b := Ne.symm hbi; simp [hbi, hib]
          simp_rw [hterm]
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [h1, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp only [↓reduceIte]; rw [hSymm i j]; ring
        · intro a _ haj; exact ite_eq_right (Ne.symm haj)
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ hai; exact ite_eq_right (Ne.symm hai)
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Bool.false_eq_true, ↓reduceIte, hBI, hrepr_B, hrepr_IB]
        have h1 : ∀ a : Fin d,
            ∑ b : Fin d, (H a b : ℂ) * ((Complex.I / 2) *
              ((if i = a then (1 : ℂ) else 0) * (starRingEnd ℂ) (if j = b then Complex.I else 0) -
                (if j = a then Complex.I else 0) * (starRingEnd ℂ) (if i = b then (1 : ℂ) else 0))) =
            (if i = a then (H a j : ℂ) / 2 else 0) +
              (if j = a then (H a i : ℂ) / 2 else 0) := by
          intro a
          have hterm : ∀ b : Fin d,
              (H a b : ℂ) * ((Complex.I / 2) *
                ((if i = a then (1 : ℂ) else 0) * (starRingEnd ℂ) (if j = b then Complex.I else 0) -
                  (if j = a then Complex.I else 0) * (starRingEnd ℂ) (if i = b then (1 : ℂ) else 0))) =
              (if b = j then (if i = a then (H a j : ℂ) / 2 else 0) else 0) +
                (if b = i then (if j = a then (H a i : ℂ) / 2 else 0) else 0) := by
            intro b
            rw [mul_sub, mul_sub, sub_eq_add_neg]
            congr 1
            · by_cases hbj : b = j
              · subst hbj
                by_cases hia : i = a
                · simp [hia, Complex.conj_I]; ring_nf; simp [Complex.I_sq]; ring
                · simp [hia]
              · have hjb : j ≠ b := Ne.symm hbj; simp [hbj, hjb]
            · by_cases hbi : b = i
              · subst hbi
                by_cases hja : j = a
                · simp [hja]; ring_nf; simp [Complex.I_sq]; ring
                · simp [hja]
              · have hib : i ≠ b := Ne.symm hbi; simp [hbi, hib]
          simp_rw [hterm]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [h1, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp only [↓reduceIte]; rw [hSymm j i]; ring
        · intro a _ haj; exact ite_eq_right (Ne.symm haj)
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ hai; exact ite_eq_right (Ne.symm hai)
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Bool.false_eq_true, ↓reduceIte, hIB, Complex.ofReal_neg, hrepr_B, hrepr_IB]
        have h1 : ∀ a : Fin d,
            ∑ b : Fin d, (H a b : ℂ) * ((Complex.I / 2) *
              ((if i = a then Complex.I else 0) * (starRingEnd ℂ) (if j = b then (1 : ℂ) else 0) -
                (if j = a then (1 : ℂ) else 0) * (starRingEnd ℂ) (if i = b then Complex.I else 0))) =
            (if i = a then -((H a j : ℂ) / 2) else 0) +
              (if j = a then -((H a i : ℂ) / 2) else 0) := by
          intro a
          have hterm : ∀ b : Fin d,
              (H a b : ℂ) * ((Complex.I / 2) *
                ((if i = a then Complex.I else 0) * (starRingEnd ℂ) (if j = b then (1 : ℂ) else 0) -
                  (if j = a then (1 : ℂ) else 0) * (starRingEnd ℂ) (if i = b then Complex.I else 0))) =
              (if b = j then (if i = a then -((H a j : ℂ) / 2) else 0) else 0) +
                (if b = i then (if j = a then -((H a i : ℂ) / 2) else 0) else 0) := by
            intro b
            rw [mul_sub, mul_sub, sub_eq_add_neg]
            congr 1
            · by_cases hbj : b = j
              · subst hbj
                by_cases hia : i = a
                · simp [hia]; ring_nf; simp [Complex.I_sq]; ring
                · simp [hia]
              · have hjb : j ≠ b := Ne.symm hbj; simp [hbj, hjb]
            · by_cases hbi : b = i
              · subst hbi
                by_cases hja : j = a
                · simp [hja, Complex.conj_I]; ring_nf; simp [Complex.I_sq]; ring
                · simp [hja]
              · have hib : i ≠ b := Ne.symm hbi; simp [hbi, hib]
          simp_rw [hterm]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [h1, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp only [↓reduceIte]; rw [hSymm j i]; ring
        · intro a _ haj; exact ite_eq_right (Ne.symm haj)
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ hai; exact ite_eq_right (Ne.symm hai)
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [↓reduceIte, hII, Complex.ofReal_zero, hrepr_IB]
        have h1 : ∀ a : Fin d,
            ∑ b : Fin d, (H a b : ℂ) * ((Complex.I / 2) *
              ((if i = a then Complex.I else 0) * (starRingEnd ℂ) (if j = b then Complex.I else 0) -
                (if j = a then Complex.I else 0) * (starRingEnd ℂ) (if i = b then Complex.I else 0))) =
            (if i = a then (H a j : ℂ) * (Complex.I / 2) else 0) -
              (if j = a then (H a i : ℂ) * (Complex.I / 2) else 0) := by
          intro a
          have hterm : ∀ b : Fin d,
              (H a b : ℂ) * ((Complex.I / 2) *
                ((if i = a then Complex.I else 0) * (starRingEnd ℂ) (if j = b then Complex.I else 0) -
                  (if j = a then Complex.I else 0) * (starRingEnd ℂ) (if i = b then Complex.I else 0))) =
              (if b = j then (if i = a then (H a j : ℂ) * (Complex.I / 2) else 0) else 0) -
                (if b = i then (if j = a then (H a i : ℂ) * (Complex.I / 2) else 0) else 0) := by
            intro b
            rw [mul_sub, mul_sub]
            congr 1
            · by_cases hbj : b = j
              · subst hbj; by_cases hia : i = a <;> simp [hia, Complex.conj_I]
              · have hjb : j ≠ b := Ne.symm hbj; simp [hbj, hjb]
            · by_cases hbi : b = i
              · subst hbi; by_cases hja : j = a <;> simp [hja, Complex.conj_I]
              · have hib : i ≠ b := Ne.symm hbi; simp [hbi, hib]
          simp_rw [hterm]
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [h1, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp only [↓reduceIte]; rw [hSymm i j]; ring
        · intro a _ haj; exact ite_eq_right (Ne.symm haj)
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ hai; exact ite_eq_right (Ne.symm hai)
        · intro h; exact absurd (Finset.mem_univ _) h
    ext x
    exact DFunLike.congr_fun hA x
  · rw [dolbeaultToAlt_deRhamToTotalDolbeault_of_ne Λ (Ne.symm hk)]
    rw [map_sum F]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_sum F]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_smul F]
    change (H a b : ℂ) • dolbeaultToAlt Λ k (coordDolbeaultEquiv Λ B (normHolo d a * normAnti d b)) = 0
    rw [(dolbeaultToAlt_normHolo_mul_normAnti Λ B a b).1 k hk, smul_zero]

/-- Product `Fin 8` complex basis `(B × B)` on `V × V` (`0..3` on first `V`, `4..7` on second `V`). -/
def prodEightBasis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis (Fin 4) ℂ V) : Module.Basis (Fin 8) ℂ (V × V) :=
  (B.prod B).reindex finSumFinEquiv

/-- Triple `Fin 12` complex basis `(B × (B × B))` on `V × (V × V)` (`0..3` = fiber `y`,
`4..7` = base `x`, `8..11` = base `z`). -/
def tripleTwelveBasis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis (Fin 4) ℂ V) : Module.Basis (Fin 12) ℂ (V × (V × V)) :=
  (B.prod (prodEightBasis B)).reindex finSumFinEquiv

lemma prodEightBasis_castAdd {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis (Fin 4) ℂ V) (j : Fin 4) :
    prodEightBasis B (Fin.castAdd 4 j) = (B j, 0) := by
  dsimp [prodEightBasis]
  rw [Module.Basis.reindex_apply]
  have h : finSumFinEquiv.symm (Fin.castAdd 4 j) = Sum.inl j :=
    finSumFinEquiv.symm_apply_apply (Sum.inl j)
  rw [h, Module.Basis.prod_apply]
  rfl

lemma prodEightBasis_natAdd {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis (Fin 4) ℂ V) (j : Fin 4) :
    prodEightBasis B (Fin.natAdd 4 j) = (0, B j) := by
  dsimp [prodEightBasis]
  rw [Module.Basis.reindex_apply]
  have h : finSumFinEquiv.symm (Fin.natAdd 4 j) = Sum.inr j :=
    finSumFinEquiv.symm_apply_apply (Sum.inr j)
  rw [h, Module.Basis.prod_apply]
  rfl

lemma tripleTwelveBasis_y {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis (Fin 4) ℂ V) (j : Fin 4) :
    tripleTwelveBasis B (Fin.castAdd 8 j) = (B j, (0, 0)) := by
  dsimp [tripleTwelveBasis]
  rw [Module.Basis.reindex_apply]
  have h : finSumFinEquiv.symm (Fin.castAdd 8 j) = Sum.inl j :=
    finSumFinEquiv.symm_apply_apply (Sum.inl j)
  rw [h, Module.Basis.prod_apply]
  rfl

lemma tripleTwelveBasis_x {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis (Fin 4) ℂ V) (j : Fin 4) :
    tripleTwelveBasis B (Fin.natAdd 4 (Fin.castAdd 4 j)) = (0, (B j, 0)) := by
  dsimp [tripleTwelveBasis]
  rw [Module.Basis.reindex_apply]
  have h : finSumFinEquiv.symm (Fin.natAdd 4 (Fin.castAdd 4 j)) = Sum.inr (Fin.castAdd 4 j) :=
    finSumFinEquiv.symm_apply_apply (Sum.inr (Fin.castAdd 4 j))
  rw [h, Module.Basis.prod_apply]
  change ((0 : V), prodEightBasis B (Fin.castAdd 4 j)) = _
  rw [prodEightBasis_castAdd]

lemma tripleTwelveBasis_z {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis (Fin 4) ℂ V) (j : Fin 4) :
    tripleTwelveBasis B (Fin.natAdd 4 (Fin.natAdd 4 j)) = (0, (0, B j)) := by
  dsimp [tripleTwelveBasis]
  rw [Module.Basis.reindex_apply]
  have h : finSumFinEquiv.symm (Fin.natAdd 4 (Fin.natAdd 4 j)) = Sum.inr (Fin.natAdd 4 j) :=
    finSumFinEquiv.symm_apply_apply (Sum.inr (Fin.natAdd 4 j))
  rw [h, Module.Basis.prod_apply]
  change ((0 : V), prodEightBasis B (Fin.natAdd 4 j)) = _
  rw [prodEightBasis_natAdd]

lemma riemannForm_bilin_on_orthonormal {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    {L : Submodule ℤ V} (R : RiemannForm L)
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0) :
    (∀ i j : Fin 4, R.bilin (B i) (B j) = 0) ∧
    (∀ i j : Fin 4, R.bilin (B i) (Complex.I • B j) = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, R.bilin (Complex.I • B i) (Complex.I • B j) = 0) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · have h := congrArg Complex.im (hB i j)
    rw [RiemannForm.toSesq_apply] at h
    split_ifs at h <;> simpa using h
  · have h := congrArg Complex.re (hB i j)
    rw [RiemannForm.toSesq_apply] at h
    split_ifs at h with hij <;> simp [hij] at h ⊢ <;> exact h
  · rw [R.compatible]
    have h := congrArg Complex.im (hB i j)
    rw [RiemannForm.toSesq_apply] at h
    split_ifs at h <;> simpa using h

/-- Coordinate representation of `thetaDolbeault L R` in any `R.toSesq`-orthonormal basis `B`. -/
theorem thetaDolbeault_coord {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0) :
    thetaDolbeault L R = coordDolbeaultEquiv L B (∑ j : Fin 4, normOmega 4 j) := by
  obtain ⟨hBB, hBI, hII⟩ := riemannForm_bilin_on_orthonormal R B hB
  unfold thetaDolbeault
  rw [coordDolbeaultEquiv_altTwoOfBilin_symm L B R.bilin R.alternating
    (1 : Matrix (Fin 4) (Fin 4) ℝ)
    (fun i j => by simp [Matrix.one_apply, eq_comm])
    hBB (fun i j => by simpa [Matrix.one_apply] using hBI i j) hII]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [normOmega]
  · intro b _ hba; simp [Ne.symm hba]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Coordinate representation of `rmThetaDolbeault L R Φ` in an `R.toSesq`-orthonormal RM eigenbasis `B`. -/
theorem rmThetaDolbeault_coord {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (t : ℕ) (Φ : V →L[ℂ] V)
    (hRM : IsPolarizedRealMult L R t Φ)
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0)
    (hEig : ∀ i : Fin 4,
      Φ (B i) = (if i.val < 2 then (Real.sqrt (t : ℝ) : ℂ) else -(Real.sqrt (t : ℝ) : ℂ)) • B i) :
    rmThetaDolbeault L R Φ =
      coordDolbeaultEquiv L B
        ((Real.sqrt (t : ℝ) : ℂ) • (normOmega 4 0 + normOmega 4 1 - normOmega 4 2 - normOmega 4 3)) := by
  obtain ⟨hBB, hBI, hII⟩ := riemannForm_bilin_on_orthonormal R B hB
  rcases hRM with ⟨_, _, _, _, hΦ_selfAdj⟩
  let BΦ : LinearMap.BilinForm ℝ V :=
    R.bilin.comp (Φ.toLinearMap.restrictScalars ℝ) LinearMap.id
  have hBΦ_alt : BΦ.IsAlt := by
    intro u
    change R.bilin (Φ u) u = 0
    have h1 := hΦ_selfAdj u u
    have h2 := (R.alternating.neg_eq (Φ u) u).symm
    linarith
  let eigR : Fin 4 → ℝ := fun i => if i.val < 2 then Real.sqrt (t : ℝ) else -Real.sqrt (t : ℝ)
  have hΦ_real : ∀ i : Fin 4, Φ (B i) = eigR i • B i := by
    intro i
    rw [hEig i, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 1
    dsimp [eigR]
    split_ifs <;> push_cast <;> rfl
  let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal eigR
  unfold rmThetaDolbeault
  rw [coordDolbeaultEquiv_altTwoOfBilin_symm L B BΦ hBΦ_alt H
    (fun i j => by
      by_cases hij : i = j
      · subst hij; rfl
      · simp [H, hij, Ne.symm hij])
    (fun i j => by
      change R.bilin (Φ (B i)) (B j) = 0
      rw [hΦ_real i, R.bilin.map_smul (eigR i) (B i), LinearMap.smul_apply, hBB i j, smul_zero])
    (fun i j => by
      change R.bilin (Φ (B i)) (Complex.I • B j) = H i j
      rw [hΦ_real i, R.bilin.map_smul (eigR i) (B i), LinearMap.smul_apply, hBI i j, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [H]
      · simp [H, hij])
    (fun i j => by
      change R.bilin (Φ (Complex.I • B i)) (Complex.I • B j) = 0
      rw [map_smul Φ Complex.I (B i), R.compatible, hΦ_real i,
        R.bilin.map_smul (eigR i) (B i), LinearMap.smul_apply, hBB i j, smul_zero])]
  congr 1
  have hsum : ∑ a : Fin 4, ∑ b : Fin 4, (H a b : ℂ) • (normHolo 4 a * normAnti 4 b) =
      ∑ a : Fin 4, (eigR a : ℂ) • normOmega 4 a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [H, normOmega]
    · intro b _ hba; simp [H, Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Fin.sum_univ_four]
  dsimp [eigR]
  norm_num
  module

/-- Coordinate representation of `weilPolarizationDolbeault L R q` in `prodEightBasis B`. -/
theorem weilPolarizationDolbeault_coord {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (q : ℚ) (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0) :
    weilPolarizationDolbeault L R q =
      coordDolbeaultEquiv (prodLattice L L) (prodEightBasis B)
        (∑ a : Fin 8, (if a.val < 4 then (q : ℂ) else 1) • normOmega 8 a) := by
  obtain ⟨hBB, hBI, hII⟩ := riemannForm_bilin_on_orthonormal R B hB
  let B₂ := prodEightBasis B
  let p₁ : V × V →ₗ[ℝ] V := LinearMap.fst ℝ V V
  let p₂ : V × V →ₗ[ℝ] V := LinearMap.snd ℝ V V
  let BΞ : LinearMap.BilinForm ℝ (V × V) :=
    (q : ℝ) • R.bilin.comp p₁ p₁ + R.bilin.comp p₂ p₂
  have hBΞ_alt : BΞ.IsAlt := fun u => by
    change (q : ℝ) * R.bilin u.1 u.1 + R.bilin u.2 u.2 = 0
    simp [R.alternating u.1, R.alternating u.2]
  let wR : Fin 8 → ℝ := fun a => if a.val < 4 then (q : ℝ) else 1
  let H : Matrix (Fin 8) (Fin 8) ℝ := Matrix.diagonal wR
  have hsplit8 : ∀ a : Fin 8,
      (∃ i : Fin 4, a = Fin.castAdd 4 i) ∨
      (∃ i : Fin 4, a = Fin.natAdd 4 i) := by
    intro a
    by_cases ha : a.val < 4
    · exact Or.inl ⟨⟨a.val, ha⟩, by ext; rfl⟩
    · exact Or.inr ⟨⟨a.val - 4, by omega⟩, by ext; dsimp; omega⟩
  unfold weilPolarizationDolbeault
  rw [coordDolbeaultEquiv_altTwoOfBilin_symm (prodLattice L L) B₂ BΞ hBΞ_alt H
    (fun i j => by
      by_cases hij : i = j
      · subst hij; rfl
      · simp [H, hij, Ne.symm hij])
    (fun a b => by
      change (q : ℝ) * R.bilin (B₂ a).1 (B₂ b).1 + R.bilin (B₂ a).2 (B₂ b).2 = 0
      dsimp only [B₂]
      rcases hsplit8 a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases hsplit8 b with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        (try rw [prodEightBasis_castAdd]) <;>
        (try rw [prodEightBasis_castAdd]) <;>
        (try rw [prodEightBasis_natAdd]) <;>
        (try rw [prodEightBasis_natAdd]) <;>
        simp [hBB])
    (fun a b => by
      change (q : ℝ) * R.bilin (B₂ a).1 (Complex.I • (B₂ b).1) +
        R.bilin (B₂ a).2 (Complex.I • (B₂ b).2) = H a b
      dsimp only [B₂]
      rcases hsplit8 a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases hsplit8 b with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [prodEightBasis_castAdd, prodEightBasis_castAdd]
        have hai : (Fin.castAdd 4 i).val < 4 := i.isLt
        by_cases hij : i = j
        · subst hij
          have hdiag : H (Fin.castAdd 4 i) (Fin.castAdd 4 i) = q := by
            dsimp [H]; rw [Matrix.diagonal_apply_eq]; exact ite_eq_left hai
          rw [hdiag]; simp [hBI]
        · have hne : Fin.castAdd 4 i ≠ Fin.castAdd 4 j := fun h => hij (Fin.castAdd_inj.mp h)
          have hdiag : H (Fin.castAdd 4 i) (Fin.castAdd 4 j) = 0 :=
            Matrix.diagonal_apply_ne wR hne
          rw [hdiag]; simp [hij, hBI]
      · rw [prodEightBasis_castAdd, prodEightBasis_natAdd]
        have hne : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
          intro h; have := congrArg Fin.val h; change i.val = 4 + j.val at this; omega
        have hdiag : H (Fin.castAdd 4 i) (Fin.natAdd 4 j) = 0 :=
          Matrix.diagonal_apply_ne wR hne
        rw [hdiag]; simp
      · rw [prodEightBasis_natAdd, prodEightBasis_castAdd]
        have hne : Fin.natAdd 4 i ≠ Fin.castAdd 4 j := by
          intro h; have := congrArg Fin.val h; change 4 + i.val = j.val at this; omega
        have hdiag : H (Fin.natAdd 4 i) (Fin.castAdd 4 j) = 0 :=
          Matrix.diagonal_apply_ne wR hne
        rw [hdiag]; simp
      · rw [prodEightBasis_natAdd, prodEightBasis_natAdd]
        have hai : ¬ (Fin.natAdd 4 i).val < 4 := by change ¬ 4 + i.val < 4; omega
        by_cases hij : i = j
        · subst hij
          have hdiag : H (Fin.natAdd 4 i) (Fin.natAdd 4 i) = 1 := by
            dsimp [H]; rw [Matrix.diagonal_apply_eq]; exact ite_eq_right hai
          rw [hdiag]; simp [hBI]
        · have hne : Fin.natAdd 4 i ≠ Fin.natAdd 4 j := by
            intro h; apply hij; ext; have := congrArg Fin.val h
            change 4 + i.val = 4 + j.val at this; omega
          have hdiag : H (Fin.natAdd 4 i) (Fin.natAdd 4 j) = 0 :=
            Matrix.diagonal_apply_ne wR hne
          rw [hdiag]; simp [hij, hBI])
    (fun a b => by
      change (q : ℝ) * R.bilin (Complex.I • (B₂ a).1) (Complex.I • (B₂ b).1) +
        R.bilin (Complex.I • (B₂ a).2) (Complex.I • (B₂ b).2) = 0
      dsimp only [B₂]
      rcases hsplit8 a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases hsplit8 b with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        (try rw [prodEightBasis_castAdd]) <;>
        (try rw [prodEightBasis_castAdd]) <;>
        (try rw [prodEightBasis_natAdd]) <;>
        (try rw [prodEightBasis_natAdd]) <;>
        simp [hII])]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · have hHa : H a a = wR a := Matrix.diagonal_apply_eq wR a
    rw [hHa]
    dsimp only [normOmega]
    congr 1
    dsimp [wR]
    split_ifs <;> simp
  · intro b _ hba; simp [H, Ne.symm hba]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Coordinate representation of `poincareDolbeaultOnTriple L R` in `tripleTwelveBasis B`. -/
theorem poincareDolbeaultOnTriple_coord {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0) :
    poincareDolbeaultOnTriple L R =
      coordDolbeaultEquiv (prodLattice L (prodLattice L L)) (tripleTwelveBasis B)
        (∑ j : Fin 4,
          (normHolo 12 (Fin.castAdd 8 j) * normAnti 12 (Fin.natAdd 4 (Fin.natAdd 4 j)) +
            normHolo 12 (Fin.natAdd 4 (Fin.natAdd 4 j)) * normAnti 12 (Fin.castAdd 8 j))) := by
  obtain ⟨hBB, hBI, hII⟩ := riemannForm_bilin_on_orthonormal R B hB
  let Λ₃ := prodLattice L (prodLattice L L)
  let B₃ := tripleTwelveBasis B
  let pY : (V × (V × V)) →ₗ[ℝ] V := LinearMap.fst ℝ V (V × V)
  let pZ : (V × (V × V)) →ₗ[ℝ] V := (LinearMap.snd ℝ V V).comp (LinearMap.snd ℝ V (V × V))
  let BP : LinearMap.BilinForm ℝ (V × (V × V)) :=
    R.bilin.comp pY pZ + R.bilin.comp pZ pY
  have hBP_alt : BP.IsAlt := fun u => by
    change R.bilin u.1 u.2.2 + R.bilin u.2.2 u.1 = 0
    linarith [R.alternating.neg_eq u.1 u.2.2]
  let H : Matrix (Fin 12) (Fin 12) ℝ := fun a b =>
    if (a.val < 4 ∧ b.val = 8 + a.val) ∨ (b.val < 4 ∧ a.val = 8 + b.val) then 1 else 0
  have hsplit12 : ∀ a : Fin 12,
      (∃ i : Fin 4, a = Fin.castAdd 8 i) ∨
      (∃ i : Fin 4, a = Fin.natAdd 4 (Fin.castAdd 4 i)) ∨
      (∃ i : Fin 4, a = Fin.natAdd 4 (Fin.natAdd 4 i)) := by
    intro a
    by_cases h1 : a.val < 4
    · exact Or.inl ⟨⟨a.val, h1⟩, by ext; rfl⟩
    · by_cases h2 : a.val < 8
      · exact Or.inr (Or.inl ⟨⟨a.val - 4, by omega⟩, by ext; dsimp; omega⟩)
      · exact Or.inr (Or.inr ⟨⟨a.val - 8, by omega⟩, by ext; dsimp; omega⟩)
  unfold poincareDolbeaultOnTriple
  rw [coordDolbeaultEquiv_altTwoOfBilin_symm Λ₃ B₃ BP hBP_alt H
    (fun a b => by
      dsimp [H]
      by_cases h : (a.val < 4 ∧ b.val = 8 + a.val) ∨ (b.val < 4 ∧ a.val = 8 + b.val)
      · have h' : (b.val < 4 ∧ a.val = 8 + b.val) ∨ (a.val < 4 ∧ b.val = 8 + a.val) := h.symm
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : ¬ ((b.val < 4 ∧ a.val = 8 + b.val) ∨ (a.val < 4 ∧ b.val = 8 + a.val)) :=
          fun hc => h hc.symm
        rw [ite_eq_right h, ite_eq_right h'])
    (fun a b => by
      change R.bilin (B₃ a).1 (B₃ b).2.2 + R.bilin (B₃ a).2.2 (B₃ b).1 = 0
      dsimp only [B₃]
      rcases hsplit12 a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases hsplit12 b with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        (try rw [tripleTwelveBasis_y]) <;> (try rw [tripleTwelveBasis_y]) <;>
        (try rw [tripleTwelveBasis_x]) <;> (try rw [tripleTwelveBasis_x]) <;>
        (try rw [tripleTwelveBasis_z]) <;> (try rw [tripleTwelveBasis_z]) <;>
        simp [hBB])
    (fun a b => by
      change R.bilin (B₃ a).1 (Complex.I • (B₃ b).2.2) +
        R.bilin (B₃ a).2.2 (Complex.I • (B₃ b).1) = H a b
      dsimp only [B₃]
      rcases hsplit12 a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases hsplit12 b with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        (try rw [tripleTwelveBasis_y]) <;> (try rw [tripleTwelveBasis_y]) <;>
        (try rw [tripleTwelveBasis_x]) <;> (try rw [tripleTwelveBasis_x]) <;>
        (try rw [tripleTwelveBasis_z]) <;> (try rw [tripleTwelveBasis_z])
      · have hH0 : H (Fin.castAdd 8 i) (Fin.castAdd 8 j) = 0 := by
          dsimp [H]; rw [ite_eq_right]; omega
        rw [hH0]; simp
      · have hH0 : H (Fin.castAdd 8 i) (Fin.natAdd 4 (Fin.castAdd 4 j)) = 0 := by
          dsimp [H]; rw [ite_eq_right]; omega
        rw [hH0]; simp
      · change R.bilin (B i) (Complex.I • B j) + R.bilin 0 (Complex.I • (0 : V)) = _
        rw [smul_zero, R.bilin.map_zero₂, add_zero, hBI]
        by_cases hij : i = j
        · subst hij
          have hH1 : H (Fin.castAdd 8 i) (Fin.natAdd 4 (Fin.natAdd 4 i)) = 1 := by
            dsimp [H]; rw [ite_eq_left]; left
            exact ⟨i.isLt, by omega⟩
          rw [hH1, ite_eq_left rfl]
        · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
          have hH0 : H (Fin.castAdd 8 i) (Fin.natAdd 4 (Fin.natAdd 4 j)) = 0 := by
            dsimp [H]; rw [ite_eq_right]; omega
          rw [hH0, ite_eq_right hij]
      · have hH0 : H (Fin.natAdd 4 (Fin.castAdd 4 i)) (Fin.castAdd 8 j) = 0 := by
          dsimp [H]; rw [ite_eq_right]; omega
        rw [hH0]; simp
      · have hH0 : H (Fin.natAdd 4 (Fin.castAdd 4 i)) (Fin.natAdd 4 (Fin.castAdd 4 j)) = 0 := by
          dsimp [H]; rw [ite_eq_right]; omega
        rw [hH0]; simp
      · have hH0 : H (Fin.natAdd 4 (Fin.castAdd 4 i)) (Fin.natAdd 4 (Fin.natAdd 4 j)) = 0 := by
          dsimp [H]; rw [ite_eq_right]; omega
        rw [hH0]; simp
      · change R.bilin 0 (Complex.I • (0 : V)) + R.bilin (B i) (Complex.I • B j) = _
        rw [smul_zero, R.bilin.map_zero₂, zero_add, hBI]
        by_cases hij : i = j
        · subst hij
          have hH1 : H (Fin.natAdd 4 (Fin.natAdd 4 i)) (Fin.castAdd 8 i) = 1 := by
            dsimp [H]; rw [ite_eq_left]; right
            exact ⟨i.isLt, by omega⟩
          rw [hH1, ite_eq_left rfl]
        · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
          have hH0 : H (Fin.natAdd 4 (Fin.natAdd 4 i)) (Fin.castAdd 8 j) = 0 := by
            dsimp [H]; rw [ite_eq_right]; omega
          rw [hH0, ite_eq_right hij]
      · have hH0 : H (Fin.natAdd 4 (Fin.natAdd 4 i)) (Fin.natAdd 4 (Fin.castAdd 4 j)) = 0 := by
          dsimp [H]; rw [ite_eq_right]; omega
        rw [hH0]; simp
      · have hH0 : H (Fin.natAdd 4 (Fin.natAdd 4 i)) (Fin.natAdd 4 (Fin.natAdd 4 j)) = 0 := by
          dsimp [H]; rw [ite_eq_right]; omega
        rw [hH0]; simp)
    (fun a b => by
      change R.bilin (Complex.I • (B₃ a).1) (Complex.I • (B₃ b).2.2) +
        R.bilin (Complex.I • (B₃ a).2.2) (Complex.I • (B₃ b).1) = 0
      dsimp only [B₃]
      rcases hsplit12 a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases hsplit12 b with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        (try rw [tripleTwelveBasis_y]) <;> (try rw [tripleTwelveBasis_y]) <;>
        (try rw [tripleTwelveBasis_x]) <;> (try rw [tripleTwelveBasis_x]) <;>
        (try rw [tripleTwelveBasis_z]) <;> (try rw [tripleTwelveBasis_z]) <;>
        simp [hII])]
  congr 1
  rw [Fin.sum_univ_add (a := 4) (b := 8), Fin.sum_univ_add (a := 4) (b := 4)]
  have hmid : ∑ i : Fin 4, ∑ b : Fin 12,
      (H (Fin.natAdd 4 (Fin.castAdd 4 i)) b : ℂ) •
        (normHolo 12 (Fin.natAdd 4 (Fin.castAdd 4 i)) * normAnti 12 b) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
    have hH0 : H (Fin.natAdd 4 (Fin.castAdd 4 i)) b = 0 := by
      dsimp [H]; rw [ite_eq_right]; omega
    rw [hH0, Complex.ofReal_zero, zero_smul]
  rw [hmid, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · rw [Finset.sum_eq_single (Fin.natAdd 4 (Fin.natAdd 4 j))]
    · have hH1 : H (Fin.castAdd 8 j) (Fin.natAdd 4 (Fin.natAdd 4 j)) = 1 := by
        dsimp [H]; rw [ite_eq_left]; left; exact ⟨j.isLt, by omega⟩
      rw [hH1, Complex.ofReal_one, one_smul]
    · intro b _ hbj
      have hH0 : H (Fin.castAdd 8 j) b = 0 := by
        dsimp [H]; rw [ite_eq_right]
        rintro (⟨_, hb⟩ | ⟨_, hb⟩)
        · apply hbj; ext; change b.val = 4 + (4 + j.val); omega
        · change j.val = 8 + b.val at hb; omega
      rw [hH0, Complex.ofReal_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (Fin.castAdd 8 j)]
    · have hH1 : H (Fin.natAdd 4 (Fin.natAdd 4 j)) (Fin.castAdd 8 j) = 1 := by
        dsimp [H]; rw [ite_eq_left]; right; exact ⟨j.isLt, by omega⟩
      rw [hH1, Complex.ofReal_one, one_smul]
    · intro b _ hbj
      have hH0 : H (Fin.natAdd 4 (Fin.natAdd 4 j)) b = 0 := by
        dsimp [H]; rw [ite_eq_right]
        rintro (⟨_, hb⟩ | ⟨hb1, hb2⟩)
        · change 4 + (4 + j.val) < 4 at *; omega
        · apply hbj; ext; change 4 + (4 + j.val) = 8 + b.val at hb2; change b.val = j.val; omega
      rw [hH0, Complex.ofReal_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h

end BilinearOneOneBridge

/-! ### 3. Coordinate pullback `coordPullback` and IVHS matrix equation `F * M = M * F.map conj` -/

section PullbackAndIVHSBridge

/-- Matrix `[f]_{B₁ → B₂} : Matrix (Fin d₂) (Fin d₁) ℂ` of a complex-linear map `f : W₁ →L[ℂ] W₂`
with `f (B₁ i) = ∑ j, endoMatrix B₁ B₂ f j i • B₂ j`. -/
def endoMatrix {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    {d₁ d₂ : ℕ} (B₁ : Module.Basis (Fin d₁) ℂ W₁) (B₂ : Module.Basis (Fin d₂) ℂ W₂)
    (f : W₁ →L[ℂ] W₂) : Matrix (Fin d₂) (Fin d₁) ℂ :=
  fun j i => B₂.repr (f (B₁ i)) j

/-- Coordinate cotangent pullback `CotangentSpace ℂ d₂ →ₗ[ℂ] CotangentSpace ℂ d₁` along `f`. -/
def coordCotangentPullback {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    {d₁ d₂ : ℕ} (B₁ : Module.Basis (Fin d₁) ℂ W₁) (B₂ : Module.Basis (Fin d₂) ℂ W₂)
    (f : W₁ →L[ℂ] W₂) : CotangentSpace ℂ d₂ →ₗ[ℂ] CotangentSpace ℂ d₁ where
  toFun p :=
    (fun i => ∑ j : Fin d₂, p.1 j * endoMatrix B₁ B₂ f j i,
     fun i => ∑ j : Fin d₂, p.2 j * starRingEnd ℂ (endoMatrix B₁ B₂ f j i))
  map_add' p q := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum, RingHom.id_apply]

/-- Coordinate Dolbeault algebra pullback `DolbeaultCohomology ℂ d₂ →ₐ[ℂ] DolbeaultCohomology ℂ d₁`. -/
def coordPullback {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    {d₁ d₂ : ℕ} (B₁ : Module.Basis (Fin d₁) ℂ W₁) (B₂ : Module.Basis (Fin d₂) ℂ W₂)
    (f : W₁ →L[ℂ] W₂) : DolbeaultCohomology ℂ d₂ →ₐ[ℂ] DolbeaultCohomology ℂ d₁ :=
  ExteriorAlgebra.map (coordCotangentPullback B₁ B₂ f)

lemma leftWedge_compContinuousLinearMap {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (l : W₂ →L[ℝ] ℂ) {k : ℕ} (η : Alt k W₂) (f : W₁ →L[ℝ] W₂) :
    (leftWedge l η).compContinuousLinearMap f =
      leftWedge (l.comp f) (η.compContinuousLinearMap f) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, leftWedge_apply,
    ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

lemma repr_apply_endoMatrix {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    {d₁ d₂ : ℕ} (B₁ : Module.Basis (Fin d₁) ℂ W₁) (B₂ : Module.Basis (Fin d₂) ℂ W₂)
    (f : W₁ →L[ℂ] W₂) (w : W₁) (j : Fin d₂) :
    B₂.repr (f w) j = ∑ i : Fin d₁, endoMatrix B₁ B₂ f j i * B₁.repr w i := by
  conv_lhs => rw [← B₁.sum_repr w, map_sum, map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]; rfl

lemma oneCovectorToCLM_comp_pullback {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedSpace ℂ W₁]
    [IsScalarTower ℝ ℂ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedSpace ℂ W₂]
    [IsScalarTower ℝ ℂ W₂] [FiniteDimensional ℝ W₂]
    {d₁ d₂ : ℕ} (B₁ : Module.Basis (Fin d₁) ℂ W₁) (B₂ : Module.Basis (Fin d₂) ℂ W₂)
    (f : W₁ →L[ℂ] W₂) (p : CotangentSpace ℂ d₂) :
    (oneCovectorToCLM (coordPairToInvOneFormsEquiv B₂ p).1.val +
        oneCovectorToCLM (coordPairToInvOneFormsEquiv B₂ p).2.val).comp
      (f.restrictScalars ℝ) =
      oneCovectorToCLM (coordPairToInvOneFormsEquiv B₁ (coordCotangentPullback B₁ B₂ f p)).1.val +
        oneCovectorToCLM
          (coordPairToInvOneFormsEquiv B₁ (coordCotangentPullback B₁ B₂ f p)).2.val := by
  rw [oneCovectorToCLM_coordPair, oneCovectorToCLM_coordPair]
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
    TorusLefschetz.holomorphicCoordinate, TorusLefschetz.conjugateCoordinate,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
    Module.Basis.coord_apply, smul_eq_mul, coordCotangentPullback, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  · simp_rw [repr_apply_endoMatrix B₁ B₂ f w, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · simp_rw [repr_apply_endoMatrix B₁ B₂ f w, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma finrank_real_eq_two_mul_of_basis {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) :
    Module.finrank ℝ W = 2 * d := by
  have : FiniteDimensional ℂ W := B.finiteDimensional_of_finite
  rw [← Module.finrank_mul_finrank ℝ ℂ W, Complex.finrank_real_complex,
    Module.finrank_eq_card_basis B, Fintype.card_fin]

theorem dolbeaultToAlt_pullback {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedSpace ℂ W₁]
    [IsScalarTower ℝ ℂ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedSpace ℂ W₂]
    [IsScalarTower ℝ ℂ W₂] [FiniteDimensional ℝ W₂]
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    {d₁ : ℕ} (B₁ : Module.Basis (Fin d₁) ℂ W₁) (hd₁ : d₁ ≤ 12)
    (f : W₁ →L[ℂ] W₂) (k : ℕ) (y : TorusTotalDolbeault Λ₂) :
    dolbeaultToAlt Λ₁ k (torusTotalDolbeaultPullback Λ₁ Λ₂ f y) =
      (dolbeaultToAlt Λ₂ k y).compContinuousLinearMap (f.restrictScalars ℝ) := by
  by_cases hk : k < 25
  · unfold torusTotalDolbeaultPullback
    rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single k]
    · simp only [LinearMap.comp_apply, torusDeRhamLinearPullback, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dolbeaultToAlt_deRhamToTotalDolbeault_same]
      rfl
    · intro m _ hmk
      exact dolbeaultToAlt_deRhamToTotalDolbeault_of_ne Λ₁ hmk _
    · intro hmem
      exfalso; exact hmem (Finset.mem_range.mpr hk)
  · have hdim : Module.finrank ℝ W₁ < k := by
      have hr := finrank_real_eq_two_mul_of_basis B₁
      omega
    have h1 := alt_eq_zero_of_finrank_lt hdim
      (dolbeaultToAlt Λ₁ k (torusTotalDolbeaultPullback Λ₁ Λ₂ f y))
    have h2 := alt_eq_zero_of_finrank_lt hdim
      ((dolbeaultToAlt Λ₂ k y).compContinuousLinearMap (f.restrictScalars ℝ))
    rw [h1, h2]

/-- `torusTotalDolbeaultPullback Λ₁ Λ₂ f` intertwines `coordDolbeaultEquiv` with the algebra
homomorphism `coordPullback B₁ B₂ f` for all complex tori of complex dimension `≤ 12`. -/
theorem torusTotalDolbeaultPullback_coord {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedSpace ℂ W₁]
    [IsScalarTower ℝ ℂ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedSpace ℂ W₂]
    [IsScalarTower ℝ ℂ W₂] [FiniteDimensional ℝ W₂]
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    {d₁ d₂ : ℕ} (B₁ : Module.Basis (Fin d₁) ℂ W₁) (B₂ : Module.Basis (Fin d₂) ℂ W₂)
    (hd₁ : d₁ ≤ 12)
    (f : W₁ →L[ℂ] W₂) (x : DolbeaultCohomology ℂ d₂) :
    torusTotalDolbeaultPullback Λ₁ Λ₂ f (coordDolbeaultEquiv Λ₂ B₂ x) =
      coordDolbeaultEquiv Λ₁ B₁ (coordPullback B₁ B₂ f x) := by
  rw [torusTotalDolbeault_ext_alt]
  intro k
  rw [dolbeaultToAlt_pullback Λ₁ Λ₂ B₁ hd₁ f k]
  induction x using CliffordAlgebra.left_induction generalizing k with
  | algebraMap r =>
    have h1 : algebraMap ℂ (DolbeaultCohomology ℂ d₂) r =
        r • (1 : DolbeaultCohomology ℂ d₂) := Algebra.algebraMap_eq_smul_one r
    have h2 : coordPullback B₁ B₂ f (r • (1 : DolbeaultCohomology ℂ d₂)) =
        r • (1 : DolbeaultCohomology ℂ d₁) := by
      rw [map_smul, map_one]
    rw [h1, h2, LinearEquiv.map_smul, LinearEquiv.map_smul,
      coordDolbeaultEquiv_one, coordDolbeaultEquiv_one,
      LinearMap.map_smul, LinearMap.map_smul]
    change (r • dolbeaultToAlt Λ₂ k (torusTotalUnit Λ₂)).compContinuousLinearMap
        (f.restrictScalars ℝ) =
      r • dolbeaultToAlt Λ₁ k (torusTotalUnit Λ₁)
    cases k with
    | zero =>
      rw [dolbeaultToAlt_unit_zero, dolbeaultToAlt_unit_zero]
      ext v; rfl
    | succ k =>
      rw [dolbeaultToAlt_unit_of_ne Λ₂ (Nat.succ_ne_zero k),
        dolbeaultToAlt_unit_of_ne Λ₁ (Nat.succ_ne_zero k)]
      ext v; simp
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, ← hx₁ k, ← hx₂ k]
    ext v; rfl
  | ι_mul x₀ p ih =>
    let xE : DolbeaultCohomology ℂ d₂ := x₀
    have ihE : ∀ m : ℕ,
        (dolbeaultToAlt Λ₂ m (coordDolbeaultEquiv Λ₂ B₂ xE)).compContinuousLinearMap
          (f.restrictScalars ℝ) =
        dolbeaultToAlt Λ₁ m (coordDolbeaultEquiv Λ₁ B₁ (coordPullback B₁ B₂ f xE)) := ih
    change (dolbeaultToAlt Λ₂ k
        (coordDolbeaultEquiv Λ₂ B₂ (ExteriorAlgebra.ι ℂ p * xE))).compContinuousLinearMap
          (f.restrictScalars ℝ) =
      dolbeaultToAlt Λ₁ k
        (coordDolbeaultEquiv Λ₁ B₁ (coordPullback B₁ B₂ f (ExteriorAlgebra.ι ℂ p * xE)))
    have hmap : coordPullback B₁ B₂ f (ExteriorAlgebra.ι ℂ p * xE) =
        ExteriorAlgebra.ι ℂ (coordCotangentPullback B₁ B₂ f p) * coordPullback B₁ B₂ f xE := by
      rw [map_mul]
      congr 1
      exact ExteriorAlgebra.map_apply_ι (coordCotangentPullback B₁ B₂ f) p
    rw [hmap, coordDolbeaultEquiv_ι_mul, coordDolbeaultEquiv_ι_mul]
    cases k with
    | zero =>
      rw [dolbeaultToAlt_oneWedge_zero, dolbeaultToAlt_oneWedge_zero]
      ext v; rfl
    | succ k =>
      rw [dolbeaultToAlt_oneWedge_succ, dolbeaultToAlt_oneWedge_succ,
        leftWedge_compContinuousLinearMap, oneCovectorToCLM_comp_pullback, ihE k]

lemma coordDolbeaultEquiv_holGen_lof {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (g : Fin d → ℂ) :
    coordDolbeaultEquiv Λ B (ExteriorAlgebra.ι ℂ (g, (0 : Fin d → ℂ))) =
      torusTotalDolbeaultLof Λ 1 0 (torusDolbeaultClass Λ 1 0 (coordHoloCovector B g)) := by
  have h1 : ExteriorAlgebra.ι ℂ (g, (0 : Fin d → ℂ)) =
      ExteriorAlgebra.ι ℂ (g, (0 : Fin d → ℂ)) * 1 := (mul_one _).symm
  have hp : coordPairToInvOneFormsEquiv B (g, (0 : Fin d → ℂ)) =
      (coordHoloCovector B g, coordAntiCovector B 0) := by
    simp [coordPairToInvOneFormsEquiv]
  rw [h1, coordDolbeaultEquiv_ι_mul, coordDolbeaultEquiv_one, hp]
  change torusTotalHoloWedge Λ (coordHoloCovector B g) (torusTotalUnit Λ) +
      torusTotalAntiWedge Λ (coordAntiCovector B 0) (torusTotalUnit Λ) = _
  rw [map_zero, (torusTotalAntiWedge Λ).map_zero, LinearMap.zero_apply, add_zero,
    torusTotalHoloWedge_eq_cup, torusTotalDolbeaultCup_unit_right]

lemma coordDolbeaultEquiv_antiGen_lof {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (h : Fin d → ℂ) :
    coordDolbeaultEquiv Λ B (ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), h)) =
      torusTotalDolbeaultLof Λ 0 1 (torusDolbeaultClass Λ 0 1 (coordAntiCovector B h)) := by
  have h1 : ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), h) =
      ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), h) * 1 := (mul_one _).symm
  have hp : coordPairToInvOneFormsEquiv B ((0 : Fin d → ℂ), h) =
      (coordHoloCovector B 0, coordAntiCovector B h) := by
    simp [coordPairToInvOneFormsEquiv]
  rw [h1, coordDolbeaultEquiv_ι_mul, coordDolbeaultEquiv_one, hp]
  change torusTotalHoloWedge Λ (coordHoloCovector B 0) (torusTotalUnit Λ) +
      torusTotalAntiWedge Λ (coordAntiCovector B h) (torusTotalUnit Λ) = _
  rw [map_zero, (torusTotalHoloWedge Λ).map_zero, LinearMap.zero_apply, zero_add,
    torusTotalAntiWedge_eq_cup, torusTotalDolbeaultCup_unit_right]

lemma torusTotalDolbeaultLof_comp_bidegreePullback_one_zero {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (hd : d ≤ 12)
    (f : W →L[ℂ] W) (g : Fin d → ℂ) :
    torusTotalDolbeaultLof Λ 1 0
      (torusBidegreePullback Λ Λ f 1 0 (torusDolbeaultClass Λ 1 0 (coordHoloCovector B g))) =
      coordDolbeaultEquiv Λ B
        (ExteriorAlgebra.ι ℂ (fun i => ∑ j : Fin d, g j * endoMatrix B B f j i, 0)) := by
  have hpull : torusTotalDolbeaultPullback Λ Λ f
      (torusTotalDolbeaultLof Λ 1 0 (torusDolbeaultClass Λ 1 0 (coordHoloCovector B g))) =
      torusTotalDolbeaultLof Λ 1 0
        (torusDolbeaultClass Λ 1 0
          (coordHoloCovector B (fun i => ∑ j : Fin d, g j * endoMatrix B B f j i))) := by
    rw [← coordDolbeaultEquiv_holGen_lof, torusTotalDolbeaultPullback_coord Λ Λ B B hd f]
    have hcp : coordPullback B B f (ExteriorAlgebra.ι ℂ (g, (0 : Fin d → ℂ))) =
        ExteriorAlgebra.ι ℂ (fun i => ∑ j : Fin d, g j * endoMatrix B B f j i, 0) := by
      unfold coordPullback
      rw [ExteriorAlgebra.map_apply_ι]
      congr 1
      dsimp [coordCotangentPullback]
      congr 1
      funext i; simp
    rw [hcp, coordDolbeaultEquiv_holGen_lof]
  have harg : torusBidegreePullback Λ Λ f 1 0 (torusDolbeaultClass Λ 1 0 (coordHoloCovector B g)) =
      torusDolbeaultClass Λ 1 0
        (coordHoloCovector B (fun i => ∑ j : Fin d, g j * endoMatrix B B f j i)) := by
    unfold torusBidegreePullback
    simp only [LinearMap.comp_apply, hpull]
    change (torusTotalDolbeaultLof Λ 1 0
      (torusDolbeaultClass Λ 1 0
        (coordHoloCovector B (fun i => ∑ j : Fin d, g j * endoMatrix B B f j i)))) (1, 0) = _
    unfold torusTotalDolbeaultLof
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  rw [harg, coordDolbeaultEquiv_holGen_lof]

lemma torusTotalDolbeaultLof_comp_bidegreePullback_zero_one {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (hd : d ≤ 12)
    (f : W →L[ℂ] W) (h : Fin d → ℂ) :
    torusTotalDolbeaultLof Λ 0 1
      (torusBidegreePullback Λ Λ f 0 1 (torusDolbeaultClass Λ 0 1 (coordAntiCovector B h))) =
      coordDolbeaultEquiv Λ B
        (ExteriorAlgebra.ι ℂ (0, fun i => ∑ j : Fin d, h j * starRingEnd ℂ (endoMatrix B B f j i))) := by
  have hpull : torusTotalDolbeaultPullback Λ Λ f
      (torusTotalDolbeaultLof Λ 0 1 (torusDolbeaultClass Λ 0 1 (coordAntiCovector B h))) =
      torusTotalDolbeaultLof Λ 0 1
        (torusDolbeaultClass Λ 0 1
          (coordAntiCovector B (fun i => ∑ j : Fin d, h j * starRingEnd ℂ (endoMatrix B B f j i)))) := by
    rw [← coordDolbeaultEquiv_antiGen_lof, torusTotalDolbeaultPullback_coord Λ Λ B B hd f]
    have hcp : coordPullback B B f (ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), h)) =
        ExteriorAlgebra.ι ℂ (0, fun i => ∑ j : Fin d, h j * starRingEnd ℂ (endoMatrix B B f j i)) := by
      unfold coordPullback
      rw [ExteriorAlgebra.map_apply_ι]
      congr 1
      dsimp [coordCotangentPullback]
      congr 1
      funext i; simp
    rw [hcp, coordDolbeaultEquiv_antiGen_lof]
  have harg : torusBidegreePullback Λ Λ f 0 1 (torusDolbeaultClass Λ 0 1 (coordAntiCovector B h)) =
      torusDolbeaultClass Λ 0 1
        (coordAntiCovector B (fun i => ∑ j : Fin d, h j * starRingEnd ℂ (endoMatrix B B f j i))) := by
    unfold torusBidegreePullback
    simp only [LinearMap.comp_apply, hpull]
    change (torusTotalDolbeaultLof Λ 0 1
      (torusDolbeaultClass Λ 0 1
        (coordAntiCovector B
          (fun i => ∑ j : Fin d, h j * starRingEnd ℂ (endoMatrix B B f j i))))) (0, 1) = _
    unfold torusTotalDolbeaultLof
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  rw [harg, coordDolbeaultEquiv_antiGen_lof]

lemma coordHochschildAction_ksCoordPoly_holGen {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (g : Fin d → ℂ) :
    coordHochschildAction (ksCoordPoly M) (ExteriorAlgebra.ι ℂ (g, (0 : Fin d → ℂ))) =
      ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), fun b => ∑ a : Fin d, g a * M a b) := by
  dsimp only [ksCoordPoly]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_mul,
    Module.End.mul_apply]
  have hstep : ∀ a b : Fin d,
      coordHochschildAction (ExteriorAlgebra.ι ℂ ((0 : Module.Dual ℂ (Fin d → ℂ)), Pi.single b (1 : ℂ)))
        (coordHochschildAction (ExteriorAlgebra.ι ℂ (LinearMap.proj a, (0 : Fin d → ℂ)))
          (ExteriorAlgebra.ι ℂ (g, (0 : Fin d → ℂ)))) =
      g a • ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), Pi.single b (1 : ℂ)) := by
    intro a b
    rw [coordHochschildAction, pairHochschildAction_ι, pairHochschildAction_ι]
    change coordHochschildGenOp ((0 : Module.Dual ℂ (Fin d → ℂ)), Pi.single b (1 : ℂ))
      (coordHochschildGenOp (LinearMap.proj a, (0 : Fin d → ℂ))
        (ExteriorAlgebra.ι ℂ (g, (0 : Fin d → ℂ)))) = _
    rw [coordHochschildGenOp_apply, coordHochschildGenOp_apply]
    have hz1 : ((0 : HolCotangent ℂ d), (0 : AntiCotangent ℂ d)) = (0 : CotangentSpace ℂ d) := rfl
    have hlift0 : liftHolDual (0 : Module.Dual ℂ (HolCotangent ℂ d)) = 0 := by
      apply LinearMap.ext; intro x; rfl
    simp only [hz1, map_zero, zero_mul, add_zero,
      hlift0, LinearMap.zero_apply, zero_add]
    change ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), Pi.single b (1 : ℂ)) *
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (CotangentSpace ℂ d)))
        (liftHolDual (LinearMap.proj a)) (ExteriorAlgebra.ι ℂ (g, (0 : Fin d → ℂ)))) = _
    rw [CliffordAlgebra.contractLeft_ι]
    change ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), Pi.single b (1 : ℂ)) *
      algebraMap ℂ (DolbeaultCohomology ℂ d) (g a) = _
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  simp_rw [hstep]
  have hlin2 : ((0 : Fin d → ℂ), fun b => ∑ a : Fin d, g a * M a b) =
      ∑ a : Fin d, ∑ b : Fin d, (M a b * g a) • ((0 : Fin d → ℂ), Pi.single b (1 : ℂ)) := by
    ext j
    · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
        Pi.zero_apply, smul_zero, Finset.sum_const_zero]
    · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro b _ hbj; simp [Pi.single_eq_of_ne (Ne.symm hbj)]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlin2, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_smul]

/-- **Exact IVHS matrix equation for `KodairaSpencerPreservesEndo`**:
for any complex basis `B : Module.Basis (Fin d) ℂ W` (`d ≤ 12`), any complex-linear endomorphism
`f : W →L[ℂ] W` with matrix `F = endoMatrix B B f`, and any `M : Matrix (Fin d) (Fin d) ℂ`,
`KodairaSpencerPreservesEndo Λ f (ksCoordEquiv Λ B M)` holds if and only if
`F * M = M * F.map (starRingEnd ℂ)`. -/
theorem KodairaSpencerPreservesEndo_ksCoordEquiv_iff {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (hd : d ≤ 12)
    (f : W →L[ℂ] W) (M : Matrix (Fin d) (Fin d) ℂ) :
    KodairaSpencerPreservesEndo Λ f (ksCoordEquiv Λ B M) ↔
      endoMatrix B B f * M = M * (endoMatrix B B f).map (starRingEnd ℂ) := by
  let F := endoMatrix B B f
  have hcap_hol : ∀ g : Fin d → ℂ,
      torusPolyvectorCap Λ 1 1 1 0 (le_refl 1) (ksCoordEquiv Λ B M)
        (torusDolbeaultClass Λ 1 0 (coordHoloCovector B g)) =
      torusDolbeaultClass Λ 0 1
        (coordAntiCovector B (fun b => ∑ a : Fin d, g a * M a b)) := by
    intro g
    apply torusTotalDolbeaultLof_injective' Λ 0 1
    have hact := (torusPolyvectorTotalAction_lof_of_le Λ 1 1 1 0 (le_refl 1)
      (ksCoordEquiv Λ B M) (torusDolbeaultClass Λ 1 0 (coordHoloCovector B g))).symm
    change torusTotalDolbeaultLof Λ (1 - 1) (0 + 1) _ = _ at hact
    simpa only [Nat.sub_self, Nat.zero_add, ← coordDolbeaultEquiv_holGen_lof,
      ksCoordEquiv_apply, torusPolyvectorTotalAction_ksMatrix_coord,
      coordHochschildAction_ksCoordPoly_holGen, coordDolbeaultEquiv_antiGen_lof] using hact
  constructor
  · intro hPres
    ext k j
    have hk := congrArg (torusTotalDolbeaultLof Λ 0 1)
      (hPres (torusDolbeaultClass Λ 1 0 (coordHoloCovector B (Pi.single k 1))))
    have hlhs : torusTotalDolbeaultLof Λ 0 1
        (torusPolyvectorCap Λ 1 1 1 0 (le_refl 1) (ksCoordEquiv Λ B M)
          (torusBidegreePullback Λ Λ f 1 0
            (torusDolbeaultClass Λ 1 0 (coordHoloCovector B (Pi.single k 1))))) =
        coordDolbeaultEquiv Λ B
          (ExteriorAlgebra.ι ℂ (0, fun b => ∑ a : Fin d, F k a * M a b)) := by
      have hp1 := torusTotalDolbeaultLof_comp_bidegreePullback_one_zero Λ B hd f (Pi.single k 1)
      rw [coordDolbeaultEquiv_holGen_lof] at hp1
      have hp1' := torusTotalDolbeaultLof_injective' Λ 1 0 hp1
      rw [hp1', hcap_hol, ← coordDolbeaultEquiv_antiGen_lof]
      congr 3
      funext b
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [Finset.sum_eq_single k]
      · simp [F]
      · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : torusTotalDolbeaultLof Λ 0 1
        (torusBidegreePullback Λ Λ f 0 1
          (torusPolyvectorCap Λ 1 1 1 0 (le_refl 1) (ksCoordEquiv Λ B M)
            (torusDolbeaultClass Λ 1 0 (coordHoloCovector B (Pi.single k 1))))) =
        coordDolbeaultEquiv Λ B
          (ExteriorAlgebra.ι ℂ (0, fun i => ∑ b : Fin d, M k b * starRingEnd ℂ (F b i))) := by
      rw [hcap_hol, torusTotalDolbeaultLof_comp_bidegreePullback_zero_one Λ B hd f]
      congr 3
      funext i
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs] at hk
    have hanti := (coordAntiCovectorEquiv B).injective <|
      (torusDolbeaultEquiv Λ 0 1).injective <|
        torusTotalDolbeaultLof_injective' Λ 0 1 <| by
          simpa only [coordDolbeaultEquiv_antiGen_lof, torusDolbeaultEquiv_apply,
            coordAntiCovectorEquiv_apply] using hk
    have hj := congrFun hanti j
    simpa [Matrix.mul_apply, F] using hj
  · intro hMat ω
    obtain ⟨c, rfl⟩ := (torusDolbeaultEquiv Λ 1 0).surjective ω
    obtain ⟨g, hg⟩ := (coordHoloCovectorEquiv B).surjective c
    rw [← hg, torusDolbeaultEquiv_apply, coordHoloCovectorEquiv_apply]
    apply torusTotalDolbeaultLof_injective' Λ 0 1
    have hp1 := torusTotalDolbeaultLof_comp_bidegreePullback_one_zero Λ B hd f g
    rw [coordDolbeaultEquiv_holGen_lof] at hp1
    have hp1' := torusTotalDolbeaultLof_injective' Λ 1 0 hp1
    rw [hp1', hcap_hol, hcap_hol,
      torusTotalDolbeaultLof_comp_bidegreePullback_zero_one Λ B hd f,
      ← coordDolbeaultEquiv_antiGen_lof]
    congr 3
    funext i
    calc
      ∑ a : Fin d, (∑ m : Fin d, g m * F m a) * M a i
          = ∑ m : Fin d, g m * (F * M) m i := by
              simp_rw [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
      _ = ∑ m : Fin d, g m * (M * F.map (starRingEnd ℂ)) m i := by rw [hMat]
      _ = ∑ b : Fin d, (∑ m : Fin d, g m * M m b) * starRingEnd ℂ (F b i) := by
              simp_rw [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]

end PullbackAndIVHSBridge

end
end TruthMines.Results.MarkmanWeilSecantHochschild
