/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.NormOneParabolic
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.VectorHaar
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WhittakerUnfolding
public import TruthMines.Core.NumberTheory.Arith.Thesis.HeightCompact

/-! # A bounded line-parabolic cut meets every rational orbit -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The module of a unit is bounded by its genuine additive adelic height. -/
theorem unitModule_le_height (a : (Adele K)ˣ) : unitModule K a ≤ a.val.height := by
  let t := Idele.unitsEquiv.symm a
  have h := Adele.one_le_height (Idele.toAdele t⁻¹)
  rw [Idele.toAdele_inv_height] at h
  change 1 ≤ a.val.height * (unitModule K a)⁻¹ at h
  simpa only [one_mul] using (le_mul_inv_iff₀ (unitModule_pos a)).mp h

def reductionCut (hn : 0<n) (B : ℝ) : Set (normOneGL (n+1) K) :=
  {g | ∃ p : normOneParabolic n K, ∃ k : compactNormOne (n+1) K,
      g=p.val*k.val ∧ parabolicLineModule hn p≤B}

theorem isClosed_reductionCut (hn : 0<n) (B : ℝ) :
    IsClosed (reductionCut (K:=K) hn B) := by
  let S : Set (normOneParabolic n K) := {p | parabolicLineModule hn p≤B}
  have hS : IsClosed S := isClosed_le (continuous_parabolicLineModule hn) continuous_const
  let T : Set (normOneGL (n+1) K) := Subtype.val '' S
  have hT : IsClosed T :=
    (isClosed_normOneParabolic (K:=K) n).isClosedEmbedding_subtypeVal.isClosedMap S hS
  have he : reductionCut (K:=K) hn B=T*(compactNormOne (n+1) K:Set _) := by
    ext g
    constructor
    · rintro ⟨p,k,rfl,hp⟩
      exact ⟨p.val,⟨p,hp,rfl⟩,k.val,k.prop,rfl⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,k,hk,rfl⟩
      exact ⟨p,⟨k,hk⟩,rfl,hp⟩
  rw [he]
  exact hT.mul_right_of_isCompact (isCompact_compactNormOne (n+1))

/-- The line module is independent of the compact factor in this cut,
because the compact intersection has trivial positive character. -/
theorem reductionCut_mem_iff (hn : 0<n) (B : ℝ)
    (p : normOneParabolic n K) (k : compactNormOne (n+1) K) :
    p.val*k.val∈reductionCut hn B ↔ parabolicLineModule hn p≤B := by
  constructor
  · rintro ⟨p',k',he,hp'⟩
    have hJ : (p⁻¹*p').val∈compactNormOne (n+1) K := by
      have hh : (p⁻¹*p').val=k.val*k'.val⁻¹ := by
        change p.val⁻¹*p'.val=k.val*k'.val⁻¹
        calc
          _ = p.val⁻¹*(p'.val*k'.val)*k'.val⁻¹ := by group
          _ = _ := by rw [← he]; group
      exact hh ▸ (compactNormOne _ _).mul_mem k.prop ((compactNormOne _ _).inv_mem k'.prop)
    have hmod := parabolicLineModule_eq_one_of_compact hn (p⁻¹*p') hJ
    have he' : p'=p*(p⁻¹*p') := by group
    rw [he',map_mul,hmod,mul_one] at hp'
    exact hp'
  · intro hp
    exact ⟨p,k,rfl,hp⟩

/-- Blichfeldt's actual vector-lattice theorem gives a uniform bounded
line-parabolic cut for all adelic rational orbits. The bound uses
compactness of transformed rows and right multiplication by the compact
factor, not an unproved choice of reduction parameters. -/
theorem exists_bounded_reductionCut (hn : 0<n) :
    ∃ B : ℝ, 0<B ∧ ∀ g : normOneGL (n+1) K,
      ∃ γ : GeneralLinearGroup (Fin (n+1)) K,
        rationalNormOneGL (n+1) K γ*g∈reductionCut hn B := by
  obtain ⟨D,hD,hshort⟩ := exists_shortVector (K:=K) (n+1) (Nat.succ_pos n)
  let F : (Fin (n+1)→Adele K) × compactNormOne (n+1) K → Adele K :=
    fun p => (p.1 ᵥ* p.2.val.val⁻¹.val) (Fin.last n)
  have hF : Continuous F := by
    unfold F
    simp only [Matrix.vecMul,dotProduct]
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp continuous_fst).mul
      (((Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem _ _).comp
        continuous_snd)
  let : CompactSpace (compactNormOne (n+1) K) := isCompact_iff_compactSpace.mp (isCompact_compactNormOne (n+1))
  let D' := F '' (D ×ˢ (univ:Set (compactNormOne (n+1) K)))
  have hD' : IsCompact D' := (hD.prod isCompact_univ).image hF
  obtain ⟨C,hC⟩ := hD'.bddAbove_image Adele.continuous_height.continuousOn
  let B := max 1 C
  refine ⟨B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro g
  let g' : normOneGL (n+1) K := ⟨Gn.tinv g.val, by
    change determinantModulus (n+1) K (Gn.tinv g.val)=1
    rw [determinantModulus_tinv,show determinantModulus (n+1) K g.val=1 from g.property,inv_one]⟩
  obtain ⟨x,hx,hxD⟩ := hshort g'.val (map_vectorEquiv_normOne _ g')
  obtain ⟨γ,hγ⟩ := exists_gl_lastMatrixRow_eq hx
  let r := rationalNormOneGL (n+1) K γ*g
  obtain ⟨p,k,hp⟩ := normOne_lineParabolic_factorization n r
  let a := ((normOneParabolicHomeomorph hn).symm p).2.1
  have ha : a.val=p.val.val.val (Fin.last n) (Fin.last n) := by
    dsimp only [a]
    obtain ⟨q,rfl⟩ := (normOneParabolicHomeomorph hn).surjective p
    rw [(normOneParabolicHomeomorph hn).symm_apply_apply,normOneParabolicHomeomorph_apply]
    change q.2.1.val=(lineParabolicElement (normalizedLevi q.1 q.2.1) q.2.1 q.2.2).val (Fin.last n) (Fin.last n)
    simp
  have he : (vectorEquiv (n+1) g'.val).symm (diagVec (Fin (n+1)) K x)=
      diagVec (Fin (n+1)) K x ᵥ* g.val.val := by
    rw [vectorEquiv_symm_apply]
    change (Gn.tinv g.val)⁻¹.val *ᵥ diagVec (Fin (n+1)) K x=_
    rw [← map_inv,Gn.val_tinv,inv_inv]
    ext j
    simp [Matrix.mulVec,Matrix.vecMul,dotProduct,mul_comm]
  have hrow (j : Fin (n+1)) :
      (diagVec (Fin (n+1)) K x ᵥ* g.val.val) j = r.val.val (Fin.last n) j := by
    rw [← hγ]
    simp [r,rationalNormOneGL,rationalGL,lastMatrixRow,Matrix.vecMul,dotProduct,diagVec,Matrix.mul_apply]
  have hr : r.val=p.val.val*k.val.val := congrArg Subtype.val hp
  have hr' : p.val.val=r.val*k.val.val⁻¹ := by rw [hr,mul_inv_cancel_right]
  have haF : a.val=F (diagVec (Fin (n+1)) K x ᵥ* g.val.val,k) := by
    rw [ha,hr']
    unfold F
    simp only [Units.val_mul,Matrix.vecMul,Matrix.mul_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· * _) (hrow j).symm
  have haD : a.val∈D' := ⟨_,⟨he ▸ hxD,mem_univ _⟩,haF.symm⟩
  have hb : unitModule K a ≤ B := (unitModule_le_height a).trans
    ((hC ⟨a.val,haD,rfl⟩).trans (le_max_right _ _))
  exact ⟨γ,p,k,hp,hb⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
