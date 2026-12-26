/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.TriangularReduction
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm

/-! # Adelic Siegel sets and rational covering -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix Set NumberField Topology
open scoped Classical BigOperators Matrix
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Simultaneous diagonal embedding of ideles in the actual adelic GL. -/
def ideleDiag (t : Fin n→Idele K) : AdelicGL n K :=
  Gn.diag (fun i=>Idele.unitsEquiv (t i))

theorem ideleDiag_mul (t u : Fin n→Idele K) :
    ideleDiag (t*u)=ideleDiag t*ideleDiag u := by
  unfold ideleDiag
  rw [← map_mul]
  congr 1

theorem ideleDiag_detModulus (t : Fin n→Idele K) :
    determinantModulus n K (ideleDiag t)=∏ i,Idele.moduleCharacter (t i) := by
  change unitModule K (Gn.det (Gn.diag _))=_
  rw [Gn.det_diag,map_prod]
  simp [unitModule]

theorem continuous_ideleDiag : Continuous (ideleDiag (n:=n) (K:=K)) := by
  apply Units.continuous_iff.2
  constructor
  · apply continuous_matrix
    intro i j
    by_cases h : i=j
    · subst j
      change Continuous (fun t : Fin n→Idele K=>(ideleDiag t).val i i)
      simpa [ideleDiag,Function.comp_def] using (Idele.continuous_toAdele.comp (continuous_apply i))
    · simpa [ideleDiag,Matrix.diagonal_apply_ne _ h] using
        (continuous_const : Continuous (fun _ : Fin n→Idele K => (0:Adele K)))
  · apply continuous_matrix
    intro i j
    by_cases h : i=j
    · subst j
      simp only [ideleDiag,← map_inv,Gn.val_diag,Matrix.diagonal_apply_eq,Pi.inv_apply]
      exact Units.continuous_coe_inv.comp (Idele.continuous_unitsEquiv.comp (continuous_apply i))
    · simpa [ideleDiag,← map_inv,Matrix.diagonal_apply_ne _ h] using
        (continuous_const : Continuous (fun _ : Fin n→Idele K => (0:Adele K)))

/-- The positive real part of the diagonal torus, with the logarithms
of idelic modules as coordinates. -/
def siegelDiagonal (s : Fin n→ℝ) : AdelicGL n K :=
  ideleDiag (fun i=>moduleCenter K (s i))

/-- The usual Siegel set in the determinant-module-one adelic general
linear group, using the actual compact, unipotent and torus factors.
The chamber bound is expressed in logarithmic idelic module units
(the common archimedean scalar uses the field degree normalization). -/
def siegelSet (U : Set ((Pattern.full n).grp (Adele K))) (T : Set (Fin n→Idele K))
    (c : ℝ) : Set (AdelicGL n K) :=
  {g | ∃ u ∈ U, ∃ q : Fin n→Idele K,
      (q ∈ T ∧ ∀ i, Idele.moduleCharacter (q i)=1) ∧
      ∃ s : Fin n→ℝ, (∑ i,s i)=0 ∧
        (∀ i j : Fin n, i.val+1=j.val → c≤s i-s j) ∧
      ∃ k∈adelicCompactGL n K, g=u.val*ideleDiag q*siegelDiagonal s*k}

theorem siegelSet_subset_normOne (U : Set ((Pattern.full n).grp (Adele K)))
    (T : Set (Fin n→Idele K)) (c : ℝ) : siegelSet U T c ⊆ normOneGL n K := by
  intro g hg
  obtain ⟨u,hu,q,hq,s,hs,hr,k,hk,rfl⟩ := hg
  have hdu : GeneralLinearGroup.det u.val=1 := by
    apply Units.ext
    exact u.property.det
  change determinantModulus n K _=1
  rw [map_mul,map_mul,map_mul,determinantModulus_adelicCompactGL hk,ideleDiag_detModulus,
    show determinantModulus n K u.val=1 from by
      change unitModule K (GeneralLinearGroup.det u.val)=1
      rw [hdu,map_one]]
  simp only [hq.2,Finset.prod_const_one,one_mul,mul_one,siegelDiagonal,ideleDiag_detModulus,
    moduleCenter_module]
  rw [← Real.exp_sum,hs,Real.exp_zero]

private theorem exists_compact_unipotentCover (n : ℕ) :
    ∃ U : Set ((Pattern.full n).grp (Adele K)), IsCompact U ∧
      ∀ u : (Pattern.full n).grp (Adele K),
        ∃ γ : (Pattern.full n).grp K,
          PatternUnipotent.embedRational (Pattern.full n) K γ*u∈U := by
  let r := Pattern.full n
  obtain ⟨s,hs,⟨S,hS,hsub⟩,huni⟩ := exists_compact_exact_adele_domain K
  let U : Set (r.grp (Adele K)) := (PatternUnipotent.homeomorphCoords r K) ⁻¹'
    (Set.pi Set.univ fun _ : PatternUnipotent.Index r=>S)
  have hUc := (PatternUnipotent.homeomorphCoords r K).isCompact_preimage.mpr
    (isCompact_univ_pi fun _=>hS)
  refine ⟨U,hUc,?_⟩
  intro u
  obtain ⟨γ,hγ,-⟩ := PatternUnipotent.existsUnique_rationalTranslate_domainOfSet r huni u
  obtain ⟨δ,hδ⟩ := γ.property
  refine ⟨δ,?_⟩
  rw [hδ]
  exact fun i hi=>hsub (hγ i hi)

private theorem upper_det (B : AdelicGL n K) (d : Fin n→(Adele K)ˣ)
    (hB : ∀ i j : Fin n, j < i → B.val i j=0)
    (hd : ∀ i, B.val i i=(d i:Adele K)) :
    GeneralLinearGroup.det B=∏ i,d i := by
  apply Units.ext
  change B.val.det=_
  rw [Matrix.det_of_isUpperTriangular hB]
  simp [hd]

private theorem upper_unipotent_factor (B : AdelicGL n K) (d : Fin n→(Adele K)ˣ)
    (hB : ∀ i j : Fin n, j < i → B.val i j=0)
    (hd : ∀ i, B.val i i=(d i:Adele K)) :
    ∃ u : (Pattern.full n).grp (Adele K), B=u.val*Gn.diag d := by
  let x := B*(Gn.diag d)⁻¹
  have hx : x∈(Pattern.full n).grp (Adele K) := by
    apply (Pattern.mem_grp _ _).2
    intro i j hij
    rw [Pattern.full_lt] at hij
    change (B*(Gn.diag d)⁻¹).val i j=(1:Matrix (Fin n) (Fin n) (Adele K)) i j
    rw [← map_inv,Units.val_mul,Gn.val_diag,Matrix.mul_diagonal]
    by_cases h : i=j
    · subst j
      rw [hd,Matrix.one_apply_eq]
      exact (d i).val_inv
    · have hlt : j < i := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm h)
      simp [hB i j hlt,h]
  exact ⟨⟨x,hx⟩,by change B=B*(Gn.diag d)⁻¹*Gn.diag d; group⟩

private theorem rational_diagonal (α : Fin n→Kˣ) :
    rationalGL n K (Gn.diag α)=ideleDiag (fun i=>Idele.diag (α i)) := by
  rw [rationalGL,Gn.map_diag]
  congr 1

/-- Rational translates of one actual Siegel set cover the full
determinant-module-one adelic GL, uniformly at every place. -/
theorem exists_siegelSet_cover (r : ℕ) :
    ∃ U : Set ((Pattern.full (r+1)).grp (Adele K)),
    ∃ T : Set (Fin (r+1)→Idele K), ∃ c : ℝ,
    IsCompact U ∧ IsCompact T ∧
      ∀ g : normOneGL (r+1) K, ∃ γ : GeneralLinearGroup (Fin (r+1)) K,
        rationalGL (r+1) K γ*g.val ∈ siegelSet U T c := by
  obtain ⟨c,hc,hreduce⟩ := exists_upperTriangular_reduction (K:=K) r
  obtain ⟨U,hU,hUC⟩ := exists_compact_unipotentCover (K:=K) (r+1)
  obtain ⟨T,hT,hTC⟩ := exists_compact_moduleRepresentatives K
  let Q : Set (Fin (r+1)→Idele K) := Set.univ.pi fun _=>T
  have hQ : IsCompact Q := isCompact_univ_pi fun _=>hT
  refine ⟨U,Q,Real.log c,hU,hQ,?_⟩
  intro g
  obtain ⟨γ,B,k,d,hg,hk,hB,hd,hRatio⟩ := hreduce g
  let t : Fin (r+1)→Idele K := fun i=>Idele.unitsEquiv.symm (d i)
  let s : Fin (r+1)→ℝ := fun i=>Real.log (Idele.moduleCharacter (t i))
  have hdet : ∏ i, Idele.moduleCharacter (t i)=1 := by
    have he := congrArg (determinantModulus (r+1) K) hg
    rw [map_mul,map_mul,determinantModulus_rational,
      determinantModulus_adelicCompactGL hk,mul_one,one_mul] at he
    rw [show determinantModulus (r+1) K g.val=1 from g.property] at he
    change (1:ℝ)=unitModule K (GeneralLinearGroup.det B) at he
    rw [upper_det B d hB hd,map_prod] at he
    exact he.symm
  have hs : ∑ i,s i=0 := by
    rw [← Real.log_prod (fun i _=>(Idele.moduleCharacter_pos (t i)).ne'),hdet,Real.log_one]
  have hlog i j (hij : (i:Fin (r+1)).val+1=j.val) : Real.log c≤s i-s j := by
    have hr := hRatio i j hij
    change c*Idele.moduleCharacter (t j)≤Idele.moduleCharacter (t i) at hr
    have hh := Real.log_le_log (mul_pos hc (Idele.moduleCharacter_pos _)) hr
    rw [Real.log_mul hc.ne' (Idele.moduleCharacter_pos _).ne'] at hh
    exact le_sub_iff_add_le.mpr hh
  choose α q hq hα using fun i=>hTC (t i)
  have hqone i : Idele.moduleCharacter (q i)=1 := by
    have hh := congrArg Idele.moduleCharacter (hα i)
    rw [map_mul,map_mul,Idele.moduleCharacter_diag,one_mul,moduleCenter_module,
      Real.exp_log (Idele.moduleCharacter_pos (t i))] at hh
    exact (mul_left_cancel₀ (Idele.moduleCharacter_pos (t i)).ne' (by simpa using hh)).symm
  let d' : Fin (r+1)→(Adele K)ˣ := fun i=>Idele.unitsEquiv (q i*moduleCenter K (s i))
  let B' := rationalGL (r+1) K (Gn.diag α)*B
  have hB' : ∀ i j : Fin (r+1),j < i → B'.val i j=0 := by
    intro i j hij
    simp [B',rational_diagonal,ideleDiag,Matrix.diagonal_mul,hB i j hij]
  have hd' : ∀ i,B'.val i i=(d' i:Adele K) := by
    intro i
    have he : Idele.unitsEquiv (Idele.diag (α i))*d i=d' i := by
      rw [← Idele.unitsEquiv.apply_symm_apply (d i),← map_mul,hα,mul_comm (moduleCenter K _)]
    simpa [B',rational_diagonal,ideleDiag,Matrix.diagonal_mul,hd] using
      congrArg Units.val he
  obtain ⟨u,hu⟩ := upper_unipotent_factor B' d' hB' hd'
  obtain ⟨δ,hδ⟩ := hUC u
  let v := PatternUnipotent.embedRational (Pattern.full (r+1)) K δ*u
  have hv : v∈U := hδ
  refine ⟨δ.val*Gn.diag α*γ,v,hv,q,⟨fun i _=>hq i,hqone⟩,s,hs,hlog,k,hk,?_⟩
  have he : Gn.diag d'=ideleDiag q*siegelDiagonal s := by
    rw [siegelDiagonal,← ideleDiag_mul]
    rfl
  calc
    _ = rationalGL (r+1) K δ.val*
          (rationalGL (r+1) K (Gn.diag α)*(rationalGL (r+1) K γ*g.val)) := by
          rw [map_mul,map_mul]; group
    _ = rationalGL (r+1) K δ.val*(B'*k) := by rw [hg]; dsimp only [B']; group
    _ = _ := by
      rw [hu,he]
      change _=rationalGL (r+1) K δ.val*u.val*ideleDiag q*siegelDiagonal s*k
      group

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
