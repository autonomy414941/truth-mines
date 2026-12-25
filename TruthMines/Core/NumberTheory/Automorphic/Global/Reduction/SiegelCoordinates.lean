/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.ArchimedeanIntersection
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.SiegelCover
public import TruthMines.Core.NumberTheory.Arith.Thesis.HeightComparison

/-! # Local realizations and compact coordinates of an adelic Siegel set -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Set Topology
open scoped Classical BigOperators Matrix
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Adele
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The actual matrix at an infinite place in its canonical complex embedding. -/
def archEval (v : InfinitePlace K) : AdelicGL n K→*Gn n ℂ :=
  (GeneralLinearGroup.map (Place.Infinity.embedding v)).comp (adelicGLEval n (.inf v))

theorem archEval_norm (v : InfinitePlace K) (g : AdelicGL n K) (i j : Fin n) :
    ‖(archEval v g).val i j‖=‖(g.val i j) (.inf v)‖ :=
  Place.Infinity.norm_embedding v _

theorem archEval_upper (v : InfinitePlace K) (g : AdelicGL n K)
    (h : g.val.IsUpperTriangular) : (archEval v g).val.IsUpperTriangular := by
  intro i j hij
  change Place.Infinity.embedding v ((g.val i j) (.inf v))=0
  rw [h hij]
  simp

theorem archEval_mem_unitary (v : InfinitePlace K) (g : AdelicGL n K)
    (hg : g∈adelicCompactGL n K) :
    (archEval v g).val∈Matrix.unitaryGroup (Fin n) ℂ := by
  rw [mem_adelicCompactGL] at hg
  have h := hg (.inf v)
  rw [localCompactGL,infiniteCompactGL,Submonoid.mem_units_iff] at h
  exact h.1

theorem archScale_neg (x : Fin n→ℝ) : archScale (-x)=(archScale x)⁻¹ := by
  unfold archScale
  rw [← map_inv]
  congr 1
  funext i
  apply Units.ext
  simp [Pi.neg_apply,Pi.inv_apply,Real.exp_neg]

/-- The real positive diagonal is the identity at every finite place. -/
theorem finiteEval_siegelDiagonal (v : FinPlace K) (s : Fin n→ℝ) :
    adelicGLEval n (.fin v) (siegelDiagonal (K:=K) s)=1 := by
  apply Units.ext
  ext i j
  by_cases h : i=j
  · subst j
    change ((Gn.diag (fun i=>Idele.unitsEquiv (moduleCenter K (s i)))).val i i) (.fin v)=_
    rw [Gn.val_diag,Matrix.diagonal_apply_eq]
    change ((realCenterIdele (K:=K) (s i/Module.finrank ℚ K)) (.fin v)).val=_
    rw [realCenter_eval_fin]
    simp
  · change ((Gn.diag (fun i=>Idele.unitsEquiv (moduleCenter K (s i)))).val i j) (.fin v)=_
    simp [h]

/-- The common real scalar at an infinite place, with the field-degree
normalization of logarithmic idelic modules. -/
theorem archEval_siegelDiagonal (v : InfinitePlace K) (s : Fin n→ℝ) :
    archEval v (siegelDiagonal (K:=K) s)=
      archScale (fun i=>s i/(Module.finrank ℚ K:ℝ)) := by
  apply Units.ext
  ext i j
  by_cases h : i=j
  · subst j
    change Place.Infinity.embedding v
      (((Gn.diag (fun i=>Idele.unitsEquiv (moduleCenter K (s i)))).val i i) (.inf v))=_
    rw [Gn.val_diag,Matrix.diagonal_apply_eq]
    change Place.Infinity.embedding v (((realCenterIdele (K:=K)
      (s i/Module.finrank ℚ K)) (.inf v)).val)=_
    rw [realCenter_eval_inf]
    simp [archScale_val]
  · change Place.Infinity.embedding v
      (((Gn.diag (fun i=>Idele.unitsEquiv (moduleCenter K (s i)))).val i j) (.inf v))=_
    simp [archScale_val,h]

/-- Compactness of the combined upper unipotent and module-one torus
coordinates, including their inverses. The set consists of upper
triangular matrices. -/
theorem exists_compact_upperCoordinates (U : Set ((Pattern.full n).grp (Adele K)))
    (T : Set (Fin n→Idele K)) (hU : IsCompact U) (hT : IsCompact T) :
    ∃ S : Set (AdelicGL n K), IsCompact S ∧
      (∀ u∈U,∀ q : Fin n→Idele K,q ∈ T →
        u.val*ideleDiag q∈S ∧ (u.val*ideleDiag q)⁻¹∈S) ∧
      ∀ g∈S,g.val.IsUpperTriangular := by
  let F : (Pattern.full n).grp (Adele K)×(Fin n→Idele K)→AdelicGL n K :=
    fun p=>p.1.val*ideleDiag p.2
  let A := F '' (U×ˢT)
  have hF : Continuous F :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_ideleDiag.comp continuous_snd)
  have hA := (hU.prod hT).image hF
  let S := A ∪ (Inv.inv '' A)
  have hS := hA.union (hA.image continuous_inv)
  refine ⟨S,hS,?_,?_⟩
  · intro u hu q hq
    have ha : F (u,q)∈A := ⟨(u,q),⟨hu,hq⟩,rfl⟩
    exact ⟨Or.inl ha,Or.inr ⟨_,ha,rfl⟩⟩
  have hAu : ∀ g∈A,g.val.IsUpperTriangular := by
    rintro _ ⟨⟨u,q⟩,hm,rfl⟩
    change (u.val*ideleDiag q).val.IsUpperTriangular
    apply Matrix.BlockTriangular.mul
    · intro i j hij
      change j < i at hij
      have he := u.property (show ¬(Pattern.full n).lt i j from by simpa using not_lt_of_ge hij.le)
      simpa [Matrix.one_apply,ne_of_gt hij] using he
    · rw [ideleDiag,Gn.val_diag]
      exact Matrix.blockTriangular_diagonal _
  intro g hg
  rcases hg with ha|⟨x,hx,rfl⟩
  · exact hAu _ ha
  · letI := x.invertible
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular (hAu _ hx)

/-- Uniform simultaneous height and infinite-place norm bounds for
the entries of a compact family of the actual adelic matrices. -/
theorem exists_compact_matrixEntry_bound (S : Set (AdelicGL n K)) (hS : IsCompact S) :
    ∃ B : ℝ,1≤B ∧ ∀ g∈S,∀ i j : Fin n,
      (g.val i j).height≤B ∧ ∀ v : InfinitePlace K,‖(g.val i j) (.inf v)‖≤B := by
  let E : Set (Adele K) := ⋃ i : Fin n, ⋃ j : Fin n,
    (fun g : AdelicGL n K=>g.val i j) '' S
  have hE : IsCompact E := isCompact_iUnion fun i=>isCompact_iUnion fun j=>
    hS.image (Units.continuous_val.matrix_elem i j)
  obtain ⟨B,hB⟩ := (hE.image Adele.continuous_height).bddAbove
  let R : Set ℝ := ⋃ v : InfinitePlace K, (fun x : Adele K=>‖x (.inf v)‖) '' E
  have hR : IsCompact R := isCompact_iUnion fun v=>
    hE.image ((Adele.continuous_eval (.inf v)).norm)
  obtain ⟨M,hM⟩ := hR.bddAbove
  refine ⟨max 1 (max B M),le_max_left _ _,?_⟩
  intro g hg i j
  have he : g.val i j∈E := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,⟨g,hg,rfl⟩⟩⟩
  exact ⟨(hB ⟨_,he,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun v=>(hM (mem_iUnion.mpr ⟨v,_,he,rfl⟩)).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
