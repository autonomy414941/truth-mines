/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.Covolume
public import TruthMines.Core.NumberTheory.Automorphic.LocalCongruence
public import TruthMines.Core.NumberTheory.Arith.Place.Budget

/-! # Homogeneous row module in the genuine adelic row geometry

A local maximum is realized by an actual idele for every nonzero
rational row transformed by an invertible adelic matrix. The module of
such an idele is independent of the maximal coordinate chosen.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Set Filter Topology Function
open scoped Classical RestrictedProduct
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The actual product of local coordinate maxima; it is homogeneous
under multiplication by an idele on rows admitting a maximum idele. -/
def rowModule (x : Fin (n+1) → Adele K) : ℝ :=
  ∏ᶠ v : Place K, (⨆ i : Fin (n+1), v.moduleCharacter (x i v))

/-- The value of the idele realizes the maximum coordinate norm at every
place. This is a property of the concrete adelic row, not extra structure
or an assumed reduction-theory property. -/
def IsMaxRowIdele (x : Fin (n+1)→Adele K) (t : Idele K) : Prop :=
  ∀ v : Place K,
    (∀ i, ‖x i v‖≤‖(t v).val‖) ∧ ∃ i, ‖x i v‖ = ‖(t v).val‖

theorem exists_maxRowIdele
    (x : Fin (n+1)→Adele K)
    (hnz : ∀ v : Place K, ∃ i, x i v ≠ 0)
    (hprim : ∀ᶠ v : Place K in cofinite, (∀ i, ‖x i v‖≤1) ∧ ∃ i, ‖x i v‖=1) :
    ∃ t : Idele K, IsMaxRowIdele x t := by
  have hm (v : Place K) : ∃ j : Fin (n+1), x j v≠0 ∧ ∀ i, ‖x i v‖≤‖x j v‖ := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (n+1) => ‖x i v‖) Finset.univ_nonempty
    refine ⟨j,?_,fun i=>hj i (Finset.mem_univ i)⟩
    intro hz
    obtain ⟨i,hi⟩ := hnz v
    have hh := hj i (Finset.mem_univ i)
    rw [hz,norm_zero] at hh
    exact not_le.mpr (norm_pos_iff.mpr hi) hh
  choose j hj hmax using hm
  let t : Idele K := ⟨fun v => Units.mk0 (x (j v) v) (hj v),by
    filter_upwards [hprim] with v hv
    apply (v.mem_subgroup _).mpr
    intro _
    obtain ⟨i,hi⟩ := hv.2
    exact (hv.1 (j v)).antisymm (hi ▸ hmax v i)⟩
  exact ⟨t,fun v=>⟨hmax v,⟨j v,rfl⟩⟩⟩

theorem rowModule_eq_moduleCharacter {x : Fin (n+1)→Adele K} {t : Idele K}
    (ht : IsMaxRowIdele x t) : rowModule x=Idele.moduleCharacter t := by
  unfold rowModule
  rw [Idele.moduleCharacter_def]
  apply congrArg (fun f : Place K→ℝ=>∏ᶠ v,f v)
  funext v
  have hle (i : Fin (n+1)) : v.moduleCharacter (x i v)≤v.moduleCharacter (t v) := by
    simp only [Place.moduleCharacter_def]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ht v).1 i) _
  obtain ⟨i,hi⟩ := (ht v).2
  have he : v.moduleCharacter (x i v)=v.moduleCharacter (t v) := by
    simp only [Place.moduleCharacter_def,hi]
  have hi' : v.moduleCharacter (x i v)≤⨆ j : Fin (n+1),v.moduleCharacter (x j v) :=
    le_ciSup (f:=fun j : Fin (n+1)=>v.moduleCharacter (x j v)) (Set.finite_range _).bddAbove i
  exact (ciSup_le hle).antisymm (he ▸ hi')

theorem IsMaxRowIdele.smul {x : Fin (n+1)→Adele K} {t : Idele K}
    (ht : IsMaxRowIdele x t) (a : Idele K) :
    IsMaxRowIdele (Idele.toAdele a • x) (a*t) := by
  intro v
  constructor
  · intro i
    change ‖(a v).val*x i v‖≤‖(a v).val*(t v).val‖
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left ((ht v).1 i) (norm_nonneg _)
  · obtain ⟨i,hi⟩ := (ht v).2
    refine ⟨i,?_⟩
    change ‖(a v).val*x i v‖=‖(a v).val*(t v).val‖
    rw [norm_mul,norm_mul,hi]

theorem rowModule_smul {x : Fin (n+1)→Adele K} {t : Idele K}
    (ht : IsMaxRowIdele x t) (a : Idele K) :
    rowModule (Idele.toAdele a • x)=Idele.moduleCharacter a*rowModule x := by
  rw [rowModule_eq_moduleCharacter (ht.smul a),rowModule_eq_moduleCharacter ht,map_mul]

/-- A maximal-coordinate normalization puts every coordinate in the
standard compact adelic height-one box. -/
theorem normalizedRow_height_le_one {x : Fin (n+1)→Adele K} {t : Idele K}
    (ht : IsMaxRowIdele x t) (i : Fin (n+1)) :
    (Idele.toAdele t⁻¹ * x i).height≤1 := by
  have h := ht.smul t⁻¹
  rw [inv_mul_cancel] at h
  have hn (v : Place K) : ‖(Idele.toAdele t⁻¹ * x i) v‖≤1 := by
    simpa using (h v).1 i
  unfold Adele.height
  rw [show (fun v : Place K=>max 1 (v.moduleCharacter ((Idele.toAdele t⁻¹*x i) v)))=
    fun _=>1 from funext fun v=>max_eq_left (pow_le_one₀ (norm_nonneg _) (hn v))]
  simp

/-- The homogeneous product of maxima is bounded by the product of the
ordinary additive heights. The product formula is used through genuine
ideles, keeping the support of every finite product explicit. -/
theorem rowModule_le_prod_height {x : Fin (n+1)→Adele K} {t : Idele K}
    (ht : IsMaxRowIdele x t) : rowModule x≤∏ i, (x i).height := by
  let S : Finset (Place K) := t.finite_moduleCharacter.toFinset ∪
    Finset.univ.biUnion (fun i => (x i).finite_height.toFinset)
  have htS : t.finite_moduleCharacter.toFinset⊆S := Finset.subset_union_left
  have hxS (i : Fin (n+1)) : (x i).finite_height.toFinset⊆S := by
    intro v hv
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩)
  rw [rowModule_eq_moduleCharacter ht,Idele.moduleCharacter_def,
    finprod_eq_prod_of_mulSupport_toFinset_subset _ t.finite_moduleCharacter htS]
  have hv (v : Place K) : v.moduleCharacter (t v)≤∏ i, max 1 (v.moduleCharacter (x i v)) := by
    obtain ⟨i,hi⟩ := (ht v).2
    have he : v.moduleCharacter (t v)=v.moduleCharacter (x i v) := by
      simp only [Place.moduleCharacter_def,hi]
    calc
      _ = v.moduleCharacter (x i v) := he
      _ ≤ max 1 (v.moduleCharacter (x i v)) := le_max_right _ _
      _ = ∏ j∈({i}:Finset (Fin (n+1))),max 1 (v.moduleCharacter (x j v)) := by simp
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (by simp)
        (fun _ _=>by positivity) (fun _ _ _=>le_max_left _ _)
  calc
    _ ≤ ∏ v∈S,∏ i,max 1 (v.moduleCharacter (x i v)) :=
      Finset.prod_le_prod₀ (fun v _=>Place.moduleCharacter_nonneg _ _) (fun v _=>hv v)
    _ = ∏ i,∏ v∈S,max 1 (v.moduleCharacter (x i v)) := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      exact (finprod_eq_prod_of_mulSupport_toFinset_subset _ (x i).finite_height (hxS i)).symm

/-- A compact family of right matrices distorts the homogeneous row
module by at most a fixed multiplicative constant. No shortest-vector
choice or compact quotient of the full adelic group is assumed. -/
theorem exists_rowModule_compactMul_bound (C : Set (AdelicGL (n+1) K))
    (hC : IsCompact C) :
    ∃ B : ℝ, 1≤B ∧
      ∀ (x : Fin (n+1)→Adele K) (g : AdelicGL (n+1) K) (t u : Idele K),
        g∈C → IsMaxRowIdele x t → IsMaxRowIdele (x ᵥ* g.val) u →
        rowModule (x ᵥ* g.val)≤B*rowModule x := by
  let W : Set (Fin (n+1)→Adele K) := univ.pi (fun _=>{x:Adele K | x.height≤1})
  have hW : IsCompact W := isCompact_univ_pi (fun _=>Adele.isCompact_height_le 1)
  let F : (Fin (n+1)→Adele K)×AdelicGL (n+1) K→(Fin (n+1)→Adele K) :=
    fun p=>p.1 ᵥ* p.2.val
  have hF : Continuous F := by
    apply continuous_pi
    intro j
    change Continuous (fun p : (Fin (n+1)→Adele K)×AdelicGL (n+1) K=>∑ i,p.1 i*p.2.val i j)
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp continuous_fst).mul
      ((Units.continuous_val.matrix_elem _ _).comp continuous_snd)
  let D := F '' (W×ˢC)
  have hD : IsCompact D := (hW.prod hC).image hF
  have hH : Continuous (fun y : Fin (n+1)→Adele K=>∏ i,(y i).height) :=
    continuous_finsetProd _ (fun i _=>Adele.continuous_height.comp (continuous_apply i))
  obtain ⟨B,hB⟩ := hD.bddAbove_image hH.continuousOn
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro x g t u hg ht hu
  let y := Idele.toAdele t⁻¹ • x
  have hy : y∈W := fun i _=>normalizedRow_height_le_one ht i
  have hD' : y ᵥ* g.val∈D := ⟨(y,g),⟨hy,hg⟩,rfl⟩
  have he : y ᵥ* g.val=Idele.toAdele t⁻¹ • (x ᵥ* g.val) := Matrix.smul_vecMul _ _ _
  have hle := rowModule_le_prod_height (hu.smul t⁻¹)
  rw [rowModule_smul hu,map_inv,← he] at hle
  have hb := (hle.trans (hB ⟨_,hD',rfl⟩)).trans (le_max_right (1:ℝ) B)
  have hb' := (inv_mul_le_iff₀ (Idele.moduleCharacter_pos t)).mp hb
  rw [rowModule_eq_moduleCharacter ht]
  simpa only [mul_comm] using hb'

private theorem localPrimitive_vecMul_fin (v : FinPlace K)
    (x : Fin (n+1)→(Place.fin v).Completion) (g : FinitePlaceGL (n+1) v)
    (hx : (∀ i, ‖x i‖≤1) ∧ ∃ i, ‖x i‖=1)
    (hg : ∀ i j, ‖g.val i j‖≤1)
    (hgi : ∀ i j, ‖g⁻¹.val i j‖≤1) :
    (∀ i, ‖(x ᵥ* g.val) i‖≤1) ∧ ∃ i, ‖(x ᵥ* g.val) i‖=1 := by
  let y := x ᵥ* g.val
  have hy (i : Fin (n+1)) : ‖y i‖≤1 := by
    unfold y Matrix.vecMul dotProduct
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun j _=>by
        rw [norm_mul,← one_mul (1:ℝ)]
        exact mul_le_mul (hx.1 j) (hg j i) (norm_nonneg _) zero_le_one)
  refine ⟨hy,?_⟩
  by_contra! hh
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j=>‖y j‖) Finset.univ_nonempty
  have hlt : ‖y j‖<1 := lt_of_le_of_ne (hy j) (hh j)
  have hxy : y ᵥ* g⁻¹.val=x := by
    unfold y
    rw [Matrix.vecMul_vecMul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.vecMul_one]
  obtain ⟨i,hi⟩ := hx.2
  have hnorm : ‖(y ᵥ* g⁻¹.val) i‖≤‖y j‖ := by
    unfold Matrix.vecMul dotProduct
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      (fun k hk=>by rw [norm_mul,← mul_one ‖y j‖]; exact mul_le_mul (hj k hk) (hgi k i) (norm_nonneg _) (norm_nonneg _))
  rw [hxy,hi] at hnorm
  exact (not_le.mpr hlt) hnorm

/-- Right multiplication by a genuine adelic invertible matrix preserves
the existence of a maximal-coordinate idele. -/
theorem exists_maxRowIdele_vecMul {x : Fin (n+1)→Adele K} {t : Idele K}
    (ht : IsMaxRowIdele x t) (g : AdelicGL (n+1) K) :
    ∃ u : Idele K, IsMaxRowIdele (x ᵥ* g.val) u := by
  have he (v : Place K) : (fun i=>(x ᵥ* g.val) i v) =
      (fun i=>x i v) ᵥ* (adelicGLEval (n+1) v g).val := by
    funext i
    simp [Matrix.vecMul,dotProduct,adelicGLEval,GeneralLinearGroup.map,Matrix.map_apply]
    exact map_sum (Adele.eval v) _ _
  have hnz (v : Place K) : ∃ i,(x ᵥ* g.val) i v≠0 := by
    apply Function.ne_iff.mp
    intro hz
    rw [he] at hz
    have hz' := congrArg (· ᵥ* (adelicGLEval (n+1) v g)⁻¹.val) hz
    rw [Matrix.vecMul_vecMul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.vecMul_one] at hz'
    change (fun i=>x i v) = (0:Fin (n+1)→v.Completion) ᵥ* _ at hz'
    rw [Matrix.zero_vecMul] at hz'
    obtain ⟨i,hi⟩ := (ht v).2
    have hh := congrFun hz' i
    rw [hh,Pi.zero_apply,norm_zero] at hi
    exact (norm_pos_iff.mpr (t v).ne_zero).ne' hi.symm
  have hxprim : ∀ᶠ v : Place K in cofinite,(∀ i, ‖x i v‖≤1) ∧ ∃ i, ‖x i v‖=1 := by
    filter_upwards [t.eventually_norm_eq] with v hv
    simpa only [hv] using ht v
  have hg : ∀ᶠ v : Place K in cofinite,∀ i j, ‖g.val i j v‖≤1 :=
    eventually_all.mpr fun i=>eventually_all.mpr fun j=>(g.val i j).eventually_norm_le
  have hgi : ∀ᶠ v : Place K in cofinite,∀ i j, ‖g⁻¹.val i j v‖≤1 :=
    eventually_all.mpr fun i=>eventually_all.mpr fun j=>(g⁻¹.val i j).eventually_norm_le
  have hp : ∀ᶠ v : Place K in cofinite,
      (∀ i, ‖(x ᵥ* g.val) i v‖≤1) ∧ ∃ i, ‖(x ᵥ* g.val) i v‖=1 := by
    filter_upwards [hxprim,hg,hgi,Place.eventually_not_isInf] with v hv hgv hgiv hfin
    cases v with
    | inf v => exact (hfin rfl).elim
    | fin v =>
      have hh := localPrimitive_vecMul_fin v (fun i=>x i (Place.fin v))
        (adelicGLEval (n+1) (Place.fin v) g) hv hgv hgiv
      rw [← he] at hh
      exact hh
  exact exists_maxRowIdele _ hnz hp

/-- Nonzero rational rows, embedded into the actual adele space, have
a maximum idele, via the product formula and primitive local coordinates. -/
theorem exists_maxRowIdele_diag {x : Fin (n+1)→K} (hx : x≠0) :
    ∃ t : Idele K, IsMaxRowIdele (diagVec (Fin (n+1)) K x) t := by
  have hfin := Set.finite_range x
  apply exists_maxRowIdele
  · intro v
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨i,(map_ne_zero (algebraMap K v.Completion)).mpr hi⟩
  · filter_upwards [Place.eventually_abvMax hfin hx] with v hv
    constructor
    · intro i
      change ‖algebraMap K v.Completion (x i)‖≤1
      rw [Place.norm_algebraMap,← hv]
      exact v.le_abvMax hfin i
    · obtain ⟨i,hi⟩ := v.exists_eq_abvMax hfin
      exact ⟨i,by change ‖algebraMap K v.Completion (x i)‖=1; rw [Place.norm_algebraMap,hi,hv]⟩

theorem exists_maxRowIdele_rationalVecMul {x : Fin (n+1)→K} (hx : x≠0)
    (g : AdelicGL (n+1) K) : ∃ t : Idele K,
    IsMaxRowIdele (diagVec (Fin (n+1)) K x ᵥ* g.val) t := by
  obtain ⟨t,ht⟩ := exists_maxRowIdele_diag hx
  exact exists_maxRowIdele_vecMul ht g

/-- A coordinate which is a genuine idele gives a lower bound on the
homogeneous row module, by comparing the finite idelic products. -/
theorem moduleCharacter_le_rowModule {x : Fin (n+1)→Adele K} {t : Idele K}
    (ht : IsMaxRowIdele x t) (i : Fin (n+1)) (a : Idele K)
    (ha : Idele.toAdele a=x i) : Idele.moduleCharacter a≤rowModule x := by
  rw [rowModule_eq_moduleCharacter ht]
  let S : Finset (Place K) := a.finite_moduleCharacter.toFinset ∪ t.finite_moduleCharacter.toFinset
  rw [Idele.moduleCharacter_def,Idele.moduleCharacter_def,
    finprod_eq_prod_of_mulSupport_toFinset_subset _ a.finite_moduleCharacter Finset.subset_union_left,
    finprod_eq_prod_of_mulSupport_toFinset_subset _ t.finite_moduleCharacter Finset.subset_union_right]
  apply Finset.prod_le_prod₀ (fun v _=>Place.moduleCharacter_nonneg _ _)
  intro v _
  simp only [Place.moduleCharacter_def]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← Idele.toAdele_apply v a,ha]
  exact (ht v).1 i

theorem one_le_rowModule_diag {x : Fin (n+1)→K} (hx : x≠0) :
    1≤rowModule (diagVec (Fin (n+1)) K x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let a := Idele.diag (Units.mk0 (x i) hi)
  have ha : Idele.toAdele a=diagVec (Fin (n+1)) K x i := by
    ext v
    rfl
  obtain ⟨t,ht⟩ := exists_maxRowIdele_diag hx
  simpa only [a,Idele.moduleCharacter_diag] using moduleCharacter_le_rowModule ht i a ha

/-- For a fixed actual adelic matrix the set of positive rational row
modules is bounded away from zero (by compact distortion for its inverse).
Consequently one can choose a row within a factor two of the infimum,
without assuming that an adelic minimum is attained. -/
theorem exists_nearMinimal_rationalRow (g : AdelicGL (n+1) K) :
    ∃ x : Fin (n+1)→K, x≠0 ∧ ∀ y : Fin (n+1)→K, y≠0 →
      rowModule (diagVec (Fin (n+1)) K x ᵥ* g.val) ≤
        2*rowModule (diagVec (Fin (n+1)) K y ᵥ* g.val) := by
  obtain ⟨B,hB,hBound⟩ := exists_rowModule_compactMul_bound
    ({g⁻¹}:Set (AdelicGL (n+1) K)) isCompact_singleton
  have hpos : 0<B := zero_lt_one.trans_le hB
  have hlo (y : Fin (n+1)→K) (hy : y≠0) :
      B⁻¹≤rowModule (diagVec (Fin (n+1)) K y ᵥ* g.val) := by
    let z := diagVec (Fin (n+1)) K y
    obtain ⟨t,ht⟩ := exists_maxRowIdele_diag hy
    obtain ⟨u,hu⟩ := exists_maxRowIdele_vecMul ht g
    have he : (z ᵥ* g.val) ᵥ* g⁻¹.val=z := by
      rw [Matrix.vecMul_vecMul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.vecMul_one]
    have ht' : IsMaxRowIdele ((z ᵥ* g.val) ᵥ* g⁻¹.val) t := by simpa only [he] using ht
    have hb := hBound _ _ u t (mem_singleton _) hu ht'
    rw [he] at hb
    have h := (one_le_rowModule_diag hy).trans hb
    rw [← one_div]
    exact (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using h)
  let S : Set ℝ := {a | ∃ y : Fin (n+1)→K,y≠0 ∧
    a=rowModule (diagVec (Fin (n+1)) K y ᵥ* g.val)}
  have hS : S.Nonempty := ⟨rowModule (diagVec (Fin (n+1)) K (fun _=>1) ᵥ* g.val),
    ⟨fun _=>1,fun h=>one_ne_zero (congrFun h 0),rfl⟩⟩
  have hSB : BddBelow S := ⟨B⁻¹,fun a ha=>by obtain ⟨y,hy,rfl⟩ := ha; exact hlo y hy⟩
  have hInf : 0<sInf S := (inv_pos.mpr hpos).trans_le (le_csInf hS (fun a ha=>by obtain ⟨y,hy,rfl⟩ := ha; exact hlo y hy))
  obtain ⟨a,ha,hlt⟩ := exists_lt_of_csInf_lt hS (show sInf S<2*sInf S by linarith)
  obtain ⟨x,hx,rfl⟩ := ha
  refine ⟨x,hx,fun y hy=>?_⟩
  have hl : sInf S≤rowModule (diagVec (Fin (n+1)) K y ᵥ* g.val) :=
    csInf_le hSB ⟨y,hy,rfl⟩
  linarith

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
