/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.SchwartzBound
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.KernelDecay
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.LocallyConstant.Algebra

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Matrix Set MeasureTheory NumberField Filter Topology Bornology
open scoped Classical BigOperators RestrictedProduct SchwartzMap
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

abbrev ArchGL (n : ℕ) (K : Type*) [Field K] [NumberField K] :=
  ∀ w : InfinitePlace K, PlaceGL n (Place.inf w)

def archGLEntries (g : ArchGL n K) : ArchVector (Fin n × Fin n) K :=
  fun w p=>g w p.1 p.2

theorem continuous_archGLEntries : Continuous (archGLEntries (n:=n) (K:=K)) := by
  apply continuous_pi
  intro w
  apply continuous_pi
  intro p
  exact (Units.continuous_val.comp (continuous_apply w)).matrix_elem p.1 p.2

theorem adelicGLEval_continuous (v : Place K) :
    Continuous (adelicGLEval n v : AdelicGL n K → PlaceGL n v) :=
  (RestrictedProduct.continuous_eval v).comp (adelicGLRestrictedProductEquiv n K).continuous

def archGLProjection (g : AdelicGL n K) : ArchGL n K := fun w=>adelicGLEval n (Place.inf w) g

theorem continuous_archGLProjection : Continuous (archGLProjection (n:=n) (K:=K)) :=
  continuous_pi fun w=>adelicGLEval_continuous _

def basicGL (n : ℕ) (w : FinPlace K) : PlaceGL n (.fin w)→ℂ :=
  (placeGLSubgroup n (.fin w) : Set _).indicator (fun _=>1)

/-- Restricted smooth, compactly supported tests on the actual adelic
general linear group. The archimedean factor is extended by zero, and
the nonstandard finite factors are genuinely locally constant tests on GL. -/
structure RestrictedGLTest (n : ℕ) (K : Type*) [Field K] [NumberField K] where
  arch : 𝓢(ArchVector (Fin n × Fin n) K,ℂ)
  arch_compact : HasCompactSupport (arch ∘ archGLEntries)
  fin (w : FinPlace K) : PlaceGL n (.fin w)→ℂ
  finite_test (w) : IsLocallyConstant (fin w) ∧ HasCompactSupport (fin w)
  standard : ∀ᶠ w : FinPlace K in cofinite, fin w=basicGL n w

def RestrictedGLTest.eval (T : RestrictedGLTest n K) (g : AdelicGL n K) : ℂ :=
  T.arch (archGLEntries (archGLProjection g))*∏ᶠ w, T.fin w (adelicGLEval n (.fin w) g)

/-- The restricted compact test is exactly left hyperspecial-invariant
at each place where its local test is the prescribed unit indicator. -/
theorem RestrictedGLTest.eval_mul_left_standard (T : RestrictedGLTest n K)
    (v : FinPlace K) (hv : T.fin v=basicGL n v)
    (k : finitePlaceIntegralSubgroup n v) (g : AdelicGL n K) :
    T.eval (placeGLEmbed n (.fin v) k.val*g)=T.eval g := by
  unfold RestrictedGLTest.eval
  have harch : archGLProjection (placeGLEmbed n (.fin v) k.val*g)=archGLProjection g := by
    funext w
    change adelicGLEval n (.inf w) (placeGLEmbed n (.fin v) k.val*g)=adelicGLEval n (.inf w) g
    rw [map_mul,adelicGLEval_placeGLEmbed_ne n (by simp),one_mul]
  rw [harch]
  have hfin : (fun w : FinPlace K=>T.fin w (adelicGLEval n (.fin w)
      (placeGLEmbed n (.fin v) k.val*g)))=
      (fun w : FinPlace K=>T.fin w (adelicGLEval n (.fin w) g)) := by
    funext w
    rw [map_mul]
    rcases eq_or_ne w v with heq | hw
    · subst w
      rw [adelicGLEval_placeGLEmbed_same,hv]
      unfold basicGL
      have hk : k.val∈placeGLSubgroup n (.fin v) := k.property
      have he : k.val*adelicGLEval n (.fin v) g∈placeGLSubgroup n (.fin v) ↔
          adelicGLEval n (.fin v) g∈placeGLSubgroup n (.fin v) :=
        by
        constructor
        · intro h; simpa using (placeGLSubgroup n (.fin v)).mul_mem
            ((placeGLSubgroup n (.fin v)).inv_mem hk) h
        · intro h; exact (placeGLSubgroup n (.fin v)).mul_mem hk h
      by_cases hl : adelicGLEval n (.fin v) g∈placeGLSubgroup n (.fin v)
      · rw [indicator_of_mem (he.mpr hl),indicator_of_mem hl]
      · rw [indicator_of_notMem (mt he.mp hl),indicator_of_notMem hl]
    · rw [adelicGLEval_placeGLEmbed_ne n (by simpa using hw),one_mul]
  rw [hfin]


theorem RestrictedGLTest.continuous (T : RestrictedGLTest n K) : Continuous T.eval := by
  let f (v : Place K) : PlaceGL n v→ℂ :=
    match v with | .inf _=>fun _=>1 | .fin w=>T.fin w
  have hf : ∀ v,Continuous (f v) := by intro v; cases v; exact continuous_const;exact (T.finite_test _).1.continuous
  have hbase : ∀ᶠ v : Place K in cofinite,∀ x∈(placeGLSubgroup n v : Set _),f v x=1 :=
    Place.eventually_iff_fin.mpr (T.standard.mono fun w hw x hx=>by rw [show f (.fin w)=T.fin w from rfl,hw,basicGL,indicator_of_mem hx])
  have ht := RProd.continuous_tensor (placeGLSubgroup_isOpen n) f hf hbase
  have hh (x : RestrictedAdelicGL n K) : (∏ᶠ v : Place K,f v (x v)) =
      ∏ᶠ w : FinPlace K,T.fin w (x (.fin w)) := by
    have hfin : Function.HasFiniteMulSupport (fun v : Place K=>f v (x v)) :=
      x.2.mp (hbase.mono fun v h hx=>h _ hx)
    rw [Place.finprod_split hfin]
    simp [f]
  exact ((T.arch.continuous.comp continuous_archGLEntries).comp continuous_archGLProjection).mul
    (by
      have hh' : Continuous (fun x : RestrictedAdelicGL n K=>∏ᶠ w,T.fin w (x (.fin w))) := by simpa only [hh] using ht
      exact hh'.comp (adelicGLRestrictedProductEquiv n K).continuous)

/-- A restricted test evaluated on an adele has only finitely many
nontrivial finite factors. -/
theorem RestrictedGLTest.finiteMulSupport_eval (T : RestrictedGLTest n K) (g : AdelicGL n K) :
    Function.HasFiniteMulSupport (fun w : FinPlace K=>T.fin w (adelicGLEval n (.fin w) g)) := by
  apply (T.standard.and (Place.eventually_iff_fin.mp (adelicGLToPlaces g).2)).mono
  rintro v ⟨hv,hInt⟩
  change T.fin v (adelicGLEval n (.fin v) g)=1
  change adelicGLEval n (.fin v) g∈placeGLSubgroup n (.fin v) at hInt
  rw [hv,basicGL,indicator_of_mem hInt]

theorem RestrictedGLTest.hasCompactSupport (T : RestrictedGLTest n K) : HasCompactSupport T.eval := by
  let A := tsupport (T.arch ∘ archGLEntries)
  let D (v : Place K) : Set (PlaceGL n v) :=
    match v with
    | .inf w=> (fun g : ArchGL n K=>g w) '' A
    | .fin w=> tsupport (T.fin w)
  have hD (v : Place K) : IsCompact (D v) := by
    cases v with
    | inf w=>exact T.arch_compact.image (continuous_apply w)
    | fin w=>exact (T.finite_test w).2
  have hbase : ∀ᶠ v : Place K in cofinite,D v⊆(placeGLSubgroup n v : Set _) := by
    apply Place.eventually_iff_fin.mpr
    filter_upwards [T.standard] with w hw
    change tsupport (T.fin w)⊆_
    rw [hw,basicGL]
    exact closure_minimal support_indicator_subset (finitePlaceIntegralSubgroup_isCompact n w).isClosed
  have hc := (adelicGLRestrictedProductEquiv n K).toHomeomorph.isCompact_preimage.mpr
    (RProd.isCompact_pi (placeGLSubgroup_isOpen n) hD hbase)
  apply hc.of_isClosed_subset (isClosed_tsupport T.eval)
  apply closure_minimal _ hc.isClosed
  intro g hg v
  have hg' : T.eval g≠0 := hg
  have hA : T.arch (archGLEntries (archGLProjection g))≠0 := fun e=>hg' (by simp [RestrictedGLTest.eval,e])
  have hF (w : FinPlace K) : T.fin w (adelicGLEval n (.fin w) g)≠0 := by
    intro e
    apply hg'
    have hs := T.finiteMulSupport_eval g
    rw [RestrictedGLTest.eval,finprod_eq_zero _ w e hs,mul_zero]
  cases v with
  | inf w=>exact ⟨archGLProjection g,subset_tsupport _ hA,rfl⟩
  | fin w=>exact subset_tsupport _ (hF w)

open scoped Matrix.Norms.Operator in
/-- The matrix-coordinate presentation of the archimedean general linear
group is an open embedding into all actual archimedean matrix entries. -/
theorem isOpenEmbedding_archGLEntries :
    Topology.IsOpenEmbedding (archGLEntries (n:=n) (K:=K)) := by
  have h (w : InfinitePlace K) : Topology.IsOpenEmbedding
      (fun g : PlaceGL n (.inf w)=>(fun p : Fin n×Fin n=>g p.1 p.2)) := by
    let F := (Place.inf w : Place K).Completion
    let e : Matrix (Fin n) (Fin n) F ≃ₜ (Fin n×Fin n→F) :=
      { toEquiv :=
          { toFun:=fun M p=>M p.1 p.2
            invFun:=fun x i j=>x (i,j)
            left_inv:=fun M=>rfl
            right_inv:=fun x=>funext fun p=>by cases p;rfl }
        continuous_toFun:=continuous_pi fun p=>(continuous_apply p.2).comp (continuous_apply p.1)
        continuous_invFun:=continuous_pi fun i=>continuous_pi fun j=>continuous_apply (i,j) }
    exact e.isOpenEmbedding.comp (Units.isOpenEmbedding_val (R:=Matrix (Fin n) (Fin n) F))
  exact Topology.IsOpenEmbedding.piMap h

/-- Smooth compact matrix-coordinate functions supported inside the
actual invertible locus have compact pullback to the archimedean group. -/
theorem hasCompactSupport_archGLEntries {f : ArchVector (Fin n×Fin n) K→ℂ}
    (hc : HasCompactSupport f) (hs : tsupport f⊆Set.range (archGLEntries (n:=n) (K:=K))) :
    HasCompactSupport (f ∘ archGLEntries (n:=n) (K:=K)) := by
  let e := archGLEntries (n:=n) (K:=K)
  have he := (isOpenEmbedding_archGLEntries (n:=n) (K:=K)).isEmbedding
  have hpre : IsCompact (e ⁻¹' tsupport f) := by
    apply he.isCompact_iff.mpr
    rw [Set.image_preimage_eq_inter_range,inter_eq_left.mpr hs]
    exact hc
  exact hpre.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun g hg=>subset_tsupport _ hg) ((isClosed_tsupport f).preimage he.continuous))

/-- In particular the genuine restricted compact smooth test class
is nonvacuous, including at the identity of the norm-one subgroup. -/
theorem exists_restrictedGLTest_one :
    ∃ T : RestrictedGLTest n K,T.eval 1=1 := by
  let e := archGLEntries (n:=n) (K:=K)
  let x₀ := e (1 : ArchGL n K)
  have he := isOpenEmbedding_archGLEntries (n:=n) (K:=K)
  have hu : Set.range e∈𝓝 x₀ := he.isOpen_range.mem_nhds ⟨1,rfl⟩
  obtain ⟨f,hfs,hfc,hfd,_,hf1⟩ := exists_contDiff_tsupport_subset (n:=⊤) hu
  let F : ArchVector (Fin n×Fin n) K→ℂ := Complex.ofRealCLM ∘ f
  have hFc : HasCompactSupport F := hfc.comp_left rfl
  have hFs : tsupport F⊆Set.range e := (tsupport_comp_subset rfl _).trans hfs
  let A := hFc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hfd)
  have hfin (w : FinPlace K) : IsLocallyConstant (basicGL n w) ∧ HasCompactSupport (basicGL n w) := by
    let U : Set (PlaceGL n (.fin w)) := placeGLSubgroup n (.fin w)
    have hc := finitePlaceIntegralSubgroup_isCompact n w
    have hcl : IsClopen U := ⟨hc.isClosed,placeGLSubgroup_isOpen n (.fin w)⟩
    refine ⟨?_,?_⟩
    · change IsLocallyConstant (U.indicator (1 : PlaceGL n (.fin w)→ℂ))
      rw [←LocallyConstant.coe_charFn ℂ hcl]
      exact (LocallyConstant.charFn ℂ hcl).isLocallyConstant
    · exact hc.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal support_indicator_subset hc.isClosed)
  let T : RestrictedGLTest n K :=
    ⟨A,hasCompactSupport_archGLEntries hFc hFs,basicGL n,hfin,Eventually.of_forall fun _=>rfl⟩
  refine ⟨T,?_⟩
  have harch : archGLProjection (1 : AdelicGL n K)=1 := by
    funext w
    simp [archGLProjection]
  have hstd : (∏ᶠ w : FinPlace K,T.fin w (adelicGLEval n (.fin w) 1))=1 := by
    simp [T,basicGL]
  rw [RestrictedGLTest.eval,harch,hstd,mul_one]
  change Complex.ofReal (f x₀)=1
  rw [hf1]
  simp

variable (p : Pattern n)

def rootArch (x : ArchVector (Index p) K) : ArchVector (Fin n × Fin n) K :=
  fun w ij=>matrixOfCoords p (x w) ij.1 ij.2

def rootArchLinear : ArchVector (Index p) K →L[ℝ] ArchVector (Fin n × Fin n) K :=
  (show ArchVector (Index p) K →ₗ[ℝ] ArchVector (Fin n × Fin n) K from
    { toFun := fun x w ij=>if h : p.lt ij.1 ij.2 then x w ⟨ij,h⟩ else 0
      map_add' := by intro x y;ext w ij;by_cases h : p.lt ij.1 ij.2 <;> simp [h]
      map_smul' := by intro r x;ext w ij;by_cases h : p.lt ij.1 ij.2 <;> simp [h] }).toContinuousLinearMap

theorem rootArch_hasTemperateGrowth : (rootArch (K:=K) p).HasTemperateGrowth := by
  have he : rootArch (K:=K) p = fun x=>rootArchLinear p x+rootArch p 0 := by
    funext x w ij
    by_cases h : p.lt ij.1 ij.2 <;> simp [rootArch,rootArchLinear,matrixOfCoords,h]
  rw [he]
  exact (rootArchLinear (K:=K) p).hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)

theorem rootArch_antilipschitz : AntilipschitzWith 1 (rootArch (K:=K) p) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro w
  apply (dist_pi_le_iff dist_nonneg).2
  intro ij
  have h₁ := (dist_pi_le_iff dist_nonneg).1 (show dist (rootArch p x) (rootArch p y) ≤ _ from le_rfl) w
  have h₂ := (dist_pi_le_iff dist_nonneg).1 h₁ ij.val
  simpa [rootArch,matrixOfCoords,ij.property] using h₂

def rootRestrictCLM : 𝓢(ArchVector (Fin n × Fin n) K,ℂ) →L[ℝ] 𝓢(ArchVector (Index p) K,ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (rootArch_hasTemperateGrowth p) (rootArch_antilipschitz p)

theorem rootRestrictCLM_apply (f : 𝓢(ArchVector (Fin n × Fin n) K,ℂ)) (x : ArchVector (Index p) K) :
    rootRestrictCLM p f x=f (rootArch p x) := rfl

def localRootTranslate (v : Place K) (g h : PlaceGL n v) (x : Index p→v.Completion) :
    PlaceGL n v := g⁻¹*(grpOfCoords p x).val*h

theorem continuous_localRootTranslate (v : Place K) :
    Continuous (fun z : (PlaceGL n v × PlaceGL n v) × (Index p→v.Completion) =>
      localRootTranslate p v z.1.1 z.1.2 z.2) := by
  unfold localRootTranslate
  exact ((continuous_fst.comp continuous_fst).inv.mul
    (continuous_subtype_val.comp ((homeomorphCoordsRing p v.Completion).symm.continuous.comp continuous_snd))).mul
      (continuous_snd.comp continuous_fst)

/-- The root-entry projection of a compact set of translated matrices
bounds every root coordinate of a nonzero test section. -/
theorem localRootTranslate_support (v : Place K)
    (f : PlaceGL n v→ℂ) (hf : HasCompactSupport f)
    (C : Set (PlaceGL n v × PlaceGL n v)) (hC : IsCompact C) :
    ∃ D : Set (Index p→v.Completion),IsCompact D ∧
      ∀ z∈C,∀ x∉D,f (localRootTranslate p v z.1 z.2 x)=0 := by
  let R : (PlaceGL n v × PlaceGL n v) × PlaceGL n v → (Index p→v.Completion) :=
    fun z ij=> (z.1.1*z.2*z.1.2⁻¹) ij.val.1 ij.val.2
  have hR : Continuous R := by
    apply continuous_pi
    intro ij
    exact (Units.continuous_val.comp (((continuous_fst.comp continuous_fst).mul continuous_snd).mul
      (continuous_snd.comp continuous_fst).inv)).matrix_elem ij.val.1 ij.val.2
  refine ⟨R '' (C ×ˢ tsupport f),(hC.prod hf).image hR,?_⟩
  intro z hz x hx
  by_contra hn
  apply hx
  refine ⟨(z,localRootTranslate p v z.1 z.2 x),⟨hz,subset_tsupport _ hn⟩,?_⟩
  have he : z.1*localRootTranslate p v z.1 z.2 x*z.2⁻¹=(grpOfCoords p x).val := by
    simp [localRootTranslate,mul_assoc]
  funext ij
  change (z.1*localRootTranslate p v z.1 z.2 x*z.2⁻¹) ij.val.1 ij.val.2 = _
  rw [he,grpOfCoords_apply_of_lt p x ij.property]

def RestrictedGLTest.rootFinite (T : RestrictedGLTest n K) (g h : AdelicGL n K) (w : FinPlace K) :
    FiniteVector (Index p) w→ℂ :=
  T.fin w ∘ localRootTranslate p (.fin w) (adelicGLEval n (.fin w) g) (adelicGLEval n (.fin w) h)

set_option maxHeartbeats 800000 in
theorem RestrictedGLTest.rootFinite_test (T : RestrictedGLTest n K) (g h : AdelicGL n K)
    (w : FinPlace K) : CompactLocallyConstant (.fin w) (T.rootFinite p g h w) := by
  let z := (adelicGLEval n (.fin w) g,adelicGLEval n (.fin w) h)
  have hc : Continuous (localRootTranslate p (.fin w) z.1 z.2) :=
    by
      have hu : Continuous (fun x : FiniteVector (Index p) w=>(grpOfCoords p x).val) :=
        continuous_subtype_val.comp (homeomorphCoordsRing p (Place.fin w).Completion).symm.continuous
      exact (continuous_const.mul hu).mul continuous_const
  refine ⟨(T.finite_test w).1.comp_continuous hc,?_⟩
  obtain ⟨D,hD,hs⟩ := localRootTranslate_support p _ _ (T.finite_test w).2 {z} isCompact_singleton
  apply hD.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hD.isClosed
  intro x hx
  by_contra h
  exact hx (hs z rfl x h)

theorem localRoot_integral_iff (w : FinPlace K) (x : FiniteVector (Index p) w) :
    (grpOfCoords p x).val∈placeGLSubgroup n (.fin w) ↔ x∈integerVec (Index p) K (.fin w) := by
  rw [placeGLSubgroup,integralSubgroup_eq_matrix_units]
  constructor
  · intro h
    apply (AddSubgroup.mem_pi _).mpr
    intro ij _
    have he := h.1 ij.val.1 ij.val.2
    change (grpOfCoords p x).val ij.val.1 ij.val.2∈(Place.fin w).subring at he
    rw [grpOfCoords_apply_of_lt p x ij.property] at he
    exact he
  · intro h
    let R := (Place.fin w).subring
    let y : Index p→R := fun ij=>⟨x ij,(AddSubgroup.mem_pi _).mp h ij (Set.mem_univ _)⟩
    have he : R.subtype.mapMatrix (matrixOfCoords p y)=matrixOfCoords p x := by
      ext i j
      by_cases hij : p.lt i j
      · simp [matrixOfCoords,hij,y]
      · simp only [RingHom.mapMatrix_apply,Matrix.map_apply,matrixOfCoords,dif_neg hij,Matrix.one_apply]
        split <;> simp
    constructor
    · intro i j
      change matrixOfCoords p x i j∈R
      rw [←he]
      exact (matrixOfCoords p y i j).property
    · intro i j
      change (matrixOfCoords p x).adjugate i j∈R
      rw [←he,←RingHom.map_adjugate]
      exact ((matrixOfCoords p y).adjugate i j).property

theorem RestrictedGLTest.rootFinite_eq_basic (T : RestrictedGLTest n K) (g h : AdelicGL n K)
    (w : FinPlace K) (hw : T.fin w=basicGL n w)
    (hg : adelicGLEval n (.fin w) g∈placeGLSubgroup n (.fin w))
    (hh : adelicGLEval n (.fin w) h∈placeGLSubgroup n (.fin w)) :
    T.rootFinite p g h w=basicVec (Index p) w := by
  funext x
  rw [RestrictedGLTest.rootFinite,Function.comp_apply,hw,basicGL,basicVec]
  change adelicGLEval n (.fin w) g∈placeGLSubgroup n (.fin w) at hg
  change adelicGLEval n (.fin w) h∈placeGLSubgroup n (.fin w) at hh
  let H := placeGLSubgroup n (.fin w)
  have hmem : localRootTranslate p (.fin w) (adelicGLEval n (.fin w) g) (adelicGLEval n (.fin w) h) x∈H
      ↔ (grpOfCoords p x).val∈H := by
    constructor
    · intro h
      have h' := H.mul_mem (H.mul_mem hg h) (H.inv_mem hh)
      simpa [localRootTranslate,mul_assoc] using h'
    · intro h
      exact H.mul_mem (H.mul_mem (H.inv_mem hg) h) hh
  by_cases hx : x∈integerVec (Index p) K (.fin w)
  · rw [indicator_of_mem hx,indicator_of_mem (hmem.mpr ((localRoot_integral_iff p w x).mpr hx))]
  · rw [indicator_of_notMem hx,indicator_of_notMem (fun h=>hx ((localRoot_integral_iff p w x).mp (hmem.mp h)))]

theorem RestrictedGLTest.rootFinite_standard (T : RestrictedGLTest n K) (g h : AdelicGL n K) :
    ∀ᶠ w in cofinite,T.rootFinite p g h w=basicVec (Index p) w := by
  filter_upwards [T.standard,Place.eventually_iff_fin.mp (adelicGLToPlaces g).2,
    Place.eventually_iff_fin.mp (adelicGLToPlaces h).2] with w hw hg hh
  exact T.rootFinite_eq_basic p g h w hw hg hh

def RestrictedGLTest.rootTest (T : RestrictedGLTest n K) (g h : AdelicGL n K) : RestrictedTest (Index p) K where
  arch := rootRestrictCLM p (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archTranslate g h) T.arch)
  fin := T.rootFinite p g h
  finite_test := T.rootFinite_test p g h
  standard := T.rootFinite_standard p g h

theorem adelicGLEval_grpOfCoords (v : Place K) (x : Index p→Adele K) :
    adelicGLEval n v (grpOfCoords p x).val = (grpOfCoords p (fun ij=>x ij v)).val := by
  apply Units.ext
  ext i j
  change (matrixOfCoords p x i j) v=matrixOfCoords p (fun ij=>x ij v) i j
  by_cases hij : p.lt i j
  · simp [matrixOfCoords,hij]
  · simp only [matrixOfCoords,dif_neg hij,Matrix.one_apply]
    split <;> simp

theorem RestrictedGLTest.rootTest_eval (T : RestrictedGLTest n K) (g h : AdelicGL n K)
    (x : Index p→Adele K) :
    (T.rootTest p g h).eval x=T.eval (g⁻¹*(grpOfCoords p x).val*h) := by
  unfold RestrictedTest.eval restrictedTensor RestrictedGLTest.eval
  congr 1
  · rw [RestrictedGLTest.rootTest,rootRestrictCLM_apply,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    apply congrArg (fun z=>T.arch z)
    funext w ij
    rw [archTranslate_apply]
    simp only [archGLEntries,archGLProjection,map_mul,adelicGLEval_grpOfCoords]
    rfl
  · apply finprod_congr
    intro w
    simp [RestrictedGLTest.rootTest,RestrictedGLTest.rootFinite,localRootTranslate,map_mul,map_inv,adelicGLEval_grpOfCoords]


/-- Joint local constancy and a common compact support imply that compact
translation parameters yield only finitely many local test sections. -/
private theorem finite_locallyConstant_sections {P X V : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [Zero V] (F : P×X→V) (hF : IsLocallyConstant F)
    {C : Set P} (hC : IsCompact C) {D : Set X} (hD : IsCompact D)
    (hD' : ∀ p∈C,∀ x∉D,F (p,x)=0) :
    ((fun p x=>F (p,x)) '' C).Finite := by
  let f : C→(X→V) := fun p x=>F (p.val,x)
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro p
    let Q : Set (P×X) := {z | F z=F (p.val,z.2)}
    have hQ : IsOpen Q := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      change F z=F (p.val,z.2) at hz
      have h₁ : ∀ᶠ w in 𝓝 z,F w=F z := hF.eventually_eq z
      have h₂ : ∀ᶠ w in 𝓝 z,F (p.val,w.2)=F (p.val,z.2) :=
        (hF.comp_continuous (continuous_const.prodMk continuous_snd)).eventually_eq z
      filter_upwards [h₁,h₂] with w hw hv
      exact hw.trans (hz.trans hv.symm)
    have hPQ : {p.val} ×ˢ D⊆Q := by
      rintro ⟨q,x⟩ ⟨hq,hx⟩
      have he : q=p.val := hq
      subst q
      rfl
    obtain ⟨U,W,hU,hW,hu,hw,hUW⟩ := generalized_tube_lemma isCompact_singleton hD hQ hPQ
    have hUp : p.val∈U := hu rfl
    have hev : ∀ᶠ q : C in 𝓝 p,q.val∈U :=
      continuous_subtype_val.continuousAt (hU.mem_nhds hUp)
    filter_upwards [hev] with q hq
    funext x
    by_cases hx : x∈D
    · exact hUW ⟨hq,hw hx⟩
    · exact (hD' q.val q.property x hx).trans (hD' p.val p.property x hx).symm
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : TopologicalSpace (X→V) := ⊥
  let : DiscreteTopology (X→V) := ⟨rfl⟩
  have hfin := (isCompact_range hloc.continuous).finite_of_discrete
  convert hfin using 1
  ext f'
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.val,p.property,rfl⟩

/-- Compact subsets of the actual adelic group lie in a single restricted
product stage. -/
theorem eventually_integral_on_compact {C : Set (AdelicGL n K)} (hC : IsCompact C) :
    ∀ᶠ w : FinPlace K in cofinite,∀ g∈C,adelicGLEval n (.fin w) g∈placeGLSubgroup n (.fin w) := by
  let S (g : AdelicGL n K) : Finset (Place K) := (Filter.mem_cofinite.mp (adelicGLToPlaces g).2).toFinset
  let A (g : AdelicGL n K) (v : Place K) : Set (PlaceGL n v) :=
    if v∈S g then univ else placeGLSubgroup n v
  let U (g : AdelicGL n K) : Set (AdelicGL n K) :=
    (adelicGLRestrictedProductEquiv n K) ⁻¹' RProd.pi (A g)
  have hU (g : AdelicGL n K) : IsOpen (U g) := by
    apply (RProd.isOpen_pi (placeGLSubgroup_isOpen n) ?_ ?_).preimage
      (adelicGLRestrictedProductEquiv n K).continuous
    · intro v
      by_cases hv : v∈S g <;> simp [A,hv,placeGLSubgroup_isOpen]
    · filter_upwards [] with v
      by_cases hv : v∈S g <;> simp [A,hv]
  have hself (g : AdelicGL n K) : g∈U g := by
    intro v
    by_cases hv : v∈S g
    · simp [A,hv]
    · have hm : (adelicGLToPlaces g) v∈placeGLSubgroup n v := by
        by_contra hn
        exact hv ((Filter.mem_cofinite.mp (adelicGLToPlaces g).2).mem_toFinset.mpr hn)
      change adelicGLEval n v g∈placeGLSubgroup n v at hm
      change adelicGLEval n v g∈A g v
      change (adelicGLEval n v) g∈(if v∈S g then univ else (placeGLSubgroup n v : Set _))
      rw [ite_eq_right hv]
      exact hm
  obtain ⟨t,ht⟩ := hC.elim_finite_subcover U hU (fun g hg=>mem_iUnion.mpr ⟨g,hself g⟩)
  have hbad : ∀ᶠ v : Place K in cofinite,v∉t.biUnion S := by
    apply Filter.mem_cofinite.mpr
    convert (t.biUnion S).finite_toSet using 1
    ext v
    simp only [mem_compl_iff,mem_ofPred_eq,not_not,Finset.mem_coe]
  apply (Place.eventually_iff_fin (P:=fun v=>∀ g∈C,adelicGLEval n v g∈placeGLSubgroup n v)).mp
  filter_upwards [hbad] with v hv g hg
  obtain ⟨z,hz,hgz⟩ := mem_iUnion₂.mp (ht hg)
  have hvz : v∉S z := fun h=>hv (Finset.mem_biUnion.mpr ⟨z,hz,h⟩)
  have hm := hgz v
  change adelicGLEval n v g∈A z v at hm
  change (adelicGLEval n v) g∈(if v∈S z then univ else (placeGLSubgroup n v : Set _)) at hm
  rw [ite_eq_right hvz] at hm
  exact hm

theorem RestrictedGLTest.rootTest_arch_bounded (T : RestrictedGLTest n K)
    {C : Set (AdelicGL n K×AdelicGL n K)} (hC : IsCompact C) :
    IsVonNBounded ℝ ((fun z=> (T.rootTest p z.1 z.2).arch) '' C) := by
  let L (z : AdelicGL n K×AdelicGL n K) := archTranslate z.1 z.2
  obtain ⟨B,hB⟩ := (hC.image (continuous_archTranslate (K:=K) (n:=n)).norm).bddAbove
  obtain ⟨D,hD⟩ := (hC.image ((continuous_archTranslate (K:=K) (n:=n)).norm.comp
    (continuous_fst.inv.prodMk continuous_snd.inv))).bddAbove
  have hb : IsVonNBounded ℝ ((fun a : ArchVector (Fin n×Fin n) K≃L[ℝ] _=>
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ a T.arch) '' (L '' C)) :=
    isVonNBounded_schwartzLinearPullback T.arch (le_max_left _ _) (le_max_left _ _)
      (by rintro _ ⟨z,hz,rfl⟩;exact (hB ⟨z,hz,rfl⟩).trans (le_max_right _ _))
      (by rintro _ ⟨z,hz,rfl⟩;change ‖(archTranslate z.1 z.2).symm.toContinuousLinearMap‖≤_;rw [archTranslate_symm];exact (hD ⟨z,hz,rfl⟩).trans (le_max_right _ _))
  have he : ((fun z=>(T.rootTest p z.1 z.2).arch) '' C) =
      (rootRestrictCLM (K:=K) p) '' ((fun a : ArchVector (Fin n×Fin n) K≃L[ℝ] _=>
        SchwartzMap.compCLMOfContinuousLinearEquiv ℝ a T.arch) '' (L '' C)) := by
    rw [image_image,image_image]
    rfl
  rw [he]
  exact hb.image (rootRestrictCLM p)

theorem RestrictedGLTest.rootTest_fin_finite (T : RestrictedGLTest n K)
    {C : Set (AdelicGL n K×AdelicGL n K)} (hC : IsCompact C) (w : FinPlace K) :
    ((fun z=>(T.rootTest p z.1 z.2).fin w) '' C).Finite := by
  let L (z : AdelicGL n K×AdelicGL n K) := (adelicGLEval n (.fin w) z.1,adelicGLEval n (.fin w) z.2)
  let F (z : (PlaceGL n (.fin w)×PlaceGL n (.fin w))×FiniteVector (Index p) w) :=
    T.fin w (localRootTranslate p (.fin w) z.1.1 z.1.2 z.2)
  have hF : IsLocallyConstant F := (T.finite_test w).1.comp_continuous (continuous_localRootTranslate p _)
  have hc : IsCompact (L '' C) := hC.image
    ((adelicGLEval_continuous _).comp continuous_fst |>.prodMk ((adelicGLEval_continuous _).comp continuous_snd))
  obtain ⟨D,hD,hD'⟩ := localRootTranslate_support p _ _ (T.finite_test w).2 _ hc
  have hfin := finite_locallyConstant_sections F hF hc hD hD'
  rw [image_image] at hfin
  exact hfin


theorem RestrictedGLTest.rootFourier_uniform (T : RestrictedGLTest n K) (m : ℕ)
    {C : Set (AdelicGL n K×AdelicGL n K)} (hC : IsCompact C) :
    ∃ B≥0,∀ z∈C,∀ x : Index p→Adele K,
      (∏ i,(x i).height^m) *
        ‖vecFourier (Index p) K (fun y=>T.eval (z.1⁻¹*(grpOfCoords p y).val*z.2)) x‖≤B := by
  let H (z : AdelicGL n K×AdelicGL n K) := (T.rootTest p z.1 z.2).hat
  have hA : IsVonNBounded ℝ ((fun t : RestrictedTest (Index p) K=>t.arch) '' (H '' C)) := by
    rw [image_image]
    have he (z : AdelicGL n K×AdelicGL n K) :
        (H z).arch=archVectorFourierCLM (Index p) K (T.rootTest p z.1 z.2).arch := by
      ext x
      exact (congrFun (RestrictedTest.hat_arch _) x).trans (archVectorFourierCLM_apply _ _ _ _).symm
    simp_rw [he]
    rw [←image_image]
    exact (T.rootTest_arch_bounded p hC).image _
  have hstandard : ∀ᶠ w : FinPlace K in cofinite,∀ z∈C,(H z).fin w=basicVec (Index p) w := by
    filter_upwards [T.standard,eventually_integral_on_compact (hC.image continuous_fst),
      eventually_integral_on_compact (hC.image continuous_snd),
      eventually_fourier_basicVec (I:=Index p) (K:=K)] with w hw h₁ h₂ hF z hz
    change localVecFourier (.fin w) (T.rootFinite p z.1 z.2 w)=_
    rw [T.rootFinite_eq_basic p z.1 z.2 w hw (h₁ _ ⟨z,hz,rfl⟩) (h₂ _ ⟨z,hz,rfl⟩),hF]
  let S := (Filter.mem_cofinite.mp hstandard).toFinset
  have hstandard' : ∀ t∈H '' C,∀ w∉S,t.fin w=basicVec (Index p) w := by
    rintro _ ⟨z,hz,rfl⟩ w hw
    by_contra he
    exact hw ((Filter.mem_cofinite.mp hstandard).mem_toFinset.mpr (fun h=>he (h z hz)))
  have hf (w : FinPlace K) : ((fun t : RestrictedTest (Index p) K=>t.fin w) '' (H '' C)).Finite := by
    rw [image_image]
    have he : ((fun z=>(H z).fin w) '' C) =
        localVecFourier (.fin w) '' ((fun z=>(T.rootTest p z.1 z.2).fin w) '' C) := by
      rw [image_image]
      rfl
    rw [he]
    exact (T.rootTest_fin_finite p hC w).image _
  obtain ⟨B,hB,h⟩ := restrictedTest_uniform_heightBound m _ hA S hstandard' (fun w _=>hf w)
  refine ⟨B,hB,fun z hz x=>?_⟩
  have hh := h (H z) ⟨z,hz,rfl⟩ x
  change (∏ i,(x i).height^m)*‖(T.rootTest p z.1 z.2).hat.eval x‖≤B at hh
  rw [RestrictedTest.hat_eval] at hh
  have he : (T.rootTest p z.1 z.2).eval=fun y=>T.eval (z.1⁻¹*(grpOfCoords p y).val*z.2) :=
    funext (T.rootTest_eval p z.1 z.2)
  rw [he] at hh
  exact hh

theorem RestrictedGLTest.rootSlice_compact (T : RestrictedGLTest n K) (g h : AdelicGL n K) :
    HasCompactSupport (fun u : p.grp (Adele K)=>T.eval (g⁻¹*u.val*h)) := by
  let R (v : AdelicGL n K) : Index p→Adele K :=
    fun i=>(g*v*h⁻¹) i.val.1 i.val.2
  have hR : Continuous R := by
    apply continuous_pi
    intro i
    exact (Units.continuous_val.comp ((continuous_const.mul continuous_id).mul continuous_const)).matrix_elem i.val.1 i.val.2
  have hc : HasCompactSupport (fun x : Index p→Adele K=>T.eval (g⁻¹*(grpOfCoords p x).val*h)) := by
    apply (T.hasCompactSupport.image hR).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (T.hasCompactSupport.image hR).isClosed
    intro x hx
    refine ⟨g⁻¹*(grpOfCoords p x).val*h,subset_tsupport _ hx,?_⟩
    funext i
    change (g*(g⁻¹*(grpOfCoords p x).val*h)*h⁻¹) i.val.1 i.val.2=_
    rw [show g*(g⁻¹*(grpOfCoords p x).val*h)*h⁻¹=(grpOfCoords p x).val by simp [mul_assoc],
      grpOfCoords_apply_of_lt p x i.property]
  convert hc.comp_homeomorph (homeomorphCoords p K) using 1
  funext u
  change T.eval (g⁻¹*u.val*h)=T.eval (g⁻¹*(grpOfCoords p (homeomorphCoords p K u)).val*h)
  rw [show grpOfCoords p (homeomorphCoords p K u)=u from (homeomorphCoords p K).symm_apply_apply u]

theorem RestrictedGLTest.rootSlice_continuous (T : RestrictedGLTest n K) (g h : AdelicGL n K) :
    Continuous (fun u : p.grp (Adele K)=>T.eval (g⁻¹*u.val*h)) :=
  T.continuous.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)

theorem RestrictedGLTest.rootSlice_schwartz (T : RestrictedGLTest n K) (g h : AdelicGL n K) :
    (fun x : Index p→Adele K=>T.eval (g⁻¹*(grpOfCoords p x).val*h))∈SchwartzBruhat (Index p) K := by
  apply Submodule.subset_span
  exact ⟨T.rootTest p g h,funext (T.rootTest_eval p g h)⟩

open TruthMines.Core.NumberTheory.Automorphic.Global.Reduction in
/-- Godement--Jacquet's corrected unipotent lattice kernel has rapid decay
in the entire simple-root chamber, uniformly on compact bi-translation
families of genuine compact smooth adelic GL tests. Haar, dual-root
coordinates, radical period and the diagonal are their actual adelic
objects. -/
theorem RestrictedGLTest.corrected_unipotent_kernel_rapid
    {r m : ℕ} (T : RestrictedGLTest (r+1) K) (c : ℝ)
    {C : Set (AdelicGL (r+1) K×AdelicGL (r+1) K)} (hC : IsCompact C) :
    ∃ E≥0,∀ z∈C,∀ s : Fin (r+1)→ℝ,
      (∀ i j : Fin (r+1),i.val+1=j.val → c≤s i-s j) →
      ∀ k : Fin r,IsMaxGap s k →
      let b := maximalParabolicBlockFn (r+1) (k.val+1)
      let hb := (isProperParabolicBlockFn_maximal (by omega) (by omega)).1
      let G : (Pattern.full (r+1)).grp (Adele K)→ℂ :=
        fun v=>T.eval (z.1⁻¹*(siegelDiagonal s)⁻¹*v.val*siegelDiagonal s*z.2)
      ‖unipotentPeriod (Pattern.full (r+1)) G 1-radicalPeriodAverage b hb G 1‖
        ≤ chamberDelta s*E*(chamberBeta s^m)⁻¹ := by
  let p := Pattern.full (r+1)
  let F (z : AdelicGL (r+1) K×AdelicGL (r+1) K) : p.grp (Adele K)→ℂ :=
    fun v=>T.eval (z.1⁻¹*v.val*z.2)
  let S := (fun z=>vecFourier (PositiveRoot r) K (fun x=>F z (grpOfCoords p x))) '' C
  obtain ⟨B,hB,h⟩ := T.rootFourier_uniform p (r*m+3) hC
  have hS : ∀ f∈S,∀ x,(∏ α : PositiveRoot r,(x α).height^(r*m+3))*‖f x‖≤B := by
    rintro _ ⟨z,hz,rfl⟩ x
    exact h z hz x
  obtain ⟨E,hE,hh⟩ := correctedKernel_rapid_bound (r:=r) (m:=m) c B hB S hS
  refine ⟨E,hE,?_⟩
  intro z hz s hch k hk b hb G
  have hSF : (fun x=>F z (chamberConjugation s (grpOfCoords p x)))∈
      SchwartzBruhat (PositiveRoot r) K := by
    have he : (fun x=>F z (chamberConjugation s (grpOfCoords p x))) =
        fun x=>T.eval ((siegelDiagonal s*z.1)⁻¹*(grpOfCoords p x).val*(siegelDiagonal s*z.2)) := by
      funext x
      simp only [F,chamberConjugation_val,_root_.mul_inv_rev,mul_assoc]
    rw [he]
    exact T.rootSlice_schwartz p _ _
  have h' := hh (F z) (T.rootSlice_continuous p z.1 z.2) (T.rootSlice_compact p z.1 z.2)
    ⟨z,hz,rfl⟩ s hch hSF k hk
  have he : G=F z ∘ chamberConjugation s := by
    funext v
    simp only [G,F,Function.comp_apply,chamberConjugation_val,mul_assoc]
  rw [he]
  exact h'

end TruthMines.Core.NumberTheory.Automorphic.Global

end
end
