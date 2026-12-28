module
public import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelBundle
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction
public import TruthMines.Results.WeakSemiregularityObstruction.PPAVChernCharacter

/-!
# Simplicity of the actual central theta-kernel bundle

The degree-zero identification uses the original Dolbeault endomorphism complex.
The analytic comparison is made with the actual two-term theta presentation.
-/

@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open scoped Manifold ContDiff ComplexConjugate Topology Matrix

noncomputable section

section NativeDegreeZero
variable {g : ℕ} (L : Submodule ℤ (AbelianCover g)) [DiscreteTopology L]
attribute [local instance] torusChartedSpace torus_isRealManifold
variable (E : ComplexTorus L → Type)
  [TopologicalSpace (Bundle.TotalSpace (Fin 4 → ℂ) E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle (Fin 4 → ℂ) E] [VectorBundle ℂ (Fin 4 → ℂ) E]

private def ppavRawScalarEnd0 (c : ℂ) : RawEndForm L E 0 :=
  fun x => AlternatingMap.constOfIsEmpty ℝ (AbelianCover g) (Fin 0)
    (c • (LinearMap.id : E x →ₗ[ℂ] E x))

omit [DiscreteTopology L] in
private theorem ppavRawScalarEnd0_entry (c : ℂ) (x : ComplexTorus L) (a b : Fin 4)
    (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E x).baseSet) :
    entryAlt L E x a b (ppavRawScalarEnd0 L E c) y =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (AbelianCover g) (Fin 0)
        (if a=b then c else 0) := by
  ext v
  let e := trivializationAt (Fin 4 → ℂ) E x
  change (e.continuousLinearMapAt ℂ (QuotientAddGroup.mk y)
    ((c • (LinearMap.id : E (QuotientAddGroup.mk y) →ₗ[ℂ] E (QuotientAddGroup.mk y)))
      (e.symmL ℂ (QuotientAddGroup.mk y) (Pi.single b (1:ℂ))))) a = _
  rw [LinearMap.smul_apply,LinearMap.id_apply,map_smul,e.continuousLinearMapAt_symmL hy]
  by_cases h:a=b <;> simp [h]

omit [DiscreteTopology L] in
private theorem ppavRawScalarEnd0_pure (c:ℂ) :
    ppavRawScalarEnd0 L E c ∈ BundleEndPureForm L E 0 0 := by
  refine ⟨?_,?_⟩
  · intro x a b
    apply contDiffOn_const.congr
    intro y hy
    exact ppavRawScalarEnd0_entry L E c x a b y hy
  · intro x v θ
    change c • (LinearMap.id : E x →ₗ[ℂ] E x) =
      Complex.exp (θ • weight 0 0) • (c • LinearMap.id)
    simp [weight]

private def ppavScalarEnd0Pure (c:ℂ) : BundleEndPureForm L E 0 0 :=
  ⟨ppavRawScalarEnd0 L E c,ppavRawScalarEnd0_pure L E c⟩

omit [DiscreteTopology L] in
private theorem ppavScalarEnd0_closed (c:ℂ) :
    ppavScalarEnd0Pure L E c ∈ bundleEndDolbeaultClosed L E 0 0 := by
  change bundleEndDolbeaultD L E 0 0 (ppavScalarEnd0Pure L E c)=0
  funext x
  have hopen : IsOpen (QuotientAddGroup.mk ⁻¹' (trivializationAt (Fin 4 → ℂ) E x).baseSet :
      Set (AbelianCover g)) :=
    (trivializationAt (Fin 4 → ℂ) E x).open_baseSet.preimage QuotientAddGroup.continuous_mk
  have hmem : Quotient.out x ∈
      (QuotientAddGroup.mk ⁻¹' (trivializationAt (Fin 4 → ℂ) E x).baseSet :
          Set (AbelianCover g)) := by
    have hqx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x :=
      Quotient.out_eq x
    rw [Set.mem_preimage, hqx]
    exact mem_baseSet_trivializationAt (Fin 4 → ℂ) E x
  have hder (a b:Fin 4) :
      fderiv ℝ (entryAlt L E x a b (ppavRawScalarEnd0 L E c)) (Quotient.out x)=0 := by
    have he : entryAlt L E x a b (ppavRawScalarEnd0 L E c) =ᶠ[𝓝 (Quotient.out x)]
        fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (AbelianCover g) (Fin 0)
          (if a=b then c else 0) :=
      Filter.mem_of_superset (hopen.mem_nhds hmem) fun y hy =>
        ppavRawScalarEnd0_entry L E c x a b y hy
    rw [he.fderiv_eq]
    simp
  change ∑ a : Fin 4, ∑ b : Fin 4,
    (elemEndLM L E x a b).compAlternatingMap
      (ContinuousAlternatingMap.alternatizeUncurryFin
        (DerivativeTypes.minusPart (fderiv ℝ (entryAlt L E x a b (ppavRawScalarEnd0 L E c))
          (Quotient.out x)))).toAlternatingMap = 0
  have hz : ContinuousAlternatingMap.alternatizeUncurryFin
      (0 : AbelianCover g →L[ℝ] Alt 0 (AbelianCover g)) = 0 := by
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [hder, DerivativeTypes.minusPart, hz]

private def ppavScalarClosedEnd0 : ℂ →ₗ[ℂ] bundleEndDolbeaultClosed L E 0 0 where
  toFun c := ⟨ppavScalarEnd0Pure L E c,ppavScalarEnd0_closed L E c⟩
  map_add' c d := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    ext v z
    change (c+d) • z = c • z+d • z
    exact add_smul _ _ _
  map_smul' c d := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    ext v z
    change (c*d) • z=c • (d • z)
    exact mul_smul _ _ _

omit [DiscreteTopology L] in
private theorem ppavScalarClosedEnd0_injective :
    Function.Injective (ppavScalarClosedEnd0 L E) := by
  intro c d he
  let x : ComplexTorus L := QuotientAddGroup.mk (0:AbelianCover g)
  have hraw := congrArg (fun z : bundleEndDolbeaultClosed L E 0 0 => z.val.val) he
  have hentry := congrArg (fun z : RawEndForm L E 0 =>
    entryAlt L E x 0 0 z 0 Fin.elim0) hraw
  change entryAlt L E x 0 0 (ppavRawScalarEnd0 L E c) 0 Fin.elim0 =
    entryAlt L E x 0 0 (ppavRawScalarEnd0 L E d) 0 Fin.elim0 at hentry
  have hx : (QuotientAddGroup.mk (0:AbelianCover g) : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E x).baseSet := mem_baseSet_trivializationAt _ _ x
  rw [ppavRawScalarEnd0_entry L E c x 0 0 0 hx,
    ppavRawScalarEnd0_entry L E d x 0 0 0 hx] at hentry
  simpa using hentry

-- This reduction is used only after proving that *every* native closed endomorphism
-- on the actual witness is scalar.
omit [DiscreteTopology L] in
private theorem ppavFinrankExt0_of_scalar
    (h:∀ z:bundleEndDolbeaultClosed L E 0 0,∃ c:ℂ,z.val.val=ppavRawScalarEnd0 L E c) :
    Module.finrank ℂ (BundleDolbeaultExt L E 0)=1 := by
  have hs:Function.Surjective (ppavScalarClosedEnd0 L E) := by
    intro z
    obtain ⟨c,hc⟩:=h z
    refine ⟨c,Subtype.ext (Subtype.ext hc.symm)⟩
  let e := LinearEquiv.ofBijective (ppavScalarClosedEnd0 L E)
      ⟨ppavScalarClosedEnd0_injective L E,hs⟩
  let q := Submodule.quotEquivOfEqBot (p := bundleEndDolbeaultExact L E 0 0) rfl
  exact (q.trans e.symm).finrank_eq.trans (by simp)


omit [DiscreteTopology L] in
/-- Evaluating the elementary fiber endomorphism in the same chart recovers
its individual matrix entry. -/
private theorem ppavTrivEntry_elem (x : ComplexTorus L) (a b c d : Fin 4) (r : ℂ) :
    trivEntryLM L E x x a b (elemEndLM L E x c d r) =
      if a=c ∧ b=d then r else 0 := by
  let e := trivializationAt (Fin 4 → ℂ) E x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  change (e.continuousLinearMapAt ℂ x
    (r • e.symmL ℂ x ((Matrix.toLin' (singleMatrix4 c d 1))
      (e.continuousLinearMapAt ℂ x (e.symmL ℂ x (Pi.single b (1:ℂ))))))) a = _
  rw [map_smul, e.continuousLinearMapAt_symmL hx, e.continuousLinearMapAt_symmL hx]
  by_cases hb : b=d
  · subst d
    by_cases ha : a=c <;>
      simp [ha, Matrix.toLin'_apply, singleMatrix4]
  · simp [Matrix.toLin'_apply, singleMatrix4, hb]

omit [DiscreteTopology L] in
/-- The intrinsic closed zero-form condition forces every degree-zero
scalar alternating coefficient in the centered trivialization to have
zero antiholomorphic real derivative. -/
private theorem ppavClosedEnd0_minusPart (z : bundleEndDolbeaultClosed L E 0 0)
    (x : ComplexTorus L) (a b : Fin 4) :
    DerivativeTypes.minusPart (fderiv ℝ (entryAlt L E x a b z.val.val) (Quotient.out x)) = 0 := by
  have hz : bundleEndDolbeaultD L E 0 0 z.val = 0 := z.property
  ext w v
  let V : Fin 1 → AbelianCover g := fun _ => w
  have he := congrArg (fun η : RawEndForm L E 1 => trivEntryLM L E x x a b (η x V)) hz
  let F := fun c d : Fin 4 =>
    (elemEndLM L E x c d).compAlternatingMap
      (ContinuousAlternatingMap.alternatizeUncurryFin
        (DerivativeTypes.minusPart (fderiv ℝ (entryAlt L E x c d z.val.val)
             (Quotient.out x)))).toAlternatingMap
  have hsum (s : Finset (Fin 4))
      (G : Fin 4 → ((AbelianCover g) [⋀^Fin 1]→ₗ[ℝ] (E x →ₗ[ℂ] E x))) :
      (∑ c ∈ s,G c) V = ∑ c ∈ s,G c V := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert c s hc ih => simp [Finset.sum_insert hc,ih]
  change trivEntryLM L E x x a b ((∑ c : Fin 4, ∑ d : Fin 4,F c d) V) =
    trivEntryLM L E x x a b ((0 : (AbelianCover g) [⋀^Fin 1]→ₗ[ℝ] (E x →ₗ[ℂ] E x)) V) at he
  simp only [zero_apply,map_zero] at he
  simp only [hsum,map_sum,F,LinearMap.compAlternatingMap_apply,ppavTrivEntry_elem] at he
  have h : ∀ c : Fin 4,
      (∑ d : Fin 4, if a=c ∧ b=d then
        (ContinuousAlternatingMap.alternatizeUncurryFin
         (DerivativeTypes.minusPart (fderiv ℝ (entryAlt L E x c d z.val.val)
           (Quotient.out x)))) V else 0) =
        if a=c then (ContinuousAlternatingMap.alternatizeUncurryFin
         (DerivativeTypes.minusPart (fderiv ℝ (entryAlt L E x c b z.val.val)
           (Quotient.out x)))) V else 0 := by
    intro c
    by_cases hc : a=c
    · subst c
      simp 
    · simp [hc]
  change (∑ c : Fin 4, ∑ d : Fin 4, if a=c ∧ b=d then
    (ContinuousAlternatingMap.alternatizeUncurryFin
      (DerivativeTypes.minusPart (fderiv ℝ (entryAlt L E x c d z.val.val)
        (Quotient.out x)))) V else 0) = 0 at he
  simp only [h] at he
  rw [Finset.sum_eq_single a] at he
  · rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_one] at he
    simp only [Fin.val_zero, pow_zero, one_smul] at he
    have hv : Fin.removeNth 0 V = v := Subsingleton.elim _ _
    simpa [V, hv] using he
  · intro c _ hc; simp [Ne.symm hc]
  · simp

omit [DiscreteTopology L] in
/-- The centered native endomorphism coefficients are genuinely complex
differentiable at the chosen lift, not merely real differentiable. -/
private theorem ppavClosedEnd0_complexAt (z : bundleEndDolbeaultClosed L E 0 0)
    (x : ComplexTorus L) (a b : Fin 4) :
    DifferentiableAt ℂ (entryAlt L E x a b z.val.val) (Quotient.out x) := by
  let f := entryAlt L E x a b z.val.val
  let D := fderiv ℝ f (Quotient.out x)
  have h0 : DerivativeTypes.minusPart D = 0 := ppavClosedEnd0_minusPart L E z x a b
  have hD : DerivativeTypes.plusPart D = D := by
    have h := DerivativeTypes.sum_parts D
    simpa only [h0,add_zero] using h
  let DC : AbelianCover g →L[ℂ] Alt 0 (AbelianCover g) :=
    { toLinearMap :=
        { toFun := D
          map_add' := D.map_add
          map_smul' := fun c v => by
            change D (c • v)=c • D v
            simpa only [hD] using DerivativeTypes.plusPart_complex_smul D c v }
      cont := D.continuous }
  have he : DC.restrictScalars ℝ = D := rfl
  have hopen : IsOpen (QuotientAddGroup.mk ⁻¹' (trivializationAt (Fin 4 → ℂ) E x).baseSet :
      Set (AbelianCover g)) :=
    (trivializationAt (Fin 4 → ℂ) E x).open_baseSet.preimage QuotientAddGroup.continuous_mk
  have hqx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
  have hmem : Quotient.out x ∈
      (QuotientAddGroup.mk ⁻¹' (trivializationAt (Fin 4 → ℂ) E x).baseSet :
          Set (AbelianCover g)) := by
    rw [Set.mem_preimage,hqx]
    exact mem_baseSet_trivializationAt _ _ _
  have hf : DifferentiableAt ℝ f (Quotient.out x) :=
    ((z.val.property.1 x a b).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  exact (hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt he).differentiableAt


private def ppavAltZeroEval : Alt 0 (AbelianCover g) →L[ℂ] ℂ :=
  (show Alt 0 (AbelianCover g) →ₗ[ℂ] ℂ from
    { toFun := fun f => f Fin.elim0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 (fun f => by
      simpa using f.le_opNorm Fin.elim0)

private def ppavNativeEndMatrix (z : bundleEndDolbeaultClosed L E 0 0)
    (i : ComplexTorus L) (y : AbelianCover g) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b => entryAlt L E i a b z.val.val y Fin.elim0

omit [DiscreteTopology L] in
private theorem ppavNativeEndMatrix_at (z : bundleEndDolbeaultClosed L E 0 0)
    (i : ComplexTorus L) (y : AbelianCover g) :
    ppavNativeEndMatrix L E z i y =
      let q : ComplexTorus L := QuotientAddGroup.mk y
      let e := trivializationAt (Fin 4 → ℂ) E i
      LinearMap.toMatrix' (((e.continuousLinearMapAt ℂ q).toLinearMap.comp
        (z.val.val q Fin.elim0)).comp (e.symmL ℂ q).toLinearMap) := by
  ext a b
  rfl

omit [DiscreteTopology L] in
/-- The centered entries are holomorphic at every lift of their center. -/
private theorem ppavClosedEnd0_centerAt_lift (z : bundleEndDolbeaultClosed L E 0 0)
    (x : ComplexTorus L) (a b : Fin 4) (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L)=x) :
    DifferentiableAt ℂ (entryAlt L E x a b z.val.val) y := by
  let t := Quotient.out x-y
  have ht : t ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp ((Quotient.out_eq x).trans hy.symm)
  have hsum : y+t=Quotient.out x := by dsimp [t]; abel
  have hc := ppavClosedEnd0_complexAt L E z x a b
  rw [←hsum] at hc
  have he := hc.comp y (differentiableAt_id.add_const t)
  have hfun : (fun u=>entryAlt L E x a b z.val.val (u+t)) = entryAlt L E x a b z.val.val := by
    funext u
    have hq : (QuotientAddGroup.mk (u+t) : ComplexTorus L)=QuotientAddGroup.mk u := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change (u+t)-u ∈ L
      simpa only [add_sub_cancel_left] using ht
    let F := fun q : ComplexTorus L =>
      altOfLinear ((trivEntryLM L E x q a b).compAlternatingMap (z.val.val q))
    change F (QuotientAddGroup.mk (u+t)) = F (QuotientAddGroup.mk u)
    exact congrArg F hq
  simpa [Function.comp_def,hfun] using he

omit [DiscreteTopology L] in
private theorem ppavClosedEnd0_centerMatrixAt (z : bundleEndDolbeaultClosed L E 0 0)
    (x : ComplexTorus L) (a b : Fin 4) (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L)=x) :
    DifferentiableAt ℂ (fun u => ppavNativeEndMatrix L E z x u a b) y := by
  exact ((ppavAltZeroEval : Alt 0 (AbelianCover g) →L[ℂ] ℂ).differentiableAt.comp y
    (ppavClosedEnd0_centerAt_lift L E z x a b y hy))

private def ppavNativeTransitionMatrix (i j : ComplexTorus L) (y : AbelianCover g) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let q : ComplexTorus L := QuotientAddGroup.mk y
  let e := trivializationAt (Fin 4 → ℂ) E i
  let e' := trivializationAt (Fin 4 → ℂ) E j
  LinearMap.toMatrix' (e.coordChangeL ℂ e' q).toLinearMap

omit [DiscreteTopology L] [∀ (x : ComplexTorus L), Module ℝ (E x)]
  [∀ (x : ComplexTorus L), IsScalarTower ℝ ℂ (E x)] in
private theorem ppavNativeTransitionMatrix_at (i j : ComplexTorus L) (y : AbelianCover g)
    (hi : (QuotientAddGroup.mk y : ComplexTorus L) ∈ (trivializationAt (Fin 4→ℂ) E i).baseSet)
    (hj : (QuotientAddGroup.mk y : ComplexTorus L) ∈ (trivializationAt (Fin 4→ℂ) E j).baseSet) :
    ppavNativeTransitionMatrix L E i j y =
      let q : ComplexTorus L := QuotientAddGroup.mk y
      let e := trivializationAt (Fin 4 → ℂ) E i
      let e' := trivializationAt (Fin 4 → ℂ) E j
      LinearMap.toMatrix' ((e'.continuousLinearMapAt ℂ q).toLinearMap.comp (e.symmL ℂ q).toLinearMap) := by
  unfold ppavNativeTransitionMatrix
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  funext a
  change (trivializationAt (Fin 4→ℂ) E i).coordChangeL ℂ
    (trivializationAt (Fin 4→ℂ) E j) (QuotientAddGroup.mk y) v a =
    ((trivializationAt (Fin 4→ℂ) E j).continuousLinearMapAt ℂ (QuotientAddGroup.mk y)
      ((trivializationAt (Fin 4→ℂ) E i).symmL ℂ (QuotientAddGroup.mk y) v)) a
  rw [Trivialization.coordChangeL_apply _ _ ⟨hi,hj⟩,
    (trivializationAt (Fin 4→ℂ) E j).continuousLinearMapAt_apply_of_mem ℂ hj,
    (trivializationAt (Fin 4→ℂ) E i).symmL_apply hi]

omit [DiscreteTopology L] in
private theorem ppavNativeEndMatrix_change (z : bundleEndDolbeaultClosed L E 0 0)
    (i j : ComplexTorus L) (y : AbelianCover g)
    (hi : (QuotientAddGroup.mk y : ComplexTorus L) ∈ (trivializationAt (Fin 4→ℂ) E i).baseSet)
    (hj : (QuotientAddGroup.mk y : ComplexTorus L) ∈ (trivializationAt (Fin 4→ℂ) E j).baseSet) :
    ppavNativeEndMatrix L E z i y =
      ppavNativeTransitionMatrix L E j i y * ppavNativeEndMatrix L E z j y *
        ppavNativeTransitionMatrix L E i j y := by
  rw [ppavNativeEndMatrix_at, ppavNativeEndMatrix_at,
    ppavNativeTransitionMatrix_at L E j i y hj hi,
    ppavNativeTransitionMatrix_at L E i j y hi hj]
  dsimp
  simp only [← LinearMap.toMatrix'_comp]
  congr 1
  ext v a
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    (trivializationAt (Fin 4→ℂ) E j).symmL_continuousLinearMapAt hj]

omit [DiscreteTopology L] in
/-- Centered closedness plus actual holomorphic change of frame proves
holomorphicity in each fixed chart over its open domain. -/
private theorem ppavClosedEnd0_matrixAt
    (hT : ∀ i j : ComplexTorus L,∀ y : AbelianCover g,
      (QuotientAddGroup.mk y : ComplexTorus L) ∈ (trivializationAt (Fin 4→ℂ) E i).baseSet →
      (QuotientAddGroup.mk y : ComplexTorus L) ∈ (trivializationAt (Fin 4→ℂ) E j).baseSet →
      DifferentiableAt ℂ (fun u => ppavNativeTransitionMatrix L E i j u) y)
    (z : bundleEndDolbeaultClosed L E 0 0) (i : ComplexTorus L) (y : AbelianCover g)
    (hi : (QuotientAddGroup.mk y : ComplexTorus L) ∈ (trivializationAt (Fin 4→ℂ) E i).baseSet) :
    DifferentiableAt ℂ (fun u => ppavNativeEndMatrix L E z i u) y := by
  let j : ComplexTorus L := QuotientAddGroup.mk y
  have hj : (QuotientAddGroup.mk y : ComplexTorus L) ∈ (trivializationAt (Fin 4→ℂ) E j).baseSet :=
    mem_baseSet_trivializationAt _ _ _
  have hJ : DifferentiableAt ℂ (fun u => ppavNativeEndMatrix L E z j u) y := by
    apply differentiableAt_pi.mpr
    intro a
    apply differentiableAt_pi.mpr
    intro b
    exact ppavClosedEnd0_centerMatrixAt L E z j a b y rfl
  have h₁ := hT j i y hj hi
  have h₂ := hT i j y hi hj
  have h : DifferentiableAt ℂ (fun u => ppavNativeTransitionMatrix L E j i u *
      ppavNativeEndMatrix L E z j u * ppavNativeTransitionMatrix L E i j u) y := by
    apply differentiableAt_pi.mpr
    intro a
    apply differentiableAt_pi.mpr
    intro b
    simp only [Matrix.mul_apply]
    apply DifferentiableAt.fun_sum
    intro c _
    apply DifferentiableAt.mul
    · apply DifferentiableAt.fun_sum
      intro d _
      exact ((differentiableAt_pi.mp (differentiableAt_pi.mp h₁ a) d)).mul
        (differentiableAt_pi.mp (differentiableAt_pi.mp hJ d) c)
    · exact differentiableAt_pi.mp (differentiableAt_pi.mp h₂ c) b
  apply h.congr_of_eventuallyEq
  have hO := ((trivializationAt (Fin 4→ℂ) E i).open_baseSet.inter
    (trivializationAt (Fin 4→ℂ) E j).open_baseSet).preimage
      (QuotientAddGroup.continuous_mk (N:=L.toAddSubgroup))
  filter_upwards [hO.mem_nhds ⟨hi,hj⟩] with u hu
  exact ppavNativeEndMatrix_change L E z i j u hu.1 hu.2


end NativeDegreeZero

section ActualWitnessEndMatrix

variable {g : ℕ} (hg : 3 ≤ g)
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E₀" => ppavWitnessBundle g hg

private theorem ppavNativeTransition_holomorphic (i j : X) (y : AbelianCover g)
    (hi : (QuotientAddGroup.mk y : X) ∈ (trivializationAt (Fin 4→ℂ) E₀ i).baseSet)
    (hj : (QuotientAddGroup.mk y : X) ∈ (trivializationAt (Fin 4→ℂ) E₀ j).baseSet) :
    DifferentiableAt ℂ (fun u => ppavNativeTransitionMatrix L₀ E₀ i j u) y := by
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover g) X := torusChartedSpace L₀
  let _ : IsManifold 𝓘(ℂ,AbelianCover g) ∞ X :=
    have : IsManifold 𝓘(ℂ,AbelianCover g) (⊤ : ℕ∞ω) X := torus_isManifold L₀
    IsManifold.of_le le_top
  let _ : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E₀ 𝓘(ℂ,AbelianCover g) :=
    ppavWitnessBundle_isHolomorphic g hg
  let Q : AbelianCover g → X := QuotientAddGroup.mk
  have hQ : ContMDiff 𝓘(ℂ,AbelianCover g) 𝓘(ℂ,AbelianCover g) ∞ Q :=
    (torus_projection_analytic L₀).of_le le_top
  have hT := contMDiffAt_coordChangeL (IB := 𝓘(ℂ,AbelianCover g)) (n := ∞) hi hj
  have hd := (contMDiffAt_iff_contDiffAt.mp (hT.comp y hQ.contMDiffAt)).differentiableAt (by simp)
  apply differentiableAt_pi.mpr
  intro a
  apply differentiableAt_pi.mpr
  intro b
  have he := hd.clm_apply (differentiableAt_const (c := Pi.single b (1:ℂ)))
  exact differentiableAt_pi.mp he a

private theorem ppavWitnessEnd_holomorphic (z : bundleEndDolbeaultClosed L₀ E₀ 0 0)
    (i : X) (y : AbelianCover g)
    (hi : (QuotientAddGroup.mk y : X) ∈ (trivializationAt (Fin 4→ℂ) E₀ i).baseSet) :
    DifferentiableAt ℂ (fun u => ppavNativeEndMatrix L₀ E₀ z i u) y :=
  ppavClosedEnd0_matrixAt L₀ E₀ (ppavNativeTransition_holomorphic hg) z i y hi

end ActualWitnessEndMatrix

section CentralKernelEndomorphism

local notation "PV" => AbelianCover 3
local notation "X₃" => D5X 3
local notation "L₃" => d5CentralLatticeSubmodule
local notation "E₃" => ppavWitnessBundle 3 (le_refl 3)
local notation "Q" => d5CoverQuotient
local notation "Z₀" => bundleEndDolbeaultClosed L₃ E₃ 0 0
local notation "Lattice" => d5CentralLattice

private def ppavLocalNativeFrame (i : X₃) (x : X₃) : (Fin 4→ℂ) →ₗ[ℂ] E₃ x :=
  ((trivializationAt (Fin 4→ℂ) E₃ i).symmL ℂ x).toLinearMap

private theorem ppavLocalNativeFrame_bijective (i x : X₃)
    (hi : x ∈ ppavBaseSet (le_refl 3) i) : Function.Bijective (ppavLocalNativeFrame i x) := by
  let e := trivializationAt (Fin 4→ℂ) E₃ i
  have h : x ∈ e.baseSet := hi
  have he : Function.LeftInverse (e.continuousLinearMapAt ℂ x) (ppavLocalNativeFrame i x) :=
    fun v => e.continuousLinearMapAt_symmL h v
  have he' : Function.RightInverse (e.continuousLinearMapAt ℂ x) (ppavLocalNativeFrame i x) :=
    fun v => e.symmL_continuousLinearMapAt h v
  exact ⟨he.injective,he'.surjective⟩

private theorem ppavLocalNativeFrameMat (i : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) :
    d5FrameMatAt i (Q w) (ppavLocalNativeFrame i (Q w)) = 1 := by
  unfold d5FrameMatAt
  have h : ((trivializationAt (Fin 4→ℂ) E₃ i).continuousLinearMapAt ℂ (Q w)).toLinearMap.comp
      (ppavLocalNativeFrame i (Q w)) = LinearMap.id := by
    apply LinearMap.ext
    exact (trivializationAt (Fin 4→ℂ) E₃ i).continuousLinearMapAt_symmL hi
  rw [h,LinearMap.toMatrix'_id]

private def ppavKernelChartB (i : X₃) (w : PV) : Matrix (Fin 10) (Fin 4) ℂ :=
  d5CoverFrame (ppavLocalNativeFrame i) w

private def ppavKernelChartA (i : X₃) (w : PV) : Matrix (Fin 4) (Fin 10) ℂ :=
  d5CoverFrameLift i (ppavLocalNativeFrame i) w

private theorem ppavKernelChart_AB (i : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) :
    ppavKernelChartA i w * ppavKernelChartB i w = 1 :=
  d5CoverFrameLift_right i (ppavLocalNativeFrame i) w hi (ppavLocalNativeFrame_bijective i _ hi)

private theorem ppavKernelChart_B_formula (i : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) :
    ppavKernelChartB i w =
      ppavJTilde10 (d5CoverDisp i w) (ppavChartLift (le_refl 3) i (Q w)) *
        ppavLocalFrame (ppavChartCenter (le_refl 3) i) (ppavChartLift (le_refl 3) i (Q w)) := by
  unfold ppavKernelChartB
  rw [d5CoverFrame_local i _ w hi]
  unfold d5CoverFrameAt
  rw [ppavLocalNativeFrameMat i w hi,Matrix.mul_one]

private theorem ppavKernelChart_A_formula (i : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) :
    ppavKernelChartA i w =
      ppavBotProj (ppavChartCenter (le_refl 3) i) * ppavJTilde10 (-d5CoverDisp i w) w := by
  unfold ppavKernelChartA d5CoverFrameLift d5FrameMatInverse
  rw [ppavLocalNativeFrameMat i w hi]
  simp

private theorem ppavKernelChart_B_transition (i j : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) (hj : Q w ∈ ppavBaseSet (le_refl 3) j) :
    ppavKernelChartB i w * ppavNativeTransitionMatrix L₃ E₃ j i w = ppavKernelChartB j w := by
  rw [ppavKernelChart_B_formula i w hi]
  unfold ppavKernelChartB
  rw [d5CoverFrame_local i _ w hi]
  unfold d5CoverFrameAt d5FrameMatAt
  rw [ppavNativeTransitionMatrix_at L₃ E₃ j i w hj hi]
  dsimp only [ppavLocalNativeFrame]
  simp only [Matrix.mul_assoc]

private theorem ppavKernelChart_B_ker (i : X₃) (w : PV) :
    ppavG0 (ppavZCoord w) * ppavKernelChartB i w = 0 :=
  d5CoverFrame_kernel (ppavLocalNativeFrame i) w

/-- The Cramer frame maps onto the actual kernel of G, so its left inverse
recovers every column of the genuine smooth projector, not just its own
chosen spanning vectors. -/
private theorem ppavKernelChart_BAP (i : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) :
    ppavKernelChartB i w * ppavKernelChartA i w * ppavKerProj w = ppavKerProj w := by
  let B := ppavKernelChartB i w
  let A := ppavKernelChartA i w
  let P := ppavKerProj w
  have hAB : A*B=1 := ppavKernelChart_AB i w hi
  have hF : Function.Bijective (ppavLocalNativeFrame i (Q (d5ZCoordInv (ppavZCoord w)))) := by
    rw [d5ZCoord_left_inv]
    exact ppavLocalNativeFrame_bijective i _ hi
  have hr := d5CoverZFrame_range (ppavLocalNativeFrame i) (ppavZCoord w) hF
  unfold d5CoverZFrame at hr
  rw [d5ZCoord_left_inv] at hr
  change LinearMap.range (Matrix.toLin' B) = LinearMap.ker (Matrix.toLin' (ppavG0 (ppavZCoord w))) at hr
  ext a b
  let v : Fin 10→ℂ := fun k=>P k b
  have hv : v ∈ LinearMap.ker (Matrix.toLin' (ppavG0 (ppavZCoord w))) := by
    change ppavG0 (ppavZCoord w) *ᵥ v = 0
    funext k
    exact congrArg (fun M : Matrix (Fin 6) (Fin 10) ℂ=>M k b) (ppavG0_mul_kerProj w)
  rw [←hr] at hv
  obtain ⟨u,hu⟩:=hv
  have hb : B *ᵥ u=v := hu
  change (B*A*P) a b = P a b
  calc
    _ = ((B*A) *ᵥ v) a := rfl
    _ = (B *ᵥ (A *ᵥ v)) a := by rw [Matrix.mulVec_mulVec]
    _ = (B *ᵥ (A *ᵥ (B *ᵥ u))) a := by rw [hb]
    _ = (B *ᵥ u) a := by
      have hU : A *ᵥ (B *ᵥ u)=u := by rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
      rw [hU]
    _ = _ := congrFun hb a

private theorem ppavKernelChart_A_transition (i j : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) (hj : Q w ∈ ppavBaseSet (le_refl 3) j) :
    ppavNativeTransitionMatrix L₃ E₃ i j w * ppavKernelChartA i w * ppavKerProj w =
      ppavKernelChartA j w * ppavKerProj w := by
  calc
    _ = (ppavKernelChartA j w * ppavKernelChartB j w) *
        (ppavNativeTransitionMatrix L₃ E₃ i j w * ppavKernelChartA i w * ppavKerProj w) := by
      rw [ppavKernelChart_AB j w hj, Matrix.one_mul]
    _ = ppavKernelChartA j w *
        ((ppavKernelChartB j w * ppavNativeTransitionMatrix L₃ E₃ i j w) *
          ppavKernelChartA i w * ppavKerProj w) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [ppavKernelChart_B_transition j i w hj hi,ppavKernelChart_BAP i w hi]

/-- The actual endomorphism of the holomorphic kernel, extended to the
ambient ten-dimensional bundle by the genuine smooth kernel projector. -/
private def ppavCentralEndAt (z : Z₀) (i : X₃) (w : PV) : Matrix (Fin 10) (Fin 10) ℂ :=
  ppavKernelChartB i w * ppavNativeEndMatrix L₃ E₃ z i w *
    ppavKernelChartA i w * ppavKerProj w

private theorem ppavCentralEndAt_change (z : Z₀) (i j : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) (hj : Q w ∈ ppavBaseSet (le_refl 3) j) :
    ppavCentralEndAt z i w=ppavCentralEndAt z j w := by
  unfold ppavCentralEndAt
  rw [ppavNativeEndMatrix_change L₃ E₃ z i j w hi hj]
  calc
    _ = (ppavKernelChartB i w * ppavNativeTransitionMatrix L₃ E₃ j i w) *
        ppavNativeEndMatrix L₃ E₃ z j w *
        (ppavNativeTransitionMatrix L₃ E₃ i j w * ppavKernelChartA i w * ppavKerProj w) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [ppavKernelChart_B_transition i j w hi hj,ppavKernelChart_A_transition i j w hi hj]
                simp only [Matrix.mul_assoc]

private def ppavCentralEnd (z : Z₀) (w : PV) : Matrix (Fin 10) (Fin 10) ℂ :=
  ppavCentralEndAt z (Q w) w

private theorem ppavCentralEnd_local (z : Z₀) (i : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) :
    ppavCentralEnd z w=ppavCentralEndAt z i w :=
  ppavCentralEndAt_change z _ _ _ (self_mem_ppavBaseSet _ _) hi

private theorem ppavCentralEnd_kernel (z : Z₀) (w : PV) :
    ppavG0 (ppavZCoord w) * ppavCentralEnd z w=0 := by
  unfold ppavCentralEnd ppavCentralEndAt
  simp only [←Matrix.mul_assoc,ppavKernelChart_B_ker,Matrix.zero_mul]

private theorem ppavCentralEnd_deck (z : Z₀) (w : PV) (l : Lattice) :
    ppavCentralEnd z (w+l.val)*ppavJTilde10 l w = ppavJTilde10 l w*ppavCentralEnd z w := by
  let i := Q w
  have hi : Q w ∈ ppavBaseSet (le_refl 3) i := self_mem_ppavBaseSet _ _
  rw [ppavCentralEnd_local z i _ (by rwa [d5CoverQuotient_shift]),ppavCentralEnd_local z i w hi]
  unfold ppavCentralEndAt
  have hM : ppavNativeEndMatrix L₃ E₃ z i (w+l.val) = ppavNativeEndMatrix L₃ E₃ z i w := by
    rw [ppavNativeEndMatrix_at,ppavNativeEndMatrix_at]
    let e := trivializationAt (Fin 4→ℂ) E₃ i
    let F := fun q : X₃=>LinearMap.toMatrix' (((e.continuousLinearMapAt ℂ q).toLinearMap.comp
      (z.val.val q Fin.elim0)).comp (e.symmL ℂ q).toLinearMap)
    change F (Q (w+l.val)) = F (Q w)
    exact congrArg F (d5CoverQuotient_shift w l)
  have hB : ppavKernelChartB i (w+l.val)=ppavJTilde10 l w*ppavKernelChartB i w :=
    d5CoverFrame_deck (ppavLocalNativeFrame i) w l
  have hA : ppavKernelChartA i (w+l.val)=ppavKernelChartA i w*ppavJTilde10 (-l) (w+l.val) :=
    d5CoverFrameLift_deck i (ppavLocalNativeFrame i) w hi l
  have hJ : ppavJTilde10 (-l) (w+l.val)*ppavJTilde10 l w=1 := by
    have he:=ppavJTilde10_add l (-l) w
    rw [add_neg_cancel,ppavJTilde10_zero] at he
    exact he
  rw [hM,hB,hA]
  simp only [Matrix.mul_assoc]
  rw [ppavKerProj_intertwine l w,←Matrix.mul_assoc (ppavJTilde10 (-l) (w+l.val)),hJ,Matrix.one_mul]


private theorem ppavKernelChart_B_holo (i : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) (a : Fin 10) (b : Fin 4) :
    ContDiffAt ℂ ∞ (fun u=>ppavKernelChartB i u a b) w := by
  let J := fun u:PV => ppavJTilde10 (d5CoverDisp i w) (ppavChartLift (le_refl 3) i (Q u))
  let B := fun u:PV => ppavLocalFrame (ppavChartCenter (le_refl 3) i) (ppavChartLift (le_refl 3) i (Q u))
  have hL := d5CoverChartLift_holo i w hi
  have hJ (a c:Fin 10) : ContDiffAt ℂ ∞ (fun u=>J u a c) w :=
    (contDiff_ppavJTilde10_entry (d5CoverDisp i w) a c).contDiffAt.comp w hL
  have hdet : (ppavAugMatrix (ppavChartCenter (le_refl 3) i)
      (ppavChartLift (le_refl 3) i (Q w))).det≠0 := hi.2
  have hB (c:Fin 10) (b:Fin 4) : ContDiffAt ℂ ∞ (fun u=>B u c b) w := by
    have ht : ContDiffAt ℂ ∞ (fun t:PV=>ppavLocalFrame (ppavChartCenter (le_refl 3) i) t c b)
        (ppavChartLift (le_refl 3) i (Q w)) := contDiffAt_ppavLocalFrame_entry hdet c b
    exact ht.comp w hL
  have he : ContDiffAt ℂ ∞ (fun u=>(J u*B u) a b) w := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun c _ => (hJ a c).mul (hB c b)
  apply he.congr_of_eventuallyEq
  have hO := ((isOpen_ppavBaseSet (le_refl 3) i).preimage
    (show Continuous Q from QuotientAddGroup.continuous_mk)).mem_nhds hi
  filter_upwards [hO,d5CoverDisp_locallyConstant i w hi] with u hu hd
  rw [ppavKernelChart_B_formula i u hu,hd]

private theorem ppavKernelChart_A_holo (i : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) (a : Fin 4) (b : Fin 10) :
    ContDiffAt ℂ ∞ (fun u=>ppavKernelChartA i u a b) w := by
  let J := fun u:PV => ppavJTilde10 (-d5CoverDisp i w) u
  let P := ppavBotProj (ppavChartCenter (le_refl 3) i)
  have he : ContDiffAt ℂ ∞ (fun u=>(P*J u) a b) w := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun c _ =>
      contDiffAt_const.mul (contDiff_ppavJTilde10_entry (-d5CoverDisp i w) c b).contDiffAt
  apply he.congr_of_eventuallyEq
  have hO := ((isOpen_ppavBaseSet (le_refl 3) i).preimage
    (show Continuous Q from QuotientAddGroup.continuous_mk)).mem_nhds hi
  filter_upwards [hO,d5CoverDisp_locallyConstant i w hi] with u hu hd
  rw [ppavKernelChart_A_formula i u hu,hd]

private theorem ppavNativeCentralMatrix_smooth (z : Z₀) (i : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) (a b : Fin 4) :
    ContDiffAt ℝ ∞ (fun u=>ppavNativeEndMatrix L₃ E₃ z i u a b) w := by
  have hopen := (trivializationAt (Fin 4→ℂ) E₃ i).open_baseSet.preimage
    (show Continuous Q from QuotientAddGroup.continuous_mk)
  have h := (z.val.property.1 i a b).contDiffAt (hopen.mem_nhds hi)
  exact ((ppavAltZeroEval (g:=3)).contDiff.restrict_scalars ℝ).contDiffAt.comp w h

private theorem ppavMatrix_mul_realSmoothAt
    {m n p : ℕ} {A : PV→Matrix (Fin m) (Fin n) ℂ} {B : PV→Matrix (Fin n) (Fin p) ℂ}
    {w : PV} (hA : ∀ a b,ContDiffAt ℝ ∞ (fun u=>A u a b) w)
    (hB : ∀ a b,ContDiffAt ℝ ∞ (fun u=>B u a b) w) (a:Fin m) (b:Fin p) :
    ContDiffAt ℝ ∞ (fun u=>(A u*B u) a b) w := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun c _ => (hA a c).mul (hB c b)

private theorem ppavCentralEnd_smooth (z : Z₀) (a b : Fin 10) :
    ContDiff ℝ ∞ (fun u=>ppavCentralEnd z u a b) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  let i := Q w
  have hi : Q w ∈ ppavBaseSet (le_refl 3) i := self_mem_ppavBaseSet _ _
  have hB (a:Fin 10) (b:Fin 4) : ContDiffAt ℝ ∞ (fun u=>ppavKernelChartB i u a b) w :=
    (ppavKernelChart_B_holo i w hi a b).restrict_scalars ℝ
  have hA (a:Fin 4) (b:Fin 10) : ContDiffAt ℝ ∞ (fun u=>ppavKernelChartA i u a b) w :=
    (ppavKernelChart_A_holo i w hi a b).restrict_scalars ℝ
  have hEnd : ContDiffAt ℝ ∞ (fun u=>ppavCentralEndAt z i u a b) w :=
    ppavMatrix_mul_realSmoothAt
      (ppavMatrix_mul_realSmoothAt (ppavMatrix_mul_realSmoothAt hB
        (ppavNativeCentralMatrix_smooth z i w hi)) hA)
      (fun a b=>(contDiff_ppavKerProj_entry a b).contDiffAt) a b
  apply hEnd.congr_of_eventuallyEq
  have hO := ((isOpen_ppavBaseSet (le_refl 3) i).preimage
    (show Continuous Q from QuotientAddGroup.continuous_mk)).mem_nhds hi
  filter_upwards [hO] with u hu
  rw [ppavCentralEnd_local z i u hu]

private theorem ppavCentralEnd_chart_action (z : Z₀) (i : X₃) (w : PV)
    (hi : Q w ∈ ppavBaseSet (le_refl 3) i) :
    ppavCentralEnd z w*ppavKernelChartB i w =
      ppavKernelChartB i w*ppavNativeEndMatrix L₃ E₃ z i w := by
  rw [ppavCentralEnd_local z i w hi]
  unfold ppavCentralEndAt
  have hPB := ppavKerProj_mul_of_ker (ppavKernelChart_B_ker i w)
  simp only [Matrix.mul_assoc,hPB,ppavKernelChart_AB i w hi,Matrix.mul_one]

private theorem ppavCentralEnd_scalar (z : Z₀) (c : ℂ)
    (hc : ∀ w,ppavCentralEnd z w=c • ppavKerProj w) :
    z.val.val=ppavRawScalarEnd0 L₃ E₃ c := by
  funext x
  let w := Quotient.out x
  have hq : Q w=x := Quotient.out_eq x
  have hi : Q w ∈ ppavBaseSet (le_refl 3) x := by rw [hq];exact self_mem_ppavBaseSet _ _
  have hM := ppavCentralEnd_chart_action z x w hi
  rw [hc,Matrix.smul_mul,ppavKerProj_mul_of_ker (ppavKernelChart_B_ker x w)] at hM
  have h := congrArg (fun M:Matrix (Fin 10) (Fin 4) ℂ=>ppavKernelChartA x w*M) hM
  rw [Matrix.mul_smul,ppavKernelChart_AB x w hi, ←Matrix.mul_assoc,
    ppavKernelChart_AB x w hi,Matrix.one_mul] at h
  have hN := h.symm
  rw [ppavNativeEndMatrix_at] at hN
  let e := trivializationAt (Fin 4→ℂ) E₃ x
  let F : X₃→Matrix (Fin 4) (Fin 4) ℂ := fun q=>
    LinearMap.toMatrix' (((e.continuousLinearMapAt ℂ q).toLinearMap.comp
      (z.val.val q Fin.elim0)).comp (e.symmL ℂ q).toLinearMap)
  change F (Q w)=c • 1 at hN
  rw [hq] at hN
  have hLin := congrArg Matrix.toLin' hN
  unfold F at hLin
  rw [Matrix.toLin'_toMatrix'] at hLin
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  ext v u
  have hv : v=Fin.elim0 := by funext k; exact Fin.elim0 k
  rw [hv]
  change z.val.val x Fin.elim0 u=c • u
  have heq := congrArg (fun f : (Fin 4→ℂ)→ₗ[ℂ](Fin 4→ℂ)=> e.symmL ℂ x
    (f (e.continuousLinearMapAt ℂ x u))) hLin
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    Matrix.toLin'_one,LinearMap.smul_apply,LinearMap.id_apply,map_smul,e.symmL_continuousLinearMapAt he] at heq
  exact heq


end CentralKernelEndomorphism





section CentralTwoTermTransfer

variable {C V : Type*} [AddCommGroup C] [Module ℂ C]
  [AddCommGroup V] [Module ℂ V]

/-- Algebraic part of the actual two-column Dolbeault contraction. In the
theta kernel presentation d is the horizontal map (including the Dolbeault
sign), δ is the vertical differential, i is the kernel inclusion and h is
the signed right inverse. The identities of these maps are established on
the actual smooth forms below. -/
private def ppavCorrectedProjection (p : C →ₗ[ℂ] V) (δ h : C →ₗ[ℂ] C) : C →ₗ[ℂ] V :=
  p - p.comp (δ.comp h)

private theorem ppavCorrectedProjection_id (i : V →ₗ[ℂ] C) (p : C →ₗ[ℂ] V)
    (δ h : C →ₗ[ℂ] C) (hpi : ∀ x,p (i x) = x) (hi : ∀ x,h (i x) = 0) :
    ∀ x, ppavCorrectedProjection p δ h (i x) = x := by
  intro x
  simp [ppavCorrectedProjection, hi, hpi]

private theorem ppavCorrectedProjection_contraction
    (i : V →ₗ[ℂ] C) (p : C →ₗ[ℂ] V) (d δ h : C →ₗ[ℂ] C)
    (hhor : ∀ x, d (h x) + h (d x) = x - i (p x))
    (hph : ∀ x,p (h x) = 0) (hh : ∀ x,h (h x) = 0)
    (hanti : ∀ x,d (δ x) + δ (d x) = 0)
    (hδh : ∀ x,h (δ (h x)) = 0)
    (hpres : ∀ x,d (h (δ x)) = δ (d (h x))) :
    ∀ x, (d+δ) (h x) + h ((d+δ) x) =
      x - i (ppavCorrectedProjection p δ h x) := by
  intro x
  let u := δ (h x) + h (δ x)
  have hd (y : C) : d (δ y) = -δ (d y) := eq_neg_of_add_eq_zero_left (hanti y)
  have hu : d u = 0 := by
    dsimp [u]
    rw [map_add, hd, hpres, neg_add_cancel]
  have hv : h u = 0 := by simp [u, hδh, hh]
  have hip : i (p u) = u := by
    have he := hhor u
    simp [hu, hv] at he
    exact (sub_eq_zero.mp he.symm).symm
  have hpu : p u = p (δ (h x)) := by simp [u,hph]
  rw [hpu] at hip
  simp only [LinearMap.add_apply, map_add, ppavCorrectedProjection, LinearMap.sub_apply,
    LinearMap.comp_apply, map_sub]
  rw [hip]
  calc
    _ = (d (h x) + h (d x)) + u := by dsimp [u]; abel
    _ = _ := by rw [hhor]; abel

private theorem ppavProjection_chain
    (i : V →ₗ[ℂ] C) (p : C →ₗ[ℂ] V) (D h : C →ₗ[ℂ] C) (d : V →ₗ[ℂ] V)
    (hpi : ∀ x,p (i x) = x) (hi : ∀ x,D (i x) = i (d x))
    (hD : ∀ x,D (D x)=0) (hcontract : ∀ x,D (h x)+h (D x)=x-i (p x)) :
    ∀ x,p (D x)=d (p x) := by
  intro x
  have he₁ := hcontract (D x)
  rw [hD,map_zero,add_zero] at he₁
  have he₂ := congrArg D (hcontract x)
  rw [map_add,hD,zero_add,map_sub,hi] at he₂
  have he : i (p (D x))=i (d (p x)) := by
    rw [he₁] at he₂
    have ht := congrArg (fun y => D x - y) he₂
    simpa using ht
  have h := congrArg p he
  simpa [hpi] using h

/-- If both original endomorphisms commute up to their graded signs with D,
the transferred product differs from the product of the transfers by an
actual graded commutator on the kernel complex. -/
private theorem ppavTransfer_mul_boundary
    (i : V →ₗ[ℂ] C) (p : C →ₗ[ℂ] V) (D h F G : C →ₗ[ℂ] C) (d : V →ₗ[ℂ] V)
    (ε η : ℂ) (hε : ε*ε=1)
    (hp : ∀ x,p (D x)=d (p x)) (hi : ∀ x,D (i x)=i (d x))
    (hcontract : ∀ x,D (h x)+h (D x)=x-i (p x))
    (hF : ∀ x,D (F x)=ε • F (D x))
    (hG : ∀ x,D (G x)=η • G (D x)) :
    ∀ x,p (F (G (i x))) - p (F (i (p (G (i x))))) =
      ε • (d (p (F (h (G (i x))))) + (ε*η) • p (F (h (G (i (d x)))))) := by
  intro x
  have hF' (y : C) : p (F (D y)) = ε • d (p (F y)) := by
    rw [←hp, hF, map_smul, smul_smul, hε, one_smul]
  have he := congrArg (fun y => p (F y)) (hcontract (G (i x)))
  simp only [map_add,map_sub] at he
  rw [hF',hG,hi,map_smul,map_smul,map_smul] at he
  rw [←he, smul_add, smul_smul, ←mul_assoc,hε,one_mul]

end CentralTwoTermTransfer


section NegativeAxisOscillator

open MeasureTheory

/-- The exact obstruction functional for a negative-degree unwrapped Fourier
coefficient. Its weight is the dual positive-degree Gaussian, with the
actual complex shift retained. -/
private def ppavNegativeMoment (a : ℝ) (b : ℂ) (f : SchwartzMap ℝ ℂ) : ℂ :=
  ∫ y : ℝ, d5ComplexGaussian a (-b) y * f y

private theorem ppavNegativeWeight_integrable {a : ℝ} (ha : 0 < a) (b : ℂ)
    (f : SchwartzMap ℝ ℂ) :
    Integrable (fun y : ℝ => d5ComplexGaussian a (-b) y * f y) := by
  obtain ⟨C, hC, h⟩ := d5Schwartz_weighted f 0
  have hG := (d5ComplexGaussianSchwartz ha (-b)).integrable (μ := volume)
  change Integrable (d5ComplexGaussian a (-b)) at hG
  exact hG.mul_bdd f.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by simpa using h y)

/-- Choose the primitive by the lower Gaussian tail, not the initial condition
at the origin. The vanishing moment then identifies it with the upper tail. -/
private def ppavNegativePrimitive (a : ℝ) (b : ℂ) (f : SchwartzMap ℝ ℂ) (x : ℝ) : ℂ :=
  d5ComplexGaussian (-a) b x * ∫ y in Iic x, d5ComplexGaussian a (-b) y * f y

private theorem ppavNegativePrimitive_decomp {a : ℝ} (ha : 0 < a) (b : ℂ)
    (f : SchwartzMap ℝ ℂ) :
    ppavNegativePrimitive a b f = fun x =>
      d5ComplexOscillatorPrimitive (-a) b f x +
        d5ComplexGaussian (-a) b x *
          ∫ y in Iic (0 : ℝ), d5ComplexGaussian a (-b) y * f y := by
  funext x
  have h := ppavNegativeWeight_integrable ha b f
  have hh := intervalIntegral.integral_Iic_sub_Iic
    (a := (0:ℝ)) (b := x) h.integrableOn h.integrableOn
  have he : d5ComplexOscillatorPrimitive (-a) b f x =
      d5ComplexGaussian (-a) b x *
        ∫ y in (0:ℝ)..x, d5ComplexGaussian a (-b) y * f y := by
    unfold d5ComplexOscillatorPrimitive d5ComplexGaussian
    congr 1
    apply intervalIntegral.integral_congr
    intro y hy
    push_cast
    ring
  rw [ppavNegativePrimitive, he, ← hh]
  ring

private theorem ppavNegativePrimitive_smooth {a : ℝ} (ha : 0 < a) (b : ℂ)
    (f : SchwartzMap ℝ ℂ) : ContDiff ℝ ∞ (ppavNegativePrimitive a b f) := by
  rw [ppavNegativePrimitive_decomp ha]
  exact (d5ComplexOscillator_smooth (-a) b f (f.smooth ⊤)).add
    ((d5ComplexGaussian_smooth (-a) b).mul contDiff_const)

private theorem ppavNegativePrimitive_derivative {a : ℝ} (ha : 0 < a) (b : ℂ)
    (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    HasDerivAt (ppavNegativePrimitive a b f)
      (f x - (2*((-a:ℝ):ℂ)*(x:ℂ)+b)*ppavNegativePrimitive a b f x) x := by
  rw [ppavNegativePrimitive_decomp ha]
  convert (d5ComplexOscillator_derivative (-a) b f f.continuous x).add
    ((d5ComplexGaussian_derivative (-a) b x).mul_const
      (∫ y in Iic (0:ℝ), d5ComplexGaussian a (-b) y * f y)) using 1
  ring

private theorem ppavNegativePrimitive_weighted {a : ℝ} (ha : 0 < a) (b : ℂ)
    (f : SchwartzMap ℝ ℂ) (hm : ppavNegativeMoment a b f = 0) :
    d5WeightedDecay (ppavNegativePrimitive a b f) := by
  intro n
  obtain ⟨C, hC, h⟩ := d5Schwartz_weighted f n
  let D := C * Real.exp (‖b‖^2/(2*a))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let G := d5OscillatorMajorant (a/2) 0
  have hG : Integrable G := d5OscillatorMajorant_integrable (show 0 < a/2 by positivity) 0
  have hG0 := d5OscillatorMajorant_nonneg (a/2) 0
  refine ⟨D*(∫ y:ℝ,G y), mul_nonneg hD (integral_nonneg hG0), fun x => ?_⟩
  let J := if x ≤ 0 then Iic x else Ioi x
  have hJ : MeasurableSet J := by
    dsimp [J]
    split <;> simp
  let W := (1+|x|)^n
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let K := fun y : ℝ => d5ComplexGaussian (-a) b x * (d5ComplexGaussian a (-b) y * f y)
  have hK : Integrable K := (ppavNegativeWeight_integrable ha b f).const_mul _
  have he : ‖ppavNegativePrimitive a b f x‖ = ‖∫ y in J, K y‖ := by
    unfold ppavNegativePrimitive
    dsimp [J, K]
    rw [integral_const_mul]
    split
    · rfl
    · have hf := ppavNegativeWeight_integrable ha b f
      have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := x)
        hf.integrableOn hf.integrableOn
      change _ = ppavNegativeMoment a b f at hsplit
      rw [hm] at hsplit
      have hh := eq_neg_of_add_eq_zero_left hsplit
      rw [hh, mul_neg, norm_neg]
  have hs : ∀ y ∈ J, x ∈ uIcc 0 y ∧ |x| ≤ |y| := by
    intro y hy
    by_cases hx : x ≤ 0
    · have hy' : y ≤ x := by simpa [J, hx] using hy
      have hy0 := hy'.trans hx
      rw [abs_of_nonpos hx, abs_of_nonpos hy0]
      exact ⟨by rw [uIcc, min_eq_right hy0, max_eq_left hy0]; exact ⟨hy', hx⟩,
        neg_le_neg hy'⟩
    · have hx0 : 0 ≤ x := le_of_lt (lt_of_not_ge hx)
      have hy' : x < y := by simpa [J, hx] using hy
      have hy0 := hx0.trans hy'.le
      rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
      exact ⟨by rw [uIcc, min_eq_left hy0, max_eq_right hy0]; exact ⟨hx0,hy'.le⟩, hy'.le⟩
  have hb (y : ℝ) (hy : y ∈ J) : W * ‖K y‖ ≤ D * G (y-x) := by
    obtain ⟨hxy, hAbs⟩ := hs y hy
    have hExp := d5ComplexOscillator_exp_bound ha
      (show ‖-b‖ ≤ ‖b‖ by simp) y x hxy
    have heq : d5ComplexGaussian (-a) b x * d5ComplexGaussian a (-b) y =
        d5ComplexOscillatorExp a (-b) y x := by
      unfold d5ComplexGaussian d5ComplexOscillatorExp
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp [K]
    rw [← mul_assoc, heq, norm_mul]
    have hpow : W ≤ (1+|y|)^n := by
      dsimp [W]
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    have hG_eq : G (y-x) = Real.exp (-(a/2)*(y-x)^2) := by
      simp [G, d5OscillatorMajorant]
    rw [hG_eq]
    calc
      _ ≤ (1+|y|)^n * (Real.exp (‖b‖^2/(2*a))*Real.exp (-(a/2)*(y-x)^2)*‖f y‖) := by
        gcongr
      _ = ((1+|y|)^n * ‖f y‖) *
          (Real.exp (‖b‖^2/(2*a))*Real.exp (-(a/2)*(y-x)^2)) := by ring
      _ ≤ C * (Real.exp (‖b‖^2/(2*a))*Real.exp (-(a/2)*(y-x)^2)) :=
        mul_le_mul_of_nonneg_right (h y) (by positivity)
      _ = _ := by dsimp [D]; ring
  have hGT : Integrable (fun y : ℝ => G (y-x)) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-x)).integrable_comp_of_integrable hG
  have hI : (∫ y in J, W * ‖K y‖) ≤ ∫ y in J, D*G (y-x) :=
    setIntegral_mono_on (hK.norm.const_mul W).integrableOn
      (hGT.const_mul D).integrableOn hJ hb
  have hT : ∫ y : ℝ, G (y-x) = ∫ y : ℝ, G y := by
    exact integral_sub_right_eq_self G x
  calc
    W * ‖ppavNegativePrimitive a b f x‖ = W*‖∫ y in J,K y‖ := by rw [he]
    _ ≤ W*(∫ y in J,‖K y‖) := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hW
    _ = ∫ y in J,W*‖K y‖ := (integral_const_mul W _).symm
    _ ≤ _ := hI
    _ = D*(∫ y in J,G (y-x)) := integral_const_mul D _
    _ ≤ D*(∫ y:ℝ,G (y-x)) :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hGT
        (Eventually.of_forall fun y => hG0 (y-x))) hD
    _ = _ := by rw [hT]

private theorem ppavNegativePrimitive_derivative_weighted {a : ℝ} (ha : 0 < a) (b : ℂ)
    (f : SchwartzMap ℝ ℂ) (hm : ppavNegativeMoment a b f = 0) (m : ℕ) :
    d5WeightedDecay (iteratedDeriv m (ppavNegativePrimitive a b f)) := by
  let g := ppavNegativePrimitive a b f
  let L (x : ℝ) : ℂ := 2*((-a:ℝ):ℂ)*(x:ℂ)+b
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).add contDiff_const
  have hf : ContDiff ℝ ∞ (f:ℝ→ℂ) := f.smooth ⊤
  have hg : ContDiff ℝ ∞ g := ppavNegativePrimitive_smooth ha b f
  have hd : deriv g = fun x => f x-L x*g x :=
    funext fun x => (ppavNegativePrimitive_derivative ha b f x).deriv
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa using ppavNegativePrimitive_weighted ha b f hm
    | succ m =>
      change d5WeightedDecay (iteratedDeriv (m+1) g)
      rw [iteratedDeriv_succ', hd]
      have hsub : iteratedDeriv m (fun x => f x-L x*g x) =
          fun x => iteratedDeriv m f x-iteratedDeriv m (fun x=>L x*g x) x := by
        funext x
        exact iteratedDeriv_sub (hf.contDiffAt.of_le (by simp)) ((hL.mul hg).contDiffAt.of_le (by simp))
      rw [hsub]
      apply d5WeightedDecay_sub (d5Schwartz_derivative_weighted f m)
      have hprod : iteratedDeriv m (fun x=>L x*g x)=
          fun x=>∑ i∈Finset.range (m+1),(m.choose i:ℂ)*iteratedDeriv i L x*iteratedDeriv (m-i) g x := by
        funext x
        change iteratedDeriv m (L*g) x=_
        simpa only [mul_assoc] using iteratedDeriv_mul (hL.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))
      rw [hprod]
      apply d5WeightedDecay_sum
      intro i hi
      obtain ⟨C,hC,hb⟩ := d5ComplexLinearFactor_deriv_bound (-a) b i
      have hgi : d5WeightedDecay (iteratedDeriv (m-i) g) := ih (m-i) (by omega)
      have he : (fun x=>(m.choose i:ℂ)*iteratedDeriv i L x*iteratedDeriv (m-i) g x)=
          fun x=>(m.choose i:ℂ)*(iteratedDeriv i L x*iteratedDeriv (m-i) g x) := by funext x; ring
      rw [he]
      exact d5WeightedDecay_const_mul _ (d5WeightedDecay_linearGrowth hC hb hgi)

/-- The exact negative oscillator solver on the same Schwartz space of
unwrapped coefficients as the positive oscillator. -/
private def ppavNegativeOscillatorSchwartz {a : ℝ} (ha : 0 < a) (b : ℂ)
    (f : SchwartzMap ℝ ℂ) (hm : ppavNegativeMoment a b f = 0) : SchwartzMap ℝ ℂ :=
  ⟨ppavNegativePrimitive a b f, ppavNegativePrimitive_smooth ha b f, fun k n => by
    obtain ⟨C,hC,h⟩ := ppavNegativePrimitive_derivative_weighted ha b f hm n k
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |x|≤1+|x|) k) (norm_nonneg _)).trans (h x)⟩

private theorem ppavNegativeOscillator_solve {a : ℝ} (ha : 0 < a) (b : ℂ)
    (f : SchwartzMap ℝ ℂ) (hm : ppavNegativeMoment a b f = 0) (x : ℝ) :
    deriv (ppavNegativeOscillatorSchwartz ha b f hm) x +
      (2*((-a:ℝ):ℂ)*(x:ℂ)+b) * ppavNegativeOscillatorSchwartz ha b f hm x = f x := by
  change deriv (ppavNegativePrimitive a b f) x +
    (2*((-a:ℝ):ℂ)*(x:ℂ)+b) * ppavNegativePrimitive a b f x = f x
  rw [(ppavNegativePrimitive_derivative ha b f x).deriv,sub_add_cancel]

private theorem ppavNegativeOscillator_moment_zero {a : ℝ} (ha : 0 < a) (b : ℂ)
    (f g : SchwartzMap ℝ ℂ)
    (he : ∀ x, deriv g x + (2*((-a:ℝ):ℂ)*(x:ℂ)+b)*g x = f x) :
    ppavNegativeMoment a b f = 0 := by
  unfold ppavNegativeMoment
  apply integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x : ℝ => d5ComplexGaussian a (-b) x * g x)
  · intro x
    convert (d5ComplexGaussian_derivative a (-b) x).mul
      ((g.smooth ⊤).differentiable (by simp) x).hasDerivAt using 1
    rw [←he x]
    push_cast
    ring
  · exact ppavNegativeWeight_integrable ha b f
  · exact ppavNegativeWeight_integrable ha b g


/-- There really is an obstruction: the conjugate Gaussian pairs with the
positive-degree dual Gaussian with strictly positive squared norm integral. -/
private theorem ppavNegativeMoment_nonzero {a : ℝ} (ha : 0 < a) (b : ℂ) :
    ∃ f : SchwartzMap ℝ ℂ, ppavNegativeMoment a b f ≠ 0 := by
  let H := d5ComplexGaussianSchwartz ha (-b)
  let f := H.postcompCLM Complex.conjCLE.toContinuousLinearMap
  refine ⟨f, ?_⟩
  have he (x : ℝ) : d5ComplexGaussian a (-b) x * f x =
      ((‖H x‖^2 : ℝ) : ℂ) := by
    change H x * conj (H x) = _
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hi' := (ppavNegativeWeight_integrable ha b f).norm
  have hi : Integrable (fun x : ℝ => ‖H x‖^2) := by
    convert hi' using 1
    funext x
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hp : 0 < ∫ x:ℝ, ‖H x‖^2 :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0:ℝ))
      (H.continuous.norm.pow 2) hi (fun x => sq_nonneg _)
      (by change ‖d5ComplexGaussian a (-b) 0‖^2 ≠ 0; simp [d5ComplexGaussian])
  unfold ppavNegativeMoment
  simp_rw [he]
  rw [integral_complex_ofReal]
  exact_mod_cast hp.ne'


end NegativeAxisOscillator

section NegativeAxisFourier

open MeasureTheory
open scoped SchwartzMap

private theorem ppavAxisPhase_conj (n : ℤ) (x : ℝ) :
    conj (d5AxisPhase n x) = d5AxisPhase (-n) x := by
  unfold d5AxisPhase
  rw [← Complex.exp_conj]
  have h2 : conj (2:ℂ)=2 := by exact map_ofNat (starRingEnd ℂ) 2
  push_cast
  simp [h2]

/-- The old positive-axis Schwartz unwrapping theorem directly handles
negative degree by genuine conjugation. This also preserves every real
Schwartz derivative order. -/
private theorem ppavNegativeAxisCoeff_unwrapped {d : ℤ} (hd : d < 0)
    {f : ℝ×ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (ha : d5AxisAutomorphy d f) (r : ℤ) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ x, g x = d5AxisCoeff f r x := by
  let F := fun z => conj (f z)
  have hF : ContDiff ℝ ∞ F := Complex.conjCLE.contDiff.comp hf
  have hA : d5AxisAutomorphy (-d) F := by
    constructor
    · intro x y
      simp [F,ha.1]
    · intro x y
      dsimp [F]
      rw [ha.2, map_mul, show Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(d:ℂ)*(x:ℂ)) =
        d5AxisPhase d x from rfl, ppavAxisPhase_conj]
      rfl
  obtain ⟨G,hG⟩ := d5AxisCoeff_unwrapped (show 0 < -d by omega) hF hA (-r)
  refine ⟨G.postcompCLM Complex.conjCLE.toContinuousLinearMap, fun x => ?_⟩
  change conj (G x) = _
  rw [hG,d5AxisCoeff, ← intervalIntegral.intervalIntegral_conj]
  unfold d5AxisCoeff
  apply intervalIntegral.integral_congr
  intro t ht
  change conj (d5AxisPhase (-r) t * F (t,x)) = d5AxisPhase r t * f (t,x)
  rw [map_mul,ppavAxisPhase_conj,neg_neg]
  simp [F]

/-- The exact obstruction on each full Fourier orbit of the nonzero
negative-degree elliptic Dolbeault operator. -/
private def ppavNegativeAxisMoment (d r : ℤ) (b : ℂ) (f : ℝ×ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, d5ComplexGaussian (-(Real.pi*(d:ℝ))) (-(2*(Real.pi:ℂ)*(r:ℂ)+b)) x *
    d5AxisCoeff f r x

private theorem ppavNegativeAxis_exact_iff (d : ℤ) (hd : d < 0) (b : ℂ) (f : ℝ×ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (ha : d5AxisAutomorphy d f) :
    (∃ u : ℝ×ℝ → ℂ, ContDiff ℝ ∞ u ∧ d5AxisAutomorphy d u ∧
      d5AxisTwistedDolbeault d b u = f) ↔
    ∀ r : Fin (-d).toNat, ppavNegativeAxisMoment d (r.val:ℤ) b f = 0 := by
  have hpos : 0 < -(Real.pi*(d:ℝ)) := neg_pos.mpr
    (mul_neg_of_pos_of_neg Real.pi_pos (by exact_mod_cast hd))
  constructor
  · rintro ⟨u,hu,hua,he⟩ r
    obtain ⟨g,hg⟩ := ppavNegativeAxisCoeff_unwrapped hd hu hua (r.val:ℤ)
    obtain ⟨F,hF⟩ := ppavNegativeAxisCoeff_unwrapped hd hf ha (r.val:ℤ)
    have hEq : ∀ x, deriv g x +
        (2*((-(-(Real.pi*(d:ℝ))):ℝ):ℂ)*(x:ℂ)+(2*(Real.pi:ℂ)*(r.val:ℂ)+b))*g x = F x := by
      intro x
      have h := congrArg (fun v : ℝ×ℝ→ℂ => d5AxisCoeff v (r.val:ℤ) x) he
      have hSmooth : Continuous (d5AxisDolbeault d u) := by
        unfold d5AxisDolbeault
        exact (((d5AxisDy_smooth hu).continuous).sub (continuous_const.mul (d5AxisDx_smooth hu).continuous)).add
          (by fun_prop)
      have he' : d5AxisCoeff (d5AxisTwistedDolbeault d b u) (r.val:ℤ) x =
        d5AxisCoeff (d5AxisDolbeault d u) (r.val:ℤ) x +
          d5AxisCoeff (fun z => b*u z) (r.val:ℤ) x :=
        d5AxisCoeff_add _ _ _ _ hSmooth (continuous_const.mul hu.continuous)
      rw [he',d5AxisCoeff_Dolbeault hu hua,d5AxisCoeff_const_mul] at h
      rw [show (g:ℝ→ℂ) = d5AxisCoeff u (r.val:ℤ) from funext hg,hF]
      push_cast at h ⊢
      linear_combination h
    have hzero := ppavNegativeOscillator_moment_zero hpos (2*(Real.pi:ℂ)*(r.val:ℂ)+b) F g hEq
    unfold ppavNegativeMoment at hzero
    simpa only [ppavNegativeAxisMoment,hF,Int.cast_natCast] using hzero
  · intro hmoment
    have hH (r : Fin (-d).toNat) := ppavNegativeAxisCoeff_unwrapped hd hf ha (r.val:ℤ)
    choose h hh using hH
    have hm (r : Fin (-d).toNat) : ppavNegativeMoment (-(Real.pi*(d:ℝ)))
        (2*(Real.pi:ℂ)*(r.val:ℂ)+b) (h r) = 0 := by
      unfold ppavNegativeMoment
      simpa only [ppavNegativeAxisMoment,hh,Int.cast_natCast] using hmoment r
    let g (r : Fin (-d).toNat) := ppavNegativeOscillatorSchwartz hpos
      (2*(Real.pi:ℂ)*(r.val:ℂ)+b) (h r) (hm r)
    have hg (r : Fin (-d).toNat) (x : ℝ) :
        deriv (g r) x+(2*(Real.pi:ℂ)*((r.val:ℤ)+(d:ℂ)*(x:ℂ))+b)*g r x=h r x := by
      have he := ppavNegativeOscillator_solve hpos
        (2*(Real.pi:ℂ)*(r.val:ℂ)+b) (h r) (hm r) x
      change deriv (g r) x+_ * g r x=h r x
      have hL : 2*(Real.pi:ℂ)*((r.val:ℤ)+(d:ℂ)*(x:ℂ))+b =
          2*((-(-(Real.pi*(d:ℝ))):ℝ):ℂ)*(x:ℂ)+(2*(Real.pi:ℂ)*(r.val:ℂ)+b) := by
        push_cast
        ring
      rwa [hL]
    let u (p : ℝ×ℝ) := ∑ r : Fin (-d).toNat, d5AxisSynth d (r.val:ℤ) (g r) 0 0 p
    refine ⟨u, ContDiff.sum (fun r _=>d5AxisSynth_smooth _ _ _ _ _), ?_, ?_⟩
    · constructor
      · intro x y
        unfold u
        apply Finset.sum_congr rfl
        intro r hr
        exact (d5AxisSynth_automorphy d (r.val:ℤ) (g r)).1 x y
      · intro x y
        unfold u
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        exact (d5AxisSynth_automorphy d (r.val:ℤ) (g r)).2 x y
    · funext p
      unfold u
      rw [d5AxisTwistedDolbeault_sum d b Finset.univ _ (fun r _=>d5AxisSynth_smooth _ _ _ _ _)]
      simp_rw [d5AxisSynth_twisted_solve d _ b f _ _ ha (hh _) (hg _)]
      rw [d5Axis_fourier_reconstruct hf ha p.1 p.2]
      let F (n:ℤ) := d5AxisPhase (-n) p.1*d5AxisCoeff f n p.2
      have hFS : Summable F := by
        apply Summable.of_norm
        simpa only [F,norm_mul,d5AxisPhase_norm,one_mul] using d5AxisCoeff_summable hf ha p.2
      have hdn : ((-d).toNat:ℤ)= -d := Int.toNat_of_nonneg (by omega)
      let _ : NeZero (-d).toNat := ⟨by omega⟩
      let n : ℤ ≃ ℤ := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
      let e := (Equiv.prodCongr n (Equiv.refl (Fin (-d).toNat))).trans (Int.divModEquiv (-d).toNat).symm
      have he (p:ℤ×Fin (-d).toNat) : e p=(p.2.val:ℤ)+p.1*d := by
        simp [e,n,Int.divModEquiv_symm_apply,hdn,add_comm]
      have hE' : Summable (F∘(Equiv.prodComm (Fin (-d).toNat) ℤ).trans e) :=
        ((Equiv.prodComm (Fin (-d).toNat) ℤ).trans e).summable_iff.mpr hFS
      have hS : Summable (fun q:Fin (-d).toNat×ℤ=>F ((q.1.val:ℤ)+q.2*d)) := by
        simpa [Function.comp_def,he] using hE'
      calc
        _ = ∑ r : Fin (-d).toNat, ∑' k : ℤ,F ((r.val:ℤ)+k*d) := rfl
        _ = ∑' q : Fin (-d).toNat×ℤ,F ((q.1.val:ℤ)+q.2*d) := by rw [hS.tsum_prod,tsum_fintype]
        _ = _ := by
          rw [←((Equiv.prodComm (Fin (-d).toNat) ℤ).trans e).tsum_eq F]
          apply tsum_congr
          intro q
          simp [he]

/-- Negative degree cannot have a holomorphic section: the unwrapped
growing Gaussian is incompatible with the genuine Schwartz coefficients. -/
private theorem ppavNegativeAxis_kernel_zero {d : ℤ} (hd : d < 0) (b : ℂ)
    {f : ℝ×ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (ha : d5AxisAutomorphy d f)
    (hzero : d5AxisTwistedDolbeault d b f = 0) : f = 0 := by
  have hpos : 0 < -(Real.pi*(d:ℝ)) := neg_pos.mpr
    (mul_neg_of_pos_of_neg Real.pi_pos (by exact_mod_cast hd))
  have hcoeff (r:ℤ) : ∀ x,d5AxisCoeff f r x = 0 := by
    let b' := 2*(Real.pi:ℂ)*(r:ℂ)+b
    let a := Real.pi*(d:ℝ)
    obtain ⟨g,hg⟩ := ppavNegativeAxisCoeff_unwrapped hd hf ha r
    let H := d5ComplexGaussianSchwartz (a := -a) hpos (-b')
    have he (x:ℝ) : d5ComplexGaussian (-a) (-b') x * g x = d5AxisCoeff f r 0 := by
      rw [hg,d5AxisTwistedKernel_coeff hf ha hzero r]
      change d5ComplexGaussian (-a) (-b') x *
        (d5ComplexGaussian a b' x * d5AxisCoeff f r 0) = _
      rw [←mul_assoc,d5ComplexGaussian,d5ComplexGaussian,←Complex.exp_add]
      have hE : -((-a:ℝ):ℂ)*(x:ℂ)^2-(-b')*(x:ℂ)+(-(a:ℂ)*(x:ℂ)^2-b'*(x:ℂ))=0 := by
        push_cast
        ring
      rw [hE,Complex.exp_zero,one_mul]
    have ht := H.tendsto_cocompact.mul g.tendsto_cocompact
    have heq : (fun x : ℝ => H x * g x) = fun _ => d5AxisCoeff f r 0 := funext he
    rw [heq,mul_zero] at ht
    have hconst : Tendsto (fun _ : ℝ => d5AxisCoeff f r 0) (Filter.cocompact ℝ) (𝓝 (d5AxisCoeff f r 0)) :=
      tendsto_const_nhds
    have h := tendsto_nhds_unique hconst ht
    intro x
    rw [d5AxisTwistedKernel_coeff hf ha hzero r,h,mul_zero]
  funext p
  rw [d5Axis_fourier_reconstruct hf ha p.1 p.2]
  simp [hcoeff]


/-- Integrating a synthesized orbit in the *dual* automorphy against an
arbitrary smooth section selects exactly the corresponding Fourier
coefficients, with convergence justified before exchanging the series. -/
private theorem ppavAxisSynth_trace_inner (d r : ℤ) (g : SchwartzMap ℝ ℂ)
    (f : ℝ×ℝ→ℂ) (hf : Continuous f) (y : ℝ) :
    (∫ x in (0:ℝ)..1, d5AxisSynth (-d) (-r) g 0 0 (x,y) * f (x,y)) =
      ∑' k : ℤ, g (y+(k:ℝ)) * d5AxisCoeff f (r+k*d) y := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let F (k : ℤ) (x : ℝ) := (d5AxisPhase (r+k*d) x * f (x,y)) * g (y+(k:ℝ))
  have hfc (k : ℤ) : Continuous (F k) := by
    have hphase (j:ℤ) : Continuous (d5AxisPhase j) :=
      continuous_iff_continuousAt.mpr fun x => (d5AxisPhase_deriv j x).continuousAt
    unfold F
    exact ((hphase _).mul (hf.comp (continuous_id.prodMk continuous_const))).mul continuous_const
  have hfi (k : ℤ) : Integrable (F k) μ :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp
      ((hfc k).intervalIntegrable 0 1)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).image
    (hf.comp (continuous_id.prodMk continuous_const))).isBounded.exists_norm_le
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hG : Summable (fun k:ℤ=>‖g (y+(k:ℝ))‖) := by
    simpa only [d5SeriesTerm,d5SchwartzDN,pow_zero,one_mul,norm_mul,d5AxisPhase_norm] using
      (d5Series_summable d r g 0 0 (0,y))
  have hsum : Summable (fun k:ℤ=>∫ x,‖F k x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun k=>integral_nonneg fun _=>norm_nonneg _)
      (fun k=> ?_) (hG.mul_left B)
    have hbound : ∀ᵐ x ∂μ, ‖F k x‖ ≤ B * ‖g (y+(k:ℝ))‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with x hx
      simp only [F,norm_mul,d5AxisPhase_norm,one_mul]
      exact mul_le_mul_of_nonneg_right ((hC _ ⟨x,⟨hx.1.le,hx.2⟩,rfl⟩).trans
        (le_max_left _ _)) (norm_nonneg _)
    simpa [μ] using integral_mono_ae (hfi k).norm (integrable_const _) hbound
  have hF (x : ℝ) :
      d5AxisSynth (-d) (-r) g 0 0 (x,y)*f (x,y)=∑' k:ℤ,F k x := by
    unfold d5AxisSynth
    rw [←tsum_mul_right]
    apply tsum_congr
    intro k
    simp only [F,d5SeriesTerm,d5SchwartzDN,pow_zero,one_mul]
    have hindex : -(-r+k*(-d))=r+k*d := by ring
    rw [hindex]
    ring
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ x,d5AxisSynth (-d) (-r) g 0 0 (x,y)*f (x,y) ∂μ)=_
  simp_rw [hF]
  rw [←integral_tsum_of_summable_integral_norm hfi hsum]
  apply tsum_congr
  intro k
  change (∫ x in Ioc (0:ℝ) 1,F k x)=_
  rw [←intervalIntegral.integral_of_le zero_le_one]
  unfold F
  rw [intervalIntegral.integral_mul_const,d5AxisCoeff,mul_comm]

/-- The actual positive holomorphic dual of a negative residue. Since the
trace cup is a scalar, this section pairs by multiplication in the
genuine scalar automorphy, not by a formal choice of vector-space dual. -/
private def ppavNegativeAxisDual {d : ℤ} (hd : d < 0) (r : ℤ) (b : ℂ) : ℝ×ℝ→ℂ :=
  d5AxisSynth (-d) (-r) (d5ComplexGaussianSchwartz
    (show 0 < -(Real.pi*(d:ℝ)) from neg_pos.mpr
      (mul_neg_of_pos_of_neg Real.pi_pos (by exact_mod_cast hd)))
      (-(2*(Real.pi:ℂ)*(r:ℂ)+b))) 0 0

private theorem ppavNegativeAxisDual_closed {d : ℤ} (hd : d < 0) (r : ℤ) (b : ℂ) :
    ContDiff ℝ ∞ (ppavNegativeAxisDual hd r b) ∧
      d5AxisAutomorphy (-d) (ppavNegativeAxisDual hd r b) ∧
      d5AxisTwistedDolbeault (-d) (-b) (ppavNegativeAxisDual hd r b) = 0 := by
  refine ⟨d5AxisSynth_smooth _ _ _ _ _,d5AxisSynth_automorphy _ _ _,?_⟩
  funext p
  apply d5AxisSynth_twisted_kernel
  intro x
  let G := d5ComplexGaussian (-(Real.pi*(d:ℝ))) (-(2*(Real.pi:ℂ)*(r:ℂ)+b))
  change deriv G x+_ * G x = 0
  rw [(d5ComplexGaussian_derivative _ _ x).deriv]
  push_cast
  ring

/-- The native trace-pairing integral over a fundamental square equals
the full unwrapped Gaussian moment. Consequently the ordinary negative
cohomology obstruction is detected by actual holomorphic dual sections. -/
private theorem ppavNegativeAxis_trace_pairing {d : ℤ} (hd : d < 0) (r : ℤ) (b : ℂ)
    {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (ha : d5AxisAutomorphy d f) :
    (∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ppavNegativeAxisDual hd r b (x,y)*f (x,y)) =
      ppavNegativeAxisMoment d r b f := by
  have hpos : 0 < -(Real.pi*(d:ℝ)) := neg_pos.mpr
    (mul_neg_of_pos_of_neg Real.pi_pos (by exact_mod_cast hd))
  let H := d5ComplexGaussianSchwartz hpos (-(2*(Real.pi:ℂ)*(r:ℂ)+b))
  obtain ⟨g,hg⟩ := ppavNegativeAxisCoeff_unwrapped hd hf ha r
  let J : ℝ→ℂ := fun y => H y*g y
  have hJ : Integrable J := ppavNegativeWeight_integrable hpos (2*(Real.pi:ℂ)*(r:ℂ)+b) g
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hfi (k:ℤ) : Integrable (fun y:ℝ=>J (y+(k:ℝ))) μ := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) (k:ℝ)).integrable_comp_of_integrable hJ
    exact h.integrableOn
  have hsum : Summable (fun k:ℤ=>∫ y, ‖J (y+(k:ℝ))‖ ∂μ) := by
    simpa only [μ, ← intervalIntegral.integral_of_le zero_le_one] using
      (hJ.norm.hasSum_intervalIntegral_comp_add_int).summable
  have hinner (y:ℝ) :
      (∫ x in (0:ℝ)..1,ppavNegativeAxisDual hd r b (x,y)*f (x,y)) =
        ∑' k:ℤ,J (y+(k:ℝ)) := by
    unfold ppavNegativeAxisDual
    rw [ppavAxisSynth_trace_inner d r H f hf.continuous]
    apply tsum_congr
    intro k
    rw [←d5AxisCoeff_shift_int ha,←hg]
  simp_rw [hinner]
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ y,∑' k:ℤ,J (y+(k:ℝ)) ∂μ) = _
  rw [←integral_tsum_of_summable_integral_norm hfi hsum]
  simp_rw [show (fun k:ℤ=>∫ y,J (y+(k:ℝ)) ∂μ) =
    fun k:ℤ=>∫ y in (0:ℝ)..1,J (y+(k:ℝ)) from funext fun k=>
      (intervalIntegral.integral_of_le zero_le_one).symm]
  rw [(hJ.hasSum_intervalIntegral_comp_add_int).tsum_eq]
  unfold J ppavNegativeAxisMoment
  simp_rw [hg]
  rfl


end NegativeAxisFourier


end
end TruthMines.Results.WeakSemiregularityObstruction
