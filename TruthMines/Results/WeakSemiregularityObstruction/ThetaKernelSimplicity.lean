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



/-- Use the very same normalized vertical differential as the rectangular
Fourier calculation in the central theta analysis. -/
private def ppavRectMatrixD {m n : ℕ} (j:Fin 3) (F:PV→Matrix (Fin m) (Fin n) ℂ)
    (v:PV) : Matrix (Fin m) (Fin n) ℂ :=
  fun a b=>d5RectD j (fun w=>F w a b) v

private theorem ppavRectMatrixD_mul {m n p:ℕ} (j:Fin 3)
    (A:PV→Matrix (Fin m) (Fin n) ℂ) (B:PV→Matrix (Fin n) (Fin p) ℂ) (v:PV)
    (hA:∀ a b,DifferentiableAt ℝ (fun w=>A w a b) v)
    (hB:∀ a b,DifferentiableAt ℝ (fun w=>B w a b) v) :
    ppavRectMatrixD j (fun w=>A w*B w) v =
      ppavRectMatrixD j A v*B v + A v*ppavRectMatrixD j B v := by
  ext a b
  change d5RectD j (fun w=>∑ c:Fin n,A w a c*B w c b) v =
    (∑ c:Fin n,d5RectD j (fun w=>A w a c) v*B v c b) +
      ∑ c:Fin n,A v a c*d5RectD j (fun w=>B w c b) v
  have hs (c:Fin n) : DifferentiableAt ℝ (fun w=>A w a c * B w c b) v :=
    (hA a c).mul (hB c b)
  rw [d5RectD_sum Finset.univ j (fun c w=>A w a c*B w c b) (fun c _=>hs c),
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [d5RectD_mul j (hA a c) (hB c b)]
  ring

private theorem ppavRectMatrixD_zero {m n : ℕ} (j:Fin 3) (v:PV) :
    ppavRectMatrixD j (fun _=> (0:Matrix (Fin m) (Fin n) ℂ)) v=0 := by
  ext a b
  simp [ppavRectMatrixD,d5RectD]

private theorem ppavRectMatrixD_holo {m n : ℕ} (j:Fin 3)
    (F:PV→Matrix (Fin m) (Fin n) ℂ) (v:PV)
    (h:∀ a b,DifferentiableAt ℂ (fun w=>F w a b) v) :
    ppavRectMatrixD j F v=0 := by
  ext a b
  exact d5RectD_holomorphic j (h a b)

private theorem ppavRectMatrixD_congr {m n:ℕ} (j:Fin 3)
    {F G:PV→Matrix (Fin m) (Fin n) ℂ} {v:PV} (h:F=ᶠ[𝓝 v]G) :
    ppavRectMatrixD j F v=ppavRectMatrixD j G v := by
  ext a b
  have he : (fun w=>F w a b)=ᶠ[𝓝 v](fun w=>G w a b) :=
    h.mono fun w hw=>congrArg (fun M:Matrix (Fin m) (Fin n) ℂ=>M a b) hw
  unfold ppavRectMatrixD d5RectD
  rw [he.fderiv_eq]

private def ppavRectBasicVector (j:Fin 3) : Fin 2→PV := ![Pi.single j Complex.I,Pi.single j 1]
private def ppavRectBasicWeight : Fin 2→ℂ := ![2,-2*Complex.I]

private theorem ppavRectD_constDiff (j:Fin 3) (f:PV→ℂ) :
    d5RectD j f=d5ConstDiff (ppavRectBasicVector j) ppavRectBasicWeight f := by
  funext v
  simp [d5RectD,d5ConstDiff,Fin.sum_univ_two,ppavRectBasicVector,ppavRectBasicWeight]
  ring

private theorem ppavRectMatrixD_smooth {m n:ℕ} (j:Fin 3)
    (F:PV→Matrix (Fin m) (Fin n) ℂ)
    (hf:∀ a b,ContDiff ℝ ∞ (fun v=>F v a b)) (a:Fin m) (b:Fin n) :
    ContDiff ℝ ∞ (fun v=>ppavRectMatrixD j F v a b) := by
  change ContDiff ℝ ∞ (d5RectD j (fun v=>F v a b))
  rw [ppavRectD_constDiff,contDiff_iff_contDiffAt]
  intro v
  exact d5ConstDiff_smoothAt _ _ (hf a b).contDiffAt

private theorem ppavRectMatrixD_comm {m n:ℕ} (j k:Fin 3)
    (F:PV→Matrix (Fin m) (Fin n) ℂ)
    (hf:∀ a b,ContDiff ℝ ∞ (fun v=>F v a b)) :
    ppavRectMatrixD j (ppavRectMatrixD k F)=ppavRectMatrixD k (ppavRectMatrixD j F) := by
  funext v
  ext a b
  change d5RectD j (d5RectD k (fun v=>F v a b)) v =
    d5RectD k (d5RectD j (fun v=>F v a b)) v
  simp_rw [ppavRectD_constDiff]
  exact congrFun (d5ConstDiff_comm (ppavRectBasicVector j) ppavRectBasicWeight
    (ppavRectBasicVector k) ppavRectBasicWeight (fun v=>F v a b) (hf a b)) v

private def ppavCentralZEnd (z:Z₀) (v:PV) := ppavCentralEnd z (d5ZCoordInv v)

private theorem ppavCentralZEnd_smooth (z:Z₀) (a b:Fin 10) :
    ContDiff ℝ ∞ (fun v=>ppavCentralZEnd z v a b) :=
  (ppavCentralEnd_smooth z a b).comp (d5ZCoordInv.contDiff.restrict_scalars ℝ)

private theorem ppavCentralZEnd_kernel (z:Z₀) (v:PV) :
    ppavG0 v*ppavCentralZEnd z v=0 := by
  have h:=ppavCentralEnd_kernel z (d5ZCoordInv v)
  rwa [d5ZCoord_right_inv] at h

private theorem ppavCentralZEnd_delta_P_zero (z:Z₀) (j:Fin 3) (v:PV) :
    ppavRectMatrixD j (ppavCentralZEnd z) v * ppavKerProj (d5ZCoordInv v)=0 := by
  let w := d5ZCoordInv v
  let i := Q w
  have hi:Q w∈ppavBaseSet (le_refl 3) i:=self_mem_ppavBaseSet _ _
  let B := fun u:PV=>ppavKernelChartB i (d5ZCoordInv u)
  let M := fun u:PV=>ppavNativeEndMatrix L₃ E₃ z i (d5ZCoordInv u)
  have hB (a:Fin 10) (b:Fin 4) : DifferentiableAt ℂ (fun u=>B u a b) v := by
    have hB0 : DifferentiableAt ℂ (fun u=>ppavKernelChartB i u a b) w :=
      (ppavKernelChart_B_holo i w hi a b).differentiableAt (by simp)
    exact hB0.comp v d5ZCoordInv.differentiableAt
  have hM₀ := ppavWitnessEnd_holomorphic (le_refl 3) z i w hi
  have hM (a b:Fin 4):DifferentiableAt ℂ (fun u=>M u a b) v := by
    have hM1 : DifferentiableAt ℂ (fun u=>ppavNativeEndMatrix L₃ E₃ z i u a b) w :=
      differentiableAt_pi.mp (differentiableAt_pi.mp hM₀ a) b
    exact hM1.comp v d5ZCoordInv.differentiableAt
  have hC (a b:Fin 10):DifferentiableAt ℝ (fun u=>ppavCentralZEnd z u a b) v :=
    (ppavCentralZEnd_smooth z a b).differentiable (by simp) v
  have hO := (((isOpen_ppavBaseSet (le_refl 3) i).preimage
    (show Continuous Q from QuotientAddGroup.continuous_mk)).preimage d5ZCoordInv.continuous).mem_nhds hi
  have he : (fun u=>ppavCentralZEnd z u*B u)=ᶠ[𝓝 v](fun u=>B u*M u) := by
    filter_upwards [hO] with u hu
    exact ppavCentralEnd_chart_action z i (d5ZCoordInv u) hu
  have hd := ppavRectMatrixD_congr j he
  rw [ppavRectMatrixD_mul j _ _ _ hC (fun a b=>(hB a b).restrictScalars ℝ),
    ppavRectMatrixD_mul j _ _ _ (fun a b=>(hB a b).restrictScalars ℝ)
      (fun a b=>(hM a b).restrictScalars ℝ),
    ppavRectMatrixD_holo j _ _ hB,ppavRectMatrixD_holo j _ _ hM] at hd
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero] at hd
  change ppavRectMatrixD j (ppavCentralZEnd z) v * ppavKernelChartB i w=0 at hd
  change ppavRectMatrixD j (ppavCentralZEnd z) v * ppavKerProj w=0
  rw [←ppavKernelChart_BAP i w hi,←Matrix.mul_assoc,←Matrix.mul_assoc,hd,
    Matrix.zero_mul,Matrix.zero_mul]

/-- Genuine negative-degree off-diagonal Dolbeault one-form resulting
from the smooth extension of the holomorphic kernel endomorphism. -/
private def ppavCentralNegativeOneForm (z:Z₀) (j:Fin 3) (v:PV) : Matrix (Fin 10) (Fin 6) ℂ :=
  ppavRectMatrixD j (ppavCentralZEnd z) v*ppavRightInv0 v

private theorem ppavCentralZEnd_delta (z:Z₀) (j:Fin 3) (v:PV) :
    ppavRectMatrixD j (ppavCentralZEnd z) v = ppavCentralNegativeOneForm z j v*ppavG0 v := by
  have h:= ppavCentralZEnd_delta_P_zero z j v
  rw [ppavKerProj,ppavRightInv,d5ZCoord_right_inv,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc] at h
  exact sub_eq_zero.mp h

private theorem ppavCentralNegativeOneForm_smooth (z:Z₀) (j:Fin 3) (a:Fin 10) (b:Fin 6) :
    ContDiff ℝ ∞ (fun v=>ppavCentralNegativeOneForm z j v a b) := by
  have hR (a:Fin 10) (b:Fin 6) : ContDiff ℝ ∞ (fun v=>ppavRightInv0 v a b) := by
    have h := (contDiff_ppavRightInv_entry a b).comp (d5ZCoordInv.contDiff.restrict_scalars ℝ)
    have he : (fun v=>ppavRightInv (d5ZCoordInv v) a b) = (fun v=>ppavRightInv0 v a b) := by
      funext v
      rw [ppavRightInv,d5ZCoord_right_inv]
    exact he ▸ h
  unfold ppavCentralNegativeOneForm
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun c _ => (ppavRectMatrixD_smooth j _ (ppavCentralZEnd_smooth z) a c).mul (hR c b)

private theorem ppavCentralNegativeOneForm_kernel (z:Z₀) (j:Fin 3) (v:PV) :
    ppavG0 v*ppavCentralNegativeOneForm z j v=0 := by
  have hh : (fun u=>ppavG0 u*ppavCentralZEnd z u)=(fun _=>(0:Matrix (Fin 6) (Fin 10) ℂ)) :=
    funext (ppavCentralZEnd_kernel z)
  have hd := ppavRectMatrixD_mul j ppavG0 (ppavCentralZEnd z) v
    (fun a b=>((contDiff_ppavG0_entry a b).differentiable (by simp) v).restrictScalars ℝ)
    (fun a b=>(ppavCentralZEnd_smooth z a b).differentiable (by simp) v)
  rw [hh,ppavRectMatrixD_zero,ppavRectMatrixD_holo j _ _
    (fun a b=>(contDiff_ppavG0_entry a b).differentiable (by simp) v),
    Matrix.zero_mul,zero_add] at hd
  unfold ppavCentralNegativeOneForm
  rw [←Matrix.mul_assoc,←hd,Matrix.zero_mul]

private theorem ppavCentralNegativeOneForm_closed (z:Z₀) (j k:Fin 3) (v:PV) :
    ppavRectMatrixD j (ppavCentralNegativeOneForm z k) v =
      ppavRectMatrixD k (ppavCentralNegativeOneForm z j) v := by
  have hcomm:= congrFun (ppavRectMatrixD_comm j k _ (ppavCentralZEnd_smooth z)) v
  have hC (q:Fin 3):ppavRectMatrixD q (ppavCentralZEnd z) =
      fun u=>ppavCentralNegativeOneForm z q u*ppavG0 u := funext (ppavCentralZEnd_delta z q)
  rw [hC k,hC j] at hcomm
  have hG (a:Fin 6) (b:Fin 10):DifferentiableAt ℂ (fun w=>ppavG0 w a b) v :=
    (contDiff_ppavG0_entry a b).differentiable (by simp) v
  rw [ppavRectMatrixD_mul j _ _ _
      (fun a b=>(ppavCentralNegativeOneForm_smooth z k a b).differentiable (by simp) v)
      (fun a b=>(hG a b).restrictScalars ℝ),
    ppavRectMatrixD_mul k _ _ _
      (fun a b=>(ppavCentralNegativeOneForm_smooth z j a b).differentiable (by simp) v)
      (fun a b=>(hG a b).restrictScalars ℝ),
    ppavRectMatrixD_holo k _ _ hG, ppavRectMatrixD_holo j _ _ hG,
    Matrix.mul_zero,add_zero,Matrix.mul_zero,add_zero] at hcomm
  have he : ppavG0 v*ppavRightInv0 v=1 := by
    have h:=ppavG0_mul_rightInv (d5ZCoordInv v)
    rwa [ppavRightInv,d5ZCoord_right_inv] at h
  have hh:=congrArg (fun M:Matrix (Fin 10) (Fin 10) ℂ=>M*ppavRightInv0 v) hcomm
  simpa only [Matrix.mul_assoc,he,Matrix.mul_one] using hh



private theorem ppavCentralZEnd_deck (z:Z₀) (v:PV) (l:Lattice) :
    ppavCentralZEnd z (v+ppavZCoord l.val)*ppavJE10 l v=
      ppavJE10 l v*ppavCentralZEnd z v := by
  have h:=ppavCentralEnd_deck z (d5ZCoordInv v) l
  rw [←d5ZCoordInv_shift,ppavJTilde10,d5ZCoord_right_inv,
    Matrix.mul_smul,Matrix.smul_mul] at h
  exact smul_right_injective _ (ppavJTheta_ne_zero l v) h

private theorem ppavRectMatrixD_translate {m n:ℕ} (j:Fin 3)
    (F:PV→Matrix (Fin m) (Fin n) ℂ) (v a:PV)
    (h:∀ p q,DifferentiableAt ℝ (fun u=>F u p q) (v+a)) :
    ppavRectMatrixD j (fun u=>F (u+a)) v=ppavRectMatrixD j F (v+a) := by
  ext p q
  exact (d5RectD_translate j (fun u=>F u p q) v a (h p q)).symm

private theorem ppavCentralZEnd_delta_deck (z:Z₀) (j:Fin 3) (v:PV) (l:Lattice) :
    ppavRectMatrixD j (ppavCentralZEnd z) (v+ppavZCoord l.val)*ppavJE10 l v=
      ppavJE10 l v*ppavRectMatrixD j (ppavCentralZEnd z) v := by
  have he:(fun u=>ppavCentralZEnd z (u+ppavZCoord l.val)*ppavJE10 l u)=
      (fun u=>ppavJE10 l u*ppavCentralZEnd z u) :=
    funext fun u=>ppavCentralZEnd_deck z u l
  have h := congrArg (fun F:PV→Matrix (Fin 10) (Fin 10) ℂ=>ppavRectMatrixD j F v) he
  have hC (a b:Fin 10):DifferentiableAt ℝ (fun u=>ppavCentralZEnd z u a b) (v+ppavZCoord l.val) :=
    (ppavCentralZEnd_smooth z a b).differentiable (by simp) _
  have hJE (a b:Fin 10):DifferentiableAt ℂ (fun u=>ppavJE10 l u a b) v := by
    have h := (contDiff_ppavJE10_entry l a b).comp d5ZCoordInv.contDiff
    have he : (fun u=>ppavJE10 l (ppavZCoord (d5ZCoordInv u)) a b)=(fun u=>ppavJE10 l u a b) := by
      funext u;rw [d5ZCoord_right_inv]
    change ContDiff ℂ ∞ (fun u=>ppavJE10 l (ppavZCoord (d5ZCoordInv u)) a b) at h
    rw [he] at h
    exact h.differentiable (by simp) v
  have hC' (a b:Fin 10):DifferentiableAt ℝ (fun u=>ppavCentralZEnd z (u+ppavZCoord l.val) a b) v :=
    (hC a b).comp v (differentiableAt_id.add_const _)
  rw [ppavRectMatrixD_mul j _ _ _ hC' (fun a b=>(hJE a b).restrictScalars ℝ),
    ppavRectMatrixD_mul j _ _ _ (fun a b=>(hJE a b).restrictScalars ℝ)
      (fun a b=>(ppavCentralZEnd_smooth z a b).differentiable (by simp) _),
    ppavRectMatrixD_holo j _ _ hJE,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    ppavRectMatrixD_translate j _ _ _ hC] at h
  exact h

private theorem ppavCentralRightInv0_deck (v:PV) (l:Lattice) :
    ppavRightInv0 (v+ppavZCoord l.val)*ppavJ6 l=ppavJE10 l v*ppavRightInv0 v := by
  have h:=ppavRightInv_intertwine l (d5ZCoordInv v)
  rw [←d5ZCoordInv_shift,ppavRightInv,ppavRightInv,d5ZCoord_right_inv,d5ZCoord_right_inv,
    ppavJTilde6,ppavJTilde10,d5ZCoord_right_inv,Matrix.mul_smul,Matrix.smul_mul] at h
  exact smul_right_injective _ (ppavJTheta_ne_zero l v) h

private theorem ppavCentralNegativeOneForm_deck (z:Z₀) (j:Fin 3) (v:PV) (l:Lattice) :
    ppavCentralNegativeOneForm z j (v+ppavZCoord l.val)*ppavJ6 l=
      ppavJE10 l v*ppavCentralNegativeOneForm z j v := by
  unfold ppavCentralNegativeOneForm
  rw [Matrix.mul_assoc,ppavCentralRightInv0_deck,←Matrix.mul_assoc,
    ppavCentralZEnd_delta_deck,Matrix.mul_assoc]

/-- If the actual closed negative one-form is exact, subtracting its
primitive from the ambient smooth endomorphism produces a holomorphic
chain endomorphism of the honest two-term theta presentation. -/
private def ppavCentralCorrectedA (z:Z₀) (W:PV→Matrix (Fin 10) (Fin 6) ℂ) (v:PV) :
    Matrix (Fin 10) (Fin 10) ℂ := ppavCentralZEnd z v-W v*ppavG0 v
private def ppavCentralCorrectedB (W:PV→Matrix (Fin 10) (Fin 6) ℂ) (v:PV) :
    Matrix (Fin 6) (Fin 6) ℂ := -(ppavG0 v*W v)

private theorem ppavRectMatrixD_sub {m n:ℕ} (j:Fin 3)
    (F G:PV→Matrix (Fin m) (Fin n) ℂ) (v:PV)
    (hF:∀ a b,DifferentiableAt ℝ (fun w=>F w a b) v)
    (hG:∀ a b,DifferentiableAt ℝ (fun w=>G w a b) v) :
    ppavRectMatrixD j (fun w=>F w-G w) v=
      ppavRectMatrixD j F v-ppavRectMatrixD j G v := by
  ext a b
  simp only [ppavRectMatrixD,Matrix.sub_apply,d5RectD,fderiv_fun_sub (hF a b) (hG a b),_root_.sub_apply]
  ring

private theorem ppavRectMatrixD_neg {m n:ℕ} (j:Fin 3)
    (F:PV→Matrix (Fin m) (Fin n) ℂ) (v:PV) :
    ppavRectMatrixD j (fun w=>-F w) v= -ppavRectMatrixD j F v := by
  ext a b
  simp only [ppavRectMatrixD,Matrix.neg_apply,d5RectD,fderiv_fun_neg,_root_.neg_apply]
  ring

private theorem ppavCentralCorrected_closed (z:Z₀) (W:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (hW:∀ a b,ContDiff ℝ ∞ (fun v=>W v a b))
    (he:∀ j v,ppavRectMatrixD j W v=ppavCentralNegativeOneForm z j v) (j:Fin 3) (v:PV) :
    ppavRectMatrixD j (ppavCentralCorrectedA z W) v=0 ∧
      ppavRectMatrixD j (ppavCentralCorrectedB W) v=0 := by
  have hG (a:Fin 6) (b:Fin 10):DifferentiableAt ℂ (fun w=>ppavG0 w a b) v :=
    (contDiff_ppavG0_entry a b).differentiable (by simp) _
  have hC (a b:Fin 10):DifferentiableAt ℝ (fun w=>ppavCentralZEnd z w a b) v :=
    (ppavCentralZEnd_smooth z a b).differentiable (by simp) _
  have hWd (a:Fin 10) (b:Fin 6):DifferentiableAt ℝ (fun w=>W w a b) v :=
    (hW a b).differentiable (by simp) _
  have hWG (a b:Fin 10):DifferentiableAt ℝ (fun w=>(W w*ppavG0 w) a b) v := by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun r _=>(hWd a r).mul ((hG r b).restrictScalars ℝ)
  constructor
  · unfold ppavCentralCorrectedA
    rw [ppavRectMatrixD_sub j _ _ _ hC hWG,
      ppavRectMatrixD_mul j _ _ _ hWd (fun a b=>(hG a b).restrictScalars ℝ),
      ppavRectMatrixD_holo j _ _ hG,Matrix.mul_zero,add_zero,
      he,←ppavCentralZEnd_delta z j v,sub_self]
  · unfold ppavCentralCorrectedB
    rw [ppavRectMatrixD_neg,ppavRectMatrixD_mul j _ _ _ (fun a b=>(hG a b).restrictScalars ℝ) hWd,
      ppavRectMatrixD_holo j _ _ hG,Matrix.zero_mul,zero_add,he,
      ppavCentralNegativeOneForm_kernel,neg_zero]

private theorem ppavCentralCorrected_chain (z:Z₀) (W:PV→Matrix (Fin 10) (Fin 6) ℂ) (v:PV) :
    ppavG0 v*ppavCentralCorrectedA z W v=ppavCentralCorrectedB W v*ppavG0 v := by
  unfold ppavCentralCorrectedA ppavCentralCorrectedB
  rw [Matrix.mul_sub,ppavCentralZEnd_kernel,zero_sub,Matrix.neg_mul,Matrix.mul_assoc]

private theorem ppavCentralCorrected_deck (z:Z₀) (W:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (hW:∀ v l,W (v+ppavZCoord l.val)*ppavJ6 l=ppavJE10 l v*W v)
    (v:PV) (l:Lattice) :
    ppavCentralCorrectedA z W (v+ppavZCoord l.val)*ppavJE10 l v=
      ppavJE10 l v*ppavCentralCorrectedA z W v ∧
    ppavCentralCorrectedB W (v+ppavZCoord l.val)*ppavJ6 l=
      ppavJ6 l*ppavCentralCorrectedB W v := by
  constructor
  · unfold ppavCentralCorrectedA
    rw [Matrix.sub_mul,ppavCentralZEnd_deck,Matrix.mul_assoc,ppavG0_intertwine_JE10,
      ←Matrix.mul_assoc,hW,Matrix.mul_assoc,←Matrix.mul_sub]
  · unfold ppavCentralCorrectedB
    rw [Matrix.neg_mul,Matrix.mul_assoc,hW,←Matrix.mul_assoc,ppavG0_intertwine_JE10,
      Matrix.mul_assoc,Matrix.mul_neg]

private theorem ppavCentralCorrected_scalar_implies (z:Z₀) (W:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (c:ℂ) (h:∀ v,ppavCentralCorrectedA z W v=c • 1) :
    z.val.val=ppavRawScalarEnd0 L₃ E₃ c := by
  apply ppavCentralEnd_scalar z c
  intro w
  have he:=congrArg (fun M:Matrix (Fin 10) (Fin 10) ℂ=>M*ppavKerProj w) (h (ppavZCoord w))
  unfold ppavCentralCorrectedA ppavCentralZEnd at he
  rw [d5ZCoord_left_inv,Matrix.sub_mul,Matrix.mul_assoc (W (ppavZCoord w)),ppavG0_mul_kerProj,Matrix.mul_zero,
    sub_zero,Matrix.smul_mul,Matrix.one_mul] at he
  have hP:=ppavKerProj_mul_of_ker (ppavG0_mul_kerProj w)
  have hPP : ppavKerProj w*ppavKerProj w=ppavKerProj w := hP
  have hh : ppavCentralEnd z w*ppavKerProj w=ppavCentralEnd z w := by
    unfold ppavCentralEnd ppavCentralEndAt
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,hPP]
    simp only [Matrix.mul_assoc]
  rwa [hh] at he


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

section FixedRectangularComplex

local notation "PV" => AbelianCover 3
local notation "RF" => PV×PV→ℂ

/-- Fixed-fiber sections with the actual rectangular deck equations.
The old parameter-family solvers act on constant families and are then
evaluated at one parameter: this is a fixed-fiber complex, not a germ
cohomology calculation. -/
private abbrev ppavFixedRectSections (d:Fin 3→ℤ) : Submodule ℂ (PV→ℂ) where
  carrier:={f|ContDiff ℝ ∞ f ∧ d5RectPeriods d f}
  zero_mem' := ⟨contDiff_const,by simp [d5RectPeriods]⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,d5RectPeriods_add hf.2 hg.2⟩
  smul_mem' a f hf := ⟨contDiff_const.mul hf.1,d5RectPeriods_smul hf.2 a⟩

private def ppavRectLift (f:PV→ℂ) : RF := fun x=>f x.2

private theorem ppavRectLift_cr {f:PV→ℂ} (hf:ContDiff ℝ ∞ f) :
    d5CRSmooth ((Set.univ:Set PV)×ˢ(Set.univ:Set PV)) (ppavRectLift f) := by
  refine d5CR_of_fibers (isOpen_univ.prod isOpen_univ)
    (hf.comp contDiff_snd).contDiffOn ?_
  intro x hx
  change DifferentiableAt ℂ (fun _ : PV=>f x.2) x.1
  exact differentiableAt_const _

private theorem ppavRectCoeff_const (b:ℂ) : d5CoeffSmooth (Set.univ:Set PV) (fun _=>b) :=
  ⟨contDiffOn_const,differentiableOn_const _⟩

private theorem ppavRectLift_period {d:Fin 3→ℤ} (f:ppavFixedRectSections d) :
    ∀ p∈(Set.univ:Set PV),d5RectPeriods d (fun z=>ppavRectLift f (p,z)) :=
  fun _ _=>f.property.2

private theorem ppavRectLift_flat {d:Fin 3→ℤ} (f:ppavFixedRectSections d) (j:Fin 3)
    (hj:d j=0) : d5RectFlatOK Set.univ j (ppavRectLift f) := by
  refine ⟨ppavRectLift_cr f.property.1,?_⟩
  intro p hp z
  simpa only [ppavRectLift,hj] using d5RectPeriods_slice f.property.2 j z

private def ppavFixedRectD (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3) :
    ppavFixedRectSections d →ₗ[ℂ] ppavFixedRectSections d where
  toFun f := ⟨fun z=>d5RectFamilyD d (fun j _=>b j) j (ppavRectLift f) (0,z),by
    refine ⟨?_,?_⟩
    · exact d5CR_slice_smooth (d5RectFamilyD_cr isOpen_univ d (fun j _=>b j) j
        (ppavRectCoeff_const (b j)) (ppavRectLift_cr f.property.1)) (Set.mem_univ (0:PV))
    · exact d5RectFamilyD_preserves d (fun j _=>b j) j f.property.1 f.property.2⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    exact d5RectFamilyD_add d (fun j _=>b j) j
      (f:=ppavRectLift f.val) (g:=ppavRectLift g.val) (p:=0) (z:=z)
      (f.property.1.differentiable (by simp) z) (g.property.1.differentiable (by simp) z)
  map_smul' a f := by
    apply Subtype.ext
    funext z
    exact d5RectFamilyD_const_mul d (fun j _=>b j) j a
      (f:=ppavRectLift f.val) (p:=0) (z:=z) (f.property.1.differentiable (by simp) z)

private theorem ppavFixedRectD_apply (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3)
    (f:ppavFixedRectSections d) (z:PV) :
    (ppavFixedRectD d b j f:PV→ℂ) z =
      d5RectD j f.val z+(2*(Real.pi:ℂ)*(d j:ℂ)*(d5RectY z j:ℂ)+b j)*f.val z := rfl

private theorem ppavFixedRectD_comm (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k:Fin 3)
    (f:ppavFixedRectSections d) :
    ppavFixedRectD d b j (ppavFixedRectD d b k f)=
      ppavFixedRectD d b k (ppavFixedRectD d b j f) := by
  by_cases h:j=k
  · subst k;rfl
  apply Subtype.ext
  funext z
  exact d5RectFamilyD_comm isOpen_univ d (fun j _=>b j) j k h
    (fun i=>ppavRectCoeff_const (b i)) (ppavRectLift_cr f.property.1)
    (x:=(0,z)) (Set.mem_univ _)

private def ppavFixedRectS (d:Fin 3→ℤ) (j:Fin 3) (hj:d j=0) (b:ℂ)
    (hb:‖b‖<3*Real.pi/2) : ppavFixedRectSections d→ₗ[ℂ]ppavFixedRectSections d where
  toFun f := ⟨fun z=>d5RectFlatSolve j (fun _=>b) (ppavRectLift f) (0,z),by
    refine ⟨?_,?_⟩
    · exact d5CR_slice_smooth (d5RectFlatSolve_cr isOpen_univ j (ppavRectCoeff_const b)
        (fun _ _=>hb) (ppavRectLift_cr f.property.1) (ppavRectLift_flat f j hj).2) (Set.mem_univ (0:PV))
    · exact d5RectFlatSolve_preserves j hj hb f.property.1 f.property.2⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    exact d5RectFlatSolve_add j (fun _=>b) (f:=ppavRectLift f.val) (g:=ppavRectLift g.val)
      (p:=0) (z:=z) hb
      (d5RectFlatSlice_smooth (f:=ppavRectLift f.val) (p:=0) f.property.1 j z) (d5RectFlatSlice_smooth (f:=ppavRectLift g.val) (p:=0) g.property.1 j z)
      ((ppavRectLift_flat f j hj).2 0 (Set.mem_univ _) z)
      ((ppavRectLift_flat g j hj).2 0 (Set.mem_univ _) z)
  map_smul' a f := by
    apply Subtype.ext
    funext z
    exact d5RectFlatSolve_smul j (fun _=>b) a (f:=ppavRectLift f.val) (p:=0) (z:=z) hb
      (d5RectFlatSlice_smooth (f:=ppavRectLift f.val) (p:=0) f.property.1 j z) ((ppavRectLift_flat f j hj).2 0 (Set.mem_univ _) z)

private def ppavFixedRectP (d:Fin 3→ℤ) (j:Fin 3) (hj:d j=0) :
    ppavFixedRectSections d→ₗ[ℂ]ppavFixedRectSections d where
  toFun f := ⟨fun z=>d5RectFlatProject j (ppavRectLift f) (0,z),by
    refine ⟨?_,?_⟩
    · exact d5CR_slice_smooth (d5RectFlatProject_cr isOpen_univ j (ppavRectLift_cr f.property.1))
        (Set.mem_univ (0:PV))
    · exact d5RectFlatProject_preserves j hj f.property.2⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    exact d5FlatScalarMean_add (d5RectFlatSlice_smooth (f:=ppavRectLift f.val) (p:=0) f.property.1 j z)
      (d5RectFlatSlice_smooth (f:=ppavRectLift g.val) (p:=0) g.property.1 j z)
  map_smul' a f := by
    apply Subtype.ext
    funext z
    exact d5FlatScalarMean_mul a (fun q=>f.val (d5AxisInsert j z q))

private theorem ppavFixedRect_flat_inverse (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3)
    (hj:d j=0) (hb:‖b j‖<3*Real.pi/2) (f:ppavFixedRectSections d) :
    ppavFixedRectD d b j (ppavFixedRectS d j hj (b j) hb f)=f-ppavFixedRectP d j hj f ∧
      ppavFixedRectS d j hj (b j) hb (ppavFixedRectD d b j f)=f-ppavFixedRectP d j hj f := by
  have hh:=d5RectFlat_inverse isOpen_univ d (fun j _=>b j) j hj
    (ppavRectCoeff_const (b j)) (fun _ _=>hb) (ppavRectLift_cr f.property.1) (ppavRectLift_period f)
  constructor
  · apply Subtype.ext
    funext z
    exact hh.1 (0,z) ⟨Set.mem_univ _,Set.mem_univ _⟩
  · apply Subtype.ext
    funext z
    exact hh.2 (0,z) ⟨Set.mem_univ _,Set.mem_univ _⟩

private theorem ppavFixedRectS_commD (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k:Fin 3)
    (hj:d j=0) (hb:‖b j‖<3*Real.pi/2) (hjk:k≠j) (f:ppavFixedRectSections d) :
    ppavFixedRectS d j hj (b j) hb (ppavFixedRectD d b k f)=
      ppavFixedRectD d b k (ppavFixedRectS d j hj (b j) hb f) := by
  apply Subtype.ext
  funext z
  exact d5RectFlatSolve_commD isOpen_univ d (fun j _=>b j) j k hjk
    (ppavRectCoeff_const (b j)) (fun _ _=>hb) (ppavRectCoeff_const (b k))
    (ppavRectLift_flat f j hj) (x:=(0,z)) (Set.mem_univ _)

private theorem ppavFixedRectP_onMean (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3) (hj:d j=0)
    (f:ppavFixedRectSections d) :
    ppavFixedRectD d b j (ppavFixedRectP d j hj f)=b j • ppavFixedRectP d j hj f := by
  apply Subtype.ext
  funext z
  exact d5RectFamilyD_on_mean isOpen_univ d (fun j _=>b j) j hj
    (ppavRectLift_cr f.property.1) (p:=0) (z:=z) (Set.mem_univ _)

/-- A closed fixed-fiber one-form is cohomologous to its true mean along
any flat axis. This uses the full two-sided inverse on every nonconstant
Fourier mode and its commutation with the other actual derivatives. -/
private theorem ppavFixedRect_flat_reduce (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3)
    (hj:d j=0) (hb:‖b j‖<3*Real.pi/2)
    (u:Fin 3→ppavFixedRectSections d)
    (hclosed:∀ i k,ppavFixedRectD d b i (u k)=ppavFixedRectD d b k (u i)) :
    ∃ w:ppavFixedRectSections d,∀ i,
      u i-ppavFixedRectD d b i w=ppavFixedRectP d j hj (u i) := by
  refine ⟨ppavFixedRectS d j hj (b j) hb (u j),fun i=>?_⟩
  by_cases hi:i=j
  · subst i;rw [(ppavFixedRect_flat_inverse d b j hj hb (u j)).1];abel
  · rw [←ppavFixedRectS_commD d b j i hj hb hi,hclosed i j,
      (ppavFixedRect_flat_inverse d b j hj hb (u i)).2]
    abel

/-- A nontrivial flat shift on one coordinate annihilates the fixed
rectangular H¹ entirely, including the constant Fourier mode. -/
private theorem ppavFixedRect_flat_nonzero_exact (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3)
    (hj:d j=0) (hb:‖b j‖<3*Real.pi/2) (hb₀:b j≠0)
    (u:Fin 3→ppavFixedRectSections d)
    (hclosed:∀ i k,ppavFixedRectD d b i (u k)=ppavFixedRectD d b k (u i)) :
    ∃ w:ppavFixedRectSections d,∀ i,ppavFixedRectD d b i w=u i := by
  obtain ⟨v,hv⟩:=ppavFixedRect_flat_reduce d b j hj hb u hclosed
  let u' i:=ppavFixedRectP d j hj (u i)
  have hc : ∀ i k,ppavFixedRectD d b i (u' k)=ppavFixedRectD d b k (u' i) := by
    intro i k
    change ppavFixedRectD d b i (ppavFixedRectP d j hj (u k))=
      ppavFixedRectD d b k (ppavFixedRectP d j hj (u i))
    rw [←hv k,←hv i,map_sub,map_sub,hclosed i k,ppavFixedRectD_comm d b i k]
  refine ⟨v+(b j)⁻¹ • u' j,fun i=>?_⟩
  rw [map_add,map_smul,hc i j]
  change ppavFixedRectD d b i v+(b j)⁻¹ • ppavFixedRectD d b j (ppavFixedRectP d j hj (u i))=u i
  rw [ppavFixedRectP_onMean d b j hj,smul_smul,inv_mul_cancel₀ hb₀,one_smul]
  rw [←hv i]
  abel


private def ppavFixedRectIndep (j:Fin 3) (f:PV→ℂ) : Prop :=
  ∀ z q,f (d5AxisInsert j z q)=f z

private theorem ppavFixedRectP_indep (d:Fin 3→ℤ) (j:Fin 3) (hj:d j=0)
    (f:ppavFixedRectSections d) : ppavFixedRectIndep j (ppavFixedRectP d j hj f) :=
  fun z q=>d5RectFlatProject_slice j (ppavRectLift f) 0 z q

private theorem ppavFixedRectP_keep_indep (d:Fin 3→ℤ) (j k:Fin 3)
    (hj:d j=0) (hjk:j≠k) (f:ppavFixedRectSections d) (hf:ppavFixedRectIndep k f) :
    ppavFixedRectIndep k (ppavFixedRectP d j hj f) :=
  fun z q=>d5RectFlatProject_keep_indep j k hjk (f:=ppavRectLift f.val) (fun _ z q=>hf z q) 0 z q

private theorem ppavFixedRectD_indep (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3) (hj:d j=0)
    (f:ppavFixedRectSections d) (hf:ppavFixedRectIndep j f) :
    ppavFixedRectD d b j f=b j • f := by
  apply Subtype.ext
  funext z
  have h:=d5RectFamilyD_slice d (fun j _=>b j) j
    (f:=ppavRectLift f) (p:=0) (z:=z) f.property.1
  rw [hj] at h
  have he:=congrFun h (d5AxisPair j z)
  change d5AxisTwistedDolbeault 0 (b j) (fun q=>f.val (d5AxisInsert j z q)) (d5AxisPair j z)=_ at he
  rw [show (fun q=>f.val (d5AxisInsert j z q))=(fun _=>f.val z) from funext (hf z),
    d5FlatAxisDiff_const,d5AxisInsert_pair] at he
  exact he.symm

private theorem ppavFixedRect_toAxis (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    {f:PV→ℂ} (hk:ppavFixedRectIndep k f) (hl:ppavFixedRectIndep l f) (z:PV) :
    f z=f (d5AxisInsert j 0 (d5AxisPair j z)) := by
  have he : d5AxisInsert k (d5AxisInsert l z (0,0)) (0,0)=
      d5AxisInsert j 0 (d5AxisPair j z) := by
    funext a
    have hc : a=j∨a=k∨a=l := by omega
    rcases hc with rfl|rfl|rfl
    · rw [d5AxisInsert_apply,ite_eq_right hjk,d5AxisInsert_apply,ite_eq_right hjl,d5AxisInsert_apply,ite_eq_left rfl]
      have hh:=congrFun (d5AxisInsert_pair a z) a
      rw [d5AxisInsert_apply,ite_eq_left rfl] at hh
      exact hh.symm
    · rw [d5AxisInsert_apply,ite_eq_left rfl,d5AxisInsert_apply,ite_eq_right (Ne.symm hjk)]
      simp
    · rw [d5AxisInsert_apply,ite_eq_right (Ne.symm hkl),d5AxisInsert_apply,ite_eq_left rfl,
        d5AxisInsert_apply,ite_eq_right (Ne.symm hjl)]
      simp
  rw [←he,hk,hl]

/-- Extend a single-axis smooth section to the full rectangular cover,
constant along the two true flat axes. -/
private def ppavFixedRectFromAxis (d:Fin 3→ℤ) (j:Fin 3) (hd:∀ k,k≠j→d k=0)
    (F:ℝ×ℝ→ℂ) (hF:ContDiff ℝ ∞ F) (hA:d5AxisAutomorphy (d j) F) :
    ppavFixedRectSections d :=
  ⟨fun v=>F (d5AxisPair j v),by
    refine ⟨?_,?_⟩
    · have he:(fun v=>F (d5AxisPair j v))=F∘d5AxisPairCLM j := by
        funext v
        rw [Function.comp_apply,d5AxisPairCLM_apply]
      rw [he]
      exact hF.comp (d5AxisPairCLM j).contDiff
    · constructor
      · intro k v
        change F (d5AxisPair j (v+Pi.single k (2:ℂ)))=F (d5AxisPair j v)
        by_cases hk:k=j
        · subst k
          have hs:=d5AxisInsert_shiftX j v (d5AxisPair j v).1 (d5AxisPair j v).2
          rw [d5AxisInsert_pair] at hs
          rw [←hs,d5AxisPair_insert,hA.1]
        · have he:d5AxisPair j (v+Pi.single k (2:ℂ))=d5AxisPair j v := by
            simp [d5AxisPair,d5RectX,d5RectY,Ne.symm hk]
          rw [he]
      · intro k v
        change F (d5AxisPair j (v+Pi.single k (2*Complex.I)))=
          d5AxisPhase (d k) (d5RectX v k)*F (d5AxisPair j v)
        by_cases hk:k=j
        · subst k
          have hs:=d5AxisInsert_shiftY j v (d5AxisPair j v).1 (d5AxisPair j v).2
          rw [d5AxisInsert_pair] at hs
          rw [←hs,d5AxisPair_insert,hA.2]
          rfl
        · rw [hd k hk,show d5AxisPhase 0 (d5RectX v k)=1 by simp [d5AxisPhase],one_mul]
          have he:d5AxisPair j (v+Pi.single k (2*Complex.I))=d5AxisPair j v := by
            simp [d5AxisPair,d5RectX,d5RectY,Ne.symm hk]
          rw [he]⟩

private theorem ppavFixedRectFromAxis_D (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3)
    (hd:∀ k,k≠j→d k=0) (F:ℝ×ℝ→ℂ) (hF:ContDiff ℝ ∞ F) (hA:d5AxisAutomorphy (d j) F)
    (v:PV) :
    (ppavFixedRectD d b j (ppavFixedRectFromAxis d j hd F hF hA):PV→ℂ) v =
      d5AxisTwistedDolbeault (d j) (b j) F (d5AxisPair j v) := by
  let f:=ppavFixedRectFromAxis d j hd F hF hA
  have he:=congrFun (d5RectFamilyD_slice d (fun k _=>b k) j (f:=ppavRectLift f)
    (p:=0) (z:=v) f.property.1) (d5AxisPair j v)
  have hh:(fun q=>ppavRectLift f (0,d5AxisInsert j v q))=F := by funext q;exact congrArg F (d5AxisPair_insert j v q)
  rw [hh,d5AxisInsert_pair] at he
  exact he.symm

private theorem ppavFixedRectFromAxis_indep (d:Fin 3→ℤ) (j k:Fin 3) (hjk:j≠k)
    (hd:∀ k,k≠j→d k=0) (F:ℝ×ℝ→ℂ) (hF:ContDiff ℝ ∞ F) (hA:d5AxisAutomorphy (d j) F) :
    ppavFixedRectIndep k (ppavFixedRectFromAxis d j hd F hF hA) :=
  fun z q=>congrArg F (d5AxisPair_insert_other j k hjk z q)

private theorem ppavFixedRect_sub_exact_closed (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (u:Fin 3→ppavFixedRectSections d) (hclosed:∀ i k,ppavFixedRectD d b i (u k)=ppavFixedRectD d b k (u i))
    (w:ppavFixedRectSections d) :
    ∀ i k,ppavFixedRectD d b i (u k-ppavFixedRectD d b k w)=
      ppavFixedRectD d b k (u i-ppavFixedRectD d b i w) := by
  intro i k
  rw [map_sub,map_sub,hclosed i k,ppavFixedRectD_comm d b i k]

/-- Fixed-fiber negative-active-axis H¹ is detected precisely by the
actual negative Gaussian moments after genuine two-axis projection.
The input is a real smooth rectangular section and the output solves
the original three commuting differential operators simultaneously. -/
private theorem ppavFixedRect_negative_exact (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hdj:d j<0)
    (hdk:d k=0) (hdl:d l=0) (hbk:b k=0) (hbl:b l=0)
    (u:Fin 3→ppavFixedRectSections d)
    (hclosed:∀ i q,ppavFixedRectD d b i (u q)=ppavFixedRectD d b q (u i))
    (hm:∀ r:Fin (-(d j)).toNat,ppavNegativeAxisMoment (d j) (r.val:ℤ) (b j)
      (fun q=>(ppavFixedRectP d l hdl (ppavFixedRectP d k hdk (u j))).val (d5AxisInsert j 0 q))=0) :
    ∃ w:ppavFixedRectSections d,∀ i,ppavFixedRectD d b i w=u i := by
  have hkn:‖b k‖<3*Real.pi/2 := by rw [hbk,norm_zero]; positivity
  have hln:‖b l‖<3*Real.pi/2 := by rw [hbl,norm_zero]; positivity
  obtain ⟨w₁,hw₁⟩:=ppavFixedRect_flat_reduce d b k hdk hkn u hclosed
  let u₁ i:=ppavFixedRectP d k hdk (u i)
  have hclosed₁ : ∀ i q,ppavFixedRectD d b i (u₁ q)=ppavFixedRectD d b q (u₁ i) := by
    intro i q
    change ppavFixedRectD d b i (ppavFixedRectP d k hdk (u q))=
      ppavFixedRectD d b q (ppavFixedRectP d k hdk (u i))
    rw [←hw₁ q,←hw₁ i]
    exact ppavFixedRect_sub_exact_closed d b u hclosed w₁ i q
  obtain ⟨w₂,hw₂⟩:=ppavFixedRect_flat_reduce d b l hdl hln u₁ hclosed₁
  let u₂ i:=ppavFixedRectP d l hdl (u₁ i)
  have hclosed₂ : ∀ i q,ppavFixedRectD d b i (u₂ q)=ppavFixedRectD d b q (u₂ i) := by
    intro i q
    change ppavFixedRectD d b i (ppavFixedRectP d l hdl (u₁ q))=
      ppavFixedRectD d b q (ppavFixedRectP d l hdl (u₁ i))
    rw [←hw₂ q,←hw₂ i]
    exact ppavFixedRect_sub_exact_closed d b u₁ hclosed₁ w₂ i q
  have hK (i:Fin 3):ppavFixedRectIndep k (u₂ i):=
    ppavFixedRectP_keep_indep d l k hdl (Ne.symm hkl) (u₁ i) (ppavFixedRectP_indep d k hdk (u i))
  have hL (i:Fin 3):ppavFixedRectIndep l (u₂ i):=
    ppavFixedRectP_indep d l hdl (u₁ i)
  have hflatK (i:Fin 3):ppavFixedRectD d b k (u₂ i)=0 := by
    rw [ppavFixedRectD_indep d b k hdk _ (hK i),hbk,zero_smul]
  have hflatL (i:Fin 3):ppavFixedRectD d b l (u₂ i)=0 := by
    rw [ppavFixedRectD_indep d b l hdl _ (hL i),hbl,zero_smul]
  let F (i:Fin 3):ℝ×ℝ→ℂ:=fun q=>(u₂ i).val (d5AxisInsert j 0 q)
  have hFs (i:Fin 3):ContDiff ℝ ∞ (F i):=d5RectFlatSlice_smooth (f:=ppavRectLift (u₂ i))
    (p:=0) (u₂ i).property.1 j 0
  have hFa (i:Fin 3):d5AxisAutomorphy (d j) (F i):=d5RectPeriods_slice (u₂ i).property.2 j 0
  have hzero (i:Fin 3) (hi:i≠j) : u₂ i=0 := by
    have hD:ppavFixedRectD d b j (u₂ i)=0 := by
      rw [hclosed₂ j i]
      have h:i=k∨i=l:=by omega
      rcases h with rfl|rfl
      · exact hflatK j
      · exact hflatL j
    have hA : d5AxisTwistedDolbeault (d j) (b j) (F i)=0 := by
      have he:=d5RectFamilyD_slice d (fun k _=>b k) j (f:=ppavRectLift (u₂ i))
        (p:=0) (z:=0) (u₂ i).property.1
      change d5AxisTwistedDolbeault (d j) (b j) (F i)=
        fun q=>(ppavFixedRectD d b j (u₂ i)).val (d5AxisInsert j 0 q) at he
      rw [he,hD]
      rfl
    have hF:=ppavNegativeAxis_kernel_zero hdj (b j) (hFs i) (hFa i) hA
    apply Subtype.ext
    funext z
    rw [ppavFixedRect_toAxis j k l hjk hjl hkl (hK i) (hL i)]
    exact congrFun hF (d5AxisPair j z)
  obtain ⟨W,hWs,hWa,hWe⟩:=
    (ppavNegativeAxis_exact_iff (d j) hdj (b j) (F j) (hFs j) (hFa j)).mpr hm
  have hd:∀ i,i≠j→d i=0 := by
    intro i hi
    have hh:i=k∨i=l:=by omega
    rcases hh with rfl|rfl
    · exact hdk
    · exact hdl
  let w₃:=ppavFixedRectFromAxis d j hd W hWs hWa
  have hW (i:Fin 3):ppavFixedRectD d b i w₃=u₂ i := by
    by_cases hi:i=j
    · subst i
      apply Subtype.ext
      funext v
      rw [ppavFixedRectFromAxis_D d b j hd W hWs hWa,
        hWe,ppavFixedRect_toAxis j k l hjk hjl hkl (hK j) (hL j)]
    · rw [hzero i hi]
      have hB:b i=0 := by
        have hh:i=k∨i=l:=by omega
        rcases hh with rfl|rfl
        · exact hbk
        · exact hbl
      rw [ppavFixedRectD_indep d b i (hd i hi) w₃
        (ppavFixedRectFromAxis_indep d j i (Ne.symm hi) hd W hWs hWa),hB,zero_smul]
  refine ⟨w₁+w₂+w₃,fun i=>?_⟩
  rw [map_add,map_add,hW]
  change ppavFixedRectD d b i w₁+ppavFixedRectD d b i w₂+
    ppavFixedRectP d l hdl (u₁ i)=u i
  rw [←hw₂ i]
  change ppavFixedRectD d b i w₁+ppavFixedRectD d b i w₂+
    (ppavFixedRectP d k hdk (u i)-ppavFixedRectD d b i w₂)=u i
  rw [←hw₁ i]
  abel


end FixedRectangularComplex

section ActualNegativeGauge

local notation "PV" => AbelianCover 3
local notation "Lattice" => d5CentralLattice

private def ppavD10Inv (v:PV) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.diagonal fun a=>(ppavD10DiagReal v a:ℂ)⁻¹

private theorem ppavD10_eq_diagonal (v:PV) :
    ppavD10 v=Matrix.diagonal (fun a=>(ppavD10DiagReal v a:ℂ)) := by
  ext a b
  rw [ppavD10_apply,Matrix.diagonal_apply]

private theorem ppavD10_mul_inv (v:PV) : ppavD10 v*ppavD10Inv v=1 := by
  rw [ppavD10_eq_diagonal,ppavD10Inv,Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply,Matrix.one_apply]
  by_cases h:a=b
  · simp [h,ne_of_gt (ppavD10DiagReal_pos v b)]
  · simp [h]

private theorem ppavD10Inv_mul (v:PV) : ppavD10Inv v*ppavD10 v=1 := by
  rw [ppavD10_eq_diagonal,ppavD10Inv,Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply,Matrix.one_apply]
  by_cases h:a=b
  · simp [h,ne_of_gt (ppavD10DiagReal_pos v b)]
  · simp [h]

/-- Hermitian dualization of a genuine map from the flat node lines into
the ten-dimensional theta bundle, using the actual diagonal metric. -/
private def ppavMetricDual (U:PV→Matrix (Fin 10) (Fin 6) ℂ) (v:PV) :
    Matrix (Fin 6) (Fin 10) ℂ := (U v)ᴴ * ppavD10Inv v

private theorem ppavMetricDual_deck (U:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (hU:∀ (v:PV) (l:Lattice),U (v+ppavZCoord l.val)*ppavJ6 l=ppavJE10 l v*U v)
    (v:PV) (l:Lattice) :
    ppavMetricDual U (v+ppavZCoord l.val)*ppavJE10 l v =
      ppavJ6 l*ppavMetricDual U v := by
  let J := ppavJE10 l v
  let K := ppavJ6 l
  let v' := v+ppavZCoord l.val
  have h := congrArg Matrix.conjTranspose (hU v l)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at h
  change Kᴴ*(U v')ᴴ=(U v)ᴴ*Jᴴ at h
  have hU' : (U v')ᴴ=K*(U v)ᴴ*Jᴴ := by
    calc
      _ = (K*Kᴴ)*(U v')ᴴ := by rw [ppavJ6_mul_conjTranspose,Matrix.one_mul]
      _ = K*(Kᴴ*(U v')ᴴ) := by rw [Matrix.mul_assoc]
      _ = _ := by rw [h,←Matrix.mul_assoc]
  have hM (u:PV):ppavMetricDual U u*ppavD10 u=(U u)ᴴ := by
    rw [ppavMetricDual,Matrix.mul_assoc,ppavD10Inv_mul,Matrix.mul_one]
  have he : (ppavMetricDual U v'*J)*ppavD10 v*Jᴴ=(K*ppavMetricDual U v)*ppavD10 v*Jᴴ := by
    calc
      _ = ppavMetricDual U v'*(J*ppavD10 v*Jᴴ) := by simp only [Matrix.mul_assoc]
      _ = (U v')ᴴ := by rw [show J*ppavD10 v*Jᴴ=ppavD10 v' from ppavJE10_mul_D10 l v,hM]
      _ = _ := by rw [hU',←hM v];simp only [Matrix.mul_assoc]
  have hJ : Jᴴ * (ppavJE10 (-l) v')ᴴ=1 := by
    rw [←Matrix.conjTranspose_mul]
    have hj:=ppavJE10_cocycle l (-l) v
    rw [add_neg_cancel] at hj
    change (ppavJE10 (-l) (v+ppavZCoord l.val)*ppavJE10 l v)ᴴ=1
    rw [hj,ppavJE10_zero,Matrix.conjTranspose_one]
  have he' := congrArg (fun M:Matrix (Fin 6) (Fin 10) ℂ=>
    M*(ppavJE10 (-l) v')ᴴ*ppavD10Inv v) he
  simpa only [Matrix.mul_assoc,hJ,Matrix.one_mul,ppavD10_mul_inv,Matrix.mul_one] using he'

/-- Conjugation and the metric give a genuine positive row. Twisting by
the same flat node gauge as D5 puts it in exactly the existing Poincare
automorphy, so no alternate theta representation is introduced. -/
private def ppavMetricDualRow (U:PV→Matrix (Fin 10) (Fin 6) ℂ) (r:Fin 6) (p v:PV) :
    Fin 10→ℂ := (d5FlatNodeGauge r p v)⁻¹ • ppavMetricDual U v r

private theorem ppavMetricDualRow_deck (U:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (hU:∀ (v:PV) (l:Lattice),U (v+ppavZCoord l.val)*ppavJ6 l=ppavJE10 l v*U v)
    (r:Fin 6) (p:PV) : d5CentralDualRow p (ppavMetricDualRow U r p) := by
  intro l v
  let v' := v+ppavZCoord l.val
  let χ := Complex.exp (-2*(Real.pi:ℂ)*Complex.I*∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))
  let k := Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r l)
  let lam := d5FlatNodeGauge r p
  have hM := ppavMetricDual_deck U hU v l
  have hrow : (ppavMetricDual U v' r) ᵥ* ppavJE10 l v=k • ppavMetricDual U v r := by
    funext a
    change (ppavMetricDual U (v+ppavZCoord l.val)*ppavJE10 l v) r a=_
    rw [hM,ppavJ6,Matrix.diagonal_mul]
    rfl
  have hfac := d5FlatNodeGauge_factor r p v l
  have hkn : k≠0:=Complex.exp_ne_zero _
  have hlam : ∀ v,lam v≠0:=d5FlatNodeGauge_nonzero r p
  have hexp : Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))+
      2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r l)=χ*k⁻¹ := by
    unfold χ k
    rw [←Complex.exp_neg,←Complex.exp_add]
    congr 1
    ring
  rw [hexp] at hfac
  have hscalar : (lam v')⁻¹*k=χ*(lam v)⁻¹ := by
    change lam v'*(χ*k⁻¹)=lam v at hfac
    field_simp [hlam,hkn] at hfac ⊢
    linear_combination -hfac
  unfold ppavMetricDualRow
  change ((lam v')⁻¹ • ppavMetricDual U v' r) ᵥ* ppavJE10 l v=
    χ • ((lam v)⁻¹ • ppavMetricDual U v r)
  rw [Matrix.smul_vecMul,hrow,smul_smul,hscalar,smul_smul]

private theorem ppavD10DiagReal_rect (v:PV) (a:Fin 10) :
    ppavD10DiagReal v a=
      Real.exp (-2*Real.pi*(d5RectDegree (d5BlockLabel a):ℝ)*d5RectY v (d5ProbeDir (d5BlockLabel a))^2) := by
  unfold ppavD10DiagReal d5BlockLabel
  rcases ppavBlock10Equiv.symm a with (((_ | _) | (_ | _)) | (_ | _)) <;>
    norm_num [d5RawLabel,d5RectDegree,d5ProbeDir,d5RectY] <;> ring

private theorem ppavRectGaugeWeight_im (n:Fin 6) (p:PV) (j:Fin 3) :
    (d5RectGaugeWeight n p j).im=(p j).im := by
  by_cases h:j=d5ProbeDir n <;> simp [d5RectGaugeWeight,h,d5BlockScale,d5BlockAlpha]
  all_goals split_ifs <;> norm_num

/-- The true D10 metric and the two original gauges have matching
Hermitian factors. Thus the inverse rectangular gauge on a primal
negative column is exactly the conjugate of the original positive-row
gauge applied to its metric dual. -/
private theorem ppavRectGauge_metric_factor (r:Fin 6) (i:Fin 10) (p v:PV) :
    d5RectGauge (d5BlockLabel i) p v * conj (d5RectGauge (d5BlockLabel i) p v) =
      (ppavD10DiagReal v i:ℂ) * (d5FlatNodeGauge r p v*conj (d5FlatNodeGauge r p v)) := by
  let n:=d5BlockLabel i
  have h1 : (∑ j:Fin 3,d5RectGaugeWeight n p j*(d5RectY v j:ℂ)).im =
      ∑ j:Fin 3,(p j).im*d5RectY v j := by
    rw [show (∑ j:Fin 3,d5RectGaugeWeight n p j*(d5RectY v j:ℂ)).im =
      ∑ j:Fin 3,(d5RectGaugeWeight n p j*(d5RectY v j:ℂ)).im from by simpa only [Complex.imCLM_apply] using map_sum Complex.imCLM _ Finset.univ]
    simp [Complex.mul_im,ppavRectGaugeWeight_im]
  have h2 : (∑ j:Fin 3,((p j-((d5NodePointB r j).re:ℂ))*((v j).im:ℂ)+
      ((d5NodePointB r j).im:ℂ)*((v j).re:ℂ))).im = 2*(∑ j:Fin 3,(p j).im*d5RectY v j) := by
    rw [show (∑ j:Fin 3,((p j-((d5NodePointB r j).re:ℂ))*((v j).im:ℂ)+
      ((d5NodePointB r j).im:ℂ)*((v j).re:ℂ))).im =
      ∑ j:Fin 3,(((p j-((d5NodePointB r j).re:ℂ))*((v j).im:ℂ)+
      ((d5NodePointB r j).im:ℂ)*((v j).re:ℂ))).im from by simpa only [Complex.imCLM_apply] using map_sum Complex.imCLM _ Finset.univ]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.add_im,Complex.sub_im,Complex.mul_im,d5RectY]
    ring
  rw [ppavD10DiagReal_rect,Complex.ofReal_exp]
  unfold d5RectGauge d5FlatNodeGauge
  simp_rw [←Complex.exp_conj,←Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp [Complex.add_re,Complex.conj_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,
      ←Complex.ofReal_pow,h1,h2,n,ppavRectGaugeWeight_im]
    have hs : (∑ j:Fin 3,(p j).im*(v j).im)=2*(∑ j:Fin 3,(p j).im*d5RectY v j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [d5RectY]
      ring
    rw [hs]
    ring
  · simp [Complex.add_im,Complex.conj_im]
    ring


private theorem ppavMetricDualRow_apply (U:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (r:Fin 6) (p v:PV) (i:Fin 10) :
    ppavMetricDualRow U r p v i =
      (d5FlatNodeGauge r p v)⁻¹*conj (U v i r)*(ppavD10DiagReal v i:ℂ)⁻¹ := by
  simp [ppavMetricDualRow,ppavMetricDual,ppavD10Inv,Matrix.mul_diagonal,
    Matrix.conjTranspose_apply,Pi.smul_apply,smul_eq_mul]
  ring

private def ppavNegativeGauge (r:Fin 6) (i:Fin 10) (v:PV) : ℂ :=
  d5FlatNodeGauge r (d5NodePointB r) v*(d5RectGauge (d5BlockLabel i) (d5NodePointB r) v)⁻¹

private def ppavNegativeNormalized (U:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (r:Fin 6) (i:Fin 10) (v:PV) : ℂ := ppavNegativeGauge r i v*U v i r

private theorem ppavNegativeGauge_eq_conj (r:Fin 6) (i:Fin 10) (v:PV) :
    ppavNegativeGauge r i v =
      conj (d5RectGauge (d5BlockLabel i) (d5NodePointB r) v) *
        (conj (d5FlatNodeGauge r (d5NodePointB r) v))⁻¹ * (ppavD10DiagReal v i:ℂ)⁻¹ := by
  let g:=d5RectGauge (d5BlockLabel i) (d5NodePointB r) v
  let lam:=d5FlatNodeGauge r (d5NodePointB r) v
  let D:ℂ:=ppavD10DiagReal v i
  have hg:g≠0:=d5RectGauge_ne _ _ _
  have hl:lam≠0:=d5FlatNodeGauge_nonzero _ _ _
  have hD:D≠0:=by
    change (ppavD10DiagReal v i:ℂ) ≠ 0
    exact_mod_cast (ppavD10DiagReal_pos v i).ne'
  have hlc:conj lam≠0:=(map_ne_zero _).mpr hl
  have h:=ppavRectGauge_metric_factor r i (d5NodePointB r) v
  change g*conj g=D*(lam*conj lam) at h
  change lam*g⁻¹=conj g*(conj lam)⁻¹*D⁻¹
  field_simp [hg,hlc,hD]
  linear_combination -h

private theorem ppavNegativeNormalized_eq_dual (U:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (r:Fin 6) (i:Fin 10) (v:PV) :
    ppavNegativeNormalized U r i v =
      conj (d5RectRepresentative (d5NodePointB r) (ppavMetricDualRow U r (d5NodePointB r)) v i) := by
  rw [ppavNegativeNormalized,ppavNegativeGauge_eq_conj,d5RectRepresentative,ppavMetricDualRow_apply]
  simp only [map_mul,map_inv₀,Complex.conj_conj,Complex.conj_ofReal]
  ring

private def ppavNegativeDegrees (i:Fin 10) : Fin 3→ℤ :=
  fun j=>if j=d5ProbeDir (d5BlockLabel i) then -(d5RectDegree (d5BlockLabel i)) else 0

private def ppavNegativeShift (r:Fin 6) (i:Fin 10) : Fin 3→ℂ :=
  fun j=>4*(Real.pi:ℂ)*Complex.I*d5RectGaugeWeight (d5BlockLabel i) (d5NodePointB r) j

private theorem ppavNegativeNormalized_periods (U:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (hU:∀ (v:PV) (l:Lattice),U (v+ppavZCoord l.val)*ppavJ6 l=ppavJE10 l v*U v)
    (r:Fin 6) (i:Fin 10) :
    d5RectPeriods (ppavNegativeDegrees i) (ppavNegativeNormalized U r i) := by
  have hPos:=ppavMetricDualRow_deck U hU r (d5NodePointB r)
  constructor
  · intro j v
    rw [ppavNegativeNormalized_eq_dual,ppavNegativeNormalized_eq_dual,
      d5RectRepresentative_real_shift hPos]
  · intro j v
    rw [ppavNegativeNormalized_eq_dual,ppavNegativeNormalized_eq_dual,
      d5RectRepresentative_imag_shift hPos]
    by_cases h:j=d5ProbeDir (d5BlockLabel i)
    · simp [ppavNegativeDegrees,h,map_mul,ppavAxisPhase_conj]
    · simp [ppavNegativeDegrees,h,d5AxisPhase]

private theorem ppavRectGauge_smooth (n:Fin 6) (p:PV) :
    ContDiff ℝ ∞ (d5RectGauge n p) := by
  rw [d5RectGauge_as_exp]
  apply ContDiff.cexp
  unfold d5RectExponent
  exact (contDiff_const.mul ((d5RectYLinear (d5ProbeDir n)).contDiff.pow 2)).add
    (contDiff_const.mul (ContDiff.sum fun j _=>contDiff_const.mul (d5RectYLinear j).contDiff))

private theorem ppavNegativeGauge_smooth (r:Fin 6) (i:Fin 10) :
    ContDiff ℝ ∞ (ppavNegativeGauge r i) :=
  (d5FlatNodeGauge_smooth r _).mul ((ppavRectGauge_smooth _ _).inv fun v=>d5RectGauge_ne _ _ v)

private theorem ppavNegativeNormalized_smooth (U:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (hU:∀ a b,ContDiff ℝ ∞ (fun v=>U v a b)) (r:Fin 6) (i:Fin 10) :
    ContDiff ℝ ∞ (ppavNegativeNormalized U r i) :=
  (ppavNegativeGauge_smooth r i).mul (hU i r)

private theorem ppavNegativeGauge_D (r:Fin 6) (i:Fin 10) (j:Fin 3) (v:PV) :
    d5RectD j (ppavNegativeGauge r i) v =
      -(2*(Real.pi:ℂ)*(ppavNegativeDegrees i j:ℂ)*(d5RectY v j:ℂ)+ppavNegativeShift r i j)*
        ppavNegativeGauge r i v := by
  let n:=d5BlockLabel i
  let g:=d5RectGauge n (d5NodePointB r)
  let lam:=d5FlatNodeGauge r (d5NodePointB r)
  have hg:∀ v:PV,g v≠0:=d5RectGauge_ne _ _
  have hN:∀ v:PV,ppavNegativeGauge r i v*g v=lam v := by
    intro v
    change lam v*(g v)⁻¹*g v=lam v
    rw [mul_assoc,inv_mul_cancel₀ (hg v),mul_one]
  have he:=d5RectD_mul j ((ppavNegativeGauge_smooth r i).differentiable (by simp) v)
    ((ppavRectGauge_smooth n (d5NodePointB r)).differentiable (by simp) v)
  rw [show (fun v=>ppavNegativeGauge r i v*g v)=lam from funext hN] at he
  have hlam:d5RectD j lam v=0 := by
    dsimp [lam]
    rw [d5FlatNodeGauge_D,sub_self,mul_zero,zero_mul]
  rw [hlam] at he
  have hV:d5RectD j g v =
    (2*(Real.pi:ℂ)*(ppavNegativeDegrees i j:ℂ)*(d5RectY v j:ℂ)+ppavNegativeShift r i j)*g v := by
    unfold g
    rw [d5RectGauge_D]
    unfold ppavNegativeDegrees ppavNegativeShift
    split_ifs <;> push_cast <;> ring
  rw [hV] at he
  apply mul_right_cancel₀ (hg v)
  linear_combination -he

private theorem ppavNegativeNormalized_D (U:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (r:Fin 6) (i:Fin 10) (j:Fin 3) (v:PV)
    (hU:DifferentiableAt ℝ (fun w=>U w i r) v) :
    d5RectD j (ppavNegativeNormalized U r i) v+
      (2*(Real.pi:ℂ)*(ppavNegativeDegrees i j:ℂ)*(d5RectY v j:ℂ)+ppavNegativeShift r i j)*
        ppavNegativeNormalized U r i v =
      ppavNegativeGauge r i v*d5RectD j (fun w=>U w i r) v := by
  unfold ppavNegativeNormalized
  rw [d5RectD_mul j ((ppavNegativeGauge_smooth r i).differentiable (by simp) v) hU,
    ppavNegativeGauge_D]
  ring

local notation "Z₀" => bundleEndDolbeaultClosed d5CentralLatticeSubmodule (ppavWitnessBundle 3 (le_refl 3)) 0 0

private def ppavCentralNegativeNormalized (z:Z₀) (r:Fin 6) (i:Fin 10) (j:Fin 3) :
    ppavFixedRectSections (ppavNegativeDegrees i) :=
  ⟨ppavNegativeNormalized (ppavCentralNegativeOneForm z j) r i,
    ppavNegativeNormalized_smooth _ (ppavCentralNegativeOneForm_smooth z j) r i,
    ppavNegativeNormalized_periods _ (ppavCentralNegativeOneForm_deck z j) r i⟩

private theorem ppavCentralNegativeNormalized_closed (z:Z₀) (r:Fin 6) (i:Fin 10) (j k:Fin 3) :
    ppavFixedRectD (ppavNegativeDegrees i) (ppavNegativeShift r i) j (ppavCentralNegativeNormalized z r i k)=
      ppavFixedRectD (ppavNegativeDegrees i) (ppavNegativeShift r i) k (ppavCentralNegativeNormalized z r i j) := by
  apply Subtype.ext
  funext v
  rw [ppavFixedRectD_apply,ppavFixedRectD_apply]
  change d5RectD j (ppavNegativeNormalized (ppavCentralNegativeOneForm z k) r i) v + _ * ppavNegativeNormalized (ppavCentralNegativeOneForm z k) r i v =
      d5RectD k (ppavNegativeNormalized (ppavCentralNegativeOneForm z j) r i) v + _ * ppavNegativeNormalized (ppavCentralNegativeOneForm z j) r i v
  rw [ppavNegativeNormalized_D _ r i j v ((ppavCentralNegativeOneForm_smooth z k i r).differentiable (by simp) v),
    ppavNegativeNormalized_D _ r i k v ((ppavCentralNegativeOneForm_smooth z j i r).differentiable (by simp) v)]
  exact congrArg (fun M:Matrix (Fin 10) (Fin 6) ℂ=>ppavNegativeGauge r i v*M i r)
    (ppavCentralNegativeOneForm_closed z j k v)



end ActualNegativeGauge

section FixedCharacterShift

local notation "PV" => AbelianCover 3

private def ppavFixedChar (d:Fin 3→ℤ) (j:Fin 3) (m:ℤ×ℤ) :
    ppavFixedRectSections d →ₗ[ℂ] ppavFixedRectSections d where
  toFun f:=⟨fun z=>d5RectCharacter j m z*f.val z,
    (d5RectCharacter_smooth j m).mul f.property.1,d5RectCharacter_preserves d j m f.property.2⟩
  map_add' f g:=by
    apply Subtype.ext
    funext z
    exact mul_add _ _ _
  map_smul' a f:=by
    apply Subtype.ext
    funext z
    change _*(a*f.val z)=a*(_*f.val z)
    ring

private theorem ppavFixedChar_inverse (d:Fin 3→ℤ) (j:Fin 3) (m:ℤ×ℤ)
    (f:ppavFixedRectSections d) :
    ppavFixedChar d j m (ppavFixedChar d j (-m) f)=f := by
  apply Subtype.ext
  funext z
  change d5RectCharacter j m z*(d5RectCharacter j (-m) z*f.val z)=f.val z
  rw [←mul_assoc,d5RectCharacter_inverse,one_mul]

private def ppavShiftWeight (b:Fin 3→ℂ) (j:Fin 3) (m:ℤ×ℤ) : Fin 3→ℂ :=
  fun k=>b k+(if k=j then d5DoubleModeLinear m else 0)

private theorem ppavFixedChar_D (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k:Fin 3) (m:ℤ×ℤ)
    (f:ppavFixedRectSections d) :
    ppavFixedRectD d b k (ppavFixedChar d j m f)=
      ppavFixedChar d j m (ppavFixedRectD d (ppavShiftWeight b j m) k f) := by
  apply Subtype.ext
  funext z
  exact d5RectCharacter_intertwines d (fun k _=>b k) j k m
    (f:=ppavRectLift f) (p:=0) (z:=z) (f.property.1.differentiable (by simp) z)

private theorem ppavFixedChar_injective (d:Fin 3→ℤ) (j:Fin 3) (m:ℤ×ℤ) :
    Function.Injective (ppavFixedChar d j m) := by
  intro f g h
  have hf:=ppavFixedChar_inverse d j (-m) f
  have hg:=ppavFixedChar_inverse d j (-m) g
  simp only [neg_neg] at hf hg
  rw [←hf,←hg,h]

private theorem ppavFixedChar_closed (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3) (m:ℤ×ℤ)
    (u:Fin 3→ppavFixedRectSections d)
    (hu:∀ i k,ppavFixedRectD d b i (u k)=ppavFixedRectD d b k (u i)) :
    ∀ i k,ppavFixedRectD d (ppavShiftWeight b j m) i (ppavFixedChar d j (-m) (u k))=
      ppavFixedRectD d (ppavShiftWeight b j m) k (ppavFixedChar d j (-m) (u i)) := by
  intro i k
  apply ppavFixedChar_injective d j m
  rw [←ppavFixedChar_D,←ppavFixedChar_D,ppavFixedChar_inverse,ppavFixedChar_inverse,hu]

private theorem ppavFixedChar_exact (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3) (m:ℤ×ℤ)
    (u:Fin 3→ppavFixedRectSections d)
    (h:∃ w:ppavFixedRectSections d,∀ k,ppavFixedRectD d (ppavShiftWeight b j m) k w=
      ppavFixedChar d j (-m) (u k)) :
    ∃ w:ppavFixedRectSections d,∀ k,ppavFixedRectD d b k w=u k := by
  obtain ⟨w,hw⟩:=h
  refine ⟨ppavFixedChar d j m w,fun k=>?_⟩
  rw [ppavFixedChar_D,hw,ppavFixedChar_inverse]

private theorem ppavShiftWeight_other (b:Fin 3→ℂ) (j k:Fin 3) (m:ℤ×ℤ)
    (h:k≠j) : ppavShiftWeight b j m k=b k := by simp [ppavShiftWeight,h]

private theorem ppavShiftWeight_self (b:Fin 3→ℂ) (j:Fin 3) (m:ℤ×ℤ) :
    ppavShiftWeight b j m j=b j+d5DoubleModeLinear m := by simp [ppavShiftWeight]

/-- The full two transverse shifts can be reduced independently to the
nearest integral Fourier characters without changing exactness. -/
private theorem ppavFixedRect_transverse_reduce (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (_j k l:Fin 3) (hkl:k≠l) (hk:d k=0) (hl:d l=0)
    (u:Fin 3→ppavFixedRectSections d)
    (hu:∀ i q,ppavFixedRectD d b i (u q)=ppavFixedRectD d b q (u i))
    (hres:∀ mk ml:ℤ×ℤ,
      let b':=ppavShiftWeight (ppavShiftWeight b k mk) l ml
      b' k=0→b' l=0→
      ∃ w:ppavFixedRectSections d,∀ i,ppavFixedRectD d b' i w=
        ppavFixedChar d l (-ml) (ppavFixedChar d k (-mk) (u i))) :
    ∃ w:ppavFixedRectSections d,∀ i,ppavFixedRectD d b i w=u i := by
  obtain ⟨mk,hmk⟩:=d5FlatCharacter_small (b k)
  obtain ⟨ml,hml⟩:=d5FlatCharacter_small (b l)
  let b₁:=ppavShiftWeight b k mk
  let b₂:=ppavShiftWeight b₁ l ml
  let u₁ i:=ppavFixedChar d k (-mk) (u i)
  let u₂ i:=ppavFixedChar d l (-ml) (u₁ i)
  have hc₁:=ppavFixedChar_closed d b k mk u hu
  have hc₂:=ppavFixedChar_closed d b₁ l ml u₁ hc₁
  apply ppavFixedChar_exact d b k mk u
  apply ppavFixedChar_exact d b₁ l ml u₁
  have hbK : ‖b₂ k‖<3*Real.pi/2 := by
    change ‖ppavShiftWeight b₁ l ml k‖<_
    rw [ppavShiftWeight_other _ _ _ _ hkl]
    change ‖ppavShiftWeight b k mk k‖<_
    rw [ppavShiftWeight_self,add_comm]
    exact hmk
  have hbL : ‖b₂ l‖<3*Real.pi/2 := by
    change ‖ppavShiftWeight b₁ l ml l‖<_
    rw [ppavShiftWeight_self]
    change ‖ppavShiftWeight b k mk l+d5DoubleModeLinear ml‖<_
    rw [ppavShiftWeight_other _ _ _ _ (Ne.symm hkl),add_comm]
    exact hml
  by_cases hK:b₂ k=0
  · by_cases hL:b₂ l=0
    · exact hres mk ml hK hL
    · exact ppavFixedRect_flat_nonzero_exact d b₂ l hl hbL hL u₂ hc₂
  · exact ppavFixedRect_flat_nonzero_exact d b₂ k hk hbK hK u₂ hc₂



private theorem ppavFixedRectD_kernel_negative (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j:Fin 3)
    (hd:d j<0) (f:ppavFixedRectSections d) (h:ppavFixedRectD d b j f=0) : f=0 := by
  apply Subtype.ext
  funext z
  let F:=fun q:ℝ×ℝ=>f.val (d5AxisInsert j z q)
  have hD:d5AxisTwistedDolbeault (d j) (b j) F=0 := by
    have he:=d5RectFamilyD_slice d (fun i _=>b i) j (f:=ppavRectLift f)
      (p:=0) (z:=z) f.property.1
    change d5AxisTwistedDolbeault (d j) (b j) F=
      fun q=>(ppavFixedRectD d b j f).val (d5AxisInsert j z q) at he
    rw [he,h]
    rfl
  have hF:=ppavNegativeAxis_kernel_zero hd (b j)
    (d5RectFlatSlice_smooth (f:=ppavRectLift f) (p:=0) f.property.1 j z)
    (d5RectPeriods_slice f.property.2 j z) hD
  have hz:=congrFun hF (d5AxisPair j z)
  change f.val (d5AxisInsert j z (d5AxisPair j z))=0 at hz
  change f.val z=0
  simpa only [d5AxisInsert_pair] using hz

private theorem ppavFixedRectP_commD (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k:Fin 3)
    (hj:d j=0) (h:k≠j) (f:ppavFixedRectSections d) :
    ppavFixedRectP d j hj (ppavFixedRectD d b k f)=
      ppavFixedRectD d b k (ppavFixedRectP d j hj f) := by
  apply Subtype.ext
  funext v
  exact d5RectFlatProject_commD isOpen_univ d (fun j _=>b j) j k h
    (ppavRectCoeff_const (b k)) (ppavRectLift_flat f j hj) (x:=(0,v)) (Set.mem_univ _)

/-- In the genuine negative-degree complex, every closed one's component
along a flat transverse axis is already a derivative in that axis.
No assertion about the active Gaussian moments is needed here. -/
private theorem ppavFixedRect_negative_transverse_derivative (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (j k:Fin 3) (hjk:j≠k) (hdj:d j<0) (hdk:d k=0)
    (u:Fin 3→ppavFixedRectSections d)
    (hu:∀ i q,ppavFixedRectD d b i (u q)=ppavFixedRectD d b q (u i)) :
    ∃ w:ppavFixedRectSections d,ppavFixedRectD d b k w=u k := by
  obtain ⟨m,hm⟩:=d5FlatCharacter_small (b k)
  let b':=ppavShiftWeight b k m
  let u' i:=ppavFixedChar d k (-m) (u i)
  have hb:‖b' k‖<3*Real.pi/2 := by
    change ‖ppavShiftWeight b k m k‖<_
    rw [ppavShiftWeight_self,add_comm]
    exact hm
  have hc:=ppavFixedChar_closed d b k m u hu
  have he : ∃ w:ppavFixedRectSections d,ppavFixedRectD d b' k w=u' k := by
    by_cases h:b' k=0
    · have hz:ppavFixedRectD d b' j (ppavFixedRectP d k hdk (u' k))=0 := by
        rw [←ppavFixedRectP_commD d b' k j hdk hjk,hc j k]
        have hp:ppavFixedRectP d k hdk (ppavFixedRectD d b' k (u' j))=0 := by
          have h₁:ppavFixedRectD d b' k (ppavFixedRectS d k hdk (b' k) hb (ppavFixedRectD d b' k (u' j)))=
              ppavFixedRectD d b' k (u' j)-ppavFixedRectP d k hdk (ppavFixedRectD d b' k (u' j)):=
            (ppavFixedRect_flat_inverse d b' k hdk hb _).1
          rw [(ppavFixedRect_flat_inverse d b' k hdk hb _).2,map_sub,ppavFixedRectP_onMean,h,zero_smul,sub_zero] at h₁
          exact sub_eq_self.mp h₁.symm
        exact hp
      have hP:=ppavFixedRectD_kernel_negative d b' j hdj _ hz
      exact ⟨ppavFixedRectS d k hdk (b' k) hb (u' k),by
        rw [(ppavFixedRect_flat_inverse d b' k hdk hb _).1,hP,sub_zero]⟩
    · obtain ⟨w,hw⟩:=ppavFixedRect_flat_nonzero_exact d b' k hdk hb h u' hc
      exact ⟨w,hw k⟩
  obtain ⟨w,hw⟩:=he
  refine ⟨ppavFixedChar d k m w,?_⟩
  rw [ppavFixedChar_D,hw,ppavFixedChar_inverse]

end FixedCharacterShift

section RectangularTraceMean

local notation "PV" => AbelianCover 3
local notation "M₀" => ppavFixedRectSections (0:Fin 3→ℤ)
local notation "P" => fun j:Fin 3=>ppavFixedRectP (0:Fin 3→ℤ) j rfl
local notation "D" => fun j:Fin 3=>ppavFixedRectD (0:Fin 3→ℤ) (0:Fin 3→ℂ) j
private theorem ppavZeroShiftSmall : ‖(0:ℂ)‖<3*Real.pi/2 := by
  rw [norm_zero]; positivity

local notation "S" => fun j:Fin 3=>ppavFixedRectS (0:Fin 3→ℤ) j rfl 0 ppavZeroShiftSmall

set_option maxHeartbeats 800000 in
private theorem ppavTraceP_D_same (j:Fin 3) (f:M₀) :
    P j (D j f)=0 := by
  have h₁: D j (S j (D j f))=D j f-P j (D j f):=
    (ppavFixedRect_flat_inverse (0:Fin 3→ℤ) (0:Fin 3→ℂ) j rfl ppavZeroShiftSmall (D j f)).1
  have h₂: S j (D j f)=f-P j f:=
    (ppavFixedRect_flat_inverse (0:Fin 3→ℤ) (0:Fin 3→ℂ) j rfl ppavZeroShiftSmall f).2
  have h₃:D j (P j f)=0:=by
    rw [ppavFixedRectP_onMean]
    simp
  rw [h₂,map_sub,h₃,sub_zero] at h₁
  exact sub_eq_self.mp h₁.symm

private theorem ppavTraceP_D_other (j k:Fin 3) (h:k≠j) (f:M₀) :
    P j (D k f)=D k (P j f) := by
  apply Subtype.ext
  funext z
  exact d5RectFlatProject_commD isOpen_univ (0:Fin 3→ℤ) (fun _ _=>0) j k h
    (ppavRectCoeff_const 0) (ppavRectLift_flat f j rfl) (x:=(0,z)) (Set.mem_univ _)

private def ppavTraceConst (a:ℂ) : M₀ :=
  ⟨fun _=>a,contDiff_const,by constructor <;> intro j z <;> simp [d5AxisPhase]⟩

private def ppavTraceMean (j k l:Fin 3) : M₀→ₗ[ℂ]ℂ where
  toFun f := (P j (P l (P k f))).val 0
  map_add' f g:=by rw [map_add,map_add,map_add];rfl
  map_smul' a f:=by rw [map_smul,map_smul,map_smul];rfl

private theorem ppavTraceMean_D (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (i:Fin 3) (f:M₀) :
    ppavTraceMean j k l (D i f)=0 := by
  change (P j (P l (P k (D i f)))).val 0=0
  have hi:i=j∨i=k∨i=l:=by omega
  rcases hi with hi|hi|hi
  · subst i
    rw [ppavTraceP_D_other k j hjk,ppavTraceP_D_other l j hjl,ppavTraceP_D_same]
    rfl
  · subst i
    rw [ppavTraceP_D_same,map_zero,map_zero];rfl
  · subst i
    rw [ppavTraceP_D_other k l (Ne.symm hkl),ppavTraceP_D_same,map_zero];rfl

private theorem ppavTraceMean_allMean (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (f:M₀) :
    P j (P l (P k f))=ppavTraceConst (ppavTraceMean j k l f) := by
  let g:=P j (P l (P k f))
  have A:ppavFixedRectIndep j g:=ppavFixedRectP_indep _ _ _ _
  have B:ppavFixedRectIndep k g:=
    ppavFixedRectP_keep_indep _ j k rfl hjk _ (ppavFixedRectP_keep_indep _ l k rfl (Ne.symm hkl) _ (ppavFixedRectP_indep _ _ _ _))
  have C:ppavFixedRectIndep l g:=
    ppavFixedRectP_keep_indep _ j l rfl hjl _ (ppavFixedRectP_indep _ _ _ _)
  apply Subtype.ext
  funext z
  change g.val z=g.val 0
  rw [ppavFixedRect_toAxis j k l hjk hjl hkl B C z,A]

private theorem ppavTraceMean_const (j k l:Fin 3) (a:ℂ) :
    ppavTraceMean j k l (ppavTraceConst a)=a := by
  have H (i:Fin 3):P i (ppavTraceConst a)=ppavTraceConst a := by
    apply Subtype.ext
    funext z
    exact d5FlatScalarMean_const a
  change (P j (P l (P k (ppavTraceConst a)))).val 0=a
  rw [H,H,H]
  rfl

private def ppavTraceTranslate (q:PV) : M₀→ₗ[ℂ]M₀ where
  toFun f:=⟨fun z=>f.val (z+q),f.property.1.comp (contDiff_id.add contDiff_const),by
    constructor
    · intro j z
      change f.val ((z+Pi.single j (2:ℂ))+q)=f.val (z+q)
      rw [add_right_comm,f.property.2.1]
    · intro j z
      change f.val ((z+Pi.single j (2*Complex.I))+q)=d5AxisPhase 0 (d5RectX z j)*f.val (z+q)
      rw [add_right_comm,f.property.2.2]
      simp [d5AxisPhase]⟩
  map_add' f g:=rfl
  map_smul' a f:=rfl

private theorem ppavTraceTranslate_D (q:PV) (i:Fin 3) (f:M₀) :
    D i (ppavTraceTranslate q f)=ppavTraceTranslate q (D i f) := by
  apply Subtype.ext
  funext z
  change d5RectD i (fun z=>f.val (z+q)) z+_ * _ = d5RectD i f.val (z+q)+_ * _
  rw [←d5RectD_translate i f.val z q (f.property.1.differentiable (by simp) (z+q))]
  simp

private theorem ppavTraceMean_translate (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (q:PV) (f:M₀) :
    ppavTraceMean j k l (ppavTraceTranslate q f)=ppavTraceMean j k l f := by
  have h (i:Fin 3) (x:M₀): D i (S i x)=x-P i x:=
    (ppavFixedRect_flat_inverse (0:Fin 3→ℤ) (0:Fin 3→ℂ) i rfl ppavZeroShiftSmall x).1
  have he:f=D k (S k f)+D l (S l (P k f))+D j (S j (P l (P k f)))+
      P j (P l (P k f)) := by rw [h,h,h];abel
  nth_rw 1 [he]
  simp only [map_add,←ppavTraceTranslate_D,ppavTraceMean_D _ _ _ hjk hjl hkl,zero_add]
  rw [ppavTraceMean_allMean j k l hjk hjl hkl f]
  exact ppavTraceMean_const _ _ _ _


end RectangularTraceMean

section DeckInvariantPositiveFibers
set_option quotPrecheck false

local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice

/-- A semilinear specialization of an actual free rank-one local
coefficient module is a line, including the possibility of zero. -/
private theorem ppavFiberLine {R M X:Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module ℂ X] {φ:R→+*ℂ} (E:M≃ₗ[R]R) (F:M→ₛₗ[φ]X)
    (x y:M) (hy:F y≠0) : ∃ c:ℂ,F x=c • F y := by
  let e:=E.symm 1
  have h (u:M):u=E u • e := by
    apply E.injective
    simp [e]
  have he (u:M):F u=φ (E u) • F e:=by nth_rw 1 [h u];exact map_smulₛₗ F _ _
  have hny:φ (E y)≠0 := by
    intro h0
    apply hy
    rw [he,h0,zero_smul]
  refine ⟨φ (E x)*(φ (E y))⁻¹,?_⟩
  rw [he x,he y,smul_smul,mul_assoc,inv_mul_cancel₀ hny,mul_one]

private theorem ppavFiberZeroOrLine {R M X:Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module ℂ X] {φ:R→+*ℂ}
    (F:M→ₛₗ[φ]X) (x:M) [Subsingleton M] : F x=0 := by
  rw [Subsingleton.elim x 0,map_zero]


set_option maxHeartbeats 1200000 in
private theorem ppavActualPositive4_fibers (n:Fin 6) (p:PV) (k l:Fin 3)
    (hk:d5ProbeDir n≠k) (hl:d5ProbeDir n≠l) (hkl:k≠l)
    (hk₀:d5RectBlockDegree n k=0) (hl₀:d5RectBlockDegree n l=0)
    (b:Fin 3→PV→ℂ) (mk ml:ℤ×ℤ) (U:Set PV) (hU:IsOpen U) (hp:p∈U)
    (hb:∀ i,d5CoeffSmooth U (b i)) (hd:d5RectDegree n=4)
    (hk':(d5BlockShiftWeight b k l mk ml) k p=0) (hl':(d5BlockShiftWeight b k l mk ml) l p=0)
    (x y:↥(d5FixedSubmodule (d5GaussianDeckMean (d5RectHalfScalar p) (fun L=>d5RectGermDeck n L p))))
    (hx:∀ i,d5RectValue (d5RectBlockDegree n) p (d5RectGermD (d5RectBlockDegree n) b i p U hU hp (hb i) x.val)=0)
    (hy:∀ i,d5RectValue (d5RectBlockDegree n) p (d5RectGermD (d5RectBlockDegree n) b i p U hU hp (hb i) y.val)=0) :
    (d5BlockSign n k l mk ml (d5RealPair k l hkl)≠1→d5RectValue (d5RectBlockDegree n) p x.val=0) ∧
      (d5RectValue (d5RectBlockDegree n) p y.val≠0→∃ a:ℂ,d5RectValue (d5RectBlockDegree n) p x.val=a • d5RectValue (d5RectBlockDegree n) p y.val) := by
  obtain ⟨u,hu⟩:=d5ActualSmallFixedFiberLift4 n p k l hk hl hkl hk₀ hl₀ b mk ml U hU hp hb hd hk' hl' x hx
  obtain ⟨v,hv⟩:=d5ActualSmallFixedFiberLift4 n p k l hk hl hkl hk₀ hl₀ b mk ml U hU hp hb hd hk' hl' y hy
  let M₂:=d5RectDoubleFixed (d5RectBlockDegree n) p k l hk₀ hl₀
  let : AddCommGroup ↥M₂ := Submodule.addCommGroup M₂
  let : Module (d5CoeffGerm p) ↥M₂ := Submodule.module M₂
  let K:=LinearMap.ker (d5RectDoubleGermD (d5RectBlockDegree n) (d5BlockShiftWeight b k l mk ml) p
    (d5ProbeDir n) k l hk₀ hl₀ hk hl U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n)))
  let : AddCommGroup ↥K := Submodule.addCommGroup K
  let : Module (d5CoeffGerm p) ↥K := Submodule.module K
  let J:=d5PositiveKernelCharacterInclusion (d5RectBlockDegree n) b p (d5ProbeDir n) k l hk₀ hl₀ hk hl mk ml U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n))
  let Q:=d5GaussianDeckMean (d5RectHalfScalar p) (d5RectSmallKernelDeck n p k l hk hl hk₀ hl₀ b mk ml U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n)))
  let F:=d5FiberMapFixed p ((d5RectFiberMap (d5RectBlockDegree n) p).comp J) Q
  change F u=d5RectValue (d5RectBlockDegree n) p x.val at hu
  change F v=d5RectValue (d5RectBlockDegree n) p y.val at hv
  rw [←hu,←hv]
  constructor
  · intro hs
    let :=d5ActualFixedZero4 n p k l hk hl hkl hk₀ hl₀ b mk ml U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n)) hd hs
    exact ppavFiberZeroOrLine F u
  · intro h
    by_cases hs:d5BlockSign n k l mk ml (d5RealPair k l hkl)=1
    · exact ppavFiberLine (d5ActualFixedLine4 n p k l hk hl hkl hk₀ hl₀ b mk ml U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n)) hd hs) F u v h
    · let :=d5ActualFixedZero4 n p k l hk hl hkl hk₀ hl₀ b mk ml U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n)) hd hs
      exact (h (ppavFiberZeroOrLine F v)).elim

set_option maxHeartbeats 2400000 in
private theorem ppavActualPositive2_fibers (n:Fin 6) (p:PV) (k l:Fin 3)
    (hk:d5ProbeDir n≠k) (hl:d5ProbeDir n≠l) (hkl:k≠l)
    (hk₀:d5RectBlockDegree n k=0) (hl₀:d5RectBlockDegree n l=0)
    (b:Fin 3→PV→ℂ) (mk ml:ℤ×ℤ) (U:Set PV) (hU:IsOpen U) (hp:p∈U)
    (hb:∀ i,d5CoeffSmooth U (b i)) (hd:d5RectDegree n=2)
    (hk':(d5BlockShiftWeight b k l mk ml) k p=0) (hl':(d5BlockShiftWeight b k l mk ml) l p=0)
    (x y:↥(d5FixedSubmodule (d5GaussianDeckMean (d5RectHalfScalar p) (fun L=>d5RectPairDeck n L p))))
    (hx:∀ i,d5RectPairValue n p (d5PairMap (d5RectGermD (d5RectBlockDegree n) b i p U hU hp (hb i)) x.val)=0)
    (hy:∀ i,d5RectPairValue n p (d5PairMap (d5RectGermD (d5RectBlockDegree n) b i p U hU hp (hb i)) y.val)=0) :
    (d5BlockSign n k l mk ml (d5RealPair k l hkl)≠1→d5RectPairValue n p x.val=0) ∧
      (d5RectPairValue n p y.val≠0→∃ a:ℂ,d5RectPairValue n p x.val=a • d5RectPairValue n p y.val) := by
  obtain ⟨u,hu⟩:=d5ActualSmallFixedFiberLift2 n p k l hk hl hkl hk₀ hl₀ b mk ml U hU hp hb hd hk' hl' x hx
  obtain ⟨v,hv⟩:=d5ActualSmallFixedFiberLift2 n p k l hk hl hkl hk₀ hl₀ b mk ml U hU hp hb hd hk' hl' y hy
  let M₂:=d5RectDoubleFixed (d5RectBlockDegree n) p k l hk₀ hl₀
  let : AddCommGroup ↥M₂ := Submodule.addCommGroup M₂
  let : Module (d5CoeffGerm p) ↥M₂ := Submodule.module M₂
  let K:=LinearMap.ker (d5RectDoubleGermD (d5RectBlockDegree n) (d5BlockShiftWeight b k l mk ml) p
    (d5ProbeDir n) k l hk₀ hl₀ hk hl U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n)))
  let : AddCommGroup ↥K := Submodule.addCommGroup K
  let : Module (d5CoeffGerm p) ↥K := Submodule.module K
  let J:=d5PositiveKernelCharacterInclusion (d5RectBlockDegree n) b p (d5ProbeDir n) k l hk₀ hl₀ hk hl mk ml U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n))
  let Q:=d5GaussianDeckMean (d5RectHalfScalar p) (d5ActualSmallPairDeck n p k l hk hl hk₀ hl₀ b mk ml U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n)))
  let F : ↥(d5FixedSubmodule Q)→ₛₗ[d5CoeffValue p]((PV→ℂ)×(PV→ℂ)) :=
    {toFun:=fun x=>d5RectPairValue n p (d5DuplicateMap J x.val)
     map_add':=fun x y=>by
       change d5RectPairValue n p (d5DuplicateMap J (x.val+y.val))=_
       rw [map_add]
       exact Prod.ext (d5RectValue_add _ _ _ _) (d5RectValue_add _ _ _ _)
     map_smul':=fun a x=>by
       change d5RectPairValue n p (d5DuplicateMap J (a • x.val))=_
       rw [map_smul]
       exact Prod.ext (d5RectValue_smul _ _ _ _) (d5RectValue_smul _ _ _ _)}
  change F u=d5RectPairValue n p x.val at hu
  change F v=d5RectPairValue n p y.val at hv
  rw [←hu,←hv]
  constructor
  · intro hs
    let :=d5ActualFixedZero2 n p k l hk hl hkl hk₀ hl₀ b mk ml U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n)) hd hs
    exact ppavFiberZeroOrLine F u
  · intro h
    by_cases hs:d5BlockSign n k l mk ml (d5RealPair k l hkl)=1
    · exact ppavFiberLine (d5ActualFixedLine2 n p k l hk hl hkl hk₀ hl₀ b mk ml U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n)) hd hs) F u v h
    · let :=d5ActualFixedZero2 n p k l hk hl hkl hk₀ hl₀ b mk ml U hU hp (d5BlockShiftWeight_smooth b k l mk ml hb (d5ProbeDir n)) hd hs
      exact (h (ppavFiberZeroOrLine F v)).elim

end DeckInvariantPositiveFibers

section RectangularDualPairing

local notation "PV" => AbelianCover 3
local notation "M₀" => ppavFixedRectSections (0:Fin 3→ℤ)

private def ppavTraceProduct (d:Fin 3→ℤ)
    (h:ppavFixedRectSections (-d)) (u:ppavFixedRectSections d) : M₀ :=
  ⟨fun v=>h.val v*u.val v,h.property.1.mul u.property.1,by
    constructor
    · intro j v
      change h.val (v+Pi.single j (2:ℂ))*u.val (v+Pi.single j (2:ℂ))=_
      rw [h.property.2.1,u.property.2.1]
    · intro j v
      change h.val (v+Pi.single j (2*Complex.I))*u.val (v+Pi.single j (2*Complex.I))=_
      rw [h.property.2.2,u.property.2.2]
      simp only [Pi.neg_apply,Pi.zero_apply]
      rw [mul_mul_mul_comm,d5AxisPhase_add,neg_add_cancel]⟩

private theorem ppavTraceProduct_D (d:Fin 3→ℤ) (b:Fin 3→ℂ) (i:Fin 3)
    (h:ppavFixedRectSections (-d)) (u:ppavFixedRectSections d) :
    ppavFixedRectD 0 0 i (ppavTraceProduct d h u)=
      ppavTraceProduct d (ppavFixedRectD (-d) (-b) i h) u+
      ppavTraceProduct d h (ppavFixedRectD d b i u) := by
  apply Subtype.ext
  funext v
  rw [ppavFixedRectD_apply]
  change d5RectD i (fun v=>h.val v*u.val v) v+_ * _=
    (ppavFixedRectD (-d) (-b) i h).val v*u.val v+
      h.val v*(ppavFixedRectD d b i u).val v
  rw [d5RectD_mul i (h.property.1.differentiable (by simp) v) (u.property.1.differentiable (by simp) v),
    ppavFixedRectD_apply,ppavFixedRectD_apply]
  simp only [Pi.zero_apply,Pi.neg_apply,Int.cast_zero,Int.cast_neg,mul_zero,zero_mul,add_zero]
  ring

private theorem ppavTraceProduct_boundary (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (i:Fin 3)
    (h:ppavFixedRectSections (-d)) (hh:ppavFixedRectD (-d) (-b) i h=0)
    (w:ppavFixedRectSections d) :
    ppavTraceMean j k l (ppavTraceProduct d h (ppavFixedRectD d b i w))=0 := by
  have e:=ppavTraceProduct_D d b i h w
  rw [hh,show ppavTraceProduct d 0 w=0 from by
    apply Subtype.ext;funext v;exact zero_mul _ ,zero_add] at e
  rw [←e]
  exact ppavTraceMean_D j k l hjk hjl hkl i _

private theorem ppavTraceProduct_mean (d:Fin 3→ℤ) (i:Fin 3) (hi:d i=0)
    (h:ppavFixedRectSections (-d)) (hh:ppavFixedRectIndep i h)
    (u:ppavFixedRectSections d) :
    ppavFixedRectP 0 i rfl (ppavTraceProduct d h u)=
      ppavTraceProduct d h (ppavFixedRectP d i hi u) := by
  apply Subtype.ext
  funext v
  change d5FlatScalarMean (fun q=>h.val (d5AxisInsert i v q)*u.val (d5AxisInsert i v q))=
    h.val v*d5FlatScalarMean (fun q=>u.val (d5AxisInsert i v q))
  simp_rw [hh v]
  exact d5FlatScalarMean_mul _ _

private theorem ppavAxisDual_traceMean (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hdj:d j<0)
    (hdk:d k=0) (hdl:d l=0) (hbk:b k=0) (hbl:b l=0)
    (r:Fin (-(d j)).toNat) (u:ppavFixedRectSections d) :
    ∃ h:ppavFixedRectSections (-d),
      (∀ i,ppavFixedRectD (-d) (-b) i h=0) ∧
      ppavTraceMean j k l (ppavTraceProduct d h u)=
        ppavNegativeAxisMoment (d j) (r.val:ℤ) (b j)
          (fun q=>(ppavFixedRectP d l hdl (ppavFixedRectP d k hdk u)).val (d5AxisInsert j 0 q)) := by
  let W:=ppavNegativeAxisDual hdj (r.val:ℤ) (b j)
  have hW:=ppavNegativeAxisDual_closed hdj (r.val:ℤ) (b j)
  have hd:∀ i,i≠j→(-d) i=0 := by
    intro i hi
    have he:i=k∨i=l:=by omega
    rcases he with h|h
    · subst i;simp [hdk]
    · subst i;simp [hdl]
  let h:=ppavFixedRectFromAxis (-d) j hd W hW.1 hW.2.1
  have hInd (i:Fin 3) (hi:j≠i):ppavFixedRectIndep i h:=
    ppavFixedRectFromAxis_indep _ _ _ hi hd W hW.1 hW.2.1
  refine ⟨h,?_,?_⟩
  · intro i
    by_cases hi:i=j
    · subst i
      apply Subtype.ext
      funext v
      rw [ppavFixedRectFromAxis_D]
      exact congrFun hW.2.2 _
    · rw [ppavFixedRectD_indep (-d) (-b) i (hd i hi) h (hInd i (Ne.symm hi))]
      have he:i=k∨i=l:=by omega
      rcases he with h'|h'
      · subst i;simp [hbk]
      · subst i;simp [hbl]
  · change (ppavFixedRectP 0 j rfl (ppavFixedRectP 0 l rfl (ppavFixedRectP 0 k rfl
      (ppavTraceProduct d h u)))).val 0=_
    rw [ppavTraceProduct_mean d k hdk h (hInd k hjk),ppavTraceProduct_mean d l hdl h (hInd l hjl)]
    let f:=ppavFixedRectP d l hdl (ppavFixedRectP d k hdk u)
    change d5FlatScalarMean (fun q=>W (d5AxisPair j (d5AxisInsert j 0 q))*f.val (d5AxisInsert j 0 q))=_
    simp_rw [d5AxisPair_insert]
    simpa only [d5FlatScalarMean,d5AxisCoeff,d5AxisPhase,Int.cast_zero,zero_mul,mul_zero,Complex.exp_zero,mul_one,one_mul,ppavRectLift,W,f] using ppavNegativeAxis_trace_pairing hdj (r.val:ℤ) (b j)
      (d5RectFlatSlice_smooth (f:=ppavRectLift f) (p:=0) f.property.1 j 0)
      (d5RectPeriods_slice f.property.2 j 0)



private theorem ppavDoubleModeLinear_neg (m:ℤ×ℤ) :
    d5DoubleModeLinear (-m)= -d5DoubleModeLinear m := by
  rcases m with ⟨m,n⟩
  simp [d5DoubleModeLinear]
  ring

private theorem ppavShiftWeight_neg (b:Fin 3→ℂ) (j:Fin 3) (m:ℤ×ℤ) :
    ppavShiftWeight (-b) j (-m)= -ppavShiftWeight b j m := by
  funext i
  by_cases h:i=j <;> simp [ppavShiftWeight,h,ppavDoubleModeLinear_neg,add_comm]

private theorem ppavTraceProduct_shift (d:Fin 3→ℤ) (j:Fin 3) (m:ℤ×ℤ)
    (h:ppavFixedRectSections (-d)) (u:ppavFixedRectSections d) :
    ppavTraceProduct d (ppavFixedChar (-d) j (-m) h) u=
      ppavTraceProduct d h (ppavFixedChar d j (-m) u) := by
  apply Subtype.ext
  funext v
  change (d5RectCharacter j (-m) v*h.val v)*u.val v=
    h.val v*(d5RectCharacter j (-m) v*u.val v)
  ring

/-- Negative fixed-fiber exactness follows from annihilation against every
genuine positive holomorphic dual on the resonant two-transverse shifts.
The active Gaussian moments are detected by the exact square-integral
identity, while nonresonant transverse modes have an explicit inverse. -/
private theorem ppavFixedRect_negative_exact_of_dual (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hdj:d j<0)
    (hdk:d k=0) (hdl:d l=0)
    (u:Fin 3→ppavFixedRectSections d)
    (hu:∀ i q,ppavFixedRectD d b i (u q)=ppavFixedRectD d b q (u i))
    (hdual:∀ mk ml:ℤ×ℤ,
      let b':=ppavShiftWeight (ppavShiftWeight b k mk) l ml
      b' k=0→b' l=0→
      ∀ h:ppavFixedRectSections (-d),(∀ i,ppavFixedRectD (-d) (-b) i h=0)→
        ppavTraceMean j k l (ppavTraceProduct d h (u j))=0) :
    ∃ w:ppavFixedRectSections d,∀ i,ppavFixedRectD d b i w=u i := by
  apply ppavFixedRect_transverse_reduce d b j k l hkl hdk hdl u hu
  intro mk ml b' bK bL
  let b₁:=ppavShiftWeight b k mk
  let b₂:=ppavShiftWeight b₁ l ml
  let u₁ i:=ppavFixedChar d k (-mk) (u i)
  let u₂ i:=ppavFixedChar d l (-ml) (u₁ i)
  have hc₁:=ppavFixedChar_closed d b k mk u hu
  have hc₂:=ppavFixedChar_closed d b₁ l ml u₁ hc₁
  apply ppavFixedRect_negative_exact d b₂ j k l hjk hjl hkl hdj hdk hdl bK bL u₂ hc₂
  intro r
  obtain ⟨H,hH,hm⟩:=ppavAxisDual_traceMean d b₂ j k l hjk hjl hkl hdj hdk hdl bK bL r (u₂ j)
  let H₁:=ppavFixedChar (-d) l (-ml) H
  let H₀:=ppavFixedChar (-d) k (-mk) H₁
  have hH₁ (i:Fin 3):ppavFixedRectD (-d) (-b₁) i H₁=0 := by
    change ppavFixedRectD (-d) (-b₁) i (ppavFixedChar (-d) l (-ml) H)=0
    rw [ppavFixedChar_D,ppavShiftWeight_neg]
    exact (congrArg (ppavFixedChar (-d) l (-ml)) (hH i)).trans (map_zero _)
  have hH₀ (i:Fin 3):ppavFixedRectD (-d) (-b) i H₀=0 := by
    change ppavFixedRectD (-d) (-b) i (ppavFixedChar (-d) k (-mk) H₁)=0
    rw [ppavFixedChar_D,ppavShiftWeight_neg,hH₁,map_zero]
  rw [←hm]
  have he:=hdual mk ml bK bL H₀ hH₀
  change ppavTraceMean j k l (ppavTraceProduct d (ppavFixedChar (-d) k (-mk)
    (ppavFixedChar (-d) l (-ml) H)) (u j))=0 at he
  rwa [ppavTraceProduct_shift,ppavTraceProduct_shift] at he

end RectangularDualPairing

section GenuineTracePairingEvaluation

local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M₀" => ppavFixedRectSections (0:Fin 3→ℤ)

private def ppavRectFiberSection (d:Fin 3→ℤ) (p:PV) :
    ↥(d5RectSectionGerm d p)→ₛₗ[d5CoeffValue p]ppavFixedRectSections d where
  toFun x:=⟨d5RectValue d p x,d5RectValue_regular d p x⟩
  map_add' x y:=Subtype.ext (d5RectValue_add d p x y)
  map_smul' a x:=Subtype.ext (d5RectValue_smul d p a x)

private def ppavRectLiftGerm (d:Fin 3→ℤ) (p:PV) (f:ppavFixedRectSections d) :
    ↥(d5RectSectionGerm d p) :=
  d5RectGermFromFamily d p isOpen_univ (Set.mem_univ p) (ppavRectLift f)
    (d5RectConstantFamily_OK d f.property.1 f.property.2)

private theorem ppavRectLiftGerm_value (d:Fin 3→ℤ) (p:PV) (f:ppavFixedRectSections d) :
    ppavRectFiberSection d p (ppavRectLiftGerm d p f)=f := rfl

private theorem ppavRectFiberSection_D (d:Fin 3→ℤ) (p:PV) (b:Fin 3→PV→ℂ)
    (U:Set PV) (hU:IsOpen U) (hp:p∈U) (hb:∀ i,d5CoeffSmooth U (b i))
    (i:Fin 3) (x:↥(d5RectSectionGerm d p)) :
    ppavRectFiberSection d p (d5RectGermD d b i p U hU hp (hb i) x)=
      ppavFixedRectD d (fun j=>b j p) i (ppavRectFiberSection d p x) := by
  apply Subtype.ext
  funext v
  exact d5RectValue_D d b i p U hU hp (hb i) x v

private def ppavTraceProductLinear (d:Fin 3→ℤ) (u:ppavFixedRectSections (-d)) :
    ppavFixedRectSections d→ₗ[ℂ]M₀ where
  toFun h:=ppavTraceProduct d u h
  map_add' x y:=by apply Subtype.ext;funext v;exact mul_add _ _ _
  map_smul' a x:=by
    apply Subtype.ext
    funext v
    change _*(a*x.val v)=a*(_*x.val v)
    ring

private def ppavTraceEval (d:Fin 3→ℤ) (p:PV) (j k l:Fin 3)
    (u:ppavFixedRectSections (-d)) :
    ↥(d5RectSectionGerm d p)→ₛₗ[d5CoeffValue p]ℂ :=
  ((ppavTraceMean j k l).comp (ppavTraceProductLinear d u)).comp (ppavRectFiberSection d p)

private theorem ppavTraceEval_average {M:Type} (p:PV) [AddCommGroup M] [Module (d5CoeffGerm p) M]
    (F:M→ₛₗ[d5CoeffValue p]ℂ) (T:LL→M→ₗ[d5CoeffGerm p]M)
    (hinv:∀ L x,F (T L x)=F x) (x:M) :
    F (d5GaussianDeckMean (d5RectHalfScalar p) T x)=F x := by
  have he (L:LL) (w:M):F (d5InvolutionMean (d5RectHalfScalar p) (T L) w)=F w:=by
    rw [d5InvolutionMean_apply,map_smulₛₗ,map_add,hinv,d5RectHalfScalar,d5RectValue_constScalar]
    change (1/2:ℂ)*(F w+F w)=F w
    ring
  rw [d5GaussianDeckMean,d5ThreeDeckMean]
  simp only [LinearMap.comp_apply,he]

private theorem ppavRectDeckScalar_unit (n:Fin 6) (L:LL) (v:PV) :
    conj (d5RectDeckScalar n L v)*d5RectDeckScalar n L v=1 := by
  have h:‖d5RectDeckScalar n L v‖=1 := by
    rw [d5RectDeckScalar_phase,norm_mul,d5RectDeckConstant_simple,d5AxisPhase_norm,mul_one]
    split <;> simp [norm_zpow]
  rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,h]
  norm_num

private theorem ppavRectPairDeck_sign_unit (a:ℤ) : conj ((-1:ℂ)^a)*(-1:ℂ)^a=1 := by
  rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,norm_zpow]
  simp

private theorem ppavTraceEval_deck4 (n:Fin 6) (p:PV) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (u:ppavFixedRectSections (-(d5RectBlockDegree n)))
    (hu:∀ (L:LL) v,d5RectDeckScalar n L v*conj (u.val (v+ppavZCoord L.val))=conj (u.val v))
    (L:LL) (x:d5BlockSection n p) :
    ppavTraceEval _ p j k l u (d5RectGermDeck n L p x)=ppavTraceEval _ p j k l u x := by
  have he:ppavTraceProduct (d5RectBlockDegree n) u
      (ppavRectFiberSection _ p (d5RectGermDeck n L p x))=
      ppavTraceTranslate (ppavZCoord L.val) (ppavTraceProduct _ u (ppavRectFiberSection _ p x)) := by
    apply Subtype.ext
    funext v
    change u.val v*d5RectValue _ p (d5RectGermDeck n L p x) v=
      u.val (v+ppavZCoord L.val)*d5RectValue _ p x (v+ppavZCoord L.val)
    rw [d5RectValue_deck]
    have h:=congrArg conj (hu L v)
    simp only [map_mul,Complex.conj_conj] at h
    rw [←h,mul_mul_mul_comm]
    rw [ppavRectDeckScalar_unit,one_mul]
  change ppavTraceMean j k l (ppavTraceProduct _ u
      (ppavRectFiberSection _ p (d5RectGermDeck n L p x)))=_
  rw [he,ppavTraceMean_translate j k l hjk hjl hkl]
  rfl


private theorem ppavRectPairDeck_value (n:Fin 6) (p:PV) (L:LL)
    (x:d5BlockSection n p×d5BlockSection n p) :
    d5RectPairValue n p (d5RectPairDeck n L p x)=
      d5RectPairDeckFun n L (d5RectValue (d5RectBlockDegree n) p x.1)
        (d5RectValue (d5RectBlockDegree n) p x.2) := by
  obtain ⟨f,hf,U,hU,hp,hF⟩:=x.1.property
  obtain ⟨g,hg,V,hV,hq,hG⟩:=x.2.property
  obtain ⟨h₁,h₂⟩:=d5ActualPairDeck_germ_repr n p L x f g hf hg
  apply Prod.ext <;> funext v
  · change d5GermValue p (d5RectPairDeck n L p x).1.val v=_
    rw [h₁]
    unfold d5RectValue
    rw [←hf,←hg]
    rfl
  · change d5GermValue p (d5RectPairDeck n L p x).2.val v=_
    rw [h₂]
    unfold d5RectValue
    rw [←hf,←hg]
    rfl

private def ppavTraceEvalPair (n:Fin 6) (p:PV) (j k l:Fin 3)
    (u₁ u₂:ppavFixedRectSections (-(d5RectBlockDegree n))) :
    (d5BlockSection n p×d5BlockSection n p)→ₛₗ[d5CoeffValue p]ℂ :=
  (ppavTraceEval (d5RectBlockDegree n) p j k l u₁).comp (LinearMap.fst _ _ _)+
    (ppavTraceEval (d5RectBlockDegree n) p j k l u₂).comp (LinearMap.snd _ _ _)

private theorem ppavTraceEvalPair_deck (n:Fin 6) (p:PV) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (u₁ u₂:ppavFixedRectSections (-(d5RectBlockDegree n)))
    (hu:∀ L:LL,d5RectPairDeckFun n L (fun v=>conj (u₁.val v)) (fun v=>conj (u₂.val v))=
      ((fun v=>conj (u₁.val v)),(fun v=>conj (u₂.val v))))
    (L:LL) (x:d5BlockSection n p×d5BlockSection n p) :
    ppavTraceEvalPair n p j k l u₁ u₂ (d5RectPairDeck n L p x)=
      ppavTraceEvalPair n p j k l u₁ u₂ x := by
  let d:=d5RectBlockDegree n
  let F:=(ppavRectFiberSection d p (d5RectPairDeck n L p x).1)
  let G:=(ppavRectFiberSection d p (d5RectPairDeck n L p x).2)
  let f:=ppavRectFiberSection d p x.1
  let g:=ppavRectFiberSection d p x.2
  have he:ppavTraceProduct d u₁ F+ppavTraceProduct d u₂ G=
      ppavTraceTranslate (ppavZCoord L.val) (ppavTraceProduct d u₁ f+ppavTraceProduct d u₂ g) := by
    apply Subtype.ext
    funext v
    let a:=d5RectDeckScalar n L v
    let s:=(-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))
    let w:=v+ppavZCoord L.val
    have ha:conj a*a=1:=ppavRectDeckScalar_unit n L v
    have hs:conj s*s=1:=ppavRectPairDeck_sign_unit _
    have hf:=congrArg (fun z:(PV→ℂ)×(PV→ℂ)=>z.1 v) (ppavRectPairDeck_value n p L x)
    have hg:=congrArg (fun z:(PV→ℂ)×(PV→ℂ)=>z.2 v) (ppavRectPairDeck_value n p L x)
    have h₁:=congrArg (fun z:(PV→ℂ)×(PV→ℂ)=>conj (z.1 v)) (hu L)
    have h₂:=congrArg (fun z:(PV→ℂ)×(PV→ℂ)=>conj (z.2 v)) (hu L)
    by_cases h:ppavLatticeS L (d5ProbeDir n)%2=0
    · simp only [d5RectPairDeckFun,h,ite_true,d5RectPairValue,map_mul,Complex.conj_conj] at hf hg h₁ h₂
      change F.val v=a*f.val w at hf
      change G.val v=s*(a*g.val w) at hg
      change conj a*u₁.val w=u₁.val v at h₁
      change conj s*(conj a*u₂.val w)=u₂.val v at h₂
      change u₁.val v*F.val v+u₂.val v*G.val v=u₁.val w*f.val w+u₂.val w*g.val w
      rw [hf,hg,←h₁,←h₂]
      linear_combination (u₁.val w*f.val w+conj s*s*u₂.val w*g.val w)*ha+u₂.val w*g.val w*hs
    · simp only [d5RectPairDeckFun,h,ite_false,d5RectPairValue,map_mul,Complex.conj_conj] at hf hg h₁ h₂
      change F.val v=s*(a*g.val w) at hf
      change G.val v=a*f.val w at hg
      change conj s*(conj a*u₂.val w)=u₁.val v at h₁
      change conj a*u₁.val w=u₂.val v at h₂
      change u₁.val v*F.val v+u₂.val v*G.val v=u₁.val w*f.val w+u₂.val w*g.val w
      rw [hf,hg,←h₁,←h₂]
      linear_combination (u₁.val w*f.val w+conj s*s*u₂.val w*g.val w)*ha+u₂.val w*g.val w*hs
  change ppavTraceMean j k l (ppavTraceProduct d u₁ F)+ppavTraceMean j k l (ppavTraceProduct d u₂ G)=
    ppavTraceMean j k l (ppavTraceProduct d u₁ f)+ppavTraceMean j k l (ppavTraceProduct d u₂ g)
  rw [←map_add,←map_add,he,ppavTraceMean_translate j k l hjk hjl hkl]


end GenuineTracePairingEvaluation

section ActualBlockTrace

local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "Z₀" => bundleEndDolbeaultClosed d5CentralLatticeSubmodule (ppavWitnessBundle 3 (le_refl 3)) 0 0

private theorem ppavNegativeDegrees_eq (i:Fin 10) :
    ppavNegativeDegrees i= -d5RectBlockDegree (d5BlockLabel i) := by
  funext j
  by_cases h:j=d5ProbeDir (d5BlockLabel i) <;> simp [ppavNegativeDegrees,d5RectBlockDegree,h]

private theorem ppavNegativeShift_eq (r:Fin 6) (i:Fin 10) :
    ppavNegativeShift r i= -(fun j=>d5BlockWeight (d5BlockLabel i) j (d5NodePointB r)) := by
  funext j
  simp [ppavNegativeShift,d5BlockWeight]

private theorem ppavNegativeGauge_ne (r:Fin 6) (i:Fin 10) (v:PV) :
    ppavNegativeGauge r i v≠0 :=
  mul_ne_zero (d5FlatNodeGauge_nonzero _ _ _) (inv_ne_zero (d5RectGauge_ne _ _ _))

private def ppavGNormalized (r:Fin 6) (i:Fin 10) (v:PV) : ℂ :=
  d5CentralRowMult r i (d5NodePointB r,v)

private theorem ppavGNormalized_product (r:Fin 6) (i:Fin 10) (v:PV) :
    ppavNegativeGauge r i v*ppavGNormalized r i v=ppavG0 v r i := by
  unfold ppavNegativeGauge ppavGNormalized d5CentralRowMult
  field_simp [d5RectGauge_ne,d5FlatNodeGauge_nonzero]

private theorem ppavGNormalized_regular (r:Fin 6) (i:Fin 10) :
    ContDiff ℝ ∞ (ppavGNormalized r i) ∧ d5RectPeriods (d5RectBlockDegree (d5BlockLabel i)) (ppavGNormalized r i) := by
  refine ⟨d5CR_slice_smooth (d5CentralRowMult_cr r i) (Set.mem_univ (d5NodePointB r)),?_⟩
  change d5RectPeriods (d5RectBlockDegree (d5BlockLabel i)) (fun v=>d5CentralRowMult r i (d5NodePointB r,v))
  simpa only [mul_one] using d5CentralRowMult_periods r i (d5NodePointB r) (fun _=>1) (fun _ _=>rfl)

private def ppavGBlock (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) :
    ppavFixedRectSections (d5RectBlockDegree n) :=
  ⟨ppavGNormalized r i,(ppavGNormalized_regular r i).1,hi ▸ (ppavGNormalized_regular r i).2⟩

private theorem ppavGBlock_closed (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) (j:Fin 3) :
    ppavFixedRectD (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) j (ppavGBlock r n i hi)=0 := by
  apply Subtype.ext
  funext v
  have h:=d5RectD_mul j ((ppavNegativeGauge_smooth r i).differentiable (by simp) v)
    ((ppavGNormalized_regular r i).1.differentiable (by simp) v)
  rw [show (fun v=>ppavNegativeGauge r i v*ppavGNormalized r i v)=fun v=>ppavG0 v r i from
    funext (ppavGNormalized_product r i),ppavNegativeGauge_D,ppavNegativeDegrees_eq,ppavNegativeShift_eq,hi] at h
  have hg:d5RectD j (fun v=>ppavG0 v r i) v=0 :=
    congrArg (fun M:Matrix (Fin 6) (Fin 10) ℂ=>M r i)
      (ppavRectMatrixD_holo j ppavG0 v
        (fun a b=>(contDiff_ppavG0_entry a b).differentiable (by simp) v))
  rw [hg] at h
  change d5RectD j (ppavGNormalized r i) v+
    (2*(Real.pi:ℂ)*(d5RectBlockDegree n j:ℂ)*(d5RectY v j:ℂ)+d5BlockWeight n j (d5NodePointB r))*ppavGNormalized r i v=0
  apply mul_left_cancel₀ (ppavNegativeGauge_ne r i v)
  simp only [Pi.neg_apply,Int.cast_neg] at h
  rw [mul_zero]
  linear_combination -h

private def ppavUBlock (z:Z₀) (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) (j:Fin 3) :
    ppavFixedRectSections (-(d5RectBlockDegree n)) :=
  ⟨ppavNegativeNormalized (ppavCentralNegativeOneForm z j) r i,
    (ppavCentralNegativeNormalized z r i j).property.1,
    by rw [←hi,←ppavNegativeDegrees_eq]
       exact ppavNegativeNormalized_periods _ (ppavCentralNegativeOneForm_deck z j) r i⟩

private theorem ppavUBlock_closed (z:Z₀) (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n)
    (j k:Fin 3) :
    ppavFixedRectD (-(d5RectBlockDegree n)) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) j (ppavUBlock z r n i hi k)=
      ppavFixedRectD (-(d5RectBlockDegree n)) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) k (ppavUBlock z r n i hi j) := by
  apply Subtype.ext
  funext v
  have h:=congrArg (fun f:ppavFixedRectSections (ppavNegativeDegrees i)=>f.val v)
    (ppavCentralNegativeNormalized_closed z r i j k)
  rw [ppavFixedRectD_apply,ppavFixedRectD_apply] at h
  simp only [ppavNegativeDegrees_eq,ppavNegativeShift_eq,hi] at h
  exact h

private theorem ppavGBlock4_deck (r n:Fin 6) (hd:d5RectDegree n=4)
    (L:LL) (v:PV) :
    d5RectDeckScalar n L v*ppavGNormalized r (d5RowStart n) (v+ppavZCoord L.val)=
      ppavGNormalized r (d5RowStart n) v := by
  let p:=d5NodePointB r
  let f:=fun w=>d5CentralFlatRow r p (fun _=>1) w ᵥ* ppavG0 w
  have hf:=d5CentralDual6_to10 (d5CentralFlatRow_automorphy r p (fun _=>1) (fun _ _=>rfl))
  have h:=d5CentralRow_block1_deck p f hf n hd L v
  have he (i:Fin 10) (w:PV): d5RectRepresentative p f w i=ppavGNormalized r i w := by
    rw [←d5CentralRowMult_eq r i p (fun _=>1) w,mul_one]
    rfl
  simpa only [he] using h

private theorem ppavGBlock2_deck (r n:Fin 6) (hd:d5RectDegree n=2) (L:LL) :
    d5RectPairDeckFun n L (ppavGNormalized r (d5RowPairIndex n 0)) (ppavGNormalized r (d5RowPairIndex n 1))=
      (ppavGNormalized r (d5RowPairIndex n 0),ppavGNormalized r (d5RowPairIndex n 1)) := by
  let p:=d5NodePointB r
  let f:=fun w=>d5CentralFlatRow r p (fun _=>1) w ᵥ* ppavG0 w
  have hf:=d5CentralDual6_to10 (d5CentralFlatRow_automorphy r p (fun _=>1) (fun _ _=>rfl))
  have he (i:Fin 10) (w:PV): d5RectRepresentative p f w i=ppavGNormalized r i w := by
    rw [←d5CentralRowMult_eq r i p (fun _=>1) w,mul_one]
    rfl
  have h (v:PV):=d5CentralRow_block2_deck p f hf n hd L v
  simp only [he] at h
  unfold d5RectPairDeckFun
  by_cases hS:ppavLatticeS L (d5ProbeDir n)%2=0
  · simp only [hS,ite_true] at h ⊢
    exact Prod.ext (funext fun v=>congrArg Prod.fst (h v)) (funext fun v=>congrArg Prod.snd (h v))
  · simp only [hS,ite_false] at h ⊢
    exact Prod.ext (funext fun v=>congrArg Prod.fst (h v)) (funext fun v=>congrArg Prod.snd (h v))

private theorem ppavUBlock4_deck (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=4) (j:Fin 3)
    (L:LL) (v:PV) :
    d5RectDeckScalar n L v*conj ((ppavUBlock z r n (d5RowStart n) (d5RowStart_label n) j).val (v+ppavZCoord L.val))=
      conj ((ppavUBlock z r n (d5RowStart n) (d5RowStart_label n) j).val v) := by
  let U:=ppavCentralNegativeOneForm z j
  let p:=d5NodePointB r
  let f:=ppavMetricDualRow U r p
  have hf:=ppavMetricDualRow_deck U (ppavCentralNegativeOneForm_deck z j) r p
  have h:=d5CentralRow_block1_deck p f hf n hd L v
  change d5RectDeckScalar n L v*conj (ppavNegativeNormalized U r (d5RowStart n) (v+ppavZCoord L.val))=
    conj (ppavNegativeNormalized U r (d5RowStart n) v)
  rw [ppavNegativeNormalized_eq_dual,ppavNegativeNormalized_eq_dual,Complex.conj_conj,Complex.conj_conj]
  exact h

private theorem ppavUBlock2_deck (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=2) (j:Fin 3) (L:LL) :
    d5RectPairDeckFun n L
      (fun v=>conj ((ppavUBlock z r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0) j).val v))
      (fun v=>conj ((ppavUBlock z r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1) j).val v))=
      ((fun v=>conj ((ppavUBlock z r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0) j).val v)),
       (fun v=>conj ((ppavUBlock z r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1) j).val v))) := by
  let U:=ppavCentralNegativeOneForm z j
  let p:=d5NodePointB r
  let f:=ppavMetricDualRow U r p
  have hf:=ppavMetricDualRow_deck U (ppavCentralNegativeOneForm_deck z j) r p
  have h (v:PV):=d5CentralRow_block2_deck p f hf n hd L v
  have he (i:Fin 2) (v:PV):conj ((ppavUBlock z r n (d5RowPairIndex n i) (d5RowPairIndex_label n hd i) j).val v)=
      d5RectRepresentative p f v (d5RowPairIndex n i) := by
    change conj (ppavNegativeNormalized U r (d5RowPairIndex n i) v)=_
    rw [ppavNegativeNormalized_eq_dual,Complex.conj_conj]
  simp_rw [he]
  unfold d5RectPairDeckFun
  by_cases hS:ppavLatticeS L (d5ProbeDir n)%2=0
  · simp only [hS,ite_true] at h ⊢
    exact Prod.ext (funext fun v=>congrArg Prod.fst (h v)) (funext fun v=>congrArg Prod.snd (h v))
  · simp only [hS,ite_false] at h ⊢
    exact Prod.ext (funext fun v=>congrArg Prod.fst (h v)) (funext fun v=>congrArg Prod.snd (h v))


private theorem ppavTraceProduct_boundary_left (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (a:Fin 3)
    (h:ppavFixedRectSections d) (hh:ppavFixedRectD d b a h=0)
    (w:ppavFixedRectSections (-d)) :
    ppavTraceMean j k l (ppavTraceProduct d (ppavFixedRectD (-d) (-b) a w) h)=0 := by
  have e:=ppavTraceProduct_D d b a w h
  rw [hh,show ppavTraceProduct d w 0=0 from by
    apply Subtype.ext;funext v;exact mul_zero _ ,add_zero] at e
  rw [←e]
  exact ppavTraceMean_D j k l hjk hjl hkl a _

private def ppavActualTraceTerm (z:Z₀) (r:Fin 6) (a:Fin 3) (i:Fin 10) :
    ppavFixedRectSections (0:Fin 3→ℤ) :=
  ppavTraceProduct (d5RectBlockDegree (d5BlockLabel i))
    (ppavUBlock z r (d5BlockLabel i) i rfl a)
    (ppavGBlock r (d5BlockLabel i) i rfl)

private theorem ppavActualTraceTerm_value (z:Z₀) (r:Fin 6) (a:Fin 3) (i:Fin 10) (v:PV) :
    (ppavActualTraceTerm z r a i).val v=ppavG0 v r i*ppavCentralNegativeOneForm z a v i r := by
  change (ppavNegativeGauge r i v*ppavCentralNegativeOneForm z a v i r)*ppavGNormalized r i v=_
  rw [mul_right_comm,ppavGNormalized_product]

private theorem ppavActualTraceTerm_sum (z:Z₀) (r:Fin 6) (a:Fin 3) :
    (∑ i:Fin 10,ppavActualTraceTerm z r a i)=0 := by
  apply Subtype.ext
  funext v
  have h:=congrArg (fun A:Matrix (Fin 6) (Fin 6) ℂ=>A r r) (ppavCentralNegativeOneForm_kernel z a v)
  change (∑ i:Fin 10,ppavG0 v r i*ppavCentralNegativeOneForm z a v i r)=0 at h
  rw [show (∑ i:Fin 10,ppavActualTraceTerm z r a i).val v=
    ∑ i:Fin 10,(ppavActualTraceTerm z r a i).val v from by
      exact congrFun (map_sum (ppavFixedRectSections (0:Fin 3→ℤ)).subtype (fun i=>ppavActualTraceTerm z r a i) Finset.univ) v]
  simp_rw [ppavActualTraceTerm_value]
  exact h

private theorem ppavG0_off_incidence (r:Fin 6) (i:Fin 10)
    (h₁:d5BlockLabel i≠r) (h₂:d5BlockLabel i≠d5NodeNext r) (v:PV) :
    ppavG0 v r i=0 := by
  fin_cases r <;> fin_cases i <;>
    first | contradiction | rfl

private theorem ppavActualTraceTerm_off_incidence (z:Z₀) (r:Fin 6) (a:Fin 3) (i:Fin 10)
    (h₁:d5BlockLabel i≠r) (h₂:d5BlockLabel i≠d5NodeNext r) :
    ppavActualTraceTerm z r a i=0 := by
  apply Subtype.ext
  funext v
  rw [ppavActualTraceTerm_value,ppavG0_off_incidence r i h₁ h₂,zero_mul]
  rfl

private theorem ppavActualTraceTerm_off_axis (z:Z₀) (r:Fin 6) (a:Fin 3) (i:Fin 10)
    (ha:a≠d5ProbeDir (d5BlockLabel i))
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) :
    ppavTraceMean j k l (ppavActualTraceTerm z r a i)=0 := by
  let n:=d5BlockLabel i
  let d:=d5RectBlockDegree n
  let b:=fun j=>d5BlockWeight n j (d5NodePointB r)
  let u:=ppavUBlock z r n i (show d5BlockLabel i=n from rfl)
  have hd:(-d) (d5ProbeDir n)<0 := by simp only [Pi.neg_apply,d,d5RectBlockDegree_active]; exact neg_neg_of_pos (d5RectDegree_pos n)
  have hf:(-d) a=0:=by simp [d,d5RectBlockDegree_flat n a ha]
  obtain ⟨w,hw⟩:=ppavFixedRect_negative_transverse_derivative (-d) (-b) (d5ProbeDir n) a (Ne.symm ha) hd hf u
    (ppavUBlock_closed z r n i rfl)
  change ppavTraceMean j k l (ppavTraceProduct d (u a) (ppavGBlock r n i rfl))=0
  rw [←hw]
  exact ppavTraceProduct_boundary_left d b j k l hjk hjl hkl a _ (ppavGBlock_closed r n i rfl a) w

private theorem ppavBlockLabel_index (i:Fin 10) :
    let n:=d5BlockLabel i
    (d5RectDegree n=4 ∧ i=d5RowStart n)∨
      (d5RectDegree n=2 ∧ (i=d5RowPairIndex n 0∨i=d5RowPairIndex n 1)) := by
  fin_cases i <;> decide

private theorem ppavIncidence_distinct_axes (r:Fin 6) :
    d5ProbeDir r≠d5ProbeDir (d5NodeNext r) := by
  fin_cases r <;> decide

private theorem ppavActualTraceTerm_rest_zero (z:Z₀) (r n:Fin 6)
    (hn:n=r∨n=d5NodeNext r) (i:Fin 10) (hi:d5BlockLabel i≠n)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) :
    ppavTraceMean j k l (ppavActualTraceTerm z r (d5ProbeDir n) i)=0 := by
  by_cases h₁:d5BlockLabel i=r
  · apply ppavActualTraceTerm_off_axis z r _ i _ j k l hjk hjl hkl
    rcases hn with hn|hn
    · exact (hi (h₁.trans hn.symm)).elim
    · rw [h₁,hn]
      exact Ne.symm (ppavIncidence_distinct_axes r)
  · by_cases h₂:d5BlockLabel i=d5NodeNext r
    · apply ppavActualTraceTerm_off_axis z r _ i _ j k l hjk hjl hkl
      rcases hn with hn|hn
      · rw [h₂,hn]
        exact ppavIncidence_distinct_axes r
      · exact (hi (h₂.trans hn.symm)).elim
    · rw [ppavActualTraceTerm_off_incidence z r _ i h₁ h₂,map_zero]


private theorem ppavActualTraceTerm_filter_zero (z:Z₀) (r n:Fin 6)
    (hn:n=r∨n=d5NodeNext r)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) :
    (∑ i∈Finset.univ.filter (fun i:Fin 10=>d5BlockLabel i=n),
      ppavTraceMean j k l (ppavActualTraceTerm z r (d5ProbeDir n) i))=0 := by
  have h:=congrArg (ppavTraceMean j k l) (ppavActualTraceTerm_sum z r (d5ProbeDir n))
  rw [map_sum,map_zero] at h
  rw [Finset.sum_filter]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:d5BlockLabel i=n
  · simp [hi]
  · simp [hi,ppavActualTraceTerm_rest_zero z r n hn i hi j k l hjk hjl hkl]

private theorem ppavBlockFilter4 (n:Fin 6) (hd:d5RectDegree n=4) :
    Finset.univ.filter (fun i:Fin 10=>d5BlockLabel i=n)={d5RowStart n} := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro hi
    have h:=ppavBlockLabel_index i
    rcases h with ⟨_,h⟩|⟨h',_⟩
    · rwa [hi] at h
    · rw [hi,hd] at h';norm_num at h'
  · intro h
    rw [h,d5RowStart_label]

private theorem ppavBlockFilter2 (n:Fin 6) (hd:d5RectDegree n=2) :
    Finset.univ.filter (fun i:Fin 10=>d5BlockLabel i=n)={d5RowPairIndex n 0,d5RowPairIndex n 1} := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hi
    have h:=ppavBlockLabel_index i
    rcases h with ⟨h',_⟩|⟨_,h⟩
    · rw [hi,hd] at h';norm_num at h'
    · rwa [hi] at h
  · rintro (h|h) <;> rw [h,d5RowPairIndex_label n hd]

private theorem ppavActualTraceTerm4_zero (z:Z₀) (r n:Fin 6)
    (hn:n=r∨n=d5NodeNext r) (hd:d5RectDegree n=4)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) :
    ppavTraceMean j k l (ppavActualTraceTerm z r (d5ProbeDir n) (d5RowStart n))=0 := by
  simpa only [ppavBlockFilter4 n hd,Finset.sum_singleton] using ppavActualTraceTerm_filter_zero z r n hn j k l hjk hjl hkl

private theorem ppavActualTraceTerm2_zero (z:Z₀) (r n:Fin 6)
    (hn:n=r∨n=d5NodeNext r) (hd:d5RectDegree n=2)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) :
    ppavTraceMean j k l (ppavActualTraceTerm z r (d5ProbeDir n) (d5RowPairIndex n 0))+
      ppavTraceMean j k l (ppavActualTraceTerm z r (d5ProbeDir n) (d5RowPairIndex n 1))=0 := by
  have he:d5RowPairIndex n 0≠d5RowPairIndex n 1 := by fin_cases n <;> decide
  simpa only [ppavBlockFilter2 n hd,Finset.sum_pair he] using ppavActualTraceTerm_filter_zero z r n hn j k l hjk hjl hkl

private theorem ppavGermLift_D_zero (d:Fin 3→ℤ) (p:PV) (b:Fin 3→PV→ℂ)
    (U:Set PV) (hU:IsOpen U) (hp:p∈U) (hb:∀ i,d5CoeffSmooth U (b i))
    (f:ppavFixedRectSections d) (hf:∀ i,ppavFixedRectD d (fun j=>b j p) i f=0)
    (i:Fin 3) :
    d5RectValue d p (d5RectGermD d b i p U hU hp (hb i) (ppavRectLiftGerm d p f))=0 := by
  have h:=ppavRectFiberSection_D d p b U hU hp hb i (ppavRectLiftGerm d p f)
  rw [ppavRectLiftGerm_value,hf i] at h
  exact congrArg Subtype.val h

private theorem ppavGBlock4_fixed (r n:Fin 6) (hd:d5RectDegree n=4) :
    let p:=d5NodePointB r
    let f:=ppavRectLiftGerm (d5RectBlockDegree n) p (ppavGBlock r n (d5RowStart n) (d5RowStart_label n))
    d5GaussianDeckMean (d5RectHalfScalar p) (fun L=>d5RectGermDeck n L p) f=f := by
  let p:=d5NodePointB r
  let f:=ppavGBlock r n (d5RowStart n) (d5RowStart_label n)
  exact d5ActualBlock4Original_mk n p hd isOpen_univ (Set.mem_univ p)
    (f:=fun _=>f.val) (d5RectConstantFamily_OK _ f.property.1 f.property.2)
    (fun _ _ L v=>ppavGBlock4_deck r n hd L v)

private theorem ppavGBlock2_fixed (r n:Fin 6) (hd:d5RectDegree n=2) :
    let p:=d5NodePointB r
    let f:=ppavRectLiftGerm (d5RectBlockDegree n) p (ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0))
    let g:=ppavRectLiftGerm (d5RectBlockDegree n) p (ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))
    d5GaussianDeckMean (d5RectHalfScalar p) (fun L=>d5RectPairDeck n L p) (f,g)=(f,g) := by
  let p:=d5NodePointB r
  let f:=ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0)
  let g:=ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)
  exact d5ActualPairOriginal_mk n p hd isOpen_univ (Set.mem_univ p)
    (f:=fun _=>f.val) (g:=fun _=>g.val)
    (d5RectConstantFamily_OK _ f.property.1 f.property.2)
    (d5RectConstantFamily_OK _ g.property.1 g.property.2)
    (fun _ _ L=>ppavGBlock2_deck r n hd L)

private theorem ppavGNormalized_nonzero (r n:Fin 6) (hn:n=r∨n=d5NodeNext r) :
    ppavGNormalized r (d5RowStart n)≠0 := by
  obtain ⟨v,hv⟩:=d5G0_incident_row_nonzero r n hn
  intro h
  have ht:=ppavGNormalized_product r (d5RowStart n) v
  rw [h,Pi.zero_apply,mul_zero] at ht
  exact hv ht.symm


private theorem ppavTraceEval_value_smul (d:Fin 3→ℤ) (p:PV) (j k l:Fin 3)
    (u:ppavFixedRectSections (-d)) (x y:↥(d5RectSectionGerm d p)) (a:ℂ)
    (h:d5RectValue d p x=a • d5RectValue d p y) :
    ppavTraceEval d p j k l u x=a*ppavTraceEval d p j k l u y := by
  have he:ppavRectFiberSection d p x=a • ppavRectFiberSection d p y:=Subtype.ext h
  change ((ppavTraceMean j k l).comp (ppavTraceProductLinear d u)) (ppavRectFiberSection d p x)=_
  rw [he,map_smul]
  rfl

private theorem ppavTraceEval_value_zero (d:Fin 3→ℤ) (p:PV) (j k l:Fin 3)
    (u:ppavFixedRectSections (-d)) (x:↥(d5RectSectionGerm d p))
    (h:d5RectValue d p x=0) :
    ppavTraceEval d p j k l u x=0 := by
  have he:ppavRectFiberSection d p x=0:=Subtype.ext h
  change ((ppavTraceMean j k l).comp (ppavTraceProductLinear d u)) (ppavRectFiberSection d p x)=_
  rw [he,map_zero]

private theorem ppavTraceEvalPair_value_smul (n:Fin 6) (p:PV) (j k l:Fin 3)
    (u v:ppavFixedRectSections (-(d5RectBlockDegree n))) (x y:d5BlockSection n p×d5BlockSection n p)
    (a:ℂ) (h:d5RectPairValue n p x=a • d5RectPairValue n p y) :
    ppavTraceEvalPair n p j k l u v x=a*ppavTraceEvalPair n p j k l u v y := by
  change ppavTraceEval _ p j k l u x.1+ppavTraceEval _ p j k l v x.2=
    a*(ppavTraceEval _ p j k l u y.1+ppavTraceEval _ p j k l v y.2)
  rw [ppavTraceEval_value_smul _ _ _ _ _ u x.1 y.1 a (congrArg Prod.fst h),
    ppavTraceEval_value_smul _ _ _ _ _ v x.2 y.2 a (congrArg Prod.snd h),mul_add]

private theorem ppavTraceEvalPair_value_zero (n:Fin 6) (p:PV) (j k l:Fin 3)
    (u v:ppavFixedRectSections (-(d5RectBlockDegree n))) (x:d5BlockSection n p×d5BlockSection n p)
    (h:d5RectPairValue n p x=0) :
    ppavTraceEvalPair n p j k l u v x=0 := by
  change ppavTraceEval _ p j k l u x.1+ppavTraceEval _ p j k l v x.2=0
  rw [ppavTraceEval_value_zero _ _ _ _ _ u x.1 (congrArg Prod.fst h),
    ppavTraceEval_value_zero _ _ _ _ _ v x.2 (congrArg Prod.snd h),add_zero]

private theorem ppavNonincidentSign (r n:Fin 6) (k l:Fin 3)
    (hk:d5ProbeDir n≠k) (hl:d5ProbeDir n≠l) (hkl:k≠l)
    (mk ml:ℤ×ℤ)
    (hK:d5BlockWeight n k (d5NodePointB r)+d5DoubleModeLinear mk=0)
    (hL:d5BlockWeight n l (d5NodePointB r)+d5DoubleModeLinear ml=0)
    (hn:¬(n=r∨n=d5NodeNext r)) :
    d5BlockSign n k l mk ml (d5RealPair k l hkl)≠1 := by
  intro hs
  have hsk:‖d5BlockWeight n k (d5NodePointB r)+d5DoubleModeLinear mk‖<3*Real.pi/2:=by rw [hK,norm_zero];positivity
  have hsl:‖d5BlockWeight n l (d5NodePointB r)+d5DoubleModeLinear ml‖<3*Real.pi/2:=by rw [hL,norm_zero];positivity
  have hSup: d5ActualCurveSupport n (d5NodePointB r):=
    (d5ProbeSupport_small_iff n (d5NodePointB r) k l hk hl hkl mk ml hsk hsl).mpr ⟨hK,hL,hs⟩
  have hNode:d5ActualNodeSupport r (d5NodePointB r):=by
    unfold d5ActualNodeSupport
    rw [sub_self]
    exact d5NormalizedDualPeriod_zero
  exact hn ((d5ActualNode_support_iff r n _ hNode).mp hSup)

private theorem ppavMeanClosed4 (n:Fin 6) (p:PV) (i:Fin 3)
    (x:d5BlockSection n p) (hx:d5RectValue (d5RectBlockDegree n) p (d5BlockGermD n p i x)=0) :
    d5RectValue (d5RectBlockDegree n) p
      (d5BlockGermD n p i (d5GaussianDeckMean (d5RectHalfScalar p) (fun L=>d5RectGermDeck n L p) x))=0 := by
  rw [←d5GaussianDeckMean_comm _ _ _ (d5BlockGermD_deck n p i)]
  have h:=d5RectValue_deckMean_congr n p (y:=0) (x:=d5BlockGermD n p i x) (hx.trans (d5RectValue_zero _ _).symm)
  rwa [map_zero,d5RectValue_zero] at h

private theorem ppavMeanClosed2 (n:Fin 6) (p:PV) (i:Fin 3)
    (x:d5BlockSection n p×d5BlockSection n p) (hx:d5RectPairValue n p (d5BlockPairD n p i x)=0) :
    d5RectPairValue n p (d5BlockPairD n p i (d5GaussianDeckMean (d5RectHalfScalar p) (fun L=>d5RectPairDeck n L p) x))=0 := by
  rw [←d5GaussianDeckMean_comm _ _ _ (d5BlockPairD_deck n p i)]
  have h:=d5RectPairValue_deckMean_congr n p (y:=0) (x:=d5BlockPairD n p i x) hx
  rw [map_zero] at h
  exact h


set_option maxHeartbeats 1800000 in
private theorem ppavActualBlockDual_zero4 (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=4)
    (k l:Fin 3) (hk:d5ProbeDir n≠k) (hl:d5ProbeDir n≠l) (hkl:k≠l)
    (mk ml:ℤ×ℤ)
    (hK:d5BlockWeight n k (d5NodePointB r)+d5DoubleModeLinear mk=0)
    (hL:d5BlockWeight n l (d5NodePointB r)+d5DoubleModeLinear ml=0)
    (h:ppavFixedRectSections (d5RectBlockDegree n))
    (hh:∀ i,ppavFixedRectD (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) i h=0) :
    ppavTraceMean (d5ProbeDir n) k l (ppavTraceProduct (d5RectBlockDegree n) (ppavUBlock z r n (d5RowStart n) (d5RowStart_label n) (d5ProbeDir n)) h)=0 := by
  let p:=d5NodePointB r
  let d:=d5RectBlockDegree n
  let T:=(fun L=>d5RectGermDeck n L p)
  let Q:=d5GaussianDeckMean (d5RectHalfScalar p) T
  let x₀:d5BlockSection n p:=ppavRectLiftGerm d p h
  let y₀:d5BlockSection n p:=ppavRectLiftGerm d p (ppavGBlock r n (d5RowStart n) (d5RowStart_label n))
  let x:↥(d5FixedSubmodule Q):=⟨Q x₀,d5GaussianDeckMean_idem _ (d5RectHalfScalar_add p) T
    (d5RectGermDeck_zero n p) (fun L L'=>d5RectGermDeck_add_degree4 hd L L' p)
    (fun i=>d5RectGermDeck_evenX n i p) (fun i=>d5RectGermDeck_evenY n i p) x₀⟩
  let y:↥(d5FixedSubmodule Q):=⟨y₀,ppavGBlock4_fixed r n hd⟩
  have hx₀ (i:Fin 3):d5RectValue d p (d5BlockGermD n p i x₀)=0:=
    ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) h hh i
  have hx (i:Fin 3):d5RectValue d p (d5BlockGermD n p i x.val)=0:=
    ppavMeanClosed4 n p i x₀ (hx₀ i)
  have hy (i:Fin 3):d5RectValue d p (d5BlockGermD n p i y.val)=0:=
    ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) _ (ppavGBlock_closed r n (d5RowStart n) (d5RowStart_label n)) i
  have hk':d5BlockShiftWeight (d5BlockWeight n) k l mk ml k p=0 :=
    (d5ShiftedBlockWeight_left _ _ _ hkl _ _ _).trans hK
  have hl':d5BlockShiftWeight (d5BlockWeight n) k l mk ml l p=0 :=
    (d5ShiftedBlockWeight_right _ _ _ hkl _ _ _).trans hL
  have hLine:=ppavActualPositive4_fibers n p k l hk hl hkl
    (d5RectBlockDegree_flat n k (Ne.symm hk)) (d5RectBlockDegree_flat n l (Ne.symm hl))
    (d5BlockWeight n) mk ml Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) hd hk' hl' x y hx hy
  let u:=ppavUBlock z r n (d5RowStart n) (d5RowStart_label n) (d5ProbeDir n)
  let F:=ppavTraceEval d p (d5ProbeDir n) k l u
  have hF:F x.val=F x₀:=
    ppavTraceEval_average p F T (ppavTraceEval_deck4 n p _ _ _ hk hl hkl u (ppavUBlock4_deck z r n hd (d5ProbeDir n))) x₀
  suffices he:F x.val=0 by
    rw [hF] at he
    exact he
  by_cases hn:n=r∨n=d5NodeNext r
  · have hyNe:d5RectValue d p y.val≠0 := by exact ppavGNormalized_nonzero r n hn
    obtain ⟨a,ha⟩:=hLine.2 hyNe
    have he:= ppavTraceEval_value_smul d p (d5ProbeDir n) k l u x.val y.val a ha
    change F x.val=a*F y.val at he
    rw [he]
    have hz:F y.val=0:=by
      exact ppavActualTraceTerm4_zero z r n hn hd _ _ _ hk hl hkl
    rw [hz,mul_zero]
  · exact ppavTraceEval_value_zero d p _ _ _ u _ (hLine.1 (ppavNonincidentSign r n k l hk hl hkl mk ml hK hL hn))

set_option maxHeartbeats 1800000 in
private theorem ppavActualBlockDual_zero2 (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=2)
    (k l:Fin 3) (hk:d5ProbeDir n≠k) (hl:d5ProbeDir n≠l) (hkl:k≠l)
    (mk ml:ℤ×ℤ)
    (hK:d5BlockWeight n k (d5NodePointB r)+d5DoubleModeLinear mk=0)
    (hL:d5BlockWeight n l (d5NodePointB r)+d5DoubleModeLinear ml=0)
    (h h₂:ppavFixedRectSections (d5RectBlockDegree n))
    (hh:∀ i,ppavFixedRectD (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) i h=0)
    (hh₂:∀ i,ppavFixedRectD (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) i h₂=0) :
    ppavTraceMean (d5ProbeDir n) k l (ppavTraceProduct (d5RectBlockDegree n) (ppavUBlock z r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0) (d5ProbeDir n)) h)+ppavTraceMean (d5ProbeDir n) k l (ppavTraceProduct (d5RectBlockDegree n) (ppavUBlock z r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1) (d5ProbeDir n)) h₂)=0 := by
  let p:=d5NodePointB r
  let d:=d5RectBlockDegree n
  let T:=(fun L=>d5RectPairDeck n L p)
  let Q:=d5GaussianDeckMean (d5RectHalfScalar p) T
  let x₀:d5BlockSection n p×d5BlockSection n p:=(ppavRectLiftGerm d p h,ppavRectLiftGerm d p h₂)
  let y₀:d5BlockSection n p×d5BlockSection n p:=(ppavRectLiftGerm d p (ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0)),ppavRectLiftGerm d p (ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)))
  let x:↥(d5FixedSubmodule Q):=⟨Q x₀,d5GaussianDeckMean_idem _ (d5RectHalfScalar_add p) T
    (d5RectPairDeck_zero n p) (fun L L'=>d5RectPairDeck_add hd L L' p)
    (fun i=>d5RectPairDeck_evenX n i p) (fun i=>d5RectPairDeck_evenY n i p) x₀⟩
  let y:↥(d5FixedSubmodule Q):=⟨y₀,ppavGBlock2_fixed r n hd⟩
  have hx₀ (i:Fin 3):d5RectPairValue n p (d5BlockPairD n p i x₀)=0:=
    Prod.ext (ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) h hh i) (ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) h₂ hh₂ i)
  have hx (i:Fin 3):d5RectPairValue n p (d5BlockPairD n p i x.val)=0:=
    ppavMeanClosed2 n p i x₀ (hx₀ i)
  have hy (i:Fin 3):d5RectPairValue n p (d5BlockPairD n p i y.val)=0:=
    Prod.ext (ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) _ (ppavGBlock_closed r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0)) i) (ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) _ (ppavGBlock_closed r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)) i)
  have hk':d5BlockShiftWeight (d5BlockWeight n) k l mk ml k p=0 :=
    (d5ShiftedBlockWeight_left _ _ _ hkl _ _ _).trans hK
  have hl':d5BlockShiftWeight (d5BlockWeight n) k l mk ml l p=0 :=
    (d5ShiftedBlockWeight_right _ _ _ hkl _ _ _).trans hL
  have hLine:=ppavActualPositive2_fibers n p k l hk hl hkl
    (d5RectBlockDegree_flat n k (Ne.symm hk)) (d5RectBlockDegree_flat n l (Ne.symm hl))
    (d5BlockWeight n) mk ml Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) hd hk' hl' x y hx hy
  let u:=ppavUBlock z r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0) (d5ProbeDir n)
  let u₂:=ppavUBlock z r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1) (d5ProbeDir n)
  let F:=ppavTraceEvalPair n p (d5ProbeDir n) k l u u₂
  have hF:F x.val=F x₀:=
    ppavTraceEval_average p F T (ppavTraceEvalPair_deck n p _ _ _ hk hl hkl u u₂ (ppavUBlock2_deck z r n hd (d5ProbeDir n))) x₀
  suffices he:F x.val=0 by
    rw [hF] at he
    exact he
  by_cases hn:n=r∨n=d5NodeNext r
  · have hyNe:d5RectPairValue n p y.val≠0 := by exact fun he=>ppavGNormalized_nonzero r n hn (congrArg Prod.fst he)
    obtain ⟨a,ha⟩:=hLine.2 hyNe
    have he:= ppavTraceEvalPair_value_smul n p (d5ProbeDir n) k l u u₂ x.val y.val a ha
    change F x.val=a*F y.val at he
    rw [he]
    have hz:F y.val=0:=by
      exact ppavActualTraceTerm2_zero z r n hn hd _ _ _ hk hl hkl
    rw [hz,mul_zero]
  · exact ppavTraceEvalPair_value_zero n p _ _ _ u u₂ _ (hLine.1 (ppavNonincidentSign r n k l hk hl hkl mk ml hK hL hn))


private def ppavRectNegNeg (d:Fin 3→ℤ) (f:ppavFixedRectSections (-(-d))) :
    ppavFixedRectSections d :=
  ⟨f.val,f.property.1,by simpa only [neg_neg] using f.property.2⟩

private theorem ppavRectNegNeg_closed (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (f:ppavFixedRectSections (-(-d))) (h:∀ i,ppavFixedRectD (-(-d)) (-(-b)) i f=0) :
    ∀ i,ppavFixedRectD d b i (ppavRectNegNeg d f)=0 := by
  intro i
  apply Subtype.ext
  funext v
  have hv:=congrArg (fun f:ppavFixedRectSections (-(-d))=>f.val v) (h i)
  rw [ppavFixedRectD_apply] at hv
  change d5RectD i f.val v + _ * f.val v=0
  change _=0 at hv
  simpa only [neg_neg] using hv

private theorem ppavRectNegNeg_product (d:Fin 3→ℤ) (h:ppavFixedRectSections (-(-d)))
    (u:ppavFixedRectSections (-d)) :
    ppavTraceProduct (-d) h u=ppavTraceProduct d u (ppavRectNegNeg d h) :=
  Subtype.ext (funext fun v=>mul_comm (h.val v) (u.val v))

set_option maxHeartbeats 1600000 in
private theorem ppavActualNegativeBlock_exact (z:Z₀) (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) :
    ∃ w:ppavFixedRectSections (-(d5RectBlockDegree n)),
    ∀ a,ppavFixedRectD (-(d5RectBlockDegree n)) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a w=
      ppavUBlock z r n i hi a := by
  let j:=d5ProbeDir n
  let k:=j+1
  let l:=j+2
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  let d:=d5RectBlockDegree n
  let b:=fun j=>d5BlockWeight n j (d5NodePointB r)
  let u:=ppavUBlock z r n i hi
  have hd:(-d) j<0:=by
    change -(d5RectBlockDegree n (d5ProbeDir n))<0
    rw [d5RectBlockDegree_active]
    exact neg_neg_of_pos (d5RectDegree_pos n)
  have hk:(-d) k=0:=by simp [d,d5RectBlockDegree_flat n k (Ne.symm hjk)]
  have hl:(-d) l=0:=by simp [d,d5RectBlockDegree_flat n l (Ne.symm hjl)]
  apply ppavFixedRect_negative_exact_of_dual (-d) (-b) j k l hjk hjl hkl hd hk hl u
    (ppavUBlock_closed z r n i hi)
  intro mk ml b' bK bL H hH
  let h:=ppavRectNegNeg d H
  have hh:=ppavRectNegNeg_closed d b H hH
  rw [ppavRectNegNeg_product]
  have K: b k+d5DoubleModeLinear (-mk)=0 := by
    change ppavShiftWeight (ppavShiftWeight (-b) k mk) l ml k=0 at bK
    rw [ppavShiftWeight_other _ _ _ _ hkl,ppavShiftWeight_self] at bK
    simp only [Pi.neg_apply] at bK
    rw [ppavDoubleModeLinear_neg]
    linear_combination -bK
  have L: b l+d5DoubleModeLinear (-ml)=0 := by
    change ppavShiftWeight (ppavShiftWeight (-b) k mk) l ml l=0 at bL
    rw [ppavShiftWeight_self,ppavShiftWeight_other _ _ _ _ (Ne.symm hkl)] at bL
    simp only [Pi.neg_apply] at bL
    rw [ppavDoubleModeLinear_neg]
    linear_combination -bL
  have hs:=ppavBlockLabel_index i
  rw [hi] at hs
  rcases hs with ⟨hd',hi'⟩|⟨hd',hi'⟩
  · subst i
    exact ppavActualBlockDual_zero4 z r n hd' k l hjk hjl hkl (-mk) (-ml) K L h hh
  · rcases hi' with hi'|hi'
    · subst i
      have he:=ppavActualBlockDual_zero2 z r n hd' k l hjk hjl hkl (-mk) (-ml) K L h 0 hh (fun a=>map_zero _)
      have hzero: ppavTraceProduct d (ppavUBlock z r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd' 1) j) 0=0:=by
        apply Subtype.ext;funext v;exact mul_zero _
      rwa [hzero,map_zero,add_zero] at he
    · subst i
      have he:=ppavActualBlockDual_zero2 z r n hd' k l hjk hjl hkl (-mk) (-ml) K L 0 h (fun a=>map_zero _) hh
      have hzero: ppavTraceProduct d (ppavUBlock z r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd' 0) j) 0=0:=by
        apply Subtype.ext;funext v;exact mul_zero _
      rwa [hzero,map_zero,zero_add] at he


end ActualBlockTrace

section NegativeDeckDescent

local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "Z₀" => bundleEndDolbeaultClosed d5CentralLatticeSubmodule (ppavWitnessBundle 3 (le_refl 3)) 0 0

private def ppavRectConj (d:Fin 3→ℤ) :
    ppavFixedRectSections d→ₛₗ[starRingEnd ℂ]ppavFixedRectSections (-d) where
  toFun f:=⟨fun v=>conj (f.val v),Complex.conjCLE.contDiff.comp f.property.1,by
    constructor
    · intro i v
      change conj (f.val (v+Pi.single i (2:ℂ)))=conj (f.val v)
      rw [f.property.2.1]
    · intro i v
      change conj (f.val (v+Pi.single i (2*Complex.I)))=_
      rw [f.property.2.2,map_mul,ppavAxisPhase_conj]
      rfl⟩
  map_add' x y:=by apply Subtype.ext;funext v;exact map_add _ _ _
  map_smul' a x:=by apply Subtype.ext;funext v;exact map_mul _ _ _

private def ppavRectConjBack (d:Fin 3→ℤ) (f:ppavFixedRectSections (-d)) :
    ppavFixedRectSections d :=
  ppavRectNegNeg d (ppavRectConj (-d) f)

private theorem ppavRectConjBack_inverse (d:Fin 3→ℤ) (f:ppavFixedRectSections (-d)) :
    ppavRectConj d (ppavRectConjBack d f)=f :=
  Subtype.ext (funext fun v=>Complex.conj_conj (f.val v))

private theorem ppavNegDeckScalar_D (n:Fin 6) (L:LL) (j:Fin 3) (v:PV) :
    d5RectD j (fun v=>conj (d5RectDeckScalar n L v)) v=
      -(Real.pi:ℂ)*(d5RectBlockDegree n j:ℂ)*(ppavLatticeS L j:ℂ)*conj (d5RectDeckScalar n L v) := by
  let s:=d5RectDeckScalar n L
  have hs:ContDiff ℝ ∞ s:=d5RectDeckScalar_smooth n L
  have h:=d5RectD_mul j ((Complex.conjCLE.contDiff.comp hs).differentiable (by simp) v)
    (hs.differentiable (by simp) v)
  change d5RectD j (fun v=>conj (s v)*s v) v=conj (s v)*d5RectD j s v+s v*d5RectD j (fun v=>conj (s v)) v at h
  rw [show (fun v=>conj (s v)*s v)=fun _=>1 from funext (ppavRectDeckScalar_unit n L)] at h
  change d5RectD j (fun _:PV=>1) v=_ at h
  have h1:d5RectD j (fun _:PV=>1) v=0:=by simp [d5RectD]
  rw [h1] at h
  change 0=conj (s v)*d5RectD j s v+s v*d5RectD j (fun v=>conj (s v)) v at h
  unfold s at h
  rw [d5RectDeckScalar_D] at h
  apply mul_right_cancel₀ (show d5RectDeckScalar n L v≠0 from by
    intro h0
    have h:=ppavRectDeckScalar_unit n L v
    rw [h0,mul_zero] at h
    exact zero_ne_one h)
  linear_combination -h

private theorem ppavNegDeck_D (n:Fin 6) (b:Fin 3→ℂ) (L:LL) (j:Fin 3)
    (f:PV→ℂ) (hf:ContDiff ℝ ∞ f) (v:PV) :
    d5RectD j (fun w=>conj (d5RectDeckScalar n L w)*f (w+ppavZCoord L.val)) v+
      (2*(Real.pi:ℂ)*((-(d5RectBlockDegree n)) j:ℂ)*(d5RectY v j:ℂ)+b j)*
        (conj (d5RectDeckScalar n L v)*f (v+ppavZCoord L.val))=
    conj (d5RectDeckScalar n L v)*
      (d5RectD j f (v+ppavZCoord L.val)+
        (2*(Real.pi:ℂ)*((-(d5RectBlockDegree n)) j:ℂ)*(d5RectY (v+ppavZCoord L.val) j:ℂ)+b j)*
          f (v+ppavZCoord L.val)) := by
  have hS:ContDiff ℝ ∞ (fun w=>conj (d5RectDeckScalar n L w)):=
    Complex.conjCLE.contDiff.comp (d5RectDeckScalar_smooth n L)
  have hft:DifferentiableAt ℝ (fun w:PV=>f (w+ppavZCoord L.val)) v:=
    (hf.differentiable (by simp) _).comp v (differentiableAt_id.add_const _)
  rw [d5RectD_mul j (hS.differentiable (by simp) v) hft,
    ppavNegDeckScalar_D,←d5RectD_translate j f v (ppavZCoord L.val) (hf.differentiable (by simp) _),
    d5RectY_lattice]
  simp only [Pi.neg_apply,Int.cast_neg,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_ofNat]
  ring

private def ppavNegFiberD (n:Fin 6) (p:PV) (b:Fin 3→ℂ) (j:Fin 3) :
    d5BlockSection n p→ₛₗ[(starRingEnd ℂ).comp (d5CoeffValue p)]ppavFixedRectSections (-(d5RectBlockDegree n)) :=
  {toFun:=fun x=>ppavFixedRectD (-(d5RectBlockDegree n)) b j
      (ppavRectConj (d5RectBlockDegree n) (ppavRectFiberSection (d5RectBlockDegree n) p x))
   map_add':=fun x y=>by rw [map_add,map_add,map_add]
   map_smul':=fun a x=>by rw [map_smulₛₗ,map_smulₛₗ,map_smul];rfl}

private theorem ppavNegFiberD_deck4 (n:Fin 6) (p:PV) (b:Fin 3→ℂ) (j:Fin 3)
    (x:d5BlockSection n p) (L:LL) (v:PV) :
    (ppavNegFiberD n p b j (d5RectGermDeck n L p x)).val v=
      conj (d5RectDeckScalar n L v)*(ppavNegFiberD n p b j x).val (v+ppavZCoord L.val) := by
  let f:=ppavRectConj (d5RectBlockDegree n) (ppavRectFiberSection (d5RectBlockDegree n) p x)
  have he:(ppavRectConj (d5RectBlockDegree n) (ppavRectFiberSection _ p (d5RectGermDeck n L p x))).val=
      (fun w=>conj (d5RectDeckScalar n L w)*f.val (w+ppavZCoord L.val)):=by
    funext w
    change conj (d5RectValue _ p (d5RectGermDeck n L p x) w)=conj (d5RectDeckScalar n L w)*conj (d5RectValue _ p x (w+ppavZCoord L.val))
    rw [d5RectValue_deck,map_mul]
  change d5RectD j (ppavRectConj (d5RectBlockDegree n) (ppavRectFiberSection _ p (d5RectGermDeck n L p x))).val v+_ * _=_
  rw [he]
  exact ppavNegDeck_D n b L j f.val f.property.1 v

private theorem ppavNegFiberD_average {M X:Type} (p:PV)
    [AddCommGroup M] [Module (d5CoeffGerm p) M] [AddCommGroup X] [Module ℂ X]
    (F:M→ₛₗ[(starRingEnd ℂ).comp (d5CoeffValue p)]X) (T:LL→M→ₗ[d5CoeffGerm p]M)
    (u:X) (hinv:∀ L x,F x=u→F (T L x)=u) (x:M) (hx:F x=u) :
    F (d5GaussianDeckMean (d5RectHalfScalar p) T x)=u := by
  have he (L:LL) (w:M) (hw:F w=u):F (d5InvolutionMean (d5RectHalfScalar p) (T L) w)=u:=by
    rw [d5InvolutionMean_apply,map_smulₛₗ,map_add,hw,hinv L w hw]
    change conj (d5CoeffValue p (d5RectHalfScalar p)) • (u+u)=u
    rw [d5RectHalfScalar,d5RectValue_constScalar]
    rw [show conj ((1/2:ℂ))=1/2 by simp only [map_div₀,map_one,map_ofNat],smul_add,←add_smul]
    norm_num
  rw [d5GaussianDeckMean,d5ThreeDeckMean]
  exact he _ _ (he _ _ (he _ _ hx))


private def ppavNegFiberPairD (n:Fin 6) (p:PV) (b:Fin 3→ℂ) (j:Fin 3) :
    (d5BlockSection n p×d5BlockSection n p)→ₛₗ[(starRingEnd ℂ).comp (d5CoeffValue p)]
      (ppavFixedRectSections (-(d5RectBlockDegree n))×ppavFixedRectSections (-(d5RectBlockDegree n))) :=
  {toFun:=fun x=>(ppavNegFiberD n p b j x.1,ppavNegFiberD n p b j x.2)
   map_add':=fun _ _=>Prod.ext (map_add _ _ _) (map_add _ _ _)
   map_smul':=fun _ _=>Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _)}

private theorem ppavNegFiberPairD_deck (n:Fin 6) (p:PV) (b:Fin 3→ℂ) (j:Fin 3)
    (u₁ u₂:ppavFixedRectSections (-(d5RectBlockDegree n)))
    (hu:∀ L:LL,d5RectPairDeckFun n L (fun v=>conj (u₁.val v)) (fun v=>conj (u₂.val v))=
      ((fun v=>conj (u₁.val v)),(fun v=>conj (u₂.val v))))
    (L:LL) (x:d5BlockSection n p×d5BlockSection n p)
    (hx:ppavNegFiberPairD n p b j x=(u₁,u₂)) :
    ppavNegFiberPairD n p b j (d5RectPairDeck n L p x)=(u₁,u₂) := by
  have hx₁:ppavNegFiberD n p b j x.1=u₁:=congrArg Prod.fst hx
  have hx₂:ppavNegFiberD n p b j x.2=u₂:=congrArg Prod.snd hx
  apply Prod.ext <;> apply Subtype.ext <;> funext v
  all_goals
    have h₁:=congrArg (fun z:(PV→ℂ)×(PV→ℂ)=>conj (z.1 v)) (hu L)
    have h₂:=congrArg (fun z:(PV→ℂ)×(PV→ℂ)=>conj (z.2 v)) (hu L)
    unfold d5RectPairDeckFun at h₁ h₂
    change (ppavNegFiberD n p b j _).val v=_
    unfold d5RectPairDeck
    by_cases h:ppavLatticeS L (d5ProbeDir n)%2=0
    · simp only [h,ite_true,map_mul,Complex.conj_conj] at h₁ h₂
      simp only [h,ite_true,LinearMap.coe_mk,AddHom.coe_mk]
      first
      | rw [ppavNegFiberD_deck4,hx₁];exact h₁
      | rw [map_smulₛₗ,show d5RectParity n L p=d5RectConstScalar p ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))) from rfl]
        change conj (d5CoeffValue p (d5RectConstScalar p _))*(ppavNegFiberD n p b j _).val v=_
        rw [d5RectValue_constScalar,ppavNegFiberD_deck4,hx₂];exact h₂
    · simp only [h,ite_false,map_mul,Complex.conj_conj] at h₁ h₂
      simp only [h,ite_false,LinearMap.coe_mk,AddHom.coe_mk]
      first
      | rw [map_smulₛₗ,show d5RectParity n L p=d5RectConstScalar p ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))) from rfl]
        change conj (d5CoeffValue p (d5RectConstScalar p _))*(ppavNegFiberD n p b j _).val v=_
        rw [d5RectValue_constScalar,ppavNegFiberD_deck4,hx₂];exact h₁
      | rw [ppavNegFiberD_deck4,hx₁];exact h₂

private theorem ppavNegFiberD_lift (n:Fin 6) (p:PV) (b:Fin 3→ℂ) (j:Fin 3)
    (w:ppavFixedRectSections (-(d5RectBlockDegree n))) :
    ppavNegFiberD n p b j (ppavRectLiftGerm _ p (ppavRectConjBack _ w))=
      ppavFixedRectD (-(d5RectBlockDegree n)) b j w := by
  change ppavFixedRectD _ b j (ppavRectConj _ (ppavRectFiberSection _ p (ppavRectLiftGerm _ p (ppavRectConjBack _ w))))=_
  rw [ppavRectLiftGerm_value,ppavRectConjBack_inverse]

private theorem ppavActualNegative4_descend (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=4) :
    ∃ w:ppavFixedRectSections (-(d5RectBlockDegree n)),
      (∀ a,ppavFixedRectD (-(d5RectBlockDegree n)) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a w=
        ppavUBlock z r n (d5RowStart n) (d5RowStart_label n) a) ∧
      ∀ L:LL,∀ v,d5RectDeckScalar n L v*conj (w.val (v+ppavZCoord L.val))=conj (w.val v) := by
  let p:=d5NodePointB r
  let d:=d5RectBlockDegree n
  let b:=-(fun j=>d5BlockWeight n j p)
  let u:=ppavUBlock z r n (d5RowStart n) (d5RowStart_label n)
  obtain ⟨w,hw⟩:=ppavActualNegativeBlock_exact z r n (d5RowStart n) (d5RowStart_label n)
  let x₀:=ppavRectLiftGerm d p (ppavRectConjBack d w)
  let T:=fun L=>d5RectGermDeck n L p
  let Q:=d5GaussianDeckMean (d5RectHalfScalar p) T
  let x:=Q x₀
  let W:=ppavRectConj d (ppavRectFiberSection d p x)
  refine ⟨W,?_,?_⟩
  · intro a
    let F:=ppavNegFiberD n p b a
    have h₀:F x₀=u a:=(ppavNegFiberD_lift n p b a w).trans (hw a)
    have hInv (L:LL) (y:d5BlockSection n p) (hy:F y=u a):F (T L y)=u a:=by
      apply Subtype.ext
      funext v
      change (ppavNegFiberD n p b a (d5RectGermDeck n L p y)).val v=_
      rw [ppavNegFiberD_deck4,hy]
      have h:=congrArg conj (ppavUBlock4_deck z r n hd a L v)
      simpa only [map_mul,Complex.conj_conj] using h
    exact ppavNegFiberD_average p F T (u a) hInv x₀ h₀
  · intro L v
    have hQ:Q x=x:=d5GaussianDeckMean_idem _ (d5RectHalfScalar_add p) T
      (d5RectGermDeck_zero n p) (fun L L'=>d5RectGermDeck_add_degree4 hd L L' p)
      (fun i=>d5RectGermDeck_evenX n i p) (fun i=>d5RectGermDeck_evenY n i p) x₀
    have hX:T L x=x:=(d5GaussianDeckMean_fixed_iff _ (d5RectHalfScalar_add p) T
      (d5RectGermDeck_zero n p) (fun L L'=>d5RectGermDeck_add_degree4 hd L L' p)
      (fun i=>d5RectGermDeck_evenX n i p) (fun i=>d5RectGermDeck_evenY n i p) x).mp hQ L
    have h:=congrArg (fun x:d5BlockSection n p=>d5RectValue d p x v) hX
    change d5RectValue d p (d5RectGermDeck n L p x) v=_ at h
    rw [d5RectValue_deck] at h
    change d5RectDeckScalar n L v*conj (conj (d5RectValue d p x (v+ppavZCoord L.val)))=
      conj (conj (d5RectValue d p x v))
    simpa only [Complex.conj_conj] using h

private theorem ppavActualNegative2_descend (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=2) :
    ∃ W₁ W₂:ppavFixedRectSections (-(d5RectBlockDegree n)),
      (∀ a,ppavFixedRectD (-(d5RectBlockDegree n)) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a W₁=
        ppavUBlock z r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0) a) ∧
      (∀ a,ppavFixedRectD (-(d5RectBlockDegree n)) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a W₂=
        ppavUBlock z r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1) a) ∧
      ∀ L:LL,d5RectPairDeckFun n L (fun v=>conj (W₁.val v)) (fun v=>conj (W₂.val v))=
        ((fun v=>conj (W₁.val v)),(fun v=>conj (W₂.val v))) := by
  let p:=d5NodePointB r
  let d:=d5RectBlockDegree n
  let b:=-(fun j=>d5BlockWeight n j p)
  let u:=ppavUBlock z r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0)
  let v:=ppavUBlock z r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)
  obtain ⟨w,hw⟩:=ppavActualNegativeBlock_exact z r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0)
  obtain ⟨t,ht⟩:=ppavActualNegativeBlock_exact z r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)
  let x₀:=(ppavRectLiftGerm d p (ppavRectConjBack d w),ppavRectLiftGerm d p (ppavRectConjBack d t))
  let T:=fun L=>d5RectPairDeck n L p
  let Q:=d5GaussianDeckMean (d5RectHalfScalar p) T
  let x:=Q x₀
  let W₁:=ppavRectConj d (ppavRectFiberSection d p x.1)
  let W₂:=ppavRectConj d (ppavRectFiberSection d p x.2)
  have hD (a:Fin 3):ppavNegFiberPairD n p b a x=(u a,v a):=by
    let F:=ppavNegFiberPairD n p b a
    have h₀:F x₀=(u a,v a):=Prod.ext ((ppavNegFiberD_lift n p b a w).trans (hw a))
      ((ppavNegFiberD_lift n p b a t).trans (ht a))
    exact ppavNegFiberD_average p F T (u a,v a)
      (ppavNegFiberPairD_deck n p b a _ _ (ppavUBlock2_deck z r n hd a)) x₀ h₀
  refine ⟨W₁,W₂,fun a=>congrArg Prod.fst (hD a),fun a=>congrArg Prod.snd (hD a),?_⟩
  intro L
  have hQ:Q x=x:=d5GaussianDeckMean_idem _ (d5RectHalfScalar_add p) T
    (d5RectPairDeck_zero n p) (fun L L'=>d5RectPairDeck_add hd L L' p)
    (fun i=>d5RectPairDeck_evenX n i p) (fun i=>d5RectPairDeck_evenY n i p) x₀
  have hX:T L x=x:=(d5GaussianDeckMean_fixed_iff _ (d5RectHalfScalar_add p) T
    (d5RectPairDeck_zero n p) (fun L L'=>d5RectPairDeck_add hd L L' p)
    (fun i=>d5RectPairDeck_evenX n i p) (fun i=>d5RectPairDeck_evenY n i p) x).mp hQ L
  have h:=ppavRectPairDeck_value n p L x
  rw [show d5RectPairDeck n L p x=x from hX] at h
  change d5RectPairDeckFun n L (fun v=>conj (conj (d5RectValue d p x.1 v))) (fun v=>conj (conj (d5RectValue d p x.2 v)))=
    ((fun v=>conj (conj (d5RectValue d p x.1 v))),(fun v=>conj (conj (d5RectValue d p x.2 v))))
  simpa only [Complex.conj_conj,d5RectPairValue] using h.symm



private def ppavDesc4 (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=4) :=
  (ppavActualNegative4_descend z r n hd).choose

private def ppavDesc2₁ (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=2) :=
  (ppavActualNegative2_descend z r n hd).choose
private def ppavDesc2₂ (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=2) :=
  (ppavActualNegative2_descend z r n hd).choose_spec.choose

private def ppavDescVal (z:Z₀) (r:Fin 6) (i:Fin 10) : PV→ℂ :=
  let n:=d5BlockLabel i
  if hd:d5RectDegree n=4 then (ppavDesc4 z r n hd).val
  else if i=d5RowPairIndex n 0 then
    (ppavDesc2₁ z r n ((d5ActualCurve_degree_cases n).resolve_left hd)).val
  else (ppavDesc2₂ z r n ((d5ActualCurve_degree_cases n).resolve_left hd)).val

private theorem ppavDescVal4 (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=4) :
    ppavDescVal z r (d5RowStart n)=(ppavDesc4 z r n hd).val := by
  fin_cases n <;> norm_num [d5RectDegree] at hd <;> rfl

private theorem ppavDescVal2₁ (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=2) :
    ppavDescVal z r (d5RowPairIndex n 0)=(ppavDesc2₁ z r n hd).val := by
  fin_cases n <;> norm_num [d5RectDegree] at hd <;> rfl

private theorem ppavDescVal2₂ (z:Z₀) (r n:Fin 6) (hd:d5RectDegree n=2) :
    ppavDescVal z r (d5RowPairIndex n 1)=(ppavDesc2₂ z r n hd).val := by
  have h:d5RowPairIndex n 1≠d5RowPairIndex n 0:=by fin_cases n <;> decide
  fin_cases n <;> norm_num [d5RectDegree] at hd <;> rfl

private theorem ppavDescVal_smooth (z:Z₀) (r:Fin 6) (i:Fin 10) :
    ContDiff ℝ ∞ (ppavDescVal z r i) := by
  unfold ppavDescVal
  dsimp only
  split
  · exact (ppavDesc4 z r _ _).property.1
  · split
    · exact (ppavDesc2₁ z r _ _).property.1
    · exact (ppavDesc2₂ z r _ _).property.1

private theorem ppavDescVal_D (z:Z₀) (r:Fin 6) (i:Fin 10) (a:Fin 3) (v:PV) :
    d5RectD a (ppavDescVal z r i) v+
      (2*(Real.pi:ℂ)*(ppavNegativeDegrees i a:ℂ)*(d5RectY v a:ℂ)+ppavNegativeShift r i a)*ppavDescVal z r i v=
      ppavNegativeNormalized (ppavCentralNegativeOneForm z a) r i v := by
  let n:=d5BlockLabel i
  have h:=ppavBlockLabel_index i
  change (d5RectDegree n=4 ∧ i=d5RowStart n)∨
    (d5RectDegree n=2 ∧ (i=d5RowPairIndex n 0∨i=d5RowPairIndex n 1)) at h
  have hi:d5BlockLabel i=n:=rfl
  rw [ppavNegativeDegrees_eq,ppavNegativeShift_eq,hi]
  rcases h with ⟨hd,h⟩|⟨hd,h⟩
  · rw [h,ppavDescVal4 z r n hd]
    exact congrArg (fun f:ppavFixedRectSections (-(d5RectBlockDegree n))=>f.val v)
      ((ppavActualNegative4_descend z r n hd).choose_spec.1 a)
  · rcases h with h|h
    · rw [h,ppavDescVal2₁ z r n hd]
      exact congrArg (fun f:ppavFixedRectSections (-(d5RectBlockDegree n))=>f.val v)
        ((ppavActualNegative2_descend z r n hd).choose_spec.choose_spec.1 a)
    · rw [h,ppavDescVal2₂ z r n hd]
      exact congrArg (fun f:ppavFixedRectSections (-(d5RectBlockDegree n))=>f.val v)
        ((ppavActualNegative2_descend z r n hd).choose_spec.choose_spec.2.1 a)

private def ppavActualPrimitive (z:Z₀) (v:PV) : Matrix (Fin 10) (Fin 6) ℂ :=
  fun i r=>(ppavNegativeGauge r i v)⁻¹*ppavDescVal z r i v

private theorem ppavActualPrimitive_normalized (z:Z₀) (r:Fin 6) (i:Fin 10) :
    ppavNegativeNormalized (ppavActualPrimitive z) r i=ppavDescVal z r i := by
  funext v
  change ppavNegativeGauge r i v*((ppavNegativeGauge r i v)⁻¹*ppavDescVal z r i v)=_
  rw [←mul_assoc,mul_inv_cancel₀ (ppavNegativeGauge_ne r i v),one_mul]

private theorem ppavActualPrimitive_smooth (z:Z₀) (i:Fin 10) (r:Fin 6) :
    ContDiff ℝ ∞ (fun v=>ppavActualPrimitive z v i r) :=
  ((ppavNegativeGauge_smooth r i).inv (ppavNegativeGauge_ne r i)).mul (ppavDescVal_smooth z r i)

private theorem ppavActualPrimitive_D (z:Z₀) (a:Fin 3) (v:PV) :
    ppavRectMatrixD a (ppavActualPrimitive z) v=ppavCentralNegativeOneForm z a v := by
  ext i r
  have h:=ppavNegativeNormalized_D (ppavActualPrimitive z) r i a v
    ((ppavActualPrimitive_smooth z i r).differentiable (by simp) v)
  rw [ppavActualPrimitive_normalized,ppavDescVal_D] at h
  exact mul_left_cancel₀ (ppavNegativeGauge_ne r i v) h.symm

private theorem ppavActualPrimitive_posRow (z:Z₀) (r:Fin 6) :
    d5CentralDualRow (d5NodePointB r) (ppavMetricDualRow (ppavActualPrimitive z) r (d5NodePointB r)) := by
  let p:=d5NodePointB r
  let f:=ppavMetricDualRow (ppavActualPrimitive z) r p
  have he (i:Fin 10) (v:PV):d5RectRepresentative p f v i=conj (ppavDescVal z r i v):=by
    rw [←ppavActualPrimitive_normalized z r i,ppavNegativeNormalized_eq_dual,Complex.conj_conj]
  apply (d5CentralDualRow_blocks_iff p f).mpr
  constructor
  · intro n hd L v
    rw [he,he,ppavDescVal4 z r n hd]
    exact (ppavActualNegative4_descend z r n hd).choose_spec.2 L v
  · intro n hd L
    simp_rw [he,ppavDescVal2₁ z r n hd,ppavDescVal2₂ z r n hd]
    exact (ppavActualNegative2_descend z r n hd).choose_spec.choose_spec.2.2 L

private theorem ppavMetricDualRow_deck_converse (W:PV→Matrix (Fin 10) (Fin 6) ℂ)
    (hW:∀ r,d5CentralDualRow (d5NodePointB r) (ppavMetricDualRow W r (d5NodePointB r)))
    (v:PV) (L:LL) :
    ppavMetricDual W (v+ppavZCoord L.val)*ppavJE10 L v=ppavJ6 L*ppavMetricDual W v := by
  ext r i
  let p:=d5NodePointB r
  let v':=v+ppavZCoord L.val
  let lam:=d5FlatNodeGauge r p
  let χ:=Complex.exp (-2*(Real.pi:ℂ)*Complex.I*∑ i:Fin 3,p i*(ppavLatticeS L i:ℂ))
  let k:=Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L)
  have h:=hW r L v
  change ((lam v')⁻¹ • ppavMetricDual W v' r) ᵥ* ppavJE10 L v=
    χ • ((lam v)⁻¹ • ppavMetricDual W v r) at h
  rw [Matrix.smul_vecMul,smul_smul] at h
  have hh:=congrArg (fun f:Fin 10→ℂ=>lam v'*f i) h
  simp only [Pi.smul_apply,smul_eq_mul] at hh
  rw [←mul_assoc,mul_inv_cancel₀ (d5FlatNodeGauge_nonzero r p v'),one_mul] at hh
  rw [ppavJ6,Matrix.diagonal_mul]
  change (ppavMetricDual W v' r ᵥ* ppavJE10 L v) i=k*ppavMetricDual W v r i
  rw [hh]
  have hfac:=d5FlatNodeGauge_factor r p v L
  have hexp : Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(∑ i:Fin 3,p i*(ppavLatticeS L i:ℂ))+
      2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L)=χ*k⁻¹ := by
    unfold χ k
    rw [←Complex.exp_neg,←Complex.exp_add]
    congr 1;ring
  rw [hexp] at hfac
  have hscalar:lam v'*(χ*(lam v)⁻¹)=k := by
    change lam v'*(χ*k⁻¹)=lam v at hfac
    have hk:k≠0:=Complex.exp_ne_zero _
    have hfac':lam v'*χ=k*lam v:=by field_simp [hk] at hfac; exact hfac
    rw [←mul_assoc,hfac',mul_assoc,mul_inv_cancel₀ (d5FlatNodeGauge_nonzero _ _ _),mul_one]
  rw [←mul_assoc,hscalar]

private theorem ppavMetricDual_deck_converse (W:PV→Matrix (Fin 10) (Fin 6) ℂ) (v:PV) (L:LL)
    (h:ppavMetricDual W (v+ppavZCoord L.val)*ppavJE10 L v=ppavJ6 L*ppavMetricDual W v) :
    W (v+ppavZCoord L.val)*ppavJ6 L=ppavJE10 L v*W v := by
  let J:=ppavJE10 L v
  let K:=ppavJ6 L
  let v':=v+ppavZCoord L.val
  have hM (u:PV):ppavMetricDual W u*ppavD10 u=(W u)ᴴ := by
    rw [ppavMetricDual,Matrix.mul_assoc,ppavD10Inv_mul,Matrix.mul_one]
  have he:=congrArg (fun M:Matrix (Fin 6) (Fin 10) ℂ=>M*ppavD10 v*Jᴴ) h
  have hw:(W v')ᴴ=K*(W v)ᴴ*Jᴴ := by
    calc
      _=ppavMetricDual W v'*(J*ppavD10 v*Jᴴ):=by rw [show J*ppavD10 v*Jᴴ=ppavD10 v' from ppavJE10_mul_D10 L v,hM]
      _=(ppavMetricDual W v'*J)*ppavD10 v*Jᴴ:=by simp only [Matrix.mul_assoc]
      _=(K*ppavMetricDual W v)*ppavD10 v*Jᴴ:=he
      _=_:=by rw [Matrix.mul_assoc K, hM]
  have hC:=congrArg Matrix.conjTranspose hw
  rw [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose] at hC
  change W v'*K=J*W v
  rw [hC,Matrix.mul_assoc,Matrix.mul_assoc,ppavJ6_conjTranspose_mul,Matrix.mul_one]

private theorem ppavActualPrimitive_deck (z:Z₀) (v:PV) (L:LL) :
    ppavActualPrimitive z (v+ppavZCoord L.val)*ppavJ6 L=ppavJE10 L v*ppavActualPrimitive z v :=
  ppavMetricDual_deck_converse _ _ _ (ppavMetricDualRow_deck_converse _
    (ppavActualPrimitive_posRow z) v L)

end NegativeDeckDescent

section HolomorphicBlockEndomorphisms

local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "MatA" => Matrix (Fin 10) (Fin 10) ℂ

private def ppavEndDegree (i j:Fin 10) : Fin 3→ℤ :=
  d5RectBlockDegree (d5BlockLabel j)-d5RectBlockDegree (d5BlockLabel i)

private def ppavEndWeight (i j:Fin 10) : Fin 3→ℂ :=
  fun a=>d5BlockWeight (d5BlockLabel j) a 0-d5BlockWeight (d5BlockLabel i) a 0

private def ppavEndGauge (i j:Fin 10) (v:PV) : ℂ :=
  d5RectGauge (d5BlockLabel j) 0 v*(d5RectGauge (d5BlockLabel i) 0 v)⁻¹

private theorem ppavEndGauge_ne (i j:Fin 10) (v:PV) : ppavEndGauge i j v≠0 :=
  mul_ne_zero (d5RectGauge_ne _ _ _) (inv_ne_zero (d5RectGauge_ne _ _ _))

private theorem ppavEndGauge_smooth (i j:Fin 10) : ContDiff ℝ ∞ (ppavEndGauge i j) :=
  (ppavRectGauge_smooth _ _).mul ((ppavRectGauge_smooth _ _).inv fun v=>d5RectGauge_ne _ _ v)

private theorem ppavRectGauge_D_weight (n:Fin 6) (p v:PV) (a:Fin 3) :
    d5RectD a (d5RectGauge n p) v=
      -(2*(Real.pi:ℂ)*(d5RectBlockDegree n a:ℂ)*(d5RectY v a:ℂ)+d5BlockWeight n a p)*d5RectGauge n p v := by
  rw [d5RectGauge_D]
  unfold d5RectBlockDegree d5BlockWeight
  split_ifs <;> push_cast <;> ring

private theorem ppavEndGauge_D (i j:Fin 10) (a:Fin 3) (v:PV) :
    d5RectD a (ppavEndGauge i j) v=
      -(2*(Real.pi:ℂ)*(ppavEndDegree i j a:ℂ)*(d5RectY v a:ℂ)+ppavEndWeight i j a)*ppavEndGauge i j v := by
  let gi:=d5RectGauge (d5BlockLabel i) 0
  let gj:=d5RectGauge (d5BlockLabel j) 0
  have he: (fun v=>ppavEndGauge i j v*gi v)=gj:=by
    funext v
    change gj v*(gi v)⁻¹*gi v=gj v
    rw [mul_assoc,inv_mul_cancel₀ (d5RectGauge_ne _ _ _),mul_one]
  have h:=d5RectD_mul a ((ppavEndGauge_smooth i j).differentiable (by simp) v)
    ((ppavRectGauge_smooth (d5BlockLabel i) 0).differentiable (by simp) v)
  rw [he] at h
  change d5RectD a gj v=ppavEndGauge i j v*d5RectD a gi v+gi v*d5RectD a (ppavEndGauge i j) v at h
  unfold gi gj at h
  rw [ppavRectGauge_D_weight,ppavRectGauge_D_weight] at h
  apply mul_right_cancel₀ (d5RectGauge_ne (d5BlockLabel i) 0 v)
  have hex:=congrFun he v
  unfold ppavEndDegree ppavEndWeight
  simp only [Pi.sub_apply,Int.cast_sub]
  change _ = _ at h
  linear_combination -h + (2*(Real.pi:ℂ)*(d5RectBlockDegree (d5BlockLabel j) a:ℂ)*(d5RectY v a:ℂ)+d5BlockWeight (d5BlockLabel j) a 0)*hex

private def ppavEndNormalized (A:PV→MatA) (i j:Fin 10) (v:PV) : ℂ :=
  ppavEndGauge i j v*A v i j

private theorem ppavEndNormalized_deck (A:PV→MatA)
    (hA:∀ (v:PV) (L:LL),A (v+ppavZCoord L.val)*ppavJE10 L v=ppavJE10 L v*A v)
    (i j:Fin 10) (v:PV) (L:LL)
    (hm:∀ a,ppavLatticeM L a%2=0) (hs:∀ a,ppavLatticeS L a%2=0) :
    d5RectDeckScalar (d5BlockLabel j) L v*ppavEndNormalized A i j (v+ppavZCoord L.val)=
      d5RectDeckScalar (d5BlockLabel i) L v*ppavEndNormalized A i j v := by
  let m:=d5BlockLabel i
  let n:=d5BlockLabel j
  let w:=v+ppavZCoord L.val
  let gm:=d5RectGauge m 0
  let gn:=d5RectGauge n 0
  let Jm:=d5RectJ m L v
  let Jn:=d5RectJ n L v
  let sm:=d5RectDeckScalar m L v
  let sn:=d5RectDeckScalar n L v
  have hM:gm v*Jm=sm*gm w:=by
    simpa [gm,Jm,sm,w] using d5RectDeckScalar_formula m 0 v L
  have hN:gn v*Jn=sn*gn w:=by
    simpa [gn,Jn,sn,w] using d5RectDeckScalar_formula n 0 v L
  have hh:=hA v L
  rw [d5RectJ_diagonal L v hm hs] at hh
  have h:=congrArg (fun M:MatA=>M i j) hh
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at h
  change A w i j*Jn=Jm*A v i j at h
  have he:(gm w)⁻¹*Jm=sm*(gm v)⁻¹:=by
    have hm₁:gm w≠0:=d5RectGauge_ne _ _ _
    have hm₂:gm v≠0:=d5RectGauge_ne _ _ _
    apply mul_left_cancel₀ (d5RectGauge_ne m 0 w)
    apply mul_right_cancel₀ (d5RectGauge_ne m 0 v)
    calc
      gm w*((gm w)⁻¹*Jm)*gm v=gm v*Jm:=by field_simp [hm₁,hm₂]
      _=sm*gm w:=hM
      _=gm w*(sm*(gm v)⁻¹)*gm v:=by field_simp [hm₁,hm₂]
  change sn*(gn w*(gm w)⁻¹*A w i j)=sm*(gn v*(gm v)⁻¹*A v i j)
  calc
    _=(sn*gn w)*(gm w)⁻¹*A w i j:=by ring
    _=gn v*((gm w)⁻¹*(A w i j*Jn)):=by rw [←hN];ring
    _=gn v*((gm w)⁻¹*Jm)*A v i j:=by rw [h];ring
    _=_:=by rw [he];ring

private theorem ppavEndNormalized_periods (A:PV→MatA)
    (hA:∀ (v:PV) (L:LL),A (v+ppavZCoord L.val)*ppavJE10 L v=ppavJE10 L v*A v)
    (i j:Fin 10) : d5RectPeriods (ppavEndDegree i j) (ppavEndNormalized A i j) := by
  constructor
  · intro a v
    have h:=ppavEndNormalized_deck A hA i j v (d5LatticeEvenX a)
      (fun k=>by rw [(d5LatticeEvenX_coords a).1];by_cases h:k=a <;> simp [h])
      (fun k=>by rw [(d5LatticeEvenX_coords a).2];simp)
    rwa [d5RectDeckScalar_evenX,d5RectDeckScalar_evenX,one_mul,one_mul,d5LatticeEvenX_shift] at h
  · intro a v
    have h:=ppavEndNormalized_deck A hA i j v (d5LatticeEvenY a)
      (fun k=>by rw [(d5LatticeEvenY_coords a).1];simp)
      (fun k=>by rw [(d5LatticeEvenY_coords a).2];by_cases h:k=a <;> simp [h])
    rw [d5RectDeckScalar_evenY,d5RectDeckScalar_evenY,d5LatticeEvenY_shift] at h
    apply mul_left_cancel₀ (show d5AxisPhase (-(d5RectBlockDegree (d5BlockLabel j) a)) (d5RectX v a)≠0 from Complex.exp_ne_zero _)
    rw [h,←mul_assoc,d5AxisPhase_add]
    congr 2
    simp [ppavEndDegree]
    ring

private def ppavEndSection (A:PV→MatA) (hs:∀ i j,ContDiff ℝ ∞ (fun v=>A v i j))
    (hA:∀ (v:PV) (L:LL),A (v+ppavZCoord L.val)*ppavJE10 L v=ppavJE10 L v*A v)
    (i j:Fin 10) : ppavFixedRectSections (ppavEndDegree i j) :=
  ⟨ppavEndNormalized A i j,(ppavEndGauge_smooth i j).mul (hs i j),ppavEndNormalized_periods A hA i j⟩

private theorem ppavEndSection_closed (A:PV→MatA) (hs:∀ i j,ContDiff ℝ ∞ (fun v=>A v i j))
    (hA:∀ (v:PV) (L:LL),A (v+ppavZCoord L.val)*ppavJE10 L v=ppavJE10 L v*A v)
    (hD:∀ a v,ppavRectMatrixD a A v=0) (i j:Fin 10) (a:Fin 3) :
    ppavFixedRectD (ppavEndDegree i j) (ppavEndWeight i j) a (ppavEndSection A hs hA i j)=0 := by
  apply Subtype.ext
  funext v
  have h:d5RectD a (fun v=>A v i j) v=0:=congrArg (fun M:MatA=>M i j) (hD a v)
  change d5RectD a (fun v=>ppavEndGauge i j v*A v i j) v+
    (2*(Real.pi:ℂ)*(ppavEndDegree i j a:ℂ)*(d5RectY v a:ℂ)+ppavEndWeight i j a)*(ppavEndGauge i j v*A v i j)=0
  rw [d5RectD_mul a ((ppavEndGauge_smooth i j).differentiable (by simp) v)
    ((hs i j).differentiable (by simp) v),h,ppavEndGauge_D]
  ring


private theorem ppavFixedRectD_kernel_flat (d:Fin 3→ℤ) (b:Fin 3→ℂ) (a:Fin 3)
    (hd:d a=0) (hb:‖b a‖<3*Real.pi/2) (hb₀:b a≠0)
    (f:ppavFixedRectSections d) (hf:ppavFixedRectD d b a f=0) : f=0 := by
  have h:ppavFixedRectS d a hd (b a) hb (ppavFixedRectD d b a f)=f-ppavFixedRectP d a hd f:=
    (ppavFixedRect_flat_inverse d b a hd hb f).2
  rw [hf,map_zero] at h
  have he:f=ppavFixedRectP d a hd f:=sub_eq_zero.mp h.symm
  have hz:=hf
  rw [he,ppavFixedRectP_onMean,←he] at hz
  exact (smul_eq_zero.mp hz).resolve_left hb₀

private theorem ppavFixedRectD_kernel_constant (f:ppavFixedRectSections (0:Fin 3→ℤ))
    (hf:∀ a,ppavFixedRectD 0 0 a f=0) :
    ∃ c:ℂ,∀ v:PV,f.val v=c := by
  have he (a:Fin 3):f=ppavFixedRectP 0 a rfl f := by
    have h:ppavFixedRectS 0 a rfl 0 ppavZeroShiftSmall (ppavFixedRectD 0 0 a f)=f-ppavFixedRectP 0 a rfl f:=
      (ppavFixedRect_flat_inverse 0 0 a rfl ppavZeroShiftSmall f).2
    rw [hf,map_zero] at h
    exact sub_eq_zero.mp h.symm
  have h:=ppavTraceMean_allMean 0 1 2 (by decide) (by decide) (by decide) f
  rw [←he 1,←he 2,←he 0] at h
  exact ⟨ppavTraceMean 0 1 2 f,fun v=>congrArg (fun f:ppavFixedRectSections (0:Fin 3→ℤ)=>f.val v) h⟩

private theorem ppavBlockDistinctFlatWeight (m n:Fin 6) (hne:m≠n) (haxis:d5ProbeDir m=d5ProbeDir n) :
    ∃ a:Fin 3,a≠d5ProbeDir m ∧
      ((d5BlockWeight n a 0-d5BlockWeight m a 0)=(Real.pi:ℂ)*Complex.I ∨
        (d5BlockWeight n a 0-d5BlockWeight m a 0)=-(Real.pi:ℂ)*Complex.I) := by
  fin_cases m <;> fin_cases n <;> norm_num [d5ProbeDir] at haxis <;> try contradiction
  case «0».«3» =>
    refine ⟨1,by decide,?_⟩
    left
    norm_num [d5BlockWeight,d5RectGaugeWeight,d5RectBaseReal,d5ProbePointB,d5ProbeDir]
    ring
  case «3».«0» =>
    refine ⟨1,by decide,?_⟩
    right
    norm_num [d5BlockWeight,d5RectGaugeWeight,d5RectBaseReal,d5ProbePointB,d5ProbeDir]
    ring
  case «1».«4» =>
    refine ⟨0,by decide,?_⟩
    left
    norm_num [d5BlockWeight,d5RectGaugeWeight,d5RectBaseReal,d5ProbePointB,d5ProbeDir]
    ring
  case «4».«1» =>
    refine ⟨0,by decide,?_⟩
    right
    norm_num [d5BlockWeight,d5RectGaugeWeight,d5RectBaseReal,d5ProbePointB,d5ProbeDir]
    ring
  case «2».«5» =>
    refine ⟨0,by decide,?_⟩
    left
    norm_num [d5BlockWeight,d5RectGaugeWeight,d5RectBaseReal,d5ProbePointB,d5ProbeDir]
    ring
  case «5».«2» =>
    refine ⟨0,by decide,?_⟩
    right
    norm_num [d5BlockWeight,d5RectGaugeWeight,d5RectBaseReal,d5ProbePointB,d5ProbeDir]
    ring

private theorem ppavHolomorphicA_off_block (A:PV→MatA) (hs:∀ i j,ContDiff ℝ ∞ (fun v=>A v i j))
    (hA:∀ (v:PV) (L:LL),A (v+ppavZCoord L.val)*ppavJE10 L v=ppavJE10 L v*A v)
    (hD:∀ a v,ppavRectMatrixD a A v=0) (i j:Fin 10) (hij:d5BlockLabel i≠d5BlockLabel j) (v:PV) :
    A v i j=0 := by
  let m:=d5BlockLabel i
  let n:=d5BlockLabel j
  let f:=ppavEndSection A hs hA i j
  have hf (a:Fin 3):ppavFixedRectD (ppavEndDegree i j) (ppavEndWeight i j) a f=0:=
    ppavEndSection_closed A hs hA hD i j a
  have hz:f=0:=by
    by_cases haxis:d5ProbeDir m=d5ProbeDir n
    · obtain ⟨a,ha,hb⟩:=ppavBlockDistinctFlatWeight m n hij haxis
      have hd:ppavEndDegree i j a=0:=by
        change d5RectBlockDegree n a-d5RectBlockDegree m a=0
        rw [d5RectBlockDegree_flat n a (fun h=>ha (h.trans haxis.symm)),d5RectBlockDegree_flat m a ha,sub_self]
      have hbn:‖ppavEndWeight i j a‖=Real.pi:=by
        change ‖d5BlockWeight n a 0-d5BlockWeight m a 0‖=_
        rcases hb with h|h <;> rw [h] <;> simp
      apply ppavFixedRectD_kernel_flat _ _ a hd
      · rw [hbn];nlinarith [Real.pi_pos]
      · intro h
        rw [h,norm_zero] at hbn
        exact Real.pi_ne_zero hbn.symm
      · exact hf a
    · have hd:ppavEndDegree i j (d5ProbeDir m)<0:=by
        change d5RectBlockDegree n (d5ProbeDir m)-d5RectBlockDegree m (d5ProbeDir m)<0
        rw [d5RectBlockDegree_flat n _ haxis,d5RectBlockDegree_active,zero_sub]
        exact neg_neg_of_pos (d5RectDegree_pos m)
      exact ppavFixedRectD_kernel_negative _ _ _ hd f (hf _)
  have he:=congrArg (fun f:ppavFixedRectSections (ppavEndDegree i j)=>f.val v) hz
  change ppavEndGauge i j v*A v i j=0 at he
  exact (mul_eq_zero.mp he).resolve_left (ppavEndGauge_ne i j v)

private theorem ppavHolomorphicA_same_block_constant (A:PV→MatA)
    (hs:∀ i j,ContDiff ℝ ∞ (fun v=>A v i j))
    (hA:∀ (v:PV) (L:LL),A (v+ppavZCoord L.val)*ppavJE10 L v=ppavJE10 L v*A v)
    (hD:∀ a v,ppavRectMatrixD a A v=0) (i j:Fin 10) (hij:d5BlockLabel i=d5BlockLabel j) :
    ∀ v:PV,A v i j=A 0 i j := by
  have hd:ppavEndDegree i j=0:=by simp [ppavEndDegree,hij]
  have hb:ppavEndWeight i j=0:=by funext a;simp [ppavEndWeight,hij]
  have hg:∀ v:PV,ppavEndGauge i j v=1:=by
    intro v
    unfold ppavEndGauge
    rw [hij,mul_inv_cancel₀ (d5RectGauge_ne _ _ _)]
  let f:ppavFixedRectSections (0:Fin 3→ℤ):=⟨fun v=>A v i j,hs i j,by
    have ht:=ppavEndNormalized_periods A hA i j
    rw [hd] at ht
    rw [show ppavEndNormalized A i j=(fun v=>A v i j) from funext fun v=>by simp [ppavEndNormalized,hg]] at ht
    exact ht⟩
  have hf (a:Fin 3):ppavFixedRectD 0 0 a f=0:=by
    apply Subtype.ext
    funext v
    change d5RectD a (fun v=>A v i j) v+_ * _=0
    have h:d5RectD a (fun v=>A v i j) v=0:=congrArg (fun M:MatA=>M i j) (hD a v)
    simp [h]
  obtain ⟨c,hc⟩:=ppavFixedRectD_kernel_constant f hf
  intro v
  exact (hc v).trans (hc 0).symm

private theorem ppavHolomorphicA_constant (A:PV→MatA)
    (hs:∀ i j,ContDiff ℝ ∞ (fun v=>A v i j))
    (hA:∀ (v:PV) (L:LL),A (v+ppavZCoord L.val)*ppavJE10 L v=ppavJE10 L v*A v)
    (hD:∀ a v,ppavRectMatrixD a A v=0) :
    ∀ v:PV,A v=A 0 := by
  intro v
  ext i j
  by_cases h:d5BlockLabel i=d5BlockLabel j
  · exact ppavHolomorphicA_same_block_constant A hs hA hD i j h v
  · rw [ppavHolomorphicA_off_block A hs hA hD i j h v,ppavHolomorphicA_off_block A hs hA hD i j h 0]


private theorem ppavFixedRectD_kernel_nonresonant (d:Fin 3→ℤ) (b:Fin 3→ℂ) (a:Fin 3)
    (hd:d a=0) (h:∀ m:ℤ×ℤ,b a+d5DoubleModeLinear m≠0)
    (f:ppavFixedRectSections d) (hf:ppavFixedRectD d b a f=0) : f=0 := by
  obtain ⟨m,hm⟩:=d5FlatCharacter_small (b a)
  let f':=ppavFixedChar d a (-m) f
  let b':=ppavShiftWeight b a m
  have hD:ppavFixedRectD d b' a f'=0:=by
    apply ppavFixedChar_injective d a m
    rw [map_zero,←ppavFixedChar_D,ppavFixedChar_inverse,hf]
  have hb:‖b' a‖<3*Real.pi/2:=by
    change ‖ppavShiftWeight b a m a‖<_
    rw [ppavShiftWeight_self,add_comm]
    exact hm
  have hn:b' a≠0:=by change ppavShiftWeight b a m a≠0;rw [ppavShiftWeight_self];exact h m
  have he:=ppavFixedRectD_kernel_flat d b' a hd hb hn f' hD
  have hF:=ppavFixedChar_inverse d a m f
  change ppavFixedChar d a m f'=f at hF
  rw [he,map_zero] at hF
  exact hF.symm

local notation "MatB" => Matrix (Fin 6) (Fin 6) ℂ

private def ppavBWeight (r s:Fin 6) : Fin 3→ℂ :=
  fun a=>d5NodeFlatWeight s a 0-d5NodeFlatWeight r a 0

private def ppavBGauge (r s:Fin 6) (v:PV) : ℂ :=
  d5FlatNodeGauge s 0 v*(d5FlatNodeGauge r 0 v)⁻¹

private theorem ppavBGauge_ne (r s:Fin 6) (v:PV) : ppavBGauge r s v≠0 :=
  mul_ne_zero (d5FlatNodeGauge_nonzero _ _ _) (inv_ne_zero (d5FlatNodeGauge_nonzero _ _ _))

private theorem ppavBGauge_smooth (r s:Fin 6) : ContDiff ℝ ∞ (ppavBGauge r s) :=
  (d5FlatNodeGauge_smooth s 0).mul ((d5FlatNodeGauge_smooth r 0).inv (d5FlatNodeGauge_nonzero r 0))

private theorem ppavBGauge_D (r s:Fin 6) (a:Fin 3) (v:PV) :
    d5RectD a (ppavBGauge r s) v= -ppavBWeight r s a*ppavBGauge r s v := by
  let gr:=d5FlatNodeGauge r 0
  let gs:=d5FlatNodeGauge s 0
  have he: (fun v=>ppavBGauge r s v*gr v)=gs:=by
    funext v
    change gs v*(gr v)⁻¹*gr v=gs v
    rw [mul_assoc,inv_mul_cancel₀ (d5FlatNodeGauge_nonzero _ _ _),mul_one]
  have h:=d5RectD_mul a ((ppavBGauge_smooth r s).differentiable (by simp) v)
    ((d5FlatNodeGauge_smooth r 0).differentiable (by simp) v)
  rw [he] at h
  change d5RectD a gs v=ppavBGauge r s v*d5RectD a gr v+gr v*d5RectD a (ppavBGauge r s) v at h
  unfold gr gs at h
  rw [d5FlatNodeGauge_D,d5FlatNodeGauge_D] at h
  apply mul_right_cancel₀ (d5FlatNodeGauge_nonzero r 0 v)
  have hex:=congrFun he v
  unfold ppavBWeight d5NodeFlatWeight
  linear_combination -h - (4*(Real.pi:ℂ)*Complex.I*((0:PV) a-d5NodePointB s a))*hex

private theorem ppavFlatNodeGauge_translation (r:Fin 6) (L:LL) (v:PV) :
    d5FlatNodeGauge r 0 (v+ppavZCoord L.val)=
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L)*d5FlatNodeGauge r 0 v := by
  have h:=d5FlatNodeGauge_factor r 0 v L
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero,zero_add] at h
  apply mul_right_cancel₀ (Complex.exp_ne_zero (2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L))
  rw [h,mul_right_comm,←Complex.exp_add]
  simp

private def ppavBNormalized (B:PV→MatB) (r s:Fin 6) (v:PV) : ℂ :=
  ppavBGauge r s v*B v r s

private theorem ppavBNormalized_translation (B:PV→MatB)
    (hB:∀ (v:PV) (L:LL),B (v+ppavZCoord L.val)*ppavJ6 L=ppavJ6 L*B v)
    (r s:Fin 6) (L:LL) (v:PV) :
    ppavBNormalized B r s (v+ppavZCoord L.val)=ppavBNormalized B r s v := by
  have h:=hB v L
  rw [ppavJ6] at h
  have he:=congrArg (fun M:MatB=>M r s) h
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at he
  unfold ppavBNormalized ppavBGauge
  rw [ppavFlatNodeGauge_translation,ppavFlatNodeGauge_translation,mul_inv,show
    Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB s L)*d5FlatNodeGauge s 0 v*
      ((Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L))⁻¹*(d5FlatNodeGauge r 0 v)⁻¹)*
      B (v+ppavZCoord L.val) r s =
    d5FlatNodeGauge s 0 v*(d5FlatNodeGauge r 0 v)⁻¹*
      ((Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L))⁻¹*
        (B (v+ppavZCoord L.val) r s*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB s L))) by ring]
  rw [he]
  let kr:=Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L)
  change _*(kr⁻¹*(kr*B v r s))=_
  rw [←mul_assoc kr⁻¹,inv_mul_cancel₀ (Complex.exp_ne_zero _),one_mul]

private theorem ppavBNormalized_periods (B:PV→MatB)
    (hB:∀ (v:PV) (L:LL),B (v+ppavZCoord L.val)*ppavJ6 L=ppavJ6 L*B v)
    (r s:Fin 6) : d5RectPeriods 0 (ppavBNormalized B r s) := by
  constructor
  · intro a v
    simpa only [d5LatticeEvenX_shift] using ppavBNormalized_translation B hB r s (d5LatticeEvenX a) v
  · intro a v
    simpa [d5LatticeEvenY_shift,d5AxisPhase]
      using ppavBNormalized_translation B hB r s (d5LatticeEvenY a) v

private def ppavBSection (B:PV→MatB) (hs:∀ r s,ContDiff ℝ ∞ (fun v=>B v r s))
    (hB:∀ (v:PV) (L:LL),B (v+ppavZCoord L.val)*ppavJ6 L=ppavJ6 L*B v)
    (r s:Fin 6) : ppavFixedRectSections 0 :=
  ⟨ppavBNormalized B r s,(ppavBGauge_smooth r s).mul (hs r s),ppavBNormalized_periods B hB r s⟩

private theorem ppavBSection_closed (B:PV→MatB) (hs:∀ r s,ContDiff ℝ ∞ (fun v=>B v r s))
    (hB:∀ (v:PV) (L:LL),B (v+ppavZCoord L.val)*ppavJ6 L=ppavJ6 L*B v)
    (hD:∀ a v,ppavRectMatrixD a B v=0) (r s:Fin 6) (a:Fin 3) :
    ppavFixedRectD 0 (ppavBWeight r s) a (ppavBSection B hs hB r s)=0 := by
  apply Subtype.ext
  funext v
  have h:d5RectD a (fun v=>B v r s) v=0:=congrArg (fun M:MatB=>M r s) (hD a v)
  rw [ppavFixedRectD_apply]
  change d5RectD a (fun v=>ppavBGauge r s v*B v r s) v+
    (2*(Real.pi:ℂ)*((0:ℤ):ℂ)*(d5RectY v a:ℂ)+ppavBWeight r s a)*(ppavBGauge r s v*B v r s)=0
  rw [d5RectD_mul a ((ppavBGauge_smooth r s).differentiable (by simp) v)
    ((hs r s).differentiable (by simp) v),h,ppavBGauge_D]
  simp only [Int.cast_zero,mul_zero,zero_add]
  ring

private theorem ppavDistinctNodes_real (r s:Fin 6) (h:r≠s) :
    ∃ a:Fin 3, (d5NodePointB s a-d5NodePointB r a).re=1/4∨
      (d5NodePointB s a-d5NodePointB r a).re= -(1/4) := by
  fin_cases r <;> fin_cases s <;> try contradiction
  case «0».«1» =>
    refine ⟨1,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «0».«2» =>
    refine ⟨1,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «0».«3» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «0».«4» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «0».«5» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «1».«0» =>
    refine ⟨1,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «1».«2» =>
    refine ⟨2,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «1».«3» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «1».«4» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «1».«5» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «2».«0» =>
    refine ⟨1,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «2».«1» =>
    refine ⟨2,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «2».«3» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «2».«4» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «2».«5» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «3».«0» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «3».«1» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «3».«2» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «3».«4» =>
    refine ⟨1,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «3».«5» =>
    refine ⟨1,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «4».«0» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «4».«1» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «4».«2» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «4».«3» =>
    refine ⟨1,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «4».«5» =>
    refine ⟨2,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «5».«0» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «5».«1» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «5».«2» =>
    refine ⟨0,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «5».«3» =>
    refine ⟨1,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]
  case «5».«4» =>
    refine ⟨2,?_⟩
    norm_num [d5NodePointB,d5ProbePointB,d5NodePlusParameter,d5NodePlusU,d5NodePlusV,Complex.sub_re,Complex.add_re,Complex.mul_re]

private theorem ppavDistinctNodes_nonresonant (r s:Fin 6) (h:r≠s) :
    ∃ a:Fin 3,∀ m:ℤ×ℤ,ppavBWeight r s a+d5DoubleModeLinear m≠0 := by
  obtain ⟨a,ha⟩:=ppavDistinctNodes_real r s h
  refine ⟨a,fun m hm=>?_⟩
  have he:ppavBWeight r s a=4*(Real.pi:ℂ)*Complex.I*(d5NodePointB s a-d5NodePointB r a):=by
    unfold ppavBWeight d5NodeFlatWeight
    ring
  rw [he] at hm
  have hi:=congrArg Complex.im hm
  simp [d5DoubleModeLinear,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_re] at hi
  simp only [Complex.sub_re] at ha
  have H:2*((d5NodePointB s a).re-(d5NodePointB r a).re)+(m.2:ℝ)=0 := by
    apply mul_left_cancel₀ (show (2:ℝ)*Real.pi≠0 by positivity)
    linear_combination hi
  rcases ha with ha|ha
  · have h':(2*m.2:ℤ)= -1:=by exact_mod_cast (show 2*(m.2:ℝ)= -1 by linarith)
    omega
  · have h':(2*m.2:ℤ)= 1:=by exact_mod_cast (show 2*(m.2:ℝ)= 1 by linarith)
    omega

private theorem ppavHolomorphicB_scalar_entries (B:PV→MatB)
    (hs:∀ r s,ContDiff ℝ ∞ (fun v=>B v r s))
    (hB:∀ (v:PV) (L:LL),B (v+ppavZCoord L.val)*ppavJ6 L=ppavJ6 L*B v)
    (hD:∀ a v,ppavRectMatrixD a B v=0) :
    ∀ v:PV,B v=Matrix.diagonal (fun r=>B 0 r r) := by
  intro v
  ext r s
  by_cases h:r=s
  · subst s
    let f:=ppavBSection B hs hB r r
    have hD' (a:Fin 3):ppavFixedRectD 0 0 a f=0:=by
      have e:ppavBWeight r r=0:=by funext a;simp [ppavBWeight]
      rw [←e]
      exact ppavBSection_closed B hs hB hD r r a
    obtain ⟨c,hc⟩:=ppavFixedRectD_kernel_constant f hD'
    have hv (v:PV):f.val v=B v r r:=by
      change ppavBGauge r r v*B v r r=_
      unfold ppavBGauge
      rw [mul_inv_cancel₀ (d5FlatNodeGauge_nonzero _ _ _),one_mul]
    rw [←hv v,Matrix.diagonal_apply_eq,←hv 0,hc,hc]
  · obtain ⟨a,ha⟩:=ppavDistinctNodes_nonresonant r s h
    let f:=ppavBSection B hs hB r s
    have hz:=ppavFixedRectD_kernel_nonresonant 0 (ppavBWeight r s) a rfl ha f (ppavBSection_closed B hs hB hD r s a)
    have he:=congrArg (fun f:ppavFixedRectSections (0:Fin 3→ℤ)=>f.val v) hz
    change ppavBGauge r s v*B v r s=0 at he
    rw [(mul_eq_zero.mp he).resolve_left (ppavBGauge_ne r s v),Matrix.diagonal_apply_ne _ h]


private theorem ppavGBlock2_detect (r n:Fin 6) (hd:d5RectDegree n=2)
    (hn:n=r∨n=d5NodeNext r) (a b:ℂ)
    (h:∀ v:PV,ppavGNormalized r (d5RowPairIndex n 0) v*a+
      ppavGNormalized r (d5RowPairIndex n 1) v*b=0) : a=0∧b=0 := by
  let j:=d5ProbeDir n
  let k:=j+1
  let hJ:(j:Fin 3)≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  let L:=d5RealPair j k hJ
  let f:=ppavGNormalized r (d5RowPairIndex n 0)
  let g:=ppavGNormalized r (d5RowPairIndex n 1)
  have hM:ppavLatticeM L j=1:=by
    rw [d5RealPair_M]
    simp [hJ]
  have hS:ppavLatticeS L j=0:=by rw [(d5RealPair_coords j k hJ).2];rfl
  have hF (v:PV):f v*a-g v*b=0:=by
    let w:=v+ppavZCoord L.val
    let t:=d5RectDeckScalar n L v
    have hdck:=ppavGBlock2_deck r n hd L
    have h₁:=congrArg (fun z:(PV→ℂ)×(PV→ℂ)=>z.1 v) hdck
    have h₂:=congrArg (fun z:(PV→ℂ)×(PV→ℂ)=>z.2 v) hdck
    change d5RectPairDeckFun n L f g = (f,g) at hdck
    simp only [d5RectPairDeckFun,show d5ProbeDir n=j from rfl,hM,hS,Int.zero_emod,ite_true,zpow_one] at h₁ h₂
    change t*f w=f v at h₁
    change -1*(t*g w)=g v at h₂
    have hW:=h w
    change f w*a+g w*b=0 at hW
    linear_combination t*hW-a*h₁+b*h₂
  obtain ⟨v,hv⟩:=d5G0_incident_row_nonzero r n hn
  have hf:f v≠0:=by
    intro h0
    have hP:=ppavGNormalized_product r (d5RowStart n) v
    have he:d5RowPairIndex n 0=d5RowStart n:=by rfl
    change ppavGNormalized r (d5RowStart n) v=0 at h0
    rw [h0,mul_zero] at hP
    exact hv hP.symm
  have ha:a=0:=by
    apply mul_left_cancel₀ hf
    rw [mul_zero]
    have h₁:=h v
    change f v*a+g v*b=0 at h₁
    linear_combination (h₁+hF v)/2
  have hG:g (v+ppavZCoord d5LatticeHalfY.val)≠0:=by
    have h₁:=congrArg (fun z:(PV→ℂ)×(PV→ℂ)=>z.1 v) (ppavGBlock2_deck r n hd d5LatticeHalfY)
    simp only [d5RectPairDeckFun,d5LatticeHalfY_coords.1,d5LatticeHalfY_coords.2,Pi.zero_apply,
      zpow_zero,one_mul,Int.one_emod] at h₁
    change d5RectDeckScalar n d5LatticeHalfY v*g (v+ppavZCoord d5LatticeHalfY.val)=f v at h₁
    intro h0
    rw [h0,mul_zero] at h₁
    exact hf h₁.symm
  refine ⟨ha,?_⟩
  have hb:=h (v+ppavZCoord d5LatticeHalfY.val)
  change f _*a+g _*b=0 at hb
  rw [ha,mul_zero,zero_add] at hb
  exact (mul_eq_zero.mp hb).resolve_left hG

private theorem ppavGChain_block_sum (A:MatA) (r n:Fin 6) (j:Fin 10) (hj:d5BlockLabel j=n)
    (hA:∀ i k,d5BlockLabel i≠d5BlockLabel k→A i k=0) (v:PV) :
    (ppavG0 v*A) r j=∑ i∈Finset.univ.filter (fun i:Fin 10=>d5BlockLabel i=n),ppavG0 v r i*A i j := by
  rw [Matrix.mul_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:d5BlockLabel i=n
  · simp [hi]
  · simp [hi,hA i j (fun h=>hi (h.trans hj))]

private theorem ppavConstantChain_block4 (A:MatA) (c:Fin 6→ℂ)
    (hA:∀ i j,d5BlockLabel i≠d5BlockLabel j→A i j=0)
    (hchain:∀ v:PV,ppavG0 v*A=Matrix.diagonal c*ppavG0 v)
    (r n:Fin 6) (hn:n=r∨n=d5NodeNext r) (hd:d5RectDegree n=4) :
    A (d5RowStart n) (d5RowStart n)=c r := by
  obtain ⟨v,hv⟩:=d5G0_incident_row_nonzero r n hn
  have h:=congrArg (fun M:Matrix (Fin 6) (Fin 10) ℂ=>M r (d5RowStart n)) (hchain v)
  rw [ppavGChain_block_sum A r n _ (d5RowStart_label n) hA,ppavBlockFilter4 n hd,Finset.sum_singleton,Matrix.diagonal_mul] at h
  apply mul_left_cancel₀ hv
  rw [h]
  ring

private theorem ppavConstantChain_block2 (A:MatA) (c:Fin 6→ℂ)
    (hA:∀ i j,d5BlockLabel i≠d5BlockLabel j→A i j=0)
    (hchain:∀ v:PV,ppavG0 v*A=Matrix.diagonal c*ppavG0 v)
    (r n:Fin 6) (hn:n=r∨n=d5NodeNext r) (hd:d5RectDegree n=2) :
    ∀ i j:Fin 2,A (d5RowPairIndex n i) (d5RowPairIndex n j)=if i=j then c r else 0 := by
  let i₀:=d5RowPairIndex n 0
  let i₁:=d5RowPairIndex n 1
  have hi:i₀≠i₁:=by fin_cases n <;> decide
  have h (j:Fin 2) (v:PV):
      ppavGNormalized r i₀ v*(A i₀ (d5RowPairIndex n j)-(if (0:Fin 2)=j then c r else 0))+
      ppavGNormalized r i₁ v*(A i₁ (d5RowPairIndex n j)-(if (1:Fin 2)=j then c r else 0))=0 := by
    have he:=congrArg (fun M:Matrix (Fin 6) (Fin 10) ℂ=>M r (d5RowPairIndex n j)) (hchain v)
    rw [ppavGChain_block_sum A r n _ (d5RowPairIndex_label n hd j) hA,ppavBlockFilter2 n hd,
      Finset.sum_pair hi,Matrix.diagonal_mul] at he
    have h₀:=ppavGNormalized_product r i₀ v
    have h₁:=ppavGNormalized_product r i₁ v
    have hg:ppavNegativeGauge r i₀ v=ppavNegativeGauge r i₁ v:=by
      unfold ppavNegativeGauge i₀ i₁
      rw [d5RowPairIndex_label n hd 0,d5RowPairIndex_label n hd 1]
    rw [←hg] at h₁
    apply mul_left_cancel₀ (ppavNegativeGauge_ne r i₀ v)
    rw [mul_zero,mul_add,←mul_assoc,←mul_assoc,h₀,h₁]
    have hj:j=0∨j=1:=by fin_cases j <;> simp
    rcases hj with hj|hj
    · subst j
      change ppavG0 v r i₀*(A i₀ i₀-(if (0:Fin 2)=0 then c r else 0))+ppavG0 v r i₁*(A i₁ i₀-(if (1:Fin 2)=0 then c r else 0))=0
      simp only [ite_true,show (1:Fin 2)≠0 by decide,ite_false,sub_zero]
      linear_combination he
    · subst j
      change ppavG0 v r i₀*(A i₀ i₁-(if (0:Fin 2)=1 then c r else 0))+ppavG0 v r i₁*(A i₁ i₁-(if (1:Fin 2)=1 then c r else 0))=0
      simp only [ite_true,show (0:Fin 2)≠1 by decide,ite_false,sub_zero]
      linear_combination he
  intro i j
  have hz:=ppavGBlock2_detect r n hd hn _ _ (h j)
  fin_cases i
  · exact sub_eq_zero.mp hz.1
  · exact sub_eq_zero.mp hz.2

private theorem ppavConstantChain_diag (A:MatA) (c:Fin 6→ℂ)
    (hA:∀ i j,d5BlockLabel i≠d5BlockLabel j→A i j=0)
    (hchain:∀ v:PV,ppavG0 v*A=Matrix.diagonal c*ppavG0 v) :
    ∀ r n:Fin 6,n=r∨n=d5NodeNext r→A (d5RowStart n) (d5RowStart n)=c r := by
  intro r n hn
  rcases d5ActualCurve_degree_cases n with hd|hd
  · exact ppavConstantChain_block4 A c hA hchain r n hn hd
  · exact ppavConstantChain_block2 A c hA hchain r n hn hd 0 0

private theorem ppavConstantChain_scalar (A:MatA) (c:Fin 6→ℂ)
    (hA:∀ i j,d5BlockLabel i≠d5BlockLabel j→A i j=0)
    (hchain:∀ v:PV,ppavG0 v*A=Matrix.diagonal c*ppavG0 v) :
    A=c 0 • 1 := by
  have hc (r:Fin 6):c r=c (d5NodeNext r):=
    (ppavConstantChain_diag A c hA hchain r (d5NodeNext r) (Or.inr rfl)).symm.trans
      (ppavConstantChain_diag A c hA hchain (d5NodeNext r) (d5NodeNext r) (Or.inl rfl))
  have hall (r:Fin 6):c r=c 0:=by
    have h₁:c 0=c 1:=hc 0
    have h₂:c 1=c 2:=hc 1
    have h₃:c 2=c 3:=hc 2
    have h₄:c 3=c 4:=hc 3
    have h₅:c 4=c 5:=hc 4
    fin_cases r
    · rfl
    · exact h₁.symm
    · exact h₂.symm.trans h₁.symm
    · exact h₃.symm.trans (h₂.symm.trans h₁.symm)
    · exact h₄.symm.trans (h₃.symm.trans (h₂.symm.trans h₁.symm))
    · exact h₅.symm.trans (h₄.symm.trans (h₃.symm.trans (h₂.symm.trans h₁.symm)))
  ext i j
  by_cases hij:d5BlockLabel i=d5BlockLabel j
  · let n:=d5BlockLabel i
    have hi:d5BlockLabel i=n:=rfl
    have hj:d5BlockLabel j=n:=hij.symm
    have h₁:=ppavBlockLabel_index i
    have h₂:=ppavBlockLabel_index j
    rw [hi] at h₁
    rw [hj] at h₂
    rcases h₁ with ⟨hd,hi'⟩|⟨hd,hi'⟩ <;> rcases h₂ with ⟨hd',hj'⟩|⟨hd',hj'⟩
    · rw [hi',hj',ppavConstantChain_block4 A c hA hchain n n (Or.inl rfl) hd,hall]
      simp
    · rw [hd] at hd';norm_num at hd'
    · rw [hd] at hd';norm_num at hd'
    · rcases hi' with hi'|hi' <;> rcases hj' with hj'|hj' <;> rw [hi',hj',ppavConstantChain_block2 A c hA hchain n n (Or.inl rfl) hd] <;>
        simp [hall,(by decide : ∀ n:Fin 6,d5RowPairIndex n 0≠d5RowPairIndex n 1) n,
          (by decide : ∀ n:Fin 6,d5RowPairIndex n 1≠d5RowPairIndex n 0) n]
  · rw [hA i j hij]
    have h:i≠j:=fun h=>hij (congrArg d5BlockLabel h)
    simp [h]


end HolomorphicBlockEndomorphisms

section CentralSimplicity

local notation "PV" => AbelianCover 3
local notation "Z₀" => bundleEndDolbeaultClosed d5CentralLatticeSubmodule (ppavWitnessBundle 3 (le_refl 3)) 0 0

private theorem ppavCentralClosedEnd_scalar (z:Z₀) :
    ∃ c:ℂ,z.val.val=ppavRawScalarEnd0 d5CentralLatticeSubmodule (ppavWitnessBundle 3 (le_refl 3)) c := by
  let W:=ppavActualPrimitive z
  let A:=ppavCentralCorrectedA z W
  let B:=ppavCentralCorrectedB W
  have hsW:=ppavActualPrimitive_smooth z
  have hAs (i j:Fin 10):ContDiff ℝ ∞ (fun v=>A v i j) := by
    change ContDiff ℝ ∞ (fun v=>ppavCentralZEnd z v i j-(W v*ppavG0 v) i j)
    refine (ppavCentralZEnd_smooth z i j).sub ?_
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun r _=>(hsW i r).mul ((contDiff_ppavG0_entry r j).restrict_scalars ℝ)
  have hBs (i j:Fin 6):ContDiff ℝ ∞ (fun v=>B v i j) := by
    change ContDiff ℝ ∞ (fun v=>-(ppavG0 v*W v) i j)
    apply ContDiff.neg
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun r _=>((contDiff_ppavG0_entry i r).restrict_scalars ℝ).mul (hsW r j)
  have hA:=fun v L=>(ppavCentralCorrected_deck z W (ppavActualPrimitive_deck z) v L).1
  have hB:=fun v L=>(ppavCentralCorrected_deck z W (ppavActualPrimitive_deck z) v L).2
  have hAD:=fun a v=>(ppavCentralCorrected_closed z W hsW (ppavActualPrimitive_D z) a v).1
  have hBD:=fun a v=>(ppavCentralCorrected_closed z W hsW (ppavActualPrimitive_D z) a v).2
  have hAc:∀ v:PV,A v=A 0:=ppavHolomorphicA_constant A hAs hA hAD
  have hBc:∀ v:PV,B v=Matrix.diagonal (fun r=>B 0 r r):=ppavHolomorphicB_scalar_entries B hBs hB hBD
  have hc (v:PV):ppavG0 v*A 0=Matrix.diagonal (fun r=>B 0 r r)*ppavG0 v := by
    have h:=ppavCentralCorrected_chain z W v
    change ppavG0 v*A v=B v*ppavG0 v at h
    rwa [hAc,hBc] at h
  have hscalar:=ppavConstantChain_scalar (A 0) (fun r=>B 0 r r)
    (fun i j hij=>ppavHolomorphicA_off_block A hAs hA hAD i j hij 0) hc
  refine ⟨B 0 0 0,ppavCentralCorrected_scalar_implies z W _ (fun v=>?_ )⟩
  exact (hAc v).trans hscalar

/-- The actual four-dimensional quotient theta-kernel on the central
threefold has only scalar holomorphic endomorphisms. -/
theorem ppavCentralWitness_finrank_ext0 :
    Module.finrank ℂ (BundleDolbeaultExt (ppavPeriodData 3).L₀ (ppavWitnessBundle 3 (le_refl 3)) 0)=1 :=
  ppavFinrankExt0_of_scalar d5CentralLatticeSubmodule (ppavWitnessBundle 3 (le_refl 3)) ppavCentralClosedEnd_scalar

end CentralSimplicity





section TranslatedCentralSlices

local notation "PV" => AbelianCover 3

private def ppavShiftSlice {g:ℕ} (hg:3≤g) (e:AbelianCover g) (x:D5X 3) : D5X g :=
  ppavTorusSlice hg x+QuotientAddGroup.mk e

private theorem ppavShiftSlice_proj {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (x:D5X 3) :
    ppavTorusProj hg (ppavShiftSlice hg e x)=x := by
  unfold ppavShiftSlice
  rw [map_add,ppavTorusProj_comp_slice]
  change x+QuotientAddGroup.mk (ppavCoverProj g hg e)=x
  rw [he,QuotientAddGroup.mk_zero,add_zero]

private theorem ppavShiftSlice_cover {g:ℕ} (hg:3≤g) (e:AbelianCover g) (w:PV) :
    ppavShiftSlice hg e (QuotientAddGroup.mk w)=QuotientAddGroup.mk (ppavSlicePad g w+e) := rfl

private def ppavTranslatedCrossDisp {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) (he:ppavCoverProj g hg e=0) (i : D5X g) (j x : D5X 3) :
    (ppavPeriodData 3).L₀ := by
  classical
  exact if h : ppavShiftSlice hg e x ∈ ppavBaseSet hg i ∧ x ∈ ppavBaseSet (le_refl 3) j then
    ⟨ppavChartLift (le_refl 3) j x - ppavChartLift hg i (ppavShiftSlice hg e x),
      QuotientAddGroup.eq_iff_sub_mem.1
        ((d5ChartLift3_mk j x h.2).trans
          ((d5ChartLift_mk hg i (ppavShiftSlice hg e x) h.1).trans
            (ppavShiftSlice_proj hg e he x)).symm)⟩
  else 0

private theorem ppavTranslatedCrossDisp_val {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) (he:ppavCoverProj g hg e=0) (i : D5X g) (j x : D5X 3)
    (hi : ppavShiftSlice hg e x ∈ ppavBaseSet hg i) (hj : x ∈ ppavBaseSet (le_refl 3) j) :
    (ppavTranslatedCrossDisp hg e he i j x).val = ppavChartLift (le_refl 3) j x -
      ppavChartLift hg i (ppavShiftSlice hg e x) := by
  have h : ppavShiftSlice hg e x ∈ ppavBaseSet hg i ∧ x ∈ ppavBaseSet (le_refl 3) j := ⟨hi,hj⟩
  simp only [ppavTranslatedCrossDisp,dite_eq_left h]

private def ppavTranslatedCrossTransition {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) (he:ppavCoverProj g hg e=0) (i : D5X g) (j x : D5X 3) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter (le_refl 3) j)
    (ppavTranslatedCrossDisp hg e he i j x) (ppavChartLift hg i (ppavShiftSlice hg e x))

private theorem ppavTranslatedCrossTransition_det {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) (he:ppavCoverProj g hg e=0) (i : D5X g) (j x : D5X 3)
    (hi : ppavShiftSlice hg e x ∈ ppavBaseSet hg i) (hj : x ∈ ppavBaseSet (le_refl 3) j) :
    (ppavTranslatedCrossTransition hg e he i j x).det ≠ 0 := by
  unfold ppavTranslatedCrossTransition
  have hiDet : (ppavAugMatrix (ppavChartCenter hg i) (ppavChartLift hg i (ppavShiftSlice hg e x))).det ≠ 0 := hi.2
  rw [ppavTransitionMat_det_ratio _ _ _ _ hiDet,ppavTranslatedCrossDisp_val hg e he _ _ _ hi hj]
  rw [show ppavChartLift hg i (ppavShiftSlice hg e x) +
      (ppavChartLift (le_refl 3) j x-ppavChartLift hg i (ppavShiftSlice hg e x)) =
      ppavChartLift (le_refl 3) j x by abel]
  exact div_ne_zero hj.2 hi.2

private theorem ppavTranslatedCrossTransition_left {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) (he:ppavCoverProj g hg e=0) (i i' : D5X g) (j x : D5X 3)
    (hi : ppavShiftSlice hg e x ∈ ppavBaseSet hg i)
    (hi' : ppavShiftSlice hg e x ∈ ppavBaseSet hg i')
    (hj : x ∈ ppavBaseSet (le_refl 3) j) :
    ppavTranslatedCrossTransition hg e he i' j x *
      ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter hg i')
        (ppavDisp3 hg i i' (ppavShiftSlice hg e x)) (ppavChartLift hg i (ppavShiftSlice hg e x)) =
    ppavTranslatedCrossTransition hg e he i j x := by
  have hlift : ppavChartLift hg i (ppavShiftSlice hg e x) +
      (ppavDisp3 hg i i' (ppavShiftSlice hg e x)).val =
      ppavChartLift hg i' (ppavShiftSlice hg e x) := by
    rw [d5Disp3_val _ _ _ _ hi hi']; abel
  have hd : ppavDisp3 hg i i' (ppavShiftSlice hg e x) + ppavTranslatedCrossDisp hg e he i' j x =
      ppavTranslatedCrossDisp hg e he i j x := by
    apply Subtype.ext
    change (ppavDisp3 hg i i' (ppavShiftSlice hg e x)).val + (ppavTranslatedCrossDisp hg e he i' j x).val =
      (ppavTranslatedCrossDisp hg e he i j x).val
    rw [d5Disp3_val _ _ _ _ hi hi',ppavTranslatedCrossDisp_val hg e he _ _ _ hi' hj,ppavTranslatedCrossDisp_val hg e he _ _ _ hi hj]
    abel
  unfold ppavTranslatedCrossTransition
  have hiDet : (ppavAugMatrix (ppavChartCenter hg i) (ppavChartLift hg i (ppavShiftSlice hg e x))).det ≠ 0 := hi.2
  have hjDet : (ppavAugMatrix (ppavChartCenter hg i')
    (ppavChartLift hg i (ppavShiftSlice hg e x) + (ppavDisp3 hg i i' (ppavShiftSlice hg e x)).val)).det ≠ 0 := by
    rw [hlift]; exact hi'.2
  rw [← hlift,d5Transition_comp _ _ _ _ _ _ hiDet hjDet,hd]

private theorem ppavTranslatedCrossTransition_right {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) (he:ppavCoverProj g hg e=0) (i : D5X g) (j j' x : D5X 3)
    (hi : ppavShiftSlice hg e x ∈ ppavBaseSet hg i)
    (hj : x ∈ ppavBaseSet (le_refl 3) j) (hj' : x ∈ ppavBaseSet (le_refl 3) j') :
    ppavTransitionMat (ppavChartCenter (le_refl 3) j) (ppavChartCenter (le_refl 3) j')
        (ppavDisp3 (le_refl 3) j j' x) (ppavChartLift (le_refl 3) j x) *
      ppavTranslatedCrossTransition hg e he i j x = ppavTranslatedCrossTransition hg e he i j' x := by
  have hlift : ppavChartLift hg i (ppavShiftSlice hg e x) + (ppavTranslatedCrossDisp hg e he i j x).val =
      ppavChartLift (le_refl 3) j x := by
    rw [ppavTranslatedCrossDisp_val hg e he _ _ _ hi hj]; abel
  have hd : ppavTranslatedCrossDisp hg e he i j x + ppavDisp3 (le_refl 3) j j' x =
      ppavTranslatedCrossDisp hg e he i j' x := by
    apply Subtype.ext
    change (ppavTranslatedCrossDisp hg e he i j x).val + (ppavDisp3 (le_refl 3) j j' x).val =
      (ppavTranslatedCrossDisp hg e he i j' x).val
    rw [ppavTranslatedCrossDisp_val hg e he _ _ _ hi hj,d5Disp3_val _ _ _ _ hj hj',ppavTranslatedCrossDisp_val hg e he _ _ _ hi hj']
    abel
  unfold ppavTranslatedCrossTransition
  have hiDet : (ppavAugMatrix (ppavChartCenter hg i) (ppavChartLift hg i (ppavShiftSlice hg e x))).det ≠ 0 := hi.2
  have hjDet : (ppavAugMatrix (ppavChartCenter (le_refl 3) j)
    (ppavChartLift hg i (ppavShiftSlice hg e x) + (ppavTranslatedCrossDisp hg e he i j x).val)).det ≠ 0 := by
    rw [hlift]; exact hj.2
  rw [← hlift,d5Transition_comp _ _ _ _ _ _ hiDet hjDet,hd]

private def ppavTranslatedSliceFiber {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) (he:ppavCoverProj g hg e=0) (x : D5X 3) :
    ppavWitnessBundle g hg (ppavShiftSlice hg e x) →ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x :=
  Matrix.toLin' (ppavTranslatedCrossTransition hg e he (ppavShiftSlice hg e x) x x)

private theorem ppavTranslatedSliceFiber_bij {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) (he:ppavCoverProj g hg e=0) (x : D5X 3) :
    Function.Bijective (ppavTranslatedSliceFiber hg e he x) := by
  have hdet := ppavTranslatedCrossTransition_det hg e he (ppavShiftSlice hg e x) x x
    (self_mem_ppavBaseSet hg _) (self_mem_ppavBaseSet (le_refl 3) _)
  have hinj : Function.Injective (Matrix.toLin' (ppavTranslatedCrossTransition hg e he (ppavShiftSlice hg e x) x x)) := by
    rw [← LinearMap.ker_eq_bot,Matrix.ker_toLin'_eq_bot_iff]
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  change Function.Bijective (Matrix.toLin' (ppavTranslatedCrossTransition hg e he (ppavShiftSlice hg e x) x x))
  exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

/-- Matrix formula for the actual central-fiber map in arbitrary source and
target bundle trivializations. -/
private theorem ppavTranslatedSliceFiber_local {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) (he:ppavCoverProj g hg e=0) (i : D5X g) (j x : D5X 3)
    (hi : ppavShiftSlice hg e x ∈ ppavBaseSet hg i) (hj : x ∈ ppavBaseSet (le_refl 3) j)
    (v : ppavWitnessBundle g hg (ppavShiftSlice hg e x)) :
    (trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle 3 (le_refl 3)) j).continuousLinearMapAt ℂ x
      (ppavTranslatedSliceFiber hg e he x v) =
    ppavMatrixToCLM4 (ppavTranslatedCrossTransition hg e he i j x)
      ((trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) i).continuousLinearMapAt ℂ
        (ppavShiftSlice hg e x) v) := by
  rw [(ppavBundleCore 3 (le_refl 3)).trivializationAt_continuousLinearMapAt hj,
    (ppavBundleCore g hg).trivializationAt_continuousLinearMapAt hi]
  change ppavMatrixToCLM4
    (ppavTransitionMat (ppavChartCenter (le_refl 3) x) (ppavChartCenter (le_refl 3) j)
      (ppavDisp3 (le_refl 3) x j x) (ppavChartLift (le_refl 3) x x))
    (Matrix.toLin' (ppavTranslatedCrossTransition hg e he (ppavShiftSlice hg e x) x x) v) =
    ppavMatrixToCLM4 (ppavTranslatedCrossTransition hg e he i j x) (ppavMatrixToCLM4
      (ppavTransitionMat (ppavChartCenter hg (ppavShiftSlice hg e x)) (ppavChartCenter hg i)
        (ppavDisp3 hg (ppavShiftSlice hg e x) i (ppavShiftSlice hg e x))
        (ppavChartLift hg (ppavShiftSlice hg e x) (ppavShiftSlice hg e x))) v)
  let w : Fin 4 → ℂ := v
  change ppavMatrixToCLM4 _ (Matrix.toLin' _ w) = ppavMatrixToCLM4 _ (ppavMatrixToCLM4 _ w)
  simp only [ppavMatrixToCLM4_apply,Matrix.toLin'_apply,Matrix.mulVec_mulVec]
  rw [ppavTranslatedCrossTransition_right hg e he _ _ _ _ (self_mem_ppavBaseSet hg _) (self_mem_ppavBaseSet (le_refl 3) _) hj,
    ppavTranslatedCrossTransition_left hg e he _ _ _ _ (self_mem_ppavBaseSet hg _) hi hj]


private theorem ppavShiftSlice_holomorphic {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) :
    letI : ChartedSpace PV (D5X 3) := torusChartedSpace (ppavPeriodData 3).L₀
    letI : ChartedSpace (AbelianCover g) (D5X g) := torusChartedSpace (ppavPeriodData g).L₀
    ContMDiff 𝓘(ℂ, AbelianCover 3) 𝓘(ℂ, AbelianCover g) ∞ (ppavShiftSlice hg e) := by
  let _ : ChartedSpace PV (D5X 3) := torusChartedSpace (ppavPeriodData 3).L₀
  let _ : ChartedSpace (AbelianCover g) (D5X g) := torusChartedSpace (ppavPeriodData g).L₀
  let _ : IsManifold 𝓘(ℂ,PV) ∞ (D5X 3) :=
    have : IsManifold 𝓘(ℂ,PV) (⊤:ℕ∞ω) (D5X 3) := torus_isManifold (ppavPeriodData 3).L₀
    IsManifold.of_le le_top
  intro x₀
  let c₀ := chartAt (AbelianCover 3) x₀
  have hc₀ : ContMDiffOn 𝓘(ℂ, AbelianCover 3) 𝓘(ℂ, AbelianCover 3) ∞ c₀ c₀.source :=
    @contMDiffOn_chart ℂ _ (AbelianCover 3) _ _ (AbelianCover 3) _
      𝓘(ℂ, AbelianCover 3) (ComplexTorus (ppavPeriodData 3).L₀) _ _ ∞ x₀ _
  have hmk : ContMDiff 𝓘(ℂ, AbelianCover g) 𝓘(ℂ, AbelianCover g) ∞
      (QuotientAddGroup.mk (s := (ppavPeriodData g).L₀.toAddSubgroup)) :=
    (torus_projection_analytic (ppavPeriodData g).L₀).of_le le_top
  have hlin : ContMDiff 𝓘(ℂ, AbelianCover 3) 𝓘(ℂ, AbelianCover g) ∞ (fun w => ppavSlicePad g w+e) :=
    ((ppavSlicePad g).contDiff.add contDiff_const).contMDiff
  have hcomp : ContMDiffOn 𝓘(ℂ, AbelianCover 3) 𝓘(ℂ, AbelianCover g) ∞
      (fun x => QuotientAddGroup.mk (ppavSlicePad g (c₀ x)+e)) c₀.source :=
    ((hmk.comp hlin).contMDiffOn (s := Set.univ)).comp hc₀ (fun _ _ => trivial)
  have hcongr : EqOn (fun x => QuotientAddGroup.mk (ppavSlicePad g (c₀ x)+e))
      (ppavShiftSlice hg e) c₀.source := by
    intro x hx
    have hx_mk : QuotientAddGroup.mk (s := (ppavPeriodData 3).L₀.toAddSubgroup) (c₀ x) = x := by
      have hsymm := congrFun (torus_chartAt_symm (ppavPeriodData 3).L₀ x₀) (c₀ x)
      rw [← hsymm]
      exact c₀.left_inv hx
    conv_rhs => rw [← hx_mk]
    exact (ppavShiftSlice_cover hg e (c₀ x)).symm
  exact (hcomp.congr hcongr.symm).contMDiffAt
    (c₀.open_source.mem_nhds (mem_chart_source (AbelianCover 3) x₀))


set_option maxHeartbeats 1000000 in
private theorem ppavTranslatedCrossTransition_contMDiffAt {g : ℕ} (hg : 3 ≤ g) (e:AbelianCover g) (he:ppavCoverProj g hg e=0) (i : D5X g) (j x : D5X 3)
    (hi : ppavShiftSlice hg e x ∈ ppavBaseSet hg i) (hj : x ∈ ppavBaseSet (le_refl 3) j)
    (a b : Fin 4) :
    letI : DiscreteTopology (ppavPeriodData 3).L₀ := (ppavPeriodData 3).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace (ppavPeriodData 3).L₀
    ContMDiffAt 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,ℂ) ∞ (fun x => ppavTranslatedCrossTransition hg e he i j x a b) x := by
  let L := (ppavPeriodData 3).L₀
  let Lg := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L := (ppavPeriodData 3).fiberDiscrete 0
  let _ : DiscreteTopology Lg := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover 3) (D5X 3) := torusChartedSpace L
  let _ : ChartedSpace (AbelianCover g) (D5X g) := torusChartedSpace Lg
  let _ : IsManifold 𝓘(ℂ,AbelianCover 3) ∞ (D5X 3) :=
    have : IsManifold 𝓘(ℂ,AbelianCover 3) (⊤ : ℕ∞ω) (D5X 3) := torus_isManifold L
    IsManifold.of_le le_top
  let _ : IsManifold 𝓘(ℂ,AbelianCover g) ∞ (D5X g) :=
    have : IsManifold 𝓘(ℂ,AbelianCover g) (⊤ : ℕ∞ω) (D5X g) := torus_isManifold Lg
    IsManifold.of_le le_top
  let V := (ppavShiftSlice hg e) ⁻¹' ppavBaseSet hg i ∩ ppavBaseSet (le_refl 3) j
  have hopen : IsOpen V :=
    ((isOpen_ppavBaseSet hg i).preimage (ppavShiftSlice_holomorphic hg e).continuous).inter
      (isOpen_ppavBaseSet (le_refl 3) j)
  let f := fun y : D5X 3 => ppavChartLift (le_refl 3) j y
  let k := fun y : D5X 3 => ppavChartLift hg i (ppavShiftSlice hg e y)
  have hf : ContinuousOn f V := by
    unfold f ppavChartLift
    apply (ppavCoverProj 3 (le_refl 3)).continuous.comp_continuousOn
    exact (AppellHumbert.chart L j).continuousOn.mono (fun _ hy => hy.2.1)
  have hk : ContinuousOn k V := by
    unfold k ppavChartLift
    apply (ppavCoverProj g hg).continuous.comp_continuousOn
    exact (AppellHumbert.chart Lg i).continuousOn.comp (ppavShiftSlice_holomorphic hg e).continuous.continuousOn
      (fun _ hy => hy.1.1)
  have hdisp := eventually_eq_add_of_lattice_displacement (L := L) hopen hf hk
    (fun y hy => by rw [← ppavTranslatedCrossDisp_val hg e he i j y hy.1 hy.2]; exact (ppavTranslatedCrossDisp hg e he i j y).property)
    (show x ∈ V from ⟨hi,hj⟩)
  have hde : ppavTranslatedCrossDisp hg e he i j =ᶠ[𝓝 x] fun _ => ppavTranslatedCrossDisp hg e he i j x := by
    filter_upwards [hdisp,hopen.mem_nhds (show x ∈ V from ⟨hi,hj⟩)] with y h hy
    have hyi : ppavShiftSlice hg e y ∈ ppavBaseSet hg i := hy.1
    have hyj : y ∈ ppavBaseSet (le_refl 3) j := hy.2
    have h1 : (ppavTranslatedCrossDisp hg e he i j y).val = f y-k y := ppavTranslatedCrossDisp_val hg e he i j y hyi hyj
    have h2 : (ppavTranslatedCrossDisp hg e he i j x).val = f x-k x := ppavTranslatedCrossDisp_val hg e he i j x hi hj
    have h3 : f y-k y=f x-k x := by rw [h]; abel
    exact Subtype.ext (h1.trans (h3.trans h2.symm))
  have hchart : ContMDiffAt 𝓘(ℂ,AbelianCover 3) 𝓘(ℂ,AbelianCover g) ∞
      (fun y => AppellHumbert.chart Lg i (ppavShiftSlice hg e y)) x :=
    ((contMDiffOn_chart (I := 𝓘(ℂ,AbelianCover g)) (n := ∞) (x := i)).contMDiffAt
      ((AppellHumbert.chart Lg i).open_source.mem_nhds hi.1)).comp x
        (ppavShiftSlice_holomorphic hg e).contMDiffAt
  have htr := (contDiffAt_ppavTransitionCLM g hg (ppavChartCenter hg i)
    (ppavChartCenter (le_refl 3) j) (ppavTranslatedCrossDisp hg e he i j x) hi.2).contMDiffAt.comp x hchart
  have hv := htr.clm_apply (contMDiffAt_const (c := Pi.single b (1 : ℂ)))
  have hentry := (ContinuousLinearMap.proj (R := ℂ) a).contMDiff.contMDiffAt.comp x hv
  apply hentry.congr_of_eventuallyEq
  filter_upwards [hde] with y hy
  change ppavTranslatedCrossTransition hg e he i j y a b = (ppavMatrixToCLM4
    (ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter (le_refl 3) j)
      (ppavTranslatedCrossDisp hg e he i j x) (ppavChartLift hg i (ppavShiftSlice hg e y)))
      (Pi.single b 1)) a
  rw [ppavMatrixToCLM4_apply,← hy]
  simp [ppavTranslatedCrossTransition,Matrix.mulVec, dotProduct,Pi.single_apply]




private def ppavTranslatedSliceEquiv {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (x:D5X 3) :
    ppavWitnessBundle g hg (ppavShiftSlice hg e x) ≃ₗ[ℂ] ppavWitnessBundle 3 (le_refl 3) x :=
  LinearEquiv.ofBijective (ppavTranslatedSliceFiber hg e he x) (ppavTranslatedSliceFiber_bij hg e he x)

private def ppavTranslatedRaw {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0) :
    RawEndForm (ppavPeriodData 3).L₀ (ppavWitnessBundle 3 (le_refl 3)) 0 :=
  fun x=>AlternatingMap.constOfIsEmpty ℝ PV (Fin 0)
    (((ppavTranslatedSliceEquiv hg e he x).toLinearMap.comp
      ((z.val.val (ppavShiftSlice hg e x)) Fin.elim0)).comp
        (ppavTranslatedSliceEquiv hg e he x).symm.toLinearMap)

private def ppavTranslatedRawMatrix {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0)
    (j:D5X 3) (w:PV) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b=>entryAlt (ppavPeriodData 3).L₀ (ppavWitnessBundle 3 (le_refl 3)) j a b (ppavTranslatedRaw hg e he z) w Fin.elim0

private theorem ppavTranslatedRawMatrix_at {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0)
    (j:D5X 3) (w:PV) :
    ppavTranslatedRawMatrix hg e he z j w=
      let x:D5X 3:=QuotientAddGroup.mk w
      let t:=trivializationAt (Fin 4→ℂ) (ppavWitnessBundle 3 (le_refl 3)) j
      LinearMap.toMatrix' (((t.continuousLinearMapAt ℂ x).toLinearMap.comp
        (ppavTranslatedRaw hg e he z x Fin.elim0)).comp (t.symmL ℂ x).toLinearMap) := by
  ext a b
  rfl

private theorem ppavTranslatedRawMatrix_local {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0)
    (i:D5X g) (j:D5X 3) (w:PV)
    (hi:ppavShiftSlice hg e (QuotientAddGroup.mk w)∈ppavBaseSet hg i)
    (hj:(QuotientAddGroup.mk w:D5X 3)∈ppavBaseSet (le_refl 3) j) :
    ppavTranslatedRawMatrix hg e he z j w=
      let K:=ppavTranslatedCrossTransition hg e he i j (QuotientAddGroup.mk w)
      K*ppavNativeEndMatrix (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) z i (ppavSlicePad g w+e)*K⁻¹ := by
  let x:D5X 3:=QuotientAddGroup.mk w
  let y:=ppavShiftSlice hg e x
  let Eg:=ppavWitnessBundle g hg
  let E3:=ppavWitnessBundle 3 (le_refl 3)
  let T:=ppavTranslatedSliceEquiv hg e he x
  let ei:=trivializationAt (Fin 4→ℂ) Eg i
  let ej:=trivializationAt (Fin 4→ℂ) E3 j
  let K:=ppavTranslatedCrossTransition hg e he i j x
  let H:=ppavTranslatedRawMatrix hg e he z j w
  let M:=ppavNativeEndMatrix (ppavPeriodData g).L₀ Eg z i (ppavSlicePad g w+e)
  let N:=z.val.val y Fin.elim0
  have hxg:(QuotientAddGroup.mk (ppavSlicePad g w+e):D5X g)=y:=(ppavShiftSlice_cover hg e w).symm
  have hK (v:Fin 4→ℂ):K*ᵥv=ej.continuousLinearMapAt ℂ x (T (ei.symmL ℂ y v)) := by
    have h:=ppavTranslatedSliceFiber_local hg e he i j x hi hj (ei.symmL ℂ y v)
    change ej.continuousLinearMapAt ℂ x (T (ei.symmL ℂ y v))=
      ppavMatrixToCLM4 K (ei.continuousLinearMapAt ℂ y (ei.symmL ℂ y v)) at h
    rw [ei.continuousLinearMapAt_symmL hi,ppavMatrixToCLM4_apply] at h
    exact h.symm
  have hH (v:Fin 4→ℂ):H*ᵥv=
      ej.continuousLinearMapAt ℂ x (T (N (T.symm (ej.symmL ℂ x v)))) := by
    unfold H
    rw [ppavTranslatedRawMatrix_at,←Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
    rfl
  have hM (v:Fin 4→ℂ):M*ᵥv=ei.continuousLinearMapAt ℂ y (N (ei.symmL ℂ y v)) := by
    unfold M
    rw [ppavNativeEndMatrix_at,←Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
    rw [hxg]
    rfl
  have hmat:H*K=K*M := by
    apply Matrix.toLin'.injective
    ext v a
    simp only [Matrix.toLin'_mul,LinearMap.comp_apply,Matrix.toLin'_apply]
    rw [hH,hK,ej.symmL_continuousLinearMapAt hj,T.symm_apply_apply,hK,hM,ei.symmL_continuousLinearMapAt hi]
  have hdet:K.det≠0:=ppavTranslatedCrossTransition_det hg e he i j x hi hj
  show H=K*M*K⁻¹
  rw [←hmat,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),Matrix.mul_one]


private theorem ppavContDiffAt_matrix_det {M:PV→Matrix (Fin 4) (Fin 4) ℂ} {w:PV}
    (hM:∀ a b,ContDiffAt ℂ ∞ (fun v=>M v a b) w) : ContDiffAt ℂ ∞ (fun v=>(M v).det) w := by
  have he:(fun v=>(M v).det)=fun v=>∑ σ:Equiv.Perm (Fin 4),
      (((Equiv.Perm.sign σ:ℤ):ℂ))*∏ i:Fin 4,M v (σ i) i:=by
    funext v
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def,zsmul_eq_mul]
  rw [he]
  refine ContDiffAt.sum fun σ _=>contDiffAt_const.mul ?_
  have hprod (S:Finset (Fin 4)):ContDiffAt ℂ ∞ (fun v=>∏ i∈S,M v (σ i) i) w := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using contDiffAt_const
    | insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hM (σ i) i).mul ih
  exact hprod Finset.univ

private theorem ppavContDiffAt_matrix_inv {M:PV→Matrix (Fin 4) (Fin 4) ℂ} {w:PV}
    (hM:∀ a b,ContDiffAt ℂ ∞ (fun v=>M v a b) w) (hd:(M w).det≠0)
    (a b:Fin 4) : ContDiffAt ℂ ∞ (fun v=>(M v)⁻¹ a b) w := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  refine ((ppavContDiffAt_matrix_det hM).inv hd).mul ?_
  simp_rw [Matrix.adjugate_apply]
  apply ppavContDiffAt_matrix_det
  intro i j
  by_cases h:i=b
  · subst i
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne h]
    exact hM i j

set_option maxHeartbeats 1200000 in
private theorem ppavTranslatedRawMatrix_regular {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0)
    (j:D5X 3) (w:PV) (hj:(QuotientAddGroup.mk w:D5X 3)∈ppavBaseSet (le_refl 3) j)
    (a b:Fin 4) :
    ContDiffAt ℝ ∞ (fun v=>ppavTranslatedRawMatrix hg e he z j v a b) w ∧
      DifferentiableAt ℂ (fun v=>ppavTranslatedRawMatrix hg e he z j v a b) w := by
  let L₃:=(ppavPeriodData 3).L₀
  let Lg:=(ppavPeriodData g).L₀
  let Eg:=ppavWitnessBundle g hg
  let x:D5X 3:=QuotientAddGroup.mk w
  let y:=ppavShiftSlice hg e x
  let i:=y
  let q₃:PV→D5X 3:=QuotientAddGroup.mk
  let qg:AbelianCover g→D5X g:=QuotientAddGroup.mk
  let W:=fun v:PV=>ppavSlicePad g v+e
  let K:=fun v:PV=>ppavTranslatedCrossTransition hg e he i j (q₃ v)
  let M:=fun v:PV=>ppavNativeEndMatrix Lg Eg z i (W v)
  let _ : DiscreteTopology L₃ := (ppavPeriodData 3).fiberDiscrete 0
  let _ : DiscreteTopology Lg := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace PV (D5X 3) := torusChartedSpace L₃
  let _ : ChartedSpace (AbelianCover g) (D5X g) := torusChartedSpace Lg
  let _ : IsManifold 𝓘(ℂ,PV) ∞ (D5X 3) :=
    have : IsManifold 𝓘(ℂ,PV) (⊤:ℕ∞ω) (D5X 3) := torus_isManifold L₃
    IsManifold.of_le le_top
  let _ : IsManifold 𝓘(ℂ,AbelianCover g) ∞ (D5X g) :=
    have : IsManifold 𝓘(ℂ,AbelianCover g) (⊤:ℕ∞ω) (D5X g) := torus_isManifold Lg
    IsManifold.of_le le_top
  have hi:ppavShiftSlice hg e (q₃ w)∈ppavBaseSet hg i:=self_mem_ppavBaseSet hg _
  have hw:qg (W w)∈ppavBaseSet hg i:=by
    change (QuotientAddGroup.mk (ppavSlicePad g w+e):D5X g)∈ppavBaseSet hg i
    rw [←ppavShiftSlice_cover hg e]; exact hi
  have hQ:ContMDiff 𝓘(ℂ,PV) 𝓘(ℂ,PV) ∞ q₃:=
    (torus_projection_analytic L₃).of_le le_top
  have hK (c d:Fin 4):ContDiffAt ℂ ∞ (fun v=>K v c d) w := by
    exact contMDiffAt_iff_contDiffAt.mp
      ((ppavTranslatedCrossTransition_contMDiffAt hg e he i j x hi hj c d).comp w hQ.contMDiffAt)
  have hdet:(K w).det≠0:=ppavTranslatedCrossTransition_det hg e he i j x hi hj
  have hKi (c d:Fin 4):ContDiffAt ℂ ∞ (fun v=>(K v)⁻¹ c d) w :=
    ppavContDiffAt_matrix_inv hK hdet c d
  have hMℝ (c d:Fin 4):ContDiffAt ℝ ∞ (fun v=>M v c d) w := by
    have hmem : W w ∈ qg ⁻¹' ppavBaseSet hg i:=hw
    have hopen:IsOpen (qg ⁻¹' ppavBaseSet hg i):=(isOpen_ppavBaseSet hg i).preimage QuotientAddGroup.continuous_mk
    have h:=((z.val.property.1 i c d).contDiffAt (hopen.mem_nhds hmem))
    change ContDiffAt ℝ ∞ (fun v=>entryAlt Lg Eg i c d z.val.val (W v) Fin.elim0) w
    exact ((ppavAltZeroEval : Alt 0 (AbelianCover g)→L[ℂ]ℂ).restrictScalars ℝ).contDiff.contDiffAt.comp w
      (h.comp w (((ppavSlicePad g).contDiff.restrict_scalars ℝ).add contDiff_const).contDiffAt)
  have hMℂ (c d:Fin 4):DifferentiableAt ℂ (fun v=>M v c d) w :=
    (differentiableAt_pi.mp (differentiableAt_pi.mp (ppavWitnessEnd_holomorphic hg z i (W w) hw) c) d).comp w
      ((ppavSlicePad g).differentiableAt.add_const e)
  have hEq:(fun v=>ppavTranslatedRawMatrix hg e he z j v a b)=ᶠ[𝓝 w] fun v=>(K v*M v*(K v)⁻¹) a b := by
    have hcont:Continuous (fun v:PV=>ppavShiftSlice hg e (q₃ v)):=
      (ppavShiftSlice_holomorphic hg e).continuous.comp QuotientAddGroup.continuous_mk
    filter_upwards [((isOpen_ppavBaseSet hg i).preimage hcont).mem_nhds hi,
      ((isOpen_ppavBaseSet (le_refl 3) j).preimage (show Continuous q₃ from QuotientAddGroup.continuous_mk)).mem_nhds hj] with v hv₁ hv₂
    exact congrArg (fun A:Matrix (Fin 4) (Fin 4) ℂ=>A a b)
      (ppavTranslatedRawMatrix_local hg e he z i j v hv₁ hv₂)
  constructor
  · apply ContDiffAt.congr_of_eventuallyEq _ hEq
    simp only [Matrix.mul_apply]
    refine ContDiffAt.sum fun c _=>?_
    exact (ContDiffAt.sum fun d _=>((hK a d).restrict_scalars ℝ).mul (hMℝ d c)).mul ((hKi c b).restrict_scalars ℝ)
  · apply DifferentiableAt.congr_of_eventuallyEq _ hEq
    simp only [Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun c _=>?_
    exact (DifferentiableAt.fun_sum fun d _=>((hK a d).differentiableAt (by simp)).mul (hMℂ d c)).mul
      ((hKi c b).differentiableAt (by simp))


private def ppavAltZeroConst : ℂ→L[ℂ]Alt 0 PV :=
  (show ℂ→ₗ[ℂ]Alt 0 PV from
    {toFun:=ContinuousAlternatingMap.constOfIsEmpty ℝ PV (Fin 0)
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl}).mkContinuous 1 (by
      intro c
      change ‖ContinuousAlternatingMap.constOfIsEmpty ℝ PV (Fin 0) c‖ ≤ 1*‖c‖
      simp)

private theorem ppavTranslatedRaw_entry {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0)
    (j:D5X 3) (a b:Fin 4) :
    entryAlt (ppavPeriodData 3).L₀ (ppavWitnessBundle 3 (le_refl 3)) j a b (ppavTranslatedRaw hg e he z)=
      fun w=>ppavAltZeroConst (ppavTranslatedRawMatrix hg e he z j w a b) := by
  funext w
  ext v
  have h:v=Fin.elim0:=Subsingleton.elim _ _
  subst v
  rfl

private theorem ppavTranslatedRaw_pure {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0) :
    ppavTranslatedRaw hg e he z∈BundleEndPureForm (ppavPeriodData 3).L₀ (ppavWitnessBundle 3 (le_refl 3)) 0 0 := by
  constructor
  · intro j a b
    rw [ppavTranslatedRaw_entry hg e he z j a b]
    intro w hw
    have h:ContDiffAt ℝ ∞ (fun w=>ppavTranslatedRawMatrix hg e he z j w a b) w:=
      (ppavTranslatedRawMatrix_regular hg e he z j w hw a b).1
    exact (((ppavAltZeroConst.restrictScalars ℝ).contDiff.contDiffAt).comp w h).contDiffWithinAt
  · intro x v θ
    have he:(fun j:Fin 0=>Complex.exp (θ*Complex.I) • v j)=v:=Subsingleton.elim _ _
    simp [weight,ppavTranslatedRaw]

private def ppavTranslatedRawPure {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0) :
    BundleEndPureForm (ppavPeriodData 3).L₀ (ppavWitnessBundle 3 (le_refl 3)) 0 0 :=
  ⟨ppavTranslatedRaw hg e he z,ppavTranslatedRaw_pure hg e he z⟩

private theorem ppavTranslatedRaw_closed {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0) :
    ppavTranslatedRawPure hg e he z∈bundleEndDolbeaultClosed (ppavPeriodData 3).L₀ (ppavWitnessBundle 3 (le_refl 3)) 0 0 := by
  let L:=(ppavPeriodData 3).L₀
  let E:=ppavWitnessBundle 3 (le_refl 3)
  change bundleEndDolbeaultD L E 0 0 (ppavTranslatedRawPure hg e he z)=0
  funext x
  have hqx:(QuotientAddGroup.mk (Quotient.out x):D5X 3)=x:=Quotient.out_eq x
  have hx:(QuotientAddGroup.mk (Quotient.out x):D5X 3)∈ppavBaseSet (le_refl 3) x:=by rw [hqx];exact self_mem_ppavBaseSet _ _
  have hder (a b:Fin 4):DerivativeTypes.minusPart (fderiv ℝ
      (entryAlt L E x a b (ppavTranslatedRaw hg e he z)) (Quotient.out x))=0 := by
    have h:DifferentiableAt ℂ (entryAlt L E x a b (ppavTranslatedRaw hg e he z)) (Quotient.out x) := by
      rw [ppavTranslatedRaw_entry]
      exact ppavAltZeroConst.differentiableAt.comp _
        (ppavTranslatedRawMatrix_regular hg e he z x (Quotient.out x) hx a b).2
    rw [h.fderiv_restrictScalars ℝ]
    apply ContinuousLinearMap.ext
    intro v
    let F:=fderiv ℂ (entryAlt L E x a b (ppavTranslatedRaw hg e he z)) (Quotient.out x)
    simp only [DerivativeTypes.minusPart,smul_apply,add_apply,ContinuousLinearMap.comp_apply,Slots.J_apply]
    change (1/2:ℂ) • (F v + Complex.I • F (Complex.I • v)) = 0
    rw [F.map_smul,smul_smul,Complex.I_mul_I]
    have hneg:(-1:ℂ) • F v = -(F v) := neg_one_smul ℂ (F v)
    rw [hneg,add_neg_cancel,smul_zero]
  change ∑ a:Fin 4,∑ b:Fin 4,
    (elemEndLM L E x a b).compAlternatingMap
      (ContinuousAlternatingMap.alternatizeUncurryFin
        (DerivativeTypes.minusPart (fderiv ℝ (entryAlt L E x a b (ppavTranslatedRaw hg e he z))
          (Quotient.out x)))).toAlternatingMap=0
  have hz:ContinuousAlternatingMap.alternatizeUncurryFin (0:PV→L[ℝ]Alt 0 PV)=0:=by
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [hder,hz]

private def ppavTranslatedClosed {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0) :
    bundleEndDolbeaultClosed (ppavPeriodData 3).L₀ (ppavWitnessBundle 3 (le_refl 3)) 0 0 :=
  ⟨ppavTranslatedRawPure hg e he z,ppavTranslatedRaw_closed hg e he z⟩

private theorem ppavTranslatedScalar_reflect {g:ℕ} (hg:3≤g) (e:AbelianCover g)
    (he:ppavCoverProj g hg e=0) (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0)
    (x:D5X 3) :
    ∃ c:ℂ,z.val.val (ppavShiftSlice hg e x) Fin.elim0=c • LinearMap.id := by
  obtain ⟨c,hc⟩:=ppavCentralClosedEnd_scalar (ppavTranslatedClosed hg e he z)
  refine ⟨c,?_⟩
  have H:=congrArg (fun f:RawEndForm (ppavPeriodData 3).L₀ (ppavWitnessBundle 3 (le_refl 3)) 0=>f x Fin.elim0) hc
  let T:=ppavTranslatedSliceEquiv hg e he x
  change (T.toLinearMap.comp (z.val.val (ppavShiftSlice hg e x) Fin.elim0)).comp T.symm.toLinearMap=c • LinearMap.id at H
  ext v
  have hv:=congrArg (fun F=>T.symm (F (T v))) H
  change T.symm (T (z.val.val (ppavShiftSlice hg e x) Fin.elim0 (T.symm (T v))))=T.symm (c • T v) at hv
  simpa using hv


private theorem ppavWitnessPointwiseScalar {g:ℕ} (hg:3≤g)
    (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0) (x:D5X g) :
    ∃ c:ℂ,z.val.val x Fin.elim0=c • LinearMap.id := by
  obtain ⟨w,rfl⟩:=QuotientAddGroup.mk_surjective x
  let v:=ppavCoverProj g hg w
  let e:=w-ppavSlicePad g v
  have he:ppavCoverProj g hg e=0:=by
    unfold e
    rw [map_sub,ppavCoverProj_comp_slicePad,sub_self]
  have hx:ppavShiftSlice hg e (QuotientAddGroup.mk v)=QuotientAddGroup.mk w := by
    rw [ppavShiftSlice_cover]
    congr 1
    unfold e
    abel
  rw [←hx]
  exact ppavTranslatedScalar_reflect hg e he z (QuotientAddGroup.mk v)

private theorem ppavWitnessClosedEnd_scalar {g:ℕ} (hg:3≤g)
    (z:bundleEndDolbeaultClosed (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0 0) :
    ∃ c:ℂ,z.val.val=ppavRawScalarEnd0 (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) c := by
  let L:=(ppavPeriodData g).L₀
  let E:=ppavWitnessBundle g hg
  let Q:AbelianCover g→D5X g:=QuotientAddGroup.mk
  let c:=fun x=>(ppavWitnessPointwiseScalar hg z x).choose
  have hc (x:D5X g):z.val.val x Fin.elim0=c x • LinearMap.id:=
    (ppavWitnessPointwiseScalar hg z x).choose_spec
  have hentry (i:D5X g) (w:AbelianCover g) (hw:Q w∈ppavBaseSet hg i) :
      ppavNativeEndMatrix L E z i w 0 0=c (Q w) := by
    rw [ppavNativeEndMatrix_at]
    let t:=trivializationAt (Fin 4→ℂ) E i
    change (LinearMap.toMatrix' ((t.continuousLinearMapAt ℂ (Q w)).toLinearMap.comp
      (z.val.val (Q w) Fin.elim0) |>.comp (t.symmL ℂ (Q w)).toLinearMap)) 0 0=_
    rw [hc]
    change (t.continuousLinearMapAt ℂ (Q w) ((c (Q w) • (LinearMap.id : E (Q w)→ₗ[ℂ]E (Q w)))
      (t.symmL ℂ (Q w) (Pi.single 0 (1:ℂ))))) 0=_
    rw [LinearMap.smul_apply,LinearMap.id_apply,map_smul,t.continuousLinearMapAt_symmL hw]
    simp
  have hhol:Differentiable ℂ (fun w=>c (Q w)):=by
    intro w
    let i:=Q w
    have hi:Q w∈ppavBaseSet hg i:=self_mem_ppavBaseSet hg i
    have he:(fun v=>c (Q v))=ᶠ[𝓝 w]fun v=>ppavNativeEndMatrix L E z i v 0 0:=by
      filter_upwards [((isOpen_ppavBaseSet hg i).preimage (show Continuous Q from QuotientAddGroup.continuous_mk)).mem_nhds hi] with v hv
      exact (hentry i v hv).symm
    exact (differentiableAt_pi.mp (differentiableAt_pi.mp (ppavWitnessEnd_holomorphic hg z i w hi) 0) 0).congr_of_eventuallyEq he
  have hcont:Continuous c:=(QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.2 hhol.continuous
  have hb: Bornology.IsBounded (Set.range (fun w:AbelianCover g=>c (Q w))) :=
    (isCompact_range hcont).isBounded.subset (by rintro _ ⟨w,rfl⟩;exact ⟨Q w,rfl⟩)
  have hconst (x:D5X g):c x=c (Q 0) := by
    obtain ⟨w,rfl⟩:=QuotientAddGroup.mk_surjective x
    exact hhol.apply_eq_apply_of_bounded hb w 0
  refine ⟨c (Q 0),?_⟩
  funext x
  ext v
  change Fin 0→AbelianCover g at v
  have hv:v=Fin.elim0:=Subsingleton.elim _ _
  rw [hv,hc,hconst]
  rfl

/-- The actual Markman witness theta-kernel bundle in every dimension
at least three is simple, in its native degree-zero Dolbeault Ext. -/
theorem ppavWitnessBundle_finrank_ext0 {g:ℕ} (hg:3≤g) :
    Module.finrank ℂ (BundleDolbeaultExt (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) 0)=1 :=
  ppavFinrankExt0_of_scalar (ppavPeriodData g).L₀ (ppavWitnessBundle g hg) (ppavWitnessClosedEnd_scalar hg)

end TranslatedCentralSlices

end
end TruthMines.Results.WeakSemiregularityObstruction
