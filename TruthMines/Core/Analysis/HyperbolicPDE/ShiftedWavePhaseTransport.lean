module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWavePhysicalMaterial
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongClosedSlab
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongEnergyLaw

/-!
# Transport between the physical wave primitives and the skew material law

The two components of the Bochner primitive recover displacement and momentum.
The bounded compensation exactly removes the pivot-square augmentation; in
particular it does not replace the mixed differential term with lower order.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Interval Topology
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The genuine Hilbert direct sum, not an abstract momentum state. -/
abbrev joined (u : V) (w : H) : Phase V H := WithLp.toLp 2 (u,w)

def leftIn : V →L[ℝ] Phase V H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ V H)

def rightIn : H →L[ℝ] Phase V H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ V H)

omit [CompleteSpace V] [CompleteSpace H] in
private theorem joined_add (u : V) (w : H) :
    joined u w = leftIn u + rightIn w := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  change (u,w)=(u,0)+(0,w)
  simp

theorem joined_integral {s t : ℝ} {d : ℝ → V} {w : ℝ → H}
    (Id : IntervalIntegrable d volume s t) (Iw : IntervalIntegrable w volume s t) :
    (∫ y in s..t, joined (d y) (w y)) = joined (∫ y in s..t, d y) (∫ y in s..t, w y) := by
  simp_rw [joined_add]
  have il : IntervalIntegrable (fun r => leftIn (H:=H) (d r)) volume s t :=
    ⟨(leftIn (V:=V) (H:=H)).integrable_comp Id.1,(leftIn (V:=V) (H:=H)).integrable_comp Id.2⟩
  have ir : IntervalIntegrable (fun r => rightIn (V:=V) (w r)) volume s t :=
    ⟨(rightIn (V:=V) (H:=H)).integrable_comp Iw.1,(rightIn (V:=V) (H:=H)).integrable_comp Iw.2⟩
  rw [intervalIntegral.integral_add il ir,
    (leftIn (V:=V) (H:=H)).intervalIntegral_comp_comm Id,(rightIn (V:=V) (H:=H)).intervalIntegral_comp_comm Iw]

/-- A single skew phase primitive is equivalent to its two original physical
primitives, not to a family of scalar assertions with different null sets. -/
theorem split_primitive {s t : ℝ} {p d : ℝ → V} {k w : ℝ → H} {p₀ : V} {k₀ : H}
    (id : Integrable d (slab s t)) (iw : Integrable w (slab s t)) :
    ((fun r => joined (-(p r)) (k r)) =ᵐ[slab s t] fun r =>
      joined (-p₀) k₀ + ∫ y in s..r, joined (-(d y)) (w y)) ↔
    (k =ᵐ[slab s t] fun r => k₀ + ∫ y in s..r, w y) ∧
      (p =ᵐ[slab s t] fun r => p₀ + ∫ y in s..r, d y) := by
  have point (r) (hs : r∈Ioc s t) :
      (joined (-(p r)) (k r) = joined (-p₀) k₀ + ∫ y in s..r, joined (-(d y)) (w y)) ↔
      k r=k₀+(∫ y in s..r,w y) ∧ p r=p₀+(∫ y in s..r,d y) := by
    have iD : IntervalIntegrable d volume s r := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr
      (id.mono_measure (subslab_measure_le le_rfl hs.2))
    have iW : IntervalIntegrable w volume s r := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr
      (iw.mono_measure (subslab_measure_le le_rfl hs.2))
    rw [joined_integral (d:=fun y => -(d y)) iD.neg iW,intervalIntegral.integral_neg]
    constructor
    · intro h
      have a := congrArg (fun x : Phase V H => x.ofLp.1) h
      have b := congrArg (fun x : Phase V H => x.ofLp.2) h
      change -(p r) = -p₀ + -(∫ y in s..r,d y) at a
      rw [←neg_add] at a
      exact ⟨b,neg_inj.mp a⟩
    · rintro ⟨h₁,h₂⟩
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
      apply Prod.ext
      · change -(p r) = -p₀ + -(∫ y in s..r,d y)
        rw [h₂,neg_add]
      · exact h₁
  constructor
  · intro h
    have e : ∀ᵐ r ∂slab s t, k r=k₀+(∫ y in s..r,w y) ∧ p r=p₀+(∫ y in s..r,d y) := by
      filter_upwards [h,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr hm
      exact (point r hm).mp hr
    exact ⟨e.mono fun r h => h.1,e.mono fun r h => h.2⟩
  · rintro ⟨hk,hp⟩
    filter_upwards [hk,hp,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hk hp hm
    exact (point r hm).mpr ⟨hk,hp⟩

theorem rotation_incoming (J C : V →L[ℝ] H) (M : H →L[ℝ] H) (u : V) (w : H) :
    rotation J (incoming M C (joined u w)) =
      joined (-(J.adjoint (M w+C u))) (J u) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  change (-J.adjoint (C u+M w),J u)=(-J.adjoint (M w+C u),J u)
  rw [add_comm (C u)]

/-- Algebra of the two weak time derivatives: the true divergence and forcing
are all that remain after the compensator cancels the artificial pivot term. -/
theorem rotation_encoded_rate (J C : V →L[ℝ] H) (K F : V →L[ℝ] V)
    (inv : ∀ x, F ((K+J.adjoint.comp J) x)=x) (u : V) (w f : H) :
    let A := K+J.adjoint.comp J
    let z := encode A C (joined u w)
    z+rotation J (joined 0 f+compensate J F C z) =
      joined (-(J.adjoint f-(K u-C.adjoint w))) w := by
  dsimp only
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  apply Prod.ext
  · change (K+J.adjoint.comp J) u-C.adjoint w+
      -(J.adjoint (f+J (F ((K+J.adjoint.comp J) u-C.adjoint w+C.adjoint w)))) = _
    rw [sub_add_cancel,inv,map_add]
    change K u+J.adjoint (J u)-C.adjoint w+ -(J.adjoint f+J.adjoint (J u)) =
      -(J.adjoint f-(K u-C.adjoint w))
    abel
  · change w+J (0+0)=w
    simp


/-- Time-dependent bounded coefficients act continuously on closed-slab paths. -/
def pathAction {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s t : ℝ}
    (A : ℝ → X →L[ℝ] Y) (cA : Continuous A) : C(Icc s t,X) →L[ℝ] C(Icc s t,Y) := by
  let a : C(Icc s t,X →L[ℝ] Y) := ⟨fun q => A q,cA.comp continuous_subtype_val⟩
  let L : C(Icc s t,X) →ₗ[ℝ] C(Icc s t,Y) := MaterialWave.pathAction a a.continuous
  refine L.mkContinuous ‖a‖ (fun x => (ContinuousMap.norm_le (L x) (mul_nonneg (norm_nonneg a) (norm_nonneg x))).mpr ?_)
  intro q
  exact ((a q).le_opNorm (x q)).trans
    (mul_le_mul (a.norm_coe_le_norm q) (x.norm_coe_le_norm q) (norm_nonneg _) (norm_nonneg _))

theorem pathAction_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s t : ℝ} (A : ℝ → X →L[ℝ] Y) (cA : Continuous A)
    (x : C(Icc s t,X)) (r : Icc s t) : pathAction A cA x r=A r (x r) := rfl

/-- Pack two *actual* Hilbert-valued time classes, not just their norms. -/
def joinedLp {s t : ℝ} (u : TimeL2 V s t) (w : TimeL2 H s t) : TimeL2 (Phase V H) s t :=
  leftIn.compLp u + rightIn.compLp w

omit [CompleteSpace V] [CompleteSpace H] in
theorem joinedLp_ae {s t : ℝ} (u : TimeL2 V s t) (w : TimeL2 H s t) :
    ⇑(joinedLp u w) =ᵐ[slab s t] fun r => joined (u r) (w r) := by
  filter_upwards [Lp.coeFn_add (leftIn (H:=H) |>.compLp u) (rightIn (V:=V) |>.compLp w),
    (leftIn (H:=H)).coeFn_compLp u,(rightIn (V:=V)).coeFn_compLp w] with r h l j
  calc
    _ = ((leftIn (V:=V) (H:=H)).compLp u) r + ((rightIn (V:=V) (H:=H)).compLp w) r := h
    _ = _ := by rw [l,j,←joined_add]

def actLp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s t : ℝ}
    (A : ℝ → X →L[ℝ] Y) (cA : Continuous A) (u : TimeL2 X s t) : TimeL2 Y s t :=
  (slab_eval_memLp A cA (Lp.memLp u)).toLp (fun r => A r (u r))

theorem actLp_ae {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s t : ℝ}
    (A : ℝ → X →L[ℝ] Y) (cA : Continuous A) (u : TimeL2 X s t) :
    ⇑(actLp A cA u)=ᵐ[slab s t] fun r => A r (u r) := MemLp.coeFn_toLp _


/-- The actual kinematic equation and the incoming divergence-form momentum
balance in the energy dual, before any trace has been proved. -/
def PhysicalPrimitive (J : V →L[ℝ] H) (K : ℝ → V →L[ℝ] V) (M : ℝ → H →L[ℝ] H)
    (C : ℝ → V →L[ℝ] H) {s t : ℝ} (x₀ : Phase V H) (f : TimeL2 H s t)
    (u : TimeL2 V s t) (w : TimeL2 H s t) : Prop :=
  ((fun r => J (u r)) =ᵐ[slab s t] fun r => J x₀.ofLp.1+∫ y in s..r,w y) ∧
  ((fun r => J.adjoint (M r (w r)+C r (u r))) =ᵐ[slab s t] fun r =>
    J.adjoint (M s x₀.ofLp.2+C s x₀.ofLp.1)+
      ∫ y in s..r,J.adjoint (f y)-(K y (u y)-(C y).adjoint (w y)))

/-- L² classes encoded in the material formulation satisfy that law if and only
if the original physical pair satisfies both uncompensated primitives. -/
theorem encoded_primitive_iff (J : V →L[ℝ] H) (K F : ℝ → V →L[ℝ] V)
    (M : ℝ → H →L[ℝ] H) (C : ℝ → V →L[ℝ] H) {s t : ℝ}
    (cK : Continuous K) (cC : Continuous C)
    (inv : ∀ r ∈ Icc s t, ∀ v, F r ((K r+J.adjoint.comp J) v)=v)
    (x₀ : Phase V H) (f : TimeL2 H s t) (u : TimeL2 V s t) (w : TimeL2 H s t)
    (fX z : TimeL2 (Phase V H) s t) (hf : ⇑fX=ᵐ[slab s t] fun r => joined 0 (f r))
    (hz : ⇑z=ᵐ[slab s t] fun r => encode (K r+J.adjoint.comp J) (C r) (joined (u r) (w r))) :
    IsMaterialPrimitive (rotation J) (fun r => material (F r) (M r) (C r))
        (fun r => (compensate J (F r) (C r)).adjoint) (incoming (M s) (C s) x₀) fX z ↔
      PhysicalPrimitive J K M C x₀ f u w := by
  let P := fun r => J.adjoint (M r (w r)+C r (u r))
  let d := fun r => J.adjoint (f r)-(K r (u r)-(C r).adjoint (w r))
  let k := fun r => J (u r)
  let p₀ := J.adjoint (M s x₀.ofLp.2+C s x₀.ofLp.1)
  let k₀ := J x₀.ofLp.1
  let T := fun r => z r+rotation J (fX r+((compensate J (F r) (C r)).adjoint).adjoint (z r))
  let lhs := fun r => rotation J (material (F r) (M r) (C r) (z r))
  have iu := (Lp.memLp u).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have iw := (Lp.memLp w).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have iff' := (Lp.memLp f).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have id : Integrable d (slab s t) :=
    (J.adjoint.integrable_comp iff').sub ((integrable_slab_eval _ cK iu).sub
      (integrable_slab_eval _ (ContinuousLinearMap.adjoint.continuous.comp cC) iw))
  have left : lhs=ᵐ[slab s t] fun r => joined (-(P r)) (k r) := by
    filter_upwards [hz,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r he hr
    dsimp only [lhs]
    rw [he,material_encode _ _ _ _ (inv r (Ioc_subset_Icc_self hr)),rotation_incoming]
  have rate : T=ᵐ[slab s t] fun r => joined (-(d r)) (w r) := by
    filter_upwards [hf,hz,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r he hf' hr
    dsimp only [T]
    rw [he,hf',ContinuousLinearMap.adjoint_adjoint]
    exact rotation_encoded_rate J (C r) (K r) (F r) (inv r (Ioc_subset_Icc_self hr)) _ _ _
  have inc : rotation J (incoming (M s) (C s) x₀)=joined (-p₀) k₀ :=
    rotation_incoming J (C s) (M s) x₀.ofLp.1 x₀.ofLp.2
  have right : (fun r => rotation J (incoming (M s) (C s) x₀)+∫ y in s..r,T y) =ᵐ[slab s t]
      fun r => joined (-p₀) k₀+∫ y in s..r, joined (-(d y)) (w y) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr
    rw [inc,subslab_interval_congr le_rfl hr.1.le hr.2 rate]
  change (lhs=ᵐ[slab s t] fun r => rotation J (incoming (M s) (C s) x₀)+∫ y in s..r,T y) ↔ _
  change _ ↔ (k=ᵐ[slab s t] fun r => k₀+∫ y in s..r,w y) ∧
    (P=ᵐ[slab s t] fun r => p₀+∫ y in s..r,d y)
  rw [←split_primitive id iw]
  exact ⟨fun h => left.symm.trans (h.trans right),fun h => left.trans (h.trans right.symm)⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed
