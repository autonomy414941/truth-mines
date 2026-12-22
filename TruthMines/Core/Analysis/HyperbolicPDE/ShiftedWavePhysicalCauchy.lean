module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWavePhaseTransport
public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWavePhysicalWork
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyCoordinates
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongClosedSlab

/-!
# Closed-slab evolution for the genuinely coupled wave variables

Decode the material solution on the original displacement–velocity Hilbert
pair. Uniqueness is with respect to the original weak moving tests, not a
smaller class of a priori continuous solutions.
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

private theorem classified_decode (J : V →L[ℝ] H) (K F : ℝ → V →L[ℝ] V)
    (M : ℝ → H →L[ℝ] H) (C : ℝ → V →L[ℝ] H) {s t : ℝ}
    (cK : ContDiff ℝ 1 K) (cC : ContDiff ℝ 1 C)
    (inv : ∀ r∈Icc s t, ∀ u, F r ((K r+J.adjoint.comp J) u)=u ∧ (K r+J.adjoint.comp J) (F r u)=u)
    (x₀ : Phase V H) (f : TimeL2 H s t) (fX : TimeL2 (Phase V H) s t)
    (hf : ⇑fX=ᵐ[slab s t] fun r => joined 0 (f r)) (X Z : ℝ → Phase V H)
    (decodeZ : ∀ r∈Icc s t,X r=decode (F r) (C r) (Z r))
    (classify : ∀ z : TimeL2 (Phase V H) s t,
      IsMaterialPrimitive (rotation J) (fun r => material (F r) (M r) (C r))
        (fun r => (compensate J (F r) (C r)).adjoint) (incoming (M s) (C s) x₀) fX z ↔
        ⇑z=ᵐ[slab s t] Z) (u : TimeL2 V s t) (w : TimeL2 H s t) :
      PhysicalPrimitive J K M C x₀ f u w ↔
        ((u:ℝ → V)=ᵐ[slab s t] fun r => (X r).ofLp.1) ∧
        ((w:ℝ → H)=ᵐ[slab s t] fun r => (X r).ofLp.2) := by
  let A := fun r => K r+J.adjoint.comp J
  let E := fun r => encode (A r) (C r)
  have cE : Continuous E := (encode_c1 (cK.add contDiff_const) cC).continuous
  let z := actLp E cE (joinedLp u w)
  have ze : ⇑z =ᵐ[slab s t] fun r => E r (joined (u r) (w r)) := by
    filter_upwards [actLp_ae E cE (joinedLp u w),joinedLp_ae u w] with r he hj
    exact he.trans (congrArg (E r) hj)
  have I₁ := fun r (hr:r∈Icc s t) u => (inv r hr u).1
  have I₂ := fun r (hr:r∈Icc s t) u => (inv r hr u).2
  have orig := encoded_primitive_iff J K F M C cK.continuous cC.continuous I₁ x₀ f u w fX z hf ze
  refine orig.symm.trans ((classify z).trans ?_)
  constructor
  · intro hz
    have h : (fun r => joined (u r) (w r))=ᵐ[slab s t] X := by
      filter_upwards [hz,ze,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hz he hr
      have mem := Ioc_subset_Icc_self hr
      rw [decodeZ r mem,←hz,he]
      exact (decode_encode _ _ _ (I₁ r mem) _).symm
    exact ⟨h.mono fun r h => congrArg (fun v : Phase V H => v.ofLp.1) h,
      h.mono fun r h => congrArg (fun v : Phase V H => v.ofLp.2) h⟩
  · rintro ⟨hu,hw⟩
    filter_upwards [hu,hw,ze,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hu hw he hr
    have xx : joined (u r) (w r)=X r := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
      exact Prod.ext hu hw
    rw [he,xx,decodeZ r (Ioc_subset_Icc_self hr)]
    exact encode_decode _ _ _ (I₂ r (Ioc_subset_Icc_self hr)) _

omit [CompleteSpace H] in
/-- The actual mass operator, not a guessed momentum relation, identifies the
two incoming velocities once the displacement and the momentum agree. -/
private theorem mass_injective (M : H →L[ℝ] H) {m : ℝ} (hm : 0<m)
    (lower : ∀ w, m*‖w‖^2 ≤ inner ℝ (M w) w) : Function.Injective M := by
  intro x y e
  have eq : M (x-y)=0 := by rw [map_sub,e,sub_self]
  have h := lower (x-y)
  rw [eq,inner_zero_left] at h
  have n := nonpos_of_mul_nonpos_right h hm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm n (sq_nonneg _))))


/-- Bounded displacement–velocity evolution for every finite-energy datum and
time-L² force. The mixed differential block is unrestricted in size. The
classifying equations are the original two physical primitives, and the
one-sided endpoint derivative and signed, *unaugmented* work are included. -/
theorem bounded_mixed_wave (J : V →L[ℝ] H) (iJ : Function.Injective J) (dJ : DenseRange J)
    (K : ℝ → V →L[ℝ] V) (M : ℝ → H →L[ℝ] H) (C : ℝ → V →L[ℝ] H) {s t : ℝ} (st : s<t)
    (cK : ContDiff ℝ 1 K) (cM : ContDiff ℝ 1 M) (cC : ContDiff ℝ 1 C)
    (sk : ∀ r∈Icc s t, ∀ u v,inner ℝ (K r u) v=inner ℝ (K r v) u)
    (sm : ∀ r∈Icc s t, ∀ u v,inner ℝ (M r u) v=inner ℝ (M r v) u)
    (ell : ∃ k : ℝ, 0<k ∧ ∀ r∈Icc s t, ∀ u,k*‖u‖^2 ≤ inner ℝ (K r u) u+‖J u‖^2)
    (dens : ∃ m : ℝ, 0<m ∧ ∀ r∈Icc s t, ∀ w,m*‖w‖^2 ≤ inner ℝ (M r w) w) :
    ∃ S : (Phase V H × TimeL2 H s t) →L[ℝ] C(Icc s t,Phase V H), ∀ x₀ f,
      let X := IccExtend st.le (S (x₀,f))
      X s=x₀ ∧
      (∀ (u : TimeL2 V s t) (w : TimeL2 H s t), PhysicalPrimitive J K M C x₀ f u w ↔
        (⇑u=ᵐ[slab s t] fun r => (X r).ofLp.1) ∧ (⇑w=ᵐ[slab s t] fun r => (X r).ofLp.2)) ∧
      (∀ r∈Icc s t, HasDerivWithinAt (fun y => J (X y).ofLp.1) (X r).ofLp.2 (Icc s t) r) ∧
      ∀ a∈Icc s t, ∀ b∈Icc s t,
        mixedEnergy (K b) (M b) (X b)-mixedEnergy (K a) (M a) (X a) =
          ∫ r in a..b,mixedPower (deriv K r) (deriv M r) (deriv C r) (X r) (f r) := by
  let A := fun r => K r+J.adjoint.comp J
  have cA : ContDiff ℝ 1 A := cK.add contDiff_const
  obtain ⟨k,hk,low⟩ := ell
  obtain ⟨m,hm,density⟩ := dens
  have diag (r : ℝ) (u v : V) : inner ℝ (A r u) v=inner ℝ (K r u) v+inner ℝ (J u) (J v) := by
    change inner ℝ (K r u+J.adjoint (J u)) v=_
    rw [inner_add_left,J.adjoint_inner_left]
  obtain ⟨F,cF,inv,sf,δ,hδ,lF⟩ := inverse_material A st hk cA
    (fun r hr u => by simpa only [diag,real_inner_self_eq_norm_sq] using low r hr u)
    (fun r hr u v => by rw [diag,diag,sk r hr u v,real_inner_comm (J u) (J v)])
  let B := fun r => material (F r) (M r) (C r)
  let Q := fun r => (compensate J (F r) (C r)).adjoint
  have cB : ContDiff ℝ 1 B := material_c1 cF cM cC
  have cQ : Continuous Q := ContinuousLinearMap.adjoint.continuous.comp (compensate_c1 J cF cC).continuous
  obtain ⟨c,hc,co⟩ := material_uniform_lower F M C cC hδ hm lF density
  obtain ⟨S₀,sol⟩ := bounded_material_evolution (rotation J) (injective J iJ dJ) B Q st hc
    (skew J) (fun r hr => material_symm _ _ _ (sf r hr) (sm r hr)) co cB cQ
  let fL : TimeL2 H s t →L[ℝ] TimeL2 (Phase V H) s t :=
    (rightIn (V:=V) (H:=H)).compLpL (p:=2) (μ:=slab s t)
  let I := incoming (M s) (C s)
  let pre := I.prodMap fL
  let D : C(Icc s t,Phase V H) →L[ℝ] C(Icc s t,Phase V H) :=
    pathAction (fun r => decode (F r) (C r)) (decode_c1 cF cC).continuous
  let S := D.comp (S₀.comp pre)
  refine ⟨S,?_⟩
  intro x₀ f
  let T := S₀ (I x₀,fL f)
  let X := IccExtend st.le (S (x₀,f))
  let Z := IccExtend st.le T
  have xeq (r) (hr:r∈Icc s t) : X r=decode (F r) (C r) (Z r) := by
    change IccExtend st.le (D T) r=decode (F r) (C r) (IccExtend st.le T r)
    rw [IccExtend_of_mem _ _ hr,IccExtend_of_mem _ _ hr]
    exact pathAction_apply _ _ _ _
  have ez (r) (hr:r∈Icc s t) : Z r=encode (A r) (C r) (X r) := by
    rw [xeq r hr]; exact (encode_decode _ _ _ (fun v => (inv r hr v).2) _).symm
  obtain ⟨cls,initial,_,energy⟩ := sol (I x₀) (fL f)
  have init : B s (Z s)=I x₀ := initial
  have smem : s∈Icc s t := ⟨le_rfl,st.le⟩
  have eq0 : X s=x₀ := by
    apply incoming_injective (M s) (mass_injective (M s) hm (density s smem)) (C s)
    calc
      _ = B s (encode (A s) (C s) (X s)) := (material_encode _ _ _ _ (fun u => (inv s smem u).1) _).symm
      _ = B s (Z s) := congrArg (B s) (ez s smem).symm
      _ = _ := init
  have fval : ⇑(fL f)=ᵐ[slab s t] fun r => joined 0 (f r) := (rightIn (V:=V) (H:=H)).coeFn_compLpL f
  have cl := classified_decode J K F M C cK cC inv x₀ f (fL f) fval X Z xeq cls
  have cX : Continuous X := (continuous_IccExtend_iff (h:=st.le)).mpr (S (x₀,f)).continuous
  let pu := (WithLp.fstL 2 ℝ V H).compLeftContinuous ℝ (Icc s t) (S (x₀,f))
  let pw := (WithLp.sndL 2 ℝ V H).compLeftContinuous ℝ (Icc s t) (S (x₀,f))
  let u := continuousSlabToLp st.le pu
  let w := continuousSlabToLp st.le pw
  have uval : ⇑u=ᵐ[slab s t] fun r => (X r).ofLp.1 := continuousSlabToLp_ae st.le pu
  have wval : ⇑w=ᵐ[slab s t] fun r => (X r).ofLp.2 := continuousSlabToLp_ae st.le pw
  have vel := Coordinates.pivotStrongDerivative_of_primitive (J:=J) st ((cl u w).mpr ⟨uval,wval⟩).1
    ((WithLp.fstL 2 ℝ V H).continuous.comp cX) ((WithLp.sndL 2 ℝ V H).continuous.comp cX) uval wval
  refine ⟨eq0,cl,vel,?_⟩
  apply physical_work_of_material J K F M C cK cF cM cC (fun r hr u => (inv r hr u).1) sf sm X Z cX ez vel f (fL f) fval
  intro a ha b hb
  simpa only [B,Q,ContinuousLinearMap.adjoint_adjoint] using energy a ha b hb


section GraphCoordinates

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- Bounded native-coordinate evolution, physical weak classification, and signed work. -/
def GraphSolutionSpec (L : N ≃L[ℝ] V) (J : V →L[ℝ] H) (K : ℝ → V →L[ℝ] V)
    (M : ℝ → H →L[ℝ] H) (C : ℝ → V →L[ℝ] H) {s t : ℝ} (st : s<t) : Prop :=
    ∃ S : (N × H × TimeL2 H s t) →L[ℝ] C(Icc s t,N) × C(Icc s t,H), ∀ u₀ w₀ f,
      let U := IccExtend st.le (S (u₀,w₀,f)).1
      let W := IccExtend st.le (S (u₀,w₀,f)).2
      let X := fun r => joined (L (U r)) (W r)
      U s=u₀ ∧ W s=w₀ ∧
      (∀ (u : TimeL2 V s t) (w : TimeL2 H s t), PhysicalPrimitive J K M C (joined (L u₀) w₀) f u w ↔
        (⇑u=ᵐ[slab s t] fun r => L (U r)) ∧ (⇑w=ᵐ[slab s t] W)) ∧
      (∀ r∈Icc s t,HasDerivWithinAt (fun q => J (L (U q))) (W r) (Icc s t) r) ∧
      ∀ a∈Icc s t,∀ b∈Icc s t,mixedEnergy (K b) (M b) (X b)-mixedEnergy (K a) (M a) (X a) =
        ∫ r in a..b,mixedPower (deriv K r) (deriv M r) (deriv C r) (X r) (f r)

/-- Transport the closed evolution itself, not just existence for each datum,
through a bounded linear identification of the original energy domain. -/
theorem on_energy_graph (L : N ≃L[ℝ] V) (J : V →L[ℝ] H) (iJ : Function.Injective J)
    (dJ : DenseRange J) (K : ℝ → V →L[ℝ] V) (M : ℝ → H →L[ℝ] H) (C : ℝ → V →L[ℝ] H)
    {s t : ℝ} (st : s<t) (cK : ContDiff ℝ 1 K) (cM : ContDiff ℝ 1 M) (cC : ContDiff ℝ 1 C)
    (sk : ∀ r∈Icc s t, ∀ u v,inner ℝ (K r u) v=inner ℝ (K r v) u)
    (sm : ∀ r∈Icc s t, ∀ u v,inner ℝ (M r u) v=inner ℝ (M r v) u)
    (ell : ∃ k : ℝ, 0<k ∧ ∀ r∈Icc s t, ∀ u,k*‖u‖^2 ≤ inner ℝ (K r u) u+‖J u‖^2)
    (dens : ∃ m : ℝ, 0<m ∧ ∀ r∈Icc s t, ∀ w,m*‖w‖^2 ≤ inner ℝ (M r w) w) :
    GraphSolutionSpec L J K M C st := by
  obtain ⟨S₀,h⟩ := bounded_mixed_wave J iJ dJ K M C st cK cM cC sk sm ell dens
  let T := TimeL2 H s t
  let B := ContinuousLinearMap.snd ℝ N (H×T)
  let P := packMap (L.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ N (H×T)))
    ((ContinuousLinearMap.fst ℝ H T).comp B)
  let pre := P.prod ((ContinuousLinearMap.snd ℝ H T).comp B)
  let l := L.symm.toContinuousLinearMap.comp (WithLp.fstL 2 ℝ V H)
  let post := (l.compLeftContinuous ℝ (Icc s t)).prod
    ((WithLp.sndL 2 ℝ V H).compLeftContinuous ℝ (Icc s t))
  let S := post.comp (S₀.comp pre)
  refine ⟨S,?_⟩
  intro u₀ w₀ f
  let x₀ := joined (L u₀) w₀
  let X := IccExtend st.le (S₀ (x₀,f))
  let U := IccExtend st.le (S (u₀,w₀,f)).1
  let W := IccExtend st.le (S (u₀,w₀,f)).2
  have uval (r:ℝ) : L (U r)=(X r).ofLp.1 := L.apply_symm_apply _
  have wval (r:ℝ) : W r=(X r).ofLp.2 := rfl
  have pair (r:ℝ) : joined (L (U r)) (W r)=X r :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective (Prod.ext (uval r) (wval r))
  obtain ⟨ini,cl,vel,en⟩ := h x₀ f
  change X s=x₀ at ini
  refine ⟨L.injective ((uval s).trans (congrArg (fun z : Phase V H => z.ofLp.1) ini)),
    (wval s).trans (congrArg (fun z : Phase V H => z.ofLp.2) ini),?_,?_,?_⟩
  · intro u w
    change _ ↔ (⇑u=ᵐ[slab s t] fun r => L (U r)) ∧ (⇑w=ᵐ[slab s t] W)
    rw [show W=(fun r => (X r).ofLp.2) from funext wval]
    simp_rw [uval]
    exact cl u w
  · intro r hr
    change HasDerivWithinAt (fun q => J (L (U q))) (W r) (Icc s t) r
    simp_rw [uval]
    exact vel r hr
  · intro a ha b hb
    change mixedEnergy _ _ (joined (L (U b)) (W b))-mixedEnergy _ _ (joined (L (U a)) (W a))=
      ∫ r in a..b,mixedPower (deriv K r) (deriv M r) (deriv C r) (joined (L (U r)) (W r)) (f r)
    simp_rw [pair]
    exact en a ha b hb

end GraphCoordinates
end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed
