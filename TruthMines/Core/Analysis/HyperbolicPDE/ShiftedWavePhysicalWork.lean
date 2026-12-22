module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWavePhaseTransport
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongClosedSlab

/-!
# Signed work of the original mixed wave

The material law controls the augmented energy. The derivative of the genuine
pivot displacement removes exactly the augmentation; the mixed derivative work
has coefficient minus one, for either orientation of the time interval.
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

omit [CompleteSpace H] in
private theorem pivot_square_work {s t : ℝ} (P W : ℝ → H) (cP : Continuous P) (cW : Continuous W)
    (dP : ∀ r∈Icc s t, HasDerivWithinAt P (W r) (Icc s t) r)
    {a b : ℝ} (ha : a∈Icc s t) (hb : b∈Icc s t) :
    ‖P b‖^2-‖P a‖^2=∫ r in a..b,2*inner ℝ (P r) (W r) := by
  have forward (a b : ℝ) (ha : a∈Icc s t) (hb : b∈Icc s t) (ab : a≤b) :
      (∫ r in a..b,2*inner ℝ (P r) (W r))=inner ℝ (P b) (P b)-inner ℝ (P a) (P a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab (cP.inner cP).continuousOn
    · intro r hr
      have openR : Icc s t∈𝓝 r :=
        mem_of_superset (Ioo_mem_nhds (ha.1.trans_lt hr.1) (hr.2.trans_le hb.2)) Ioo_subset_Icc_self
      have d := (dP r ⟨ha.1.trans hr.1.le,hr.2.le.trans hb.2⟩).hasDerivAt openR
      apply (d.inner ℝ d).congr_deriv
      rw [real_inner_comm (W r) (P r)]; ring
    · exact (continuous_const.mul (cP.inner cW)).intervalIntegrable _ _
  rcases le_total a b with ab|ba
  · simpa only [real_inner_self_eq_norm_sq] using (forward a b ha hb ab).symm
  · rw [intervalIntegral.integral_symm b a,forward b a hb ha ba]
    simp only [real_inner_self_eq_norm_sq]; ring

/-- Actual physical energy, with no norm of the artificial pivot mass. -/
def mixedEnergy (K : V →L[ℝ] V) (M : H →L[ℝ] H) (x : Phase V H) : ℝ :=
  (inner ℝ (M x.ofLp.2) x.ofLp.2+inner ℝ (K x.ofLp.1) x.ofLp.1)/2

/-- The signed coefficient work is evaluated at the original velocity, not
at the shifted canonical momentum. -/
def mixedPower (K' : V →L[ℝ] V) (M' : H →L[ℝ] H) (C' : V →L[ℝ] H) (x : Phase V H) (f : H) : ℝ :=
  inner ℝ f x.ofLp.2+(inner ℝ (K' x.ofLp.1) x.ofLp.1-inner ℝ (M' x.ofLp.2) x.ofLp.2)/2-
    inner ℝ (C' x.ofLp.1) x.ofLp.2

/-- The physical work formula follows from the signed material formula for the
same trajectory; endpoints and the two continuous representatives are fixed. -/
theorem physical_work_of_material (J : V →L[ℝ] H) (K F : ℝ → V →L[ℝ] V)
    (M : ℝ → H →L[ℝ] H) (C : ℝ → V →L[ℝ] H) {s t : ℝ}
    (cK : ContDiff ℝ 1 K) (cF : ContDiff ℝ 1 F) (cM : ContDiff ℝ 1 M) (cC : ContDiff ℝ 1 C)
    (inv : ∀ r∈Icc s t, ∀ u,F r ((K r+J.adjoint.comp J) u)=u)
    (sf : ∀ r∈Icc s t, ∀ u v,inner ℝ (F r u) v=inner ℝ (F r v) u)
    (sm : ∀ r∈Icc s t, ∀ u v,inner ℝ (M r u) v=inner ℝ (M r v) u)
    (X Z : ℝ → Phase V H) (cX : Continuous X)
    (ez : ∀ r∈Icc s t,Z r=encode (K r+J.adjoint.comp J) (C r) (X r))
    (dU : ∀ r∈Icc s t,HasDerivWithinAt (fun y => J (X y).ofLp.1) (X r).ofLp.2 (Icc s t) r)
    (f : TimeL2 H s t) (fX : TimeL2 (Phase V H) s t)
    (hf : ⇑fX=ᵐ[slab s t] fun r => joined 0 (f r))
    (work : ∀ a∈Icc s t,∀ b∈Icc s t,
      let B := fun r => material (F r) (M r) (C r)
      inner ℝ (B b (Z b)) (Z b)-inner ℝ (B a (Z a)) (Z a) =
        ∫ r in a..b,2*inner ℝ (fX r+compensate J (F r) (C r) (Z r)) (Z r)-
          inner ℝ (deriv B r (Z r)) (Z r)) :
    ∀ a∈Icc s t,∀ b∈Icc s t,mixedEnergy (K b) (M b) (X b)-mixedEnergy (K a) (M a) (X a) =
      ∫ r in a..b,mixedPower (deriv K r) (deriv M r) (deriv C r) (X r) (f r) := by
  let u := fun r => (X r).ofLp.1
  let w := fun r => (X r).ofLp.2
  let A := fun r => K r+J.adjoint.comp J
  let B := fun r => material (F r) (M r) (C r)
  let E := fun r => mixedEnergy (K r) (M r) (X r)
  let g := fun r => mixedPower (deriv K r) (deriv M r) (deriv C r) (X r) (f r)
  let j := fun r => 2*inner ℝ (J (u r)) (w r)
  have cu : Continuous u := (WithLp.fstL 2 ℝ V H).continuous.comp cX
  have cw : Continuous w := (WithLp.sndL 2 ℝ V H).continuous.comp cX
  have cj : Continuous j := continuous_const.mul ((J.continuous.comp cu).inner cw)
  have dA (r : ℝ) : deriv A r=deriv K r :=
    (((contDiff_one_iff_deriv.mp cK).1 r).hasDerivAt.add_const (J.adjoint.comp J)).deriv
  have Ed (r) (hr:r∈Icc s t) : inner ℝ (B r (Z r)) (Z r)=2*E r+‖J (u r)‖^2 := by
    rw [ez r hr,physical_diagonal _ _ _ _ (inv r hr)]
    change inner ℝ (K r (u r)+J.adjoint (J (u r))) (u r)+inner ℝ (M r (w r)) (w r)=
      2*((inner ℝ (M r (w r)) (w r)+inner ℝ (K r (u r)) (u r))/2)+‖J (u r)‖^2
    rw [inner_add_left,J.adjoint_inner_left,real_inner_self_eq_norm_sq]; ring
  have interior : ∀ᵐ r ∂slab s t,r∈Ioo s t :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      ((Ioo_ae_eq_Ioc (μ:=(volume:Measure ℝ)) (a:=s) (b:=t)).mono fun _ h hin => h.mpr hin)
  have rate : (fun r => 2*inner ℝ (fX r+compensate J (F r) (C r) (Z r)) (Z r)-
        inner ℝ (deriv B r (Z r)) (Z r)) =ᵐ[slab s t] fun r => 2*g r+j r := by
    filter_upwards [hf,interior] with r hf hr
    have hm := Ioo_subset_Icc_self hr
    have law := physical_material_derivative A F M C (cK.add contDiff_const) cF cM cC hr inv
      (sf r hm) (sm r hm) (X r)
    change inner ℝ (deriv B r (encode (A r) (C r) (X r))) (encode (A r) (C r) (X r))=_ at law
    rw [dA r] at law
    change 2*inner ℝ (fX r+compensate J (F r) (C r) (Z r)) (Z r)-
      inner ℝ (deriv B r (Z r)) (Z r)=2*g r+j r
    rw [hf,ez r hm,law,WithLp.prod_inner_apply]
    change 2*(inner ℝ (0+0:V) ((A r) (u r)-(C r).adjoint (w r))+
      inner ℝ (f r+J (F r (A r (u r)-(C r).adjoint (w r)+(C r).adjoint (w r)))) (w r))-
      (-inner ℝ (deriv K r (u r)) (u r)+2*inner ℝ (deriv C r (u r)) (w r)+
        inner ℝ (deriv M r (w r)) (w r))=_
    rw [zero_add,inner_zero_left,zero_add,sub_add_cancel,inv r hm,inner_add_left]
    change _=2*(inner ℝ (f r) (w r)+(inner ℝ (deriv K r (u r)) (u r)-inner ℝ (deriv M r (w r)) (w r))/2-
      inner ℝ (deriv C r (u r)) (w r))+2*inner ℝ (J (u r)) (w r)
    ring
  have ig : Integrable g (slab s t) := by
    have i₁ := integrable_inner_slab_test ((Lp.memLp f).integrable (by norm_num : (1:ENNReal)≤2)) cw
    have c₂ : Continuous (fun r => (inner ℝ (deriv K r (u r)) (u r)-inner ℝ (deriv M r (w r)) (w r))/2-
        inner ℝ (deriv C r (u r)) (w r)) :=
      (((((contDiff_one_iff_deriv.mp cK).2.clm_apply cu).inner cu).sub
        (((contDiff_one_iff_deriv.mp cM).2.clm_apply cw).inner cw)).div_const 2).sub
        (((contDiff_one_iff_deriv.mp cC).2.clm_apply cu).inner cw)
    have i₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le (show min s t ≤ max s t from min_le_max)).mp
      (c₂.intervalIntegrable (μ:=volume) (min s t) (max s t))
    have islab := i₂.mono_set (Ioc_subset_Ioc (min_le_left s t) (le_max_right s t))
    apply (i₁.add islab).congr
    exact .of_forall fun r => by dsimp only [Pi.add_apply,g,mixedPower,u,w]; ring
  intro a ha b hb
  have interval : IntervalIntegrable g volume a b := by
    rcases le_total a b with e|e
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le e).mpr
        (ig.mono_measure (subslab_measure_le ha.1 hb.2))
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le e).mpr
        (ig.mono_measure (subslab_measure_le hb.1 ha.2))).symm
  have e := work a ha b hb
  change inner ℝ (B b (Z b)) (Z b)-inner ℝ (B a (Z a)) (Z a)=_ at e
  rw [Ed b hb,Ed a ha,integral_congr_slab ha hb rate,
    intervalIntegral.integral_add (interval.const_mul 2) (cj.intervalIntegrable a b),
    intervalIntegral.integral_const_mul] at e
  have p := pivot_square_work (fun r => J (u r)) w (J.continuous.comp cu) cw dU ha hb
  change E b-E a=∫ r in a..b,g r
  change ‖J (u b)‖^2-‖J (u a)‖^2=∫ r in a..b,j r at p
  linarith only [p,e]

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed
