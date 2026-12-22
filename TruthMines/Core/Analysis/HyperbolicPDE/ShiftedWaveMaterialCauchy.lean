module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWaveExistence
public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWaveEndpointWork
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongEndpointBalance
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyMomentum
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongWellPosedness
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyClosedGraph
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The Cauchy law for the original weak material equation

The adjoint tests imply one actual vector-valued Bochner primitive. Time-clamping
the physical coefficient and zero-extending only the Lebesgue classes allows
the strong endpoint theorem to apply without assuming any extra traces.
-/
set_option autoImplicit false
@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem paired_integral {s t : ℝ} (x : TimeL2 X s t) (v : C(ℝ,X)) :
    inner ℝ x (timeLpLinear X s t v) = ∫ r, inner ℝ (x r) (v r) ∂slab s t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeLpLinear_ae s t v] with r hr
  rw [hr]

omit [CompleteSpace X] in
theorem integrable_inner_slab_test {s t : ℝ} {x v : ℝ → X} (hx : Integrable x (slab s t))
    (hv : Continuous v) : Integrable (fun r => inner ℝ (x r) (v r)) (slab s t) := by
  have h := integrable_slab_eval (fun r => innerSL ℝ (v r)) ((innerSL ℝ).continuous.comp hv) hx
  apply h.congr
  exact .of_forall (fun r => real_inner_comm _ _)

theorem transpose_to_primitive (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X)
    {s t : ℝ} (st : s ≤ t) (sk : ∀ x y, inner ℝ (R x) y = -inner ℝ x (R y))
    (sym : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (cB : Continuous B) (cQ : Continuous Q) (y : X) (f u : TimeL2 X s t)
    (h : ∀ φ : zeroPaths X t, inner ℝ u (residual R B Q cB cQ s t φ) = loadFunctional R y f φ) :
    (fun r => R (B r (u r))) =ᵐ[slab s t] fun r => R y +
      ∫ a in s..r, u a + R (f a + (Q a).adjoint (u a)) := by
  let p := fun r => R (B r (u r))
  let d := fun r => u r + R (f r + (Q r).adjoint (u r))
  have iu : Integrable (u : ℝ → X) (slab s t) := (Lp.memLp u).integrable (by norm_num)
  have ifc : Integrable (f : ℝ → X) (slab s t) := (Lp.memLp f).integrable (by norm_num)
  have ip : Integrable p (slab s t) := R.integrable_comp (integrable_slab_eval B cB iu)
  have cA : Continuous (fun r => (Q r).adjoint) := ContinuousLinearMap.adjoint.continuous.comp cQ
  have id : Integrable d (slab s t) :=
    iu.add (R.integrable_comp (ifc.add (integrable_slab_eval _ cA iu)))
  apply first_order_weak_primitive (p := p) (d := d) (p₀ := R y) st ip id
  intro η x dη ht
  let v := fun r => η r • x
  have cv : ContDiff ℝ 1 v := dη.smul contDiff_const
  let φ := pathOfContDiff v cv (show v t = 0 by simp [v,ht])
  have dv (r : ℝ) : deriv v r = deriv η r • x :=
    ((((contDiff_one_iff_deriv.mp dη).1 r).hasDerivAt).smul_const x).deriv
  let A := adjointProfile R B Q cB cQ t φ
  let j := pivotValues R t φ
  have eq := h φ
  change inner ℝ u (timeLpLinear X s t A) = inner ℝ f (timeLpLinear X s t j) + inner ℝ y (R (v s)) at eq
  rw [paired_integral,paired_integral] at eq
  have ie := integrable_inner_slab_test id cv.continuous
  have iw := integrable_inner_slab_test ip (contDiff_one_iff_deriv.mp cv).2
  have iff' := integrable_inner_slab_test ifc (R.continuous.comp cv.continuous)
  have iEW : Integrable (fun r => inner ℝ (d r) (v r) + inner ℝ (p r) (deriv v r)) (slab s t) := ie.add iw
  have iF : Integrable (fun r => inner ℝ (f r) (R (v r))) (slab s t) := iff'
  have tr : (∫ r, inner ℝ (u r) (A r) ∂slab s t) =
      (∫ r, inner ℝ (d r) (v r) ∂slab s t) + (∫ r, inner ℝ (p r) (deriv v r) ∂slab s t) +
        ∫ r, inner ℝ (f r) (R (v r)) ∂slab s t := by
    rw [← integral_add ie iw, ← integral_add iEW iF]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    change inner ℝ (u r) (adjointProfile R B Q cB cQ t φ r) = _
    rw [profile_eq]
    change inner ℝ (u r) (v r - B r (R (deriv v r)) - Q r (R (v r))) =
      inner ℝ (u r + R (f r + (Q r).adjoint (u r))) (v r) +
      inner ℝ (R (B r (u r))) (deriv v r) + inner ℝ (f r) (R (v r))
    simp only [inner_sub_right,inner_add_left,sk,(Q r).adjoint_inner_left]
    rw [sym r (Ioc_subset_Icc_self hr) (u r) (R (deriv v r)), real_inner_comm (B r (R (deriv v r))) (u r)]
    ring
  rw [tr] at eq
  change _ = (∫ r, inner ℝ (f r) (R (v r)) ∂slab s t) + inner ℝ y (R (v s)) at eq
  have initial : inner ℝ y (R (v s)) = -inner ℝ (R y) (v s) := by rw [sk]; simp
  rw [initial] at eq
  simp only [dv,v,real_inner_smul_right] at ie eq
  exact ⟨ie,by linarith only [eq]⟩

open Steklov

/-- Restriction to the physical slab is the original class; no unknown boundary
flux or continuation beyond the slab is used to regularize the weak equation. -/
private def zeroLift {s t : ℝ} (u : TimeL2 X s t) : GlobalL2 X :=
  ((memLp_indicator_iff_restrict (μ:=volume) measurableSet_Ioc.nullMeasurableSet).mpr
    (Lp.memLp u)).toLp ((Ioc s t).indicator (u : ℝ → X))

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
private theorem zeroLift_on {s t : ℝ} (u : TimeL2 X s t) : ⇑(zeroLift u) =ᵐ[slab s t] ⇑u := by
  have eq : ⇑(zeroLift u) =ᵐ[volume] (Ioc s t).indicator (u : ℝ→X) :=
    MemLp.coeFn_toLp _
  filter_upwards [ae_restrict_of_ae eq,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr mem
  exact hr.trans (indicator_of_mem mem _)

theorem integral_congr_slab {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s t a b : ℝ} (ha : a∈Icc s t) (hb : b∈Icc s t) {x y : ℝ→Y}
    (xy : x=ᵐ[slab s t] y) : (∫ r in a..b, x r) = ∫ r in a..b, y r := by
  rcases le_total a b with h | h
  · exact subslab_interval_congr ha.1 h hb.2 xy
  · rw [intervalIntegral.integral_symm (f:=x) b a,intervalIntegral.integral_symm (f:=y) b a]
    exact congrArg Neg.neg (subslab_interval_congr hb.1 h ha.2 xy)

/-- Closed-slab trace and all-time signed work for the original material law. It
uses the actual C¹-in-time coefficient, including all signs in the work term. -/
theorem trace_work_of_primitive (R : X →L[ℝ] X) (B : ℝ → X →L[ℝ] X)
    {s t c : ℝ} (st : s<t) (c0 : 0<c) (p : X) (u f : TimeL2 X s t)
    (sk : ∀ x : X, inner ℝ x (R x)=0) (cB : ContDiff ℝ 1 B)
    (bs : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y=inner ℝ (B r y) x)
    (co : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x)
    (prim : (fun r => R (B r (u r))) =ᵐ[slab s t] fun r => p+∫ v in s..r, u v+R (f v)) :
    ∃ W : C(ℝ,X), (⇑u=ᵐ[slab s t] ⇑W) ∧
      (∀ q ∈ Icc s t, R (B q (W q))=p+∫ v in s..q, W v+R (f v)) ∧
      ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, inner ℝ (B b (W b)) (W b)-inner ℝ (B a (W a)) (W a) =
        ∫ r in a..b, 2*inner ℝ (f r) (W r)-inner ℝ (deriv B r (W r)) (W r) := by
  let C := fun q : ℝ => B (projIcc s t st.le q)
  let D := (Ioo s t).indicator (deriv B)
  obtain ⟨_,⟨K,lip⟩,db⟩ := clamped_time_curve_regular st B cB
  have md : AEStronglyMeasurable D :=
    (contDiff_one_iff_deriv.mp cB).2.aestronglyMeasurable.indicator measurableSet_Ioo
  have hi {q : ℝ} (hq : q∈Icc s t) : C q = B q := by
    change B (max s (min t q)) = B q
    rw [min_eq_right hq.2,max_eq_right hq.1]
  have dval : D =ᵐ[slab s t] deriv B := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne t)] with q hq hn
    exact indicator_of_mem (show q∈Ioo s t from ⟨hq.1,lt_of_le_of_ne hq.2 hn⟩) _
  let z := zeroLift u
  let g := zeroLift f
  have zu := zeroLift_on u
  have gf := zeroLift_on f
  have ca (q : ℝ) (hq : q∈Icc s t) (x : X) (y : X) : inner ℝ (C q x) y=inner ℝ (C q y) x := by
    rw [hi hq]; exact bs q hq x y
  have lower (q : ℝ) (hq : q∈Icc s t) (x : X) : c*‖x‖^2 ≤ inner ℝ (C q x) x := by
    rw [hi hq]; exact co q hq x
  have eq : (fun q => R (C q (z q))) =ᵐ[slab s t] fun q => p+∫ v in s..q, z v+R (g v) := by
    have pp : (fun v => z v+R (g v))=ᵐ[slab s t] fun v => u v+R (f v) := by
      filter_upwards [zu,gf] with r hr hf; rw [show z r=u r from hr,show g r=f r from hf]
    filter_upwards [prim,zu,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with q hq hu mem
    have m := Ioc_subset_Icc_self mem
    rw [hi m,show z q=u q from hu,hq,integral_congr_slab ⟨le_rfl,st.le⟩ m pp]
  obtain ⟨W,zw,wp⟩ := strong_representative R C D st c0 p z g eq sk K lip md db ca lower
  refine ⟨W,zu.symm.trans zw,?_,?_⟩
  · intro q hq
    have he := wp q hq
    rw [hi hq] at he
    rw [he]
    apply congrArg (p+·)
    apply integral_congr_slab ⟨le_rfl,st.le⟩ hq
    filter_upwards [gf] with r hr; rw [show g r=f r from hr]
  · intro a ha b hb
    have E := signed_material_work R C D st p z g eq sk K lip md db ca W zw a ha b hb
    rw [hi ha,hi hb] at E
    rw [E]
    apply integral_congr_slab ha hb
    filter_upwards [gf,dval] with r hr hd
    rw [show g r=f r from hr,show D r=deriv B r from hd]

/-- A continuous-in-time bounded operator on a compact physical slab preserves
strong time-L² even for nonseparable target Hilbert spaces. -/
theorem memLp_apply_slab {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : ℝ → E →L[ℝ] F) (hc : Continuous Q)
    {s t : ℝ} (u : TimeL2 E s t) : MemLp (fun r => Q r (u r)) 2 (slab s t) := by
  obtain ⟨K,bd⟩ : ∃ K : ℝ, ∀ r ∈ Icc s t, ‖Q r‖ ≤ K :=
    isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_le_mul (c:=K) (Lp.memLp u)
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.prodMk (Lp.memLp u).aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr
  exact ((Q r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bd r (Ioc_subset_Icc_self hr)) (norm_nonneg _))

/-- Incorporate the actual bounded lower-order forcing without assuming a trace. -/
theorem trace_work_of_forced_primitive (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X) {s t c : ℝ}
    (st : s<t) (c0 : 0<c) (sk : ∀ x y, inner ℝ (R x) y = -inner ℝ x (R y))
    (bs : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y=inner ℝ (B r y) x)
    (co : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x)
    (cB : ContDiff ℝ 1 B) (cQ : Continuous Q) (y : X) (f u : TimeL2 X s t)
    (tri : (fun r => R (B r (u r))) =ᵐ[slab s t] fun r =>
      R y + ∫ v in s..r, u v+R (f v+(Q v).adjoint (u v))) :
    ∃ W : C(ℝ,X), (⇑u=ᵐ[slab s t] ⇑W) ∧
      (∀ q ∈ Icc s t, R (B q (W q))=R y+∫ v in s..q, W v+R (f v+(Q v).adjoint (W v))) ∧
      ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, inner ℝ (B b (W b)) (W b)-inner ℝ (B a (W a)) (W a) =
        ∫ r in a..b, 2*inner ℝ (f r+(Q r).adjoint (W r)) (W r)-inner ℝ (deriv B r (W r)) (W r) := by
  let F := fun r => f r+(Q r).adjoint (u r)
  have mF : MemLp F 2 (slab s t) := (Lp.memLp f).add
    (memLp_apply_slab (fun r => (Q r).adjoint) (ContinuousLinearMap.adjoint.continuous.comp cQ) u)
  let g := mF.toLp F
  have gf : ⇑g=ᵐ[slab s t] F := mF.coeFn_toLp
  have prim : (fun q => R (B q (u q))) =ᵐ[slab s t] fun q => R y+∫ v in s..q, u v+R (g v) := by
    filter_upwards [tri,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with q hh hq
    rw [hh]; apply congrArg (R y+·)
    apply integral_congr_slab ⟨le_rfl,st.le⟩ (Ioc_subset_Icc_self hq)
    filter_upwards [gf] with r hr; rw [hr]
  have sk0 (x : X) : inner ℝ x (R x)=0 := by linarith only [sk x x,real_inner_comm (R x) x]
  obtain ⟨W,uw,WP,WE⟩ := trace_work_of_primitive R B st c0 (R y) u g sk0 cB bs co prim
  have gw : ⇑g=ᵐ[slab s t] fun v => f v+(Q v).adjoint (W v) := by
    filter_upwards [gf,uw] with r hr hu; rw [hr]; change f r+(Q r).adjoint (u r)=_; rw [hu]
  refine ⟨W,uw,?_,?_⟩
  · intro q hq; rw [WP q hq]; apply congrArg (R y+·)
    apply integral_congr_slab ⟨le_rfl,st.le⟩ hq
    filter_upwards [gw] with v hv; rw [hv]
  · intro a ha b hb; rw [WE a ha b hb]
    apply integral_congr_slab ha hb
    filter_upwards [gw] with v hv; rw [hv]


/-- Scalar integral Grönwall for a zero initial energy. The integrating factor is
applied to the real work primitive, so only the work density has to be continuous. -/
private theorem zero_energy_comparison {s t k : ℝ} (st : s≤t) (E G : ℝ→ℝ)
    (cG : Continuous G)
    (en : ∀ r ∈ Icc s t, 0 ≤ E r)
    (ep : ∀ r ∈ Icc s t, E r=∫ x in s..r, G x)
    (gr : ∀ r ∈ Icc s t, G r≤k*E r) : ∀ r ∈ Icc s t, E r=0 := by
  let H := fun x : ℝ => ∫ y in s..x, G y
  have d (x : ℝ) : HasDerivAt H (G x) x :=
    intervalIntegral.integral_hasDerivAt_right (cG.intervalIntegrable _ _)
      cG.aestronglyMeasurable.stronglyMeasurableAtFilter cG.continuousAt
  have cH : Continuous H := continuous_iff_continuousAt.mpr (fun x => (d x).continuousAt)
  let V := fun r : ℝ => Real.exp (-k*r)*H r
  let P := fun r : ℝ => Real.exp (-k*r)*(G r-k*H r)
  have dv (x : ℝ) : HasDerivAt V (P x) x := by
    have e : HasDerivAt (fun r : ℝ => -k*r) (-k) x := by simpa using (hasDerivAt_id x).const_mul (-k)
    convert e.exp.mul (d x) using 1; simp [P]; ring
  have cv : Continuous V := continuous_iff_continuousAt.mpr fun x => (dv x).continuousAt
  have ant : AntitoneOn V (Icc s t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cv.continuousOn (f':=P)
    · intro x _; exact (dv x).hasDerivWithinAt
    · intro x hx
      have xc : x∈Icc s t := interior_subset hx
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (by simpa only [H,←ep x xc] using gr x xc))
  intro r hr
  have b := ant (show s∈Icc s t from ⟨le_rfl,st⟩) hr hr.1
  have er : Real.exp (-k*r)*E r≤0 := by
    simpa only [V,H,intervalIntegral.integral_same,mul_zero,←ep r hr] using b
  exact le_antisymm (nonpos_of_mul_nonpos_right er (Real.exp_pos _)) (en r hr)

/-- Homogeneous uniqueness on the full energy space, with no regularity of the
weak state or of an inverse skew generator. -/
theorem homogeneous_primitive_zero (R : X →L[ℝ] X) (inj : Function.Injective R)
    (B Q : ℝ → X →L[ℝ] X) {s t c : ℝ} (st : s<t) (c0 : 0<c)
    (sk : ∀ x y, inner ℝ (R x) y = -inner ℝ x (R y))
    (bs : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y=inner ℝ (B r y) x)
    (co : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x)
    (cB : ContDiff ℝ 1 B) (cQ : Continuous Q) (u : TimeL2 X s t)
    (prim : (fun r => R (B r (u r))) =ᵐ[slab s t] fun r =>
      R (0:X)+∫ v in s..r, u v+R ((Q v).adjoint (u v))) : u=0 := by
  have zf : (⇑(0:TimeL2 X s t)) =ᵐ[slab s t] fun _ => (0:X) :=
    Lp.coeFn_zero X 2 (slab s t)
  have pr : (fun r => R (B r (u r))) =ᵐ[slab s t] fun r => R (0:X)+
      ∫ v in s..r, u v+R ((0:TimeL2 X s t) v+(Q v).adjoint (u v)) := by
    filter_upwards [prim,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hh hr
    rw [hh]
    apply congrArg (R (0:X)+·)
    apply integral_congr_slab ⟨le_rfl,st.le⟩ (Ioc_subset_Icc_self hr)
    filter_upwards [zf] with v hv; rw [hv,zero_add]
  obtain ⟨W,uw,P,E⟩ := trace_work_of_forced_primitive R B Q st c0 sk bs co cB cQ 0 0 u pr
  let En := fun r => inner ℝ (B r (W r)) (W r)
  let G := fun r => 2*inner ℝ ((Q r).adjoint (W r)) (W r)-
      inner ℝ (deriv B r (W r)) (W r)
  have sm : s∈Icc s t := ⟨le_rfl,st.le⟩
  have b0 : B s (W s) = 0 := inj (by simpa using P s sm)
  have es : En s=0 := by simp [En,b0]
  have cA : Continuous (fun r => (Q r).adjoint) := ContinuousLinearMap.adjoint.continuous.comp cQ
  have cG : Continuous G := (continuous_const.mul ((cA.clm_apply W.continuous).inner W.continuous)).sub
    ((((contDiff_one_iff_deriv.mp cB).2).clm_apply W.continuous).inner W.continuous)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=s) (b:=t)).exists_bound_of_continuousOn cA.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=s) (b:=t)).exists_bound_of_continuousOn
    (contDiff_one_iff_deriv.mp cB).2.continuousOn
  let k := (2*K+D)/c
  have k0 : 0≤k := by
    have k₀ := (norm_nonneg ((Q s).adjoint)).trans (hK s sm)
    have d₀ := (norm_nonneg (deriv B s)).trans (hD s sm)
    exact div_nonneg (by positivity) c0.le
  have ker := zero_energy_comparison st.le En G cG (fun r hr =>
    (mul_nonneg c0.le (sq_nonneg _)).trans (co r hr (W r))) (fun r hr => ?_) (k:=k) (fun r hr => ?_)
  · apply Lp.ext
    filter_upwards [uw,zf,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hu hf hr
    have rg := Ioc_subset_Icc_self hr
    have z := co r rg (W r)
    change _ ≤ En r at z
    rw [ker r rg] at z
    have eq0 : ‖W r‖^2=0 := le_antisymm (nonpos_of_mul_nonpos_right z c0) (sq_nonneg _)
    have e : W r=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp eq0)
    exact hu.trans (e.trans hf.symm)
  · have eq := E s sm r hr
    change En r-En s=_ at eq
    rw [es,sub_zero] at eq
    rw [eq]
    apply integral_congr_slab sm hr
    filter_upwards [zf] with v hv; simp only [hv,zero_add,G]
  · have qb := (operator_diagonal_bound ((Q r).adjoint) (W r)).trans
        (mul_le_mul_of_nonneg_right (hK r hr) (sq_nonneg _))
    have db := (operator_diagonal_bound (deriv B r) (W r)).trans
        (mul_le_mul_of_nonneg_right (hD r hr) (sq_nonneg _))
    calc
      G r ≤ (2*K+D)*‖W r‖^2 := by dsimp [G]; linarith only [(abs_le.mp qb).2,(abs_le.mp db).1]
      _ = k*(c*‖W r‖^2) := by dsimp [k]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (co r hr (W r)) k0

/-- Two original integrated weak material solutions with the same incoming data and
force coincide in the physical time-L² space. No norm estimate is imposed on either. -/
theorem unique_of_primitive (R : X →L[ℝ] X) (inj : Function.Injective R)
    (B Q : ℝ → X →L[ℝ] X) {s t c : ℝ} (st : s<t) (c0 : 0<c)
    (sk : ∀ x y, inner ℝ (R x) y = -inner ℝ x (R y))
    (bs : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y=inner ℝ (B r y) x)
    (co : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x)
    (cB : ContDiff ℝ 1 B) (cQ : Continuous Q) (p : X) (f u v : TimeL2 X s t)
    (pu : (fun r => R (B r (u r))) =ᵐ[slab s t] fun r => p+
      ∫ a in s..r, u a+R (f a+(Q a).adjoint (u a)))
    (pv : (fun r => R (B r (v r))) =ᵐ[slab s t] fun r => p+
      ∫ a in s..r, v a+R (f a+(Q a).adjoint (v a))) : u=v := by
  let F (z : TimeL2 X s t) := fun a => z a+R (f a+(Q a).adjoint (z a))
  have cuA : Continuous (fun a => (Q a).adjoint) := ContinuousLinearMap.adjoint.continuous.comp cQ
  have rate (z : TimeL2 X s t) : Integrable (F z) (slab s t) := by
    have iz := (Lp.memLp z).integrable (by norm_num : (1:ENNReal)≤2)
    have if' := (Lp.memLp f).integrable (by norm_num : (1:ENNReal)≤2)
    exact iz.add (R.integrable_comp (if'.add (integrable_slab_eval _ cuA iz)))
  have ii (z : TimeL2 X s t) (r : ℝ) (hr : r∈Icc s t) : IntervalIntegrable (F z) volume s r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
      ((rate z).mono_measure (subslab_measure_le le_rfl hr.2))
  have sub := Lp.coeFn_sub u v
  have eq : (fun a => F u a-F v a) =ᵐ[slab s t] fun a =>
      (u-v) a+R ((Q a).adjoint ((u-v) a)) := by
    filter_upwards [sub] with a ha
    change (u-v) a=u a-v a at ha
    rw [ha,map_sub,map_sub]
    dsimp only [F]; rw [map_add,map_add]; abel
  apply sub_eq_zero.mp
  apply homogeneous_primitive_zero R inj B Q st c0 sk bs co cB cQ (u-v)
  filter_upwards [sub,pu,pv,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r he hu hv hm
  change (u-v) r=u r-v r at he
  have mem := Ioc_subset_Icc_self hm
  rw [he,map_sub,map_sub,hu,hv,add_sub_add_left_eq_sub,map_zero,zero_add]
  change (∫ a in s..r, F u a)-(∫ a in s..r, F v a)=_
  rw [←intervalIntegral.integral_sub (ii u r mem) (ii v r mem)]
  exact integral_congr_slab ⟨le_rfl,st.le⟩ mem eq

/-- The material weak equation in its actual vector-valued one-primitive form;
this contains only displacement/momentum and load, not a time regularity axiom. -/
def IsMaterialPrimitive (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X)
    {s t : ℝ} (y : X) (f u : TimeL2 X s t) : Prop :=
  (fun r => R (B r (u r))) =ᵐ[slab s t] fun r => R y+
    ∫ v in s..r, u v+R (f v+(Q v).adjoint (u v))

/-- A bounded closed-slab evolution on all incoming material data and all
physical L² loads, characterized by the original (not regularized) weak equation. -/
theorem bounded_material_evolution (R : X →L[ℝ] X) (inj : Function.Injective R)
    (B Q : ℝ → X →L[ℝ] X) {s t c : ℝ} (st : s<t) (c0 : 0<c)
    (sk : ∀ x y, inner ℝ (R x) y = -inner ℝ x (R y))
    (bs : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y=inner ℝ (B r y) x)
    (co : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x)
    (cB : ContDiff ℝ 1 B) (cQ : Continuous Q) :
    ∃ S : (X × TimeL2 X s t) →L[ℝ] C(Icc s t,X), ∀ y f,
      let W := IccExtend st.le (S (y,f))
      (∀ u : TimeL2 X s t, IsMaterialPrimitive R B Q y f u ↔ ⇑u=ᵐ[slab s t] W) ∧
      B s (W s)=y ∧
      (∀ q ∈ Icc s t, R (B q (W q))=R y+∫ v in s..q, W v+R (f v+(Q v).adjoint (W v))) ∧
      ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, inner ℝ (B b (W b)) (W b)-inner ℝ (B a (W a)) (W a) =
        ∫ r in a..b, 2*inner ℝ (f r+(Q r).adjoint (W r)) (W r)-inner ℝ (deriv B r (W r)) (W r) := by
  let T := TimeL2 X s t
  let j := continuousSlabToLp (E:=X) st.le
  let r₀ := residual R B Q cB.continuous cQ s t
  let V : T →L[ℝ] (zeroPaths X t → ℝ) := ContinuousLinearMap.pi fun φ => innerSL ℝ (r₀ φ)
  let A : (X×T) →L[ℝ] (zeroPaths X t → ℝ) := ContinuousLinearMap.pi fun φ =>
    (innerSL ℝ (timeLpLinear X s t (pivotValues R t φ))).comp (ContinuousLinearMap.snd ℝ X T) +
      (innerSL ℝ (R (φ.val.1 s))).comp (ContinuousLinearMap.fst ℝ X T)
  have row (u : T) (φ : zeroPaths X t) : V u φ=inner ℝ u (r₀ φ) := by
    change inner ℝ (r₀ φ) u=inner ℝ u (r₀ φ)
    exact real_inner_comm _ _
  have load (d : X×T) (φ : zeroPaths X t) : A d φ=loadFunctional R d.1 d.2 φ := by
    change inner ℝ (timeLpLinear X s t (pivotValues R t φ)) d.2+inner ℝ (R (φ.val.1 s)) d.1 =
      inner ℝ d.2 (timeLpLinear X s t (pivotValues R t φ))+inner ℝ d.1 (R (φ.val.1 s))
    exact congrArg₂ (·+·) (real_inner_comm _ _) (real_inner_comm _ _)
  have primitive (d : X×T) (u : T) (eq : V u=A d) : IsMaterialPrimitive R B Q d.1 d.2 u := by
    apply transpose_to_primitive R B Q st.le sk bs cB.continuous cQ
    intro φ; exact (row u φ).symm.trans ((congrFun eq φ).trans (load d φ))
  have v_inj : Function.Injective V := by
    apply (injective_iff_map_eq_zero V).mpr
    intro x hx
    have e : V x=A (0: X×T) := (map_zero A) ▸ hx
    have z := primitive (0:X×T) x e
    have z₀ : V 0=A (0:X×T) := by rw [map_zero,map_zero]
    exact unique_of_primitive R inj B Q st c0 sk bs co cB cQ (R 0) (0:T) x 0 z (primitive 0 0 z₀)
  let Z := V.comp j
  have zi : Function.Injective Z := v_inj.comp (continuousSlabToLp_injective st)
  have sk0 (x : X) : inner ℝ x (R x)=0 := by linarith only [sk x x,real_inner_comm (R x) x]
  obtain ⟨_,_,weak⟩ := exists_weak_material R B Q c0 st.le sk0 bs cB cQ co
  have ex (d : X×T) : ∃ w : C(Icc s t,X), Z w=A d := by
    obtain ⟨u,_,hu⟩ := weak d.1 d.2
    have eq : V u=A d := funext (fun φ => (row u φ).trans ((hu φ).trans (load d φ).symm))
    obtain ⟨g,ug,_,_⟩ := trace_work_of_forced_primitive R B Q st c0 sk bs co cB cQ d.1 d.2 u (primitive d u eq)
    let w : C(Icc s t,X) := ⟨fun r => g r, g.continuous.comp continuous_subtype_val⟩
    have uw : u=j w := (eq_slabToLp_iff st.le u w).mpr (by
      filter_upwards [ug,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr rm
      rw [IccExtend_of_mem _ _ (Ioc_subset_Icc_self rm)]
      change u r=g r; exact hr)
    exact ⟨w,(congrArg V uw.symm).trans eq⟩
  obtain ⟨S,sol⟩ := boundedLift A Z zi ex
  refine ⟨S,?_⟩
  intro y f
  let w := S (y,f)
  let W := IccExtend st.le w
  let u := j w
  have uw : ⇑u=ᵐ[slab s t] W := continuousSlabToLp_ae st.le w
  have pw := primitive (y,f) u (sol (y,f))
  obtain ⟨g,ug,P,E⟩ := trace_work_of_forced_primitive R B Q st c0 sk bs co cB cQ y f u pw
  have cw : Continuous W := (continuous_IccExtend_iff (h:=st.le)).mpr w.continuous
  have ewc : W=ᵐ[volume.restrict (Icc s t)] g := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]; exact uw.symm.trans ug
  have wg : EqOn W g (Icc s t) := Measure.eqOn_Icc_of_ae_eq volume st.ne ewc cw.continuousOn g.continuous.continuousOn
  have initial := P s (show s∈Icc s t from ⟨le_rfl,st.le⟩)
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    constructor
    · intro hv
      rw [unique_of_primitive R inj B Q st c0 sk bs co cB cQ (R y) f v u hv pw]
      exact uw
    · intro hw; rw [show v=u from Lp.ext (hw.trans uw.symm)]; exact pw
  · change B s (W s)=_
    rw [wg ⟨le_rfl,st.le⟩]; apply inj; simpa using initial
  · intro q hq
    change R (B q (W q))=_
    rw [wg hq,P q hq]
    apply congrArg (R y+·)
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [show IccExtend st.le (S (y,f)) v=g v from wg ((uIcc_subset_Icc ⟨le_rfl,st.le⟩ hq) hv)]
  · intro a ha b hb
    change inner ℝ (B b (W b)) (W b)-inner ℝ (B a (W a)) (W a)=_
    rw [wg ha,wg hb,E a ha b hb]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [show IccExtend st.le (S (y,f)) v=g v from wg ((uIcc_subset_Icc ha hb) hv)]

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
