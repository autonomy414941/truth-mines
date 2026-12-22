module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWaveDifferenceEnergy
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Closed-slab representative for the nonautonomous material wave equation

Strong limits of the actual physical Bochner means on forward and backward slabs
are identified with the original L² state. Their positive-length overlap fixes
the value even at exceptional times without presupposing energy continuity.
-/
set_option autoImplicit false
@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
/-- A single positive window sequence and its negatives work uniformly up to
opposite edges of any nondegenerate slab. -/
theorem exists_signed_windows {L : ℝ} (hL : 0 < L) :
    ∃ j : ℕ → ℝ, (∀ n, 0<j n ∧ j n≤L) ∧
      Tendsto j atTop (𝓝[≠] 0) ∧ Tendsto (fun n => -j n) atTop (𝓝[≠] 0) := by
  let j (n : ℕ) := L*(1/((n:ℝ)+1))
  have jp (n : ℕ) : 0<j n := by dsimp [j]; positivity
  have jb (n : ℕ) : j n≤L := by
    have w : (1:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
    simpa [j] using mul_le_mul_of_nonneg_left w hL.le
  have jt : Tendsto j atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=L)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  exact ⟨j,fun n => ⟨jp n,jb n⟩,tendsto_nhdsWithin_iff.mpr ⟨jt,.of_forall fun n => (jp n).ne'⟩,
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using jt.neg,.of_forall fun n => neg_ne_zero.mpr (jp n).ne'⟩⟩

/-- The compact slab path corresponding to an actual (one-sided) Bochner mean. -/
def meanPath (z : GlobalL2 X) (h a b : ℝ) : C(Icc a b,X) :=
  ⟨fun r => meanField z h r, (continuous_const.smul (integralPath_continuous z h)).comp continuous_subtype_val⟩

/-- The two-window inequality upgrades L² convergence to a continuous closed-interval
representative. A subsequence only identifies this limit a.e.; it is not used to
choose an energy anchor or to pass to endpoint values. -/
theorem uniform_limit_on (z : GlobalL2 X) (h : ℕ → ℝ) (ht : Tendsto h atTop (𝓝[≠] 0))
    (f : ℕ → GlobalL2 X) (f₀ : GlobalL2 X) (ft : Tendsto f atTop (𝓝 f₀))
    {a b c C K : ℝ} (c0 : 0<c)
    (est : ∀ n m, ∀ r ∈ Icc a b, c * ‖meanField z (h n) r-meanField z (h m) r‖^2 ≤
      C*‖meanL2 z (h n)-meanL2 z (h m)‖^2+
      (2*(‖f n-f m‖*‖meanL2 z (h n)-meanL2 z (h m)‖)+K*‖meanL2 z (h n)-meanL2 z (h m)‖^2)) :
    ∃ U : C(Icc a b,X), Tendsto (fun n => meanPath z (h n) a b) atTop (𝓝 U) ∧
      ∀ᵐ r : ℝ, ∀ hr : r ∈ Icc a b, z r = U ⟨r,hr⟩ := by
  let S := fun n => meanPath z (h n) a b
  let y := fun n => meanL2 z (h n)
  have yt : Tendsto y atTop (𝓝 z) := (meanL2_tendsto z).comp ht
  have t₁ : Tendsto (Prod.fst : ℕ×ℕ → ℕ) atTop atTop := by
    rw [←prod_atTop_atTop_eq]; exact tendsto_fst
  have t₂ : Tendsto (Prod.snd : ℕ×ℕ → ℕ) atTop atTop := by
    rw [←prod_atTop_atTop_eq]; exact tendsto_snd
  let d (p : ℕ×ℕ) := ‖y p.1-y p.2‖
  let q (p : ℕ×ℕ) := ‖f p.1-f p.2‖
  let V (p : ℕ×ℕ) := C*d p^2 + (2*(q p*d p)+K*d p^2)
  have dt : Tendsto d atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,norm_zero] using ((yt.comp t₁).sub (yt.comp t₂)).norm
  have qt : Tendsto q atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,norm_zero] using ((ft.comp t₁).sub (ft.comp t₂)).norm
  have vt : Tendsto V atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_add,Function.comp_def] using
      ((tendsto_const_nhds (x:=C)).mul (dt.pow 2)).add
        (((tendsto_const_nhds (x:=(2:ℝ))).mul (qt.mul dt)).add ((tendsto_const_nhds (x:=K)).mul (dt.pow 2)))
  have ct : CauchySeq S := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    apply squeeze_zero (fun p => dist_nonneg) (fun p => (show dist (S p.1) (S p.2) ≤ Real.sqrt (V p/c) by
      rw [dist_eq_norm,ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
      intro r
      let N := ‖meanField z (h p.1) r-meanField z (h p.2) r‖
      have hs : N^2 ≤ V p / c := (le_div_iff₀ c0).mpr (by
        simpa only [mul_comm (a:=c)] using est p.1 p.2 r r.property)
      change N ≤ Real.sqrt (V p/c)
      calc
        N = Real.sqrt (N^2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt hs)) ?_
    simpa only [Function.comp_def,zero_div,Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0/(c:ℝ))).comp (vt.div_const c)
  obtain ⟨U,ut⟩ := cauchySeq_tendsto_of_complete ct
  refine ⟨U,ut,?_⟩
  obtain ⟨p,mono,pw⟩ := (tendstoInMeasure_of_tendsto_Lp yt).exists_seq_tendsto_ae
  have coeff : ∀ᵐ r : ℝ, ∀ n : ℕ, y n r = meanField z (h n) r :=
    ae_all_iff.mpr (fun n => meanL2_ae z (h n))
  filter_upwards [pw,coeff] with r rp ce hr
  let x : Icc a b := ⟨r,hr⟩
  have v₁ : Tendsto (fun n => S (p n) x) atTop (𝓝 (z r)) :=
    rp.congr' (.of_forall fun n => ce (p n))
  have v₂ : Tendsto (fun n => S (p n) x) atTop (𝓝 (U x)) :=
    ((continuous_eval_const x).tendsto U).comp (ut.comp mono.tendsto_atTop)
  exact tendsto_nhds_unique v₁ v₂

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- A positive-width overlap identifies *all* time values. Merely touching at one
time would not identify that time from equality of Lebesgue classes. -/
private theorem glue_paths (z : GlobalL2 X) {s l r t : ℝ}
    (sl : s ≤ l) (lr : l < r) (rt : r ≤ t)
    (U : C(Icc s r,X)) (V : C(Icc l t,X))
    (eu : ∀ᵐ q : ℝ, ∀ hq : q ∈ Icc s r, z q = U ⟨q,hq⟩)
    (ev : ∀ᵐ q : ℝ, ∀ hq : q ∈ Icc l t, z q = V ⟨q,hq⟩) :
    ∃ W : C(ℝ,X), (∀ q ∈ Icc s r, W q = IccExtend (sl.trans lr.le) U q) ∧
       (∀ q ∈ Icc l t, W q = IccExtend (lr.le.trans rt) V q) ∧
       (∀ᵐ q : ℝ, q ∈ Icc s t → z q = W q) := by
  let P := IccExtend (sl.trans lr.le) U
  let Q := IccExtend (lr.le.trans rt) V
  have cp : Continuous P := (continuous_IccExtend_iff (h:=sl.trans lr.le)).mpr U.continuous
  have cq : Continuous Q := (continuous_IccExtend_iff (h:=lr.le.trans rt)).mpr V.continuous
  have pu : ∀ᵐ q : ℝ, q ∈ Icc s r → z q = P q := eu.mono fun q hq qr => by
    simpa only [P,IccExtend_of_mem _ _ qr] using hq qr
  have qv : ∀ᵐ q : ℝ, q ∈ Icc l t → z q = Q q := ev.mono fun q hq qt => by
    simpa only [Q,IccExtend_of_mem _ _ qt] using hq qt
  have same : EqOn P Q (Icc l r) := by
    apply Measure.eqOn_Icc_of_ae_eq volume lr.ne _ cp.continuousOn cq.continuousOn
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [pu,qv] with q qu qv₁ hq
    exact (qu ⟨sl.trans hq.1,hq.2⟩).symm.trans (qv₁ ⟨hq.1,hq.2.trans rt⟩)
  let G := fun q => if q ≤ l then P q else Q q
  have cg : Continuous G := cp.if_le cq continuous_id continuous_const fun q he => by
    have hh : q=l := he
    exact same ⟨hh.ge,hh.le.trans lr.le⟩
  refine ⟨⟨G,cg⟩,?_,?_,?_⟩
  · intro q hq
    change G q = P q
    by_cases ql : q ≤ l
    · simp [G,ql]
    · rw [show G q = Q q by simp [G,ql]]
      exact (same ⟨(not_le.mp ql).le,hq.2⟩).symm
  · intro q hq
    change G q = Q q
    by_cases ql : q ≤ l
    · rw [show G q=P q by simp [G,ql]]
      exact same ⟨hq.1,ql.trans lr.le⟩
    · simp [G,ql]
  · filter_upwards [pu,qv] with q hu hv qm
    change z q = G q
    by_cases ql : q ≤ l
    · simpa [G,ql] using hu ⟨qm.1,ql.trans lr.le⟩
    · simpa [G,ql] using hv ⟨(not_le.mp ql).le,qm.2⟩

/-- Any weak material state for a coercive symmetric, time-Lipschitz medium with
an a.e. operator derivative is strongly continuous up to *both* ends of the
physical slab. The skew rotation need not have a bounded inverse. -/
theorem strong_representative (R : X →L[ℝ] X) (B D : ℝ → X →L[ℝ] X)
    {s t c : ℝ} (st : s<t) (c0 : 0<c) (p₀ : X) (z f : GlobalL2 X)
    (eq : (fun r => R (B r (z r))) =ᵐ[slab s t] fun r =>
      p₀ + ∫ v in s..r, z v + R (f v))
    (sk : ∀ x : X, inner ℝ x (R x) = 0) (K : ℝ≥0) (lip : LipschitzWith K B)
    (mD : AEStronglyMeasurable D) (db : ∀ᵐ r : ℝ, HasDerivAt B (D r) r)
    (bs : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (co : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x) :
    ∃ W : C(ℝ,X), (⇑z =ᵐ[slab s t] ⇑W) ∧
      ∀ q ∈ Icc s t, R (B q (W q)) = p₀ + ∫ v in s..q, W v + R (f v) := by
  obtain ⟨e,et,de⟩ := material_steklov_derivative B D K lip mD db z
  have bd : ∀ᵐ r : ℝ, ‖D r‖ ≤ (K:ℝ) := db.mono fun r hr => by
    rw [←hr.deriv]; exact norm_deriv_le_of_lipschitz lip
  obtain ⟨M,hm⟩ : ∃ M : ℝ, ∀ r ∈ Icc s t, ‖B r‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn lip.continuous.continuousOn
  have M0 := (norm_nonneg (B s)).trans (hm s ⟨le_rfl,st.le⟩)
  let L := (t-s)/3
  have L0 : 0<L := by dsimp [L]; linarith only [st]
  let l := s+L
  let r := t-L
  have lr : l<r := by dsimp [l,r,L]; linarith only [st]
  have sl : s≤l := by dsimp [l]; linarith only [L0]
  have rt : r≤t := by dsimp [r]; linarith only [L0]
  obtain ⟨h,hb,hp,hn⟩ := exists_signed_windows L0
  have hpos (n : ℕ) := (hb n).1
  have hle (n : ℕ) := (hb n).2
  have localLimit {a b : ℝ} (ab : a<b) (eab : Icc a b ⊆ Icc s t)
      (j : ℕ → ℝ) (jt : Tendsto j atTop (𝓝[≠] 0))
      (jw : ∀ n, ∀ x ∈ Icc a b, x+j n ∈ Icc s t) :
      ∃ U : C(Icc a b,X), ∀ᵐ q : ℝ, ∀ hq : q ∈ Icc a b, z q = U ⟨q,hq⟩ := by
    let F := fun n => meanL2 f (j n)+e (j n)
    have ft : Tendsto F atTop (𝓝 f) := by
      simpa only [F,Function.comp_def,add_zero] using ((meanL2_tendsto f).comp jt).add (et.comp jt)
    obtain ⟨U,_,eu⟩ := uniform_limit_on z j jt F f ft c0 (C:=M/(b-a)) (K:=(K:ℝ)) (fun n m =>
      uniform_difference R B D p₀ z f eq sk K lip db bd e de ab M0 (fun x hx => bs x (eab hx))
        (fun x hx => co x (eab hx)) (fun x hx => hm x (eab hx)) (j n) (j m)
        (fun x hx => ⟨eab hx,jw n x hx,jw m x hx⟩))
    exact ⟨U,eu⟩
  obtain ⟨U,eu⟩ := localLimit (sl.trans_lt lr) (Icc_subset_Icc le_rfl rt) h hp (by
    intro n x hx
    exact ⟨by linarith only [hx.1,hpos n],by dsimp [r] at hx; linarith only [hx.2,hle n]⟩)
  obtain ⟨V,ev⟩ := localLimit (lr.trans_le rt) (Icc_subset_Icc sl le_rfl) (fun n => -h n) hn (by
    intro n x hx
    exact ⟨by dsimp [l] at hx; linarith only [hx.1,hle n],by linarith only [hx.2,hpos n]⟩)
  obtain ⟨W,_,_,ew⟩ := glue_paths z sl lr rt U V eu ev
  have wz : ⇑z =ᵐ[slab s t] ⇑W := (ae_restrict_iff' measurableSet_Ioc).mpr
    (ew.mono (fun q hq h => hq (Ioc_subset_Icc_self h)))
  refine ⟨W,wz,?_⟩
  let A := fun q => R (B q (W q))
  let F := fun q => p₀ + ∫ v in s..q, W v + R (f v)
  have cA : Continuous A := R.continuous.comp (lip.continuous.clm_apply W.continuous)
  have lf : LocallyIntegrable (f : ℝ → X) volume := (Lp.memLp f).locallyIntegrable (by norm_num)
  have rf : LocallyIntegrable (fun v => R (f v)) volume := by
    intro q; obtain ⟨u,hu,iu⟩ := lf q
    exact ⟨u,hu,R.integrable_comp iu⟩
  have iloc : LocallyIntegrable (fun v => W v + R (f v)) volume :=
    W.continuous.locallyIntegrable.add rf
  have cf : Continuous F := continuous_const.add (intervalIntegral.continuous_primitive (fun a b =>
    intervalIntegrable_iff.mpr ((iloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) s)
  have weak : A =ᵐ[slab s t] F := by
    filter_upwards [eq,wz,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with q hq hW qm
    change R (B q (W q)) = _
    rw [←hW,hq]
    apply congrArg (p₀+·)
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp wz] with v hv mr
    have mem : v ∈ Ioc s t := by
      rw [uIoc_of_le qm.1.le] at mr
      exact ⟨mr.1,mr.2.trans qm.2⟩
    rw [hv mem]
  have wcc : A =ᵐ[volume.restrict (Icc s t)] F := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]; exact weak
  exact fun q hq => Measure.eqOn_Icc_of_ae_eq volume st.ne wcc cA.continuousOn cf.continuousOn hq

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
