module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongScalar
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Weakly continuous closed-slab representatives of the actual wave phase

The Hilbert-ball argument works for a norm-continuous family of injective
maps. It applies both to the displacement embedding and to the original varying
dual momentum map. In particular, the velocity is recovered without assuming
that the inertial operator preserves the energy domain or has a differentiable
family of inverses. Weak continuity here is not strong energy continuity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Function Metric
open scoped Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A closed weak scalar cut of a Hilbert ball still has closed image in the norm
topology under any bounded operator. No separability or closed-range premise. -/
theorem image_hilbert_slicedBall_closed (J : E →L[ℝ] H) (R : ℝ) (z : E)
    (K : Set ℝ) (hK : IsClosed K) :
    IsClosed (J '' {x | x ∈ closedBall (0:E) R ∧ inner ℝ x z ∈ K}) := by
  let Q (l : WeakDual ℝ E) : H → ℝ := fun h => l (J.adjoint h)
  have cq : Continuous Q := continuous_pi fun h => WeakDual.eval_continuous (J.adjoint h)
  let A : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' closedBall (0:StrongDual ℝ E) R
  have ca : IsCompact A := WeakDual.isCompact_closedBall _ _
  let D : Set (WeakDual ℝ E) := {l | l z ∈ K}
  have cd : IsClosed D := hK.preimage (WeakDual.eval_continuous z)
  let F (y : H) : H → ℝ := fun h => inner ℝ y h
  have cf : Continuous F := continuous_pi fun h => continuous_id.inner continuous_const
  have equal : J '' {x | x ∈ closedBall (0:E) R ∧ inner ℝ x z ∈ K} = F ⁻¹' (Q '' (A ∩ D)) := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hz⟩,rfl⟩
      refine ⟨StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ E) x),⟨?_,?_⟩,?_⟩
      · change (InnerProductSpace.toDual ℝ E) x ∈ closedBall (0:StrongDual ℝ E) R
        simpa [Metric.mem_closedBall,dist_zero_right] using hx
      · exact hz
      · funext h
        change inner ℝ x (J.adjoint h) = inner ℝ (J x) h
        exact J.adjoint_inner_right _ _
    · rintro ⟨l,⟨hl,hz⟩,ef⟩
      let x := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual l)
      have xr (v : E) : inner ℝ x v = l v := InnerProductSpace.toDual_symm_apply
      refine ⟨x,⟨?_,?_⟩,?_⟩
      · change WeakDual.toStrongDual l ∈ closedBall (0:StrongDual ℝ E) R at hl
        simpa [x,Metric.mem_closedBall,dist_zero_right] using hl
      · rw [xr]; exact hz
      · apply ext_inner_right ℝ
        intro h
        have eq := congrFun ef h
        change l (J.adjoint h) = inner ℝ y h at eq
        rw [←J.adjoint_inner_right]
        exact (xr _).trans eq
  rw [equal]
  exact ((ca.inter_right cd).image cq).isClosed.preimage cf

/-- Closedness of a bounded weak slice is stable under operator norm change in
the embedding. In particular the time-dependent inertial operator needs no smoothly
varying inverse. -/
theorem varying_slice_preimage_closed {T : Type*} [PseudoMetricSpace T]
    (L : T → E →L[ℝ] H) (F : T → H) (hL : Continuous L) (hF : Continuous F)
    (R : ℝ) (z : E) (K : Set ℝ) (hK : IsClosed K) :
    IsClosed {t | F t ∈ L t '' {x | x ∈ closedBall (0:E) R ∧ inner ℝ x z ∈ K}} := by
  apply isSeqClosed_iff_isClosed.mp
  intro q t hq hqt
  choose x xb xf using hq
  have eb (n : ℕ) : ‖x n‖ ≤ R := by
    simpa [Metric.mem_closedBall,dist_zero_right] using (xb n).1
  have bnd (n : ℕ) : ‖L t (x n) - F (q n)‖ ≤ ‖L t - L (q n)‖ * max R 0 := by
    rw [← xf n]
    exact ((L t - L (q n)).le_opNorm (x n)).trans
      (mul_le_mul_of_nonneg_left ((eb n).trans (le_max_left _ _)) (norm_nonneg _))
  have dl : Tendsto (fun n => ‖L t - L (q n)‖ * max R 0) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => L t) atTop (𝓝 (L t)) := tendsto_const_nhds
    simpa using (hconst.sub ((hL.tendsto t).comp hqt)).norm.mul_const (max R 0)
  have zero : Tendsto (fun n => L t (x n) - F (q n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) bnd dl)
  have lim : Tendsto (fun n => L t (x n)) atTop (𝓝 (F t)) := by
    simpa using zero.add ((hF.tendsto t).comp hqt)
  exact (image_hilbert_slicedBall_closed (L t) R z K hK).mem_of_tendsto lim
    (.of_forall fun n => ⟨x n,xb n,rfl⟩)

/-- An essentially bounded strong-measurable trajectory with a continuous pivot
trace has a canonical weak trajectory, for a possibly varying injective embedding. -/
theorem hilbert_weak_lift_of_dense_preimage {T : Type*} [PseudoMetricSpace T]
    (L : T → E →L[ℝ] H) (hL : Continuous L) (hJ : ∀ t, Injective (L t))
    (F : T → H) (hF : Continuous F) (R : ℝ)
    (hd : Dense {t | F t ∈ L t '' closedBall (0:E) R}) :
    ∃ U : T → E, (∀ r, L r (U r) = F r) ∧ (∀ r, U r ∈ closedBall 0 R) ∧
      ∀ z, Continuous (fun r => inner ℝ (U r) z) := by
  have cb : IsClosed {t | F t ∈ L t '' closedBall (0:E) R} := by
    simpa using varying_slice_preimage_closed L F hL hF R (0:E) Set.univ isClosed_univ
  have allmem (r : T) : ∃ x ∈ closedBall (0:E) R, L r x = F r := by
    have h := hd r
    rw [cb.closure_eq] at h
    exact h
  choose U inBall hmatch using allmem
  refine ⟨U,hmatch,inBall,fun z => continuous_iff_isClosed.mpr ?_⟩
  intro K hK
  have eq : (fun r => inner ℝ (U r) z) ⁻¹' K =
      {r | F r ∈ L r '' {x | x ∈ closedBall (0:E) R ∧ inner ℝ x z ∈ K}} := by
    ext r
    constructor
    · intro h
      exact ⟨U r,⟨inBall r,h⟩,hmatch r⟩
    · rintro ⟨x,⟨_,hx⟩,hm⟩
      have ex : x = U r := hJ r (hm.trans (hmatch r).symm)
      change inner ℝ (U r) z ∈ K
      simpa only [ex] using hx
  rw [eq]
  exact varying_slice_preimage_closed L F hL hF R z K hK

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
/-- Full support of restricted one-dimensional Lebesgue measure, including both
endpoints after clamping to the actual closed-slab subtype. -/
theorem dense_of_slab_full {s t : ℝ} (hst : s<t) (S : Set (Icc s t))
    (hS : ∀ᵐ r ∂slab s t, projIcc s t hst.le r ∈ S) : Dense S := by
  have nz : slab s t ≠ 0 := by
    intro he
    have e := congrArg (fun m : Measure ℝ => m univ) he
    have p : 0 < t-s := sub_pos.mpr hst
    simp [slab,Real.volume_Ioc,ENNReal.ofReal_ne_zero_iff.mpr p] at e
  let : NeZero (slab s t) := ⟨nz⟩
  obtain ⟨r,hr⟩ := hS.exists
  have hne : S.Nonempty := ⟨_,hr⟩
  let g (r : ℝ) := infDist (projIcc s t hst.le r) S
  have hg : Continuous g := (continuous_infDist_pt S).comp continuous_projIcc
  have eq : g =ᵐ[slab s t] fun _ => 0 := hS.mono fun r h =>
    (mem_closure_iff_infDist_zero hne).mp (subset_closure h)
  change g =ᵐ[(volume : Measure ℝ).restrict (Ioc s t)] fun _ => 0 at eq
  rw [restrict_Ioc_eq_restrict_Icc] at eq
  have allEq := (volume : Measure ℝ).eqOn_Icc_of_ae_eq hst.ne eq hg.continuousOn continuousOn_const
  intro q
  apply (mem_closure_iff_infDist_zero hne).mpr
  simpa [g] using allEq q.property
end TruthMines.Core.Analysis.HyperbolicPDE.Variational

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem slab_weak_representative {s t : ℝ} (hst : s<t)
    (L : Icc s t → E →L[ℝ] H) (hL : Continuous L) (hi : ∀ r, Injective (L r))
    (X : Icc s t → H) (hX : Continuous X) (v : ℝ → E) (R : ℝ)
    (b : ∀ᵐ r ∂slab s t, ‖v r‖ ≤ R)
    (he : ∀ᵐ r ∂slab s t, L (projIcc s t hst.le r) (v r) = X (projIcc s t hst.le r)) :
    ∃ U : Icc s t → E, (∀ r, ‖U r‖ ≤ R) ∧ (∀ r, L r (U r) = X r) ∧
      (∀ z, Continuous (fun r => inner ℝ (U r) z)) ∧ v =ᵐ[slab s t] IccExtend hst.le U := by
  have dense : Dense {r | X r ∈ L r '' closedBall (0:E) R} := by
    apply dense_of_slab_full hst
    filter_upwards [b,he] with r hr er
    exact ⟨v r, by simpa [Metric.mem_closedBall,dist_zero_right] using hr,er⟩
  obtain ⟨U,matchU,hb,hw⟩ := hilbert_weak_lift_of_dense_preimage L hL hi X hX R dense
  refine ⟨U,fun r => ?_,matchU,hw,?_⟩
  · simpa [Metric.mem_closedBall,dist_zero_right] using hb r
  · filter_upwards [he] with r er
    exact hi _ (er.trans (matchU _).symm)
end TruthMines.Core.Analysis.HyperbolicPDE.Variational

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- These are true bounded weak representatives on the closed slab, with the exact
integral equations at all times. No assertion of strong phase continuity is made
in this structure. -/
structure WeakWavePhase {J : V →L[ℝ] H} {s t : ℝ} (hst : s<t)
    (G : PrincipalForms J s t) (u₀ : V) (w₀ : H) (f : TimeL2 H s t)
    (u : TimeL2 V s t) (w : TimeL2 H s t) where
  U : Icc s t → V
  W : Icc s t → H
  boundedU : ∃ R : ℝ, ∀ r, ‖U r‖ ≤ R
  boundedW : ∃ R : ℝ, ∀ r, ‖W r‖ ≤ R
  weakU : ∀ z, Continuous (fun r => inner ℝ (U r) z)
  weakW : ∀ z, Continuous (fun r => inner ℝ (W r) z)
  aeU : (u : ℝ → V) =ᵐ[slab s t] IccExtend hst.le U
  aeW : (w : ℝ → H) =ᵐ[slab s t] IccExtend hst.le W
  pivot : ∀ r, J (U r) = J u₀ + ∫ y in s..(r:ℝ), w y
  momentum : ∀ r : Icc s t, momentumAt J (G.mass r) (W r) = momentumAt J (G.mass s) w₀ +
    ∫ y in s..(r:ℝ), momentumRateAt J (G.stiffness y) (u y) (f y)
  initialU : U ⟨s,le_rfl,hst.le⟩ = u₀
  initialW : W ⟨s,le_rfl,hst.le⟩ = w₀

theorem wave_primitive_continuous_on_slab {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] {s t : ℝ} (g : ℝ → A) (ig : IntervalIntegrable g volume s t) (a : A) :
    Continuous (fun r : Icc s t => a + ∫ y in s..(r:ℝ), g y) := by
  apply continuous_const.add
  exact continuousOn_iff_continuous_domRestrict.mp
    ((intervalIntegral.continuousOn_primitive_interval' ig left_mem_uIcc).mono Icc_subset_uIcc)

theorem weakWavePhase_of_energySolution_bounds {J : V →L[ℝ] H}
    (inj : Injective J) (dense : DenseRange J) {s t : ℝ} (hst : s<t)
    {G : PrincipalForms J s t} {u₀ : V} {w₀ : H} {f w : TimeL2 H s t} {u : TimeL2 V s t}
    (hs : IsEnergySolution G u₀ w₀ f u w) (R P : ℝ)
    (bu : ∀ᵐ r ∂slab s t, ‖u r‖ ≤ R) (bw : ∀ᵐ r ∂slab s t, ‖w r‖ ≤ P) :
    Nonempty (WeakWavePhase hst G u₀ w₀ f u w) := by
  let X (r : Icc s t) := J u₀ + ∫ y in s..(r:ℝ), w y
  let D (r : ℝ) := momentumRateAt J (G.stiffness r) (u r) (f r)
  let Y (r : Icc s t) := momentumAt J (G.mass s) w₀ + ∫ y in s..(r:ℝ), D y
  let RH := (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L (r : Icc s t) := J.adjoint.comp (RH.comp (G.mass r))
  have cw : IntervalIntegrable (w : ℝ → H) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).2 ((Lp.memLp w).integrable (by norm_num))
  have dm : MemLp D 2 (slab s t) :=
    (J.adjoint.comp_memLp f).sub ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (slab_eval_memLp G.stiffness G.stiffness_c1.continuous (Lp.memLp u)))
  have cd : IntervalIntegrable D volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).2 (dm.integrable (by norm_num))
  have CL : Continuous L := continuous_const.clm_comp
    (continuous_const.clm_comp (G.mass_c1.continuous.comp continuous_subtype_val))
  have iL (r : Icc s t) : Injective (L r) := by
    intro p q h
    change momentumAt J (G.mass r) p = momentumAt J (G.mass r) q at h
    have eq : ((G.mass r p : StrongDual ℝ H) : H → ℝ) = (G.mass r q : StrongDual ℝ H) := by
      apply dense.equalizer (G.mass r p).continuous (G.mass r q).continuous
      funext v
      change G.mass r p (J v) = G.mass r q (J v)
      rw [←momentumAt_pair,←momentumAt_pair,h]
    have mz : G.mass r (p-q) (p-q) = 0 := by
      rw [show G.mass r (p-q) = G.mass r p - G.mass r q from map_sub _ _ _]
      exact sub_eq_zero.mpr (congrFun eq (p-q))
    obtain ⟨c,hc,co⟩ := G.mass_coercive
    by_contra bad
    have hp := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr bad)))
    have hs' := co r r.property (p-q)
    rw [mz] at hs'
    exact (not_lt_of_ge hs') hp
  obtain ⟨U,bU,mU,hU,eU⟩ := slab_weak_representative hst (fun _ => J) continuous_const
    (fun _ => inj) X (wave_primitive_continuous_on_slab _ cw _) (u : ℝ → V) R bu (by
      filter_upwards [pivot_primitive_from_solution hst.le hs,
        ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with r hr hm
      simpa only [projIcc_of_mem (h:=hst.le) (Ioc_subset_Icc_self hm),X] using hr)
  obtain ⟨W,bW,mW,hW,eW⟩ := slab_weak_representative hst L CL iL Y (wave_primitive_continuous_on_slab _ cd _) (w : ℝ → H)
    P bw (by
      filter_upwards [momentum_primitive_from_solution hst.le hs,
        ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with r hr hm
      rw [projIcc_of_mem (h:=hst.le) (Ioc_subset_Icc_self hm)]
      change momentumAt J (G.mass r) (w r) = momentumAt J (G.mass s) w₀ +
        ∫ y in s..r, momentumRateAt J (G.stiffness y) (u y) (f y)
      exact hr)
  refine ⟨⟨U,W,⟨R,bU⟩,⟨P,bW⟩,hU,hW,eU,eW,mU,mW,?_,?_⟩⟩
  · apply inj
    simpa [X] using mU ⟨s,le_rfl,hst.le⟩
  · apply iL ⟨s,le_rfl,hst.le⟩
    simpa [Y,L,RH,momentumAt] using mW ⟨s,le_rfl,hst.le⟩
theorem weakWavePhase_of_energySolution {J : V →L[ℝ] H} (inj : Injective J) (dense : DenseRange J)
    {s t : ℝ} (hst : s<t) {G : PrincipalForms J s t} {u₀ : V} {w₀ : H}
    {f w : TimeL2 H s t} {u : TimeL2 V s t} (hs : IsEnergySolution G u₀ w₀ f u w) :
    Nonempty (WeakWavePhase hst G u₀ w₀ f u w) := by
  obtain ⟨R,P,h⟩ := energySolution_phase_bounds hst hs
  exact weakWavePhase_of_energySolution_bounds inj dense hst hs R P
    (h.mono fun _ hr => hr.1) (h.mono fun _ hr => hr.2)
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
