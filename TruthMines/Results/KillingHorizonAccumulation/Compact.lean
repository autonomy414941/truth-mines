module

public import TruthMines.Results.KillingHorizonAccumulation.Evolution
public import TruthMines.Results.StationaryNullConfinement.Reset
public import TruthMines.Results.StationaryNullConfinement.CompactPhase

/-! Projection along the generator and time translation preserve the slope
on the singular set, including at missing points of the original union. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
open TruthMines.Results.StationaryNullConfinement
namespace TruthMines.Results.KillingHorizonAccumulation

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (nt : ∀ x, T x ≠ 0)
  (dim : Module.finrank ℝ E = 4)
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)
  (sat : Saturated G.toPseudoRiemannianMetric D hs T S)

variable {z : TangentBundle 𝓘(ℝ,E) M} (inv : ∀ r, MapsTo (Φ r) S S)

include split in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem push_pair (r : ℝ) (q : M) (v : TangentSpace I₀ q) :
    G.form (Φ r q) (T (Φ r q)) (mfderiv I₀ I₀ (Φ r) q v) = G.form q (T q) v := by
  rw [← split.push r q]
  exact (split.2.2.1 r).2.2 q (mem_univ _) _ _

include split met ht hT hk nt sat inv in
private theorem shift_bad (r : ℝ) : MapsTo (Φ r) (bad E S) (bad E S) := by
  intro q hq
  obtain ⟨w,_,tw⟩ := dual_timelike G (nt q) (null_limit hT sat hq.1)
  let u := TotalSpace.mk' E q w
  let γ := maximalGeodesic D hs u
  have d0 := geodesicTimeDomain_zero D hs u
  have h0 := maximalGeodesic_initial D hs u
  have sm := (maximalGeodesic_spec D hs u).1.1.contMDiffAt
    ((geodesicTimeDomain_open D hs u).mem_nhds d0)
  have st : ContMDiffAt I₀ I₀ ∞ (Φ r) (γ 0) :=
    (split.2.2.1 r).1.contMDiffAt (univ_mem (α := M))
  let f := (Φ r) ∘ γ
  have nz : G.form (f 0) (T (f 0)) (curveVelocity (I := I₀) f 0) ≠ 0 := by
    have rate : curveVelocity (I := I₀) f 0 =
        mfderiv I₀ I₀ (Φ r) (γ 0) (curveVelocity (I := I₀) γ 0) :=
      mfderiv_comp_apply (g := Φ r) (f := γ) 0 (st.mdifferentiableAt (by simp))
        (sm.mdifferentiableAt (by simp)) (1 : ℝ)
    rw [rate,show f 0 = Φ r (γ 0) from rfl,push_pair split]
    let m := fun a : TM => G.form a.1 (T a.1) a.2
    change m (tangentLift (E := E) γ 0) ≠ 0
    rw [h0]
    exact tw.trans_ne one_ne_zero
  have h : f 0 ∈ bad E S := bad_of_hits sat (st.comp (f := γ) 0 sm) nz
    ((transverse_hits met ht hT hk sat hq w tw).mono fun _ a => inv r a)
  have start : γ 0 = q := congrArg (fun a : TM => a.1) h0
  rwa [show f 0 = Φ r q by unfold f; rw [Function.comp_apply,start]] at h

/-- Normalized phases over the time-zero cut of the accumulating set. -/
def sectionData (g : PseudoRiemannianMetric I₀ M) (T : Field) (τ : M → ℝ) (S : Set M) : Set TM :=
  {a | Phase g T S a ∧ τ a.1 = 0 ∧ clock τ a = 0}

include split met ht hT hk nt sat inv in
private theorem reset (hz : Phase g₀ T S z) :
    ∃ y ∈ sectionData g₀ T τ S, pivot D T τ y = pivot D T τ z := by
  let r := -τ z.1
  let L := mfderiv I₀ I₀ (Φ r) z.1
  let v := z.2 - clock τ z • T z.1
  let y := TotalSpace.mk' E (Φ r z.1) (L v)
  have null := null_limit hT sat hz.1.1
  have tv : G.form z.1 (T z.1) v = 0 := by
    unfold v
    rw [map_sub,map_smul,null,hz.2.1,smul_zero,sub_zero]
  have vv : G.form z.1 v v = 1 := by
    unfold v
    simp only [map_sub,sub_apply,map_smul,smul_apply,null,hz.2.1,
      G.symmetric z.1 z.2 (T z.1),hz.2.2,smul_zero,sub_zero]
  refine ⟨y,⟨⟨shift_bad split met ht hT hk nt sat inv r hz.1,
    (push_pair split r z.1 v).trans tv,?_⟩,?_,?_⟩,?_⟩
  · have iso : G.form (Φ r z.1) (L v) (L v) = G.form z.1 v v :=
      (split.2.2.1 r).2.2 _ (mem_univ _) _ _
    exact iso.trans vv
  · exact (split.2.2.2.1 r _).trans (add_neg_cancel _)
  · change mvfderiv I₀ τ (Φ r z.1) (mfderiv I₀ I₀ (Φ r) z.1 v) = 0
    rw [shift_clock split]
    unfold v
    rw [map_sub,map_smul,clock_unit split,smul_eq_mul,mul_one]
    exact sub_self _
  · change mvfderiv I₀ τ (Φ r z.1) (D T (Φ r z.1) (mfderiv I₀ I₀ (Φ r) z.1 v)) = _
    rw [← shift_action split met ht hT,shift_clock split]
    unfold v
    rw [map_sub,map_smul,affine met ht hT hk nt sat hz.1,smul_zero,sub_zero]
    rfl

include split met ht hT hk nt dim ein sat in
private theorem pivot_slope (hz : Phase g₀ T S z) : pivot D T τ z = slope D T z := by
  change mvfderiv I₀ τ z.1 (D T z.1 z.2) = _
  rw [line met ht hT hk nt dim ein sat hz,map_smul,clock_unit split,smul_eq_mul,mul_one]

variable {K : Set M}

include split hT inv in
private theorem compact_sections (cm : IsCompact K) (sub : {q ∈ S | τ q = 0} ⊆ K) :
    IsSeqCompact (sectionData g₀ T τ S) := by
  intro u hu
  have cut := compact_cut split hT inv cm sub
  obtain ⟨z,φ,mono,lim⟩ := cut_subsequence split cut (u := u)
    (fun i => ⟨(hu i).1.1.1,(hu i).2.1⟩) (fun i => (hu i).2.2) (fun i => (hu i).1.2.2)
  refine ⟨z,?_,φ,mono,lim⟩
  have base : Tendsto (fun i => (u (φ i)).1) atTop (𝓝 z.1) :=
    (continuous_proj E (TangentSpace I₀ : M → Type _)).continuousAt.tendsto.comp lim
  have mom : Continuous (fun a : TM => G.form a.1 (T a.1) a.2) :=
    G.toPseudoRiemannianMetric.continuous_pair (continuous_proj E _) (v := fun a : TM => T a.1)
      (w := fun a => a.2) (hT.continuous.comp (continuous_proj E _)) continuous_id
  refine ⟨⟨closed_bad.mem_of_tendsto base (Eventually.of_forall fun i => (hu (φ i)).1.1),
    ?_,?_⟩,?_,?_⟩
  · exact tendsto_nhds_unique (mom.continuousAt.tendsto.comp lim)
      (tendsto_const_nhds.congr fun i => (hu (φ i)).1.2.1.symm)
  · exact tendsto_nhds_unique ((square_continuous g₀).continuousAt.tendsto.comp lim)
      (tendsto_const_nhds.congr fun i => (hu (φ i)).1.2.2.symm)
  · exact tendsto_nhds_unique (split.1.continuous.continuousAt.tendsto.comp base)
      (tendsto_const_nhds.congr fun i => (hu (φ i)).2.1.symm)
  · exact tendsto_nhds_unique ((clock_continuous split).continuousAt.tendsto.comp lim)
      (tendsto_const_nhds.congr fun i => (hu (φ i)).2.2.symm)

include split met ht hT hk nt dim ein sat inv in
theorem no_compact (pos : 0 < Λ) (hp : p ∈ bad E S) (cm : IsCompact K)
    (sub : {q ∈ S | τ q = 0} ⊆ K) : False := by
  have null := null_limit hT sat hp.1
  obtain ⟨w,_,tw⟩ := dual_timelike G (nt p) null
  obtain ⟨v,tv,_,_,vv⟩ := unit_screen G dim (t := T p) (nt p) null tw
  have hc := compact_sections split hT inv cm sub
  let A := sectionData g₀ T τ S
  have ne : A.Nonempty := by
    have hz : Phase g₀ T S (TotalSpace.mk' E p v) := ⟨hp,tv,vv⟩
    obtain ⟨y,hy,_⟩ := reset split met ht hT hk nt sat inv hz
    exact ⟨y,hy⟩
  -- We need compactness only for the image in ℝ.
  have c : IsCompact (pivot D T τ '' A) :=
    (hc.image (pivot_continuous split hT (hs := hs)).seqContinuous).isCompact
  obtain ⟨_,⟨z,hz,rfl⟩,low⟩ := c.exists_isLeast (ne.image _)
  have ph : Phase g₀ T S z := hz.1
  let a := fun t => slope D T (orbit D hs z t)
  have d0 := geodesicTimeDomain_zero D hs z
  have local_min : IsLocalMin a 0 := by
    filter_upwards [(geodesicTimeDomain_open D hs z).eventually_mem d0] with t dt
    have py := transport met ht hT hk nt sat ph dt
    obtain ⟨x,hx,eq⟩ := reset split met ht hT hk nt sat inv py
    have val := low (mem_image_of_mem (pivot D T τ) hx)
    rw [eq,pivot_slope split met ht hT hk nt dim ein sat py,
      pivot_slope split met ht hT hk nt dim ein sat ph] at val
    unfold a
    rwa [orbit_zero]
  obtain ⟨d,df,bd⟩ := riccati met ht hT hk nt dim ein sat ph d0
  have dz : d = 0 := local_min.hasDerivAt_eq_zero df
  change 2*d ≤ -(Λ + 3 * (a 0)^2) at bd
  linarith only [dz,bd,pos,sq_nonneg (a 0)]

end TruthMines.Results.KillingHorizonAccumulation
