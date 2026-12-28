module

public import TruthMines.Results.ErgoregionNullLifetime.Contact
public import TruthMines.Results.StationaryNullConfinement.ShortArc

/-! No leaf in the family can approach a noncritical zero. The transversal
argument applies to their union and hence gives a uniform conclusion. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (dim : Module.finrank ℝ E = 4)
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)

/-- Even leaves unrelated by stationarity or confinement can be tested
together at a putative contact. -/
def region (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (T : Field) : Set M :=
  {x | ∃ (N : Field) (A : Set M), NullLeaf g D hs T N A ∧
    (∀ q ∈ A, 0 < normT g T q) ∧ x ∈ A}

include met hT in
private theorem nonnegative (hp : p ∈ closure (region g₀ D hs T)) :
    0 ≤ G.form p (along D T T p) (along D T T p) := by
  have cont := normT_continuous (acceleration_smooth hs hT) g₀
  refine closure_minimal (s := region g₀ D hs T) (t := {q | 0 ≤ normT g₀ (along D T T) q})
    ?_ (isClosed_le continuous_const cont) hp
  rintro q ⟨W,A,l,_,hq⟩
  have inc := incident_original W hq
  refine (tangent_cone G (l _ hq).1 (l _ hq).2.1 (along D T T q) ?_).1
  rw [G.symmetric]
  exact inc.derivative met hT l _ (inc.orth hT l)

include split met ht hT hk in
private theorem boost_at_zero (hp : p ∈ closure (region g₀ D hs T))
    (zero : normT g₀ T p = 0) :
    D T p (T p) = mvfderiv I₀ τ p (D T p (T p)) • T p := by
  let _ : FirstCountableTopology M := first_countable E M
  obtain ⟨x,mem,toP⟩ := mem_closure_iff_seq_limit.mp hp
  unfold region at mem
  simp only [mem_ofPred_eq] at mem
  choose W A l _pos h using mem
  let k := fun n => normal (W n) τ (x n)
  have unit := fun n => normal_spec split (l n) (h n)
  have ck := normal_limit split hT (k := k) toP zero unit
  refine normal_boost split hT (hs := hs) ck (fun n => (unit n).1) ?_
  intro n
  have inc := incident_original (W n) (h n)
  obtain ⟨a,ha⟩ := inc.eigen met ht hT hk (l n) (l n _ (h n)).1
  exact ⟨a,by unfold k normal; rw [map_smul,ha,smul_comm]⟩

include split met ht hT hk in
theorem critical (hp : p ∈ closure (region g₀ D hs T)) (zero : normT g₀ T p = 0) :
    D T p (T p) = 0 := by
  let U := region g₀ D hs T
  have strict (x) (hx : x ∈ U) : 0 < normT g₀ T x := by
    obtain ⟨_,_,_,h,m⟩ := hx
    exact h _ m
  have lower : ∀ x ∈ closure U, 0 ≤ G.form x (T x) (T x) :=
    fun _ hx => closure_minimal (s := U) (t := {q | 0 ≤ normT g₀ T q})
      (fun _ h => (strict _ h).le)
      (isClosed_le continuous_const (normT_continuous hT g₀)) hx
  have cov : ∀ x ∈ U, ∃ (W : Field) (A : Set M), x ∈ A ∧ A ⊆ U ∧ NullLeaf g₀ D hs T W A := by
    rintro x ⟨W,A,l,h,m⟩
    exact ⟨W,A,m,fun _ hq => ⟨W,A,l,h,hq⟩,l⟩
  let r := mvfderiv I₀ τ p (D T p (T p))
  have eq : D T p (T p) = r • T p := boost_at_zero split met ht hT hk hp zero
  by_cases hr : r = 0
  · rw [eq,hr,zero_smul]
  have nt : T p ≠ 0 := by
    intro e
    have tt := clock_unit split p
    rw [e,map_zero] at tt
    exact zero_ne_one tt
  obtain ⟨v,neg,unit⟩ := dual_timelike G nt zero
  have grow : 0 < G.form p (D (along D T T) p (T p)) v := by
    have s : curvatureTensor D hs ht p (T p) (T p) (T p) =
        -curvatureTensor D hs ht p (T p) (T p) (T p) :=
      curvature_skew D (extend E (T p)) (extend E (T p)) (extend E (T p)) p
    have a := congrArg (fun y => G.form p y v) s
    rw [acceleration_curvature met hs ht hT hk,map_neg,neg_apply,map_sub,sub_apply,
      eq,map_smul,eq] at a
    simp only [map_smul,smul_apply,smul_eq_mul,unit] at a
    linarith only [a,sq_pos_of_ne_zero hr]
  have sep := transverse_test met ht hT hk (hs := hs) lower
    (show p ∈ minima g₀ T U 0 from ⟨hp,zero⟩)
    (fun _ h => nonnegative met hT h) zero hr eq v unit grow
  exact ((strict _ (dense_contact_union cov hp v neg sep)).ne' zero).elim

/-! At a stationary-limit contact both the Jacobi operator on T and
the Killing derivative of the limiting screen vector take values on ℝT. -/

variable {z : TangentBundle 𝓘(ℝ,E) M} {K : Set M} {u : ℕ → TangentBundle 𝓘(ℝ,E) M}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem normT_at {r : ℝ} (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
    (fun p => TotalSpace.mk' E p (T p))) (tu : Tendsto u atTop (𝓝 z))
    (tx : Tendsto (fun n => normT g T (u n).1) atTop (𝓝 r)) :
    normT g T z.1 = r :=
  tendsto_nhds_unique (((normT_continuous hT g).comp (continuous_proj E _)).continuousAt.tendsto.comp tu) tx

include split met ht hT hk in
theorem limit_critical (h : ∀ n, Confined g₀ D hs T τ Φ K (u n))
    (tu : Tendsto u atTop (𝓝 z)) (zero : normT g₀ T z.1 = 0) :
    D T z.1 (T z.1) = 0 := by
  apply critical split met ht hT hk (hs := hs) _ zero
  have base : Tendsto (fun n => (u n).1) atTop (𝓝 z.1) :=
    (continuous_proj E _).continuousAt.tendsto.comp tu
  apply mem_closure_of_tendsto base
  filter_upwards with n
  obtain ⟨N,S,l,_,_,_,ps,sc⟩ := h n
  exact ⟨N,S,l,ps,sc.1⟩

include split met ht hT hk dim ein in
theorem limit_action (h : ∀ n, Confined g₀ D hs T τ Φ K (u n))
    (tu : Tendsto u atTop (𝓝 z)) (zero : normT g₀ T z.1 = 0) :
    D T z.1 z.2 = pivot D T τ z • T z.1 := by
  obtain ⟨r,φ,m,c⟩ := rate_cluster split met ht hT hk dim ein h tu zero
  have n : Tendsto (fun i => normT g₀ T (u (φ i)).1) atTop (𝓝 0) := by
    rw [← zero]
    exact ((normT_continuous hT g₀).comp (continuous_proj E _)).continuousAt.tendsto.comp
      (tu.comp m.tendsto_atTop)
  have val : G.form z.1 (D T z.1 z.2) (D T z.1 z.2) = 0 := by
    have cs := (square_continuous g₀).comp (action_smooth (hs := hs) hT).continuous
    refine tendsto_nhds_unique (cs.continuousAt.tendsto.comp (tu.comp m.tendsto_atTop)) ?_
    have prod := n.mul (c.pow 2)
    rw [zero_mul] at prod
    apply prod.congr
    intro i
    obtain ⟨N,S,l,_,_,_,ps,sc⟩ := h (φ i)
    exact (screen_square met ht hT hk l dim ps sc).symm
  have ct := limit_critical split met ht hT hk h tu zero
  have orth : G.form z.1 (T z.1) (D T z.1 z.2) = 0 := by
    have eq := skew met ht hk z.2 (T z.1)
    rw [ct,map_zero,zero_apply,add_zero] at eq
    rw [G.symmetric]
    exact eq
  have nt : T z.1 ≠ 0 := by
    intro e
    have tt := clock_unit split z.1
    rw [e,map_zero] at tt
    exact zero_ne_one tt
  obtain ⟨a,ha⟩ := (tangent_cone G nt zero _ orth).2 val
  change D T z.1 z.2 = mvfderiv I₀ τ z.1 (D T z.1 z.2) • T z.1
  rw [ha,map_smul,clock_unit split,smul_eq_mul,mul_one]

end TruthMines.Results.StationaryNullConfinement
