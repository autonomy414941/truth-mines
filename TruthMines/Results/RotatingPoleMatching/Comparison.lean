module

public import TruthMines.Results.RotatingPoleMatching.Statement
public import TruthMines.Results.RotatingPoleMatching.Jet

/-! Propagation on open overlaps and evaluation of the differentiated commutation equation. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Bundle FiberBundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian KillingTransport
namespace TruthMines.Results.RotatingPoleMatching
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T K : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {U : Set M}
  (hreg : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
  (hg : g.Compatible D) (ht : D.torsion = 0)

include hreg hg ht in
theorem propagate (hU : IsOpen U) (hcon : IsPreconnected U)
    (hK : CentralizesOn g D T K U) {q : M} (hq : q ∈ U)
    (hz : K q = 0 ∧ D K q = 0) : ∀ x ∈ U, K x = 0 := by
  classical
  let P (x : M) := K x = 0 ∧ D K x = 0
  have loc (x : M) (hx : x ∈ U) : ∀ᶠ y in 𝓝[U] x, P x ↔ P y := by
    let c := (chartAt E x).restr U
    let b := Module.finBasis ℝ E
    have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M :=
      restr_mem_maximalAtlas (contDiffGroupoid ∞ I₀) (IsManifold.chart_mem_maximalAtlas x) hU
    have he : c.source = (chartAt E x).source ∩ U := by
      simp [c, hU.interior_eq]
    have hx' : x ∈ c.source := he.symm ▸ ⟨mem_chart_source E x, hx⟩
    have sub : c.source ⊆ U := he.symm ▸ inter_subset_right
    have hs := hK.1.mono sub
    have hk : g.IsIntrinsicKillingOn K c.source :=
      ⟨fun y hy => hK.2.1.1 y (sub hy), fun y hy => hK.2.1.2 y (sub hy)⟩
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    by_cases h : P x
    · filter_upwards [locally_zero_of_zero_jet c b hc g D hreg hg ht K hs hk hx' h.1 h.2]
        with y hy using iff_of_true h hy
    · have hn : jetState c b D K x ≠ 0 := mt (jetState_zero_iff c b hc D K hx').mp h
      filter_upwards [(jetState_continuousAt c b hc D hreg K hs hx').eventually_ne hn,
        c.open_source.mem_nhds hx'] with y hy hy'
      exact iff_of_false h (mt (jetState_zero_iff c b hc D K hy').mpr hy)
  intro x hx
  exact ((hcon.induction₂ (fun a b => P a ↔ P b) loc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hq hx).mp hz).1

open CurvatureOperator

include hg in
theorem prolonged (hU : IsOpen U) (hK : CentralizesOn g D T K U)
    (hT : CMDiff ∞ (T% T)) (hk : g.IsIntrinsicKillingOn T univ)
    {q : M} (hq : q ∈ U) (X : Field)
    (hs : ∃ W ∈ 𝓝 q, CMDiff[W] ∞ (T% X)) :
    D T q (D K q (X q)) + curvatureTensor D hreg ht q (X q) (T q) (K q) =
    D K q (D T q (X q)) + curvatureTensor D hreg ht q (X q) (K q) (T q) := by
  obtain ⟨W, hw, hw'⟩ := hs
  let O := U ∩ interior W
  have ho : IsOpen O := hU.inter isOpen_interior
  have hq' : q ∈ O := ⟨hq, mem_interior_iff_mem_nhds.mpr hw⟩
  have dX : CMDiff[O] ∞ (T% X) := hw'.mono (inter_subset_right.trans interior_subset)
  have dK : CMDiff[O] ∞ (T% K) := hK.1.mono inter_subset_left
  have e : along D K T =ᶠ[𝓝 q] along D T K := by
    filter_upwards [hU.mem_nhds hq] with y hy using hK.2.2 y hy
  have sm (Y Z : Field) (sy : CMDiff[O] ∞ (T% Y)) (sz : CMDiff[O] ∞ (T% Z)) :
      MDiffAt (T% (along D Y Z)) q :=
    (((hreg O ho).contMDiff (σ := Z) sz).clm_bundle_apply sy).contMDiffAt
      (ho.mem_nhds hq') |>.mdifferentiableAt (by simp)
  have de := D.isCovariantDerivativeOn.congr_of_eventuallyEq
    (sm K T dK hT.contMDiffOn) (sm T K hT.contMDiffOn dK) Filter.univ_mem e
  have a := killing_second_covariant_derivative g D hreg hg ht T X K ho hq' hT.contMDiffOn
    ⟨fun y _ => hk.1 y (mem_univ y),fun y _ => hk.2 y (mem_univ y)⟩ dX dK
  have b := killing_second_covariant_derivative g D hreg hg ht K X T ho hq' dK
    ⟨fun y hy => hK.2.1.1 y hy.1,fun y hy => hK.2.1.2 y hy.1⟩ dX hT.contMDiffOn
  unfold secondCovariant at a b
  rw [← a, ← b, de]
  abel

variable (c : OpenPartialHomeomorph M E) (b : Module.Basis (Fin 4) ℝ E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)

def dataAt (g : PseudoRiemannianMetric I₀ M) (T : Field) (x : M) : Data4 :=
  (fun i j => g.form x (frame c b i x) (frame c b j x),
   fun i => coeff c b T i x,
   fun i j => firstJetCoeff c b D T i j x,
   fun i j m k => curvatureCoeff c b D hreg ht i j m k x)

include hc in
theorem continuous_data (g : PseudoRiemannianMetric I₀ M) (hT : CMDiff ∞ (T% T))
    {p : M} (hp : p ∈ c.source) : ContinuousAt (dataAt hreg ht c b g T) p := by
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_))
  · exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      (g.pairField_mdifferentiableAt _ _ p
        (AtlasChart.field_mdifferentiable c hc (b i) hp)
        (AtlasChart.field_mdifferentiable c hc (b j) hp)).continuousAt
  · exact continuousAt_pi.2 fun i => (coeff_smooth c b hc T hp hT.contMDiffAt i).continuousAt
  · exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      (firstJetCoeff_smooth c b hc D hreg T hT.contMDiffOn hp i j).continuousAt
  · exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      continuousAt_pi.2 fun m => continuousAt_pi.2 fun k =>
        (curvatureCoeff_smooth c b hc D hreg ht hp i j m k).continuousAt

def observed (D : Conn) (q : M) (K : Field) : Jet :=
  (fun i => coeff c b K i q, fun i j => firstJetCoeff c b D K i j q)

include hg hc in
theorem in_kernel (hU : IsOpen U) (hK : CentralizesOn g D T K U)
    (hT : CMDiff ∞ (T% T)) (hk : g.IsIntrinsicKillingOn T univ)
    {q : M} (hq : q ∈ U) (hq' : q ∈ c.source)
    (h₁ : firstJetCoeff c b D K 1 0 q = 0) (h₂ : firstJetCoeff c b D K 3 2 q = 0) :
    Kernel (dataAt hreg ht c b g T q) (observed c b D q K) := by
  let F := frame c b
  have expansion (Y : Field) (j : Fin 4) : D Y q (F j q) =
      ∑ m, firstJetCoeff c b D Y m j q • F m q :=
    sum_coeff c b hc (along D (F j) Y) hq'
  have ev (Y : Field) : Y q = ∑ m, coeff c b Y m q • F m q := sum_coeff c b hc Y hq'
  refine ⟨h₁,h₂,?_,?_,?_⟩
  · intro i
    have e := congrArg (linearCoeff c b i q) (hK.2.2 q hq)
    rw [ev K,ev T] at e
    simp only [map_sum,map_smul,smul_eq_mul] at e
    simpa only [F,dataAt,observed,firstJetCoeff,coeff,along,mul_comm] using e
  · intro i j
    have h := (g.isIntrinsicKillingOn_iff_deformation D hg ht K U hK.2.1.1).mp hK.2.1 q hq
    have e := DFunLike.congr_fun (DFunLike.congr_fun h (F i q)) (F j q)
    change g.form q (D K q (F i q)) (F j q) + g.form q (D K q (F j q)) (F i q) = 0 at e
    rw [expansion K i,expansion K j] at e
    simp only [map_sum,map_smul,sum_apply,smul_apply,
      smul_eq_mul] at e
    exact e
  · intro i j
    have e := congrArg (linearCoeff c b i q) (prolonged hreg hg ht hU hK hT hk hq
      (F j) ⟨c.source,c.open_source.mem_nhds hq',frame_smooth c b hc j⟩)
    rw [expansion K j,expansion T j,ev T,ev K] at e
    simp only [map_sum,map_add,map_smul,sum_apply,smul_apply,smul_eq_mul] at e
    simp only [dataAt,observed,firstJetCoeff,coeff,curvatureCoeff,riemannOnFields,along]
    simpa only [F,firstJetCoeff,coeff,along,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc] using e

include hc in
theorem observed_zero (D : Conn) {q : M} (hq : q ∈ c.source)
    (h : observed c b D q K = 0) : K q = 0 ∧ D K q = 0 := by
  apply (jetState_zero_iff c b hc D K hq).mp
  funext a
  rcases a with i | ⟨i,j⟩
  · exact congrFun (congrArg Prod.fst h) i
  · exact congrFun (congrFun (congrArg Prod.snd h) i) j

end TruthMines.Results.RotatingPoleMatching
