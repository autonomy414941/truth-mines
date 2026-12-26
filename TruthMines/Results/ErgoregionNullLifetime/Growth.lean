module

public import TruthMines.Results.ErgoregionNullLifetime.Focusing
public import TruthMines.Results.ErgoregionNullLifetime.Transport

/-! A single transverse lower bound for both spacelike and null T.
If T is null and B ≠ 0 we retain a positive rate from the boost alone,
even though the Ricci term vanishes. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ m : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (leaf : NullLeaf G.toPseudoRiemannianMetric D hs T N S)
  {k : TangentSpace 𝓘(ℝ,E) p} (dim : Module.finrank ℝ E = 4)
  (lower : ∀ p ∈ closure S, m ≤ G.form p (T p) (T p))
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)

def rate (D : Conn) (T : Field) (τ : M → ℝ) (Λ m : ℝ) (p : M) :=
  if 0 < m then Λ*m/2 else speed τ (launch D T p) ^ 2

include split in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem time_unit (p : M) : mvfderiv I₀ τ p (T p) = 1 := by
  obtain ⟨st,_,_,tr,z,_,sm,vel⟩ := split
  let γ := fun s => Φ s p
  have h := chart_curve_hasDerivAt (st _) (sm p 0)
  have eq : τ ∘ γ = fun t => τ p + t := funext fun t => tr _ p
  have d : HasDerivAt (τ ∘ γ) 1 0 := by
    rw [eq]
    exact (hasDerivAt_id' (0 : ℝ)).const_add _
  have e := h.unique d
  rw [vel] at e
  exact (congrArg (fun x => mvfderiv I₀ τ x (T x)) (z p).symm).trans e

include split met ht hT hk leaf in
private theorem null_rate (inc : Incident N S p k) (nk : k ≠ 0)
    (z : G.form p (T p) (T p) = 0) {v : TangentSpace I₀ p} (kv : G.form p k v = 1) :
    speed τ (launch D T p) ^ 2 = G.form p (D (along D T T) p k) v := by
  obtain ⟨r,hr⟩ := (tangent_cone G nk (inc.null leaf) _ (inc.orth hT leaf)).2 z
  obtain ⟨a,ha⟩ := inc.eigen met ht hT hk leaf nk
  have e : D T p (T p) = a • T p := by rw [hr,map_smul,ha,smul_comm]
  have b : mvfderiv I₀ τ p (D T p (T p)) = a := by
    rw [e,(mvfderiv I₀ τ p).map_smul,time_unit split,smul_eq_mul,mul_one]
  have val : speed τ (launch D T p) ^ 2 = a^2 := by
    change |mvfderiv I₀ τ p (D T p (T p))| ^ 2 = _
    rw [b,sq_abs]
  let R := curvatureTensor D hs ht p
  have s : R k k k = -R k k k := curvature_skew D (extend E k) (extend E k) (extend E k) p
  have h := congrArg (fun u => G.form p u v) s
  simp only [map_neg,neg_apply] at h
  have zero : G.form p (R k k k) v = 0 := by linarith only [h]
  have vanish : G.form p (R k (T p) (T p)) v = 0 := by
    simp only [hr,map_smul,smul_apply,zero,smul_zero]
  rw [show R k (T p) (T p) = _ from acceleration_curvature met hs ht hT hk k] at vanish
  simp only [map_sub,sub_apply,ha,map_smul,smul_apply,smul_eq_mul,kv] at vanish
  linarith only [val,vanish]

include split met ht hT hk leaf dim lower ein in
theorem transverse_bound (hp : p ∈ minima g₀ T S m) (inc : Incident N S p k)
    (nk : k ≠ 0) :
    ∃ v : TangentSpace I₀ p, G.form p v v < 0 ∧ G.form p k v = 1 ∧
      rate D T τ Λ m p ≤ G.form p (D (along D T T) p k) v := by
  have null := inc.null leaf
  have orth := inc.orth hT leaf
  unfold rate
  split_ifs with pm
  · obtain ⟨b,h⟩ := screen_at G dim nk null orth (pm.trans_le (lower _ hp.1))
    refine ⟨b 1 - k,?_,?_,?_⟩
    · rw [← h.1]
      simp only [map_sub,sub_apply,h.pair]
      norm_num
    · rw [← h.1,map_sub,h.pair,h.pair]
      norm_num
    · have bound := boost_bound met ht hT hk leaf lower ein hp inc nk h
      have test := (minimum_test met ht hT hk leaf lower hp inc nk _ null).2
      rw [map_sub]
      linarith only [bound,test]
  · obtain ⟨v,neg,unit⟩ := dual_timelike G nk null
    have z := le_antisymm (hp.2.le.trans (le_of_not_gt pm)) (tangent_cone G nk null _ orth).1
    exact ⟨v,neg,unit,(null_rate split met ht hT hk leaf inc nk z unit).le⟩

end TruthMines.Results.ErgoregionNullLifetime
