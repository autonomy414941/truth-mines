module

public import TruthMines.Results.ErgoregionNullLifetime.Rates
public import TruthMines.Results.ErgoregionNullLifetime.Projection
public import TruthMines.Results.ErgoregionNullLifetime.Screen

/-! Differentiate tangency only on the original leaf and then pass the
resulting first-order identity to every limiting normal. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
variable {k : TangentSpace 𝓘(ℝ,E) p} (met : g.Compatible D) (ht : D.torsion = 0)
  (hT : CMDiff ∞ (T% T)) (hk : g.IsIntrinsicKillingOn T univ)
  (leaf : NullLeaf g D hs T N S) (lower : ∀ p ∈ closure S, m ≤ g.form p (T p) (T p))

def minima (g : PseudoRiemannianMetric I₀ M) (T : Field) (S : Set M) (m : ℝ) :=
  {x ∈ closure S | g.form x (T x) (T x) = m}

include leaf in
theorem Incident.null (inc : Incident N S p k) : g.form p k k = 0 := by
  let u := TotalSpace.mk' E p k
  have ci : ContinuousAt (fun z : TM => TotalSpace.mk' E z.1 z.2) u := continuousAt_id
  have eq := closure_map_at (V := ({0} : Set ℝ)) inc (pair_at g ci) (by
    filter_upwards with z hz
    obtain ⟨hx,r,hr⟩ := hz
    change g.form z.1 z.2 z.2 = 0
    simp only [hr,map_smul,smul_apply,(leaf _ hx).2.1,smul_zero])
  rwa [closure_singleton,mem_singleton_iff] at eq

include hT leaf in
theorem Incident.orth (inc : Incident N S p k) : g.form p k (T p) = 0 := by
  have cp : Continuous (fun z : TM => z.1) := continuous_proj E _
  have eq := closure_map_at (V := ({0} : Set ℝ)) inc
    (pair_at g (v := fun z => T z.1) (hT.continuous.comp cp).continuousAt) (by
      filter_upwards with z hz
      obtain ⟨hx,r,hr⟩ := hz
      change g.form z.1 z.2 (T z.1) = 0
      rw [g.symmetric,hr,map_smul,(leaf _ hx).2.2.1,smul_zero])
  rwa [closure_singleton,mem_singleton_iff] at eq

include met hT leaf in
private theorem original_derivative (hp : p ∈ S) (v : TangentSpace I₀ p)
    (hv : g.form p (N p) v = 0) : g.form p (D T p v) (N p) = 0 := by
  let u := TotalSpace.mk' E p v
  let γ := maximalGeodesic D hs u
  have init := maximalGeodesic_initial D hs u
  have start : γ 0 = p := congrArg (fun z : TM => z.1) init
  have dom := (geodesicTimeDomain_open D hs u).mem_nhds (geodesicTimeDomain_zero D hs u)
  have sm := (maximalGeodesic_spec D hs u).1.1.contMDiffAt dom
  obtain ⟨W,hW,w0,wt⟩ := (leaf p hp).2.2.2.1
  have hN : CMDiffAt ∞ (T% W) (γ 0) := start.symm ▸ hW
  have d := pairing_rate met sm (hT _) hN
  obtain ⟨⟨r,hr⟩,stay⟩ := wt v hv
  have z : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t => g.form (γ t) (T (γ t)) (W (γ t)) := by
    filter_upwards [stay,dom] with t hh dt
    have here : γ t ∈ S := ((leaf p hp).2.2.2.2 v hv t dt).1
    obtain ⟨a,ha⟩ := hh
    change W (γ t) = a • N (γ t) at ha
    rw [ha,map_smul,(leaf _ here).2.2.1,smul_zero]
  have eq := (d.congr_of_eventuallyEq z).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  let test := fun w : TM => g.form w.1 (D T w.1 w.2) (W w.1) +
    g.form w.1 (T w.1) (D W w.1 w.2)
  change test (tangentLift (E := E) γ 0) = 0 at eq
  rw [show tangentLift (E := E) γ 0 = u from init] at eq
  change g.form p (D T p v) (W p) + g.form p (T p) (D W p v) = 0 at eq
  simpa only [w0,hr,map_smul,(leaf p hp).2.2.1,smul_zero,add_zero] using eq

include met hT leaf in
theorem Incident.derivative (inc : Incident N S p k) (v : TangentSpace I₀ p)
    (hv : g.form p k v = 0) : g.form p (D T p v) k = 0 := by
  by_cases nk : k = 0
  · rw [nk,map_zero]
  let u := TotalSpace.mk' E p k
  obtain ⟨V,cv,eq,orth⟩ := projected g nk v hv
  have cp : Continuous (fun z : TM => z.1) := continuous_proj E _
  have sm := (hs univ isOpen_univ).contMDiff (σ := T) hT.contMDiffOn
  have cf : ContinuousAt (fun z : TM => TotalSpace.mk' E z.1 (D T z.1 (V z))) u :=
    ((continuousOn_univ.mp sm.continuousOn).comp cp).continuousAt.clm_bundle_apply cv
  have h := closure_map_at (V := ({0} : Set ℝ)) inc (pair_at g cf) (by
    filter_upwards [orth] with z ho hz
    obtain ⟨hx,r,hr⟩ := hz
    have rn : r ≠ 0 := fun e => ho.1 (by rw [hr,e,zero_smul])
    have o := ho.2
    rw [hr,map_smul,smul_apply,smul_eq_mul] at o
    change g.form z.1 z.2 (D T z.1 (V z)) = 0
    rw [g.symmetric,hr,map_smul,
      original_derivative met hT leaf hx _ ((mul_eq_zero.mp o).resolve_left rn),smul_zero])
  rw [closure_singleton,mem_singleton_iff] at h
  change g.form p k (D T p (V u)) = 0 at h
  rwa [g.symmetric,eq] at h

include met ht hT hk leaf in
theorem Incident.eigen (inc : Incident N S p k) (nk : k ≠ 0) :
    ∃ a : ℝ, D T p k = a • k := by
  apply normal_of_tests (g := g) nk
  intro v hv
  linarith only [skew met ht hk k v,inc.derivative met hT leaf v hv]

end TruthMines.Results.ErgoregionNullLifetime
