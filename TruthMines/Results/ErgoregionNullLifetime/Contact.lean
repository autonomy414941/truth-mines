module

public import TruthMines.Results.ErgoregionNullLifetime.Growth
public import TruthMines.Results.ErgoregionNullLifetime.Transverse

/-! At a nonzero minimum launch, two ambient scalars have strictly opposite
transverse derivatives. This detects the original dense set in the closure. -/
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

private theorem sign_test {f h : ℝ → ℝ} {a b : ℝ}
    (df : HasDerivAt f a 0) (dh : HasDerivAt h b 0) (ab : a * b < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t → h 0 ≤ h t → t = 0 := by
  have neg := (df.tendsto_slope_zero.mul dh.tendsto_slope_zero).eventually (gt_mem_nhds ab)
  filter_upwards [eventually_nhdsWithin_iff.mp neg] with t ht hf hh
  by_contra h
  have z := ht h
  simp only [zero_add,smul_eq_mul] at z
  rw [mul_mul_mul_comm] at z
  exact z.not_ge (mul_nonneg (mul_self_nonneg _) (mul_nonneg
    (sub_nonneg.mpr hf) (sub_nonneg.mpr hh)))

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
local notation "V" => TangentSpace I₀ p

include met ht hT hk hs in
omit [T2Space M] in
private theorem symmetric_acceleration (v w : V) :
    G.form p (D (along D T T) p v) w = G.form p (D (along D T T) p w) v := by
  have e := jacobi_pair met hs ht (T p) v w
  rw [acceleration_curvature met hs ht hT hk,acceleration_curvature met hs ht hT hk] at e
  simp only [map_sub,sub_apply] at e
  have a := skew met ht hk (D T p v) w
  have b := skew met ht hk (D T p w) v
  rw [G.symmetric p (D T p v) (D T p w)] at b
  linarith only [e,a,b]

include leaf met hT in
private theorem acceleration_nonneg (hp : p ∈ closure S) :
    0 ≤ G.form p (along D T T p) (along D T T p) := by
  obtain ⟨k,nk,inc⟩ := exists_incident (N := N) (fun x hx => (leaf x hx).1) hp
  refine (tangent_cone G nk (inc.null leaf) _ ?_).1
  rw [G.symmetric]
  exact inc.derivative met hT leaf _ (inc.orth hT leaf)

-- On the closure both X-m and g(B,B) are nonnegative. At B = r k ≠ 0
-- their derivatives along v are -2r and 2r g(∇_k B,v), of opposite signs.
include met ht hT hk lower in
theorem transverse_test (hp : p ∈ minima g₀ T S m)
    (nonneg : ∀ x ∈ closure S, 0 ≤ G.form x (along D T T x) (along D T T x))
    (null : G.form p k k = 0) {r : ℝ} (nr : r ≠ 0) (hr : along D T T p = r • k)
    (v : V) (unit : G.form p k v = 1)
    (growth : 0 < G.form p (D (along D T T) p k) v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), maximalGeodesic D hs (TotalSpace.mk' E p v) t ∈ closure S → t = 0 := by
  let u := TotalSpace.mk' E p v
  let γ := maximalGeodesic D hs u
  let B := along D T T
  let X := fun t => G.form (γ t) (T (γ t)) (T (γ t))
  let F := fun t => G.form (γ t) (B (γ t)) (B (γ t))
  have init : tangentLift (E := E) γ 0 = u := maximalGeodesic_initial D hs u
  have start : γ 0 = p := congrArg (fun z : TM => z.1) init
  have sm := (maximalGeodesic_spec D hs u).1.1.contMDiffAt
    ((geodesicTimeDomain_open D hs u).mem_nhds (geodesicTimeDomain_zero D hs u))
  have dx := norm_rate met ht hT hk sm
  have hb := acceleration_smooth hs hT
  have df := pairing_rate met sm (hb _) (hb _)
  let x := fun z : TM => -2 * G.form z.1 (B z.1) z.2
  let f := fun z : TM => G.form z.1 (D B z.1 z.2) (B z.1) +
    G.form z.1 (B z.1) (D B z.1 z.2)
  change HasDerivAt X (x (tangentLift (E := E) γ 0)) 0 at dx
  change HasDerivAt F (f (tangentLift (E := E) γ 0)) 0 at df
  rw [init] at dx df
  have neg : x u * f u < 0 := by
    change (-2 * G.form p (B p) v) *
      (G.form p (D B p v) (B p) + G.form p (B p) (D B p v)) < 0
    rw [G.symmetric p (B p) (D B p v),show B p = r • k from hr,
      map_smul,smul_apply,unit,map_smul,smul_eq_mul,smul_eq_mul,
      show G.form p (D B p v) k = G.form p (D B p k) v from
        symmetric_acceleration met ht hT hk (hs := hs) v k]
    linarith only [mul_pos (sq_pos_of_ne_zero nr) growth]
  filter_upwards [sign_test dx df neg] with t h mem
  apply h
  · dsimp only [X]
    rw [start,hp.2]
    exact lower _ mem
  · have z : F 0 = 0 := by
      dsimp only [F]
      rw [start,show B p = r • k from hr]
      simp only [map_smul,smul_apply,null,smul_zero]
    rw [z]
    exact nonneg _ mem

include split met ht hT hk leaf dim lower ein in
theorem minimum_on_leaf (hp : p ∈ minima g₀ T S m)
    (pos : 0 < rate D T τ Λ m p) (nz : along D T T p ≠ 0) : p ∈ S := by
  obtain ⟨k,nk,inc⟩ := exists_incident (N := N) (fun x hx => (leaf x hx).1) hp.1
  obtain ⟨r,hr⟩ := normal_acceleration met ht hT hk leaf lower hp inc nk
  have nr : r ≠ 0 := fun e => nz (hr.trans (by rw [e,zero_smul]))
  obtain ⟨v,vt,unit,bound⟩ := transverse_bound split met ht hT hk leaf dim lower ein hp inc nk
  exact dense_contact leaf hp.1 v vt
    (transverse_test met ht hT hk lower hp (fun _ => acceleration_nonneg met hT leaf)
      (inc.null leaf) nr hr v unit (pos.trans_le bound))

end TruthMines.Results.ErgoregionNullLifetime
