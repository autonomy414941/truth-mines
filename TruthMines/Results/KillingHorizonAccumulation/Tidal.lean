module

public import TruthMines.Results.KillingHorizonAccumulation.Jets
public import TruthMines.Results.KillingHorizonAccumulation.Trace

/-! At a cluster the null Ricci trace puts ∇ₑT on the generator line.
The mixed trace controls the remaining curvature by its coefficient. -/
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
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M}
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (nt : ∀ x, T x ≠ 0)
  (dim : Module.finrank ℝ E = 4)
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)
  (sat : Saturated G.toPseudoRiemannianMetric D hs T S)

local notation "V" => TangentSpace I₀ p
variable {e : TangentSpace 𝓘(ℝ,E) p} {b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ,E) p)}
  (hp : p ∈ bad E S) (fr : Adapted G.toPseudoRiemannianMetric p (T p) e b)
  (unit : G.form p e e = 1)

include met ht hT hk nt sat hp in
private theorem orthogonal (v : V) : G.form p (T p) (D T p v) = 0 := by
  have h := skew met ht hk v (T p)
  rw [affine met ht hT hk nt sat hp,map_zero,zero_apply,add_zero] at h
  exact (G.symmetric _ _ _).trans h

include met ht hT hk nt sat hp fr unit ein in
private theorem line_in_frame : ∃ r : ℝ, D T p e = r • T p := by
  have null := null_limit hT sat hp.1
  let k := T p
  let R := curvatureTensor D hs ht p
  let J := ((R.flip k).flip k).toLinearMap
  have tr : ricciTensor D hs ht p k k = G.form p (J k) (b 1) + G.form p (J (b 1)) k +
      G.form p (J e) e + G.form p (J (b 3)) (b 3) := full_trace fr unit J
  have sym : G.form p (J k) (b 1) = G.form p (J (b 1)) k := jacobi_pair met hs ht k k (b 1)
  have zero : G.form p (J (b 1)) k = 0 := skew_zero met ht hs (b 1) k
  have sq (x : V) (tx : G.form p k x = 0) :
      G.form p (J x) x = G.form p (D T p x) (D T p x) :=
    normal_square met ht hT hk nt sat hp x (Or.inl tx)
  have ke : G.form p k e = 0 := by unfold k; rw [← fr.1,← fr.2.1,fr.pair]; rfl
  have kf : G.form p k (b 3) = 0 := by unfold k; rw [← fr.1,fr.pair]; rfl
  have kk : G.form p k k = 0 := null
  rw [ein p,smul_apply,smul_apply,smul_eq_mul,kk,mul_zero,sym,zero,zero_add,zero_add,
    sq _ ke,sq _ kf] at tr
  have cone (x : V) := tangent_cone G (nt p) null _ (orthogonal met ht hT hk nt sat hp x)
  apply (cone e).2
  linarith only [tr,(cone e).1,(cone (b 3)).1]

/-- Scalar coefficient of the Killing derivative on the singular locus.
We only evaluate this selector on the line where it is unique. -/
def slope (D : Conn) (T : Field) (z : TM) : ℝ :=
  Classical.epsilon fun r : ℝ => D T z.1 z.2 = r • T z.1

include met ht hT hk nt sat hp unit dim ein in
theorem slope_spec (te : G.form p (T p) e = 0) :
    D T p e = slope D T (TotalSpace.mk' E p e) • T p := by
  obtain ⟨b,frame⟩ := screen_at G dim (nt p) (null_limit hT sat hp.1) te
    (by rw [unit]; exact one_pos)
  exact Classical.epsilon_spec (line_in_frame met ht hT hk nt ein sat hp frame unit)

include met ht hT hk nt sat hp fr unit ein in
theorem tidal {a : ℝ} (line : D T p e = a • T p) :
    Λ + a^2 ≤ 2*G.form p (curvatureTensor D hs ht p (T p) e e) (b 1) := by
  let n := b 1
  have tn : G.form p (T p) n = 1 := by rw [← fr.1,fr.pair]; rfl
  have te : G.form p (T p) e = 0 := by rw [← fr.1,← fr.2.1,fr.pair]; rfl
  rw [tidal_trace fr unit met ht ein,normal_square met ht hT hk nt sat hp _ (Or.inr tn)]
  have s := skew met ht hk n e
  rw [line,map_smul,smul_apply,smul_eq_mul,tn,mul_one] at s
  have h : G.form p (T p) (D T p n + a • e) = 0 := by
    rw [map_add,orthogonal met ht hT hk nt sat hp,map_smul,te,smul_zero,add_zero]
  have lower := (tangent_cone G (nt p) (null_limit hT sat hp.1) _ h).1
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,unit,
    G.symmetric p e (D T p n)] at lower
  change Λ + a^2 ≤ Λ + G.form p (D T p n) (D T p n)
  rw [eq_neg_of_add_eq_zero_left s] at lower
  linarith only [lower]

end TruthMines.Results.KillingHorizonAccumulation
