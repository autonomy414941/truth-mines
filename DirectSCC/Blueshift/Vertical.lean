module

public import DirectSCC.Blueshift.Development

/-! # A family of smooth physical observers with continuous transverse labels -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M]
  [IsManifold 𝓘(ℝ,Vec4) ∞ M] [T2Space M]
local notation "TM" => TangentBundle 𝓘(ℝ,Vec4) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable {G : LorentzianMetric 𝓘(ℝ,Vec4) M} {T : TimeOrientation G}
  {g : Geometry Vec4 M} {F : Vec3 → M} {x : ℝ → M} {p : M} {z w : Vec3} {k n : Vec4}
  {s t b : ℝ}

open TruthMines.StrongCosmicCensorship (joinTimeSpatial4 underGraphCollar4 closedUnderGraphCollar4
  isOpen_underGraphCollar4 isCompact_closedUnderGraphCollar4 underGraphCollar4_subset_closed
  minkowskiInvMat4 spatialProj4_joinTimeSpatial4 continuous_joinTimeSpatial4)
open BlackHoleCauchyHorizonInextendibility (metricInChart4)

variable (C : Collar G T)

abbrev labels : Set Vec3 := Metric.ball (0:Vec3) C.radius

def rise (z : Vec3) (t : ℝ) : Vec4 :=
  joinTimeSpatial4 (C.f z - C.depth + t*C.depth) z

def observer (z : Vec3) : ℝ → M := C.c.symm ∘ rise C z

omit [T2Space M] in
lemma rise_mem (hz : z ∈ labels C) (ht : t ∈ Ioo (0:ℝ) 1) :
    rise C z t ∈ underGraphCollar4 C.f C.radius C.depth := by
  simp only [rise,underGraphCollar4,mem_ofPred_eq,spatialProj4_joinTimeSpatial4,
    TruthMines.StrongCosmicCensorship.joinTimeSpatial4_zero]
  exact ⟨hz,lt_add_of_pos_right _ (mul_pos ht.1 C.length),
    by linarith [mul_lt_of_lt_one_left C.length ht.2]⟩

omit [T2Space M] in
lemma rise_affine (z : Vec3) : rise C z = fun a =>
    joinTimeSpatial4 (C.f z - C.depth) z + a • (C.depth • basisVec4 0) := by
  funext a
  ext i
  cases i using Fin.cases with
  | zero => simp [rise,basisVec4]
  | succ j => simp [rise,basisVec4]

omit [T2Space M] in
lemma rise_smooth (z : Vec3) (t : ℝ) : ContMDiffAt Iᵣ I₄ ∞ (rise C z) t := by
  rw [rise_affine]
  exact (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).contMDiffAt

omit [T2Space M] in
lemma rise_velocity (z : Vec3) (t : ℝ) :
    (curveVelocity (I := I₄) (rise C z) t : Vec4) = C.depth • basisVec4 0 := by
  have hd : HasDerivAt (rise C z) (C.depth • basisVec4 0) t := by
    rw [rise_affine]
    exact (((hasDerivAt_id' t).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
  unfold curveVelocity
  rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
  exact one_smul ℝ _

omit [T2Space M] in
lemma rise_cont (t : ℝ) : Continuous (fun z => rise C z t) :=
  continuous_joinTimeSpatial4.comp
    (((C.lip.continuous.sub continuous_const).add continuous_const).prodMk continuous_id)

omit [T2Space M] in
lemma transverse (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (fun z => observer C z t) (labels C) :=
  C.c.continuousOn_symm.comp (rise_cont C t).continuousOn
    (fun _ hz => C.inside (rise_mem C hz ht))

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
