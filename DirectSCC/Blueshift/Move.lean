module

public import DirectSCC.Blueshift.Split
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Moving the emitting point and the receiver on its worldline -/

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


def line (z w : Vec3) (a : ℝ) := z + a • w
@[simp] lemma line_zero (z w : Vec3) : line z w 0 = z := by simp [line]
lemma line_rate (z w : Vec3) : HasDerivAt (line z w) w 0 := by
  exact (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z).congr_deriv (one_smul ℝ w)

lemma straight {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : ℝ → V} {v : V} (hd : HasDerivAt d v 0) :
    (curveVelocity (I := 𝓘(ℝ,V)) d 0 : V) = v := by
  unfold curveVelocity
  rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
  exact one_smul ℝ v

omit [IsManifold 𝓘(ℝ,Vec4) ∞ M] [T2Space M] in
lemma move (hf : ContMDiffAt I₃ I₄ ∞ F z) (w : Vec3) :
    ContMDiffAt Iᵣ I₄ ∞ (F ∘ line z w) 0 ∧
      curveVelocity (I := I₄) (F ∘ line z w) 0 = mfderiv I₃ I₄ F z w := by
  have he : ContMDiffAt Iᵣ I₃ ∞ (line z w) 0 :=
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).contMDiffAt
  have ha : ContMDiffAt I₃ I₄ ∞ F (line z w 0) := by rw [line_zero]; exact hf
  refine ⟨ha.comp _ he,?_⟩
  have hp := straight (line_rate z w)
  unfold curveVelocity at *
  erw [mfderiv_comp _ (ha.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,hp,line_zero]

omit [IsManifold 𝓘(ℝ,Vec4) ∞ M] [T2Space M] in
lemma receive (hx : ContMDiffAt Iᵣ I₄ ∞ x t) (c : ℝ) :
    ContMDiffAt Iᵣ I₄ ∞ (fun a => x (t - a*c)) 0 ∧
      curveVelocity (I := I₄) (fun a => x (t - a*c)) 0 =
        (-c) • curveVelocity (I := I₄) x t := by
  let f := fun a : ℝ => t - a*c
  have hf : ContMDiffAt Iᵣ Iᵣ ∞ f 0 :=
    (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).contMDiffAt
  have hd : HasDerivAt f (-c) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const c).const_sub t
  have he : f 0 = t := by simp [f]
  have hy : ContMDiffAt Iᵣ I₄ ∞ x (f 0) := he.symm ▸ hx
  refine ⟨hy.comp _ hf,?_⟩
  have hp := straight hd
  change curveVelocity (I := I₄) (x ∘ f) 0 = _
  unfold curveVelocity at *
  erw [mfderiv_comp _ (hy.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,hp,he]
  change mfderiv Iᵣ I₄ x t (-c) = _
  have H : ∀ y : ℝ, (mfderiv Iᵣ I₄ x t : ℝ →L[ℝ] Vec4) y = y • curveVelocity (I := I₄) x t := by
    intro y
    let L : ℝ →L[ℝ] Vec4 := mfderiv Iᵣ I₄ x t
    change L y = y • L 1
    rw [←map_smul,smul_eq_mul,mul_one]
  exact H (-c)

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
