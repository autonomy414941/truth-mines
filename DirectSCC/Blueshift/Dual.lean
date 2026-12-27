module

public import DirectSCC.Blueshift.Contact

/-! # Inward normal direction and the frequency bound at a first arrival -/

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


variable {P : Vec3 →L[ℝ] ℝ} {E : ℝ}

def supports (P : Vec3 →L[ℝ] ℝ) (z : Vec3) (b E : ℝ) : Prop :=
  ∀ w c, 0 ≤ c → 0 < 2 * inner ℝ z w + b * c * ‖z‖^2 → P w ≤ c * E

lemma closed_half (hz : 0 < ‖z‖) (h : supports P z b E)
    (w : Vec3) (c : ℝ) (hc : 0 ≤ c) (hw : 0 ≤ 2 * inner ℝ z w + b * c * ‖z‖^2) :
    P w ≤ c * E := by
  have ht := P.continuous.continuousAt.comp (line_rate w z).continuousAt
  have hf : Tendsto (P ∘ line w z) (𝓝[>] 0) (𝓝 (P w)) := by
    have he : (P ∘ line w z) 0 = P w := congrArg P (line_zero w z)
    rw [← he]
    exact ht.continuousWithinAt.tendsto
  apply le_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin] with a ha
  apply h _ _ hc
  change 0 < a at ha
  rw [line,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith [mul_pos ha (sq_pos_of_pos hz)]

lemma parallel (hz : 0 < ‖z‖) (h : supports P z b E) (w : Vec3) :
    P w * ‖z‖^2 = P z * inner ℝ z w := by
  let u := ‖z‖^2 • w - (inner ℝ z w) • z
  have hu : inner ℝ z u = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  have h0 := closed_half hz h u 0 le_rfl (by simp [hu])
  have h1 := closed_half hz h (-u) 0 le_rfl (by simp [hu])
  have hh : P u = 0 := by rw [map_neg] at h1; linarith
  simp only [u,map_sub,map_smul,smul_eq_mul] at hh
  linarith

lemma inward (hz : 0 < ‖z‖) (h : supports P z b E)
    {e : ℝ} (he : 0 < e) (hw : ‖w‖ ≤ 2 * e) (hp : P w = e^2) :
    e * ‖z‖ ≤ 2 * (-P z) := by
  have hu : P z ≤ 0 := by
    simpa using closed_half hz h z 0 le_rfl (by rw [real_inner_self_eq_norm_sq,mul_zero,zero_mul,add_zero]; positivity)
  have hh := parallel hz h w
  rw [hp] at hh
  have ht : -(2 * e * ‖z‖) ≤ inner ℝ z w := by
    have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm z w)
    linarith [mul_le_mul_of_nonneg_left hw hz.le]
  have h2 := mul_le_mul_of_nonpos_left ht hu
  apply le_of_mul_le_mul_right _ (mul_pos he hz)
  nlinarith only [h2,hh]

lemma price (hz : 0 < ‖z‖) (h : supports P z b E) :
    b * (-P z) ≤ 2 * E := by
  have h1 := closed_half hz h ((-b/2) • z) 1 zero_le_one (by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]; exact le_of_eq (by ring))
  rw [map_smul,smul_eq_mul] at h1
  linarith

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
