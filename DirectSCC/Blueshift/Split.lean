module

public import DirectSCC.Normal
public import DirectSCC.Blueshift.Light

/-! # Initial null momentum in an asymptotically flat chart -/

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


/-- Zeroth order control at one initial point in a spatial end chart. -/
structure Frame (T : TimeOrientation G) (F : Vec3 → M) (z : Vec3) (n : Vec4) : Prop where
  smooth : ContMDiffAt I₃ I₄ ∞ F z
  unit : G.form (F z) n n = -1
  future : G.form (F z) (T.field (F z)) n < 0
  orth : ∀ w, G.form (F z) n (mfderiv I₃ I₄ F z w) = 0
  lower : ∀ w : Vec3, ‖w‖^2 ≤ 4 * G.form (F z)
    (mfderiv I₃ I₄ F z w) (mfderiv I₃ I₄ F z w)

abbrev powerAt (G : LorentzianMetric I₄ M) (p : M) (n k : Vec4) :=
  -G.form p n k

namespace Frame

variable (H : Frame T F z n)
include H
omit [T2Space M]

lemma split (k : Vec4) :
    let L : Vec3 →L[ℝ] Vec4 := mfderiv I₃ I₄ F z
    ∃ w : Vec3, k = powerAt G (F z) n k • n + L w := by
  intro L
  let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form (F z)
  let A := (LinearMap.toSpanSingleton ℝ Vec4 n).coprod L.toLinearMap
  have ht (v : Vec4) (a : ℝ) (w : Vec3) (he : a • n + L w = v) :
      a = powerAt G (F z) n v := by
    unfold powerAt
    change a = -B n v
    rw [←he,map_add,map_smul,show B n n = -1 from H.unit,
      show B n (L w) = 0 from H.orth w,smul_eq_mul]
    ring
  have hi : Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,w⟩ h
    change a • n + L w = 0 at h
    have ha : a = 0 := by simpa [powerAt] using ht 0 a w h
    have hw : L w = 0 := by simpa [ha] using h
    have hh : ‖w‖^2 ≤ 4 * B (L w) (L w) := H.lower w
    rw [hw,map_zero,mul_zero] at hh
    have hn := norm_nonneg w
    exact Prod.ext ha (norm_eq_zero.mp (by nlinarith))
  obtain ⟨⟨a,w⟩,he⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank split_dim).mp hi k
  refine ⟨w,?_⟩
  rw [←ht k a w he]
  exact he.symm

lemma spatial (hk : G.form (F z) k k = 0)
    (he : 0 < powerAt G (F z) n k) :
    ∃ w : Vec3, ‖w‖ ≤ 2 * powerAt G (F z) n k ∧
      G.form (F z) k (mfderiv I₃ I₄ F z w) = (powerAt G (F z) n k)^2 := by
  let L : Vec3 →L[ℝ] Vec4 := mfderiv I₃ I₄ F z
  let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form (F z)
  let e := powerAt G (F z) n k
  obtain ⟨w,hw⟩ := H.split k
  change k = e • n + L w at hw
  have hs : B n (L w) = 0 := H.orth w
  have hn : B n n = -1 := H.unit
  have ha : B (L w) n = 0 := (G.symmetric _ _ _).trans hs
  have hl : B (L w) (L w) = e^2 := by
    change B k k = 0 at hk
    rw [hw] at hk
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hn,hs,ha] at hk
    nlinarith
  refine ⟨w,?_,?_⟩
  · have h : ‖w‖^2 ≤ 4 * B (L w) (L w) := H.lower w
    rw [hl] at h
    change ‖w‖ ≤ 2 * e
    change 0 < e at he
    nlinarith
  · change B k (L w) = e^2
    rw [hw,map_add,add_apply,map_smul,smul_apply,hs,hl,smul_zero,zero_add]

end Frame

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
