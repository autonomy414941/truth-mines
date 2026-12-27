module

public import DirectSCC.Blueshift.Dual

/-! # Every arriving null path at a supporting maximum has the required momentum -/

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


def blueshift (g : Geometry Vec4 M) (F : Vec3 → M) (x : ℝ → M) (t : ℝ)
    (z : Vec3) (n k : Vec4) (b : ℝ) : Prop :=
  let P := initial g.G F z k
  let e := powerAt g.G (F z) n k
  nullSignal g F x t z k ∧ 0 < e ∧ P z < 0 ∧
    (∀ w, P w * ‖z‖^2 = P z * inner ℝ z w) ∧ b * e * ‖z‖ ≤ 4 * reception g F x t z k

lemma response {B : ℝ → ℝ} (hh : touch g.T F x B t z)
    (hf : Frame g.T F z n) (hx : ContMDiffAt Iᵣ I₄ ∞ x t)
    (hb : HasDerivAt B b t) (hp : 0 ≤ b) (hs : nullSignal g F x t z k) :
    blueshift g F x t z n k b := by
  let P := initial g.G F z k
  let e := powerAt g.G (F z) n k
  have he : 0 < e := neg_pos.mpr (g.G.pair_neg_of_future (g.T.timelike _)
    (hf.unit.trans_lt (by norm_num)) hf.future hs.1.1 hs.1.2)
  have ht : supports P z b (reception g F x t z k) :=
    compare hh hf.smooth hx hb hs
  obtain ⟨w,hw,hw'⟩ := hf.spatial hs.2.2.1 he
  have hl := inward hh.1 ht he hw hw'
  have h1 := price hh.1 ht
  have hh' := mul_pos he hh.1
  change e * ‖z‖ ≤ 2 * (-P z) at hl
  have hn : P z < 0 := by linarith
  refine ⟨hs,he,hn,parallel hh.1 ht,?_⟩
  change b * e * ‖z‖ ≤ _
  linarith [mul_le_mul_of_nonneg_left hl hp]

theorem at_contact {B : ℝ → ℝ} (h : g.GH) (hh : touch g.T F x B t z)
    (hf : Frame g.T F z n) (hx : ContMDiffAt Iᵣ I₄ ∞ x t)
    (hb : HasDerivAt B b t) (hp : 0 ≤ b) :
    (∃ k, nullSignal g F x t z k) ∧
      ∀ k, nullSignal g F x t z k → blueshift g F x t z n k b :=
  ⟨null_path g h hh.2.1 (on_front hf.smooth hh hb) hh.2.2.1,
    fun _ hs => response hh hf hx hb hp hs⟩

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
