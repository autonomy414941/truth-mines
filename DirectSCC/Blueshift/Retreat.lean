module

public import DirectSCC.Blueshift.Front
public import DirectSCC.Blueshift.Mass

/-! # First variation in both time directions and finite left slopes at every cut -/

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

variable {f : ℝ → ℝ} {R u : ℝ}

lemma bounded_retreat (h : front g.T F x f u R) (hu : 0 < u)
    (hx : g.T.IsFutureTimelikeCurveOn (Ioo 0 1) x) (hg : g.GH)
    (ht : t ∈ Ioo u 1) (hz : Outermost g.T F x f t z) (hf : Frame g.T F z n) :
    finiteFromLeft f t := by
  have hs := hx.1.contMDiffAt (isOpen_Ioo.mem_nhds
    (show t ∈ Ioo (0:ℝ) 1 from ⟨hu.trans ht.1,ht.2⟩))
  obtain ⟨⟨k,hk⟩,h'⟩ := at_contact hg (h.stationary hu hx ht hz) hf hs
    (hasDerivAt_const _ _) le_rfl
  let P := initial g.G F z k
  let E := reception g F x t z k
  have hp : P z < 0 := (h' _ hk).2.2.1
  let A := (E + 1) / P z
  let w := A • z
  have hw : 1 * E < P w := by
    rw [show w = A • z from rfl,map_smul,smul_eq_mul,
      show A * P z = E+1 from div_mul_cancel₀ _ hp.ne]
    linarith
  let K := 1 - 2*A
  have hK : HasDerivAt (fun l => K*l) K t := by simpa using (hasDerivAt_id' t).const_mul K
  have hj : 0 < 2 * inner ℝ z w + K * 1 * ‖z‖^2 := by
    rw [show w = A • z from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
    dsimp only [K]
    nlinarith only [sq_pos_of_pos hz.pos]
  refine ⟨K,?_⟩
  filter_upwards [advance_emitter hf.smooth hs hk w 1 hw,h.contact ht hz w 1,
    better hK hz.pos hj] with a ha hb hc
  have hd := hb ha
  simp only [score,mul_one] at hc hd
  linarith

lemma exact_price (h : front g.T F x f u R) (ht : t ∈ Ioo u 1)
    (hz : Outermost g.T F x f t z) (hf : ContMDiffAt I₃ I₄ ∞ F z)
    (hx : ContMDiffAt Iᵣ I₄ ∞ x t) (hd : HasDerivAt f b t)
    (hs : nullSignal g F x t z k) :
    b * (-initial g.G F z k z) = 2 * reception g F x t z k := by
  have hp (w : Vec3) (c : ℝ)
      (hw : 0 < 2 * inner ℝ z w + b * c * ‖z‖^2) :
      initial g.G F z k w ≤ c * reception g F x t z k := by
    by_contra! hh
    obtain ⟨a,ha,hb,hc⟩ := ((advance_emitter hf hx hs w c hh).and
      ((h.contact ht hz w c).and (better hd hz.pos hw))).exists
    exact hc.not_ge (hb ha)
  apply le_antisymm
  · exact price hz.pos (fun w c _ => hp w c)
  have hv : supports (initial g.G F z k) z (-b) (-reception g F x t z k) := by
    intro w c _ hw
    rw [mul_neg,←neg_mul]
    apply hp
    linarith
  linarith [price hz.pos hv]

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
