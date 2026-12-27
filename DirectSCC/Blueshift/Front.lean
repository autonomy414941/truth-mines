module

public import DirectSCC.Blueshift.Amplification

/-! # A clock read off from the entire incoming light front -/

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

structure Outermost (T : TimeOrientation G) (F : Vec3 → M) (x : ℝ → M)
    (f : ℝ → ℝ) (t : ℝ) (z : Vec3) : Prop where
  pos : 0 < ‖z‖
  reaches : T.Causal (F z) (x t)
  ne : F z ≠ x t
  value : f t = Real.log (‖z‖^2)
  best : ∀ w, T.Causal (F w) (x t) → ‖w‖ ≤ ‖z‖

def front (T : TimeOrientation G) (F : Vec3 → M) (x : ℝ → M)
    (f : ℝ → ℝ) (u R : ℝ) : Prop :=
  ∀ t ∈ Ioo u 1, ∃ z, R < ‖z‖ ∧ Outermost T F x f t z

omit [T2Space M] in
lemma Outermost.bounds (hz : Outermost T F x f t z)
    (hw : 0 < ‖w‖) (hc : T.Causal (F w) (x t)) : Real.log (‖w‖^2) ≤ f t := by
  rw [hz.value]
  exact Real.log_le_log (sq_pos_of_pos hw) (pow_le_pow_left₀ hw.le (hz.best w hc) _)

omit [T2Space M] in
lemma front.mono (h : front T F x f u R) (hu : 0 < u)
    (hx : T.IsFutureTimelikeCurveOn (Ioo 0 1) x) : MonotoneOn f (Ioo u 1) := by
  intro s hs t ht hst
  obtain ⟨w,_,hw⟩ := h s hs
  obtain ⟨z,_,hz⟩ := h t ht
  rw [hw.value]
  exact hz.bounds hw.pos (Relation.ReflTransGen.trans hw.reaches
    (follow hx (hu.trans hs.1) ht.2 hst))

lemma near_time (ht : t ∈ Ioo u 1) (c : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), t-a*c ∈ Ioo u 1 := by
  have hc : Continuous (fun a => t-a*c) := by fun_prop
  exact (hc.continuousAt.continuousWithinAt (x := (0:ℝ))).eventually
    (isOpen_Ioo.eventually_mem (show t-0*c ∈ Ioo u 1 by simpa))

omit [T2Space M] in
lemma front.contact (h : front T F x f u R) (ht : t ∈ Ioo u 1)
    (hz : Outermost T F x f t z) (w : Vec3) (c : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), T.Causal (F (line z w a)) (x (t-a*c)) →
      score f (t-a*c) (line z w a) ≤ score f t z := by
  have hp := (line_rate z w).continuousAt.norm.eventually
    (lt_mem_nhds (show 0 < ‖line z w 0‖ by rw [line_zero]; exact hz.pos))
  filter_upwards [near_time ht c,hp.filter_mono nhdsWithin_le_nhds] with a ha he
  intro hc
  obtain ⟨_,_,hw⟩ := h _ ha
  simp only [score,hz.value,sub_self,sub_nonpos]
  exact hw.bounds he hc

omit [T2Space M] in
lemma front.stationary (h : front T F x f u R) (hu : 0 < u)
    (hx : T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (ht : t ∈ Ioo u 1) (hz : Outermost T F x f t z) :
    touch T F x (fun _ => 0) t z := by
  refine ⟨hz.pos,hz.reaches,hz.ne,fun w c hc => ?_⟩
  filter_upwards [h.contact ht hz w c,near_time ht c,self_mem_nhdsWithin] with a h₁ h₂ h₃
  intro ha
  have he := h₁ ha
  have hm := h.mono hu hx h₂ ht (sub_le_self _ (mul_nonneg (le_of_lt (show 0 < a from h₃)) hc))
  unfold score at *
  linarith

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
