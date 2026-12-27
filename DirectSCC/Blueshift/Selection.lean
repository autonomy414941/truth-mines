module

public import DirectSCC.Blueshift.Visible
public import DirectSCC.Blueshift.Contact
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Selecting a genuine farthest emitter without differentiating its position -/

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


variable {B : ℝ → ℝ} {l r R : ℝ}
omit [T2Space M] in
lemma touched (hh : IsMaxOn (fun y : ℝ × Vec3 => score B y.1 y.2) (visible T F x s t R) (l,z))
    (h1 : s < l) (h2 : l ≤ t) (h3 : R < ‖z‖) (h4 : 0 < ‖z‖) (h5 : T.Causal (F z) (x l))
    (h6 : F z ≠ x l) : touch T F x B l z := by
  refine ⟨h4,h5,h6,fun w c hc => ?_⟩
  have ht : ContinuousAt (fun a : ℝ => l-a*c) 0 := by fun_prop
  have ha := ht.eventually (lt_mem_nhds (show s < l - 0*c by simpa using h1))
  have hb := (line_rate z w).continuousAt.norm.eventually
    (lt_mem_nhds (show R < ‖line z w 0‖ by rwa [line_zero]))
  filter_upwards [self_mem_nhdsWithin,ha.filter_mono nhdsWithin_le_nhds,
    hb.filter_mono nhdsWithin_le_nhds] with a hp he hf
  intro hv
  have hl := (sub_le_self l (mul_nonneg (le_of_lt (show 0 < a from hp)) hc)).trans h2
  apply isMaxOn_iff.mp hh (l-a*c,line z w a)
  exact (show (l-a*c,line z w a) ∈ visible T F x s t R from ⟨⟨he.le,hl⟩,hf.le,hv⟩)

omit [T2Space M] in
lemma far_score {C : ℝ} (h : ∀ l ∈ Icc s t, 0 ≤ B l ∧ B l ≤ C)
    (hc : IsCompact (visible T F x s t R)) (hR : 0 < R)
    (hB : ContinuousOn B (Icc s t))
    (hlarge : R^2 * Real.exp C < ‖w‖^2)
    (hw : (t,w) ∈ visible T F x s t R) :
    ∃ l z, (l,z) ∈ visible T F x s t R ∧ R < ‖z‖ ∧
      IsMaxOn (fun y : ℝ × Vec3 => score B y.1 y.2) (visible T F x s t R) (l,z) := by
  have hf : ContinuousOn (fun p : ℝ × Vec3 => score B p.1 p.2) (visible T F x s t R) := by
    have ht := hB.comp (show Continuous (Prod.fst : ℝ × Vec3 → ℝ) from continuous_fst).continuousOn (show MapsTo Prod.fst
      (visible T F x s t R) (Icc s t) from fun _ hp => hp.1)
    exact (((show Continuous (Prod.snd : ℝ × Vec3 → Vec3) from continuous_snd).norm.pow 2).continuousOn.log fun _ hp =>
      (sq_pos_of_pos (hR.trans_le hp.2.1)).ne').sub ht
  obtain ⟨⟨l,z⟩,hz,hm⟩ := hc.exists_isMaxOn ⟨_,hw⟩ hf
  refine ⟨l,z,hz,?_,hm⟩
  have hn : Real.log (‖w‖^2) - B t ≤ Real.log (‖z‖^2) - B l := isMaxOn_iff.mp hm (t,w) hw
  have h0 := (h l hz.1).1
  have hC := (h t hw.1).2
  have hp := Real.log_lt_log (mul_pos (sq_pos_of_pos hR) (Real.exp_pos C)) hlarge
  rw [Real.log_mul (sq_pos_of_pos hR).ne' (Real.exp_pos C).ne',Real.log_exp] at hp
  have he : Real.log (R^2) < Real.log (‖z‖^2) := by linarith
  by_contra! hl
  exact he.not_ge (Real.log_le_log (sq_pos_of_pos (hR.trans_le hz.2.1))
    (pow_le_pow_left₀ (norm_nonneg _) hl 2))

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
