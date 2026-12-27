module

public import DirectSCC.Blueshift.Split

/-! # Recovering uniform observer control from the actual all-order end condition -/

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

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S]
  [IsManifold 𝓘(ℝ,Vec3) ∞ S] {E : AsymptoticallyFlatStructure3 S}
  {d : AsymptoticallyFlatVacuumData3 E} {m : SpacelikeMarking G Vec3 S}
variable [SecondCountableTopology M] [ConnectedSpace M]

abbrev position (E : AsymptoticallyFlatStructure3 S) (m : SpacelikeMarking G Vec3 S)
    (i : Fin E.numEnds) := m.map ∘ (E.endChart i).symm

abbrev emitter (E : AsymptoticallyFlatStructure3 S) (m : SpacelikeMarking G Vec3 S)
    (i : Fin E.numEnds) (y : Vec3) : Vec4 := m.normal ((E.endChart i).symm y)

variable (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData G T m)
  (i : Fin E.numEnds)

omit [SecondCountableTopology M] [ConnectedSpace M] [T2Space M] [T2Space S] in
lemma in_chart (hz : E.R₀+1 ≤ ‖z‖) : z ∈ (E.endChart i).target := by
  rw [E.endChart_target]
  exact lt_of_lt_of_le (lt_add_one _) hz

def uniformFar (d : AsymptoticallyFlatVacuumData3 E) (i : Fin E.numEnds) (R : ℝ) : Prop :=
  E.R₀ + 1 ≤ R ∧ ∀ y : Vec3, R ≤ ‖y‖ →
    ‖chartBilin3 (E.endChart i) d.metric.form y - euclidBilin3‖ ≤ 1 / 2

omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] in
lemma end_regular (d : AsymptoticallyFlatVacuumData3 E) (i : Fin E.numEnds) :
    ∃ R, uniformFar d i R := by
  obtain ⟨C,_,hc⟩ := d.end_decay i 0
  refine ⟨max (E.R₀+1) (2*C),le_max_left _ _,fun y hy => ?_⟩
  obtain ⟨hy',hle⟩ := max_le_iff.mp hy
  have hp := E.hR₀_pos
  have hh := (hc y hy').1
  simp only [norm_iteratedFDeriv_zero,zero_add,pow_one] at hh
  apply le_of_mul_le_mul_left _ (show 0 < ‖y‖ by linarith)
  linarith

lemma lower_bilinear (A : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ) (h : ‖A - euclidBilin3‖ ≤ 1/2)
    (w : Vec3) : ‖w‖^2 ≤ 4 * A w w := by
  have hf := (A-euclidBilin3).le_opNorm₂ w w
  have hr : euclidBilin3 w w = ‖w‖^2 := by
    rw [euclidBilin3,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  simp only [sub_apply,hr,Real.norm_eq_abs] at hf
  have hl := (neg_le_abs _).trans hf
  have hm := mul_le_mul_of_nonneg_right h (sq_nonneg ‖w‖)
  nlinarith [sq_nonneg ‖w‖]

include D in
theorem end_frame {R : ℝ} (hb : uniformFar d i R) (hz : R ≤ ‖z‖) :
    Frame T (position E m i) z (emitter E m i z) := by
  have hp := contMDiffAt_symm_of_mem_maximalAtlas (E.endChart_mem i) (in_chart i (hb.1.trans hz))
  have hf := m.embedded.contMDiff.contMDiffAt (x := (E.endChart i).symm z)
  have he := mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
  refine ⟨hf.comp _ hp,m.unit _,D.future_normal _,?_,?_⟩
  · intro w
    unfold position
    rw [he]
    exact m.orth _ _
  · intro w
    have hs := lower_bilinear _ (hb.2 z hz) w
    let v := mfderiv I₃ I₃ (E.endChart i).symm z w
    change ‖w‖ ^ 2 ≤ 4 * d.metric.form ((E.endChart i).symm z) v v at hs
    unfold position
    rw [he]
    rw [←D.induced_metric_eq] at hs
    exact hs

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
