module

public import DirectSCC.Blueshift.Spectrum
public import DirectSCC.Blueshift.Frozen

/-! # Normalized optical gain at any outermost null emitter -/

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

open MeasureTheory
open scoped ENNReal

variable {m' : SpacelikeMarking g.G Vec3 S}
  (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData g.G g.T m')
  (i : Fin E.numEnds) {u R : ℝ} {f : ℝ → ℝ}

def carrier (g : Geometry Vec4 M) (F : Vec3 → M) (x : ℝ → M)
    (t : ℝ) (z : Vec3) (k : Vec4) : Prop :=
  (∀ y, g.T.Causal (F y) (x t) → ‖y‖ ≤ ‖z‖) ∧ F z ≠ x t ∧ nullSignal g F x t z k

def gain (g : Geometry Vec4 M) (m : SpacelikeMarking g.G Vec3 S)
    (i : Fin E.numEnds) (x : ℝ → M) (t : ℝ) (z : Vec3) (k : Vec4) : ℝ :=
  let F := position E m i
  reception g F x t z k / (powerAt g.G (F z) (emitter E m i z) k * ‖z‖)

omit [SecondCountableTopology M] [ConnectedSpace M] in
lemma Outermost.alternate (ho : Outermost g.T F x f t w)
    (hc : carrier g F x t z k) : Outermost g.T F x f t z := by
  have he : g.T.Causal (F z) (x t) := by
    have hs := hc.2.2
    have hr := geodesic_causal_between g.D g.reg g.T g.met (ray F z k) hs.1.1 hs.1.2
      (g.time0 _) hs.2.1 zero_le_one
    change g.T.Causal (g.geo (ray F z k) 0) (g.geo (ray F z k) 1) at hr
    rw [g.base_eq,hs.2.2.2] at hr
    exact hr
  have heq := le_antisymm (ho.best z he) (hc.1 w ho.reaches)
  exact ⟨by rw [heq];exact ho.pos,he,hc.2.1,by rw [heq,ho.value],hc.1⟩

omit [T2Space S] [SecondCountableTopology M] [ConnectedSpace M] in
theorem Spectrum.large (h : Spectrum g m' i x f u R)
    (hs : s ∈ Ioo u 1) (H : ℝ → ℝ)
    (hb : ∀ᵐ t ∂volume.restrict (Ioo s 1), ∃ z k,
      carrier g (position E m' i) x t z k ∧ gain g m' i x t z k ≤ H t) :
    (∫⁻ t in Ioo s 1, ENNReal.ofReal (H t)) = ⊤ := by
  have hi : Ioo s 1 ⊆ Ioo u 1 := Ioo_subset_Ioo hs.1.le le_rfl
  have hm : ∀ᵐ t ∂volume.restrict (Ioo s 1), ENNReal.ofReal (deriv f t) ≤
      ENNReal.ofReal 4 * ENNReal.ofReal (H t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hi h.law,hb] with t ht ha he
    obtain ⟨w,_,hw⟩ := h.outer t (hi ht)
    obtain ⟨z,k,hc,hk⟩ := he
    have ho := hw.alternate hc
    obtain ⟨⟨_,hp,_,_,hq⟩,_⟩ := (ha z ho).2 k hc.2.2
    have hj := (div_le_iff₀ (mul_pos hp ho.pos)).mp hk
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_mul_le_mul_right _ (mul_pos hp ho.pos)
    linarith only [hj,hq]
  have he := lintegral_mono_ae hm
  rw [h.divergence s hs,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at he
  exact (ENNReal.mul_eq_top.mp (top_unique he)).resolve_right
    (fun h' => ENNReal.ofReal_ne_top h'.1) |>.2

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
