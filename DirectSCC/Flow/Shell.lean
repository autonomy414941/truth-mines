module

public import DirectSCC.Flow.Packing

/-! # Delay, time diameter and available four-volume -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open MeasureTheory ManifoldDivergence
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
local notation "X" => EuclideanSpace ℝ (Fin 4)
local notation "I₀" => 𝓘(ℝ,X)
namespace Geometry
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace X M] [IsManifold I₀ ∞ M]
  [MeasurableSpace M] [BorelSpace M] (g : Geometry X M)
variable {c d : OpenPartialHomeomorph M X} {s : Set M} {ν : Measure M}

variable [SecondCountableTopology M] {p : M} {P Q : Set M} {L W : ℝ}

theorem shell_volume (hν : g.IsVolume ν) (hv : g.RicciFlat) (h : g.GH)
    (hq : IsClosed Q) (hl0 : 0 < L) (hw0 : 0 ≤ W)
    (hl : ∀ q ∈ Q, L ≤ g.dist p q) (hw : ∀ x ∈ Q, ∀ y ∈ Q, g.dist x y ≤ W)
    (hi : ∀ s ∈ Ioc (0:ℝ) 1, g.slice p Q s ⊆ P)
    (hP : ν P ≠ ⊤) :
    (ν Q).toReal ≤ (1 - (L/(L+W)) ^ 4) * (ν P).toReal := by
  let r := L/(L+W)
  have hw' := add_pos_of_pos_of_nonneg hl0 hw0
  have hr : 0 < r := div_pos hl0 hw'
  have hr' : r ≤ 1 := (div_le_one hw').mpr (le_add_of_nonneg_right hw0)
  let F := fun a : ℝ => (1-a ^ 4) * (ν P).toReal
  have hF : Continuous F := (continuous_const.sub (continuous_id.pow 4)).mul continuous_const
  have ht : Tendsto F (𝓝[<] r) (𝓝 (F r)) := hF.continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with a ha ha'
  have hu : a ∈ Ioo (0:ℝ) 1 := ⟨ha',lt_of_lt_of_le ha hr'⟩
  have h1 := g.packing hν hv h hq hl0 hw0 hl hw hi hu ((lt_div_iff₀ hw').mp ha)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP) h1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ hu.1.le hu.2.le))] at h2
  exact h2

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
lemma slice_subset (hi : ∀ x, g.T.Causal p x → (∃ q ∈ Q, g.T.Causal x q) → x ∈ P)
    (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : g.slice p Q s ⊆ P := by
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  let x : TangentBundle I₀ M := TotalSpace.mk' X p v
  have hu := g.opt_times hv.1 (Ioc_subset_Icc_self hs)
  have hc {a b : ℝ} (ha : a ∈ g.times x) (hb : b ∈ g.times x) (h : a ≤ b) :=
    GeodesicFlow.geodesic_causal_between g.D g.reg g.T g.met x hv.1.future.causal hv.1.future.ne_zero ha hb h
  have hl := hc (g.time0 x) hu hs.1.le
  change g.T.Causal (g.geo x 0) (g.geo x s) at hl
  rw [g.base_eq] at hl
  have he : g.exp p (s • v) = g.geo x s := (g.line hu).2
  change g.exp p (s • v) ∈ P
  rw [he]
  exact hi _ hl ⟨g.exp p v,hv.2,hc hu hv.1.one hs.2⟩

lemma shell_factor (hl0 : 0 < L) (hw0 : 0 ≤ W) :
    L * (1 - (L/(L+W)) ^ 4) ≤ 4 * W := by
  have h := add_pos_of_pos_of_nonneg hl0 hw0
  have h1 : 1 - (L/(L+W)) ^ 4 =
      W/(L+W) * (1 + L/(L+W) + (L/(L+W))^2 + (L/(L+W))^3) := by
    field_simp
    ring
  have h0 : 0 ≤ L/(L+W) := (div_pos hl0 h).le
  have he : L/(L+W) ≤ 1 := (div_le_one h).mpr (le_add_of_nonneg_right hw0)
  have hu : 1 + L/(L+W) + (L/(L+W))^2 + (L/(L+W))^3 ≤ 4 := by
    linarith only [he,show (L/(L+W))^2 ≤ 1 from pow_le_one₀ h0 he,
      show (L/(L+W))^3 ≤ 1 from pow_le_one₀ h0 he]
  rw [h1,←mul_assoc,show L * (W/(L+W)) = W * (L/(L+W)) by ring]
  calc
    _ ≤ W * (L/(L+W)) * 4 :=
      mul_le_mul_of_nonneg_left hu (mul_nonneg hw0 h0)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left he hw0]

theorem volume_delay (hν : g.IsVolume ν) (hv : g.RicciFlat) (h : g.GH)
    (hq : IsClosed Q) (hl0 : 0 < L) (hw0 : 0 ≤ W)
    (hl : ∀ q ∈ Q, L ≤ g.dist p q) (hw : ∀ x ∈ Q, ∀ y ∈ Q, g.dist x y ≤ W)
    (hi : ∀ x, g.T.Causal p x → (∃ q ∈ Q, g.T.Causal x q) → x ∈ P)
    (hP : ν P ≠ ⊤) :
    L * (ν Q).toReal ≤ 4 * W * (ν P).toReal := by
  have h1 := g.shell_volume hν hv h hq hl0 hw0 hl hw (g.slice_subset hi) hP
  refine (mul_le_mul_of_nonneg_left h1 hl0.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (shell_factor hl0 hw0) ENNReal.toReal_nonneg

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
