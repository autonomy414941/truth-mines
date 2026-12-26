module

public import DirectSCC.Flow.Rays

/-! # Separation of contractions of targets of bounded time diameter -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

namespace Geometry
variable (g : Geometry E M) {p : M} {v w : E} {s t r : ℝ}

variable {a b L W : ℝ} {Q : Set M}

lemma at_meeting (hv : v ∈ g.rays p Q) (hw : w ∈ g.rays p Q)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : g.exp p (a • v) = g.exp p (b • w)) :
    a • v = b • w := by
  exact g.same_vector hv.1 hw.1 ha hb rfl
    ((g.line (g.opt_times hv.1 (Ioo_subset_Icc_self ha))).2.symm.trans
      (he.trans (g.line (g.opt_times hw.1 ⟨hb.1.le,hb.2⟩)).2))

lemma meeting_time (hv : v ∈ g.rays p Q) (hw : w ∈ g.rays p Q)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : g.exp p (a • v) = g.exp p (b • w)) :
    a * speed (E := E) (g.G.form p) v = b * speed (E := E) (g.G.form p) w := by
  have hh := congrArg (speed (E := E) (g.G.form p)) (g.at_meeting hv hw ha hb he)
  rwa [speed_scale,speed_scale,abs_of_pos ha.1,abs_of_pos hb.1] at hh

lemma segments_apart (h : g.GH) (hv : v ∈ g.rays p Q) (hw : w ∈ g.rays p Q)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) (hab : a < b)
    (he : g.exp p (a • v) = g.exp p (b • w)) :
    (b-a)*g.dist p (g.exp p w) ≤ a*g.dist (g.exp p w) (g.exp p v) := by
  let x : TM := TotalSpace.mk' E p v
  have hr : a / b ∈ Ioo (0:ℝ) 1 := ⟨div_pos ha.1 hb.1,(div_lt_one hb.1).mpr hab⟩
  have hxr := g.opt_times hv.1 (Ioo_subset_Icc_self hr)
  have hu : (a/b) • v = w := by
    rw [div_eq_inv_mul, mul_smul,g.at_meeting hv hw ha hb he,inv_smul_smul₀ hb.1.ne']
  have hq : g.geo x (a/b) = g.exp p w := by
    refine (g.line hxr).2.symm.trans ?_
    exact congrArg (g.exp p) hu
  obtain ⟨P,hp⟩ := g.path hv.1.future hxr hv.1.one hr.2 hq
    (show g.geo x 1 = g.exp p v from rfl)
  have h0 := g.chain_le_dist h P
  rw [hp] at h0
  have hl : g.dist p (g.exp p w) = speed (E := E) (g.G.form p) w :=
    g.optimal_dist h hw.1
  rw [hl]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h0 ha.1.le)
  let A : Form E := g.G.form p
  change (b-a) * speed A w = a * ((1-a/b) * speed A v)
  have h1 := g.meeting_time hv hw ha hb he
  calc
    _ = (1-a/b) * (b * speed A w) := by field_simp [hb.1.ne']
    _ = _ := by rw [← h1]; ring

lemma slices_disjoint (h : g.GH)
    (hl : ∀ q ∈ Q, L ≤ g.dist p q) (hw : ∀ x ∈ Q, ∀ y ∈ Q, g.dist x y ≤ W)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) (hab : a < b)
    (hsep : a * (L+W) < b * L) : Disjoint (g.slice p Q a) (g.slice p Q b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩ ⟨_,⟨w,hw',rfl⟩,he⟩
  have h1 := g.segments_apart h hv hw' ⟨ha.1,hab.trans_le hb.2⟩ hb hab he.symm
  have h2 := mul_le_mul_of_nonneg_left (hl _ hw'.2) (sub_nonneg.mpr hab.le)
  have h3 := mul_le_mul_of_nonneg_left (hw _ hw'.2 _ hv.2) ha.1.le
  linarith only [h1,h2,h3,hsep]

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
