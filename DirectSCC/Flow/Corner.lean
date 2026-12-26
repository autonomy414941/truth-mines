module

public import DirectSCC.Flow.Wronskian

/-! # Rigidity where two maximizing radial segments meet -/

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

variable {ξ η : TangentBundle 𝓘(ℝ,E) M} {a b : ℝ}

lemma initial_bound (h : g.Optimal ξ) (ht : t ∈ Ioc (0:ℝ) 1)
    (P : g.T.CausalChainWithin univ ξ.1 (g.geo ξ t)) : P.length ≤ t * g.len ξ := by
  rcases ht.2.eq_or_lt with rfl | lt
  · simpa using h.upper P
  · exact g.prefix_bound h ⟨ht.1,lt⟩ P

lemma crossing_length (h : g.Optimal ξ) (h' : g.Optimal η)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (h0 : ξ.1 = η.1) (he : g.geo ξ a = g.geo η b) :
    a * g.len ξ ≤ b * g.len η := by
  obtain ⟨P,hp⟩ := g.path h.future (g.time0 _) (g.opt_times h ⟨ha.1.le,ha.2⟩) ha.1
    ((g.base_eq ξ).trans h0) he
  have hu := g.initial_bound h' hb P
  rwa [hp,sub_zero] at hu

lemma aligned (h : g.Optimal ξ) (h' : g.Optimal η)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (h0 : ξ.1 = η.1) (he : g.geo ξ a = g.geo η b) :
    ∃ c : ℝ, 0 < c ∧ g.U ξ a = c • g.U η b := by
  have ha' : a ∈ Ioc (0:ℝ) 1 := ⟨ha.1,ha.2.le⟩
  have hl := g.crossing_length h h' ha' hb h0 he
  have ua := g.opt_times h (Ioo_subset_Icc_self ha)
  have ub := g.opt_times h' ⟨hb.1.le,hb.2⟩
  let P := g.piece (g.time0 η) ub hb.1
  let Q := g.piece ua h.one ha.2
  let C : SmoothCurvePiece I₀ ξ.1 (g.geo ξ a) :=
    ⟨0,b,hb.1,g.geo η,(g.base_eq η).trans h0.symm,he.symm,P.smooth⟩
  have hc : C.IsFutureCausal g.T := g.piece_causal h'.future (g.time0 η) ub hb.1
  have hm : ∀ L : g.T.CausalChainWithin univ ξ.1 (g.geo ξ 1),
      L.length ≤ C.properTime g.G + Q.properTime g.G := by
    intro L
    change _ ≤ P.properTime g.G + Q.properTime g.G
    rw [g.piece_length,g.piece_length]
    linarith only [h.upper L,hl]
  exact maximizing_junction_tangents g.reg g.met g.tor C Q hc
    (g.piece_causal h.future ua h.one ha.2) hm

lemma speed_at (ht : t ∈ g.times ξ) :
    speed (g.form ξ t) (g.U ξ t) = g.len ξ :=
  congrArg (fun r => Real.sqrt (-r)) (geodesic_energy g.D g.reg g.met ξ ht)

lemma aligned_scale (h : g.Optimal ξ) (h' : g.Optimal η)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (h0 : ξ.1 = η.1) (he : g.geo ξ a = g.geo η b) :
    a • g.U ξ a = b • g.U η b := by
  obtain ⟨c,hc,hu⟩ := g.aligned h h' ha hb h0 he
  have ha' : a ∈ Ioc (0:ℝ) 1 := ⟨ha.1,ha.2.le⟩
  have hl := le_antisymm (g.crossing_length h h' ha' hb h0 he)
    (g.crossing_length h' h hb ha' h0.symm he.symm)
  let A : M → Form E := fun q => g.G.form q
  have hy : g.form ξ a = g.form η b := congrArg A he
  have hp : g.len ξ = c * g.len η := by
    rw [←g.speed_at (g.opt_times h (Ioo_subset_Icc_self ha)),hu,hy,
      speed_scale,abs_of_pos hc,g.speed_at (g.opt_times h' ⟨hb.1.le,hb.2⟩)]
  rw [hp,← mul_assoc] at hl
  have hz : 0 < g.len η := speed_gt (E := E) h'.future.1
  rw [hu,smul_smul,mul_right_cancel₀ hz.ne' hl]

lemma scale_flow (ht : t ∈ g.times ξ) :
    (1:ℝ) ∈ g.times (scaleVector t ξ) ∧
    g.phase 1 (scaleVector t ξ) = scaleVector t (g.phase t ξ) := by
  simpa only [mul_one] using rescale_forward g.D g.reg t ξ (t := 1) (by rwa [mul_one])

lemma same_vector (h : g.Optimal ξ) (h' : g.Optimal η)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (h0 : ξ.1 = η.1) (he : g.geo ξ a = g.geo η b) :
    a • (ξ.2 : E) = b • (η.2 : E) := by
  have hu := g.aligned_scale h h' ha hb h0 he
  have ua := g.opt_times h (Ioo_subset_Icc_self ha)
  have ub := g.opt_times h' ⟨hb.1.le,hb.2⟩
  unfold U at hu
  rw [g.rate_eq ua,g.rate_eq ub] at hu
  have ea := g.scale_flow ua
  have eb := g.scale_flow ub
  have eq : g.phase 1 (scaleVector a ξ) = g.phase 1 (scaleVector b η) := by
    rw [ea.2,eb.2]
    exact TotalSpace.ext he (heq_of_eq hu)
  let F := maximalGeodesicFlow g.D g.reg
  have e : scaleVector a ξ = scaleVector b η :=
    (F.inverse_value ea.1).2.symm.trans
      ((congrArg (F.flow (-1)) eq).trans (F.inverse_value eb.1).2)
  exact congrArg (fun z : TM => (z.2 : E)) e

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
