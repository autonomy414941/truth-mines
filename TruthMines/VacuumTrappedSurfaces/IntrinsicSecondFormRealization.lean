module

public import TruthMines.VacuumTrappedSurfaces.EmbeddedInitialForms
public import TruthMines.Core.Geometry.Lorentzian.SecondFundamentalForm
import TruthMines.Core.Geometry.Lorentzian.ChartCurvature

/-!
# Realizing the signed second fundamental form from genuine adapted chart data

The normal covariant derivative formula removes the dependence on an
ambient extension of the tangential test field. Thus the values already
computed by the local Cauchy construction on a coordinate frame imply
the standard intrinsic statement, with all smooth extensions quantified.
-/
@[expose] public section
noncomputable section
open Set Filter Finset Bundle
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness

namespace TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
set_option autoImplicit false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S M : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M] {G : LorentzianMetric I₄ M}

/-- Expansion in the genuine spatial tangent basis of any smooth chart. -/
theorem spatial_frame_span (u : OpenPartialHomeomorph S Vec3) (hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {p : S} (hp : p ∈ u.source) (v : TangentSpace I₃ p) :
    ∃ cs : Fin 3 → ℝ, v = ∑ i, cs i • AtlasChart.field u (basisVec3 i) p := by
  obtain ⟨b,hb,_⟩ := AtlasChart.tangentBasis_of_chart (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis u hu hp
  refine ⟨fun i => b.repr v i,?_⟩
  have frame (i : Fin 3) : b i = AtlasChart.field u (basisVec3 i) p := by
    rw [hb]
    change AtlasChart.field u ((EuclideanSpace.basisFun (Fin 3) ℝ) i) p = _
    rw [EuclideanSpace.basisFun_apply]; rfl
  simpa only [frame] using (b.sum_repr v).symm

/-- The pointwise frame values computed in adapted chart Cauchy existence
suffice for the full intrinsic signed fundamental form. No condition on an
arbitrary test extension is passed in as a coordinate-data hypothesis. -/
theorem SpacelikeMarking.hasSecondForm_of_adapted_frames (m : SpacelikeMarking G S)
    (K : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (frames : ∀ p : S, ∃ (u : OpenPartialHomeomorph S Vec3) (a : OpenPartialHomeomorph M Vec4) (O : Set Vec3),
      u ∈ IsManifold.maximalAtlas I₃ ∞ S ∧ p ∈ u.source ∧ u p ∈ O ∧ m.Adapted u a O ∧
      ∀ D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
        G.toPseudoRiemannianMetric.Compatible D → D.torsion = 0 → ∀ i j : Fin 3,
        G.form (m.map p) (m.normal p)
          (D (AtlasChart.field a (basisVec4 j.succ)) (m.map p)
            (AtlasChart.field a (basisVec4 i.succ) (m.map p))) =
          K p (AtlasChart.field u (basisVec3 i) p) (AtlasChart.field u (basisVec3 j) p)) :
    m.HasSecondForm K := by
  intro D compatible torsion p v W Y _ sy along
  obtain ⟨u,a,O,hu,pu,po,ad,coeff⟩ := frames p
  let X (i : Fin 3) := AtlasChart.field u (basisVec3 i)
  let Z (i : Fin 3) := AtlasChart.field a (basisVec4 i.succ)
  let N := AtlasChart.field a (basisVec4 0)
  let L := mfderiv I₃ I₄ m.map p
  let x := m.map p
  have here := ad.ident (u p) po
  rw [u.left_inv pu] at here
  have nearO : ∀ᶠ q in 𝓝 p, u q ∈ O :=
    (contMDiffAt_of_mem_maximalAtlas hu pu).continuousAt.tendsto (ad.spatial.mem_nhds po)
  have hn : ∀ᶠ q in 𝓝 p, N (m.map q) = m.normal q := by
    filter_upwards [u.open_source.mem_nhds pu,nearO] with q qu qo
    have idq := ad.ident (u q) qo
    rw [u.left_inv qu] at idq
    apply (AtlasConnection.mvfderiv_chart_isInvertible a ad.atlas idq.2.1).injective
    exact (AtlasChart.push_field a ad.atlas _ idq.2.1).trans idq.2.2.2.symm
  have hz (j : Fin 3) : ∀ᶠ q in 𝓝 p, Z j (m.map q) = mfderiv I₃ I₄ m.map q (X j q) := by
    filter_upwards [u.open_source.mem_nhds pu,nearO] with q qu qo
    exact (ad.push_spatial hu qu qo j).symm
  have sn := (AtlasChart.field_smooth a ad.atlas (basisVec4 0) here.2.1).mdifferentiableAt (by simp)
  have onBasis (i j : Fin 3) : G.form x (D N x (L (X i p))) (L (X j p)) = -(K p (X i p) (X j p)) := by
    have normalFormula := m.signed_pairing_eq_normal_derivative D compatible p N (Z j) (X j) sn
      ((AtlasChart.field_smooth a ad.atlas (basisVec4 j.succ) here.2.1).mdifferentiableAt (by simp))
      hn (hz j) (X i p)
    have val := coeff D compatible torsion i j
    rw [←ad.push_spatial hu pu po i] at val
    change G.form x (m.normal p) (D (Z j) x (L (X i p))) = K p (X i p) (X j p) at val
    change G.form x (m.normal p) (D (Z j) x (L (X i p))) =
      -(G.form x (D N x (L (X i p))) (L (X j p))) at normalFormula
    exact (neg_neg _).symm.trans (congrArg Neg.neg (normalFormula.symm.trans val))
  have span (t : TangentSpace I₃ p) : ∃ c : Fin 3 → ℝ, t = ∑ i, c i • X i p :=
    spatial_frame_span u hu pu t
  have calcAll (v w : TangentSpace I₃ p) : G.form x (D N x (L v)) (L w) = -(K p v w) := by
    obtain ⟨cv,ev⟩ := span v
    obtain ⟨cw,ew⟩ := span w
    rw [ev,ew]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
    simp only [onBasis,mul_neg,Finset.sum_neg_distrib]
  exact (m.signed_pairing_eq_normal_derivative D compatible p N Y W sn (sy.mdifferentiableAt (by simp))
    hn along v).trans (by rw [calcAll,neg_neg])

end TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
