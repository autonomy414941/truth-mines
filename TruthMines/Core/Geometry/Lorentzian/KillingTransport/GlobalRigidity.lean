module

public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.LocalUniqueness
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Connected.Clopen
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Global first-jet rigidity of Killing fields

The zero set of the joint value and covariant first derivative is
locally open by the determined Killing system and closed by continuity
in the actual tangent trivializations. Connectedness gives global
uniqueness, without assuming a geodesic exponential map.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.KillingTransport
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- A genuine smooth Killing field on a connected smooth pseudo-Riemannian
manifold is zero everywhere if its value and covariant first derivative
vanish at one point. -/
theorem killing_zero_of_first_jet [PreconnectedSpace M]
    (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (K : Field) (hK : CMDiff ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K univ)
    (p : M) (h₀ : K p = 0) (h₁ : D K p = 0) :
    K = 0 := by
  classical
  let Z := {q : M | K q = 0 ∧ D K q = 0}
  let b := Module.finBasis ℝ E
  have hok : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    let c := chartAt E q
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas q
    have hq' : q ∈ c.source := mem_chart_source E q
    have uk : g.IsIntrinsicKillingOn K c.source :=
      ⟨fun r _ => hk.1 r (mem_univ _), fun r _ => hk.2 r (mem_univ _)⟩
    exact locally_zero_of_zero_jet c b hc g D hreg hg ht K hK.contMDiffOn uk
      hq' hq.1 hq.2
  have hclosed : IsClosed Z := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro q hq
    let c := chartAt E q
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas q
    have hq' : q ∈ c.source := mem_chart_source E q
    have hneq : jetState c b D K q ≠ 0 := by
      intro h
      exact hq ((jetState_zero_iff c b hc D K hq').mp h)
    have hnear := (jetState_continuousAt c b hc D hreg K hK.contMDiffOn hq').eventually_ne hneq
    filter_upwards [hnear,c.open_source.mem_nhds hq'] with r hr hs
    exact fun hz => hr ((jetState_zero_iff c b hc D K hs).mpr hz)
  have all : Z = univ := (IsClopen.eq_univ ⟨hclosed,hok⟩ ⟨p,h₀,h₁⟩)
  funext q
  have hq : q ∈ Z := all ▸ mem_univ q
  exact hq.1

/-- The vector space of smooth solutions to the actual intrinsic Killing
equation, expressed using the equivalent deformation equation. -/
def killingSubmodule (g : PseudoRiemannianMetric I₀ M) (D : Conn) : Submodule ℝ Field where
  carrier := {K | CMDiff ∞ (T% K) ∧ ∀ p, g.deformation D K p = 0}
  zero_mem' := by
    refine ⟨contMDiff_zeroSection ℝ (TangentSpace I₀ : M → Type _), ?_⟩
    intro p
    rw [PseudoRiemannianMetric.deformation,D.isCovariantDerivativeOnUniv.zero]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply,map_zero,zero_add]
  add_mem' := by
    rintro K L ⟨hK,eK⟩ ⟨hL,eL⟩
    refine ⟨ContMDiff.add_section hK hL, ?_⟩
    intro p
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have e₁ := DFunLike.congr_fun (DFunLike.congr_fun (eK p) u) v
    have e₂ := DFunLike.congr_fun (DFunLike.congr_fun (eL p) u) v
    simp only [PseudoRiemannianMetric.deformation, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply] at e₁ e₂ ⊢
    rw [D.isCovariantDerivativeOnUniv.add (hK.contMDiffAt.mdifferentiableAt (by simp))
      (hL.contMDiffAt.mdifferentiableAt (by simp))]
    simp only [add_apply,map_add]
    linarith
  smul_mem' := by
    rintro a K ⟨hK,eK⟩
    refine ⟨ContMDiff.const_smul_section hK, ?_⟩
    intro p
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have e₁ := DFunLike.congr_fun (DFunLike.congr_fun (eK p) u) v
    simp only [PseudoRiemannianMetric.deformation, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply] at e₁ ⊢
    rw [D.isCovariantDerivativeOnUniv.smul_const a (hK.contMDiffAt.mdifferentiableAt (by simp))]
    simp only [smul_apply,map_smul,smul_eq_mul]
    rw [← mul_add,e₁,mul_zero]

/-- The above submodule contains exactly the smooth fields which satisfy
the existing intrinsic Killing predicate everywhere. -/
theorem mem_killingSubmodule_iff (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hg : g.Compatible D) (ht : D.torsion = 0) (K : Field) :
    K ∈ killingSubmodule g D ↔ CMDiff ∞ (T% K) ∧ g.IsIntrinsicKillingOn K univ := by
  constructor
  · rintro ⟨sm,defeq⟩
    have h := (g.isIntrinsicKillingOn_iff_deformation D hg ht K univ
      (fun p _ => sm.contMDiffAt.mdifferentiableAt (by simp))).mpr (fun p _ => defeq p)
    exact ⟨sm,h⟩
  · rintro ⟨sm,h⟩
    have e := (g.isIntrinsicKillingOn_iff_deformation D hg ht K univ
      (fun p _ => sm.contMDiffAt.mdifferentiableAt (by simp))).mp h
    exact ⟨sm,fun p => e p (mem_univ _)⟩

/-- Two smooth genuine Killing fields on a connected manifold agreeing in
value and first covariant derivative at one point agree globally. -/
theorem killing_eq_of_first_jet [PreconnectedSpace M]
    (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (K L : Field) (hK : CMDiff ∞ (T% K)) (hL : CMDiff ∞ (T% L))
    (hk : g.IsIntrinsicKillingOn K univ) (hl : g.IsIntrinsicKillingOn L univ)
    (p : M) (e₀ : K p = L p) (e₁ : D K p = D L p) : K = L := by
  have k := (mem_killingSubmodule_iff g D hg ht K).mpr ⟨hK,hk⟩
  have l := (mem_killingSubmodule_iff g D hg ht L).mpr ⟨hL,hl⟩
  have kl := (mem_killingSubmodule_iff g D hg ht (K-L)).mp ((killingSubmodule g D).sub_mem k l)
  have z₀ : (K-L) p = 0 := sub_eq_zero.mpr e₀
  have dL : MDiffAt (T% L) p := hL.contMDiffAt.mdifferentiableAt (by simp)
  have dnL : MDiffAt (T% (-L)) p := by
    simpa using (ContMDiffAt.const_smul_section (a := (-1 : ℝ)) (hL.contMDiffAt (x := p))).mdifferentiableAt (by simp)
  have z₁ : D (K-L) p = 0 := by
    rw [sub_eq_add_neg,D.isCovariantDerivativeOnUniv.add (hK.contMDiffAt.mdifferentiableAt (by simp)) dnL]
    rw [← neg_one_smul ℝ L,D.isCovariantDerivativeOnUniv.smul_const (-1) dL,e₁]
    simp
  exact sub_eq_zero.mp (killing_zero_of_first_jet g D hreg hg ht (K-L) kl.1 kl.2 p z₀ z₁)

end TruthMines.Core.Geometry.Lorentzian.KillingTransport
