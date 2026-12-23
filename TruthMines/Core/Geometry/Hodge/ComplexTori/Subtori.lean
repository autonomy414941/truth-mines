module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Poincare
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Complex derivatives, subtorus inclusions, and compactness criterion on complex tori

This module provides reusable complex-analytic subtorus infrastructure on `ComplexTorus L`:
1. `torus_mfderiv_projection_complex`: the complex manifold derivative `mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V)`
   of the lattice quotient projection `V → ComplexTorus L` is the identity `ContinuousLinearMap.id ℂ V`.
2. `sublatticeTorusHom`: the canonical additive holomorphic closed embedding
   `ComplexTorus (sublattice L U) →+ ComplexTorus L` of an intersection sublattice, together with
   its complex manifold derivative `U.subtypeL`.
3. `isZLattice_of_compactSpace_complexTorus`: a discrete `ℤ`-submodule `K ≤ W` of a
   finite-dimensional real normed space `W` whose quotient `ComplexTorus K = W ⧸ K` is compact
   is necessarily a full period lattice (`IsZLattice ℝ K`).
-/

namespace TruthMines.Core.Geometry.Hodge

@[expose] public section

open scoped Manifold Topology ContDiff
open Set Filter

noncomputable section

section ComplexProjectionDerivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [NormedSpace ℂ V] in
private theorem eventually_eq_add_of_lattice_diff {W : Type*} [TopologicalSpace W]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {s : Set W} (hs : IsOpen s) {f g : W → V}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hL : ∀ x ∈ s, f x - g x ∈ L) {x : W} (hx : x ∈ s) :
    f =ᶠ[𝓝 x] fun y => g y + (f x - g x) := by
  let δ : s → L := fun y => ⟨f y - g y, hL y y.property⟩
  have hδ : Continuous δ := (hf.domRestrict.sub hg.domRestrict).subtype_mk _
  let U : Set s := δ ⁻¹' {δ ⟨x, hx⟩}
  have hU : IsOpen U := (isOpen_discrete _).preimage hδ
  have hU' : IsOpen (Subtype.val '' U : Set W) := hs.isOpenMap_subtype_val _ hU
  have hxU : x ∈ (Subtype.val '' U : Set W) := ⟨⟨x, hx⟩, rfl, rfl⟩
  filter_upwards [hU'.mem_nhds hxU] with y hy
  obtain ⟨y', hy', rfl⟩ := hy
  have hd : f (y' : W) - g (y' : W) = f x - g x := congrArg Subtype.val hy'
  rw [← hd, add_sub_cancel]

/-- In the complex covering atlas `torusChartedSpace L`, the complex manifold derivative
`mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V)` of the quotient projection `V → ComplexTorus L` is the identity
at every point `x : V`. -/
theorem torus_mfderiv_projection_complex (L : Submodule ℤ V) [DiscreteTopology L] (x : V) :
    let _ := torusChartedSpace L
    mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V) (QuotientAddGroup.mk (s := L.toAddSubgroup)) x =
      ContinuousLinearMap.id ℂ V := by
  let _ := torusChartedSpace L
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  let e := chartAt V (p x)
  let U := p ⁻¹' e.source
  have hp : Continuous p := QuotientAddGroup.continuous_mk
  have hU : IsOpen U := e.open_source.preimage hp
  have hx : x ∈ U := mem_chart_source V (p x)
  have hdisp : ∀ y ∈ U, e (p y) - y ∈ L := by
    intro y hy
    change e (p y) - y ∈ L.toAddSubgroup
    apply (QuotientAddGroup.eq_zero_iff _).1
    show p (e (p y) - y) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrFun (torus_chartAt_symm L (p x)) _).symm.trans (e.left_inv hy)
  have hloc := eventually_eq_add_of_lattice_diff (L := L) (g := id) hU
    (e.continuousOn.comp hp.continuousOn (fun _ hy => hy)) continuous_id.continuousOn hdisp hx
  have hd : HasFDerivAt (e ∘ p) (ContinuousLinearMap.id ℂ V) x := by
    apply ((hasFDerivAt_id x).add_const ((e ∘ p) x - x)).congr_of_eventuallyEq
    simpa only [id_eq] using hloc
  apply HasMFDerivAt.mfderiv
  refine ⟨hp.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt,
    OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
    ModelWithCorners.Boundaryless.range_eq_univ]
  exact hd.hasFDerivWithinAt

/-- Complex translations on `ComplexTorus L` are analytic (`ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω`). -/
theorem torus_rightTranslation_analytic (L : Submodule ℤ V) [DiscreteTopology L]
    (t : ComplexTorus L) :
    let _ := torusChartedSpace L
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω (fun q : ComplexTorus L => q + t) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  apply torus_contMDiff_of_analytic_lift L L _ (fun x : V => x + v)
  · exact contDiff_id.add contDiff_const
  · exact fun x => (map_add p x v).symm

end ComplexProjectionDerivative

section SublatticeTorus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

/-- The canonical additive homomorphism `ComplexTorus (sublattice L U) →+ ComplexTorus L`
induced by a complex subspace `U ≤ V`. -/
def sublatticeTorusHom (L : Submodule ℤ V) (U : Submodule ℂ V) :
    ComplexTorus (sublattice L U) →+ ComplexTorus L :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' L.toAddSubgroup).comp U.subtype.toAddMonoidHom)
    (fun _ h => (QuotientAddGroup.eq_zero_iff _).2 h)

@[simp]
theorem sublatticeTorusHom_mk (L : Submodule ℤ V) (U : Submodule ℂ V) (u : U) :
    sublatticeTorusHom L U (QuotientAddGroup.mk u) = QuotientAddGroup.mk (u : V) :=
  rfl

theorem sublatticeTorusHom_injective (L : Submodule ℤ V) (U : Submodule ℂ V) :
    Function.Injective (sublatticeTorusHom L U) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).1
  apply (AddSubgroup.eq_bot_iff_forall _).2
  intro x hx
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  apply (QuotientAddGroup.eq_zero_iff _).2
  change (v : V) ∈ L.toAddSubgroup
  change QuotientAddGroup.mk (s := L.toAddSubgroup) (v : V) = 0 at hx
  exact (QuotientAddGroup.eq_zero_iff (v : V)).1 hx

theorem sublatticeTorusHom_analytic (L : Submodule ℤ V) [DiscreteTopology L]
    (U : Submodule ℂ V) :
    let _ := sublattice_discrete L U
    let _ := torusChartedSpace (sublattice L U)
    let _ := torusChartedSpace L
    ContMDiff 𝓘(ℂ, U) 𝓘(ℂ, V) ω (sublatticeTorusHom L U) := by
  let _ := sublattice_discrete L U
  exact torus_contMDiff_of_lift (sublattice L U) L (sublatticeTorusHom L U) U.subtypeL
    (fun _ => rfl)

theorem sublatticeTorusHom_mfderiv (L : Submodule ℤ V) [DiscreteTopology L]
    (U : Submodule ℂ V) (z : ComplexTorus (sublattice L U)) :
    let _ := sublattice_discrete L U
    let _ := torusChartedSpace (sublattice L U)
    let _ := torusChartedSpace L
    mfderiv 𝓘(ℂ, U) 𝓘(ℂ, V) (sublatticeTorusHom L U) z = U.subtypeL := by
  let M := sublattice L U
  let _ := sublattice_discrete L U
  let _ := torusChartedSpace M
  let _ := torusChartedSpace L
  let _ := torus_isManifold M
  let _ := torus_isManifold L
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective z
  let pM : U → ComplexTorus M := QuotientAddGroup.mk (s := M.toAddSubgroup)
  let pL : V → ComplexTorus L := QuotientAddGroup.mk (s := L.toAddSubgroup)
  have hpM : MDifferentiableAt 𝓘(ℂ, U) 𝓘(ℂ, U) pM u :=
    (torus_projection_analytic M).mdifferentiableAt (by simp)
  have hhom : MDifferentiableAt 𝓘(ℂ, U) 𝓘(ℂ, V) (sublatticeTorusHom L U) (pM u) :=
    (sublatticeTorusHom_analytic L U).mdifferentiableAt (by simp)
  have hpL : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ, V) pL (U.subtypeL u) :=
    (torus_projection_analytic L).mdifferentiableAt (by simp)
  have hsub : HasMFDerivAt 𝓘(ℂ, U) 𝓘(ℂ, V) U.subtypeL u U.subtypeL :=
    U.subtypeL.hasFDerivAt.hasMFDerivAt
  have heq : (sublatticeTorusHom L U) ∘ pM = pL ∘ U.subtypeL := funext fun _ => rfl
  have h1 : mfderiv 𝓘(ℂ, U) 𝓘(ℂ, V) ((sublatticeTorusHom L U) ∘ pM) u =
      (mfderiv 𝓘(ℂ, U) 𝓘(ℂ, V) (sublatticeTorusHom L U) (pM u)).comp
        (mfderiv 𝓘(ℂ, U) 𝓘(ℂ, U) pM u) :=
    mfderiv_comp u hhom hpM
  have h2 : mfderiv 𝓘(ℂ, U) 𝓘(ℂ, V) (pL ∘ U.subtypeL) u =
      (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V) pL (U.subtypeL u)).comp
        (mfderiv 𝓘(ℂ, U) 𝓘(ℂ, V) U.subtypeL u) :=
    mfderiv_comp u hpL hsub.mdifferentiableAt
  have hpm_d : mfderiv 𝓘(ℂ, U) 𝓘(ℂ, U) pM u = ContinuousLinearMap.id ℂ U :=
    torus_mfderiv_projection_complex M u
  have hpl_d : mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V) pL (U.subtypeL u) = ContinuousLinearMap.id ℂ V :=
    torus_mfderiv_projection_complex L (U.subtypeL u)
  have hsub_d : mfderiv 𝓘(ℂ, U) 𝓘(ℂ, V) U.subtypeL u = U.subtypeL := hsub.mfderiv
  ext x
  have hc1 := congrArg (fun T => T x) (h1.symm.trans (heq ▸ h2))
  change ((mfderiv 𝓘(ℂ, U) 𝓘(ℂ, V) (sublatticeTorusHom L U) (pM u))
      ((mfderiv 𝓘(ℂ, U) 𝓘(ℂ, U) pM u) x) : V) =
    ((mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V) pL (U.subtypeL u))
      ((mfderiv 𝓘(ℂ, U) 𝓘(ℂ, V) U.subtypeL u) x) : V) at hc1
  rw [hpm_d, hpl_d, hsub_d] at hc1
  exact hc1

end SublatticeTorus

section CompactnessCriterion

/-- A discrete `ℤ`-submodule `K` of a finite-dimensional real normed space `W` whose quotient
`ComplexTorus K = W ⧸ K` is compact is a full `ℤ`-lattice (`IsZLattice ℝ K`). -/
theorem isZLattice_of_compactSpace_complexTorus
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (K : Submodule ℤ W) [DiscreteTopology K] [CompactSpace (ComplexTorus K)] :
    IsZLattice ℝ K := by
  refine ⟨?_⟩
  let S : Submodule ℝ W := Submodule.span ℝ (K : Set W)
  by_contra hne
  have hex : ∃ w : W, w ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (top_unique fun w _ => hall w)
  obtain ⟨w, hw⟩ := hex
  have hq_ne : S.mkQ w ≠ 0 := by
    intro h0
    rw [Submodule.mkQ_apply] at h0
    exact hw ((Submodule.Quotient.mk_eq_zero S).1 h0)
  let B := Module.Basis.ofVectorSpace ℝ (W ⧸ S)
  have hrepr : B.repr (S.mkQ w) ≠ 0 :=
    fun h0 => hq_ne (B.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, B.repr (S.mkQ w) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext fun i => hall i)
  let φ : W →ₗ[ℝ] ℝ := (B.coord i).comp S.mkQ
  have hφw : φ w ≠ 0 := hi
  have hφK : ∀ k ∈ K, φ k = 0 := by
    intro k hk
    have hkS : k ∈ S := Submodule.subset_span hk
    change B.coord i (S.mkQ k) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hkS, map_zero]
  let ψ : ComplexTorus K →+ ℝ :=
    QuotientAddGroup.lift K.toAddSubgroup φ.toAddMonoidHom fun k hk => hφK k hk
  have hψ_cont : Continuous ψ := by
    apply (QuotientAddGroup.isQuotientMap_mk K.toAddSubgroup).continuous_iff.2
    exact φ.continuous_of_finiteDimensional
  have hbdd : Bornology.IsBounded (Set.range ψ) :=
    (isCompact_range hψ_cont).isBounded
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).1 hbdd
  let t : ℝ := (|C| + 1) / φ w
  have ht_mem : ψ (QuotientAddGroup.mk (t • w)) ∈ Metric.closedBall (0 : ℝ) C :=
    hC ⟨QuotientAddGroup.mk (t • w), rfl⟩
  have hval : ψ (QuotientAddGroup.mk (t • w)) = |C| + 1 := by
    change φ (t • w) = |C| + 1
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφw]
  rw [Metric.mem_closedBall, dist_zero_right, hval, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at ht_mem
  linarith [le_abs_self C]

end CompactnessCriterion

end
end
end TruthMines.Core.Geometry.Hodge
