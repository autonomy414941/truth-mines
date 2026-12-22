
module

import TruthMines.Core.Geometry.Lorentzian.FlatModelConnection
import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
public import TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinates
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option backward.isDefEq.respectTransparency false

/-!
# Native cylindrical Minkowski realization of the local Weyl theorem
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularWitness

noncomputable section

open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative (OrbitSlot CircularSlot SpacetimeModel chartIndex chartDirection)
private abbrev P := (ℝ × ℝ) × (ℝ × ℝ)
local notation "J" => 𝓘(ℝ,SpacetimeModel)

private def pack : SpacetimeModel ≃L[ℝ] P :=
  ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans
    ((LinearEquiv.funCongrLeft ℝ ℝ ((Equiv.swap (Sum.inl (1 : OrbitSlot)) (Sum.inr (0 : OrbitSlot))).trans chartIndex)).trans
      ((LinearEquiv.sumArrowLequivProdArrow OrbitSlot OrbitSlot ℝ ℝ).trans
        ((LinearEquiv.finTwoArrow ℝ ℝ).prodCongr (LinearEquiv.finTwoArrow ℝ ℝ))))).toContinuousLinearEquiv

private def cylindricalChart : OpenPartialHomeomorph SpacetimeModel SpacetimeModel :=
  pack.toHomeomorph.toOpenPartialHomeomorph.trans <|
    (polarCoord.prod (OpenPartialHomeomorph.refl (ℝ × ℝ))).trans
      pack.symm.toHomeomorph.toOpenPartialHomeomorph

private theorem cylindrical_source (x : SpacetimeModel) :
    x ∈ cylindricalChart.source ↔ (pack x).1 ∈ polarCoord.source := by
  simp [cylindricalChart]

private theorem cylindrical_target (x : SpacetimeModel) :
    x ∈ cylindricalChart.target ↔ (pack x).1 ∈ polarCoord.target := by
  simp [cylindricalChart]

private theorem polarSmooth {x : ℝ × ℝ} (hx : x ∈ polarCoord.source) :
    ContDiffAt ℝ ∞ polarCoord x := by
  let L := Complex.equivRealProdCLM.symm
  have hL : L x ∈ Complex.slitPlane := by
    rcases x with ⟨a,b⟩
    simpa only using! hx
  have hs : 0 < x.1^2 + x.2^2 := by
    rcases hx with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => √(y.1^2+y.2^2)) x :=
    (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hs.ne')
  have hlog : ContDiffAt ℝ ∞ Complex.log (L x) :=
    (Complex.contDiffAt_log hL).restrict_scalars ℝ
  have hi : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (L y).log.im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x (hlog.comp x L.contDiff.contDiffAt)
  change ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (√(y.1^2+y.2^2),(L y).arg)) x
  simp only [← Complex.log_im]
  exact h1.prodMk hi

private theorem cylindrical_atlas : cylindricalChart ∈ IsManifold.maximalAtlas J ∞ SpacetimeModel := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_iff_contDiffAt.mpr
    have h := polarSmooth ((cylindrical_source x).mp hx)
    have hProd : ContDiffAt ℝ ∞ (fun y : P => (polarCoord y.1,y.2)) (pack x) :=
      (h.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    exact pack.symm.contDiff.contDiffAt.comp x (hProd.comp x pack.contDiff.contDiffAt)
  · intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_iff_contDiffAt.mpr
    have h : ContDiff ℝ ∞ (fun y : P => ((y.1.1 * Real.cos y.1.2,y.1.1 * Real.sin y.1.2),y.2)) := by
      fun_prop
    exact pack.symm.contDiff.contDiffAt.comp x (h.contDiffAt.comp x pack.contDiff.contDiffAt)

private abbrev Mink := ℝ × (Fin 3 → ℝ)
private def splitMink : SpacetimeModel ≃L[ℝ] Mink :=
  ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans
    ((LinearEquiv.funCongrLeft ℝ ℝ ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 2))).trans
      (Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ)).symm)).toContinuousLinearEquiv

private theorem splitMink_time (x : SpacetimeModel) : (splitMink x).1 = x (chartIndex (.inr 1)) := rfl
private theorem splitMink_space (x : SpacetimeModel) :
    (splitMink x).2 = ![x (chartIndex (.inl 1)),x (chartIndex (.inr 0)),x (chartIndex (.inl 0))] := by
  funext i
  fin_cases i <;> rfl

private def pullFlat (g : LorentzianMetric 𝓘(ℝ,Mink) Mink) : SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ :=
  let f : Mink →L[ℝ] Mink →L[ℝ] ℝ := g.form 0
  f.bilinearComp splitMink.toContinuousLinearMap splitMink.toContinuousLinearMap

private def nativePair (g : LorentzianMetric 𝓘(ℝ,Mink) Mink) (p : SpacetimeModel) :
    TangentSpace J p →L[ℝ] TangentSpace J p →L[ℝ] ℝ := pullFlat g

private def flatNativeMetric (g : LorentzianMetric 𝓘(ℝ,Mink) Mink) : LorentzianMetric J SpacetimeModel where
  form := nativePair g
  smooth_form := by
    intro p
    rw [contMDiffAt_section p]
    convert (contMDiffAt_const (c := pullFlat g)) using 1
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.inCoordinates,hom_trivializationAt_apply,nativePair]
    rfl
  symmetric := fun _ _ _ => g.symmetric 0 _ _
  nondegenerate := by
    intro p u v huv
    apply splitMink.injective
    apply g.nondegenerate 0
    ext w
    obtain ⟨y, rfl⟩ := splitMink.surjective w
    exact DFunLike.congr_fun huv y
  index_one := by
    intro p
    obtain ⟨t, ht, hpos⟩ := g.index_one 0
    let u := splitMink.symm t
    have hu : splitMink u = t := splitMink.apply_symm_apply t
    refine ⟨u,?_,?_⟩
    · change g.form 0 (splitMink u) (splitMink u) = _
      rwa [hu]
    · intro v hv hn
      change g.form 0 (splitMink u) (splitMink v) = 0 at hv
      change 0 < g.form 0 (splitMink v) (splitMink v)
      apply hpos _ (by simpa only [hu] using hv)
      exact fun h => hn (splitMink.injective (h.trans (map_zero _).symm))

private theorem actualFlatModel :
    ∃ g : LorentzianMetric J SpacetimeModel, ∀ p u v : SpacetimeModel,
      g.form p u v = u (chartIndex (.inl 0))*v (chartIndex (.inl 0)) + u (chartIndex (.inl 1))*v (chartIndex (.inl 1)) +
        u (chartIndex (.inr 0))*v (chartIndex (.inr 0)) - u (chartIndex (.inr 1))*v (chartIndex (.inr 1)) := by
  obtain ⟨g,hg,_⟩ := MinkowskiWitness.flat_slice_pairing 3
  refine ⟨flatNativeMetric g,?_⟩
  intro p u v
  change g.form 0 (splitMink u) (splitMink v) = _
  rw [hg,splitMink_time,splitMink_time,splitMink_space,splitMink_space,Fin.sum_univ_three]
  simp
  ring



private abbrev D : CovariantDerivative J SpacetimeModel (TangentSpace J : SpacetimeModel → Type _) :=
  AtlasConnection.chosenFlat

private def cylindricalInvDerivative (y : SpacetimeModel) : SpacetimeModel →L[ℝ] SpacetimeModel :=
  let a := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp pack.toContinuousLinearMap
  let b := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp pack.toContinuousLinearMap
  pack.symm.toContinuousLinearMap.comp (((fderivPolarCoordSymm (pack y).1).comp a).prod b)

private theorem cylindrical_inv_hasFDerivAt (y : SpacetimeModel) :
    HasFDerivAt cylindricalChart.symm (cylindricalInvDerivative y) y := by
  let a := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp pack.toContinuousLinearMap
  let b := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp pack.toContinuousLinearMap
  have ha : HasFDerivAt (fun z => (pack z).1) a y := a.hasFDerivAt
  have hb : HasFDerivAt (fun z => (pack z).2) b y := b.hasFDerivAt
  have hh := (hasFDerivAt_polarCoord_symm (pack y).1).comp y ha
  exact pack.symm.toContinuousLinearMap.hasFDerivAt.comp y (hh.prodMk hb)

private theorem cylindrical_inv_components (y u : SpacetimeModel) :
    let w := cylindricalInvDerivative y u
    let r := y (chartIndex (.inl 0))
    let θ := y (chartIndex (.inr 0))
    w (chartIndex (.inl 0)) = Real.cos θ*u (chartIndex (.inl 0)) - r*Real.sin θ*u (chartIndex (.inr 0)) ∧
    w (chartIndex (.inr 0)) = Real.sin θ*u (chartIndex (.inl 0)) + r*Real.cos θ*u (chartIndex (.inr 0)) ∧
    w (chartIndex (.inl 1)) = u (chartIndex (.inl 1)) ∧ w (chartIndex (.inr 1)) = u (chartIndex (.inr 1)) := by
  have hp : pack (cylindricalInvDerivative y u) =
      (fderivPolarCoordSymm (pack y).1 (pack u).1, (pack u).2) := by
    change pack (pack.symm _) = _
    rw [pack.apply_symm_apply]
    rfl
  unfold fderivPolarCoordSymm at hp
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap] at hp
  simp only [ContinuousLinearMap.prod_apply,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul] at hp
  have h1 := congrArg (fun z : P => z.1.1) hp
  have h2 := congrArg (fun z : P => z.1.2) hp
  have h3 := congrArg (fun z : P => z.2.1) hp
  have h4 := congrArg (fun z : P => z.2.2) hp
  change (cylindricalInvDerivative y u) (chartIndex (.inl 0)) =
    Real.cos (y (chartIndex (.inr 0)))*u (chartIndex (.inl 0)) + (-y (chartIndex (.inl 0))*Real.sin (y (chartIndex (.inr 0))))*u (chartIndex (.inr 0)) at h1
  refine ⟨?_,h2,h3,h4⟩
  linear_combination h1

private theorem cylindrical_actual_frame {y : SpacetimeModel} (hy : y ∈ cylindricalChart.target)
    (u : SpacetimeModel) :
    AtlasChart.field cylindricalChart u (cylindricalChart.symm y) = cylindricalInvDerivative y u := by
  let x := cylindricalChart.symm y
  have hx : x ∈ cylindricalChart.source := cylindricalChart.map_target hy
  obtain ⟨e,he⟩ := AtlasConnection.mvfderiv_chart_isInvertible cylindricalChart cylindrical_atlas hx
  apply e.injective
  have hv : e (AtlasChart.field cylindricalChart u x) = u := by
    change e.toContinuousLinearMap _ = _
    rw [he]
    exact AtlasChart.push_field cylindricalChart cylindrical_atlas u hx
  rw [hv]
  change u = e.toContinuousLinearMap (cylindricalInvDerivative y u)
  rw [he]
  have hc : DifferentiableAt ℝ cylindricalChart x :=
    (contMDiffAt_of_mem_maximalAtlas cylindrical_atlas hx).contDiffAt.differentiableAt (by simp)
  have heq : (cylindricalChart ∘ cylindricalChart.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [cylindricalChart.open_target.mem_nhds hy] with z hz
    exact cylindricalChart.right_inv hz
  have hder := (hc.hasFDerivAt.comp y (cylindrical_inv_hasFDerivAt y)).congr_of_eventuallyEq heq.symm
  have hlin := DFunLike.congr_fun (hder.fderiv.symm.trans (fderiv_id (𝕜 := ℝ) (x := y))) u
  change (fderiv ℝ cylindricalChart x) (cylindricalInvDerivative y u) = u at hlin
  rw [mvfderiv_eq_fderiv]
  exact hlin.symm



private theorem cylindrical_metric_pair (g : LorentzianMetric J SpacetimeModel)
    (hg : ∀ p u v : SpacetimeModel, g.form p u v = u (chartIndex (.inl 0))*v (chartIndex (.inl 0)) + u (chartIndex (.inl 1))*v (chartIndex (.inl 1)) +
      u (chartIndex (.inr 0))*v (chartIndex (.inr 0)) - u (chartIndex (.inr 1))*v (chartIndex (.inr 1))) (x y u v : SpacetimeModel) :
    g.form x (cylindricalInvDerivative y u) (cylindricalInvDerivative y v) =
      u (chartIndex (.inl 0))*v (chartIndex (.inl 0)) + u (chartIndex (.inl 1))*v (chartIndex (.inl 1)) +
      (y (chartIndex (.inl 0)))^2 * u (chartIndex (.inr 0))*v (chartIndex (.inr 0)) - u (chartIndex (.inr 1))*v (chartIndex (.inr 1)) := by
  obtain ⟨hu₀,hu₁,hu₂,hu₃⟩ := cylindrical_inv_components y u
  obtain ⟨hv₀,hv₁,hv₂,hv₃⟩ := cylindrical_inv_components y v
  rw [hg,hu₀,hu₁,hu₂,hu₃,hv₀,hv₁,hv₂,hv₃]
  linear_combination (u (chartIndex (.inl 0))*v (chartIndex (.inl 0)) + (y (chartIndex (.inl 0)))^2*u (chartIndex (.inr 0))*v (chartIndex (.inr 0))) *
    (Real.sin_sq_add_cos_sq (y (chartIndex (.inr 0))))



open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative (OrbitPlane OrbitMatrix sample blockMetric blockRepresentative
  coordinateField vacuum_circle_chart_has_local_weyl_coordinates)
open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives (radius first)
open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux (conjugacyForm)

private def cylinderOrbit (_ : OrbitPlane) : OrbitMatrix := 1
private def cylinderGram (y : OrbitPlane) : OrbitMatrix := !![y.1^2,0;0,-1]

private theorem cylindrical_chart_gram (g : LorentzianMetric J SpacetimeModel)
    (hg : ∀ p u v : SpacetimeModel, g.form p u v = u (chartIndex (.inl 0))*v (chartIndex (.inl 0)) + u (chartIndex (.inl 1))*v (chartIndex (.inl 1)) +
      u (chartIndex (.inr 0))*v (chartIndex (.inr 0)) - u (chartIndex (.inr 1))*v (chartIndex (.inr 1))) {y : SpacetimeModel} (hy : y ∈ cylindricalChart.target) :
    blockMetric g.toPseudoRiemannianMetric cylindricalChart y =
      blockRepresentative cylinderOrbit cylinderGram y := by
  ext i j
  change g.form (cylindricalChart.symm y)
      (AtlasChart.field cylindricalChart (chartDirection i) (cylindricalChart.symm y))
      (AtlasChart.field cylindricalChart (chartDirection j) (cylindricalChart.symm y)) =
    Matrix.fromBlocks (cylinderOrbit (CircularNative.proj y)) 0 0 (cylinderGram (CircularNative.proj y)) i j
  rw [cylindrical_actual_frame hy,cylindrical_actual_frame hy,cylindrical_metric_pair g hg]
  cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
    simp [cylinderOrbit,cylinderGram,CircularNative.proj,chartDirection,chartIndex]

/-- A noncritical instance of the full intrinsic theorem on Minkowski
spacetime: the cylindrical radius is positive and the genuine rotational
and time coordinate fields have Gram matrix diag(r²,-1). -/
theorem native_cylindrical_minkowski_weyl :
    let U : Set OrbitPlane := Set.Ioi (0:ℝ) ×ˢ Set.univ
    let Q : OrbitPlane → OrbitMatrix := fun _ => 1
    let G : OrbitPlane → OrbitMatrix := fun y => !![y.1^2,0;0,-1]
    ∃ (g : LorentzianMetric J SpacetimeModel) (c : OpenPartialHomeomorph SpacetimeModel SpacetimeModel)
      (conn : CovariantDerivative J SpacetimeModel (TangentSpace J : SpacetimeModel → Type _))
      (reg : ∀ U : Set SpacetimeModel, IsOpen U → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ conn.toFun U)
      (ht : conn.torsion = 0),
      c ∈ IsManifold.maximalAtlas J ∞ SpacetimeModel ∧ g.toPseudoRiemannianMetric.Compatible conn ∧
      (∀ p : SpacetimeModel, CurvatureOperator.ricciTensor conn reg ht p = 0) ∧
      (∀ y ∈ U, sample 0 0 y ∈ c.target ∧
        blockMetric g.toPseudoRiemannianMetric c (sample 0 0 y) = blockRepresentative Q G (sample 0 0 y)) ∧
      ∃ (z : OrbitPlane → ℝ) (e : OpenPartialHomeomorph OrbitPlane OrbitPlane),
        (1,0) ∈ e.source ∧ (e : OrbitPlane → OrbitPlane) = (fun y => (radius G y,z y)) ∧ e.source ⊆ U ∧
        (∀ y ∈ U, HasFDerivAt z (conjugacyForm Q (radius G) y) y) ∧
        ∀ y ∈ e.source, ∃ ℓ : ℝ, 0 < ℓ ∧ Q y = ℓ •
          (Matrix.vecMulVec (fun a => first (radius G) a y) (fun a => first (radius G) a y) +
            Matrix.vecMulVec (fun a => first z a y) (fun a => first z a y)) := by
  let U : Set OrbitPlane := Set.Ioi (0:ℝ) ×ˢ Set.univ
  let Q := cylinderOrbit
  let G := cylinderGram
  obtain ⟨g,hg⟩ := actualFlatModel
  let ht : D.torsion = 0 := AtlasConnection.chosenFlat_torsion
  have hCompat : g.toPseudoRiemannianMetric.Compatible D := by
    apply AtlasConnection.chosenFlat_model_compatible_constant
    intro p q
    ext u v
    exact (hg p u v).trans (hg q u v).symm
  have hY (y : OrbitPlane) (hy : y ∈ U) : sample 0 0 y ∈ cylindricalChart.target := by
    rw [cylindrical_target]
    change (y.1, (0:ℝ)) ∈ polarCoord.target
    exact ⟨hy.1,⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩⟩
  have hRep (y : OrbitPlane) (hy : y ∈ U) :
      blockMetric g.toPseudoRiemannianMetric cylindricalChart =ᶠ[𝓝 (sample 0 0 y)] blockRepresentative Q G := by
    filter_upwards [cylindricalChart.open_target.mem_nhds (hY y hy)] with x hx
    exact cylindrical_chart_gram g hg hx
  have hO : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hC : Convex ℝ U := (convex_Ioi _).prod convex_univ
  have hQd : ∀ y ∈ U, 0 < (Q y).det := by
    intro y hy
    norm_num [Q,cylinderOrbit]
  have hGd : ∀ y ∈ U, (G y).det < 0 := by
    intro y hy
    have hr : 0 < y.1 := hy.1
    rw [show (G y).det = -(y.1)^2 by norm_num [G,cylinderGram,Matrix.det_fin_two]]
    exact neg_lt_zero.mpr (sq_pos_of_pos hr)
  have hρ (y : OrbitPlane) (hy : y ∈ U) : radius G y = y.1 := by
    have hr : 0 < y.1 := hy.1
    simp [radius,G,cylinderGram,Matrix.det_fin_two,Real.sqrt_sq hr.le]
  have hp : ((1,0) : OrbitPlane) ∈ U := ⟨zero_lt_one,Set.mem_univ _⟩
  have hρg : radius G =ᶠ[𝓝 ((1,0) : OrbitPlane)] Prod.fst := by
    filter_upwards [hO.mem_nhds hp] with y hy
    exact hρ y hy
  have hgrad : (fderiv ℝ (radius G) ((1,0) : OrbitPlane)) (1,0) ≠ 0 := by
    rw [hρg.fderiv_eq,hasFDerivAt_fst.fderiv]
    exact one_ne_zero
  refine ⟨g,cylindricalChart,D,AtlasConnection.chosenFlat_model_contMDiffOn,ht,cylindrical_atlas,hCompat,AtlasConnection.chosenFlat_model_ricci_zero,?_,?_⟩
  · intro y hy
    exact ⟨hY y hy,cylindrical_chart_gram g hg (hY y hy)⟩
  · obtain ⟨_,_,z,e,he,heq,hSub,_,_,_,_,_,hz,hfac,_⟩ :=
      vacuum_circle_chart_has_local_weyl_coordinates g.toPseudoRiemannianMetric D hCompat ht
        AtlasConnection.chosenFlat_model_contMDiffOn cylindricalChart cylindrical_atlas Q G hO hC 0 0 hQd hGd
        hY hRep (fun y hy => AtlasConnection.chosenFlat_model_ricci_zero _) hp
        (fun y hy => by norm_num [Q,cylinderOrbit,Matrix.one_apply]) (Or.inl hgrad)
    exact ⟨z,e,he,heq,hSub,hz,fun y hy => ⟨_,(hfac y hy).1,(hfac y hy).2⟩⟩


end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularWitness
