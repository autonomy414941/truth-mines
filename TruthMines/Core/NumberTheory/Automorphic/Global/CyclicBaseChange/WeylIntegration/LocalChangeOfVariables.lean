/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.LocalRowJacobian

/-!
# Haar changes of variables in ultrametric analytic coordinates

The measure comparison for the local charts of a cyclically twisted
conjugation map. Normalizing an invertible derivative gives an isometric
bijection on a sufficiently small ball. The measure statement concerns
the actual restrictions of additive Haar, rather than postulated chart
densities.
-/

@[expose] public section
noncomputable section

open Metric Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

section HaarBalls

variable {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
  [ProperSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [ProperSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem ball_system : IsPiSystem {S : Set X | ∃ x r, S = ball x r} := by
  rintro _ ⟨x,r,rfl⟩ _ ⟨y,s,rfl⟩ hi
  rcases IsUltrametricDist.ball_subset_trichotomy x y r s with h | h | h
  · exact ⟨x,r,inter_eq_left.mpr h⟩
  · exact ⟨y,s,inter_eq_right.mpr h⟩
  · exact (hi.not_disjoint h).elim

omit [IsUltrametricDist X] [ProperSpace X] in
private theorem ball_system_generates :
    ‹MeasurableSpace X› = MeasurableSpace.generateFrom {S : Set X | ∃ x r, S = ball x r} := by
  refine (BorelSpace.measurable_eq (α := X)).trans ?_
  apply TopologicalSpace.IsTopologicalBasis.borel_eq_generateFrom
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨_,_,h⟩ => h.symm ▸ isOpen_ball) ?_
  intro x U hx hU
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨ball x r,⟨x,r,rfl⟩,mem_ball_self hr,hsub⟩

variable (μ : Measure X) [μ.IsAddHaarMeasure]

omit [IsUltrametricDist X] [ProperSpace X] [SecondCountableTopology X] in
private theorem measure_ball_inter_closedBall_center (x y : X) (r s : ℝ) :
    μ (ball x s ∩ closedBall x r) = μ (ball y s ∩ closedBall y r) := by
  have hp := measurePreserving_add_left μ (y-x)
  have he : (fun z : X => (y-x)+z) ⁻¹' (ball y s ∩ closedBall y r) =
      ball x s ∩ closedBall x r := by
    ext z
    have hdist : dist ((y-x)+z) y = dist z x := by
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    simp only [mem_preimage,mem_inter_iff,mem_ball,mem_closedBall,hdist]
  rw [← he]
  exact hp.measure_preimage (s := ball y s ∩ closedBall y r)
    (isOpen_ball.measurableSet.inter isClosed_closedBall.measurableSet).nullMeasurableSet

omit [IsUltrametricDist X] [ProperSpace X] [SecondCountableTopology X] in
private theorem measure_closedBall_center (x y : X) (r : ℝ) :
    μ (closedBall x r) = μ (closedBall y r) := by
  have h (z : X) : ball z (r+1) ∩ closedBall z r = closedBall z r :=
    inter_eq_right.mpr fun _ hz => (mem_closedBall.mp hz).trans_lt (by linarith)
  have ha := measure_ball_inter_closedBall_center μ x y r (r+1)
  rwa [h,h] at ha

/-- An isometric bijection between closed balls of the same radius pushes
the restricted additive Haar measure to the target restriction. -/
theorem map_restrict_closedBall_of_isometric_surj (f : X → X) (a : X) (r : ℝ)
    (hr : 0 ≤ r)
    (hi : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, dist (f x) (f y) = dist x y)
    (hs : SurjOn f (closedBall a r) (closedBall (f a) r)) :
    (μ.restrict (closedBall a r)).map f = μ.restrict (closedBall (f a) r) := by
  have ha : a ∈ closedBall a r := mem_closedBall_self hr
  have hmaps : MapsTo f (closedBall a r) (closedBall (f a) r) := fun x hx => by
    rwa [mem_closedBall,hi x hx a ha]
  have hcont : ContinuousOn f (closedBall a r) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    intro x hx y hy
    rw [edist_dist,edist_dist,hi x hx y hy,ENNReal.coe_one,one_mul]
  have hm : AEMeasurable f (μ.restrict (closedBall a r)) :=
    hcont.aemeasurable isClosed_closedBall.measurableSet
  let : IsFiniteMeasure (μ.restrict (closedBall a r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall a r).measure_lt_top⟩
  apply ext_of_generate_finite _ ball_system_generates ball_system
  · rintro _ ⟨z,s,rfl⟩
    rw [Measure.map_apply_of_aemeasurable hm isOpen_ball.measurableSet,
      Measure.restrict_apply' isClosed_closedBall.measurableSet,
      Measure.restrict_apply isOpen_ball.measurableSet]
    by_cases h : (ball z s ∩ closedBall (f a) r).Nonempty
    · obtain ⟨y,hyz,hya⟩ := h
      obtain ⟨b,hb,hfb⟩ := hs hya
      have hz : ball z s = ball (f b) s :=
        IsUltrametricDist.ball_eq_of_mem (hfb.symm ▸ hyz)
      rw [hz]
      have he : f ⁻¹' ball (f b) s ∩ closedBall a r =
          ball b s ∩ closedBall a r := by
        ext x
        constructor
        · rintro ⟨hx,hxa⟩
          exact ⟨by rw [mem_ball,← hi x hxa b hb]; exact hx,hxa⟩
        · rintro ⟨hx,hxa⟩
          exact ⟨by rwa [mem_preimage,mem_ball,hi x hxa b hb],hxa⟩
      rw [he,IsUltrametricDist.closedBall_eq_of_mem hb,
        IsUltrametricDist.closedBall_eq_of_mem (hmaps hb)]
      exact measure_ball_inter_closedBall_center μ b (f b) r s
    · have htarget := Set.not_nonempty_iff_eq_empty.mp h
      have hsource : f ⁻¹' ball z s ∩ closedBall a r = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hxa⟩
        exact h ⟨f x,hx,hmaps hxa⟩
      rw [hsource,htarget]
  · rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ,Measure.restrict_apply_univ]
    exact measure_closedBall_center μ a (f a) r

end HaarBalls

section StrictCoordinates

variable {k X : Type*} [NontriviallyNormedField k] [NormedAddCommGroup X]
  [NormedSpace k X] [IsUltrametricDist X]

/-- In an ultrametric space, strict approximation to the identity with
constant less than one preserves distances. -/
theorem dist_eq_of_approximates_id {f : X → X} {S : Set X} {c : ℝ≥0}
    (h : ApproximatesLinearOn f (ContinuousLinearMap.id k X) S c) (hc : c < 1)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : dist (f x) (f y) = dist x y := by
  by_cases he : x=y
  · subst y
    simp
  have h₀ := h x hx y hy
  change ‖f x-f y-(x-y)‖ ≤ (c:ℝ)*‖x-y‖ at h₀
  have hc' : (c : ℝ)<1 := by exact_mod_cast hc
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hlt : dist (f x-f y) (x-y) < dist (x-y) 0 := by
    simp only [dist_eq_norm,sub_zero]
    exact h₀.trans_lt (mul_lt_of_lt_one_left hp hc')
  have hmax := IsUltrametricDist.dist_eq_max_of_dist_ne_dist (f x-f y) (x-y) 0 hlt.ne
  rw [max_eq_right hlt.le] at hmax
  simpa only [dist_eq_norm,sub_zero] using hmax

variable [CompleteSpace X]

/-- The ultrametric inverse theorem on an entire closed ball, with the
same radius in source and target, rather than a smaller target ball. -/
theorem surjOn_closedBall_of_approximates_id {f : X → X} {a : X} {r : ℝ} {c : ℝ≥0}
    (hr : 0 ≤ r) (hc : c<1)
    (h : ApproximatesLinearOn f (ContinuousLinearMap.id k X) (closedBall a r) c) :
    SurjOn f (closedBall a r) (closedBall (f a) r) := by
  intro y hy
  have ha : a ∈ closedBall a r := mem_closedBall_self hr
  let g (x : X) := x + (y-f x)
  have hdist (x z : X) (hx : x ∈ closedBall a r) (hz : z ∈ closedBall a r) :
      dist (g x) (g z) ≤ (c : ℝ)*dist x z := by
    rw [dist_eq_norm,dist_eq_norm]
    have he : g x-g z = -(f x-f z-(x-z)) := by dsimp [g]; abel
    rw [he,norm_neg]
    exact h x hx z hz
  have hmaps : MapsTo g (closedBall a r) (closedBall a r) := by
    intro x hx
    have hg₁ : dist (g x) (g a) ≤ r :=
      (hdist x a hx ha).trans ((mul_le_of_le_one_left (dist_nonneg) (by exact_mod_cast hc.le)).trans hx)
    have hg₂ : dist (g a) a ≤ r := by
      change dist (a+(y-f a)) a ≤ r
      rw [dist_eq_norm,show a+(y-f a)-a=y-f a by abel]
      exact (dist_eq_norm y (f a)) ▸ hy
    exact (dist_triangle_max (g x) (g a) a).trans (max_le hg₁ hg₂)
  have hcontract : ContractingWith c (hmaps.restrict g _ _) := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    exact hdist x.val z.val x.prop z.prop
  obtain ⟨b,hb,hfix,_,_⟩ := hcontract.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps ha (edist_ne_top _ _)
  refine ⟨b,hb,?_⟩
  change b+(y-f b)=b at hfix
  have he : y-f b=0 := add_left_cancel (hfix.trans (add_zero _).symm)
  exact (sub_eq_zero.mp he).symm

/-- An identity derivative gives isometric bijections on sufficiently small
closed balls. The surjectivity does not lose any fraction of the radius. -/
theorem eventually_isometric_closedBall_of_strict_id {f : X → X} {a : X}
    (h : HasStrictFDerivAt f (ContinuousLinearMap.id k X) a) :
    ∃ R > 0, ∀ r, 0 < r → r ≤ R → (∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r,
        dist (f x) (f y) = dist x y) ∧
      SurjOn f (closedBall a r) (closedBall (f a) r) := by
  let c : ℝ≥0 := 1/2
  have hc : 0<c := by norm_num [c]
  have hc' : c<1 := by norm_num [c]
  obtain ⟨S,hS,hlin⟩ := h.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨r/2,by positivity,?_⟩
  intro ρ hρ hρr
  have hcl : closedBall a ρ ⊆ S := fun x hx =>
    hball ((mem_closedBall.mp hx).trans_lt (by linarith))
  have happ := hlin.mono_set hcl
  exact ⟨fun x hx y hy => dist_eq_of_approximates_id happ hc' hx hy,
    surjOn_closedBall_of_approximates_id hρ.le hc' happ⟩

end StrictCoordinates

section GeneralJacobian

variable {k X : Type*} [NontriviallyNormedField k] [NormedAddCommGroup X]
  [NormedSpace k X] [IsUltrametricDist X] [ProperSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The local Haar change of variables for any invertible strict derivative:
the map has the same local scaling as that actual invertible linear map.
The linear scaling is separated here so that the canonical local
determinant Jacobian can be applied without changing Haar normalization. -/
theorem eventually_map_restrict_of_strict_equiv (μ : Measure X) [μ.IsAddHaarMeasure]
    {f : X → X} {a : X} (e : X ≃L[k] X) (hf : HasStrictFDerivAt f e.toContinuousLinearMap a)
    (c : ℝ≥0∞) (hlinear : μ.map e = c • μ) :
    ∃ R>0, ∀ r, 0 < r → r ≤ R → IsOpen (f '' closedBall a r) ∧
      Set.InjOn f (closedBall a r) ∧ ContinuousOn f (closedBall a r) ∧
      (μ.restrict (closedBall a r)).map f =
      c • μ.restrict (f '' closedBall a r) := by
  let g := e.symm ∘ f
  have hg : HasStrictFDerivAt g (ContinuousLinearMap.id k X) a := by
    have hd := e.symm.hasStrictFDerivAt (x := f a) |>.comp a hf
    have hid : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap =
        ContinuousLinearMap.id k X := by
      apply ContinuousLinearMap.ext
      intro x
      exact e.symm_apply_apply x
    rwa [hid] at hd
  obtain ⟨R,hR,hball⟩ := eventually_isometric_closedBall_of_strict_id hg
  refine ⟨R,hR,?_⟩
  intro r hr hrR
  obtain ⟨hi,hs⟩ := hball r hr hrR
  have hmap := map_restrict_closedBall_of_isometric_surj μ g a r hr.le hi hs
  have hcont : ContinuousOn g (closedBall a r) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    intro x hx y hy
    rw [edist_dist,edist_dist,hi x hx y hy,ENNReal.coe_one,one_mul]
  have hm : AEMeasurable g (μ.restrict (closedBall a r)) :=
    hcont.aemeasurable isClosed_closedBall.measurableSet
  have hmaps : MapsTo g (closedBall a r) (closedBall (g a) r) := fun x hx => by
    rwa [mem_closedBall,hi x hx a (mem_closedBall_self hr.le)]
  have hcomp : e ∘ g = f := by funext x; simp [g]
  have hImage : f '' closedBall a r = e '' closedBall (g a) r := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨g x,hmaps hx,by simp [g]⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx,hgx⟩ := hs hz
      exact ⟨x,hx,by simpa [g] using congrArg e hgx⟩
  have hinj : Set.InjOn f (closedBall a r) := by
    intro x hx y hy he
    have he' : g x=g y := congrArg e.symm he
    exact dist_eq_zero.mp (by rw [← hi x hx y hy,he',dist_self])
  refine ⟨hImage ▸ e.toHomeomorph.isOpenMap _ (IsUltrametricDist.isOpen_closedBall _ hr.ne'),
    hinj,?_,?_⟩
  · rw [← hcomp]
    exact e.continuous.comp_continuousOn hcont
  rw [hImage,← hcomp,← AEMeasurable.map_map_of_aemeasurable e.continuous.measurable.aemeasurable hm,hmap]
  have hrestrict := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.restrict_map μ
    (e '' closedBall (g a) r)
  change (μ.map e).restrict (e '' closedBall (g a) r) =
    (μ.restrict (e ⁻¹' (e '' closedBall (g a) r))).map e at hrestrict
  rw [e.injective.preimage_image,hlinear,Measure.restrict_smul] at hrestrict
  exact hrestrict.symm

end GeneralJacobian

section NativeLocalField

open NumberField TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {d : ℕ}

local notation "F" => v.place.Completion
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace v.place.Completion X] [FiniteDimensional v.place.Completion X]
variable [MeasurableSpace X] [BorelSpace X]

/-- The exact determinant multiplier for an invertible linear map on a
finite-dimensional local vector space and any additive Haar measure. -/
theorem map_localHaar_linear (μ : Measure X) [μ.IsAddHaarMeasure] (e : X ≃L[F] X) :
    μ.map e = ENNReal.ofReal ((v.place.moduleCharacter (LinearMap.det e.toLinearEquiv.toLinearMap))⁻¹) • μ := by
  let b := (Module.finBasis F X).equivFun.toContinuousLinearEquiv
  let L := b.symm.trans (e.trans b)
  let A := LinearMap.toMatrix' L.toLinearEquiv.toLinearMap
  have hdetEq : A.det = LinearMap.det e.toLinearEquiv.toLinearMap := by
    rw [show A.det=LinearMap.det L.toLinearEquiv.toLinearMap from LinearMap.det_toMatrix' _]
    exact LinearMap.det_conj e.toLinearEquiv.toLinearMap b.toLinearEquiv
  have hdet : A.det≠0 := by
    rw [hdetEq]
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot.mpr e.injective)
  let ν := μ.map b
  let : ν.IsAddHaarMeasure := b.isAddHaarMeasure_map μ
  have hmap := map_vectorHaar_toLin v.place A hdet ν
  rw [show Matrix.toLin' A = L.toLinearEquiv.toLinearMap from Matrix.toLin'_toMatrix' _,hdetEq] at hmap
  apply b.toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_injective
  change (μ.map e).map b = (ENNReal.ofReal ((v.place.moduleCharacter (LinearMap.det e.toLinearEquiv.toLinearMap))⁻¹) • μ).map b
  rw [Measure.map_map b.continuous.measurable e.continuous.measurable,
    Measure.map_smul _ b.continuous.measurable.aemeasurable]
  have he : b ∘ e = L ∘ b := by funext x; simp [L]
  rw [he,← Measure.map_map L.continuous.measurable b.continuous.measurable]
  exact hmap

/-- The native local-field Jacobian on every sufficiently small closed
ball, for an arbitrary additive Haar normalization in the chosen norm. -/
theorem local_vectorHaar_jacobian [IsUltrametricDist X] [ProperSpace X] [SecondCountableTopology X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {f : X → X} {a : X} (e : X ≃L[F] X)
    (hf : HasStrictFDerivAt f e.toContinuousLinearMap a) :
    ∃ R>0, ∀ r, 0 < r → r ≤ R → IsOpen (f '' closedBall a r) ∧
      Set.InjOn f (closedBall a r) ∧ ContinuousOn f (closedBall a r) ∧
      (μ.restrict (closedBall a r)).map f =
      ENNReal.ofReal ((v.place.moduleCharacter (LinearMap.det e.toLinearEquiv.toLinearMap))⁻¹) •
        μ.restrict (f '' closedBall a r) :=
  eventually_map_restrict_of_strict_equiv μ e hf _ (map_localHaar_linear v μ e)

end NativeLocalField

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
