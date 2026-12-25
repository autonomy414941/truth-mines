module

public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.Dimension
public import TruthMines.Core.Geometry.Lorentzian.FlatModelConnection
import Mathlib.Tactic.FinCases

/-! # Sharpness of the Killing dimension bound on the actual flat metric -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.KillingTransport.Minkowski
abbrev Spacetime := ℝ × (Fin 3 → ℝ)
local notation "J" => 𝓘(ℝ,Spacetime)
local notation "D" => AtlasConnection.chosenFlat (E := Spacetime) (M := Spacetime)

private def skewEntries (y : Fin 6 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, y 0, y 1, y 2],
    ![-y 0, 0, y 3, y 4],
    ![-y 1, -y 3, 0, y 5],
    ![-y 2, -y 4, -y 5, 0]]

private theorem skewEntries_add (y : Fin 6 → ℝ) (i j : Fin 4) :
    skewEntries y i j + skewEntries y j i = 0 := by
  fin_cases i <;> fin_cases j <;> simp [skewEntries]

private theorem skewEntries_pair (y : Fin 6 → ℝ) (l : Fin 6) :
    skewEntries y (independentPairs l).1 (independentPairs l).2 = y l := by
  fin_cases l <;> simp [skewEntries, independentPairs]

/-- Any ten admissible jet coordinates are realized by an actual affine
Killing vector field in the smooth Minkowski model. -/
theorem flat_killing_jet_surjective (g : LorentzianMetric J Spacetime)
    (eval : ∀ p u v : Spacetime, g.form p u v = -u.1 * v.1 + ∑ i, u.2 i * v.2 i)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace J (0 : Spacetime))) :
    Function.Surjective (killingJetCoordinates g.toPseudoRiemannianMetric D 0 b) := by
  intro ⟨x,y⟩
  let Q (i : Fin 4) : Module.Dual ℝ Spacetime :=
    ∑ j, skewEntries y i j • b.coord j
  let A : Spacetime →ₗ[ℝ] Spacetime := b.constr ℝ
    (fun i => (g.toPseudoRiemannianMetric.musical (0 : Spacetime)).symm (Q i))
  let v : Spacetime := ∑ i, x i • b i
  let K : PseudoRiemannianMetric.TangentField J Spacetime := fun q => v + A q
  have dK (p : Spacetime) : D K p = A.toContinuousLinearMap := by
    rw [AtlasConnection.chosenFlat_model_eq_fderiv]
    exact (A.toContinuousLinearMap.hasFDerivAt.const_add v).fderiv
  have smooth : ContMDiff J (𝓘(ℝ,Spacetime)).tangent ∞ (T% K) := by
    intro p
    have h : ContDiffAt ℝ ∞ (fun q : Spacetime => v + A q) p :=
      contDiffAt_const.add A.toContinuousLinearMap.contDiff.contDiffAt
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr h
  have entries (i j : Fin 4) : g.form 0 (A (b i)) (b j) = skewEntries y i j := by
    have e := congrArg (fun l : Module.Dual ℝ Spacetime => l (b j))
      ((g.toPseudoRiemannianMetric.musical (0:Spacetime)).apply_symm_apply (Q i))
    change g.form 0 ((g.toPseudoRiemannianMetric.musical (0:Spacetime)).symm (Q i)) (b j)
      = Q i (b j) at e
    have h : A (b i) = (g.toPseudoRiemannianMetric.musical (0:Spacetime)).symm (Q i) := by
      exact b.constr_basis ℝ _ i
    rw [h,e]
    change (∑ k : Fin 4, skewEntries y i k • b.coord k) (b j) = _
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    change ∑ k : Fin 4, skewEntries y i k * (b.repr (b j)) k = _
    rw [b.repr_self]
    simp [Finsupp.single_apply]
  have sk : ∀ u w : Spacetime, g.form 0 (A u) w + g.form 0 (A w) u = 0 := by
    intro u w
    let B : Spacetime →L[ℝ] Spacetime →L[ℝ] ℝ := (g.form 0).comp A.toContinuousLinearMap
    have h : B + B.flip = 0 := by
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro i
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro j
      change g.form 0 (A (b i)) (b j) + g.form 0 (A (b j)) (b i) = 0
      rw [entries,entries]
      exact skewEntries_add y i j
    exact DFunLike.congr_fun (DFunLike.congr_fun h u) w
  have deform (p : Spacetime) : g.toPseudoRiemannianMetric.deformation D K p = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    unfold PseudoRiemannianMetric.deformation
    rw [dK]
    change g.form p (A u) w + g.form p (A w) u = 0
    have q := sk u w
    rw [eval,eval] at q ⊢
    exact q
  let k : killingSubmodule g.toPseudoRiemannianMetric D := ⟨K,smooth,deform⟩
  refine ⟨k, ?_⟩
  apply Prod.ext
  · funext i
    change b.coord i (v + A 0) = x i
    rw [map_zero,add_zero]
    simp [v,Finsupp.single_apply,Module.Basis.coord_apply]
  · funext l
    change g.form 0 (D K 0 (b (independentPairs l).1)) (b (independentPairs l).2) = y l
    rw [dK]
    change g.form 0 (A (b (independentPairs l).1)) (b (independentPairs l).2) = y l
    rw [entries,skewEntries_pair]

/-- The space of actual smooth Killing fields of the standard four-dimensional
Minkowski metric has dimension exactly ten. This proves sharpness of the
general upper bound in the same intrinsic interface. -/
theorem flat_killing_dimension_eq_ten :
    ∃ g : LorentzianMetric J Spacetime,
      (∀ p u v : Spacetime, g.form p u v = -u.1 * v.1 + ∑ i, u.2 i * v.2 i) ∧
      Module.finrank ℝ (killingSubmodule g.toPseudoRiemannianMetric D) = 10 := by
  obtain ⟨g,eval,_⟩ := MinkowskiWitness.flat_slice_pairing 3
  have hdim : Module.finrank ℝ Spacetime = 4 := by
    norm_num [Spacetime,Module.finrank_prod,Module.finrank_fin_fun]
  have compat : g.toPseudoRiemannianMetric.Compatible D :=
    AtlasConnection.chosenFlat_model_compatible_constant _ (fun p q => by
      apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro w
      exact (eval p u w).trans (eval q u w).symm)
  obtain ⟨t,htt,_⟩ := g.index_one (0 : Spacetime)
  obtain ⟨b,_,_⟩ := ObserverFrame.observer_basis_signed g hdim htt
  let L := killingJetCoordinates g.toPseudoRiemannianMetric D (0:Spacetime) b
  have inj : Function.Injective L :=
    killingJetCoordinates_injective g.toPseudoRiemannianMetric D
      AtlasConnection.chosenFlat_model_contMDiffOn compat AtlasConnection.chosenFlat_torsion 0 b
  have surj : Function.Surjective L := flat_killing_jet_surjective g eval b
  let e := LinearEquiv.ofBijective L ⟨inj,surj⟩
  refine ⟨g,eval, ?_⟩
  simpa [Module.finrank_prod,Module.finrank_fin_fun] using e.finrank_eq

end TruthMines.Core.Geometry.Lorentzian.KillingTransport.Minkowski
