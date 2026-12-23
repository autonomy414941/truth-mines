/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.GindikinKarpelevich
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-! # Genuine smooth Haar intertwiners -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Matrix MeasureTheory
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear


variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) (α : Fin n → ℂˣ)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v

theorem compactBoundByGenuineSpherical (f : UnramifiedPrincipalSeriesSpace v α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Gv,
      ‖f.val.val g‖ ≤ C * ‖(normalizedSphericalVector v α).valueAt v α g‖ := by
  have hC := ((finitePlaceIntegralSubgroup_isCompact n v).image
    (continuous_norm.comp f.property.continuous)).bddAbove
  obtain ⟨C,hC⟩ := hC
  refine ⟨max C 0,le_max_right _ _,fun g => ?_⟩
  obtain ⟨b,hb,k,hk,hg⟩ := finitePlace_iwasawa n v g
  let b' : upperBorel (F := Fv) n := ⟨b,hb⟩
  let k' : finitePlaceIntegralSubgroup n v := ⟨k,hk⟩
  change g = b'.val * k'.val at hg
  rw [hg,normalizedSphericalVector_apply]
  have hχ :
      f.val.val (b'.val * k'.val) = (normalizedUnramifiedCharacter v α b' : ℂ) * f.val.val k'.val :=
    f.val.property b' k'.val
  rw [hχ,norm_mul,mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left ((hC ⟨k,hk,rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)

def fullStandardIntertwiningKernel (w : Equiv.Perm (Fin n))
    (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) (u : inversionUnipotent Fv w) : ℂ :=
  f.val.val ((Gn.perm Fv w)⁻¹ * u.val * g)

theorem fullStandardIntertwiningKernel_integrable (w : Equiv.Perm (Fin n))
    (h : SphericalIntertwiningChamber w α) (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) :
    Integrable (fullStandardIntertwiningKernel v α w f g) (inversionUnipotentHaar v w) := by
  obtain ⟨C,_,hC⟩ := compactBoundByGenuineSpherical v α f
  have hS : Integrable (fun u => C * ‖sphericalIntertwiningKernel v w α g u‖)
      (inversionUnipotentHaar v w) := ((gindikinKarpelevich v w α h g).1.norm.const_mul C)
  apply hS.mono'
  · have hc : Continuous (fullStandardIntertwiningKernel v α w f g) :=
      f.property.continuous.comp ((continuous_const.mul continuous_subtype_val).mul_const g)
    exact hc.aestronglyMeasurable
  · exact ae_of_all _ fun u => hC ((Gn.perm Fv w)⁻¹ * u.val * g)

open Filter Topology
open scoped Topology

variable {i j : Fin n}
local notation "Bv" => upperBorel (F := Fv) n
local notation "s" => Equiv.swap i j

def fullSimpleKernel (h : IsSimpleRoot i j) (f : UnramifiedPrincipalSeriesSpace v α)
    (g : Gv) (x : Fv) : ℂ :=
  f.val.val (Gn.perm Fv s * (upperTransvection h.lt x).val * g)

def fullSimpleIntegral (h : IsSimpleRoot i j) (f : UnramifiedPrincipalSeriesSpace v α)
    (g : Gv) : ℂ :=
  ∫ x, fullSimpleKernel v α h f g x ∂unitAdditiveHaar v

theorem fullSimpleKernel_integrable (h : IsSimpleRoot i j)
    (hr : ‖(α i : ℂ) / (α j : ℂ)‖ < 1) (f : UnramifiedPrincipalSeriesSpace v α)
    (g : Gv) : Integrable (fullSimpleKernel v α h f g) (unitAdditiveHaar v) := by
  obtain ⟨C,_,hC⟩ := compactBoundByGenuineSpherical v α f
  have hS := (simpleIntertwiningKernel_integral_at v α h hr g).1.norm.const_mul C
  apply hS.mono'
  · have hT0 : Continuous (fun x : Fv => Matrix.transvection i j x) := by
      apply continuous_matrix
      intro a b
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
      by_cases he : i = a ∧ j = b
      · simp only [he]
        exact continuous_const.add continuous_id
      · simp only [he, ite_false, add_zero]
        exact continuous_const
    have hT : Continuous (fun x : Fv => (upperTransvection h.lt x).val) :=
      Units.continuous_iff.mpr ⟨hT0, hT0.comp continuous_neg⟩
    exact (f.property.continuous.comp ((continuous_const.mul hT).mul_const g)).aestronglyMeasurable
  · exact ae_of_all _ fun x => hC (Gn.perm Fv s * (upperTransvection h.lt x).val * g)

theorem fullSimpleIntegral_left (h : IsSimpleRoot i j)
    (f : UnramifiedPrincipalSeriesSpace v α) (b : Bv) (g : Gv) :
    fullSimpleIntegral v α h f (b.val * g) =
      (normalizedUnramifiedCharacter v (weylTwist s α) b : ℂ) *
        fullSimpleIntegral v α h f g := by
  let c₀ := swappedDiagonal v b s
  let a := simpleCellSlope b i j
  let d := simpleCellOffset b i j
  let C := (normalizedUnramifiedCharacter v α c₀ : ℂ)
  have he (x : Fv) : fullSimpleKernel v α h f (b.val * g) x =
      C * fullSimpleKernel v α h f g ((a : Fv) * x + d) := by
    obtain ⟨c,hc,hex⟩ := weyl_simpleCell_covariance h b x
    simp only [fullSimpleKernel]
    rw [← mul_assoc _ b.val g,hex,mul_assoc c.val]
    rw [show f.val.val (c.val * (Gn.perm Fv s *
      (upperTransvection h.lt ((a : Fv) * x + d)).val * g)) =
      (normalizedUnramifiedCharacter v α c : ℂ) * f.val.val
        (Gn.perm Fv s * (upperTransvection h.lt ((a : Fv) * x + d)).val * g)
      from f.val.property c _]
    rw [normalizedUnramifiedCharacter_eq_of_diagonal_eq v α c c₀
      (by simpa [c₀,swappedDiagonal] using hc)]
  unfold fullSimpleIntegral
  simp_rw [he]
  rw [integral_const_mul,unitAdditiveHaar_integral_affine,Complex.real_smul]
  rw [← simpleCell_inducingCharacter v α h b]
  change C * (_ * _) = (C * _) * _
  rw [mul_assoc]

theorem fullSimpleIntegral_right (h : IsSimpleRoot i j)
    (f : UnramifiedPrincipalSeriesSpace v α) (g u : Gv)
    (hu : unramifiedPrincipalSeries v α u f = f) :
    fullSimpleIntegral v α h f (g * u) = fullSimpleIntegral v α h f g := by
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change f.val.val (Gn.perm Fv s * (upperTransvection h.lt x).val * (g*u)) =
    f.val.val (Gn.perm Fv s * (upperTransvection h.lt x).val * g)
  rw [← mul_assoc]
  exact congrArg (fun f' : UnramifiedPrincipalSeriesSpace v α =>
    f'.val.val (Gn.perm Fv s * (upperTransvection h.lt x).val * g)) hu

theorem fullSimpleIntegral_locallyConstant (h : IsSimpleRoot i j)
    (f : UnramifiedPrincipalSeriesSpace v α) :
    IsLocallyConstant (fullSimpleIntegral v α h f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro g
  let S : Set Gv := {u | unramifiedPrincipalSeries v α u f = f}
  have hS : IsOpen S := unramifiedPrincipalSeries_isSmooth v α f
  have h1 : (1 : Gv) ∈ S := by simp [S]
  have ht : Tendsto (fun k : Gv => g⁻¹ * k) (𝓝 g) (𝓝 1) := by
    have hc : Continuous (fun k : Gv => g⁻¹*k) := continuous_const.mul continuous_id
    have ht' : Tendsto (fun k : Gv => g⁻¹*k) (𝓝 g) (𝓝 (g⁻¹*g)) := hc.continuousAt
    simpa only [inv_mul_cancel] using ht'
  filter_upwards [ht.eventually (hS.mem_nhds h1)] with k hk
  have hh := fullSimpleIntegral_right v α h f g (g⁻¹*k) hk
  simpa only [← mul_assoc,mul_inv_cancel,one_mul] using hh

def fullSimpleIntertwiningVector (h : IsSimpleRoot i j)
    (f : UnramifiedPrincipalSeriesSpace v α) :
    UnramifiedPrincipalSeriesSpace v (weylTwist s α) :=
  ⟨⟨fullSimpleIntegral v α h f,
     fullSimpleIntegral_left v α h f⟩, fullSimpleIntegral_locallyConstant v α h f⟩

def fullSimpleIntertwiningMap (h : IsSimpleRoot i j)
    (hr : ‖(α i : ℂ) / (α j : ℂ)‖ < 1) :
    (unramifiedPrincipalSeries v α).IntertwiningMap
      (unramifiedPrincipalSeries v (weylTwist s α)) where
  toFun := fullSimpleIntertwiningVector v α h
  map_add' f f' := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact integral_add (fullSimpleKernel_integrable v α h hr f g)
      (fullSimpleKernel_integrable v α h hr f' g)
  map_smul' z f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact integral_smul z (fullSimpleKernel v α h f g)
  isIntertwining' u := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext g
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change f.val.val (Gn.perm Fv s * (upperTransvection h.lt x).val * g * u) =
      f.val.val (Gn.perm Fv s * (upperTransvection h.lt x).val * (g*u))
    rw [mul_assoc]

def FullStandardStatement (w : Equiv.Perm (Fin n)) : Prop :=
  ∃ T : (unramifiedPrincipalSeries v α).IntertwiningMap
    (unramifiedPrincipalSeries v (weylTwist w α)),
    ∀ (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv),
      (T f).val.val g = ∫ u, fullStandardIntertwiningKernel v α w f g u ∂
        inversionUnipotentHaar v w

private theorem splitFullKernel (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (f : UnramifiedPrincipalSeriesSpace v α)
    (g : Gv) (x : Fv) (u : inversionUnipotent Fv w) :
    fullStandardIntertwiningKernel v α (s*w) f g (inversionSimpleSplitHomeomorph h w ha (x,u)) =
      fullStandardIntertwiningKernel v α w f
        (Gn.perm Fv s * (inversionSimpleSection h w ha (Multiplicative.ofAdd x)).val * g) u := by
  let P := Gn.perm Fv s
  let N := (inversionSimpleSection h w ha (Multiplicative.ofAdd x)).val
  have hP : P⁻¹ = P := by rw [← map_inv]; rfl
  change f.val.val ((Gn.perm Fv (s*w))⁻¹ * ((P * u.val * P⁻¹) * N) * g) =
    f.val.val ((Gn.perm Fv w)⁻¹ * u.val * (P * N * g))
  apply congrArg f.val.val
  rw [map_mul,_root_.mul_inv_rev]
  change (Gn.perm Fv w)⁻¹ * P⁻¹ * (P * u.val * P⁻¹ * N) * g = _
  calc
    _ = (Gn.perm Fv w)⁻¹ * u.val * (P⁻¹ * N * g) := by group
    _ = _ := by rw [hP]

theorem fullSimple_comp_standard_eval (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (hch : SphericalIntertwiningChamber (s*w) α)
    (T : (unramifiedPrincipalSeries v α).IntertwiningMap
      (unramifiedPrincipalSeries v (weylTwist w α)))
    (hT : ∀ (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv),
      (T f).val.val g = ∫ u, fullStandardIntertwiningKernel v α w f g u ∂
        inversionUnipotentHaar v w)
    (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) :
    fullSimpleIntegral v (weylTwist w α) h (T f) g =
      ∫ u, fullStandardIntertwiningKernel v α (s*w) f g u ∂inversionUnipotentHaar v (s*w) := by
  let β := weylTwist w α
  let e := inversionSimpleSplitHomeomorph (F := Fv) h w ha
  let μ := unitAdditiveHaar v
  let ν := inversionUnipotentHaar v w
  let F := fullStandardIntertwiningKernel v α (s*w) f g
  have hmap : Measure.map e (μ.prod ν) = inversionUnipotentHaar v (s*w) :=
    (inversionSimpleSplit_measurePreserving v h w ha).map_eq
  have hme : MeasurableEmbedding (fun p => e p) := e.toMeasurableEquiv.measurableEmbedding
  have hh : Integrable (F ∘ e) (μ.prod ν) := by
    apply hme.integrable_map_iff.mp
    rw [hmap]
    exact fullStandardIntertwiningKernel_integrable v α (s*w) hch f g
  have hmi : (∫ u, F u ∂Measure.map e (μ.prod ν)) =
    ∫ p, (F ∘ e) p ∂μ.prod ν := hme.integral_map F
  change fullSimpleIntegral v β h (T f) g =
    ∫ u, F u ∂inversionUnipotentHaar v (s*w)
  rw [← hmap,hmi,integral_prod _ hh]
  unfold fullSimpleIntegral
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (T f).val.val (Gn.perm Fv s * (upperTransvection h.lt x).val * g) =
    ∫ u, F (e (x,u)) ∂ν
  have hx (u : inversionUnipotent Fv w) := splitFullKernel v α w h ha f g x u
  simp_rw [show ∀ u : inversionUnipotent Fv w, F (e (x,u)) =
      fullStandardIntertwiningKernel v α w f
        (Gn.perm Fv s * (upperTransvection h.lt x).val * g) u from hx]
  exact hT f _

theorem fullStandardStatement_step (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j)
    (hch : SphericalIntertwiningChamber (s*w) α)
    (hr : ‖(weylTwist w α i : ℂ) / (weylTwist w α j : ℂ)‖ < 1)
    (hw : FullStandardStatement v α w) :
    FullStandardStatement v α (s*w) := by
  obtain ⟨T,hT⟩ := hw
  let A := (fullSimpleIntertwiningMap v (weylTwist w α) h hr).comp T
  refine ⟨(show (unramifiedPrincipalSeries v α).IntertwiningMap
    (unramifiedPrincipalSeries v (weylTwist (s*w) α)) from A),?_⟩
  exact fullSimple_comp_standard_eval v α w h ha hch T hT

private theorem identityKernel_integral (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) :
    f.val.val g =
      ∫ u, fullStandardIntertwiningKernel v α (1 : Equiv.Perm (Fin n)) f g u ∂
        inversionUnipotentHaar v (1 : Equiv.Perm (Fin n)) := by
  let H := inversionUnipotent Fv (1 : Equiv.Perm (Fin n))
  let _ := inversionUnipotent_one_subsingleton v n
  let _ := inversionUnipotentHaar_one_isProbability v n
  have hk : fullStandardIntertwiningKernel v α (1 : Equiv.Perm (Fin n)) f g =
      (fun _ : H => f.val.val g) := by
    funext u
    rw [show u = 1 from Subsingleton.elim _ _]
    simp [fullStandardIntertwiningKernel]
  rw [hk]
  change f.val.val g = ∫ _ : H, f.val.val g ∂inversionUnipotentHaar v (1 : Equiv.Perm (Fin n))
  rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

private theorem fullStandardStatement_one : FullStandardStatement v α (1 : Equiv.Perm (Fin n)) :=
  ⟨Representation.IntertwiningMap.id (unramifiedPrincipalSeries v α),identityKernel_integral v α⟩

theorem fullChamber_step (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (hc : SphericalIntertwiningChamber (s*w) α) :
    SphericalIntertwiningChamber w α ∧ ‖(weylTwist w α i : ℂ) / (weylTwist w α j : ℂ)‖ < 1 := by
  constructor
  · intro p
    simpa only [inversionRatio_step_inl w h ha α p] using
      hc (simpleMulInversionEquiv w h ha (Sum.inl p))
  · simpa only [inversionRatio_step_inr w h ha α ()] using
      hc (simpleMulInversionEquiv w h ha (Sum.inr ()))

theorem fullStandardStatement_of_chamber (w : Equiv.Perm (Fin n))
    (hw : SphericalIntertwiningChamber w α) :
    FullStandardStatement v α w := by
  obtain ⟨W⟩ := reducedSimpleWord_exists w
  induction W with
  | one => exact fullStandardStatement_one v α
  | @step w i j h ha P ih =>
    obtain ⟨hch,hr⟩ := fullChamber_step α w h ha hw
    exact fullStandardStatement_step v α w h ha hw hr (ih hch)

/-- The genuine standard intertwining map on the entire smooth induced space. -/
def fullStandardIntertwiningMap (w : Equiv.Perm (Fin n))
    (hw : SphericalIntertwiningChamber w α) :
    (unramifiedPrincipalSeries v α).IntertwiningMap
      (unramifiedPrincipalSeries v (weylTwist w α)) :=
  Classical.choose (fullStandardStatement_of_chamber v α w hw)

theorem fullStandardIntertwiningMap_eval (w : Equiv.Perm (Fin n))
    (hw : SphericalIntertwiningChamber w α) (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) :
    (fullStandardIntertwiningMap v α w hw f).val.val g =
      ∫ u, fullStandardIntertwiningKernel v α w f g u ∂inversionUnipotentHaar v w :=
  Classical.choose_spec (fullStandardStatement_of_chamber v α w hw) f g

/-- On the identity cell the actual full operator is the identity map. -/
theorem fullStandardIntertwiningMap_at_one
    (hc : SphericalIntertwiningChamber (1 : Equiv.Perm (Fin n)) α)
    (f : UnramifiedPrincipalSeriesSpace v α) :
    fullStandardIntertwiningMap v α (1 : Equiv.Perm (Fin n)) hc f = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact (fullStandardIntertwiningMap_eval v α (1 : Equiv.Perm (Fin n)) hc f g).trans
    (identityKernel_integral v α f g).symm

/-- Fubini identifies composition with one length-increasing simple step. -/
theorem fullStandardIntertwiningMap_comp_step (w : Equiv.Perm (Fin n))
    (h : IsSimpleRoot i j) (ha : w.symm i < w.symm j)
    (hc : SphericalIntertwiningChamber (s*w) α) (f : UnramifiedPrincipalSeriesSpace v α) :
    let hp := fullChamber_step α w h ha hc
    fullStandardIntertwiningMap v α (s*w) hc f =
      fullSimpleIntertwiningMap v (weylTwist w α) h hp.2
        (fullStandardIntertwiningMap v α w hp.1 f) := by
  let hp := fullChamber_step α w h ha hc
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact (fullStandardIntertwiningMap_eval v α (s*w) hc f g).trans
    (fullSimple_comp_standard_eval v α w h ha hc (fullStandardIntertwiningMap v α w hp.1)
      (fullStandardIntertwiningMap_eval v α w hp.1) f g).symm

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
