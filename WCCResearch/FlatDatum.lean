module
public import WCCResearch.DataBaire

/-!
# A concrete vacuum datum for the Baire theorem

The zero weighted jet is attained. In particular a residual property really does
have a witness. This calculation does not make any assertion about developments.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

local notation "I" => 𝓘(ℝ,Space)
local notation "TS" => TangentSpace I

theorem flat_pos (p u : Space) (hu : u ≠ 0) : 0 < flatField p u u :=
  real_inner_self_pos.mpr hu

def euclidean : PseudoRiemannianMetric I Space where
  form := fun p => flatField p
  smooth_form := (form_smooth_iff _).mpr (contDiff_const (c := flatField 0))
  symmetric := fun _ u v => real_inner_comm (F := Space) v u
  nondegenerate := by
    intro p
    change Function.Injective (flatField p)
    intro u v h
    by_contra he
    have hz : flatField p (u-v) = 0 := by rw [map_sub,h,sub_self]
    have ht := flat_pos p (u-v) (sub_ne_zero.mpr he)
    rw [hz] at ht
    exact lt_irrefl (0:ℝ) ht

def zeroK : ∀ p : Space, TS p →L[ℝ] TS p →L[ℝ] ℝ := fun _ => 0

theorem flat_equations (s : Slice Space) (hg : s.g = euclidean) (hk : s.K = zeroK) :
    s.equations := by
  intro p e he
  have hconst : modelField s.g = Function.const Space (flatField 0) := by rw [hg]; rfl
  have hzero : s.field = Function.const Space (0:Form) := by unfold Slice.field; rw [hk]; rfl
  have hΓ (u v x : Space) : gamma u v (oneJet (modelField s.g) x) = 0 := by
    rw [hconst]
    unfold gamma oneJet
    simp only [fderiv_const,Pi.zero_apply]
    have hl : lower u v (0 : Grad Space) = 0 := by
      apply ContinuousLinearMap.ext
      intro w
      rw [lower_apply]
      simp
    rw [hl,map_zero]
  have hc (k i j : Fin (Module.finrank ℝ Space)) (x : Space) : s.coeff e x k i j = 0 := by
    rw [Slice.coeff,coefficient_formula e s.g s.C s.hc s.ht,component,Function.comp_apply,hΓ,map_zero]
  have hr (a k i j : Fin (Module.finrank ℝ Space)) : s.rate e p a k i j = 0 := by
    change fderiv ℝ (fun x => s.coeff e x k i j) p (e a) = 0
    have eq : (fun x => s.coeff e x k i j) = Function.const Space (0:ℝ) :=
      funext (hc _ _ _)
    rw [eq,fderiv_const]
    rfl
  have hd (u v w : Space) : s.dk p u v w = 0 := by
    rw [Slice.dk_eq,hzero]
    simp [dFn]
  have hz (u v : TS p) : s.K p u v = 0 := by rw [hk]; rfl
  constructor
  · rw [s.g.meanCurvature_eq_sum s.K p e he]
    simp [Slice.ricci_eq,hr,hc,hz]
  · intro v
    rw [(s.g.meanCurvature_rate s.K s.C s.hc s.smooth p e he v).2]
    change (∑ i, s.dk p (e i) (e i) v) - ∑ i, s.dk p v (e i) (e i) = 0
    simp [hd]

def euclideanData : Data := by
  have hs : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ, Form)) ∞
      (fun p => TotalSpace.mk' Form (E := fun x : Space => TS x →L[ℝ] TS x →L[ℝ] ℝ)
        p (zeroK p)) := (form_smooth_iff zeroK).mpr (contDiff_const (c := (0:Form)))
  have h : euclidean.SatisfiesVacuumConstraints zeroK := by
    obtain ⟨C,hc,ht⟩ := AtlasConnection.existsCompatibleTorsionFree euclidean
    let s : Slice Space := ⟨euclidean,C,hc,ht,zeroK,hs⟩
    exact s.constraints (flat_equations s rfl rfl)
  let a : Datum := ⟨euclidean,flat_pos,zeroK,hs,fun _ _ _ => rfl,h⟩
  refine ⟨a,?_⟩
  intro m
  refine ⟨1,zero_lt_one,?_⟩
  intro n _ x
  have ef : firstField a - flatField = 0 := by
    change flatField - flatField = 0
    abel
  have ek : secondField a = 0 := rfl
  rw [ef,ek,iteratedFDeriv_zero]
  simp

private theorem scale_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (n : ℕ) : c • (0 : FieldDerivative F n) = 0 := smul_zero _

theorem euclidean_jet : jet euclideanData = 0 := by
  funext n
  have h : deviation euclideanData = 0 := by
    change flatField - flatField = 0
    abel
  have k : secondField euclideanData.datum = 0 := rfl
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro x
    rw [jet_fst,h,iteratedFDeriv_zero,Pi.zero_apply]
    exact scale_zero (F := Form) _ n
  · apply BoundedContinuousFunction.ext
    intro x
    rw [jet_snd,k,iteratedFDeriv_zero,Pi.zero_apply]
    exact scale_zero (F := Form) _ n

theorem data_nonempty : Nonempty Data := ⟨euclideanData⟩

end Weighted
end TruthMines.Results.WeakCosmicCensorship
