/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryCollarCurves

/-! # Native maximal interior flow agrees with the actual signed collar -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
namespace StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M] [T2Space M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap
local notation "A" => StaticInterior C
local notation "I₀" => 𝓘(ℝ,Euc3)
local notation "ι" => (StaticInterior.val (N:=C))

def collarShift (s : Bool) (a t : ℝ) : ℝ := if s then a+t else a-t

def collarShiftInterval (s : Bool) (a r : ℝ) : Set ℝ :=
  if s then Ioo (-a) (r-a) else Ioo (a-r) a

def collarFaceTime (s : Bool) (a : ℝ) : ℝ := if s then -a else a

theorem mem_collarShiftInterval (s : Bool) (a r t : ℝ) :
    t∈collarShiftInterval s a r ↔ 0<collarShift s a t ∧ collarShift s a t<r := by
  cases s <;> simp [collarShiftInterval,collarShift] <;> constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem collarShiftInterval_open (s : Bool) (a r : ℝ) :
    IsOpen (collarShiftInterval s a r) := by cases s <;> exact isOpen_Ioo

theorem collarShiftInterval_ordConnected (s : Bool) (a r : ℝ) :
    (collarShiftInterval s a r).OrdConnected := by cases s <;> exact ordConnected_Ioo

theorem collarShift_zero (s : Bool) (a : ℝ) : collarShift s a 0=a := by cases s <;> simp [collarShift]

theorem collarShift_face (s : Bool) (a : ℝ) : collarShift s a (collarFaceTime s a)=0 := by
  cases s <;> simp [collarShift,collarFaceTime]

theorem collarShift_smooth (s : Bool) (a : ℝ) : ContDiff ℝ ∞ (collarShift s a) := by
  cases s
  · change ContDiff ℝ ∞ (fun t : ℝ=>a-t); fun_prop
  · change ContDiff ℝ ∞ (fun t : ℝ=>a+t); fun_prop

theorem collar_native_flow_agrees {z : C} {s : Bool}
    (B : NativeBoundaryCollar z (inwardLine S hgap s)) {r a : ℝ}
    (_hr : 0<r) (hrect : ball (0,B.b) r⊆B.model.source) {y : HalfSpaceTangentialEuc}
    (hy : y∈ball B.b r) (ha : 0<a) (har : a<r) (p : A)
    (hp : ι p=B.point (a,y)) :
    ∀ t∈collarShiftInterval s a r, t∈timeDomain S hgap p ∧
      coverTrajectory S hgap p t=B.point (collarShift s a t,y) := by
  let J := collarShiftInterval s a r
  let γ : ℝ→A := fun t=>B.interiorCurve p y (collarShift s a t)
  have hDom (t : ℝ) (ht : t∈J) : (collarShift s a t,y)∈B.domain := by
    have h := (mem_collarShiftInterval s a r t).mp ht
    refine ⟨hrect ?_,h.1.le,mem_univ _⟩
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos h.1,max_lt_iff]
    exact ⟨h.2,hy⟩
  have hγVal (t : ℝ) (ht : t∈J) : ι (γ t)=B.point (collarShift s a t,y) :=
    B.interiorCurve_val p (z:=(collarShift s a t,y)) (hDom t ht)
      ((mem_collarShiftInterval s a r t).mp ht).1
  have h0 : (0:ℝ)∈J := (mem_collarShiftInterval s a r 0).mpr (by rw [collarShift_zero]; exact ⟨ha,har⟩)
  have hγ0 : γ 0=p := by
    apply StaticInterior.val_injective
    rw [hγVal _ h0,collarShift_zero,hp]
  have hsol : IsMIntegralCurveOn γ (interiorLine S hgap) J := by
    intro t ht
    have hd := B.interiorCurve_integral p (z:=(collarShift s a t,y)) (hDom t ht)
      ((mem_collarShiftInterval s a r t).mp ht).1
    have hdT : HasDerivAt (collarShift s a) (if s then 1 else -1) t := by
      cases s
      · change HasDerivAt (fun v : ℝ=>a-v) (-1) t
        exact (hasDerivAt_id t).const_sub a
      · change HasDerivAt (fun v : ℝ=>a+v) 1 t
        exact (hasDerivAt_id t).const_add a
    have hγ := hd.comp t hdT.hasFDerivAt.hasMFDerivAt
    have heq : ((1:ℝ→L[ℝ]ℝ).smulRight
        (StaticInterior.field (inwardLine S hgap s) (γ t))) ∘L
        (ContinuousLinearMap.toSpanSingleton ℝ (if s then 1 else -1)) =
        (1:ℝ→L[ℝ]ℝ).smulRight (interiorLine S hgap (γ t)) := by
      apply ContinuousLinearMap.ext_ring
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.toSpanSingleton_apply,one_smul,one_apply_eq_self]
      cases s <;> simp [inwardLine,StaticInterior.field,interiorLine,VectorField.mpullback_neg_apply]
    have hg : HasMFDerivAt 𝓘(ℝ,ℝ) I₀ γ t
        ((1:ℝ→L[ℝ]ℝ).smulRight (interiorLine S hgap (γ t))) := heq ▸ hγ
    exact hg.hasMFDerivWithinAt
  have h := (interiorFlow S hgap).maximal (collarShiftInterval_open s a r)
    (collarShiftInterval_ordConnected s a r) h0 hγ0 hsol
  intro t ht
  exact ⟨h.1 ht, (congrArg ι (h.2 ht)).trans (hγVal t ht)⟩

/-- The actual time at the collar's face is not in the maximal interior
    domain. The equality on the adjoining open interval gives the actual
    boundary limit, independently of any global product. -/
theorem collar_native_flow_face {z : C} {s : Bool}
    (B : NativeBoundaryCollar z (inwardLine S hgap s)) {r a : ℝ}
    (hr : 0<r) (hrect : ball (0,B.b) r⊆B.model.source) {y : HalfSpaceTangentialEuc}
    (hy : y∈ball B.b r) (ha : 0<a) (har : a<r) (p : A) (hp : ι p=B.point (a,y)) :
    Tendsto (coverTrajectory S hgap p)
      (𝓝[collarShiftInterval s a r] (collarFaceTime s a)) (𝓝 (B.point (0,y))) ∧
    collarFaceTime s a∉timeDomain S hgap p := by
  let J := collarShiftInterval s a r
  let e := collarFaceTime s a
  let v : ℝ→CollarCoord := fun t=>(collarShift s a t,y)
  have hv0 : v e=(0,y) := Prod.ext (collarShift_face s a) rfl
  have hy0 : (0,y)∈B.domain := ⟨hrect (by
    simpa only [mem_ball,dist_prod_same_left] using hy),le_rfl,mem_univ _⟩
  have hvN : Tendsto v (𝓝[J] e) (𝓝[B.domain] (0,y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [←hv0]
      exact ((collarShift_smooth s a).continuous.prodMk continuous_const).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h := (mem_collarShiftInterval s a r t).mp ht
      refine ⟨hrect ?_,h.1.le,mem_univ _⟩
      rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos h.1,max_lt_iff]
      exact ⟨h.2,hy⟩
  have hlim := (B.point_continuousOn _ hy0).tendsto.comp hvN
  have heq : coverTrajectory S hgap p=ᶠ[𝓝[J] e] B.point ∘ v := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (collar_native_flow_agrees S hgap B hr hrect hy ha har p hp t ht).2
  have hlim' := hlim.congr' heq.symm
  refine ⟨hlim',?_⟩
  intro hte
  have hO : IsOpen (timeDomain S hgap p) :=
    (interiorFlow S hgap).open_domain.preimage (continuous_id.prodMk continuous_const)
  have hcont := ((coverTrajectory_smooth S hgap p).contMDiffAt (hO.mem_nhds hte)).continuousAt
  have : NeBot (𝓝[J] e) := by
    cases s
    · exact right_nhdsWithin_Ioo_neBot (by linarith : a-r<a)
    · exact left_nhdsWithin_Ioo_neBot (by linarith : -a<r-a)
  have hh := tendsto_nhds_unique hlim' (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hbd : B.point (0,y)∈I3.boundary C := (B.point_boundary_iff _ hy0).mpr rfl
  have hi : coverTrajectory S hgap p e∈I3.interior C := StaticInterior.val_mem _
  rw [hh] at hbd
  exact Set.disjoint_left.mp I3.disjoint_interior_boundary hi hbd

end StaticEigenlineCover
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
