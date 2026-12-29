module
public import TruthMines.Results.MyersPerryRigidity.IsometryEquation
public import TruthMines.Results.MyersPerryRigidity.CompleteFlow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First-jet rigidity along rays propagates every period from an open band. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
namespace Rigid

variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {F : VecField5}

def fixedJets (F : VecField5) : Set Vec5 :=
  {x | F x = x ∧ fderiv ℝ F x = ContinuousLinearMap.id ℝ Vec5}

theorem Preserves.locally (d : Preserves m U F) (h : Patch m U) (hx : x ∈ U)
    (he : x ∈ fixedJets F) : fixedJets F ∈ 𝓝 x := by
  have hc (y) (hy : y ∈ U) : ContDiffAt ℝ 1 (connection m) y :=
    ((smooth_connection h).contDiffAt (h.ho.mem_nhds hy)).of_le (by simp)
  have hid : Preserves m U id := by
    refine ⟨contDiffOn_id,mapsTo_id U,fun y _ u v => ?_⟩
    rw [fderiv_id]
    rfl
  have ha : F x = id x := he.1
  have hb : fderiv ℝ F x = fderiv ℝ id x := by rw [fderiv_id]; exact he.2
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U := h.ho.mem_nhds hx
  have hf := AffineGerm.affine_maps_agree_of_first_jet (hc x hx) (hc _ (d.maps hx))
    ha hb (hev.mono fun _ hy =>
      ⟨(d.smooth.contDiffAt (h.ho.mem_nhds hy)).of_le (by simp),d.equation h hy⟩)
    (hev.mono fun _ hy =>
      ⟨contDiffAt_id,hid.equation h hy⟩)
  filter_upwards [hf] with y hy
  exact ⟨congrArg Prod.fst hy,(congrArg Prod.snd hy).trans fderiv_id⟩

theorem Preserves.propagate (d : Preserves m U F) (h : Patch m U)
    {S : Set Vec5} (hc : IsPreconnected S) (hi : S ⊆ U)
    (he : (S ∩ fixedJets F).Nonempty) : S ⊆ fixedJets F := by
  let A := U ∩ fixedJets F
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun y hy =>
    inter_mem (h.ho.mem_nhds hy.1) (d.locally h hy.1 hy.2)
  have ha : (S ∩ A).Nonempty := he.imp fun _ hy => ⟨hy.1,hi hy.1,hy.2⟩
  refine (hc.subset_of_closure_inter_subset ho ha ?_).trans inter_subset_right
  rintro y ⟨hy,hy'⟩
  have hp := hi hy'
  have hf := d.smooth.continuousOn.continuousAt (h.ho.mem_nhds hp)
  have hd := (d.smooth.fderiv_of_isOpen h.ho (by simp : ∞ + 1 ≤ ∞)).continuousOn.continuousAt
    (h.ho.mem_nhds hp)
  refine ⟨hp,?_,?_⟩
  · by_contra hn
    have hu := (hf.sub continuousAt_id).eventually_ne (sub_ne_zero.mpr hn)
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hy _ hu
    exact hz (sub_eq_zero.mpr hz'.2.1)
  · by_contra hn
    have hu := hd.eventually_ne hn
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hy _ hu
    exact hz hz'.2.2

theorem Preserves.global_identity (d : Preserves m outside F) (h : Patch m outside)
    {η : ℝ} (hη : 0 < η) (he : EqOn F id (band 1 (1+η))) : EqOn F id outside := by
  intro x hx
  have hp : 0 < radius x := zero_lt_one.trans hx
  let γ := fun s : ℝ => (s / radius x) • x
  let S := γ '' Ioi 1
  have hc : IsPreconnected S :=
    isPreconnected_Ioi.image γ (by unfold γ; fun_prop)
  have hr (s) (hs : 1 < s) : radius (γ s) = s := by
    have hn := zero_lt_one.trans hs
    rw [show γ s = (s / radius x) • x from rfl,Optics.radius_mul (div_pos hn hp),div_mul_cancel₀ _ hp.ne']
  have hi : S ⊆ outside := by
    rintro _ ⟨s,hs,rfl⟩
    change 1 < radius (γ s)
    rwa [hr s hs]
  let a := 1 + η/2
  have ha : 1 < a := by unfold a; linarith
  have hb : γ a ∈ band 1 (1+η) := by
    change 1 < radius (γ a) ∧ radius (γ a) < 1+η
    rw [hr _ ha]
    exact ⟨ha,by unfold a; linarith⟩
  have he' := he.eventuallyEq_of_mem ((Sweep.open_band _ _).mem_nhds hb)
  have hne : (S ∩ fixedJets F).Nonempty :=
    ⟨γ a,⟨a,ha,rfl⟩,he hb,he'.fderiv_eq.trans fderiv_id⟩
  have hm : x ∈ S := ⟨radius x,hx,by simp [γ,hp.ne']⟩
  exact (d.propagate h hc hi hne hm).1

end Rigid

end TruthMines.Results.MyersPerryRigidity
