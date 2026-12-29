module
public import TruthMines.Results.MyersPerryRigidity.HomogeneousTransport
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Include smooth forcing using one extra constant component. -/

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
open Optics
open Radial
open Congruence
namespace Crossing

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {X : VecField5} {F : Vec5 × Y → Y} {R a : ℝ} {U : Set Vec5} {u : Vec5 → Y}

def affineRhs (F : Vec5 × Y → Y) (U : Set Vec5) :=
  ∀ x ∈ U, ∀ (c : ℝ) (y : Y), F (x,c • y) = c • F (x,y) + (1-c) • F (x,0)

def augmented (F : Vec5 × Y → Y) (q : Vec5 × Y × ℝ) : Y × ℝ :=
  (F (q.1,q.2.1) + (q.2.2-1) • F (q.1,0),0)

theorem Coeff.aug (h : Coeff F U) : Coeff (augmented F) U := by
  refine ⟨?_,fun x hx t p => ?_⟩
  · exact ((h.smooth.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst)
      (fun _ hp => ⟨hp.1,mem_univ _⟩)).add ((contDiffOn_snd.snd.sub contDiffOn_const).smul
        (h.smooth.comp (contDiffOn_fst.prodMk contDiffOn_const) (fun _ hp =>
          ⟨hp.1,mem_univ _⟩)))).prodMk contDiffOn_const
  · simp only [augmented,h.stable x hx]

theorem aug_homogeneous (h : affineRhs F U) : homogeneous (augmented F) U := by
  intro x hx c p
  apply Prod.ext
  · change F (x,c • p.1) + (c*p.2-1) • F (x,0) = c • (F (x,p.1) + (p.2-1) • F (x,0))
    rw [h _ hx]
    module
  · exact (smul_zero c).symm

theorem Outward.restrict {b : ℝ} (h : Outward X R a) (hb : 0 < b) (hn : b ≤ a) :
    Outward X R b :=
  ⟨hb,hn.trans_lt h.small,h.smooth.mono (Radial.sub hn),
    fun _ hx => h.stable _ (Radial.sub hn hx),fun _ hx => h.rate _ (Radial.sub hn hx)⟩

theorem locally_constant [FiniteDimensional ℝ Y] (h : Outward X R a)
    (hu : Data u (zone R a)) (hd : ∀ x ∈ zone R a, fderiv ℝ u x (X x) = 0)
    {c : Y} (he : ∀ x ∈ inner R a, u x = c) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ ∀ x ∈ zone R b, u x = c := by
  have hF : Coeff (fun _ : Vec5 × Y => (0:Y)) (zone R a) :=
    ⟨contDiffOn_const,fun _ _ _ _ => rfl⟩
  have hc : Data (fun _ => c) (zone R a) := ⟨contDiffOn_const,fun _ _ _ => rfl⟩
  exact agree h hF hu hc hd (fun _ _ => by simp) (fun _ hx => he _ hx)

theorem solves.aug (ho : IsOpen U) (hu : Data u U) (hd : solves X F u U) :
    solves X (augmented F) (fun x => (u x,(1:ℝ))) U := by
  intro x hx
  have h := (hu.smooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have h' := h.hasFDerivAt.prodMk (hasFDerivAt_const (1:ℝ) x)
  rw [h'.fderiv]
  simp [augmented,hd x hx]

theorem extend_affine [FiniteDimensional ℝ Y] (h : Outward X R a)
    (hF : Coeff F (zone R a)) (hm : affineRhs F (zone R a))
    (hu : Data u (inner R a)) (hd : solves X F u (inner R a)) :
    extendsAcross X F R a u := by
  have h₀ : Data (fun x => (u x,(1:ℝ))) (inner R a) :=
    ⟨hu.smooth.prodMk contDiffOn_const,fun _ hx t => Prod.ext (hu.stable _ hx t) rfl⟩
  obtain ⟨b,hb,ha,v,hv,hv',he⟩ := extend_homogeneous h hF.aug (aug_homogeneous hm) h₀
    (hd.aug (Sweep.open_band _ _) hu)
  have h₁ : Data (fun x => (v x).1) (zone R b) :=
    ⟨hv.smooth.fst,fun _ hx t => congrArg Prod.fst (hv.stable _ hx t)⟩
  have h₂ : Data (fun x => (v x).2) (zone R b) :=
    ⟨hv.smooth.snd,fun _ hx t => congrArg Prod.snd (hv.stable _ hx t)⟩
  have hdv {x} (hx : x ∈ zone R b) :=
    ((hv.smooth.contDiffAt ((open_zone _ _).mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  have hu₂ (x) (hx : x ∈ zone R b) :
      fderiv ℝ (fun x => (v x).2) x (X x) = 0 := by
    rw [(hdv hx).snd.fderiv,ContinuousLinearMap.comp_apply,hv' _ hx]
    rfl
  obtain ⟨c,hc,hc',hC⟩ := locally_constant (h.restrict hb ha.le) h₂ hu₂ (c := 1)
    (fun _ hx => congrArg Prod.snd (he hx))
  refine ⟨c,hc,hc'.trans ha,_,h₁.restrict (Radial.sub hc'.le),?_,
    fun x hx => congrArg Prod.fst (he (smaller hc'.le hx))⟩
  intro x hx
  have hx' := Radial.sub hc'.le hx
  rw [(hdv hx').fst.fderiv,ContinuousLinearMap.comp_apply,hv' _ hx']
  change F (x,(v x).1) + ((v x).2 - 1) • F (x,0) = _
  rw [hC _ hx,sub_self,zero_smul,add_zero]

end Crossing

end TruthMines.Results.MyersPerryRigidity
