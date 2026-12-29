module
public import TruthMines.Results.MyersPerryRigidity.CompleteFlow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth action laws and agreement with the selected germ by ODE uniqueness. -/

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
open TruthMines.Core.Analysis.ODE
namespace Flow

variable {Z : VecField5} {U : Set Vec5} {F : ℝ → VecField5} {m : Sym2Field5} {x : Vec5}

theorem Solves.joint (d : Solves Z U F) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vec5 => F p.1 p.2) (univ ×ˢ U) := by
  rintro ⟨t,x⟩ ⟨_,hx⟩
  let I := Ioo (min 0 t - 1) (max 0 t + 1)
  have hi : (0:ℝ) ∈ I := ⟨(sub_lt_self _ one_pos).trans_le (min_le_left _ _),
    (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)⟩
  have ht : t ∈ I := ⟨(sub_lt_self _ one_pos).trans_le (min_le_right _ _),
    (le_max_right _ _).trans_lt (lt_add_of_pos_right _ one_pos)⟩
  let V := (univ : Set ℝ) ×ˢ U ×ˢ (univ : Set ℝ)
  let π := (ContinuousLinearMap.fst ℝ Vec5 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (Vec5 × ℝ))
  have hV : IsOpen V := isOpen_univ.prod (d.openSet.prod isOpen_univ)
  have hv : ContDiffOn ℝ ∞ (Z ∘ π) V :=
    d.smooth.comp π.contDiff.contDiffOn (fun _ hy => hy.2.1)
  let Φ : ℝ → ℝ → Vec5 → ℝ → Vec5 := fun s s₀ y _ => F (s-s₀) y
  have hm {s s₀ : ℝ} {y : Vec5} {p : ℝ} (_ : s ∈ I) (_ : s₀ ∈ I)
      (hy : y ∈ U) (_ : p ∈ univ) : (s,Φ s s₀ y p,p) ∈ V :=
    ⟨mem_univ _,d.maps _ hy,mem_univ _⟩
  have he {s₀ : ℝ} {y : Vec5} {p : ℝ} (_ : s₀ ∈ I)
      (hy : y ∈ U) (_ : p ∈ univ) : Φ s₀ s₀ y p = y := by simp [Φ,d.initial _ hy]
  have hd {s s₀ : ℝ} {y : Vec5} {p : ℝ} (_ : s ∈ I) (_ : s₀ ∈ I)
      (hy : y ∈ U) (_ : p ∈ univ) :
      HasDerivAt (fun z => Φ z s₀ y p) ((Z ∘ π) (s,Φ s s₀ y p,p)) s := by
    simpa [Φ,π,Function.comp_def] using (d.ode y hy (s-s₀)).scomp s ((hasDerivAt_id' s).sub_const s₀)
  have H := contDiffOn_flow_of_hasDerivAt (Φ := Φ) (by simp) le_rfl
    hV hv d.openSet isOpen_univ hm he hd
  have ho := (show IsOpen (I ×ˢ I ×ˢ U ×ˢ (univ : Set ℝ)) from
    isOpen_Ioo.prod (isOpen_Ioo.prod (d.openSet.prod isOpen_univ)))
  let B : ℝ × Vec5 → ℝ × ℝ × Vec5 × ℝ := fun p => (p.1,0,p.2,0)
  have hb : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have hm' : B (t,x) ∈ I ×ˢ I ×ˢ U ×ˢ (univ : Set ℝ) := ⟨ht,hi,hx,mem_univ _⟩
  have hh := (H.contDiffAt (ho.mem_nhds hm')).comp (t,x) hb.contDiffAt
  simpa only [Φ,Function.comp_def,B,sub_zero] using hh.contDiffWithinAt
    (s := (univ : Set ℝ) ×ˢ U)

theorem Solves.agree (d : Solves Z U F) (hx : x ∈ U) {f : ℝ → Vec5}
    (hf : solution Z U f univ) (he : f 0 = x) (t : ℝ) : F t x = f t := by
  have h : System Z U := ⟨d.openSet,d.smooth⟩
  have h₀ : solution Z U (fun s => F s x) univ :=
    fun s _ => ⟨d.ode x hx s,d.maps s hx⟩
  exact (h.from_global h₀ (d.initial _ hx) t).symm.trans (h.from_global hf he t)

theorem Solves.add (d : Solves Z U F) (s t : ℝ) (hx : x ∈ U) :
    F (s+t) x = F s (F t x) := by
  symm
  apply d.agree (f := fun a => F (a+t) x) (d.maps t hx) _ (by rw [zero_add])
  intro a _
  have hd := (d.ode x hx (a+t)).scomp a ((hasDerivAt_id' a).add_const t)
  rw [one_smul] at hd
  exact ⟨hd,d.maps _ hx⟩

theorem Solves.commute (d : Solves Z outside F) (hz : stationaryOn Z outside)
    (s t : ℝ) (hx : x ∈ outside) : F s (translate t x) = translate t (F s x) := by
  have ht (y) (hy : y ∈ outside) : translate t y ∈ outside := by
    change 1 < radius (translate t y)
    rwa [Optics.radius_translate]
  apply d.agree (f := fun a => translate t (F a x)) (ht x hx) _ (by rw [d.initial _ hx])
  intro a _
  rw [hz _ (d.maps a hx)]
  exact ⟨(d.ode _ hx _).add_const _,ht _ (d.maps _ hx)⟩

theorem Solves.on_region (d : Solves Z outside F) (P : PeriodicGerm m)
    (he : EqOn Z P.field (band 1 (1+P.width))) (t : ℝ) : EqOn (F t) (P.flow t) P.region :=
  fun _ hx => d.agree (P.inside hx).1 (germ_orbit P he hx) (P.flow_zero _ hx) t

end Flow

end TruthMines.Results.MyersPerryRigidity
