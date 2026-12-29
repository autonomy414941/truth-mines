module
public import TruthMines.Results.MyersPerryRigidity.VelocityFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth dependence on the chosen finite-dimensional family of central velocities. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open TruthMines.Core.Analysis.ODE
namespace Returns

variable {D : Tube} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q]

variable (σ : Q →ₗ[ℝ] fields D)

theorem smooth_family :
    ContDiffOn ℝ ∞ (fun p : Q × Vec5 => (σ p.1).val p.2) (univ ×ˢ D.region) := by
  let b := Module.finBasis ℝ Q
  have he : (fun p : Q × Vec5 => (σ p.1).val p.2) =
      fun p => ∑ i, b.coord i p.1 • (σ (b i)).val p.2 := by
    funext p
    have hh := congrArg σ (b.sum_repr p.1)
    rw [map_sum] at hh
    simp only [map_smul] at hh
    conv_lhs => rw [← hh]
    simp [Module.Basis.coord_apply]
  rw [he]
  refine ContDiffOn.sum fun i _ => ?_
  have hx : direction D (σ (b i)).val := (σ (b i)).property
  have hy : ContDiff ℝ ∞ (b.coord i) := (b.coord i).toContinuousLinearMap.contDiff
  exact (hy.comp contDiff_fst).contDiffOn.smul (hx.smooth.comp contDiffOn_snd
    (fun _ hx => hx.2))

def family (w : Q) : ℝ → VecField5 :=
  (show direction D (σ w).val from (σ w).property).choose

omit [FiniteDimensional ℝ Q] in
theorem family_generates (w : Q) : generates D (σ w).val (family σ w) :=
  (show direction D (σ w).val from (σ w).property).choose_spec

def expMap (w : Q) := family σ w 1

theorem smooth_expMap :
    ContDiffOn ℝ ∞ (fun p : Q × Vec5 => expMap σ p.1 p.2) (univ ×ˢ D.region) := by
  let I := Ioo (-2:ℝ) 2
  let V := (univ : Set ℝ) ×ˢ D.region ×ˢ (univ : Set Q)
  let f := fun p : ℝ × Vec5 × Q => (σ p.2.2).val p.2.1
  let Φ := fun (s s₀ : ℝ) (x : Vec5) (w : Q) => family σ w (s-s₀) x
  have ho : IsOpen V := isOpen_univ.prod (D.open_region.prod isOpen_univ)
  have hf : ContDiffOn ℝ ∞ f V := (smooth_family σ).comp
    (contDiffOn_snd.snd.prodMk contDiffOn_snd.fst) (fun _ hx => ⟨mem_univ _,hx.2.1⟩)
  have hd {s s₀ : ℝ} {x : Vec5} {w : Q} (_ : s ∈ I) (_ : s₀ ∈ I)
      (hx : x ∈ D.region) (_ : w ∈ univ) :
      HasDerivAt (fun z => Φ z s₀ x w) (f (s,Φ s s₀ x w,w)) s := by
    simpa [Φ,f,Function.comp_def] using
      ((family_generates σ w).1.ode x hx (s-s₀)).scomp s ((hasDerivAt_id' s).sub_const s₀)
  have hs := contDiffOn_flow_of_hasDerivAt (Φ := Φ) (by simp) le_rfl ho hf
    D.open_region isOpen_univ (fun {_ _ _ w} _ _ hx _ =>
      ⟨mem_univ _,(family_generates σ w).1.maps _ hx,mem_univ _⟩)
    (fun {_ _ w} _ hx _ => by simp [Φ,(family_generates σ w).1.initial _ hx]) hd
  have H : ContDiffOn ℝ ∞
      (fun p : Q × Vec5 => ((1:ℝ),(0:ℝ),p.2,p.1)) (univ ×ˢ D.region) := by fun_prop
  have hh := hs.comp H (fun _ hx => ⟨by norm_num [I],by norm_num [I],hx.2,mem_univ _⟩)
  simpa only [Φ,Function.comp_def,sub_zero,expMap] using hh

omit [FiniteDimensional ℝ Q] in
theorem exp_line (w : Q) (s : ℝ) :
    EqOn (expMap σ (s • w)) (family σ w s) D.region := by
  intro x hx
  have hb := ((family_generates σ w).scale s).1
  have ha := (family_generates σ (s • w)).1
  have he : (σ (s • w)).val = s • (σ w).val := by rw [map_smul]; rfl
  rw [he] at ha
  have h := ha.agree (f := fun t => family σ w (t*s) x) hx
    (fun t _ => ⟨hb.ode _ hx t,hb.maps _ hx⟩) (hb.initial _ hx) 1
  simpa only [one_mul,expMap] using h

omit [FiniteDimensional ℝ Q] in
theorem exp_zero : EqOn (expMap σ 0) id D.region := by
  intro x hx
  simpa only [id_eq,zero_smul,(family_generates σ 0).1.initial _ hx] using exp_line σ 0 0 hx

end Returns

end TruthMines.Results.MyersPerryRigidity
