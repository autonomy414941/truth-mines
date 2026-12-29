module
public import TruthMines.Results.MyersPerryRigidity.RegularBand
public import TruthMines.Results.MyersPerryRigidity.HorizonGerm
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-! Test the four internal interfaces against the unchanged exterior claim. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Filter Topology
namespace Sweep

/-- A maximal family of mutually compatible full bands is unbounded.
Only the individual extensions, not a uniform lower bound on their widths,
are needed. -/
theorem global_field {m : Sym2Field5} (P : PeriodicGerm m) (he : canExtend m) :
    ∃ Z, StationaryKilling m outside Z ∧ EqOn Z P.field (band 1 (1+P.width)) := by
  obtain ⟨C,hi,hc,hmax⟩ := maximal_family P
  obtain ⟨Z,hZ⟩ := glue hc
  let D := Prod.fst '' C
  have h₀ : 1+P.width ∈ D := ⟨_,hi,rfl⟩
  have cover (S : Set Vec5) (hs : S ⊆ outside)
      (h : ∀ y ∈ S, ∃ R ∈ D, radius y < R) : StationaryKilling m S Z := by
    refine patching (fun x hx => ?_)
    obtain ⟨_,⟨p,hp,rfl⟩,hr⟩ := h x hx
    exact ⟨1,p.1,p.2,⟨hs hx,hr⟩,hc.1 p hp,hZ p hp⟩
  have hu : ¬BddAbove D := by
    intro hb
    have hr : 1 < sSup D := (lt_add_of_pos_right _ P.pos).trans_le (le_csSup hb h₀)
    have hk := cover (band 1 (sSup D)) (fun _ hx => hx.1)
      (fun _ hx => exists_lt_of_lt_csSup ⟨_,h₀⟩ hx.2)
    obtain ⟨R,hR,W,hw,ha⟩ := he _ hr Z hk
    have hd (p) (hp : p ∈ C) : EqOn W p.2 (band 1 p.1) := by
      intro x hx
      have ht : p.1 ≤ sSup D := le_csSup hb ⟨p,hp,rfl⟩
      exact (ha (show x ∈ band 1 (sSup D) from ⟨hx.1,hx.2.trans_le ht⟩)).trans (hZ p hp hx)
    have hmem : (R,W) ∈ C := hmax (add_chart hc hw hd) (subset_insert _ _)
      (mem_insert _ _)
    exact hR.not_ge (le_csSup hb ⟨(R,W),hmem,rfl⟩)
  exact ⟨Z,cover _ (Subset.refl _) (fun _ _ => not_bddAbove_iff.mp hu _),hZ _ hi⟩

end Sweep

/-- Internal target for completeness and isometry rigidity. Continuation
has already produced Z on the entire exterior. -/
def GlobalizeGoal : Prop :=
  ∀ (a b ε : ℝ), 0 < ε → ε ≤ 1/40 →
    ∀ (g : MetricField) (U : Set E), StationaryVacuum g U →
    Close g (reference a b) (2+(1+a^2)*(1+b^2)) ε →
    ∀ P : PeriodicGerm (g ∘ coords), ∀ Z, StationaryKilling (g ∘ coords) outside Z →
      EqOn Z P.field (band 1 (1+P.width)) → ∃ F, Rotation g F

/-- Interface check only. Each of the four arguments is an outstanding
proof obligation, none is included in the statement of the problem. -/
theorem rigidity_of_goals (germ : ExteriorGermGoal) (periodic : PeriodicGermGoal)
    (shell : ShellGoal) (globalize : GlobalizeGoal) : Claim.smoothRigidity := by
  intro a b hs hab
  obtain ⟨ε,he,hε,hc⟩ := Comparison.full_geometry a b hs hab
  refine ⟨ε,he,fun g U h hd => ?_⟩
  obtain ⟨hi,_,hp,hr⟩ := hc g U h hd
  obtain ⟨δ,hδ,hb,V,hV,hT,hk,⟨tube⟩,_⟩ := germ g U h hi
  obtain ⟨P⟩ := periodic g U h hp δ hδ hb V hV hT hk tube
  obtain ⟨Z,hZ,hZP⟩ := Sweep.global_field P (Sweep.from_shell h shell hr)
  exact globalize a b ε he hε g U h hd P Z hZ hZP

/-- Handoff after both Carleman estimates. Only the geometry of the
two gauges and the two flow constructions remain here. -/
theorem rigidity_of_gauges (nullGauge : NullGaugeGoal) (periodic : PeriodicGermGoal)
    (regularGauge : RegularGaugeGoal) (globalize : GlobalizeGoal) : Claim.smoothRigidity :=
  rigidity_of_goals (germ_of_gauge nullGauge) periodic (shell_of_gauge regularGauge) globalize

end TruthMines.Results.MyersPerryRigidity
