module
public import TruthMines.Results.MyersPerryRigidity.GeodesicConservation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Construct a stationary transverse representative extending the incoming Killing field. -/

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

variable {m : Sym2Field5} {Z L : VecField5} {U V : Set Vec5} {R a : ℝ}

theorem part (h : Patch m U) (ho : IsOpen V) (hi : V ⊆ U) : Patch m V :=
  ⟨ho,fun i j => (h.hg i j).mono hi,fun _ hx => h.hs _ (hi hx),fun _ hx => h.hd _ (hi hx)⟩

/-- First extend the scalar by constancy, then solve the inhomogeneous covector equation. -/
theorem extend_pair (h : Patch m (zone R a)) (ht : TimeInvariant (zone R a) m)
    (d : Affine m L R a) (hz : StationaryKilling m (inner R a) Z) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ ∃ c B, Data c (zone R b) ∧ Data B (zone R b) ∧
      solves L (fun _ => (0:ℝ)) c (zone R b) ∧ solves L (rhs m L c) B (zone R b) ∧
      EqOn c (value L (down m Z)) (inner R b) ∧ EqOn B (down m Z) (inner R b) := by
  have hi : inner R a ⊆ zone R a := inner_subset d.pos
  have hp := part h (Sweep.open_band _ _) hi
  have hl : Data L (inner R a) := ⟨d.smooth.mono hi,fun _ hx => d.stable _ (hi hx)⟩
  have hb := data_down hp (ht.restrict hi) (Z := Z) ⟨hz.smooth,hz.stationary⟩
  have h₁ := solves_down hp hl.smooth hz.smooth hz.killing hb.smooth
  have h₂ : solves L (fun _ => (0:ℝ)) (value L (down m Z)) (inner R a) := by
    intro x hx
    have hc := conservation hp hx hl.smooth hb.smooth (d.geodesic _ (hi hx)) h₁
    change fderiv ℝ (value L (down m Z)) x (L x) = 0
    linarith
  obtain ⟨r,hr,hra,c,hc,hs,he⟩ := extend d zero_coeff zero_affine (data_value hl hb) h₂
  have dr := d.mono hr hra.le
  have hp' := part h (open_zone R r) (Radial.sub hra.le)
  have hf := coeff_rhs hp' (ht.restrict (Radial.sub hra.le)) (L := L) ⟨dr.smooth,dr.stable⟩ hc
  have hs' : solves L (rhs m L c) (down m Z) (inner R r) := by
    intro x hx
    rw [replace_value (part hp' (Sweep.open_band _ _) (inner_subset hr)) he L hx]
    exact h₁ x (smaller hra.le hx)
  obtain ⟨b,hb',hbr,B,hB,hB',he'⟩ :=
    extend dr hf (affine_rhs _ _ _ _) (hb.restrict (smaller hra.le)) hs'
  exact ⟨b,hb',hbr.trans hra,c,B,hc.restrict (Radial.sub hbr.le),hB,
    fun _ hx => hs _ (Radial.sub hbr.le hx),hB',fun _ hx => he (smaller hbr.le hx),he'⟩

theorem extend_field (h : Patch m (zone R a)) (ht : TimeInvariant (zone R a) m)
    (d : Affine m L R a) (hz : StationaryKilling m (inner R a) Z) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ ∃ Y, Data Y (zone R r) ∧ EqOn Y Z (inner R r) ∧
      ∀ x ∈ zone R r, ∀ j, ∑ i, L x i * lieDerivMetric5 Y m x i j = 0 := by
  obtain ⟨b,hb,hba,c,B,hc,hB,hs,hB',he,he'⟩ := extend_pair h ht d hz
  have db := d.mono hb hba.le
  have hp := part h (open_zone R b) (Radial.sub hba.le)
  have hv := data_value (L := L) ⟨db.smooth,db.stable⟩ hB
  have hv' : solves L (fun _ => (0:ℝ)) (value L B) (zone R b) := by
    intro x hx
    have hc' := conservation hp hx db.smooth hB.smooth (db.geodesic _ hx) hB'
    rw [hs _ hx,add_zero] at hc'
    exact hc'
  have heq : EqOn c (value L B) (inner R b) := by
    intro x hx
    rw [he hx]
    simp only [value,he' hx]
  obtain ⟨r,hr,hrb,heq'⟩ := coincide db zero_coeff hc hv hs hv' heq
  have hi : zone R r ⊆ zone R b := Radial.sub hrb.le
  have hY := data_up hp (ht.restrict (Radial.sub hba.le)) hB
  refine ⟨r,hr,hrb.trans hba,up m B,hY.restrict hi,?_,
    transverse (part hp (open_zone R r) hi) (db.smooth.mono hi) (hY.smooth.mono hi)
      (hB.smooth.mono hi) (fun _ hx => hB' _ (hi hx)) heq'⟩
  intro x hx
  have hy := smaller hrb.le hx
  exact (congrArg (fun v => coords.symm ((m x)⁻¹ *ᵥ v)) (he' hy)).trans
    (up_down hp Z (inner_subset hb hy))

end Crossing

end TruthMines.Results.MyersPerryRigidity
