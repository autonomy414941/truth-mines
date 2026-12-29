module
public import TruthMines.Results.MyersPerryRigidity.AffineVelocity
public import TruthMines.Results.MyersPerryRigidity.TransportWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A stationary transverse affine congruence about every regular radial level. -/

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
namespace Congruence

variable {R a : ℝ} {g : MetricField} {G : Set E}

structure Affine (m : Sym2Field5) (L : VecField5) (R a : ℝ) : Prop where
  pos : 0 < a
  inner : 1 < R-a
  smooth : ContDiffOn ℝ ∞ L (zone R a)
  stable : stationaryOn L (zone R a)
  outward : ∀ x ∈ zone R a, 0 < along L radius x
  geodesic : ∀ x ∈ zone R a, covDerivVec5 m L L x = 0

theorem Affine.mono {m : Sym2Field5} {L : VecField5} {b : ℝ}
    (d : Affine m L R a) (hb : 0 < b) (h : b ≤ a) : Affine m L R b :=
  ⟨hb,d.inner.trans_le (sub_le_sub_left h _),d.smooth.mono (Radial.sub h),
    fun _ hx => d.stable _ (Radial.sub h hx),fun _ hx => d.outward _ (Radial.sub h hx),
    fun _ hx => d.geodesic _ (Radial.sub h hx)⟩

theorem exists_affine (h : StationaryVacuum g G) (hR : 1 < R) :
    ∃ L a, Affine (g ∘ coords) L R a := by
  obtain ⟨P⟩ := launch h hR
  obtain ⟨V,H,ho,hv,hi,hleft,ho',hs⟩ := inverse_near (F := P.position)
    (Section.compact_level R) (fun _ hx => center P.pos hx.2) (open_zone _ _) P.regular.fst
    (fun _ hx => P.fixed hx.2) (fun _ hx => P.identity_rate hx.2)
  have hK : Section.level R ⊆ P.position '' V :=
    fun x hx => ⟨x,hv hx,P.fixed hx.2⟩
  obtain ⟨b,hb,hB⟩ := Radial.contains ho' hK
  let L := P.liftField H
  have hm : MapsTo H (P.position '' V) (zone R P.width) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hleft hx]
    exact hi hx
  have hc : ContDiffOn ℝ ∞ L (zone R b) := (P.regular.snd.comp hs hm).comp
    smooth_zero.contDiffOn hB
  have hL : stationaryOn L (zone R b) := fun x _ t => P.invariant _ x t
  have he (x : Vec5) (hx : radius x = R) : L x = ray x := by
    have hz : zeroTime x ∈ Section.level R := ⟨time_zero _,(zero_radius x).trans hx⟩
    have hh := hleft (hv hz)
    rw [P.fixed hz.2] at hh
    rw [show L x = P.velocity (H (zeroTime x)) from rfl,hh,P.initial hz.2,zeroTime,ray_shift]
  let r := min b ((R-1)/2)
  have hr : 0 < r := lt_min hb (half_pos (sub_pos.mpr hR))
  have hb' : r ≤ b := min_le_left _ _
  have hR' : 1 < R-r := by linarith [show r ≤ (R-1)/2 from min_le_right _ _]
  have hD := in_domain hR' h
  have hoU := open_zone R r
  have M := patch h hoU hD
  have hρ := smooth_radius.mono (shrink (show r < R by linarith))
  have hs' := Transport.cd_along M (hc.mono (Radial.sub hb')) hρ
  have hop : IsOpen (zone R r ∩ (along L radius ⁻¹' Ioi 0)) :=
    hs'.continuousOn.isOpen_inter_preimage hoU isOpen_Ioi
  have hKi : Section.level R ⊆ zone R r ∩ (along L radius ⁻¹' Ioi 0) := by
    intro x hx
    refine ⟨center hr hx.2,?_⟩
    change 0 < along L radius x
    unfold along
    rw [← evaluate,he _ hx.2,ray_speed ((zero_lt_one.trans hR).trans_eq hx.2.symm)]
    exact one_pos
  have him (t : ℝ) : MapsTo (translate t) (zone R r ∩ (along L radius ⁻¹' Ioi 0))
      (zone R r ∩ (along L radius ⁻¹' Ioi 0)) := by
    intro x hx
    refine ⟨Sweep.translated hx.1 t,?_⟩
    have hρ' : TimeInvariant (zone R r) radius := fun x _ s => radius_translate s x
    change 0 < along L radius (translate t x)
    simp only [along,hL _ (Radial.sub hb' hx.1) t,fun i => hρ'.pd hoU i x hx.1 t]
    exact hx.2
  obtain ⟨a,ha,ha'⟩ := Radial.expand hop hKi him
  let d := min a r
  have hd : d ≤ r := min_le_right _ _
  refine ⟨L,d,lt_min ha hr,hR'.trans_le (sub_le_sub_left hd _),
    hc.mono (Radial.sub (hd.trans hb')),fun _ hx => hL _ (Radial.sub (hd.trans hb') hx),
    fun _ hx => (ha' (Radial.sub (min_le_left _ _) hx)).2,?_⟩
  intro x hx
  have hb₁ := Radial.sub (hd.trans hb') hx
  have hdiff := (hc.contDiffAt ((open_zone _ _).mem_nhds hb₁)).differentiableAt (by simp)
  exact Launch.zero_acceleration hdiff (P.affine_rate ho hi hleft hoU (TimeInvariant.metric h hD)
    (hB x hb₁) (Radial.sub hd hx) hdiff)

end Congruence

end TruthMines.Results.MyersPerryRigidity
