module
public import TruthMines.Results.MyersPerryRigidity.SkewTransport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Regular-shell continuation from the stationary vacuum and the strict level condition alone. -/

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

variable {m : Sym2Field5} {Z L : VecField5} {a R : ℝ}

theorem extend_form (h : Patch m (zone R a)) (ht : TimeInvariant (zone R a) m)
    (d : Affine m L R a) (hz : Data Z (zone R a)) (hk : IsKillingField5 Z m (inner R a))
    (hd : ∀ x ∈ zone R a, ∀ j, ∑ i, L x i * lieDerivMetric5 Z m x i j = 0) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ ∃ A, Gauge m (zone R r) Z L A ∧ TimeInvariant (zone R r) A ∧
      ∀ x ∈ inner R r, A x = 0 := by
  have hf := coeff_theta h ht (L := L) ⟨d.smooth,d.stable⟩ hz
  have h₀ : Data (fun _ => (0:Array2)) (inner R a) := ⟨contDiffOn_const,fun _ _ _ => rfl⟩
  obtain ⟨b,hb,hba,A,hA,hs,he⟩ := extend d hf (affine_theta _ _ _ _) h₀ (theta_zero hk L)
  have hf' := hf.restrict (Radial.sub hba.le)
  have hflip : EqOn A (flip A) (inner R b) := by
    intro x hx
    funext i j
    simp [flip,he hx]
  obtain ⟨r,hr,hrb,he'⟩ := coincide (d.mono hb hba.le) hf' hA (data_flip hA) hs
    (solves_flip (open_zone _ _) hA hs) hflip
  have hi : zone R r ⊆ zone R b := Radial.sub hrb.le
  have hj : zone R r ⊆ zone R a := Radial.sub (hrb.trans hba).le
  refine ⟨r,hr,hrb.trans hba,form A,
    ⟨open_zone _ _,hz.smooth.mono hj,d.smooth.mono hj,fun i j => (smooth_ij hA i j).mono hi,
      ?_,fun _ hx => d.geodesic _ (hj hx),fun _ hx => hd _ (hj hx),
      fun _ hx => covariant_theta (open_zone _ _) hA hs _ (hi hx)⟩,?_,?_⟩
  · intro x hx i j
    exact eq_neg_iff_add_eq_zero.mp (congrFun (congrFun (he' hx) i) j)
  · intro x hx t
    simp only [form,hA.stable x (hi hx) t]
  · intro x hx
    rw [form,he (smaller hrb.le hx)]
    rfl

theorem construct (h : Patch m (zone R a)) (ht : TimeInvariant (zone R a) m)
    (d : Affine m L R a) (hz : StationaryKilling m (inner R a) Z) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ ∃ Y A, Gauge m (zone R r) Y L A ∧
      stationaryOn Y (zone R r) ∧ TimeInvariant (zone R r) A ∧
      EqOn Y Z (inner R r) ∧ ∀ x ∈ inner R r, A x = 0 := by
  obtain ⟨b,hb,hba,Y,hY,he,hd⟩ := extend_field h ht d hz
  have hi : inner R b ⊆ inner R a := smaller hba.le
  have hz' : StationaryKilling m (inner R b) Z :=
    ⟨hz.smooth.mono hi,fun _ hx => hz.stationary _ (hi hx),fun _ hx => hz.killing _ (hi hx)⟩
  have hk : StationaryKilling m (inner R b) Y :=
    Sweep.patching fun _ hx => ⟨R-b,R,Z,hx,hz',he⟩
  have hj : zone R b ⊆ zone R a := Radial.sub hba.le
  obtain ⟨r,hr,hrb,A,hA,hs,h₀⟩ := extend_form (part h (open_zone _ _) hj)
    (ht.restrict hj) (d.mono hb hba.le) hY hk.killing hd
  exact ⟨r,hr,hrb.trans hba,Y,A,hA,hY.stable.restrict (Radial.sub hrb.le),hs,
    fun _ hx => he (smaller hrb.le hx),h₀⟩

end Crossing

theorem regularGauge : RegularGaugeGoal := by
  intro g G h l R hl hR Z hz
  obtain ⟨L,a,d⟩ := exists_affine h (hl.trans hR)
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min d.pos (sub_pos.mpr hR))
  obtain ⟨hba,hbl⟩ := lt_min_iff.mp hb'
  have db := d.mono hb hba.le
  have hi : Crossing.inner R b ⊆ band l R :=
    fun _ hx => ⟨lt_trans (by linarith : l < R-b) hx.1,hx.2⟩
  have hz' : StationaryKilling (g ∘ coords) (Crossing.inner R b) Z :=
    ⟨hz.smooth.mono hi,fun _ hx => hz.stationary _ (hi hx),fun _ hx => hz.killing _ (hi hx)⟩
  have hj := Radial.in_domain db.inner h
  obtain ⟨r,hr,hrb,Y,A,hA,hY,hs,he,h₀⟩ :=
    Crossing.construct (patch h (open_zone _ _) hj) (TimeInvariant.metric h hj) db hz'
  have dr := db.mono hr hrb.le
  exact ⟨R-r,R+r,by linarith,by linarith,by linarith,Y,L,A,hA,hY,dr.stable,hs,dr.outward,he,h₀⟩

/-- Continuation includes construction of the full stationary geodesic gauge. -/
theorem shell : ShellGoal := shell_of_gauge regularGauge

end TruthMines.Results.MyersPerryRigidity
