module
public import TruthMines.Results.MyersPerryRigidity.GaugeContinuation
public import TruthMines.Results.MyersPerryRigidity.RadialSection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Regular radial continuation. The only construction left at the level
is a stationary transverse gauge agreeing on the known side. -/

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

variable {g : MetricField} {G : Set E} {l R C : ℝ} {Z L : VecField5} {A : Sym2Field5}

/-- No choice of compact set, weight or width appears in this interface. -/
theorem Gauge.extend_band (h : StationaryVacuum g G) (hl : 1 < l) (hr : l < R) (hc : R < C)
    (hs : ∀ x, radius x = R → strictLevel (g ∘ coords) x)
    (d : Gauge (g ∘ coords) (band l C) Z L A)
    (hz : stationaryOn Z (band l C)) (ht : stationaryOn L (band l C))
    (ha : TimeInvariant (band l C) A)
    (hd : ∀ x ∈ band l C, 0 < along L radius x)
    (hk : IsKillingField5 Z (g ∘ coords) (band l R))
    (hA : ∀ x ∈ band l R, A x = 0) :
    ∃ p : ℝ, R < p ∧ StationaryKilling (g ∘ coords) (band l p) Z := by
  have hi : band l C ⊆ coords ⁻¹' G :=
    fun _ hx => h.covers _ (hl.trans hx.1).le
  have hw : ContDiffOn ℝ ∞ radius (band l C) :=
    smooth_radius.mono (fun _ hx => zero_lt_one.trans (hl.trans hx.1))
  have hn := Section.nonempty (zero_lt_one.trans (hl.trans hr))
  have hm : Section.level R ⊆ band l C := by
    intro x hx
    exact ⟨hr.trans_eq hx.2.symm,hx.2.trans_lt hc⟩
  obtain ⟨γ,β,c,V,hg,hg',hb,hc',ho,hv,hv',hchoice⟩ :=
    regular_selection (patch h d.openSet hi) hw (Section.compact_level R) hn hm
      (fun _ hx => hx.1) (fun _ hx => hs _ hx.2)
  obtain ⟨δ,hδ,hK⟩ := Section.thicken ho hv
  let K := Section.window R δ
  have hKV : K ⊆ V := fun x hx => hK x hx.1 hx.2
  have hKu := hKV.trans hv'
  let q := R-δ
  let p := min (R+δ/2) C
  have hq : q < R := sub_lt_self _ hδ
  have hp : R < p := lt_min (lt_add_of_pos_right _ (half_pos hδ)) hc
  have hp' : p < R+δ :=
    (min_le_left _ _).trans_lt (add_lt_add_right (half_lt_self hδ) _)
  have hstrip : ∀ x ∈ strip (band l C) radius q (R+δ), x 0 = 0 → x ∈ K := by
    intro x hx h0
    exact ⟨h0,abs_le.mpr (by dsimp [q] at hx; constructor <;> linarith [hx.2.1,hx.2.2])⟩
  have hkl : band l R ⊆ band l C := fun _ hx => ⟨hx.1,hx.2.trans hc⟩
  have H := d.regular h hi (fun t _ hx => Sweep.translated hx t) hz ht ha hw
    (fun x _ t => radius_translate t x) (Section.compact_window R δ)
    (hn.mono (Section.center hδ.le)) hKu (hq.trans hp) hp' hstrip
    (fun x hx => hd x (hKu hx)) (Sweep.open_band l R) hkl
    (fun x hx hx' => ⟨(hKu hx).1,hx'.trans_lt hq⟩) hk hA hg.contDiffOn
    (fun x _ => hg' x) hb hc' (fun _ hx => hchoice _ (hKV hx))
  have hu : band l p ⊆ band l C := fun _ hx => ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩
  refine ⟨p,hp,d.field.mono hu,fun _ hx => hz _ (hu hx),fun x hx => ?_⟩
  rcases lt_or_ge (radius x) R with h₁|h₁
  · exact hk _ ⟨hx.1,h₁⟩
  · exact H x ⟨hu hx,hq.trans_le h₁,hx.2⟩

/-- An ordinary differential construction. No convexity or Killing
property on the unknown side is required. -/
def RegularGaugeGoal : Prop :=
  ∀ (g : MetricField) (G : Set E), StationaryVacuum g G →
    ∀ l R : ℝ, 1 < l → l < R → ∀ Z, StationaryKilling (g ∘ coords) (band l R) Z →
    ∃ a b : ℝ, l < a ∧ a < R ∧ R < b ∧
      ∃ Y L A, Gauge (g ∘ coords) (band a b) Y L A ∧
        stationaryOn Y (band a b) ∧ stationaryOn L (band a b) ∧ TimeInvariant (band a b) A ∧
        (∀ x ∈ band a b, 0 < along L radius x) ∧ EqOn Y Z (band a R) ∧
        ∀ x ∈ band a R, A x = 0

theorem shell_of_gauge (construct : RegularGaugeGoal) : ShellGoal := by
  intro g G h l R hl hr hs Z hz ht hk
  have hZ : StationaryKilling (g ∘ coords) (band l R) Z := ⟨hz,ht,hk⟩
  obtain ⟨a,b,ha,ha',hb,Y,L,A,d,hY,hL,hA,hd,he,h₀⟩ :=
    construct g G h l R hl hr Z hZ
  have hi : band a R ⊆ band l R := fun _ hx => ⟨ha.trans hx.1,hx.2⟩
  have hZ' : StationaryKilling (g ∘ coords) (band a R) Z :=
    ⟨hz.mono hi,fun _ hx => ht _ (hi hx),fun _ hx => hk _ (hi hx)⟩
  have hY' : StationaryKilling (g ∘ coords) (band a R) Y :=
    Sweep.patching (fun _ hx => ⟨a,R,Z,hx,hZ',he⟩)
  obtain ⟨p,hp,hp'⟩ := d.extend_band h (hl.trans ha) ha' hb hs hY hL hA hd hY'.killing h₀
  obtain ⟨W,hW,he'⟩ := Sweep.join ha' hZ hp' he
  exact ⟨p,hp,W,hW.smooth,hW.stationary,hW.killing,he'⟩

end TruthMines.Results.MyersPerryRigidity
