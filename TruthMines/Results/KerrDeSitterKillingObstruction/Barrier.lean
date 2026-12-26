module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Turning
public import TruthMines.Results.KerrDeSitterKillingObstruction.Edge
public import TruthMines.Results.KerrDeSitterKillingObstruction.Width
public import TruthMines.Results.KerrDeSitterKillingObstruction.Contact
public import TruthMines.Results.KerrDeSitterKillingObstruction.Radius
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every point, even at an endpoint latitude, blocks strict first contact. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters
variable {b : Parameters} {l u ω r m : ℝ} {p : V}

private theorem stays (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 ∈ Ioo (-1) 1) (hb : 0 ≤ b.B ω (p 0) (p 1)) :
    ∀ᶠ t in 𝓝 0, 0 ≤ b.B ω (p 0) (jet b p (b.ray ω (p 0) (p 1)) t 1) := by
  rcases hb.eq_or_lt with z | pos
  · exact edge_stays h hr hx z.symm
  have c : Continuous (fun q : V => b.B ω (p 0) (q 1)) := by unfold B J W; fun_prop
  exact (((c.tendsto p).comp (jet_tendsto b p (b.ray ω (p 0) (p 1)))).eventually
    (lt_mem_nhds pos)).mono fun _ ht => ht.le

private theorem blocked (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (a : 0 < b.B ω (p 0) 0) (hu : b.U ω (p 0) ≠ 0)
    (crit : 4*p 0*ω*b.Δ (p 0)+b.U ω (p 0)*deriv b.Δ (p 0) = 0)
    (hm : m ∈ Ioo (0:ℝ) 1) (z : b.B ω (p 0) m = 0) (hp : p 1 ∈ Icc (-m) m) :
    ¬HasSupport b ω (band (p 0) m) p := by
  have hx : p 1 ∈ Ioo (-1) 1 := ⟨(neg_lt_neg hm.2).trans_le hp.1,hp.2.trans_lt hm.2⟩
  have hb := (interval h hr a hm.1 z _).mp hp
  apply no_support (nonzero_ray h hr hx hu) (light h hr hx hb) (b.orthogonal ω p)
  have d := radial_turn h hr hx hb crit
  filter_upwards [stays h hr hx hb] with t ht
  exact ⟨by simp [jet,d],(interval h hr a hm.1 z _).mpr ht⟩

theorem barrier (h : b.Exterior l u) (pos : ∀ r ∈ Ioo l u, 0 < b.B ω r 0) :
    ∃ r ∈ Ioo l u, ∃ m ∈ Ioo (0:ℝ) 1,
      ∀ p ∈ band r m, ¬HasSupport b ω (band r m) p := by
  obtain ⟨s,hs,hu,crit⟩ := radius h pos
  obtain ⟨m,hm,z⟩ := width h hs (pos s hs)
  refine ⟨s,hs,m,hm,?_⟩
  rintro p ⟨rfl,hp⟩
  exact blocked h hs (pos _ hs) hu crit hm z hp

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
