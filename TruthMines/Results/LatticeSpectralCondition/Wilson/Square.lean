module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Faces
public import Mathlib.Logic.Function.DependsOn

/-!
# Three geometric classes of Wilson plaquettes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology

/-- An unoriented unit square in the infinite lattice, represented once,
at its lower corner with the two coordinate directions in increasing order. -/
abbrev Square := {p : SiteZ4 × Fin 4 × Fin 4 // p.2.1 < p.2.2}

namespace Square

variable (p : Square) (i : Fin 3) {N : ℕ}

abbrev corner : SiteZ4 := p.val.1
abbrev first : Fin 4 := p.val.2.1
abbrev second : Fin 4 := p.val.2.2

theorem order : p.first < p.second := p.property

def energy (u : InfiniteGaugeConfig N) : ℝ := cost p.corner p.first p.second u

theorem continuous_energy : Continuous (p.energy (N := N)) :=
  continuous_const.sub ((WilsonTransfer.continuous_sun_trace_re.comp
    (continuous_infinitePlaquetteHolonomy _ _ _)).div_const _)

def reflected : Square :=
  ⟨(base i p.corner p.first p.second, min (perm i p.first) (perm i p.second),
      max (perm i p.first) (perm i p.second)), by
    have hn := (perm i).injective.ne p.order.ne
    simp only [min_def, max_def]
    split_ifs <;> omega⟩

theorem energy_mirror (u : InfiniteGaugeConfig N) :
    p.energy (mirror i u) = (p.reflected i).energy u := by
  simp only [energy, corner, first, second, reflected, cost_mirror]
  simp only [min_def, max_def]
  split_ifs <;> first | rfl | apply cost_swap

@[simp] theorem reflected_reflected : (p.reflected i).reflected i = p := by
  have h := p.order.le
  have low := min_eq_left h
  have high := max_eq_right h
  have h1 : base i (base i p.corner p.first p.second)
      (perm i p.first) (perm i p.second) = p.corner := by
    simp only [base, site_sub, site_back, site_site]
    abel
  have h2 : base i (base i p.corner p.first p.second)
      (perm i p.second) (perm i p.first) = p.corner := by
    simp only [base, site_sub, site_back, site_site]
    abel
  apply Subtype.ext
  by_cases he : perm i p.first ≤ perm i p.second
  · simp only [reflected, min_eq_left he, max_eq_right he, first, second, corner,
      h1, perm_perm, low, high]
  · have h' := le_of_not_ge he
    simp only [reflected, min_eq_right h', max_eq_left h', first, second, corner,
      h2, perm_perm, min_eq_right h, max_eq_left h]

/-- A positive square uses only links in the positive closed half. -/
theorem depends_energy (h : 0 ≤ height i p.corner) :
    DependsOn (p.energy (N := N)) (positive i) := by
  intro u v huv
  have ha (j : Fin 4) : height i (shiftSiteZ4 p.corner j) ≥ 0 := by
    rw [shift_eq, height_add, height_unit]
    unfold rise
    split <;> omega
  have h1 (j : Fin 4) := huv (p.corner,j) ((mem_positive_iff i _).2 h)
  have h2 (j k : Fin 4) := huv (shiftSiteZ4 p.corner j,k) ((mem_positive_iff i _).2 (ha j))
  simp only [energy, cost, infinitePlaquetteHolonomy, h1, h2]

/-- A square meeting both open halves has the two reversed directions and
two opposite corners at height zero. -/
theorem crossing (h : height i p.corner < 0) (h' : height i (p.reflected i).corner < 0) :
    p.first = 0 ∧ p.second = i.succ ∧ height i p.corner = -1 := by
  change height i (base i p.corner p.first p.second) < 0 at h'
  rw [height_base] at h'
  have ho := p.order
  unfold rise reversed at h'
  split_ifs at h' <;> omega

end Square

end TruthMines.LatticeSpectralCondition.Wilson
