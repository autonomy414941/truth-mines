module
public import TruthMines.Results.WilsonAdjointEdge.Averaging
public import TruthMines.Results.WilsonAdjointEdge.Necessity
public import TruthMines.Results.WilsonAdjointEdge.Sufficiency
public import TruthMines.Results.WilsonAdjointEdge.UpperRank
public import TruthMines.Results.WilsonAdjointEdge.LowerRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Volume-independent two-sided Wilson estimates before taking the edge limit. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


open Gibbs

variable {L : ℕ+} {s : Finset Grid} {b : Grid → ℝ} {E Q β B t δ r : ℝ} {n : ℕ}

theorem nonempty_of_unit (hm : sizeSq s b = 1) : s.Nonempty := by
  by_contra! h
  simp [sizeSq,h] at hm

theorem Fits.lower_density (h : Fits L s) (ho : Outside s b) (hb : ∀ z, 0 ≤ b z)
    (hm : sizeSq s b = 1) (he : free s b + 4*r^2 ≤ E) (hr : 0 < r)
    (hr' : 2*r ≤ 1) (hβ : β ∈ Icc 0 B) :
    (lowerRate B r)^s.card / (16*(s.card : ℝ))^2 ≤ density L β E := by
  obtain ⟨a,-,ha,hs⟩ := direction_net (by positivity : 0 < 2*r) hr'
  have hn := nonempty_of_unit hm
  have hp := Finset.card_pos.mpr hn
  obtain ⟨A,hA,hp'⟩ := pack_halo L s hn
  let H := fun o : Vertex L => aligned (window o s) a r
  have hrp := lowerRate_pos B hr
  apply mean_lower (H := H) A (fun i => aligned_meas _ _ _) (by positivity) (by positivity)
    (by exact_mod_cast hp')
  · intro i
    have hh := aligned_lower (h.ordered i) hr hr' ha hs hβ
    rw [h.image_card _ (Finset.Subset.refl s)] at hh
    exact hh
  · intro U
    apply (hA.mono (show successes A H U ⊆ A from fun _ hi => (mem_success.mp hi).1)).lower_rank
    intro i hi
    obtain ⟨v,hv,hu,hf⟩ := h.sufficient (o := i) ho hb hm ha (mem_success.mp hi).2
    exact ⟨v,hv,hu,hf.trans he⟩

theorem Fits.upper_density (h : Fits L s) (ho : Outside s b) (hu : sizeSq s b = 1)
    (he : E + 4*free s b ≤ Q) (hq : 0 < Q) (hd : 0 < δ) (ht : 0 < t)
    (hm : s.card * (2*t)^2 ≤ δ^2) (hp : 0 ≤ 1-3*δ-512*Q/δ)
    (hn : 0 < n) (hr : 0 < r) (hr' : 5*n*r < 1)
    (hc : price B r ≤ 0) (hβ : β ∈ Icc 0 B) :
    density L β E ≤ 2^s.card * (2^s.card * Real.exp
      (price B r * startsBound Q t δ r + Real.log (alphabet r) * extraBound Q t r s.card n)) *
        (s.card * 3) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h5 : 5*r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hn' hr.le]
  obtain ⟨a,ha,hs,hw⟩ := direction_net hr (by linarith)
  let H := fun o : Vertex L =>
    rare (window o s) a r (startsBound Q t δ r) (extraBound Q t r s.card n)
  apply mean_upper (H := H) (fun i => rare_meas _ _ _ _ _) (by positivity)
  · intro i
    have hh := rare_upper (x := startsBound Q t δ r) (y := extraBound Q t r s.card n)
      (window i s) hr h5 ha hs hβ hc
    rw [show (window i s).card = s.card from h.image_card _ (Finset.Subset.refl s)] at hh
    exact hh
  · intro U
    have hh := h.upper_rank (U := U) ho hu he (successes Finset.univ H U)
      (fun o v hv hv' hv'' => mem_success.mpr ⟨Finset.mem_univ _,
        h.necessary hq hd ht hm hp hn hr hr' hw hv hv' hv''⟩)
    rw [mul_assoc] at hh
    exact_mod_cast hh

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
