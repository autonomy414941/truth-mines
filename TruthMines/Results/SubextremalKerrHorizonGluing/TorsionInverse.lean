module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TorsionPotential

/-!
# Bounded shear amplitudes with the prescribed divergence
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Disk


open Superposition
variable {s : ℕ}

abbrev Pair (s : ℕ) := SphereH s × SphereH s

def inverse (s : ℕ) (b : Bool) : Pair s →L[ℝ] Pair (s+1) :=
  let x := (angular (s+1) b true).comp (OddPoisson.solve s)
  let y := (angular (s+1) b false).comp (OddPoisson.solve s)
  let π₁ := ContinuousLinearMap.fst ℝ (SphereH s) (SphereH s)
  let π₂ := ContinuousLinearMap.snd ℝ (SphereH s) (SphereH s)
  ((x.comp π₁) - (y.comp π₂)).prod ((y.comp π₁) + (x.comp π₂))

lemma inverse_apply (hs : 2 ≤ s) (b : Bool) (u : Pair s) {p : Pt2} (hp : normSq2 p < 4) :
    eval (by omega) b p (inverse s b u).1 = diag hs b u.1 u.2 p ∧
    eval (by omega) b p (inverse s b u).2 = cross hs b u.1 u.2 p := by
  simp only [inverse, ContinuousLinearMap.prod_apply, sub_apply, add_apply, map_sub, map_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    eval_angular (show 2 ≤ s+1 by omega) _ _ _ hp]
  exact ⟨rfl,rfl⟩

/-- Input is the pair of Cartesian components of an invariant covector.
Output is the diagonal difference and mixed entry of a trace-free density.
The potentials gain one derivative after taking the divergence inverse. -/
theorem inverse_spec (hs : 2 ≤ s) (b : Bool) (u : Pair s)
    (hodd : ∀ p, normSq2 p < 4 →
      eval hs b (halfTurn2 p) u.1 = -eval hs b p u.1 ∧
      eval hs b (halfTurn2 p) u.2 = -eval hs b p u.2) :
    let a := evalChartH (s+1) (by omega) (inverse s b u).1 b
    let c := evalChartH (s+1) (by omega) (inverse s b u).2 b
    ∀ p, normSq2 p < 4 →
      a (halfTurn2 p) = a p ∧ c (halfTurn2 p) = c p ∧
      pderivX a p + pderivY c p = roundAreaWeight2 p * eval hs b p u.1 ∧
      pderivX c p - pderivY a p = roundAreaWeight2 p * eval hs b p u.2 := by
  intro a c p hp
  have he (q : Pt2) (hq : normSq2 q < 4) :
      a q = diag hs b u.1 u.2 q ∧ c q = cross hs b u.1 u.2 q := by
    simpa only [eval_apply] using! inverse_apply hs b u hq
  have ha : a =ᶠ[𝓝 p] diag hs b u.1 u.2 := by
    filter_upwards [(isOpen 4).mem_nhds hp] with q hq using (he q hq).1
  have hc : c =ᶠ[𝓝 p] cross hs b u.1 u.2 := by
    filter_upwards [(isOpen 4).mem_nhds hp] with q hq using (he q hq).2
  obtain ⟨ha',hc'⟩ := he (halfTurn2 p) (by simpa using hp)
  rw [ha',hc',(he p hp).1,(he p hp).2,pderivX_congr_nhds ha,pderivY_congr_nhds hc,
    pderivX_congr_nhds hc,pderivY_congr_nhds ha]
  obtain ⟨hd,hm⟩ := tensor_even hs b u.1 u.2 hp
  exact ⟨hd, hm, divergence hs b u.1 u.2 hp (hodd p hp).1 (hodd p hp).2⟩

end TruthMines.SubextremalKerrHorizonGluing.Disk
