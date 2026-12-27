module

public import TruthMines.Results.VacuumCumulativeContinuation.Exchange
public import TruthMines.Results.VacuumCumulativeContinuation.VacuumSource
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The corrected principal identity for the curvature of the given metric -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {g : Sym2Field4} {U : Set V} {p : V}

theorem slots_entries (C : Axes) (A : GenTensorVal4 4) :
    entries (slots C A) = replace C (entries A) := by
  funext i j k l
  have h₀ (m : Idx) : Function.update ![i,j,k,l] 0 m = ![m,j,k,l] := by
    funext a; fin_cases a <;> simp
  have h₁ (m : Idx) : Function.update ![i,j,k,l] 1 m = ![i,m,k,l] := by
    funext a; fin_cases a <;> simp
  have h₂ (m : Idx) : Function.update ![i,j,k,l] 2 m = ![i,j,m,l] := by
    funext a; fin_cases a <;> simp
  have h₃ (m : Idx) : Function.update ![i,j,k,l] 3 m = ![i,j,k,m] := by
    funext a; fin_cases a <;> simp
  simp [entries,slots,replace,Finset.sum_add_distrib,Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  ring

theorem Region.exchange_modes (h : Region g U) (hp : p ∈ U)
    {E B : STF} (he : wedge g p = expand (pair E B)) (a b : Idx) :
    modesDD g p a b = modesDD g p b a + tidal E B a b := by
  have e (i j k l : Idx) :
      wedgeDD g p a b i j k l =
        wedgeDD g p b a i j k l + replace (bend (wedge g p) a b) (wedge g p) i j k l := by
    have hs := h.exchange hp a b ![i,j,k,l]
    rw [← show entries (field g 0 p) = wedge g p from rfl,← slots_entries]
    exact sub_eq_iff_eq_add'.mp hs
  unfold modesDD tidal
  rw [← he]
  apply Prod.ext <;> funext i j <;> exact e _ _ _ _

theorem Region.principal_identity (h : Region g U) (hp : p ∈ U) :
    (∑ a, ∑ d, work (modesD g p d) (modesDD g p a d) a) +
      2 * changeCubic (modes g p) (modesD g p 0) =
    12 * cycle (modesD g p 0).1 (modes g p).2 (modes g p).2 := by
  obtain ⟨E,B,he⟩ := h.weyl hp
  obtain ⟨D,F,hd⟩ := h.polarized_d hp 0
  have hx : modes g p = blocks E B := by rw [modes,he,read_expand]
  rw [hx,principal E B _ _ (h.maxwell hp) (h.maxwell_d hp)
    (h.exchange_modes hp he) D F hd,hd]
  rfl

end TruthMines.Results.VacuumCumulativeContinuation
