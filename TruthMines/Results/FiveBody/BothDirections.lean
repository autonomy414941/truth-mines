module

public import TruthMines.Results.FiveBody.ForwardNull

/-!
# Forward existence for almost every state in both time directions

Initial collisions are proper linear subspaces. Velocity negation
preserves the full position-velocity volume.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open scoped PhaseChange
set_option synthInstance.maxSize 1024

variable {ι : Type*} [Fintype ι] {M : ι → ℝ}

lemma initial_distinct (i j : ι) (hij : i ≠ j) :
    ∀ᵐ z : FullPhase ι, z.1 i ≠ z.1 j := by
  classical
  let L : Submodule ℝ (FullPhase ι) :=
    { carrier := {z | z.1 i = z.1 j}
      add_mem' := fun {x y} hx hy =>
        show x.1 i + y.1 i = x.1 j + y.1 j from congrArg₂ (· + ·) hx hy
      zero_mem' := rfl
      smul_mem' := fun c {x} hx =>
        show c • x.1 i = c • x.1 j from congrArg (c • ·) hx }
  have hn : L ≠ ⊤ := by
    obtain ⟨x,hx⟩ := exists_ne (0 : Space)
    let z : FullPhase ι := (fun a => if a = i then x else 0,0)
    intro he
    have hh : z ∈ L := by rw [he]; trivial
    change z.1 i = z.1 j at hh
    exact hx (by simpa [z,hij.symm] using hh)
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume L hn

lemma initial_injective : ∀ᵐ z : FullPhase ι, Function.Injective z.1 := by
  have hh : ∀ᵐ z : FullPhase ι, ∀ i j, i ≠ j → z.1 i ≠ z.1 j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact (initial_distinct i j hij).mono fun _ hz _ => hz
  filter_upwards [hh] with z hz
  exact fun i j he => Classical.byContradiction fun hn => hz i j hn he

lemma forward_ae (e : Fin 5 ≃ ι) (hm : ∀ i, 0 < M i) :
    ∀ᵐ z : FullPhase ι, Forward M z := by
  have hh : ∀ᵐ z : FullPhase ι, z ∉ Failure M := by
    rw [ae_iff]
    simp only [not_not,ofPred_mem_eq]
    exact five_body_forward e hm
  filter_upwards [hh,initial_injective] with z hz hi
  exact of_not_not fun hn => hz ⟨hi,hn⟩

lemma both_ae (e : Fin 5 ≃ ι) (hm : ∀ i, 0 < M i) :
    ∀ᵐ z : FullPhase ι, Forward M z ∧ Forward M (z.1,-z.2) := by
  have hh : MeasurePreserving (Prod.map (id : Config ι → Config ι) (Neg.neg : Config ι → Config ι))
      volume volume := (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have he := forward_ae e hm
  exact he.and (hh.quasiMeasurePreserving.ae he)

end TruthMines.FiveBody
