module

public import TruthMines.Results.StabilizerBarrier.Statement
import TruthMines.Results.StabilizerBarrier.Rank
import TruthMines.Results.StabilizerBarrier.Boundary
import TruthMines.Results.StabilizerBarrier.Neighborhood
import Mathlib.Tactic.Positivity

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped Classical

/-- Even with unrestricted input cones, transfer of the first failures
through a protected energy boundary would force a power of two to be
divisible by three. -/
public theorem obstruction : Claim.obstruction := by
  intro ρ ν _ _ n m r Δ O R S U V h b δ hm hr hΔ hδ he hs hh hi hu hf hp hb hcut u hstab
  let D := U.trans V
  have local_eq (i : Fin m) :
      through D.symm (diag (h i)) ∈ onWires (cone R (S i)) :=
    hu (S i) (hs i) _ (hh i)
  let M : Model (Sector ρ ν) n m := {
    frame := qubits D
    h := h
    effect := he
    block := fun i => supported (cone R (S i))
    active := affected R S
    local_term := by
      intro i
      have he' := in_frame D (local_eq i)
      rwa [through_symm] at he'
    comm := by
      intro p i ha
      have he' := through_comm D (unaffected R S p i ha (local_eq i))
      rwa [through_symm] at he' }
  have hl : M.Local (r*Δ) := fun i p ha => affected_card R S O hs hi hf p ⟨i,ha⟩
  have hpr : Protected M b := by
    refine ⟨hb,?_⟩
    intro i p ha
    exact hp _ (filter_subset _ _) (hf i) _ (output_local hu ha)
  have hcard : Fintype.card (Sector ρ ν) = 2^n := by
    have hd := D.toLinearEquiv.finrank_eq
    simpa [Input,Vec,TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.Vec,TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.Bits,
      finrank_euclideanSpace] using hd.symm
  have hseed : Seed M.frame (D u) := seed_of_stabilizer D hstab
  by_contra! hle
  obtain ⟨T,v,ht,hn,hv,hd⟩ := M.complete_seed (D u) hseed
  have ho : M.Outcome T v := ⟨ht,hn,hd⟩
  have hmem : v ∈ M.frame.fixed v T := fun a ha => M.frame.sign_self (hd a ha)
  have hne : v ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  apply M.frame.not_triple hcard T ht.compatible v hne hmem
  have hsize : (T.image M.active).card ≤ countCones R S :=
    affected_lists R S T fun p ha => (M.mem_words p).mp (ht.sub ha)
  apply M.boundary_rank hm (Nat.mul_pos hr hΔ) hδ hl hpr ho (hv.trans hle) hsize
  · simpa only [Nat.cast_mul] using hcut.1
  · simpa only [Nat.cast_mul] using hcut.2

end TruthMines.Results.StabilizerBarrier
