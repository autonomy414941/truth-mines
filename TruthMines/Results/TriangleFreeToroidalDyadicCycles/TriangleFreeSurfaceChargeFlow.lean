module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceOrbitCounts

/-!
# Initial surface charge and zero-sum rigidity

The initial charge `surfaceCharge` on vertices and faces sums to `24` times the
Euler characteristic (`sum_surfaceCharge`), and `nonpositive_all_zero_of_total_zero`
concludes that a nonpositive charge distribution with nonnegative total vanishes
identically.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

open scoped BigOperators

theorem nonpositive_all_zero_of_total_zero {I : Type*} [Fintype I] (q : I → ℤ)
    (h : ∀ a, q a ≤ 0) (ht : (∑ a, q a) = 0) : ∀ a, q a = 0 := by
  classical
  intro a
  have hRem : (∑ b ∈ Finset.univ.erase a, q b) ≤ 0 := Finset.sum_nonpos (fun x _ => h x)
  have hSum : (∑ b ∈ Finset.univ.erase a, q b) + q a = ∑ b, q b :=
    Finset.sum_erase_add _ _ (Finset.mem_univ a)
  have hA := h a
  omega

namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (R : CyclicNeighbors G)

noncomputable def surfaceCharge : V ⊕ R.Face → ℤ :=
  Sum.elim (fun v => 24 - 8 * (G.degree v : ℤ)) (fun f => 24 - 4 * (R.classFaceLength f : ℤ))

theorem sum_surfaceCharge [Fintype R.Face] :
    (∑ a : V ⊕ R.Face, R.surfaceCharge a) = 24 * R.eulerCharacteristic := by
  classical
  have hv : (∑ v : V, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.dart_card_eq_sum_degrees.symm.trans G.dart_card_eq_twice_card_edges
  have hf : (∑ f : R.Face, (R.classFaceLength f : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast R.sum_classFaceLength
  have he : ((Finset.univ : Finset V).card : ℤ) - (G.edgeFinset.card : ℤ) + ((Finset.univ : Finset R.Face).card : ℤ) =
      R.eulerCharacteristic := by simp [eulerCharacteristic, Nat.card_eq_fintype_card]
  simpa only [Fintype.sum_sum_type, surfaceCharge, Sum.elim_inl, Sum.elim_inr] using
    initial_charge_sum (Finset.univ : Finset V) (Finset.univ : Finset R.Face)
      (fun v => (G.degree v : ℤ)) (fun f => (R.classFaceLength f : ℤ))
      (G.edgeFinset.card : ℤ) R.eulerCharacteristic hv hf he

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
