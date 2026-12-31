module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ConcatGlobalEvolution
public import TruthMines.Results.ABN24SuperpolynomialBarrier.FrustrationFreeGroundState

/-! Normalize the actual populated magic witness used by the circuit. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix Classical
namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core
open TruthMines.Core.LinearAlgebra

theorem unitVec_iff_dot_self {ι : Type} [Fintype ι] (v : ι→ℂ) :
    IsUnitVec v ↔ star v⬝ᵥv=1 := by
  unfold IsUnitVec dotProduct
  simp only [Pi.star_apply,complex_star_mul_eq_norm_sq,←Complex.ofReal_sum]
  exact ⟨fun h => by rw [h]; norm_num,fun h => by exact_mod_cast h⟩

theorem blockProd_dot {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (φ ψ : Fin (ftConcatR D L)→(ABNOut (ftConcatM L)→ℂ)) :
    star (fun x => ∏ b,φ b (ftConcatSlice hqD x b)) ⬝ᵥ
      (fun x => ∏ b,ψ b (ftConcatSlice hqD x b)) =
        ∏ b,star (φ b) ⬝ᵥ ψ b := by
  unfold dotProduct
  simp only [Pi.star_apply,star_prod,←Finset.prod_mul_distrib]
  rw [←Equiv.sum_comp (ftConcatOutEquiv hqD).symm]
  have he (x : Fin (ftConcatR D L)→ABNOut (ftConcatM L)) (b : Fin (ftConcatR D L)) :
      ftConcatSlice hqD ((ftConcatOutEquiv hqD).symm x) b=x b :=
    congrFun ((ftConcatOutEquiv hqD).apply_symm_apply x) b
  simp_rw [he]
  rw [Fintype.prod_sum]

theorem prodQubitVec_dot {n : ℕ} (φ ψ : Fin n→(Fin 2→ℂ)) :
    star (prodQubitVec φ) ⬝ᵥ prodQubitVec ψ =
      ∏ w,star (φ w) ⬝ᵥ ψ w := by
  unfold prodQubitVec dotProduct
  simp only [Pi.star_apply,star_prod,←Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem localMagicState_prod (L : ℕ) (s : Fin 2) :
    localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L s) =
      prodQubitVec (mkCodeMagicProdVec L 0 (fun _ => magicEigenVec s)) := by
  have he := localDataWitVec_prod_eq_sum_mkCodeMagicProdVec L (abnBasisKet 0) (fun _ => magicEigenVec s)
  change localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L s)=_ at he
  rw [he,Finset.sum_eq_single 0]
  · simp [abnBasisKet]
  · intro c _ hc
    simp [abnBasisKet,hc]
  · simp

private theorem unit_qubit_zero : IsUnitVec (qubitKet (0:Fin 2)) := by
  simp [IsUnitVec,qubitKet,Fin.sum_univ_two]

theorem localMagicState_unit (L : ℕ) (s : Fin 2) :
    IsUnitVec (localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L s)) := by
  rw [unitVec_iff_dot_self,localMagicState_prod,prodQubitVec_dot]
  apply Finset.prod_eq_one
  intro w _
  apply (unitVec_iff_dot_self _).1
  by_cases hd : ∃ i,localConcatDataIdx L i=w
  · obtain ⟨i,rfl⟩ := hd
    rw [mkCodeMagicProdVec_data]
    exact unit_qubit_zero
  · by_cases hw : ∃ i,localConcatWitIdx L i=w
    · obtain ⟨i,rfl⟩ := hw
      rw [mkCodeMagicProdVec_wit]
      exact isUnitVec_magicEigenVec s
    · rw [mkCodeMagicProdVec_other _ _ _ (fun i => ⟨fun h => hd ⟨i,h.symm⟩,fun h => hw ⟨i,h.symm⟩⟩)]
      exact unit_qubit_zero

def globalMagicInit {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (z : Fin 2) : ABNOut (2^D)→ℂ :=
  embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD)
    (fun _ => abnBasisKet 0) (fun _ => magicBlockWitnessVec L z)

theorem globalMagicInit_unit {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (z : Fin 2) :
    IsUnitVec (globalMagicInit hqD z) := by
  rw [globalMagicInit,embedBlockDataWitnessState_eq_blockProd,unitVec_iff_dot_self,blockProd_dot]
  exact Finset.prod_eq_one fun _ _ => (unitVec_iff_dot_self _).1 (localMagicState_unit L z)

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
