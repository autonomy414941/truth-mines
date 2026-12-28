/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleOrbitReference5

@[expose] public noncomputable section

open Finset Function
open scoped BigOperators InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open IKFive

/-- The explicit four-slot orbit energy is exactly the Hilbert fibre
norm used in the native bundle wave and transport inequalities. -/
theorem orbitTensorSq_pack_norm5 (F : Tensor13Field5) (x : Vec5) :
    orbitTensorSq5 F x=‖packNativeTensor5 (ikTensorField13_5 F x)‖^2 := by
  rw [←real_inner_self_eq_norm_sq,nativeTensorFibre_inner5]
  unfold orbitTensorSq5
  rw [Fintype.sum_prod_type]
  let e : (Fin 3→Fin 5) ≃ Fin 5×Fin 5×Fin 5 :=
    { toFun := fun q=>(q 0,q 1,q 2)
      invFun := fun q=>![q.1,q.2.1,q.2.2]
      left_inv := fun q=>by ext i; fin_cases i <;> rfl
      right_inv := fun q=>by rcases q with ⟨a,b,c⟩; rfl }
  apply Finset.sum_congr rfl
  intro k _
  change (∑ q : Fin 5×Fin 5×Fin 5,(F x k q.1 q.2.1 q.2.2)^2)=
    ∑ q : Fin 3→Fin 5,F x k (q 0) (q 1) (q 2)*F x k (q 0) (q 1) (q 2)
  exact (Fintype.sum_equiv e _ _ fun q=>by simp [e,pow_two]).symm

/-- The actual endomorphism energy on the right of the zero-mode
estimate is the corresponding rank-one packed Hilbert norm. -/
theorem orbitEndomorphSq_pack_norm5 (M : Vec5→Fin 5→Fin 5→ℝ) (x : Vec5) :
    orbitEndomorphSq5 M x=‖packNativeTensor5 (fun k (i : Fin 1→Fin 5)=>M x k (i 0))‖^2 := by
  rw [←real_inner_self_eq_norm_sq,nativeTensorFibre_inner5]
  unfold orbitEndomorphSq5
  let e : (Fin 1→Fin 5) ≃ Fin 5 :=
    { toFun := fun q=>q 0
      invFun := fun q=>![q]
      left_inv := fun q=>by ext i; fin_cases i; rfl
      right_inv := fun q=>rfl }
  apply Finset.sum_congr rfl
  intro k _
  change (∑ i : Fin 5,(M x k i)^2)=∑ i : Fin 1→Fin 5,M x k (i 0)*M x k (i 0)
  exact (Fintype.sum_equiv e _ _ fun q=>by simp only [pow_two]; rfl).symm

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
