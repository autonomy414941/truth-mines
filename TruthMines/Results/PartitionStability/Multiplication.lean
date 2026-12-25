module

public import TruthMines.Core.Algebra.PartitionRank
public import TruthMines.Core.Algebra.TensorStrength

@[expose] public section

/-! A multiplication pairing of a finite field extension has full partition
rank over the ground field in every order. -/

open Finset Module TruthMines.Core.Algebra.PartitionRank TruthMines.Core.Algebra.TensorStrength

namespace TruthMines.Results.PartitionStability

noncomputable section

variable {ι K E A : Type} [Fintype ι] [Field K] [Field E] [Algebra K E]
  [CommRing A] [Algebra K A] {n : ℕ}

def productTable (n : ℕ) (D : A →ₗ[K] K) (b : ι → A) : Tensor n ι ι K :=
  fun f o => D ((∏ i, b (f i)) * b o)

theorem contract_table (D : A →ₗ[K] K) (b : ι → A) (x : Fin n → ι → K) (o : ι) :
    contract (productTable n D b) x o = D ((∏ i, assemble K b (x i)) * b o) := by
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk, Fintype.prod_sum, sum_mul,map_sum]
  refine sum_congr rfl fun f _ => ?_
  have he : ∏ i, x i (f i) • b (f i) = (∏ i, x i (f i)) • ∏ i, b (f i) := by
    simp [Algebra.smul_def,prod_mul_distrib]
  rw [he,smul_mul_assoc,map_smul,smul_eq_mul,productTable,mul_comm]

theorem full (hn : 0 < n) (L : IntermediateField K E) (D : E →ₗ[K] K) (hD : D 1 = 1)
    (b : Basis ι K L) :
    Fintype.card ι ≤ rank (productTable n D (fun j => (b j : E))) := by
  refine lower hn _ (fun x hx he => ?_)
  let u := ∏ i, b.equivFun.symm (x i)
  have hu : u ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    (map_ne_zero_iff _ b.equivFun.symm.injective).mpr (hx i)
  have hb := assemble_basis L b
  have ho (o : ι) : D ((u : E) * (b o : E)) = 0 := by
    have hh := he o
    rw [contract_table] at hh
    simp only [hb] at hh
    simpa [u] using hh
  let y := b.equivFun u⁻¹
  have hy : D ((u : E) * assemble K (fun j => (b j : E)) y) = 0 := by
    simp [assemble, mul_sum, ho]
  rw [hb, show b.equivFun.symm y = u⁻¹ from b.equivFun.symm_apply_apply _] at hy
  have hh : (u : E) * ((u⁻¹ : L) : E) = 1 := congrArg L.val (mul_inv_cancel₀ hu)
  rw [hh,hD] at hy
  exact one_ne_zero hy

end
end TruthMines.Results.PartitionStability
