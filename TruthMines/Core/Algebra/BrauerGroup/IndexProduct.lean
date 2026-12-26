/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.IndexCharacterization
public import TruthMines.Core.Algebra.BrauerGroup.TensorFamily

/-!
# Index divisibility for representatives, powers and tensor products

The index divides the matrix degree of every central simple
representative by the genuine Artin–Wedderburn matrix decomposition.
Powers are controlled by actual splitting fields. The index of a
product divides the product of the indices, using actual tensor
products of the central division representatives.
-/

@[expose] public noncomputable section
open scoped TensorProduct

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K : Type u} [Field K]

/-- The index divides the degree of every actual central simple
representative, not merely the degree of its division representative. -/
theorem brauerIndex_dvd_degree (A : CSA.{u,u} K) {d : ℕ} (hd : Module.finrank K A = d^2) :
    brauerIndex (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K) ∣ d := by
  obtain ⟨n,hn,D,hD,hA,hFin,hCent,⟨e⟩⟩ := exists_centralDivisionMatrixDecomposition A
  let : DivisionRing D := hD
  let : Algebra K D := hA
  let : FiniteDimensional K D := hFin
  let : Algebra.IsCentral K D := hCent
  let x : _root_.BrauerGroup.{u,u} K := Quotient.mk _ A
  have hclass : x = Quotient.mk _ (divisionCSA K D) :=
    brauerClass_eq_divisionCSA_of_matrixEquiv A hn.out e
  have hidx : Module.finrank K D = (brauerIndex x)^2 := by
    rw [hclass,brauerIndex_sq_divisionCSA]
  have h := e.toLinearEquiv.finrank_eq
  rw [hd,Module.finrank_matrix,Fintype.card_fin,hidx] at h
  have he : d = n * brauerIndex x := by
    apply Nat.pow_left_injective (n := 2) (by decide)
    calc
      d^2 = _ := h
      _ = (n * brauerIndex x)^2 := by ring
  exact ⟨n,by rw [he,mul_comm]⟩

/-- Any integral power of a Brauer class has index dividing the
original index, since its original minimal splitting field also
splits that power. -/
theorem brauerIndex_zpow_dvd (x : _root_.BrauerGroup.{u,u} K) (i : ℤ) :
    brauerIndex (x^i) ∣ brauerIndex x := by
  obtain ⟨E,hE,hA,hFin,hSep,he,hx⟩ := brauerIndex_spec x
  let : Field E := hE
  let : Algebra K E := hA
  let : FiniteDimensional K E := hFin
  have hsplit : brauerBaseChange (K := K) (L := E) (x^i) = 1 := by
    rw [map_zpow,hx,one_zpow]
  rw [← he]
  exact brauerIndex_dvd_of_split (x^i) hsplit

/-- Tensor-product index divisibility for actual Brauer classes. -/
theorem brauerIndex_mul_dvd (x y : _root_.BrauerGroup.{u,u} K) :
    brauerIndex (x*y) ∣ brauerIndex x * brauerIndex y := by
  obtain ⟨D,hD,hA,hFin,hC,hd,hx⟩ := exists_centralDivisionRepresentative_index x
  obtain ⟨E,hE,hB,hFinE,hCE,he,hy⟩ := exists_centralDivisionRepresentative_index y
  let : DivisionRing D := hD
  let : Algebra K D := hA
  let : FiniteDimensional K D := hFin
  let : Algebra.IsCentral K D := hC
  let : DivisionRing E := hE
  let : Algebra K E := hB
  let : FiniteDimensional K E := hFinE
  let : Algebra.IsCentral K E := hCE
  let A := tensorCSA (divisionCSA K D) (divisionCSA K E)
  have hdim : Module.finrank K A = (brauerIndex x * brauerIndex y)^2 := by
    change Module.finrank K (D ⊗[K] E) = _
    rw [Module.finrank_tensorProduct,hd,he]
    ring
  have hclass : (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K) = x*y := by
    rw [show A = tensorCSA (divisionCSA K D) (divisionCSA K E) by rfl,brauerClass_tensor,← hx,← hy]
  rw [← hclass]
  exact brauerIndex_dvd_degree A hdim

/-- The index of a finite product divides the product of the
individual indices. -/
theorem brauerIndex_prod_dvd {ι : Type*} (s : Finset ι)
    (f : ι → _root_.BrauerGroup.{u,u} K) :
    brauerIndex (∏ i ∈ s,f i) ∣ ∏ i ∈ s,brauerIndex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h : brauerIndex (1 : _root_.BrauerGroup.{u,u} K) ∣ Module.finrank K K :=
      brauerIndex_dvd_of_split 1 (map_one _)
    simpa using h
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (brauerIndex_mul_dvd _ _).trans (Nat.mul_dvd_mul_left _ ih)

end TruthMines.Core.Algebra.BrauerGroup
