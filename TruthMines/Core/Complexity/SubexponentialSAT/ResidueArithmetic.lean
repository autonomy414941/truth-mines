module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularCount

/-! The separated integer computation is valid after reducing the
fixed table coefficients into any commutative coefficient ring.
Specializing to a prime residue field computes only small residues,
not the exponentially large integer intermediate values. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial

variable {V E I α : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype α] [LinearOrder α]
variable {Q B : ℕ} {S : Type} [CommRing S]
variable (F : ClauseIncidenceSystem V E I)
variable (L : IncidenceLayout F.variableOf F.clauseOf Q B α)

noncomputable local instance groupingFintypeResidueArithmetic (R : ℕ) : Fintype (GroupMeasurements α Q B R) := by
  unfold GroupMeasurements
  infer_instance

local notation "D" => localScale (α := α) (Q := Q)

/-- Only fixed-size coefficient tables and one-bit placement indicators
enter this ring evaluation of the incidence basis. -/
noncomputable def ringPlacedBasis (R : ℕ) (i : I) (v : V) : Polynomial S :=
  ∑ y, C (placedBasisBit L i v y : S) *
    (integerDeformation R (L.label i) y).map (Int.castRingHom S)

omit [Fintype V] [Fintype E] in
theorem ringPlacedBasis_eq (R : ℕ) (i : I) (v : V) :
    ringPlacedBasis (S := S) F L R i v =
      (integerPlacedBasis L R i v).map (Int.castRingHom S) := by
  unfold ringPlacedBasis integerPlacedBasis
  simp [Polynomial.map_sum, Polynomial.map_mul]

noncomputable def ringCorrection (R : ℕ) (t : Fin Q) (i : I) (v : V) : Polynomial S :=
  let p := ringPlacedBasis (S := S) F L R i v
  p.taylor ((t.val : S) + 1) - C (p.eval ((t.val : S) + 1))

omit [Fintype V] [Fintype E] in
theorem ringCorrection_eq (R : ℕ) (t : Fin Q) (i : I) (v : V) :
    ringCorrection (S := S) F L R t i v =
      (integerCorrection F L R t i v).map (Int.castRingHom S) := by
  unfold ringCorrection integerCorrection
  rw [ringPlacedBasis_eq, Polynomial.map_sub, Polynomial.map_taylor, Polynomial.map_C]
  rw [← Polynomial.eval_map_apply]
  simp

noncomputable def ringLocalForm (R : ℕ) (t : Fin Q) (x : V → Bool) (i : I) : S :=
  ∑ y ∈ univ.filter (fun y : ArrayLabel (Fin Q) α =>
    (y t).1 = L.factorSchedule (F.clauseOf i) t),
      (integerLocalCoefficient R (L.label i) y t : S) *
        (placedBit L x (L.copy i) y : S)

omit [Fintype V] [Fintype E] in
theorem ringLocalForm_eq (R : ℕ) (t : Fin Q) (x : V → Bool) (i : I) :
    ringLocalForm (S := S) F L R t x i = (integerLocalForm F L R t x i : S) := by
  unfold ringLocalForm integerLocalForm
  push_cast
  rfl

noncomputable def ringGroupedShift (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool)
    (y : α → GroupMeasurements α Q B R) (i : I) : Polynomial S :=
  C (ringLocalForm (S := S) F L R t (extendGroup (fun v => L.varSchedule v t) g x) i +
    ∑ a ∈ (exceptionalModes α Q R).attach, (integerExceptionalCoefficient R (L.label i) a.1 : S) *
      ∑ h : α, ((y h (L.copy i, a)).1 : S)) +
    ∑ v ∈ U, ringCorrection (S := S) F L R t i v

omit [Fintype V] [Fintype E] in
theorem ringGroupedShift_eq (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool)
    (y : α → GroupMeasurements α Q B R) (i : I) :
    ringGroupedShift (S := S) F L R t U g x y i =
      (integerGroupedShift F L R t U g x y i).map (Int.castRingHom S) := by
  unfold ringGroupedShift integerGroupedShift
  simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum]
  simp_rw [ringCorrection_eq, ringLocalForm_eq]
  congr 1
  congr 1
  simp


noncomputable def ringGroupProduct (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool)
    (y : α → GroupMeasurements α Q B R) : Polynomial S :=
  ∏ e ∈ univ.filter (fun e => L.factorSchedule e t = g),
    scaledClauseFactor F (D R : S) (ringGroupedShift (S := S) F L R t U g x y) e

omit [Fintype V] in
theorem ringGroupProduct_eq (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool)
    (y : α → GroupMeasurements α Q B R) :
    ringGroupProduct (S := S) F L R t U g x y =
      (integerGroupProduct F L R t U g x y).map (Int.castRingHom S) := by
  unfold ringGroupProduct integerGroupProduct
  rw [Polynomial.map_prod]
  simp only [scaledClauseFactor_map]
  have he : ringGroupedShift (S := S) F L R t U g x y =
      fun i => (integerGroupedShift F L R t U g x y i).map (Int.castRingHom S) :=
    funext (ringGroupedShift_eq F L R t U g x y)
  rw [he]
  simp

noncomputable def ringGroupedSum (R : ℕ) (t : Fin Q) (H U : Finset V) : Polynomial S :=
  ∑ y : α → GroupMeasurements α Q B R,
    ∏ g : α,
      ∑ a ∈ univ.filter (fun a => groupMeasurements L R t g a = y g ∧ groupAdmissible L t H g a),
        ringGroupProduct (S := S) F L R t U g a y

theorem ringGroupedSum_eq (R : ℕ) (t : Fin Q) (H U : Finset V) :
    ringGroupedSum (S := S) F L R t H U =
      (integerGroupedSum F L R t H U).map (Int.castRingHom S) := by
  simp [ringGroupedSum, integerGroupedSum, Polynomial.map_sum, Polynomial.map_prod, ringGroupProduct_eq]

/-- Every sum, product and Taylor coefficient is evaluated directly in
the coefficient ring, with the same finite index ranges. -/
noncomputable def ringSeparatedJet (R : ℕ) (t : Fin Q) (j : ℕ) : S :=
  ∑ H ∈ (univ : Finset (Finset V)).filter (fun H => H.card ≤ j),
    ∑ U ∈ H.powerset, (-1 : S) ^ (H.card - U.card) *
      (ringGroupedSum (S := S) F L R t H U).coeff j

theorem ringSeparatedJet_eq (R : ℕ) (t : Fin Q) (j : ℕ) :
    ringSeparatedJet (S := S) F L R t j = (integerSeparatedJet F L R t j : S) := by
  unfold ringSeparatedJet integerSeparatedJet
  push_cast
  simp [ringGroupedSum_eq]

/-- A direct prime-field computation of the scaled original native
count, by interpolation of the ring jets. -/
noncomputable def residueCount (p R J : ℕ) [Fact p.Prime] : ZMod p :=
  (hasseInterpolate (modularNode p Q) J
    (fun t j => ringSeparatedJet (S := ZMod p) F L R t j.val)).eval 0

theorem residueCount_eq {p : ℕ} [Fact p.Prime] (hp : Q ≤ p)
    (R J : ℕ) (hJ : 0 < J) (hdeg : Fintype.card I * (2 * R) < Q * J) :
    residueCount F L p R J =
      (D R : ZMod p) ^ Fintype.card I * (countAssignments F : ZMod p) := by
  simpa [residueCount, modularCount, ringSeparatedJet_eq] using
    modularCount_eq F L hp R J hJ hdeg

end TruthMines.Core.Complexity.SubexponentialSAT

