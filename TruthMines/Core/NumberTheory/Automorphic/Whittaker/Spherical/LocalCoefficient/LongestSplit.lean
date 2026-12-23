module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.InversionHaarProduct
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Conductor
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.SimpleCell

/-! # Longest Split -/

@[expose] public section

open Matrix MeasureTheory MeasureTheory.Measure Topology

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open LinearAlgebra.GeneralLinear Arith Intertwining Intertwining.Smooth Whittaker.Genericity
open Whittaker.HaarIntegral Whittaker.Witness

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "w₀" => Gn.perm Fv L
local notation "O" => Place.subring (Place.fin v)

def removeSimple (i j : Fin n) : Equiv.Perm (Fin n) := Equiv.swap i j * L

theorem removeSimple_mul (i j : Fin n) : Equiv.swap i j * removeSimple i j = L := by
  rw [removeSimple, ← mul_assoc, Equiv.swap_mul_self, one_mul]

theorem removeSimple_ascent {i j : Fin n} (h : IsSimpleRoot i j) :
    (removeSimple i j).symm i < (removeSimple i j).symm j := by
  have he (x : Fin n) : (removeSimple i j).symm x = Fin.rev (Equiv.swap i j x) := by
    change ((Equiv.swap i j * L)⁻¹) x = _
    rw [_root_.mul_inv_rev,Equiv.Perm.mul_apply]
    change (Fin.revPerm (n := n)).symm ((Equiv.swap i j).symm x) = _
    rw [Fin.revPerm_symm,Equiv.symm_swap]
    rfl
  rw [he,he,Equiv.swap_apply_left,Equiv.swap_apply_right]
  simpa only [Fin.rev_lt_rev] using h.lt

def inversionChange {w w' : Equiv.Perm (Fin n)} (h : w = w') :
    inversionUnipotent Fv w ≃ₜ inversionUnipotent Fv w' := by
  subst w'
  exact Homeomorph.refl _

private theorem inversionChange_val {w w' : Equiv.Perm (Fin n)} (h : w=w')
    (x : inversionUnipotent Fv w) : (inversionChange v h x).val = x.val := by
  subst w'
  rfl

private theorem inversionChange_integral {w w' : Equiv.Perm (Fin n)} (h : w=w')
    (x : inversionUnipotent Fv w) :
    inversionChange v h x ∈ inversionUnipotentIntegers v w' ↔ x ∈ inversionUnipotentIntegers v w := by
  subst w'
  rfl

private theorem inversionChange_measurePreserving {w w' : Equiv.Perm (Fin n)} (h : w=w') :
    MeasurePreserving (inversionChange v h) (inversionUnipotentHaar v w) (inversionUnipotentHaar v w') := by
  subst w'
  exact MeasurePreserving.id _

def longSplit {i j : Fin n} (h : IsSimpleRoot i j) :
    Fv × inversionUnipotent Fv (removeSimple i j) ≃ₜ Nv :=
  (inversionSimpleSplitHomeomorph h (removeSimple i j) (removeSimple_ascent h)).trans
    (inversionChange v (removeSimple_mul i j))

theorem longSplit_measurePreserving {i j : Fin n} (h : IsSimpleRoot i j) :
    MeasurePreserving (longSplit v h)
      ((unitAdditiveHaar v).prod (inversionUnipotentHaar v (removeSimple i j)))
      (inversionUnipotentHaar v L) :=
  (inversionChange_measurePreserving v (removeSimple_mul i j)).comp
    (inversionSimpleSplit_measurePreserving v h (removeSimple i j) (removeSimple_ascent h))

theorem longSplit_integral_iff {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (z : inversionUnipotent Fv (removeSimple i j)) :
    longSplit v h (t,z) ∈ inversionUnipotentIntegers v L ↔
      t ∈ O ∧ z ∈ inversionUnipotentIntegers v (removeSimple i j) := by
  unfold longSplit
  change inversionChange v (removeSimple_mul i j)
    (inversionSimpleSplitHomeomorph h (removeSimple i j) (removeSimple_ascent h) (t,z)) ∈ _ ↔ _
  rw [inversionChange_integral]
  exact inversionSimpleSplitHomeomorph_integral_iff v h (removeSimple i j) (removeSimple_ascent h) t z

def longSplitBase {i j : Fin n} (h : IsSimpleRoot i j)
    (z : inversionUnipotent Fv (removeSimple i j)) : Gv :=
  (inversionSimpleEmbedding h (removeSimple i j) (removeSimple_ascent h) z).val

theorem longSplit_val {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (z : inversionUnipotent Fv (removeSimple i j)) :
    (longSplit v h (t,z)).val = longSplitBase v h z * (upperUnipotentRoot h.lt t).val := by
  unfold longSplit
  change (inversionChange v (removeSimple_mul i j) _).val = _
  rw [inversionChange_val]
  rfl

/-- Split off the final root from the common zero-coordinate representative. -/
theorem longSplit_zero_mul_root {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (z : inversionUnipotent Fv (removeSimple i j)) :
    longSplit v h (t,z) = longSplit v h (0,z) * upperUnipotentRoot h.lt t := by
  apply Subtype.ext
  change (longSplit v h (t,z)).val =
    (longSplit v h (0,z)).val * (upperUnipotentRoot h.lt t).val
  rw [longSplit_val, longSplit_val]
  have hz : (upperUnipotentRoot h.lt (0 : Fv)).val = 1 := by
    apply Units.ext
    change Matrix.transvection i j (0 : Fv) = 1
    simp
  rw [hz, mul_one]

theorem longSplit_inv {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (z : inversionUnipotent Fv (removeSimple i j)) :
    (longSplit v h (t,z)).val⁻¹ =
      (upperUnipotentRoot h.lt (-t)).val * (longSplitBase v h z)⁻¹ := by
  rw [longSplit_val,_root_.mul_inv_rev]
  congr 1
  let N := inversionSimpleSection (F := Fv) h (removeSimple i j) (removeSimple_ascent h)
  have hv := congrArg Subtype.val (map_inv N (Multiplicative.ofAdd t))
  exact hv.symm

open scoped Classical in
theorem simpleKernel_seed_longSplit {i j : Fin n} (h : IsSimpleRoot i j)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : IsConductorZero v ψ) (t : Fv)
    (z : inversionUnipotent Fv (removeSimple (Fin.rev j) (Fin.rev i))) (x : Fvˣ) :
    fullSimpleKernel v α h (seedVector v α ψ hopen).val
      (w₀*(longSplit v (rev_simple_root h) (t,z)).val⁻¹) x =
      ((v.asIdeal.absNorm : ℂ)^v.ord x * ((α i : ℂ)/α j)^(-v.ord x)) *
        (if t-x.val⁻¹ ∈ O ∧
          z ∈ inversionUnipotentIntegers v (removeSimple (Fin.rev j) (Fin.rev i))
         then (1 : ℂ) else 0) := by
  classical
  let hj := rev_simple_root h
  let b := longSplitBase v hj z
  rw [longSplit_inv v hj, ← mul_assoc,fullSimpleKernel_longest_chart v α h]
  have ha : x.val⁻¹ + -t = -(t-x.val⁻¹) := by ring
  rw [ha]
  have hg : w₀ * (upperUnipotentRoot hj.lt (-(t-x.val⁻¹))).val * (longSplitBase v hj z)⁻¹ =
      w₀*(longSplit v hj (t-x.val⁻¹,z)).val⁻¹ := by
    rw [mul_assoc,longSplit_inv v hj]
  rw [hg]
  have hseed :
      (seedVector v α ψ hopen).val.val.val
        (w₀*(longSplit v hj (t-x.val⁻¹,z)).val⁻¹) =
        (seedNeighborhood v ψ : Set Nv).indicator (fun _ => (1 : ℂ))
          (longSplit v hj (t-x.val⁻¹,z)) :=
    seedVector_value v α ψ hopen _
  rw [hseed]
  have hm : longSplit v hj (t-x.val⁻¹,z) ∈ seedNeighborhood v ψ ↔
      t-x.val⁻¹ ∈ O ∧ z ∈ inversionUnipotentIntegers v (removeSimple (Fin.rev j) (Fin.rev i)) := by
    refine ⟨fun hu => (longSplit_integral_iff v hj _ _).mp hu.1,?_⟩
    intro hu
    have hI := (longSplit_integral_iff v hj _ _).mpr hu
    exact ⟨hI,hψ.trivial_integral _ hI⟩
  by_cases hz : t-x.val⁻¹ ∈ O ∧
      z ∈ inversionUnipotentIntegers v (removeSimple (Fin.rev j) (Fin.rev i))
  · rw [Set.indicator_of_mem (hm.mpr hz),ite_eq_left hz]
  · rw [Set.indicator_of_notMem (fun h => hz (hm.mp h)),ite_eq_right hz]

end Spherical
