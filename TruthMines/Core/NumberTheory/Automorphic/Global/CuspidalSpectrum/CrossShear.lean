/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.BlockHaar

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField
open scoped Classical BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (b : Fin n→ℕ) (hb : Monotone b)

def joinBlock {R : Type*} (x : Index (Pattern.ofLT b)→R) (y : Index (internalPattern b)→R) :
    Index (Pattern.full n)→R :=
  fun ij => match blockRootEquiv b hb ij with
    | .inl a => x a
    | .inr a => y a

theorem joinBlock_apply_radical {R : Type*}
    (x : Index (Pattern.ofLT b)→R) (y : Index (internalPattern b)→R)
    (ij : Index (Pattern.full n)) (h : b ij.val.1 < b ij.val.2) :
    joinBlock b hb x y ij = x ⟨ij.val,h⟩ := by
  simp [joinBlock,blockRootEquiv,h]

theorem joinBlock_apply_internal {R : Type*}
    (x : Index (Pattern.ofLT b)→R) (y : Index (internalPattern b)→R)
    (ij : Index (Pattern.full n)) (h : b ij.val.1 = b ij.val.2) :
    joinBlock b hb x y ij = y ⟨ij.val,ij.property,h⟩ := by
  simp [joinBlock,blockRootEquiv,h]

def joinBlockEquiv (R : Type*) :
    ((Index (Pattern.ofLT b)→R) × (Index (internalPattern b)→R)) ≃
      (Index (Pattern.full n)→R) :=
  (Equiv.sumPiEquivProdPi (fun _ : Index (Pattern.ofLT b) ⊕ Index (internalPattern b) => R)).symm.trans
    (Equiv.piCongrLeft (fun _ : Index (Pattern.full n) => R)
      (blockRootEquiv b hb).symm)

theorem joinBlockEquiv_apply {R : Type*} (v : (Index (Pattern.ofLT b)→R) × (Index (internalPattern b)→R)) :
    joinBlockEquiv b hb R v = joinBlock b hb v.1 v.2 := by
  funext j
  simp [joinBlockEquiv,joinBlock, Equiv.sumPiEquivProdPi, Equiv.piCongrLeft,
    Equiv.piCongrLeft']
  cases blockRootEquiv b hb j <;> rfl

theorem joinBlock_add_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (x : Index (Pattern.ofLT b)→R) (y : Index (internalPattern b)→R) :
    (fun i => f (joinBlock b hb x y i)) = joinBlock b hb (fun i=>f (x i)) (fun i=>f (y i)) := by
  funext i
  unfold joinBlock
  split <;> rfl

theorem joinBlock_add {R : Type*} [Add R]
    (x₁ x₂ : Index (Pattern.ofLT b)→R) (y₁ y₂ : Index (internalPattern b)→R) :
    joinBlock b hb (x₁+x₂) (y₁+y₂) = joinBlock b hb x₁ y₁+joinBlock b hb x₂ y₂ := by
  funext i
  simp only [joinBlock,Pi.add_apply]
  cases blockRootEquiv b hb i <;> rfl

/-- The cross-block coordinates of multiplication of a radical element by a
fixed Levi element on the left. The correction is triangular in the raw
entries, not a choice of abstract linear representation. -/
def crossShear (w : (internalPattern b).grp (Adele K))
    (x : Index (Pattern.ofLT b)→Adele K) : Index (Pattern.ofLT b)→Adele K :=
  fun ij => (w.val.val*(grpOfCoords (Pattern.ofLT b) x).val.val) ij.val.1 ij.val.2

include hb in
theorem crossShear_preserving (w : (internalPattern b).grp (Adele K)) :
    MeasurePreserving (crossShear b w)
      (Measure.pi fun _ : Index (Pattern.ofLT b)=>Adele.dx K)
      (Measure.pi fun _ : Index (Pattern.ofLT b)=>Adele.dx K) := by
  let I := Index (Pattern.ofLT b)
  let δ (ij : I) (x : I→Adele K) : Adele K :=
    ∑ k ∈ ((Pattern.full n).between ij.val.1 ij.val.2).attach,
      if h : b k.val < b ij.val.2 then w.val ij.val.1 k.val * x ⟨(k.val,ij.val.2),h⟩ else 0
  have hm (ij : I) : Measurable (δ ij) := by
    apply Finset.measurable_sum
    intro k _
    by_cases h : b k.val < b ij.val.2
    · simp only [dite_eq_left h]
      exact measurable_const.mul (continuous_apply _).measurable
    · simp only [dite_eq_right h]
      exact measurable_const
  let weight (ij : I) : ℕ := ij.val.1.val
  have hstrict (ij : I) (x y : I→Adele K)
      (hxy : ∀ j : I,weight ij < weight j → x j=y j) : δ ij x=δ ij y := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : b k.val < b ij.val.2
    · simp only [dite_eq_left h]
      rw [hxy ⟨(k.val,ij.val.2),h⟩
        (((Pattern.full n).mem_between _ _ _).1 k.property).1]
    · simp only [dite_eq_right h]
  have hmp := measurePreserving_triangular_shear (Adele.dx K) weight δ hm hstrict
  have he : crossShear b w = fun x ij=>x ij+δ ij x := by
    funext x ij
    let v := grpOfCoords (Pattern.ofLT b) x
    let i := ij.val.1
    let j := ij.val.2
    have hij : i<j := lt_of_not_ge fun h=>ij.property.not_ge (hb h)
    have hwi : w.val i j=0 := by
      rw [w.property (fun h=>ij.property.ne h.2),Matrix.one_apply_ne hij.ne]
    change ((internalInclusion b w).val.val*(radicalInclusion b hb v).val.val) i j = _
    rw [(internalInclusion b w).property.mul_apply_of_lt (radicalInclusion b hb v).property hij]
    change w.val.val i j+v.val.val i j+∑ k∈(Pattern.full n).between i j,
      w.val.val i k*v.val.val k j = _
    rw [hwi,zero_add,grpOfCoords_apply_of_lt (Pattern.ofLT b) x ij.property]
    congr 1
    rw [←Finset.sum_attach ((Pattern.full n).between i j)]
    apply Finset.sum_congr rfl
    intro k _
    have hkj : k.val<j := (((Pattern.full n).mem_between i j k.val).1 k.property).2
    by_cases h : b k.val<b j
    · rw [show v.val k.val j=x ⟨(k.val,j),h⟩ from grpOfCoords_apply_of_lt _ _ h]
      simp [h,i,j]
    · rw [v.property h,Matrix.one_apply_ne hkj.ne,mul_zero]
      simp [h,j]
  rw [he]
  exact hmp

theorem coords_internal_mul_radical
    (w : (internalPattern b).grp (Adele K)) (x : Index (Pattern.ofLT b)→Adele K) :
    coordsOfGrp (Pattern.full n) (internalInclusion b w *
      radicalInclusion b hb (grpOfCoords (Pattern.ofLT b) x)) =
      joinBlock b hb (crossShear b w x) (coordsOfGrp (internalPattern b) w) := by
  funext ij
  rcases (hb (show ij.val.1 ≤ ij.val.2 from (show ij.val.1 < ij.val.2 from ij.property).le)).lt_or_eq with h|h
  · rw [joinBlock_apply_radical b hb _ _ _ h]
    rfl
  · rw [joinBlock_apply_internal b hb _ _ _ h]
    have hp : internalProjection b hb (internalInclusion b w*
        radicalInclusion b hb (grpOfCoords (Pattern.ofLT b) x))=w := by
      rw [map_mul,internalProjection_inclusion,internalProjection_radical,mul_one]
    have he := internalPart_apply_same b (internalInclusion b w*
        radicalInclusion b hb (grpOfCoords (Pattern.ofLT b) x)) h
    change (internalProjection b hb _).val ij.val.1 ij.val.2 = _ at he
    rw [hp] at he
    exact he.symm

end TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
end
end
