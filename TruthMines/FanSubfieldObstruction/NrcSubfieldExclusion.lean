import TruthMines.FanSubfieldObstruction.NrcHeightClass
import TruthMines.FanSubfieldObstruction.NrcHeightInterpolation
import TruthMines.FanSubfieldObstruction.NrcSubfieldExclusionData

/-!
# Chart normalization and subfield lift exclusion for the rational normal quartic

Every admissible lift of the ten-point rational normal quartic over the
nine-element field normalizes uniquely on its first six labels. Every
normalized base-field residual height satisfies one of the 210 six-point
quartic linear dependencies, so no base-field height yields an eleven-arc
over any extension field.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Embed the first five frame indices into `Fin 10`. -/
def frameIndex (i : Fin 5) : Fin 10 := ⟨i.val, by omega⟩

private def decodeF9 (x : Nat) : F9 := fin9ToF9 (Fin.ofNat 9 x)

private def frameBase : Matrix (Fin 5) (Fin 5) F9 :=
  fun i j => base (frameIndex i) j

private def frameInv : Matrix (Fin 5) (Fin 5) F9 :=
  fun i j => decodeF9 (SubfieldExclusionData.frameInverse (5 * i.val + j.val))

private theorem frame_mul_inv : ∀ i l : Fin 5,
    (∑ j : Fin 5, frameBase i j * frameInv j l) = if i = l then 1 else 0 := by
  decide +kernel

private def six (s : Fin 210) (m : Fin 6) : Fin 10 :=
  Fin.ofNat 10 (SubfieldExclusionData.sixLabel (6 * s.val + m.val))

private def rel (s : Fin 210) (m : Fin 6) : F9 :=
  decodeF9 (SubfieldExclusionData.sixRelation (6 * s.val + m.val))

private theorem six_strictMono : ∀ s : Fin 210, StrictMono (six s) := by decide +kernel

private theorem rel_last : ∀ s : Fin 210, rel s 5 = 1 := by decide +kernel

private theorem rel_base : ∀ (s : Fin 210) (k : Fin 5),
    (∑ m : Fin 6, rel s m * base (six s m) k) = 0 := by decide +kernel

private def witnessIndex (a b c d : Fin 9) : Nat :=
  a.val + 9 * b.val + 81 * c.val + 729 * d.val

private theorem witness_lt : ∀ a b c d : Fin 9,
    SubfieldExclusionData.witnessForm (witnessIndex a b c d) < 210 := by
  intro a
  fin_cases a <;> decide +kernel

private def witnessAt (a b c d : Fin 9) : Fin 210 :=
  ⟨SubfieldExclusionData.witnessForm (witnessIndex a b c d), witness_lt a b c d⟩

private def reducedSubfield (a b c d : Fin 9) : Fin 10 → F9 :=
  ![0, 0, 0, 0, 0, 1, fin9ToF9 a, fin9ToF9 b, fin9ToF9 c, fin9ToF9 d]

private theorem witness_rel : ∀ a b c d : Fin 9,
    (∑ m : Fin 6, rel (witnessAt a b c d) m *
      reducedSubfield a b c d (six (witnessAt a b c d) m)) = 0 := by
  intro a
  fin_cases a <;> decide +kernel

private def digitOf (x : F9) : Fin 9 :=
  Fin.ofNat 9 (x.re.val + 3 * x.im.val)

private theorem fin9ToF9_digitOf : ∀ x : F9, fin9ToF9 (digitOf x) = x := by decide +kernel

variable {K : Type*} [Field K]

/-- Symmetric form of projective height-class equivalence. -/
theorem SameHeightClass.symm (φ : F9 →+* K) {h g : Fin 10 → K}
    (hc : SameHeightClass φ h g) : SameHeightClass φ g h := by
  obtain ⟨a, ha, d, rfl⟩ := hc
  refine ⟨a⁻¹, inv_ne_zero ha, fun j => -(a⁻¹ * d j), ?_⟩
  funext u
  simp only [changeHeight, mul_add, neg_mul, sum_neg_distrib, mul_sum, mul_assoc]
  have hcancel : a⁻¹ * (a * g u) = g u := by
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  rw [hcancel]
  ring

/-- Transitive composition of projective height-class equivalence. -/
theorem SameHeightClass.trans (φ : F9 →+* K) {h g f : Fin 10 → K}
    (h1 : SameHeightClass φ h g) (h2 : SameHeightClass φ g f) :
    SameHeightClass φ h f := by
  obtain ⟨a, ha, d, rfl⟩ := h1
  obtain ⟨b, hb, e, rfl⟩ := h2
  refine ⟨a * b, mul_ne_zero ha hb, fun j => a * e j + d j, ?_⟩
  funext u
  simp only [changeHeight, mul_add, add_mul, mul_sum, sum_add_distrib, mul_assoc]
  ring

private def frameCoord (φ : F9 →+* K) (h : Fin 10 → K) (j : Fin 5) : K :=
  ∑ l : Fin 5, φ (frameInv j l) * h (frameIndex l)

/-- Height after subtracting the unique quartic interpolant on the first five labels. -/
def frameResidual (φ : F9 →+* K) (h : Fin 10 → K) : Fin 10 → K :=
  changeHeight φ 1 (fun j => -frameCoord φ h j) h

theorem frameResidual_class (φ : F9 →+* K) (h : Fin 10 → K) :
    SameHeightClass φ (frameResidual φ h) h :=
  ⟨1, one_ne_zero, fun j => -frameCoord φ h j, rfl⟩

theorem frameResidual_vanish (φ : F9 →+* K) (h : Fin 10 → K) (i : Fin 5) :
    frameResidual φ h (frameIndex i) = 0 := by
  change 1 * h (frameIndex i) +
      ∑ j : Fin 5, (-frameCoord φ h j) * φ (base (frameIndex i) j) = 0
  simp only [one_mul, frameCoord, neg_mul, sum_neg_distrib, sum_mul]
  have hsum : (∑ j : Fin 5, ∑ l : Fin 5,
      φ (frameInv j l) * h (frameIndex l) * φ (base (frameIndex i) j)) =
      h (frameIndex i) := by
    rw [sum_comm]
    calc
      (∑ l : Fin 5, ∑ j : Fin 5,
          φ (frameInv j l) * h (frameIndex l) * φ (base (frameIndex i) j))
        = ∑ l : Fin 5, h (frameIndex l) *
            φ (∑ j : Fin 5, frameBase i j * frameInv j l) := by
          refine sum_congr rfl fun l _ => ?_
          rw [map_sum, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [map_mul]
          dsimp [frameBase]
          ring
      _ = h (frameIndex i) := by
          simp [frame_mul_inv, apply_ite φ]
  rw [hsum, add_neg_cancel]

theorem frameResidual_five_ne_zero (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) : frameResidual φ h 5 ≠ 0 := by
  intro hz
  have harc : IsArc (normalLift φ (frameResidual φ h)) :=
    (height_class_invariants φ (frameResidual_class φ h)).1.mpr ha
  let f : Fin 6 → Fin 11 := fun m => ⟨m.val + 1, by omega⟩
  have hf : Function.Injective f := by
    intro x y hxy
    exact Fin.ext (Nat.add_right_cancel (Fin.ext_iff.mp hxy))
  have hdet := harc f hf
  apply hdet
  apply Matrix.det_eq_zero_of_column_eq_zero 0
  intro m
  fin_cases m
  · exact frameResidual_vanish φ h 0
  · exact frameResidual_vanish φ h 1
  · exact frameResidual_vanish φ h 2
  · exact frameResidual_vanish φ h 3
  · exact frameResidual_vanish φ h 4
  · exact hz

/-- Every admissible full normal lift belongs to a projective height class vanishing
on the first five labels with unit sixth height. -/
theorem normalLift_chart_normalize (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) :
    ∃ g : Fin 10 → K, SameHeightClass φ h g ∧
      (∀ i : Fin 5, g (frameIndex i) = 0) ∧ g 5 = 1 := by
  let r := frameResidual φ h
  have hr5 : r 5 ≠ 0 := frameResidual_five_ne_zero φ h ha
  let g := changeHeight φ (r 5)⁻¹ 0 r
  have hrg : SameHeightClass φ g r := ⟨(r 5)⁻¹, inv_ne_zero hr5, 0, rfl⟩
  refine ⟨g, SameHeightClass.trans φ (SameHeightClass.symm φ (frameResidual_class φ h))
    (SameHeightClass.symm φ hrg), ?_, ?_⟩
  · intro i
    have hv := frameResidual_vanish φ h i
    change (r 5)⁻¹ * r (frameIndex i) + ∑ j : Fin 5, (0 : K) * φ (base (frameIndex i) j) = 0
    simp [r, hv]
  · change (r 5)⁻¹ * r 5 + ∑ j : Fin 5, (0 : K) * φ (base 5 j) = 1
    simp [inv_mul_cancel₀ hr5]

/-- No base-field height lifts the ten-point rational normal quartic over `GF(9)`
to an eleven-arc in any extension field. -/
theorem no_subfield_normalLift_arc (φ : F9 →+* K) (g : Fin 10 → F9) :
    ¬ IsArc (normalLift φ (fun u => φ (g u))) := by
  intro ha
  have ha_base : IsArc (normalLift (.id F9) g) := by
    intro f hf
    have hd := ha f hf
    intro hz
    apply hd
    have hmap : Matrix.of (fun i => normalLift φ (fun u => φ (g u)) (f i)) =
        φ.mapMatrix (Matrix.of (fun i => normalLift (.id F9) g (f i))) := by
      apply Matrix.ext
      intro i j
      change normalLift φ (fun u => φ (g u)) (f i) j = φ (normalLift (.id F9) g (f i) j)
      generalize f i = x
      cases x using Fin.cases <;> cases j using Fin.cases <;>
        simp [normalLift]
    rw [hmap, ← RingHom.map_det, hz, map_zero]
  obtain ⟨r, hclass, hr0, hr5⟩ := normalLift_chart_normalize (.id F9) g ha_base
  have hr_arc : IsArc (normalLift (.id F9) r) :=
    (height_class_invariants (.id F9) hclass).1.mp ha_base
  let a := digitOf (r 6)
  let b := digitOf (r 7)
  let c := digitOf (r 8)
  let d := digitOf (r 9)
  have hr_eq : r = reducedSubfield a b c d := by
    funext u
    fin_cases u
    · exact hr0 0
    · exact hr0 1
    · exact hr0 2
    · exact hr0 3
    · exact hr0 4
    · exact hr5
    · exact (fin9ToF9_digitOf (r 6)).symm
    · exact (fin9ToF9_digitOf (r 7)).symm
    · exact (fin9ToF9_digitOf (r 8)).symm
    · exact (fin9ToF9_digitOf (r 9)).symm
  let s := witnessAt a b c d
  let f : Fin 6 → Fin 11 := fun m => (six s m).succ
  have hf : Function.Injective f := (Fin.succ_injective 10).comp (six_strictMono s).injective
  let M : Matrix (Fin 6) (Fin 6) F9 := Matrix.of (fun m => normalLift (.id F9) r (f m))
  have hdet : Mᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hr_arc f hf
  have hker : Mᵀ.mulVec (rel s) = 0 := by
    funext j
    change (∑ m : Fin 6, normalLift (.id F9) r (six s m).succ j * rel s m) = 0
    cases j using Fin.cases with
    | zero =>
      rw [hr_eq]
      change (∑ m : Fin 6, reducedSubfield a b c d (six s m) * rel s m) = 0
      simpa only [s, mul_comm] using witness_rel a b c d
    | succ k =>
      change (∑ m : Fin 6, base (six s m) k * rel s m) = 0
      simpa only [mul_comm] using rel_base s k
  have hzero := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hker) 5
  exact one_ne_zero ((rel_last s).symm.trans hzero)

end TruthMines.FanSubfieldObstruction.NrcSecant
