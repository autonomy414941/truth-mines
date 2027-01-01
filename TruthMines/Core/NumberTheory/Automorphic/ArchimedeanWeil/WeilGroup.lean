/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil.Characters

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Archimedean Weil Groups and Local Reciprocity

This module constructs the complex Weil group `W_ℂ = ℂˣ` and the real Weil group
`W_ℝ = ℂˣ ⊔ jℂˣ ⊂ ℍˣ` inside Hamilton's real quaternion algebra `Quaternion ℝ`,
and establishes the structure and local reciprocity of `W_ℝ` following:

* J. Tate, *Number Theoretic Background*, Proc. Sympos. Pure Math. 33, Part 2
  (1979), §1.4.
* A. W. Knapp, *Local Langlands Correspondence: The Archimedean Case*,
  Proc. Sympos. Pure Math. 55, Part 2 (1994), §2.

Main results:
* `isClosed_realWeilSubgroup`: `W_ℝ` is a closed subgroup of `ℍˣ`.
* `galoisProj` and the non-splitting short exact sequence `1 → W_ℂ → W_ℝ → {±1} → 1`.
* `recR`: continuous, open, surjective homomorphism `W_ℝ →* ℝˣ`.
* `ker_recR_eq_commutator`: `ker recR = [W_ℝ, W_ℝ] = S¹`.
* `realWeilAbEquiv`: topological group isomorphism `W_ℝ^{ab} ≃ₜ* ℝˣ`.
* Universal factorization of continuous 1-dimensional characters through `recR`.

This is an independent MIT-licensed formalization following the cited
literature; the topic selection and scope were inspired by the archimedean
Weil group and local factor development in
`https://github.com/constantterm/gln` (commit `9924a353`).
-/

@[expose] public section

open scoped Topology ComplexConjugate commutatorElement

namespace TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil

/-! ### The complex and real Weil groups -/

/-- The complex Weil group `W_ℂ = ℂˣ`. -/
abbrev ComplexWeil : Type := ℂˣ

/-- The underlying real quaternion element `j = ⟨0, 0, 1, 0⟩ ∈ ℍ`. -/
def quatJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

@[simp] lemma quatJ_re : quatJ.re = 0 := rfl
@[simp] lemma quatJ_imI : quatJ.imI = 0 := rfl
@[simp] lemma quatJ_imJ : quatJ.imJ = 1 := rfl
@[simp] lemma quatJ_imK : quatJ.imK = 0 := rfl

lemma quatJ_mul_self : quatJ * quatJ = -1 := by
  ext <;> simp [quatJ]

lemma quatJ_normSq : Quaternion.normSq quatJ = 1 := by
  simp [Quaternion.normSq_def', quatJ]

/-- The element `j ∈ ℍˣ`. -/
def quatJUnit : (Quaternion ℝ)ˣ where
  val := quatJ
  inv := -quatJ
  val_inv := by rw [mul_neg, quatJ_mul_self, neg_neg]
  inv_val := by rw [neg_mul, quatJ_mul_self, neg_neg]

@[simp] lemma quatJUnit_val : (quatJUnit : Quaternion ℝ) = quatJ := rfl

lemma quatJ_mul_coeComplex (z : ℂ) : quatJ * (z : Quaternion ℝ) = ⟨0, 0, z.re, -z.im⟩ := by
  ext <;> simp [quatJ]

lemma quatJ_conj_coeComplex (z : ℂ) :
    quatJ * (z : Quaternion ℝ) * (-quatJ) = ((conj z : ℂ) : Quaternion ℝ) := by
  rw [quatJ_mul_coeComplex]
  ext <;> simp [quatJ]

lemma coeComplex_mul_quatJ (z : ℂ) :
    (z : Quaternion ℝ) * quatJ = quatJ * ((conj z : ℂ) : Quaternion ℝ) := by
  rw [quatJ_mul_coeComplex]
  ext <;> simp [quatJ]

/-- The subgroup `W_ℝ = ℂˣ ⊔ jℂˣ ⊂ ℍˣ` of the units of Hamilton's quaternions. -/
def realWeilSubgroup : Subgroup (Quaternion ℝ)ˣ where
  carrier := {q | (q.val.imJ = 0 ∧ q.val.imK = 0) ∨ (q.val.re = 0 ∧ q.val.imI = 0)}
  one_mem' := Or.inl ⟨rfl, rfl⟩
  mul_mem' := by
    intro a b ha hb
    rcases ha with ⟨haJ, haK⟩ | ⟨haR, haI⟩ <;> rcases hb with ⟨hbJ, hbK⟩ | ⟨hbR, hbI⟩
    · left; constructor <;> simp [haJ, haK, hbJ, hbK]
    · right; constructor <;> simp [haJ, haK, hbR, hbI]
    · right; constructor <;> simp [haR, haI, hbJ, hbK]
    · left; constructor <;> simp [haR, haI, hbR, hbI]
  inv_mem' := by
    intro a ha
    have hinv : a⁻¹.val = (Quaternion.normSq a.val)⁻¹ • star a.val := by
      have h0 : Quaternion.normSq a.val ≠ 0 := fun h =>
        a.ne_zero (Quaternion.normSq_eq_zero.mp h)
      have hmul : a.val * ((Quaternion.normSq a.val)⁻¹ • star a.val) = 1 := by
        rw [mul_smul_comm, Quaternion.self_mul_star]
        ext <;> simp [h0]
      have hleft : a.val * a⁻¹.val = 1 := a.val_inv
      have := congrArg (fun x => a⁻¹.val * x) (hleft.trans hmul.symm)
      simpa [← mul_assoc, a.inv_val] using this
    rcases ha with ⟨hJ, hK⟩ | ⟨hR, hI⟩
    · left; simp [hinv, hJ, hK]
    · right; simp [hinv, hR, hI]

/-- The real Weil group `W_ℝ` with its inherited subgroup topology from `ℍˣ`. -/
abbrev RealWeil : Type := realWeilSubgroup

/-- `W_ℝ` is a closed subgroup of `ℍˣ`. -/
theorem isClosed_realWeilSubgroup : IsClosed (realWeilSubgroup : Set (Quaternion ℝ)ˣ) := by
  have hval : Continuous (fun q : (Quaternion ℝ)ˣ => q.val) := Units.continuous_val
  have h1 : IsClosed {q : (Quaternion ℝ)ˣ | q.val.imJ = 0 ∧ q.val.imK = 0} :=
    (isClosed_eq (Quaternion.continuous_imJ.comp hval) continuous_const).inter
      (isClosed_eq (Quaternion.continuous_imK.comp hval) continuous_const)
  have h2 : IsClosed {q : (Quaternion ℝ)ˣ | q.val.re = 0 ∧ q.val.imI = 0} :=
    (isClosed_eq (Quaternion.continuous_re.comp hval) continuous_const).inter
      (isClosed_eq (Quaternion.continuous_imI.comp hval) continuous_const)
  exact h1.union h2

/-- Canonical element `j ∈ W_ℝ`. -/
def weilJ : RealWeil := ⟨quatJUnit, Or.inr ⟨rfl, rfl⟩⟩

/-- Canonical inclusion `ℂˣ ↪ W_ℝ`. -/
def complexToRealWeil : ComplexWeil →* RealWeil where
  toFun z := ⟨⟨(z : ℂ), ((z⁻¹ : ℂˣ) : ℂ),
    by rw [← Quaternion.coeComplex_mul, Units.mul_inv, Quaternion.coeComplex_one],
    by rw [← Quaternion.coeComplex_mul, Units.inv_mul, Quaternion.coeComplex_one]⟩,
    Or.inl ⟨Quaternion.imJ_coeComplex _, Quaternion.imK_coeComplex _⟩⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    exact Quaternion.coeComplex_one
  map_mul' z w := by
    apply Subtype.ext; apply Units.ext
    exact Quaternion.coeComplex_mul (z : ℂ) (w : ℂ)

@[simp] lemma complexToRealWeil_val (z : ComplexWeil) :
    ((complexToRealWeil z).val : Quaternion ℝ) = ((z : ℂ) : Quaternion ℝ) := rfl

lemma weilJ_mul_self : weilJ * weilJ = complexToRealWeil (-1) := by
  apply Subtype.ext; apply Units.ext
  change quatJ * quatJ = (((-1 : ℂ) : Quaternion ℝ))
  rw [quatJ_mul_self, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Quaternion.coeComplex_coe]
  simp

lemma weilJ_mul_complexToRealWeil_mul_inv (z : ComplexWeil) :
    weilJ * complexToRealWeil z * weilJ⁻¹ = complexToRealWeil (star z) := by
  apply Subtype.ext; apply Units.ext
  exact quatJ_conj_coeComplex (z : ℂ)

lemma complexToRealWeil_mul_weilJ (z : ComplexWeil) :
    complexToRealWeil z * weilJ = weilJ * complexToRealWeil (star z) := by
  apply Subtype.ext; apply Units.ext
  exact coeComplex_mul_quatJ (z : ℂ)

lemma complexToRealWeil_injective : Function.Injective complexToRealWeil := by
  intro z w h
  have hq : ((z : ℂ) : Quaternion ℝ) = ((w : ℂ) : Quaternion ℝ) :=
    congrArg (fun x : RealWeil => (x.val : Quaternion ℝ)) h
  have hre : (z : ℂ).re = (w : ℂ).re := by
    simpa [Quaternion.re_coeComplex] using congrArg QuaternionAlgebra.re hq
  have him : (z : ℂ).im = (w : ℂ).im := by
    simpa [Quaternion.imI_coeComplex] using congrArg QuaternionAlgebra.imI hq
  exact Units.ext (Complex.ext hre him)

lemma continuous_complexToRealWeil : Continuous complexToRealWeil := by
  refine Continuous.subtype_mk ?_ _
  rw [Units.continuous_iff]
  have hc : Continuous (fun z : ℂ => (z : Quaternion ℝ)) := by
    let f : ℂ →ₗ[ℝ] Quaternion ℝ :=
      { toFun := fun z => (z : Quaternion ℝ)
        map_add' := fun z w => by ext <;> simp
        map_smul' := fun r z => by ext <;> simp }
    exact f.continuous_of_finiteDimensional
  refine ⟨hc.comp Units.continuous_val, ?_⟩
  have hinv : Continuous (fun z : ℂˣ => ((z⁻¹ : ℂˣ) : ℂ)) := by
    convert Units.continuous_val.inv₀ (fun z : ℂˣ => z.ne_zero) using 1
    ext z; exact Units.val_inv_eq_inv_val z
  exact hc.comp hinv

/-- Every element of `W_ℝ` is either `z` or `j z` for some `z ∈ ℂˣ`. -/
lemma realWeil_cases (w : RealWeil) :
    (∃ z : ComplexWeil, w = complexToRealWeil z) ∨
    (∃ z : ComplexWeil, w = weilJ * complexToRealWeil z) := by
  rcases w.property with ⟨hJ, hK⟩ | ⟨hR, hI⟩
  · left
    let zC : ℂ := ⟨w.val.val.re, w.val.val.imI⟩
    have hz0 : zC ≠ 0 := by
      intro h0
      have hre : w.val.val.re = 0 := congrArg Complex.re h0
      have him : w.val.val.imI = 0 := congrArg Complex.im h0
      apply w.val.ne_zero
      ext <;> simp [hre, him, hJ, hK]
    refine ⟨Units.mk0 zC hz0, ?_⟩
    apply Subtype.ext; apply Units.ext
    ext <;> simp [zC, hJ, hK]
  · right
    let zC : ℂ := ⟨w.val.val.imJ, -w.val.val.imK⟩
    have hz0 : zC ≠ 0 := by
      intro h0
      have hJ' : w.val.val.imJ = 0 := congrArg Complex.re h0
      have hK' : w.val.val.imK = 0 := neg_eq_zero.mp (congrArg Complex.im h0)
      apply w.val.ne_zero
      ext <;> simp [hR, hI, hJ', hK']
    refine ⟨Units.mk0 zC hz0, ?_⟩
    apply Subtype.ext; apply Units.ext
    change w.val.val = quatJ * (zC : Quaternion ℝ)
    rw [quatJ_mul_coeComplex]
    ext <;> simp [zC, hR, hI]

lemma weilJ_mul_not_complex (z : ComplexWeil) :
    ¬ ((weilJ * complexToRealWeil z).val.val.imJ = 0 ∧
       (weilJ * complexToRealWeil z).val.val.imK = 0) := by
  rintro ⟨hJ, hK⟩
  apply z.ne_zero
  change (quatJ * ((z : ℂ) : Quaternion ℝ)).imJ = 0 at hJ
  change (quatJ * ((z : ℂ) : Quaternion ℝ)).imK = 0 at hK
  rw [quatJ_mul_coeComplex] at hJ hK
  exact Complex.ext (by simpa using hJ) (by simpa using hK)

/-! ### Galois projection and the non-splitting exact sequence -/

/-- The Galois projection `π : W_ℝ →* ℤˣ` sending `ℂˣ` to `1` and `jℂˣ` to `-1`. -/
noncomputable def galoisProj : RealWeil →* ℤˣ where
  toFun w := if w.val.val.imJ = 0 ∧ w.val.val.imK = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have hc : ∀ z : ComplexWeil,
        (if (complexToRealWeil z).val.val.imJ = 0 ∧ (complexToRealWeil z).val.val.imK = 0
         then (1 : ℤˣ) else -1) = 1 := fun z =>
      ite_eq_left_iff.mpr fun h => absurd ⟨Quaternion.imJ_coeComplex _, Quaternion.imK_coeComplex _⟩ h
    have hj : ∀ z : ComplexWeil,
        (if (weilJ * complexToRealWeil z).val.val.imJ = 0 ∧ (weilJ * complexToRealWeil z).val.val.imK = 0
         then (1 : ℤˣ) else -1) = -1 := fun z =>
      ite_eq_right_iff.mpr fun h => absurd h (weilJ_mul_not_complex z)
    rcases realWeil_cases a with ⟨za, rfl⟩ | ⟨za, rfl⟩ <;>
    rcases realWeil_cases b with ⟨zb, rfl⟩ | ⟨zb, rfl⟩
    · rw [← map_mul, hc, hc, hc, mul_one]
    · have hmul : complexToRealWeil za * (weilJ * complexToRealWeil zb) =
          weilJ * complexToRealWeil (star za * zb) := by
        rw [← mul_assoc, complexToRealWeil_mul_weilJ, mul_assoc, ← map_mul]
      rw [hmul, hj, hc, hj, one_mul]
    · have hmul : weilJ * complexToRealWeil za * complexToRealWeil zb =
          weilJ * complexToRealWeil (za * zb) := by
        rw [mul_assoc, ← map_mul]
      rw [hmul, hj, hj, hc, mul_one]
    · have hmul : (weilJ * complexToRealWeil za) * (weilJ * complexToRealWeil zb) =
          complexToRealWeil (-1 * star za * zb) := by
        calc weilJ * complexToRealWeil za * (weilJ * complexToRealWeil zb)
            = weilJ * (complexToRealWeil za * weilJ) * complexToRealWeil zb := by group
          _ = weilJ * (weilJ * complexToRealWeil (star za)) * complexToRealWeil zb := by
              rw [complexToRealWeil_mul_weilJ]
          _ = (weilJ * weilJ) * complexToRealWeil (star za) * complexToRealWeil zb := by group
          _ = complexToRealWeil (-1) * complexToRealWeil (star za) * complexToRealWeil zb := by
              rw [weilJ_mul_self]
          _ = complexToRealWeil (-1 * star za * zb) := by
              rw [← map_mul, ← map_mul]
      rw [hmul, hc, hj, hj]; decide

@[simp] lemma galoisProj_complexToRealWeil (z : ComplexWeil) :
    galoisProj (complexToRealWeil z) = 1 :=
  ite_eq_left_iff.mpr fun h => absurd ⟨Quaternion.imJ_coeComplex _, Quaternion.imK_coeComplex _⟩ h

@[simp] lemma galoisProj_weilJ : galoisProj weilJ = -1 := by
  change (if quatJ.imJ = 0 ∧ quatJ.imK = 0 then (1 : ℤˣ) else -1) = -1
  simp [quatJ]

lemma galoisProj_weilJ_mul (z : ComplexWeil) :
    galoisProj (weilJ * complexToRealWeil z) = -1 := by
  simp [map_mul]

lemma galoisProj_surjective : Function.Surjective galoisProj := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨weilJ, galoisProj_weilJ⟩

lemma ker_galoisProj : galoisProj.ker = complexToRealWeil.range := by
  ext w
  constructor
  · intro hw
    rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨z, rfl⟩
    · rw [MonoidHom.mem_ker, galoisProj_weilJ_mul] at hw
      exact absurd hw (by decide)
  · rintro ⟨z, rfl⟩
    exact galoisProj_complexToRealWeil z

lemma continuous_galoisProj : Continuous galoisProj := by
  have hc1 : IsClosed {w : RealWeil | w.val.val.imJ = 0 ∧ w.val.val.imK = 0} :=
    (isClosed_eq (Quaternion.continuous_imJ.comp (Units.continuous_val.comp continuous_subtype_val)) continuous_const).inter
      (isClosed_eq (Quaternion.continuous_imK.comp (Units.continuous_val.comp continuous_subtype_val)) continuous_const)
  have hc2 : IsClosed {w : RealWeil | w.val.val.re = 0 ∧ w.val.val.imI = 0} :=
    (isClosed_eq (Quaternion.continuous_re.comp (Units.continuous_val.comp continuous_subtype_val)) continuous_const).inter
      (isClosed_eq (Quaternion.continuous_imI.comp (Units.continuous_val.comp continuous_subtype_val)) continuous_const)
  have hdisj : Disjoint {w : RealWeil | w.val.val.imJ = 0 ∧ w.val.val.imK = 0}
      {w : RealWeil | w.val.val.re = 0 ∧ w.val.val.imI = 0} := by
    rw [Set.disjoint_left]
    intro w ⟨hJ, hK⟩ ⟨hR, hI⟩
    exact w.val.ne_zero (by ext <;> simp [hJ, hK, hR, hI])
  have ho1 : IsOpen {w : RealWeil | w.val.val.imJ = 0 ∧ w.val.val.imK = 0} := by
    rw [← isClosed_compl_iff]
    have : {w : RealWeil | w.val.val.imJ = 0 ∧ w.val.val.imK = 0}ᶜ =
        {w : RealWeil | w.val.val.re = 0 ∧ w.val.val.imI = 0} := by
      ext w; exact ⟨fun h => w.property.resolve_left h, fun h1 h2 => Set.disjoint_left.mp hdisj h2 h1⟩
    rw [this]; exact hc2
  have ho2 : IsOpen {w : RealWeil | w.val.val.re = 0 ∧ w.val.val.imI = 0} := by
    rw [← isClosed_compl_iff]
    have : {w : RealWeil | w.val.val.re = 0 ∧ w.val.val.imI = 0}ᶜ =
        {w : RealWeil | w.val.val.imJ = 0 ∧ w.val.val.imK = 0} := by
      ext w; exact ⟨fun h => w.property.resolve_right h, fun h1 h2 => Set.disjoint_left.mp hdisj h1 h2⟩
    rw [this]; exact hc1
  rw [continuous_def]
  intro U _
  by_cases h1 : (1 : ℤˣ) ∈ U <;> by_cases h2 : (-1 : ℤˣ) ∈ U
  · have : galoisProj ⁻¹' U = Set.univ := by
      ext w; simp [galoisProj]; split_ifs <;> simp [h1, h2]
    rw [this]; exact isOpen_univ
  · have : galoisProj ⁻¹' U = {w : RealWeil | w.val.val.imJ = 0 ∧ w.val.val.imK = 0} := by
      ext w; simp [galoisProj]; split_ifs with hw <;> simp [hw, h1, h2]
    rw [this]; exact ho1
  · have : galoisProj ⁻¹' U = {w : RealWeil | w.val.val.re = 0 ∧ w.val.val.imI = 0} := by
      ext w
      change (if w.val.val.imJ = 0 ∧ w.val.val.imK = 0 then (1 : ℤˣ) else -1) ∈ U ↔
        w.val.val.re = 0 ∧ w.val.val.imI = 0
      split_ifs with hw
      · simp only [h1, false_iff, not_and]
        intro hR hI; exact w.val.ne_zero (by ext <;> simp [hR, hI, hw.1, hw.2])
      · simp only [h2, true_iff]
        exact w.property.resolve_left hw
    rw [this]; exact ho2
  · have : galoisProj ⁻¹' U = ∅ := by
      ext w; simp [galoisProj]; split_ifs <;> simp [h1, h2]
    rw [this]; exact isOpen_empty

/-- The extension `1 → W_ℂ → W_ℝ → {±1} → 1` does not split (Tate 1979, §1.4). -/
theorem not_split_realWeil : ¬ ∃ s : ℤˣ →* RealWeil, galoisProj.comp s = MonoidHom.id ℤˣ := by
  rintro ⟨s, hs⟩
  have hpi : galoisProj (s (-1)) = -1 := by
    have := congrArg (fun φ : ℤˣ →* ℤˣ => φ (-1)) hs
    simpa using this
  have hsq : s (-1) * s (-1) = 1 := by
    rw [← map_mul, show (-1 : ℤˣ) * (-1) = 1 by decide, map_one]
  rcases realWeil_cases (s (-1)) with ⟨z, hz⟩ | ⟨z, hz⟩
  · rw [hz, galoisProj_complexToRealWeil] at hpi
    exact absurd hpi (by decide)
  · rw [hz] at hsq
    have hq : ((weilJ * complexToRealWeil z) * (weilJ * complexToRealWeil z)) =
        complexToRealWeil (-(star z * z)) := by
      calc weilJ * complexToRealWeil z * (weilJ * complexToRealWeil z)
          = weilJ * (complexToRealWeil z * weilJ) * complexToRealWeil z := by group
        _ = weilJ * (weilJ * complexToRealWeil (star z)) * complexToRealWeil z := by
            rw [complexToRealWeil_mul_weilJ]
        _ = (weilJ * weilJ) * complexToRealWeil (star z) * complexToRealWeil z := by group
        _ = complexToRealWeil (-1) * complexToRealWeil (star z) * complexToRealWeil z := by
            rw [weilJ_mul_self]
        _ = complexToRealWeil (-1 * star z * z) := by rw [← map_mul, ← map_mul]
        _ = complexToRealWeil (-(star z * z)) := by congr 1; simp
    rw [hq] at hsq
    have hc : (-(star z * z) : ComplexWeil) = 1 := complexToRealWeil_injective (by simpa using hsq)
    have h1 : -(conj (z : ℂ) * (z : ℂ)) = 1 := by
      have hv := congrArg Units.val hc
      simp only [Units.val_neg, Units.val_mul, Units.val_one] at hv
      simpa using hv
    have hre : (-(conj (z : ℂ) * (z : ℂ))).re = 1 := congrArg Complex.re h1
    rw [Complex.neg_re, Complex.conj_mul'] at hre
    have hre' : -(‖(z : ℂ)‖ ^ 2) = 1 := by
      have hcast : ((‖(z : ℂ)‖ : ℂ) ^ 2).re = ‖(z : ℂ)‖ ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      linarith [hre, hcast]
    linarith [sq_nonneg ‖(z : ℂ)‖]

/-! ### Local reciprocity maps, commutator subgroup, and Weil norms -/

/-- The complex local reciprocity map `rec_ℂ = id : W_ℂ →* ℂˣ`. -/
def recC : ComplexWeil →* ℂˣ := MonoidHom.id _

private lemma quat_normSq_coeComplex (z : ℂ) :
    Quaternion.normSq (z : Quaternion ℝ) = Complex.normSq z := by
  simp [Quaternion.normSq_def', Complex.normSq_apply, sq]

/-- The real local reciprocity map `rec_ℝ(q) = π(q) · Nrd(q) : W_ℝ →* ℝˣ`. -/
noncomputable def recR : RealWeil →* ℝˣ where
  toFun w := Units.mk0 ((galoisProj w : ℝ) * Quaternion.normSq w.val.val)
    (mul_ne_zero (by exact_mod_cast (galoisProj w).ne_zero)
      (fun h => w.val.ne_zero (Quaternion.normSq_eq_zero.mp h)))
  map_one' := by
    apply Units.ext
    simp [map_one Quaternion.normSq]
  map_mul' a b := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, map_mul]
    rw [Int.cast_mul,
      show Quaternion.normSq (a * b).val.val =
        Quaternion.normSq a.val.val * Quaternion.normSq b.val.val from
      Quaternion.normSq.map_mul a.val.val b.val.val]
    ring

@[simp] lemma recR_coe (w : RealWeil) :
    (recR w : ℝ) = (galoisProj w : ℝ) * Quaternion.normSq w.val.val := rfl

@[simp] lemma recR_complexToRealWeil (z : ComplexWeil) :
    (recR (complexToRealWeil z) : ℝ) = Complex.normSq (z : ℂ) := by
  rw [recR_coe, galoisProj_complexToRealWeil, complexToRealWeil_val, quat_normSq_coeComplex]
  simp

@[simp] lemma recR_weilJ : recR weilJ = -1 := by
  apply Units.ext
  rw [recR_coe, galoisProj_weilJ]
  change ((-1 : ℤ) : ℝ) * Quaternion.normSq quatJ = -1
  rw [quatJ_normSq]; norm_num

lemma recR_weilJ_mul (z : ComplexWeil) :
    (recR (weilJ * complexToRealWeil z) : ℝ) = -Complex.normSq (z : ℂ) := by
  rw [map_mul, Units.val_mul, recR_weilJ, recR_complexToRealWeil]
  simp

/-- The complex Weil norm `‖z‖_{W_ℂ} = |z|_ℂ = |z|²`. -/
def weilNormC (z : ComplexWeil) : ℝ := Complex.normSq (z : ℂ)

/-- The real Weil norm `‖w‖_{W_ℝ} = |rec_ℝ(w)|_ℝ = Nrd(w)`. -/
noncomputable def weilNormR (w : RealWeil) : ℝ := |(recR w : ℝ)|

lemma weilNormR_eq_normSq (w : RealWeil) : weilNormR w = Quaternion.normSq w.val.val := by
  rw [weilNormR, recR_coe, abs_mul, abs_of_nonneg (Quaternion.normSq_nonneg (a := w.val.val))]
  rcases Int.units_eq_one_or (galoisProj w) with h | h <;> simp [h]

@[simp] lemma weilNormR_complexToRealWeil (z : ComplexWeil) :
    weilNormR (complexToRealWeil z) = weilNormC z := by
  rw [weilNormR, recR_complexToRealWeil, weilNormC, abs_of_pos (Complex.normSq_pos.mpr z.ne_zero)]

@[simp] lemma weilNormR_weilJ : weilNormR weilJ = 1 := by
  simp [weilNormR]

lemma continuous_recR : Continuous recR := by
  have hval : Continuous (fun w : RealWeil => (recR w : ℝ)) := by
    change Continuous fun w : RealWeil => (galoisProj w : ℝ) * Quaternion.normSq w.val.val
    refine continuous_mul.comp (Continuous.prodMk ?_
      (Quaternion.continuous_normSq.comp (Units.continuous_val.comp continuous_subtype_val)))
    exact (continuous_of_discreteTopology (f := fun u : ℤˣ => ((u : ℤ) : ℝ))).comp continuous_galoisProj
  rw [Units.continuous_iff]
  refine ⟨hval, ?_⟩
  change Continuous fun w : RealWeil => (recR w : ℝ)⁻¹
  exact hval.inv₀ fun w => (recR w).ne_zero

lemma recR_surjective : Function.Surjective recR := by
  intro r
  rcases lt_or_gt_of_ne r.ne_zero with hr | hr
  · refine ⟨weilJ * complexToRealWeil (Units.mk0 (Real.sqrt (-r) : ℂ)
      (by exact_mod_cast (Real.sqrt_pos.mpr (neg_pos.mpr hr)).ne')), ?_⟩
    apply Units.ext
    rw [recR_weilJ_mul]
    simp [Complex.normSq_ofReal, Real.mul_self_sqrt (neg_pos.mpr hr).le]
  · refine ⟨complexToRealWeil (Units.mk0 (Real.sqrt r : ℂ)
      (by exact_mod_cast (Real.sqrt_pos.mpr hr).ne')), ?_⟩
    apply Units.ext
    rw [recR_complexToRealWeil]
    simp [Complex.normSq_ofReal, Real.mul_self_sqrt hr.le]

lemma isOpenMap_recR : IsOpenMap recR := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro r ⟨w, hw, rfl⟩
  let posScale : {s : ℝ // 0 < s} → RealWeil := fun s =>
    complexToRealWeil (Units.mk0 (Real.sqrt s.1 : ℂ)
      (by exact_mod_cast (Real.sqrt_pos.mpr s.2).ne'))
  have hcont_posScale : Continuous posScale := by
    refine continuous_complexToRealWeil.comp ?_
    rw [Units.continuous_iff]
    have hc : Continuous fun s : {s : ℝ // 0 < s} => ((Real.sqrt s.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_subtype_val)
    refine ⟨hc, ?_⟩
    change Continuous fun s : {s : ℝ // 0 < s} => ((Real.sqrt s.1 : ℝ) : ℂ)⁻¹
    exact hc.inv₀ fun s => by exact_mod_cast (Real.sqrt_pos.mpr s.2).ne'
  let f : {s : ℝ // 0 < s} → RealWeil := fun s => w * posScale s
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.continuous_iff]
    have hps_u : Continuous fun s : {s : ℝ // 0 < s} => (posScale s).val :=
      continuous_subtype_val.comp hcont_posScale
    have ⟨hpos_val, hpos_inv⟩ := Units.continuous_iff.mp hps_u
    exact ⟨continuous_mul.comp (continuous_const.prodMk hpos_val), by
      have h1 : Continuous fun s : {s : ℝ // 0 < s} =>
          (((posScale s).val⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
          ((w.val⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) :=
        continuous_mul.comp (hpos_inv.prodMk continuous_const)
      convert h1 using 1⟩
  have hf1 : f ⟨1, one_pos⟩ = w := by simp [f, posScale, complexToRealWeil.map_one]
  have hmem : f ⁻¹' U ∈ 𝓝 (⟨1, one_pos⟩ : {s : ℝ // 0 < s}) :=
    hf_cont.continuousAt.preimage_mem_nhds (by simpa [hf1] using hU.mem_nhds hw)
  rw [nhds_induced, Filter.mem_comap] at hmem
  obtain ⟨V, hV, hVU⟩ := hmem
  have hdiv_cont : ContinuousAt (fun t : ℝˣ => (t : ℝ) / (recR w : ℝ)) (recR w) :=
    (Units.continuous_val.div_const (recR w : ℝ)).continuousAt
  have hdiv1 : (recR w : ℝ) / (recR w : ℝ) = 1 := div_self (recR w).ne_zero
  filter_upwards [hdiv_cont.preimage_mem_nhds (by rwa [hdiv1]),
    (isOpen_lt continuous_const (Units.continuous_val.div_const (recR w : ℝ))).mem_nhds
      (by show (0 : ℝ) < (recR w : ℝ) / (recR w : ℝ); rw [hdiv1]; exact one_pos)] with t ht hpos
  refine ⟨f ⟨(t : ℝ) / (recR w : ℝ), hpos⟩, hVU ht, ?_⟩
  apply Units.ext
  have hsq : Complex.normSq ((Real.sqrt ((t : ℝ) / (recR w : ℝ)) : ℝ) : ℂ) = (t : ℝ) / (recR w : ℝ) := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt hpos.le]
  calc (recR (f ⟨(t : ℝ) / (recR w : ℝ), hpos⟩) : ℝ)
      = (recR w : ℝ) * Complex.normSq ((Real.sqrt ((t : ℝ) / (recR w : ℝ)) : ℝ) : ℂ) := by
        dsimp only [f, posScale]
        rw [map_mul, Units.val_mul, recR_complexToRealWeil]
        rfl
    _ = (recR w : ℝ) * ((t : ℝ) / (recR w : ℝ)) := by rw [hsq]
    _ = (t : ℝ) := mul_div_cancel₀ _ (recR w).ne_zero

/-- `ker rec_ℝ = [W_ℝ, W_ℝ]` (Tate 1979, §1.4). -/
theorem ker_recR_eq_commutator : recR.ker = commutator RealWeil := by
  apply le_antisymm
  · intro w hw
    rw [MonoidHom.mem_ker] at hw
    rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hnorm : ‖(z : ℂ)‖ = 1 := by
        have h1 : Complex.normSq (z : ℂ) = 1 := by
          have := congrArg Units.val hw
          rwa [recR_complexToRealWeil, Units.val_one] at this
        rw [Complex.normSq_eq_norm_sq] at h1
        nlinarith [norm_nonneg (z : ℂ)]
      let u : ComplexWeil := Units.mk0 (Complex.exp (Complex.I * ((Complex.arg (z : ℂ) / 2 : ℝ) : ℂ)))
        (Complex.exp_ne_zero _)
      have hcomm : ⁅complexToRealWeil u, weilJ⁆ = complexToRealWeil z := by
        change complexToRealWeil u * weilJ * (complexToRealWeil u)⁻¹ * weilJ⁻¹ = complexToRealWeil z
        rw [show complexToRealWeil u * weilJ * (complexToRealWeil u)⁻¹ * weilJ⁻¹ =
            complexToRealWeil u * (weilJ * complexToRealWeil u⁻¹ * weilJ⁻¹) by
          rw [map_inv]; group,
          weilJ_mul_complexToRealWeil_mul_inv, ← map_mul]
        congr 1
        apply Units.ext
        simp only [u, Units.val_mul, Units.val_mk0]
        change Complex.exp (Complex.I * ((Complex.arg (z : ℂ) / 2 : ℝ) : ℂ)) *
          conj (Complex.exp (Complex.I * ((Complex.arg (z : ℂ) / 2 : ℝ) : ℂ)))⁻¹ = (z : ℂ)
        rw [show conj (Complex.exp (Complex.I * ((Complex.arg (z : ℂ) / 2 : ℝ) : ℂ)))⁻¹ =
            Complex.exp (Complex.I * ((Complex.arg (z : ℂ) / 2 : ℝ) : ℂ)) by
          rw [map_inv₀, ← Complex.exp_conj, ← Complex.exp_neg]
          congr 1; simp [Complex.conj_ofReal, map_ofNat]]
        rw [← Complex.exp_add, show Complex.I * ((Complex.arg (z : ℂ) / 2 : ℝ) : ℂ) +
            Complex.I * ((Complex.arg (z : ℂ) / 2 : ℝ) : ℂ) = (Complex.arg (z : ℂ) : ℂ) * Complex.I by
          push_cast; ring]
        simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [← hcomm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · have h1 : -Complex.normSq (z : ℂ) = 1 := by
        have := congrArg Units.val hw
        rwa [recR_weilJ_mul, Units.val_one] at this
      linarith [Complex.normSq_pos.mpr z.ne_zero]
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp [mul_assoc]

theorem ker_recR_eq_circle :
    (recR.ker : Set RealWeil) = {w | ∃ z : ComplexWeil, w = complexToRealWeil z ∧ ‖(z : ℂ)‖ = 1} := by
  ext w
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
  constructor
  · intro hw
    rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · refine ⟨z, rfl, ?_⟩
      have h1 : Complex.normSq (z : ℂ) = 1 := by
        have := congrArg Units.val hw; rwa [recR_complexToRealWeil, Units.val_one] at this
      rw [Complex.normSq_eq_norm_sq] at h1
      nlinarith [norm_nonneg (z : ℂ)]
    · have h1 : -Complex.normSq (z : ℂ) = 1 := by
        have := congrArg Units.val hw; rwa [recR_weilJ_mul, Units.val_one] at this
      linarith [Complex.normSq_pos.mpr z.ne_zero]
  · rintro ⟨z, rfl, hnorm⟩
    apply Units.ext
    rw [recR_complexToRealWeil, Complex.normSq_eq_norm_sq, hnorm]; norm_num

theorem isClosed_commutator_realWeil : IsClosed (commutator RealWeil : Set RealWeil) := by
  rw [← ker_recR_eq_commutator]
  exact isClosed_singleton.preimage continuous_recR

instance : TopologicalSpace (Abelianization RealWeil) :=
  inferInstanceAs (TopologicalSpace (RealWeil ⧸ commutator RealWeil))

/-- Topological group isomorphism `W_ℝ^{ab} ≃ₜ* ℝˣ` (Tate 1979, §1.4). -/
noncomputable def realWeilAbEquiv : Abelianization RealWeil ≃ₜ* ℝˣ :=
  let e : Abelianization RealWeil ≃* ℝˣ :=
    MulEquiv.ofBijective (Abelianization.lift recR) (by
      constructor
      · intro x y hxy
        induction x using QuotientGroup.induction_on with
        | H a =>
        induction y using QuotientGroup.induction_on with
        | H b =>
          change recR a = recR b at hxy
          have hmem : a⁻¹ * b ∈ commutator RealWeil := by
            rw [← ker_recR_eq_commutator, MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
          exact QuotientGroup.eq.mpr hmem
      · intro r
        obtain ⟨w, rfl⟩ := recR_surjective r
        exact ⟨Abelianization.of w, rfl⟩)
  { toMulEquiv := e
    continuous_toFun := continuous_quot_lift _ continuous_recR
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      have hpre : e.symm ⁻¹' U = e '' U := by
        ext r
        exact ⟨fun h => ⟨e.symm r, h, e.apply_symm_apply r⟩,
          fun ⟨x, hx, hxr⟩ => by
            show e.symm r ∈ U
            rwa [← hxr, e.symm_apply_apply]⟩
      change IsOpen (e.symm ⁻¹' U)
      rw [hpre]
      have hq : IsOpen (Abelianization.of ⁻¹' U) := hU.preimage continuous_quot_mk
      have himg : e '' U = recR '' (Abelianization.of ⁻¹' U) := by
        ext r
        constructor
        · rintro ⟨x, hx, rfl⟩
          induction x using QuotientGroup.induction_on with
          | H w => exact ⟨w, hx, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨Abelianization.of w, hw, rfl⟩
      rw [himg]
      exact isOpenMap_recR _ hq }

lemma isQuotientMap_recR : Topology.IsQuotientMap recR :=
  isOpenMap_recR.isQuotientMap continuous_recR recR_surjective

/-- Every continuous 1-dimensional complex character of `W_ℝ` factors uniquely through `rec_ℝ`
(Tate 1979, §1.4; Knapp 1994, §2). -/
theorem existsUnique_factor_recR (χ : RealWeil →* ℂˣ) (hχ : Continuous χ) :
    ∃! η : ℝˣ →* ℂˣ, Continuous η ∧ χ = η.comp recR := by
  have hker : recR.ker ≤ χ.ker := by
    rw [ker_recR_eq_commutator, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp [mul_assoc]
  let ηFun : ℝˣ → ℂˣ := fun r => χ (Classical.choose (recR_surjective r))
  have hη_spec : ∀ w : RealWeil, ηFun (recR w) = χ w := by
    intro w
    change χ (Classical.choose (recR_surjective (recR w))) = χ w
    have hspec : recR (Classical.choose (recR_surjective (recR w))) = recR w :=
      Classical.choose_spec (recR_surjective (recR w))
    have hmem : (Classical.choose (recR_surjective (recR w)))⁻¹ * w ∈ recR.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hspec, inv_mul_cancel]
    have hmem' := hker hmem
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hmem'
    exact hmem'
  let η : ℝˣ →* ℂˣ :=
    { toFun := ηFun
      map_one' := by simpa [map_one] using hη_spec 1
      map_mul' := fun r s => by
        obtain ⟨a, rfl⟩ := recR_surjective r
        obtain ⟨b, rfl⟩ := recR_surjective s
        rw [← map_mul, hη_spec, map_mul, hη_spec, hη_spec] }
  have hη_cont : Continuous η := by
    rw [isQuotientMap_recR.continuous_iff]
    change Continuous (fun w => ηFun (recR w))
    simpa [hη_spec] using hχ
  have hfac : χ = η.comp recR := MonoidHom.ext fun w => (hη_spec w).symm
  refine ⟨η, ⟨hη_cont, hfac⟩, ?_⟩
  rintro η' ⟨_, hfac'⟩
  apply MonoidHom.ext; intro r
  obtain ⟨w, rfl⟩ := recR_surjective r
  exact congrArg (fun φ : RealWeil →* ℂˣ => φ w) (hfac'.symm.trans hfac)

end TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil
