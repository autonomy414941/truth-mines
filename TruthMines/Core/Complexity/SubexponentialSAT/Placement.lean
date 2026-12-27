module

public import TruthMines.Core.Complexity.SubexponentialSAT.ReplacementForms
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

/-! Place the incidences of the original finite factor graph in copies of
the spectral replacement array. The only data required here are the
actual variable and factor label schedules and a certified injection of
incidences into labeled positions. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial
open Finset Polynomial

section Integral

variable {α : Type} [LinearOrder α]

def integerMode (a x : α × α) : ℤ :=
  if x = a then 1 else if x = a.swap then
    if a.1 ≤ a.2 then 1 else -1 else 0

lemma integerMode_cast (a x : α × α) : (integerMode a x : ℚ) = mode a x := by
  simp [integerMode, mode, modeSign]

/-- Integer coefficient of a product-mode measurement. -/
def arrayIntegerMode {Q : ℕ} (a x : ArrayLabel (Fin Q) α) : ℤ :=
  ∏ t, integerMode (a t) (x t)

lemma arrayIntegerMode_cast {Q : ℕ} (a x : ArrayLabel (Fin Q) α) :
    (arrayIntegerMode a x : ℚ) = arrayMode a x := by
  simp [arrayIntegerMode, arrayMode, integerMode_cast]

lemma arrayIntegerMode_abs_le {Q : ℕ} (a x : ArrayLabel (Fin Q) α) :
    |arrayIntegerMode a x| ≤ 1 := by
  have h := arrayMode_abs_le a x
  rw [← arrayIntegerMode_cast] at h
  exact_mod_cast h

end Integral

section Layout

variable {V E I α : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype α] [LinearOrder α]
variable {Q B : ℕ}

/-- A label-consistent injection of incidences into copies of the full
paired-label array. The vertices of the factor graph are the actual
variables and factors, not independent copies of the variables. -/
structure IncidenceLayout
    (var : I → V) (factor : I → E) (Q B : ℕ) (α : Type) where
  varSchedule : V → Fin Q → α
  factorSchedule : E → Fin Q → α
  copy : I → Fin B
  injective_position : Function.Injective
    (fun i => (copy i, fun t => (varSchedule (var i) t, factorSchedule (factor i) t)))

def IncidenceLayout.label {var : I → V} {factor : I → E}
    (L : IncidenceLayout var factor Q B α) (i : I) : ArrayLabel (Fin Q) α :=
  fun t => (L.varSchedule (var i) t, L.factorSchedule (factor i) t)

omit [Fintype V] [Fintype E] [Fintype α] in
/-- An actual placement can always be built if no label fiber exceeds the
number of available copies. -/
theorem exists_incidenceLayout (var : I → V) (factor : I → E)
    (vSchedule : V → Fin Q → α) (eSchedule : E → Fin Q → α)
    (h : ∀ a : ArrayLabel (Fin Q) α,
      Fintype.card {i : I // (fun t => (vSchedule (var i) t, eSchedule (factor i) t)) = a} ≤ B) :
    ∃ L : IncidenceLayout var factor Q B α,
      L.varSchedule = vSchedule ∧ L.factorSchedule = eSchedule := by
  classical
  let label : I → ArrayLabel (Fin Q) α := fun i t =>
    (vSchedule (var i) t, eSchedule (factor i) t)
  let emb (a : ArrayLabel (Fin Q) α) : {i : I // label i = a} ↪ Fin B :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (h a))
  let copy (i : I) : Fin B := emb (label i) ⟨i, rfl⟩
  refine ⟨⟨vSchedule, eSchedule, copy, ?_⟩, rfl, rfl⟩
  have hinj : Function.Injective (fun p : Σ a : ArrayLabel (Fin Q) α, {i : I // label i = a} =>
      (emb p.1 p.2, p.1)) := by
    rintro ⟨a, u⟩ ⟨b, v⟩ hh
    have hl : a = b := congrArg Prod.snd hh
    subst b
    have he : u = v := (emb a).injective (congrArg Prod.fst hh)
    subst v
    rfl
  intro i j hij
  have he := hinj (a₁ := ⟨label i, ⟨i, rfl⟩⟩) (a₂ := ⟨label j, ⟨j, rfl⟩⟩) hij
  exact congrArg (fun p : Σ a : ArrayLabel (Fin Q) α, {i : I // label i = a} => p.2.1) he

variable {var : I → V} {factor : I → E}
variable (L : IncidenceLayout var factor Q B α)

/-- Values of the variables placed in each copy of the paired-label array.
Unused positions carry zero. -/
noncomputable def placedValue (x : V → ℚ) (b : Fin B) (a : ArrayLabel (Fin Q) α) : ℚ :=
  ∑ i ∈ univ.filter (fun i => L.copy i = b ∧ L.label i = a), x (var i)

omit [Fintype V] [Fintype E] [Fintype α] in
theorem placedValue_at_incidence (x : V → ℚ) (i : I) :
    placedValue L x (L.copy i) (L.label i) = x (var i) := by
  classical
  unfold placedValue
  have he : (univ.filter fun j => L.copy j = L.copy i ∧ L.label j = L.label i) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      exact L.injective_position (Prod.ext h.1 h.2)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  simp [he]

omit [Fintype V] [Fintype E] [Fintype α] in
theorem placedValue_eq_zero_or (x : V → ℚ) (b : Fin B) (a : ArrayLabel (Fin Q) α) :
    placedValue L x b a = 0 ∨ ∃ i : I, placedValue L x b a = x (var i) := by
  classical
  by_cases hi : ∃ i : I, L.copy i = b ∧ L.label i = a
  · obtain ⟨i, hb, ha⟩ := hi
    exact Or.inr ⟨i, by rw [← hb, ← ha, placedValue_at_incidence]⟩
  · apply Or.inl
    unfold placedValue
    apply Finset.sum_eq_zero
    intro i hh
    exact (hi ⟨i, (mem_filter.mp hh).2⟩).elim

/-- The actual polynomial-valued linear form attached to an incidence. -/
noncomputable def placedForm (R : ℕ) (x : V → ℚ) (i : I) : Polynomial ℚ :=
  ∑ a : ArrayLabel (Fin Q) α,
    deformationCoeff R (L.label i) a * C (placedValue L x (L.copy i) a)

omit [Fintype V] [Fintype E] in
theorem placedForm_eval_zero (R : ℕ) (x : V → ℚ) (i : I) :
    (placedForm L R x i).eval 0 = x (var i) := by
  classical
  simp only [placedForm, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    deformationCoeff_eval_zero]
  rw [Finset.sum_eq_single (L.label i)]
  · simp [placedValue_at_incidence]
  · intro a ha hne
    simp [Ne.symm hne]
  · simp

omit [Fintype V] [Fintype E] in
theorem placedForm_natDegree (R : ℕ) (x : V → ℚ) (i : I) :
    (placedForm L R x i).natDegree ≤ 2 * R := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  exact Polynomial.natDegree_mul_le.trans (by
    rw [Polynomial.natDegree_C, add_zero]
    exact deformationCoeff_natDegree R _ _)

/-- Encoding a Boolean assignment as rational data. -/
def bitValue (b : Bool) : ℚ := if b then 1 else 0

/-- Integer data at an array position; equal to the rational data for a
Boolean assignment, without rounding or an arbitrary real oracle. -/
noncomputable def placedBit (x : V → Bool) (b : Fin B) (a : ArrayLabel (Fin Q) α) : ℤ :=
  ∑ i ∈ univ.filter (fun i => L.copy i = b ∧ L.label i = a), if x (var i) then 1 else 0

omit [Fintype V] [Fintype E] [Fintype α] in
lemma placedBit_cast (x : V → Bool) (b : Fin B) (a : ArrayLabel (Fin Q) α) :
    (placedBit L x b a : ℚ) = placedValue L (fun v => bitValue (x v)) b a := by
  simp [placedBit, placedValue, bitValue]

omit [Fintype V] [Fintype E] [Fintype α] in
lemma placedBit_abs_le (x : V → Bool) (b : Fin B) (a : ArrayLabel (Fin Q) α) :
    |placedBit L x b a| ≤ 1 := by
  have h := placedValue_eq_zero_or L (fun v => bitValue (x v)) b a
  rw [← placedBit_cast] at h
  rcases h with h | ⟨i, h⟩
  · exact_mod_cast (show |(placedBit L x b a : ℚ)| ≤ 1 by simp [h])
  · have hh : |bitValue (x (var i))| ≤ 1 := by cases x (var i) <;> norm_num [bitValue]
    rw [← h] at hh
    exact_mod_cast hh

/-- Each exceptional measurement is restricted to one actual variable
group at the specified node. -/
noncomputable def groupMeasurement (t : Fin Q) (x : V → Bool) (b : Fin B)
    (a : ArrayLabel (Fin Q) α) (g : α) : ℤ :=
  ∑ w ∈ univ.filter (fun w : ArrayLabel (Fin Q) α => (w t).1 = g),
    arrayIntegerMode a w * placedBit L x b w

omit [Fintype V] [Fintype E] in
theorem groupMeasurement_abs_le (t : Fin Q) (x : V → Bool) (b : Fin B)
    (a : ArrayLabel (Fin Q) α) (g : α) :
    |groupMeasurement L t x b a g| ≤ Fintype.card (ArrayLabel (Fin Q) α) := by
  classical
  unfold groupMeasurement
  calc
    _ ≤ ∑ w ∈ univ.filter (fun w : ArrayLabel (Fin Q) α => (w t).1 = g),
        |arrayIntegerMode a w * placedBit L x b w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ univ.filter (fun w : ArrayLabel (Fin Q) α => (w t).1 = g), (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro w hw
      rw [abs_mul]
      simpa using mul_le_mul (arrayIntegerMode_abs_le a w) (placedBit_abs_le L x b w)
        (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 1)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_le _ _

omit [Fintype V] [Fintype E] in
/-- A group measurement depends only on the variables in that group;
in particular it does not secretly retain the full assignment. -/
theorem groupMeasurement_congr (t : Fin Q) (x y : V → Bool) (b : Fin B)
    (a : ArrayLabel (Fin Q) α) (g : α)
    (heq : ∀ v, L.varSchedule v t = g → x v = y v) :
    groupMeasurement L t x b a g = groupMeasurement L t y b a g := by
  classical
  apply Finset.sum_congr rfl
  intro w hw
  rw [show placedBit L x b w = placedBit L y b w from ?_]
  unfold placedBit
  apply Finset.sum_congr rfl
  intro i hi
  have hl := (mem_filter.mp hi).2.2
  have hv : L.varSchedule (var i) t = g := by
    change (L.label i t).1 = g
    rw [hl]
    exact (mem_filter.mp hw).2
  rw [heq _ hv]

/-- The local part of a placed form, evaluated at an interpolation node.
Only array positions whose variable-group label matches the factor-group
label are used. -/
noncomputable def localForm (R : ℕ) (t : Fin Q) (x : V → Bool) (i : I) : ℚ :=
  ∑ w ∈ univ.filter (fun w : ArrayLabel (Fin Q) α =>
    (w t).1 = L.factorSchedule (factor i) t),
    replacementKernel (bandPolynomial α Q R) (L.label i) w *
      (mismatchPolynomial (L.label i) w).eval ((t.val : ℚ) + 1) *
      (placedBit L x (L.copy i) w : ℚ)

omit [Fintype V] [Fintype E] in
/-- The local part of a row depends only on the variables assigned to its
own factor's group at that node. -/
theorem localForm_congr (R : ℕ) (t : Fin Q) (x y : V → Bool) (i : I)
    (heq : ∀ v, L.varSchedule v t = L.factorSchedule (factor i) t → x v = y v) :
    localForm L R t x i = localForm L R t y i := by
  classical
  apply Finset.sum_congr rfl
  intro w hw
  have hbit : placedBit L x (L.copy i) w = placedBit L y (L.copy i) w := by
    unfold placedBit
    apply Finset.sum_congr rfl
    intro j hj
    have hl := (mem_filter.mp hj).2.2
    have hv : L.varSchedule (var j) t = L.factorSchedule (factor i) t := by
      change (L.label j t).1 = _
      rw [hl]
      exact (mem_filter.mp hw).2
    rw [heq _ hv]
  rw [hbit]

omit [Fintype V] [Fintype E] in
/-- At every node, a placed incidence form depends on its own factor
group's variables and on the separately group-local integer measurements. -/
theorem placedForm_eval_node (R : ℕ) (t : Fin Q) (x : V → Bool) (i : I) :
    (placedForm L R (fun v => bitValue (x v)) i).eval ((t.val : ℚ) + 1) =
      localForm L R t x i +
        ∑ a ∈ exceptionalModes α Q R, exceptionalCoeff R (L.label i) a *
          ∑ g : α, (groupMeasurement L t x (L.copy i) a g : ℚ) := by
  classical
  unfold placedForm deformationCoeff localForm
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, ← placedBit_cast]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases h : (w t).1 = L.factorSchedule (factor i) t
    · simp [h]
    · rw [ite_eq_right h, mismatchPolynomial_eval_eq_zero _ _ _ h, mul_zero, zero_mul]
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    unfold groupMeasurement
    push_cast
    rw [Finset.sum_fiberwise univ (fun w : ArrayLabel (Fin Q) α => (w t).1)]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [arrayIntegerMode_cast]
    ring

end Layout

end TruthMines.Core.Complexity.SubexponentialSAT
