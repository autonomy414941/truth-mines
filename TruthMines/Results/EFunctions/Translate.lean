module

public import TruthMines.Results.EFunctions.Holonomic

/-!
# Rational coordinates of Taylor expansions at 1

Apply an arbitrary rational linear functional on ℂ to each derivative
value separately. No continuity of this functional is needed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Finset
open scoped Nat

variable («φ» : ℂ →ₗ[ℚ] ℚ) {x y : Series}

lemma jet_ext (h : ∀ n : ℕ, jet n x = jet n y) : x = y := by
  apply PowerSeries.ext
  intro n
  rw [coeff_jet n x, coeff_jet n y, h]

def translate (x : Series) : Series :=
  PowerSeries.mk fun n => «φ» (value (derivative^[n] x)) / (n ! : ℚ)

lemma jet_translate (x : Series) (n : ℕ) :
    jet n (translate «φ» x) = «φ» (value (derivative^[n] x)) := by
  rw [jet_apply,translate,coeff_mk,mul_div_cancel₀ _ (by positivity)]

lemma translate_initial (x : Series) : constantCoeff (translate «φ» x) = «φ» (value x) := by
  simpa [jet_apply,coeff_zero_eq_constantCoeff] using jet_translate «φ» x 0

lemma translate_deriv (x : Series) : translate «φ» (derivative x) = derivative (translate «φ» x) := by
  apply jet_ext
  intro n
  rw [jet_translate,jet_derivative,jet_translate,Function.iterate_succ_apply]

lemma translate_add (hx : Arithmetic x) (hy : Arithmetic y) :
    translate «φ» (x+y) = translate «φ» x + translate «φ» y := by
  apply jet_ext
  intro n
  have he : derivative^[n] (x+y) = derivative^[n] x + derivative^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  rw [map_add,jet_translate,jet_translate,jet_translate,he,
    value_add (iter_deriv_arithmetic hx n) (iter_deriv_arithmetic hy n), map_add]

lemma translate_sum {I : Type} {s : Finset I} {f : I → Series} (h : ∀ i ∈ s, Arithmetic (f i)) :
    translate «φ» (∑ i ∈ s, f i) = ∑ i ∈ s, translate «φ» (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    apply jet_ext
    intro n
    have he : derivative^[n] (0 : Series) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
    rw [jet_translate,he,show value 0 = 0 by simp [value],map_zero,map_zero]
  | @insert i s hi ih =>
    have h' := fun j hj => h j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,translate_add «φ» (h i (mem_insert_self ..)) (arithmetic_sum h'),
      ih h']

lemma translate_smul (hx : Arithmetic x) (p : Poly) :
    translate «φ» (p • x) = shift p * translate «φ» x := by
  apply jet_ext
  intro n
  induction n generalizing p x with
  | zero =>
    simp only [jet_apply,coeff_zero_eq_constantCoeff,map_mul, translate_initial,
      value_smul _ hx,shift_at_zero]
    rw [← Rat.smul_def, map_smul, smul_eq_mul]
  | succ n ih =>
    rw [← jet_derivative, ← jet_derivative, ← translate_deriv, deriv_smul,
      translate_add _ (hx.smul _) (hx.deriv.smul _), map_add, ih hx, ih hx.deriv,
      translate_deriv, Derivation.leibniz, smul_eq_mul, smul_eq_mul, shift_deriv, map_add,
      add_comm, mul_comm (translate «φ» x)]

variable {I : Type} [Fintype I] {F : I → Series}

lemma translate_testRow (hf : ∀ i, Arithmetic (F i)) (p : I → Poly) :
    translate «φ» (testRow F p) = ∑ i, shift (p i) * translate «φ» (F i) := by
  rw [testRow_eq_sum, translate_sum «φ» (fun i _ => (hf i).smul _)]
  exact sum_congr rfl fun i _ => translate_smul «φ» (hf i) _

lemma Solution.translated {g : Poly} {A : Matrix I I Poly} (hs : Solution g A F)
    (hf : ∀ i, Arithmetic (F i)) (i : I) :
    localDiff g (translate «φ» (F i)) = ∑ j, shift (A i j) * translate «φ» (F j) := by
  rw [localDiff_apply,← translate_deriv, ← translate_smul _ (hf i).deriv,hs]
  exact translate_testRow «φ» hf (A i)

end TruthMines.EFunctions
