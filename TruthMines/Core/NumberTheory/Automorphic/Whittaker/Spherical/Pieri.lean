module

public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.PieriCosets

/-!
# The normalized Whittaker Pieri identity

Removing the existing Borel half modulus cancels the Schubert-cell
multiplicity and gives the vertical-strip recurrence.
-/

@[expose] public section

open Matrix Set Topology Filter Representation
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Minuscule
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Genericity

open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))

def torusHalf (m : Fin n → ℤ) : ℂ :=
  (borelHalfModulus v n (diagonalInBorel (torusUnits v m)) : ℂ)

private theorem torusHalf_ne_zero (m : Fin n → ℤ) : torusHalf v m ≠ 0 :=
  (borelHalfModulus v n (diagonalInBorel (torusUnits v m))).ne_zero

private theorem torusHalf_eq (m : Fin n → ℤ) :
    torusHalf v m = (residueCardSqrt v : ℂ)^positiveRootOrderSum m := by
  unfold torusHalf
  rw [borelHalfModulus_eq_zpow,upperBorelDiagonal_diagonalInBorel,Units.val_zpow_eq_zpow_val]
  congr 1
  apply congrArg positiveRootOrderSum
  funext i
  simp [torusUnits,v.ord_zpow,v.ord_uniformizer]

private theorem torusHalf_add (m k : Fin n → ℤ) :
    torusHalf v (m+k) = torusHalf v m * torusHalf v k := by
  rw [torusHalf_eq,torusHalf_eq,torusHalf_eq,← zpow_add₀ (residueCardSqrt v).ne_zero]
  congr 1
  unfold positiveRootOrderSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Pi.add_apply]
  ring

private theorem torusHalf_step (I : Finset (Fin n)) :
    (v.asIdeal.absNorm : ℂ)^(minusculeFreePositions I).card * torusHalf v (stepTuple I) =
      (residueCardSqrt v : ℂ)^(I.card*(n-I.card)) := by
  let b := diagonalInBorel (torusUnits v (stepTuple I))
  have hb (i : Fin n) : v.ord (upperBorelDiagonal n b i) = if i ∈ I then 1 else 0 := by
    simp only [b,upperBorelDiagonal_diagonalInBorel,torusUnits,stepTuple]
    split <;> simp [v.ord_uniformizer]
  have hc : normalizedUnramifiedCharacter v (fun _ : Fin n => 1) b = borelHalfModulus v n b := by
    unfold normalizedUnramifiedCharacter
    change unramifiedBorelCharacter v (fun _ : Fin n => 1) b * borelHalfModulus v n b = _
    change (∏ i : Fin n, (1 : ℂˣ)^v.ord (upperBorelDiagonal n b i)) * borelHalfModulus v n b = _
    simp
  have h := minuscule_normalizedCharacter_compensation v (fun _ : Fin n => 1) I b hb
  rw [hc] at h
  simp only [Finset.prod_const_one,mul_one] at h
  change _ * (borelHalfModulus v n b : ℂ) = _
  rw [← residueCardSqrt_sq v,← pow_mul]
  exact congrArg (Units.coeHom ℂ) h

def normalizedTorusValue (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) (m : Fin n → ℤ) : ℂ :=
  sphericalWhittaker v α ψ hψ (torusDiagonal v m) / torusHalf v m

private theorem torus_value_eq (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) (m : Fin n → ℤ) :
    sphericalWhittaker v α ψ hψ (torusDiagonal v m) =
      torusHalf v m * normalizedTorusValue v α ψ hψ m := by
  unfold normalizedTorusValue
  rw [mul_comm,div_mul_cancel₀ _ (torusHalf_ne_zero v m)]

private theorem antitone_if_no_adjacent_ascent (m : Fin n → ℤ)
    (h : ∀ i j : Fin n, IsSimpleRoot i j → m j ≤ m i) : Antitone m := by
  intro i j hij
  have aux (k : ℕ) : ∀ (hk : k<n), i.val≤k → m ⟨k,hk⟩ ≤ m i := by
    induction k with
    | zero =>
      intro hk hik
      have hi : (⟨0,hk⟩ : Fin n) = i := Fin.ext (Nat.eq_zero_of_le_zero hik).symm
      rw [hi]
    | succ k ih =>
      intro hk hik
      by_cases hEq : i.val = k+1
      · rw [show (⟨k+1,hk⟩ : Fin n) = i from Fin.ext hEq.symm]
      · have hk' : k<n := Nat.lt_of_succ_lt hk
        have hstep := h ⟨k,hk'⟩ ⟨k+1,hk⟩ rfl
        exact hstep.trans (ih hk' (by omega))
  exact aux j.val j.isLt hij

theorem normalizedTorusValue_non_dominant (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) (hm : ¬ Antitone m) : normalizedTorusValue v α ψ hψ.smoothGeneric m = 0 := by
  by_contra h
  apply hm (antitone_if_no_adjacent_ascent m ?_)
  intro i j hij
  by_contra hle
  have hzero := sphericalWhittaker_torus_eq_zero_of_adjacent_ascent v α ψ hψ m hij (lt_of_not_ge hle)
  exact h (by unfold normalizedTorusValue; rw [hzero,zero_div])

theorem minusculeWhittaker_pieri (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) (hm : Antitone m) (I : Finset (Fin n)) :
    minusculeEulerCoefficient α I.card * normalizedTorusValue v α ψ hψ.smoothGeneric m =
    ∑ J : {J : Finset (Fin n) // J.card = I.card},
      normalizedTorusValue v α ψ hψ.smoothGeneric (m + stepTuple J.val) := by
  classical
  let C : ℂ := (residueCardSqrt v : ℂ)^(I.card*(n-I.card))
  let D := torusHalf v m
  let e := minusculeEulerCoefficient α I.card
  let F := normalizedTorusValue v α ψ hψ.smoothGeneric
  let W := sphericalWhittaker v α ψ hψ.smoothGeneric
  let JT := {J : Finset (Fin n) // J.card = I.card}
  have hW (x : Fin n → ℤ) : W (torusDiagonal v x) = torusHalf v x * F x :=
    torus_value_eq v α ψ hψ.smoothGeneric x
  have hC : C ≠ 0 := pow_ne_zero _ (residueCardSqrt v).ne_zero
  have hD : D ≠ 0 := torusHalf_ne_zero v m
  change e*F m = ∑ J : JT, F (m+stepTuple J.val)
  apply mul_left_cancel₀ (a := C*D) (mul_ne_zero hC hD)
  calc
    _ = (C*e) * W (torusDiagonal v m) := by
      rw [hW]
      change (C*D)*(e*F m) = (C*e)*(D*F m)
      ring
    _ = ∑ J : JT, (v.asIdeal.absNorm : ℂ)^(minusculeFreePositions J.val).card *
      W (torusDiagonal v (m+stepTuple J.val)) := minusculeWhittaker_raw v α ψ hψ m hm I
    _ = ∑ J : JT, (C*D) * F (m+stepTuple J.val) := by
      apply Finset.sum_congr rfl
      intro J _
      let q : ℂ := (v.asIdeal.absNorm : ℂ)^(minusculeFreePositions J.val).card
      let M := torusHalf v (stepTuple J.val)
      let z := F (m+stepTuple J.val)
      have hq : q*M = C := by simpa only [C,J.property] using torusHalf_step v J.val
      rw [hW,torusHalf_add]
      change q*((D*M)*z) = (C*D)*z
      rw [← hq]
      ring
    _ = _ := (Finset.mul_sum _ _ _).symm

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
