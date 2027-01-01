module

public import TruthMines.Results.SparseFractions.Interpolation

/-!
# Consequences of diagonal symmetries

A change is scaled by the difference of the two eigenvalues. In our
application it never equals 1 or −1, and squaring distinguishes all
possible changes. We first recover the shear of a single column. Later
we use all recurrent columns together.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset
open scoped Classical Topology

variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [CharZero K]
  {S : Subalgebra K (Tensor J K)} {p : J → I}

def Separates (S : Subalgebra K (Tensor J K)) (p : J → I) : Prop :=
  ∀ i j, i ≠ j → ∃ t : I → K, Crosses S (t ∘ p) ∧ t i ^ 2 ≠ t j ^ 2

def Active (S : Subalgebra K (Tensor J K)) (p : J → I) (i : I) : Prop :=
  ∃ t : I → K, Crosses S (t ∘ p) ∧ t i ≠ 0 ∧ t i ≠ 1 ∧ t i ≠ -1

theorem triangular (hd : TorusStable S) (hs : Separates S p) (w : I → K)
    (hw : ∀ i, w i ≠ 0 → Active S p i) :
    Good S (fun j => upper (w (p j))) ∧ Good S (fun j => lower (w (p j))) := by
  constructor
  · rw [← upper_weight]
    apply interpolate
    · intro i j hij
      obtain ⟨t,ht,he⟩ := hs i j hij
      exact ⟨fun i => t i ^ 2,he,upper_mul (directions hd ht).1⟩
    · intro i hi
      obtain ⟨t,ht,hn,hp,_⟩ := hw i hi
      refine ⟨fun i => t i ^ 2 - t i, upper_weight.mpr (directions hd ht).2.1,?_⟩
      dsimp only
      rw [show t i ^ 2 - t i = t i * (t i - 1) by ring]
      exact mul_ne_zero hn (sub_ne_zero.mpr hp)
  · rw [← lower_weight]
    apply interpolate
    · intro i j hij
      obtain ⟨t,ht,he⟩ := hs i j hij
      exact ⟨fun i => t i ^ 2,he,lower_mul (directions hd ht).1⟩
    · intro i hi
      obtain ⟨t,ht,hn,_,hm⟩ := hw i hi
      refine ⟨fun i => -(t i ^ 2 + t i), lower_weight.mpr (directions hd ht).2.2,?_⟩
      dsimp only
      rw [show t i ^ 2 + t i = t i * (t i + 1) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero hn (by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr hm))

private def nil (t : K) : Mat K := !![t,t;-t,-t]

omit [CharZero K] in
private theorem nil_sq (t : K) : nil t * nil t = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nil]

theorem recover (hd : TorusStable S) (hs : Separates S p) (w : I → K)
    (hw : ∀ i, w i ≠ 0 → Active S p i) (x : K) :
    pack (fun j => shock (x * w (p j))) ∈ S := by
  obtain ⟨hu,hl⟩ := triangular hd hs w hw
  have hh := (triangular hd hs (fun i => if w i = 0 then 0 else 1)
    (fun i hi => hw i (fun he => hi (by simp [he])))).2
  have hg : Good S (fun j => nil (w (p j))) := by
    refine (((hu.bracket hh).add hu).sub hl).cong fun j => ?_
    by_cases h : w (p j) = 0 <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [nil, upper, lower, h]
  have e (t : K) : 1 + x • nil t = shock (x*t) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nil,shock,sub_eq_add_neg]
  simp_rw [← e]
  exact integrate (fun j => nil_sq _) hg x

structure Regular (t : J → K) : Prop where
  plus : ∀ j, t j ≠ 1
  minus : ∀ j, t j ≠ -1
  separate : ∀ i j, t i ^ 2 = t j ^ 2 → t i = t j

theorem recover_column {t : J → K} (hr : Regular t) (hd : TorusStable S)
    (hc : Crosses S t) (x : K) : pack (fun j => shock (x * t j)) ∈ S := by
  let q : J → Set.range t := Set.rangeFactorization t
  let a : Set.range t → K := Subtype.val
  have hs : Separates S q := by
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ hij
    exact ⟨a,hc,fun he => hij (Subtype.ext (hr.separate i j he))⟩
  apply recover hd hs a
  rintro ⟨_,j,rfl⟩ h
  exact ⟨a,hc,h,hr.plus j,hr.minus j⟩

/-- Arbitrary independent lower triangular shears on the labels. -/
theorem move (hd : TorusStable S) (hs : Separates S p) (ha : ∀ i, Active S p i)
    (w : I → K) : pack (fun j => 1 + lower (w (p j))) ∈ S := by
  have hz (t : K) : lower t * lower t = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lower]
  have h := integrate (A := fun j => lower (w (p j))) (fun j => hz _)
    (triangular hd hs w (fun i _ => ha i)).2 1
  simpa only [one_smul] using h

end TruthMines.SparseFractions
