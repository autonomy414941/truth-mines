module

public import TruthMines.Results.SphericalPoints.Small

/-!
# Counting the possible reduced charts
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

lemma Equation.charge_ge (e : Equation) : 2 ≤ e.charge := Nat.le_add_right _ _

namespace Small

variable {s : Signature} {e : Equation}

def box (s : Signature) (e : Equation) : Finset ℤ :=
  Icc (-(e.charge^boxExp s : ℤ)) (e.charge^boxExp s)

lemma mem_box (f : Small s e) (i : Slot) (l : ℕ) : (f.val.G i).coeff l ∈ box s e := by
  rw [box, mem_Icc, ← abs_le]
  have h := f.property i l
  unfold Equation.W at h
  exact_mod_cast h

abbrev Index (s : Signature) := Slot × Fin (s.m+1)

def encode (f : Small s e) (j : Index s) : box s e :=
  ⟨(f.val.G j.1).coeff j.2,f.mem_box j.1 j.2⟩

lemma injective : Function.Injective (encode (s := s) (e := e)) := by
  intro f g h
  apply Subtype.ext
  apply Chart.ext_model
  funext i
  ext l
  by_cases hl : l ≤ s.m
  · exact congrArg Subtype.val (congrFun h (i,⟨l,Nat.lt_succ_of_le hl⟩))
  · have hf := (f.val.degree i).trans (s.le_m i)
    have hg := (g.val.degree i).trans (s.le_m i)
    rw [coeff_eq_zero_of_natDegree_lt (show (f.val.G i).natDegree < l by omega),
      coeff_eq_zero_of_natDegree_lt (show (g.val.G i).natDegree < l by omega)]

instance : Fintype (Small s e) := Fintype.ofInjective encode injective

lemma box_card (s : Signature) (e : Equation) : (box s e).card ≤ e.charge^(boxExp s+2) := by
  rw [box, Int.card_Icc, pow_add]
  have he : (e.charge : ℤ)^boxExp s = (e.charge^boxExp s : ℕ) := by push_cast; rfl
  rw [he]
  have ha := e.charge_ge
  have hb : 1 ≤ e.charge^boxExp s := Nat.one_le_pow _ _ (by omega)
  have hc : 4 ≤ e.charge^2 := Nat.pow_le_pow_left ha 2
  exact le_trans (b := e.charge^boxExp s * 4) (by omega) (Nat.mul_le_mul_left _ hc)

def countExp (s : Signature) := (boxExp s+2) * Fintype.card (Index s)

theorem card_le (s : Signature) (e : Equation) :
    Fintype.card (Small s e) ≤ e.charge^countExp s := by
  refine (Fintype.card_le_of_injective encode injective).trans ?_
  rw [Fintype.card_fun, Fintype.card_coe, countExp, pow_mul]
  exact Nat.pow_le_pow_left (box_card _ _) _

end Small

end SphericalPoints
