module

public import TruthMines.Results.UnitLengths.Differences
import Mathlib.LinearAlgebra.Lagrange

/-!
# Detecting affine maps by preservation of a polynomial flag

A gap in a translation-invariant space before half the characteristic
rules out every nonlinear substitution. Raising a nonlinear polynomial
to a carefully chosen power crosses the gap without wraparound.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths.Flag
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma interpolation (f : ZMod p → ZMod p) :
    ∃ P : (ZMod p)[X], P.natDegree < p ∧ values P = f := by
  let P := Lagrange.interpolate Finset.univ id f
  refine ⟨P, ?_, ?_⟩
  · by_cases h : P = 0
    · simpa [h] using hp.out.pos
    rw [natDegree_lt_iff_degree_lt h]
    simpa [P, ZMod.card] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) f (Function.injective_id.injOn)
  · funext i
    exact Lagrange.eval_interpolate_at_node f Function.injective_id.injOn (Finset.mem_univ i)

private lemma power_jump {r m : ℕ} (hm : 1 < m) (hr : m < r) :
    ∃ i : ℕ, i < r ∧ r ≤ i*m ∧ i*m < 2*r - 1 := by
  have he : ∃ i : ℕ, r ≤ i*m := ⟨r,Nat.le_mul_of_pos_right _ (by omega)⟩
  have hp := Nat.find_spec he
  have hs : Nat.find he ≤ r - 1 := Nat.find_min' he (m := r-1) (by
    have := Nat.mul_le_mul_left (r-1) hm
    omega)
  have hn : Nat.find he ≠ 0 := by intro h; rw [h,zero_mul] at hp; omega
  have hl := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
  rw [Nat.sub_mul, one_mul] at hl
  exact ⟨Nat.find he,by omega,hp,by omega⟩

theorem affine (W : Flag p) (hX : W.mem id)
    (Q : (ZMod p)[X]) (hQ : ¬ W.mem (values Q)) (hq : 2*Q.natDegree ≤ p+1)
    (f : ZMod p → ZMod p) (hf : ∀ u, W.mem u → W.mem (u ∘ f)) :
    ∃ a b : ZMod p, ∀ x, f x = a*x + b := by
  classical
  have hex : ∃ n : ℕ, ∃ P : (ZMod p)[X], P.natDegree = n ∧ ¬ W.mem (values P) :=
    ⟨_,Q,rfl,hQ⟩
  let r := Nat.find hex
  have hr : r ≤ Q.natDegree := Nat.find_min' hex ⟨Q,rfl,hQ⟩
  have low {P : (ZMod p)[X]} (h : P.natDegree < r) : W.mem (values P) :=
    by_contra fun hn => Nat.find_min hex h ⟨P,rfl,hn⟩
  have bound {P : (ZMod p)[X]} (h : P.natDegree < p) (hP : W.mem (values P)) :
      P.natDegree < r := by
    obtain ⟨R,hR,hn⟩ := Nat.find_spec hex
    exact lt_of_not_ge fun hg => hn (W.lower h rfl hP (hR.trans_le hg))
  obtain ⟨P,hP,hfP⟩ := interpolation f
  have hd : P.natDegree < r := bound hP (by rw [hfP]; exact hf id hX)
  have h1 : P.natDegree ≤ 1 := by
    by_contra! h
    obtain ⟨i,hi,hlo,hhi⟩ := power_jump h hd
    have hx : W.mem (values ((X : (ZMod p)[X])^i)) := low (by simpa using hi)
    have hpi : W.mem (values (P^i)) := by
      have hh := hf _ hx
      rw [← hfP] at hh
      unfold values
      simpa only [Function.comp_def, values, eval_pow, eval_X] using hh
    have hlt := bound (P := P^i) (by rw [natDegree_pow]; omega) hpi
    rw [natDegree_pow] at hlt
    omega
  refine ⟨P.coeff 1, P.coeff 0, fun x => ?_⟩
  rw [← hfP, values]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1]
  rw [eval_add, eval_mul, eval_C, eval_C, eval_X]

end TruthMines.Results.UnitLengths.Flag
