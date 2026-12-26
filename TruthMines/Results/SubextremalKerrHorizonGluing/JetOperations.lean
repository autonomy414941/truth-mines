module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JetBudget

/-!
# Scalar operations in the null jet algebra
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

namespace Budget

lemma zero : Budget P s n a (fun (_ : X) _ => 0) := by
  induction n generalizing a with
  | zero => exact Order.zero
  | succ _ ih =>
    refine mk Order.zero (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => differentiableAt_const _) ?_
    intro i
    apply (ih (a := a+wt i)).congr
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => (pderiv4_const _ _ _).symm

lemma const (c : ℝ) : Budget P s n 0 (fun (_ : X) _ => c) := by
  cases n with
  | zero => exact Order.const c
  | succ _ =>
    refine mk (Order.const c) (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => differentiableAt_const _) ?_
    intro i
    apply zero.congr
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => (pderiv4_const _ _ _).symm

lemma normal : Budget P s n (-2) (fun (_ : X) z => z 0) := by
  have h : Order P s (-2) (fun (_ : X) z => z 0) :=
    Order.of_vanish (near_face.mono fun _ h => h.2)
  cases n with
  | zero => exact h
  | succ n =>
    refine mk h (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => (coordCLM4 0).differentiableAt) ?_
    intro i
    by_cases hi : 0 = i
    · subst i
      rw [wt_zero,neg_add_cancel]
      apply (const 1).congr
      exact Eventually.of_forall fun _ => Eventually.of_forall fun z =>
        (by rw [partialField,pderiv4_coord,ite_eq_left rfl])
    · apply zero.congr
      exact Eventually.of_forall fun _ => Eventually.of_forall fun z =>
        (by rw [partialField,pderiv4_coord,ite_eq_right hi])

lemma neg (hf : Budget P s n a f) : Budget P s n a (fun x z => -(f x z)) := by
  simpa only [zero_sub] using (zero (P := P) (s := s) (n := n) (a := a)).sub hf

lemma scale (hf : Budget P s n a f) (c : ℝ) :
    Budget P s n a (fun x z => c * f x z) := by
  simpa only [zero_add] using (const c).mul hf

lemma mul_as {c : ℤ} (hf : Budget P s n a f) (hg : Budget P s n b g) (he : a+b = c) :
    Budget P s n c (fun x z => f x z * g x z) := he ▸ hf.mul hg

lemma pow (hf : Budget P s n a f) (m : ℕ) :
    Budget P s n (m*a) (fun x z => (f x z)^m) := by
  induction m with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul]; exact const 1
  | succ m ih =>
    simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

lemma square (hf : Budget P s n 0 f) : Budget P s n 0 (fun x z => (f x z)^2) := by
  simpa only [mul_zero] using hf.pow 2

lemma sum {I : Type} {F : I → Field X} (S : Finset I)
    (h : ∀ i, Budget P s n a (F i)) :
    Budget P s n a (fun x z => ∑ i ∈ S, F i x z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma exp (hf : Budget P s n 0 f) : Budget P s n 0 (fun x z => Real.exp (f x z)) := by
  induction n with
  | zero => exact hf.order.exp
  | succ _ ih =>
    refine mk hf.order.exp ?_ ?_
    · exact hf.regular.mono fun _ h => h.mono fun _ d => d.exp
    · intro i
      apply ((ih hf.truncate).mul_as (hf.derive i) (by omega)).congr
      filter_upwards [hf.regular] with q h
      filter_upwards [h] with z d
      unfold partialField pderiv4
      rw [d.hasFDerivAt.exp.fderiv]
      rfl

lemma inv (hf : Budget P s n 0 f) (hl : Lower P f) :
    Budget P s n 0 (fun x z => (f x z)⁻¹) := by
  induction n with
  | zero => exact hf.order.inv hl
  | succ _ ih =>
    have hv : ∀ᶠ q in P.near X, ∀ᶠ z in 𝓝 q.2, f q.1 z ≠ 0 := by
      filter_upwards [hf.regular.diff,hl.pos] with q hd hp
      exact hd.continuousAt.eventually_ne hp.ne'
    refine mk (hf.order.inv hl) ?_ ?_
    · filter_upwards [hf.regular,hv] with q h k
      filter_upwards [h,k] with z d hn
      exact d.inv hn
    · intro i
      apply ((hf.derive i).neg.mul_as (ih hf.truncate).square (by omega)).congr
      filter_upwards [hf.regular,hv] with q h k
      filter_upwards [h,k] with z d hn
      symm
      apply pderiv4_eq_of_hasDerivAt (d.inv hn)
      have hline : HasDerivAt (fun t : ℝ => z + t • basisVec4 i) (basisVec4 i) 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (basisVec4 i)).const_add z
      have hdf := d.hasFDerivAt
      rw [show z = z + (0:ℝ) • basisVec4 i by simp] at hdf
      have hd := (hdf.comp_hasDerivAt (0:ℝ) hline).inv (by simpa using hn)
      simpa [partialField,pderiv4,Function.comp_def,div_eq_mul_inv,inv_pow] using! hd

lemma div (hf : Budget P s n a f) (hg : Budget P s n 0 g) (hl : Lower P g) :
    Budget P s n a (fun x z => f x z / g x z) := by
  simpa only [div_eq_mul_inv,add_zero] using hf.mul (hg.inv hl)

end Budget

end TruthMines.SubextremalKerrHorizonGluing.Collar
