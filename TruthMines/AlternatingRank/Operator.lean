import TruthMines.AlternatingRank.Difference
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Scalar extension of the top difference tensor. Each formal direction
stands for a linear combination of coordinate differences. These operators
commute and square to zero in characteristic two. They work over rings as
well as fields, which lets us specialize the coefficients later.
-/

namespace TruthMines.AlternatingRank

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def deriv (u : ι → R) (f : Bits ι → R) (x : Bits ι) :=
  ∑ i, u i * (f (x + Pi.single i 1) + f x)

def applyList : List (ι → R) → (Bits ι → R) → Bits ι → R
  | [], f => f
  | u :: l, f => deriv u (applyList l f)

theorem deriv_add (u v : ι → R) (f : Bits ι → R) :
    deriv (u+v) f = deriv u f + deriv v f := by
  funext x
  simp [deriv, add_mul, Finset.sum_add_distrib]

theorem deriv_smul (t : R) (u : ι → R) (f : Bits ι → R) :
    deriv (t • u) f = t • deriv u f := by
  funext x
  simp [deriv, Finset.mul_sum, mul_assoc]

theorem deriv_single (i : ι) (f : Bits ι → R) (x : Bits ι) :
    deriv (Pi.single i 1) f x = f (x + Pi.single i 1) + f x := by
  simp [deriv, Pi.single_apply]

theorem deriv_comm (u v : ι → R) (f : Bits ι → R) :
    deriv u (deriv v f) = deriv v (deriv u f) := by
  funext x
  simp only [deriv, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← mul_add, mul_left_comm (u i)]
  rw [add_right_comm x (Pi.single i 1) (Pi.single j 1), add_add_add_comm]

theorem deriv_list (u : ι → R) (l : List (ι → R)) (f : Bits ι → R) :
    applyList l (deriv u f) = deriv u (applyList l f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [applyList, ih, deriv_comm, applyList]

theorem apply_perm {l l' : List (ι → R)} (h : List.Perm l l') (f : Bits ι → R) :
    applyList l f = applyList l' f := by
  induction h with
  | nil => rfl
  | cons u h ih => rw [applyList, ih, applyList]
  | swap a b l => rw [applyList, applyList, deriv_comm, applyList, applyList]
  | trans _ _ ha hb => exact ha.trans hb

theorem apply_append (l l' : List (ι → R)) (f : Bits ι → R) :
    applyList (l ++ l') f = applyList l (applyList l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, applyList, ih, applyList]

theorem apply_map {S : Type*} [CommRing S] (φ : R →+* S)
    (l : List (ι → R)) (f : Bits ι → R) (x : Bits ι) :
    φ (applyList l f x) =
      applyList (l.map (fun v => φ ∘ v)) (φ ∘ f) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [applyList, List.map_cons, deriv, map_sum, map_mul, map_add, ih, Function.comp_apply]

variable [CharP R 2]

theorem deriv_sq (u : ι → R) (f : Bits ι → R) : deriv u (deriv u f) = 0 := by
  have expand (u : ι → R) : ∑ i, Pi.single i (u i) = u := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  suffices hh : ∀ s : Finset ι, deriv (∑ i ∈ s, Pi.single i (u i))
      (deriv (∑ i ∈ s, Pi.single i (u i)) f) = 0 by
    simpa only [expand] using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => funext x; simp [deriv]
  | @insert i s hi ih =>
    let w : ι → R := Pi.single i (u i)
    let v : ι → R := ∑ j ∈ s, Pi.single j (u j)
    have hw : deriv w (deriv w f) = 0 := by
      have ha : (Pi.single i 1 : Bits ι) + Pi.single i 1 = 0 := by
        funext j; exact CharTwo.add_self_eq_zero _
      funext x
      simp only [w, deriv, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [add_assoc x, ha, add_comm (f x), CharTwo.add_self_eq_zero]
    have hlin (a : ι → R) (g g' : Bits ι → R) : deriv a (g + g') = deriv a g + deriv a g' := by
      funext x
      simp only [deriv, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [add_add_add_comm, mul_add]
    rw [Finset.sum_insert hi]
    change deriv (w+v) (deriv (w+v) f) = 0
    rw [deriv_add, deriv_add, hlin, hlin, hw, ih, zero_add, add_zero, deriv_comm]
    funext x
    exact CharTwo.add_self_eq_zero _

end TruthMines.AlternatingRank
