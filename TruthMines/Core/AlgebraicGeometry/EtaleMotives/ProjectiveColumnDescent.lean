/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleMoments

/-! # Triangular independence and localization of the Chern-power decomposition -/

@[expose] public section
open Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Columns
universe u v
variable {A : Type u} [AddCommGroup A] {B : Type v} [AddCommGroup B]

def rep (C : B →+ B) : ℕ → B →+ B
  | 0 => AddMonoidHom.id _
  | n+1 => (rep C n).comp C

theorem rep_apply (C : B →+ B) (j : ℕ) (x : B) : rep C j x = C^[j] x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (C x)

/-- The jth column is the flat cylinder followed by n-j copies of the
positive Chern action. -/
def sum (n : ℕ) (F : A →+ B) (C : B →+ B) : (Fin (n+1) → A) →+ B where
  toFun a := ∑ j, C^[n-j.val] (F (a j))
  map_zero' := by simp only [Pi.zero_apply,map_zero,← rep_apply,Finset.sum_const_zero]
  map_add' a b := by simp only [Pi.add_apply,map_add,← rep_apply,Finset.sum_add_distrib]

/-- Vanishing of the first n+1 moments forces all coefficients to vanish.
No assumption on higher moments is needed. -/
private theorem coefficients_zero (n : ℕ) (F : A →+ B) (C : B →+ B) (D : B →+ A)
    (H : ∀ (j : ℕ), j≤n → ∀ a : A, D (C^[j] (F a)) = if j=n then a else 0) :
    ∀ a, (∀ m : ℕ, m ≤ n → D (C^[m] (sum n F C a)) = 0) → a = 0 := by
  intro a ha
  have K (m : ℕ) : ∀ j : Fin (n+1), j.val < m → a j = 0 := by
    induction m with
    | zero => intro j h; omega
    | succ m ih =>
      intro z hz
      by_cases hlt : z.val < m
      · exact ih z hlt
      have he : z.val = m := by omega
      have obs : (D.comp (rep C m)) (sum n F C a) = 0 := by
        rw [AddMonoidHom.comp_apply,rep_apply]; exact ha m (by omega)
      change (D.comp (rep C m)) (∑ j : Fin (n+1), C^[n-j.val] (F (a j))) = _ at obs
      rw [map_sum] at obs
      have each (i : Fin (n+1)) : (D.comp (rep C m)) (C^[n-i.val] (F (a i))) = if i=z then a z else 0 := by
        simp only [AddMonoidHom.comp_apply,rep_apply,← Function.iterate_add_apply]
        by_cases hi : i.val < m
        · have hn : i≠z := by rintro rfl; omega
          simp only [hn,ite_false,ih i hi,map_zero,← rep_apply]
        · have hh : m+(n-i.val) ≤ n := by omega
          rw [H _ hh]
          by_cases hi' : i=z
          · subst i; have e : m+(n-z.val) = n := by omega
            simp [e]
          · have e : m+(n-i.val) ≠ n := by
              intro h; apply hi'; apply Fin.ext; omega
            simp [e,hi']
      simp only [each,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at obs
      exact obs
  funext j; exact K (n+1) j j.isLt

/-- The Chern-power columns are independent. -/
theorem independent (n : ℕ) (F : A →+ B) (C : B →+ B) (D : B →+ A)
    (H : ∀ (j : ℕ), j≤n → ∀ a : A, D (C^[j] (F a)) = if j=n then a else 0) :
    Function.Injective (sum n F C) := by
  intro a b he
  apply sub_eq_zero.mp
  apply coefficients_zero n F C D H
  intro m _
  rw [map_sub,he,sub_self,← rep_apply,map_zero,map_zero]

/-- When the columns span, all n+1 *proper pushforwards of Chern powers*
jointly detect an arbitrary class, not just pullbacks from the base. -/
theorem detect (n : ℕ) (F : A →+ B) (C : B →+ B) (D : B →+ A)
    (H : ∀ (j : ℕ), j≤n → ∀ a : A, D (C^[j] (F a)) = if j=n then a else 0)
    (spans : Function.Surjective (sum n F C)) (b : B)
    (hb : ∀ m : ℕ, m ≤ n → D (C^[m] b) = 0) : b = 0 := by
  obtain ⟨a,rfl⟩ := spans b
  rw [coefficients_zero n F C D H a hb,map_zero]

/-- Descent of surjectivity across the open/closed localization sequence.
There is no assumed injectivity of a closed push or sheaf condition. -/
theorem surj_closed_open {AU AZ BU BZ : Type*} [AddCommGroup AU] [AddCommGroup AZ] [AddCommGroup BU] [AddCommGroup BZ]
    (f : A →+ B) (fU : AU →+ BU) (fZ : AZ →+ BZ) (aR : A →+ AU) (bR : B →+ BU)
    (aI : AZ →+ A) (bI : BZ →+ B) (hR : ∀ a, bR (f a) = fU (aR a))
    (hI : ∀ z, f (aI z) = bI (fZ z)) (rSurj : Function.Surjective aR) (e : Function.Exact bI bR)
    (hU : Function.Surjective fU) (hZ : Function.Surjective fZ) : Function.Surjective f := by
  intro b
  obtain ⟨u,hu⟩ := hU (bR b)
  obtain ⟨a,ha⟩ := rSurj u
  have hb : bR (b-f a) = 0 := by rw [map_sub,hR,ha,hu,sub_self]
  obtain ⟨z,hz⟩ := (e (b-f a)).mp hb
  obtain ⟨c,hc⟩ := hZ z
  refine ⟨a+aI c,?_⟩
  rw [map_add,hI,hc,hz]; abel

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Columns
