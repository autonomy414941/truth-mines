/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.MixedCumulants
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Addition of free random variables

The scalar free cumulants form an actual multilinear map at each order.
Nica–Speicher's mixed-vanishing characterization implies additivity of
the one-variable free cumulants of a sum of free elements (the
coefficientwise content of the R-transform addition law).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {ι : Type*}

/-- The genuine order-n free cumulant as a native multilinear map. -/
def freeCumulantML (φ : A→ₗ[ℂ] ℂ) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => A) ℂ where
  toFun x := freeCum φ x univ
  map_update_add' := by
    intro dec x a u v
    have h : dec=(fun a b : Fin n => LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
    subst dec
    exact freeCum_update_add φ x a (mem_univ a) u v
  map_update_smul' := by
    intro dec x a c u
    have h : dec=(fun a b : Fin n => LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
    subst dec
    simpa only [smul_eq_mul] using freeCum_update_smul φ x a (mem_univ a) c u

/-- Free cumulants of all positive orders are additive under addition
of two elements from different freely independent subalgebras. -/
theorem freeCum_add_free (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (S : ι→Subalgebra ℂ A)
    (hF : FreelyIndependent φ S) {i j : ι} (hij : i≠j) (a b : A)
    (ha : a∈S i) (hb : b∈S j) (n : ℕ) (hn : 0<n) :
    freeCum φ (fun _ : Fin n => a+b) univ=
      freeCum φ (fun _ : Fin n => a) univ+freeCum φ (fun _ : Fin n => b) univ := by
  classical
  let u : Fin n→A := fun _ => a
  let v : Fin n→A := fun _ => b
  let f := freeCumulantML φ n
  let W (t : Finset (Fin n)) := f (t.piecewise u v)
  have hV := (freelyIndependent_iff_mixedCumulantsVanish φ hφ S).1 hF
  have hzero (t : Finset (Fin n)) (ht0 : t≠∅) (ht1 : t≠univ) : W t=0 := by
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ht0
    have hnot : ∃ q : Fin n, q∉t := by
      by_contra h
      apply ht1
      apply eq_univ_of_forall
      intro q
      by_contra hq
      exact h ⟨q,hq⟩
    obtain ⟨q,hq⟩ := hnot
    let color : Fin n→ι := fun k => if k∈t then i else j
    have hM : Mixed univ color := by
      refine ⟨p,mem_univ _,q,mem_univ _,?_⟩
      simp [color,hp,hq,hij]
    change freeCum φ (t.piecewise u v) univ=0
    apply hV n color (t.piecewise u v) hM
    intro k
    by_cases hk : k∈t
    · simpa [Finset.piecewise,color,hk,u] using ha
    · simpa [Finset.piecewise,color,hk,v] using hb
  have hU : (univ : Finset (Fin n))≠∅ := by
    intro h
    have hh := congrArg Finset.card h
    rw [card_univ,Fintype.card_fin,card_empty] at hh
    omega
  have hsum : (∑ t : Finset (Fin n), W t)=f u+f v := by
    rw [← Finset.sum_erase_add _ _ (mem_univ (∅:Finset (Fin n)))]
    rw [Finset.sum_eq_single (univ : Finset (Fin n))]
    · simp [W]
    · intro t ht hne
      exact hzero t (mem_erase.mp ht).1 hne
    · intro h
      exact False.elim (h (mem_erase.mpr ⟨hU,mem_univ _⟩))
  have h := f.map_add_univ u v
  change freeCum φ (fun _ : Fin n => a+b) univ=∑ t,W t at h
  rw [hsum] at h
  exact h

end TruthMines.Core.Probability.FreeProbability
