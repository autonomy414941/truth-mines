module

public import TruthMines.Results.MahlerPeriods.TaylorOver
public import TruthMines.Results.MahlerPeriods.RationalFunctions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# All Taylor coefficients on the regular part of a Mahler system

Augment the vector by its derivatives. Iterating this operation enlarges
the matrix but never shrinks the open set where the equation is regular.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence Filter Topology

variable {I : Type} [Fintype I] {U : Set ℂ} {f : I → ℂ → ℂ} {q : ℕ} {a : qbar}

/-- A local system on a set where its coefficients have no poles. -/
structure RegularSystem (q : ℕ) (U : Set ℂ) (f : I → ℂ → ℂ) : Prop where
  taylor : ∀ i, AlgebraicTaylor (f i)
  analytic : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (f i) z
  equation : ∃ A : I → I → ℂ → ℂ, (∀ i j, RationalOn U (A i j)) ∧
    ∀ z ∈ U, ∀ i, f i z = ∑ j, A i j z * f j (z ^ q)

namespace RegularSystem

private theorem differentiate {A : I → I → ℂ → ℂ}
    (h : RegularSystem q U f) (ho : IsOpen U) (hu : Set.MapsTo (· ^ q) U U)
    (hA : ∀ i j, RationalOn U (A i j))
    (he : ∀ z ∈ U, ∀ i, f i z = ∑ j, A i j z * f j (z ^ q)) {z : ℂ} (hz : z ∈ U) (i : I) :
    deriv (f i) z = (∑ j, deriv (A i j) z * f j (z ^ q)) +
      ∑ j, (A i j z * (q * z ^ (q - 1))) * deriv (f j) (z ^ q) := by
  let v (j : I) (x : ℂ) := A i j x * f j (x ^ q)
  let d (j : I) := deriv (A i j) z * f j (z ^ q) +
    A i j z * (deriv (f j) (z ^ q) * (q * z ^ (q - 1)))
  have hd (j : I) : HasDerivAt (v j) (d j) z :=
    ((hA i j).differentiableAt ho hz).hasDerivAt.fun_mul
      ((h.analytic _ (hu hz) j).differentiableAt.hasDerivAt.comp z (hasDerivAt_pow q z))
  have hs : HasDerivAt (f i) (∑ j, d j) z := by
    apply (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with x hx using he x hx i
  rw [hs.deriv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold d; ring

theorem augment (h : RegularSystem q U f) (ho : IsOpen U) (hu : Set.MapsTo (· ^ q) U U) :
    RegularSystem q U (Sum.elim f (deriv ∘ f)) := by
  obtain ⟨A, hA, he⟩ := h.equation
  let B : I ⊕ I → I ⊕ I → ℂ → ℂ :=
    Sum.elim (fun i => Sum.elim (A i) (fun _ => 0))
      (fun i => Sum.elim (fun j => deriv (A i j))
        (fun j => A i j * (fun z : ℂ => q * z ^ (q - 1))))
  refine ⟨?_, ?_, B, ?_, ?_⟩
  · rintro (i | i)
    · exact h.taylor i
    · exact (h.taylor i).deriv
  · rintro z hz (i | i)
    · exact h.analytic z hz i
    · exact (h.analytic z hz i).deriv
  · rintro (i | i) (j | j)
    · exact hA i j
    · exact RationalOn.zero
    · exact (hA i j).deriv ho
    · exact (hA i j).mul (RationalOn.powerFactor q)
  · rintro z hz (i | i)
    · simpa [B, Fintype.sum_sum_type] using he z hz i
    · rw [Fintype.sum_sum_type]
      exact h.differentiate ho hu hA he hz i

theorem derivative_over [Sampling] {F : IntermediateField ℚ ℂ} (h : RegularSystem q U f)
    (ht : ∀ i, AlgebraicTaylor (f i) F)
    (ho : IsOpen U) (hu : Set.MapsTo (· ^ q) U U)
    (hq : 1 < q) (ha : ‖(a : ℂ)‖ < 1) (hs : ∀ k : ℕ, (a : ℂ) ^ (q ^ k) ∈ U)
    (n : ℕ) (i : I) :
    ∃ G : IntermediateField ℚ ℂ, Module.Finite ℚ G ∧
      Representable (iteratedDeriv n (f i) a) (F ⊔ G) := by
  induction n generalizing I with
  | zero =>
    rw [iteratedDeriv_zero]
    obtain ⟨A, hA, he⟩ := h.equation
    exact representable_of_system_over hq ha ht hA hs he i
  | succ n ih =>
    rw [iteratedDeriv_succ']
    refine ih (h.augment ho hu) ?_ (.inr i)
    rintro (j | j)
    · exact ht j
    · exact (ht j).deriv

theorem derivative_mem [Sampling] (h : RegularSystem q U f)
    (ho : IsOpen U) (hu : Set.MapsTo (· ^ q) U U)
    (hq : 1 < q) (ha : ‖(a : ℂ)‖ < 1) (hs : ∀ k : ℕ, (a : ℂ) ^ (q ^ k) ∈ U)
    (n : ℕ) (i : I) : iteratedDeriv n (f i) a ∈ approximationField := by
  obtain ⟨G, hg, hv⟩ := h.derivative_over h.taylor ho hu hq ha hs n i
  exact (hv.mono (sup_le le_rfl (le_algebraicClosure ℚ ℂ G))).mem

theorem taylorOver [Sampling] (h : RegularSystem q U f)
    (ho : IsOpen U) (hu : Set.MapsTo (· ^ q) U U)
    (hq : 1 < q) (ha : ‖(a : ℂ)‖ < 1) (hs : ∀ k : ℕ, (a : ℂ) ^ (q ^ k) ∈ U)
    (i : I) : TaylorOver approximationField.toSubfield a (f i) :=
  ⟨h.analytic _ (by simpa using hs 0) i, fun n => h.derivative_mem ho hu hq ha hs n i⟩

end RegularSystem

end TruthMines.MahlerPeriods
