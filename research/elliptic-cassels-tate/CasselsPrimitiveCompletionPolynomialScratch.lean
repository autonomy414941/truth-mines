import CasselsIntegralCompletionModelScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPrimitiveCompletionPolynomialScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsIntegralCompletionModelScratch
open Polynomial IsLocalRing
open scoped Classical

variable {A : Type} [Field A] {F : Type} [NormedField F] [IsUltrametricDist F]
local notation "R" => integers F

/-- There are finitely many nonzero coefficients of the given
polynomial; these are the only scalar units needed at the place. -/
def coefficientUnits (p : A[X]) : Finset Aˣ :=
  p.support.attach.image (fun n => Units.mk0 (p.coeff n.val) (Polynomial.mem_support_iff.1 n.prop))

theorem coefficient_mem_units (p : A[X]) (n : ℕ) (hn : p.coeff n ≠ 0) :
    Units.mk0 (p.coeff n) hn ∈ coefficientUnits p :=
  Finset.mem_image.mpr ⟨⟨n,Polynomial.mem_support_iff.2 hn⟩,Finset.mem_attach _ _,rfl⟩

theorem norm_coefficient_of_nonzero (f : A →+* F) (p : A[X])
    (h : ∀ a ∈ coefficientUnits p, ‖f a.val‖ = 1) (n : ℕ) (hn : p.coeff n ≠ 0) :
    ‖(p.map f).coeff n‖ = 1 := by
  rw [Polynomial.coeff_map]
  exact h (Units.mk0 (p.coeff n) hn) (coefficient_mem_units p n hn)

theorem exists_primitive_polynomial_lift (f : A →+* F) (p : A[X])
    (h : ∀ a ∈ coefficientUnits p, ‖f a.val‖ = 1) :
    ∃ q : R[X], q.map (algebraMap R F) = p.map f ∧
      (p ≠ 0 → q.map (residue R) ≠ 0) := by
  have hp (n : ℕ) (hn : n ∈ (p.map f).support) : ‖(p.map f).coeff n‖ ≤ 1 := by
    have hc : (p.map f).coeff n ≠ 0 := Polynomial.mem_support_iff.1 hn
    have hp0 : p.coeff n ≠ 0 := by
      intro h0
      exact hc (by rw [Polynomial.coeff_map,h0,map_zero])
    exact (norm_coefficient_of_nonzero f p h n hp0).le
  obtain ⟨q,hq⟩ := exists_integral_polynomial (p.map f) hp
  refine ⟨q,hq,?_⟩
  intro hn
  obtain ⟨n,hp0⟩ := Finset.nonempty_iff_ne_empty.2 (by
    intro h0
    exact hn (Polynomial.support_eq_empty.mp h0))
  exact reduction_ne_zero_of_unit_coefficient (p.map f) q hq n
    (norm_coefficient_of_nonzero f p h n (Polynomial.mem_support_iff.1 hp0))

#print axioms exists_primitive_polynomial_lift

end CasselsPrimitiveCompletionPolynomialScratch
