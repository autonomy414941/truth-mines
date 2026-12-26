module

public import TruthMines.Results.DeligneEulerSums.Specialization
public import TruthMines.Results.DeligneEulerSums.Separation
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.AlgebraTower

/-!
# Constants in a numerical relation

Each relation uses finitely many algebraic coefficients, even when
the coefficient field is generated over all the algebraic numbers.
We also keep track of the finite set of further periods it uses.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Actor Arithmetic

variable {I J : Type*} {x : J → ℂ} {a : ℂ}

theorem fixed_inv (G : Graph) (h : G.frac.edge a a) : G.frac.edge a⁻¹ a⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, inv_zero]; exact G.frac.zero
  obtain ⟨b,c,hb,hc,he⟩ := h
  exact ⟨_, _, he, mul_ne_zero hc ha, by rw [mul_inv_cancel_right₀ ha, mul_inv_cancel_right₀ ha]; exact hb⟩



/-- A finite family of constants is fixed as soon as the specialization
fixes finitely many algebraic numbers and finitely many generators. -/
theorem finite_parameters (l : I → constants x) (S : Finset I) :
    ∃ (T : Finset qbar) (U : Finset J), ∀ G : Graph,
      (∀ a ∈ T, G.edge a.val a.val) → (∀ j ∈ U, G.edge (x j) (x j)) →
      ∀ i ∈ S, G.frac.edge (l i).val (l i).val := by
  classical
  have one (i) : ∃ (T : Finset qbar) (U : Finset J), ∀ G : Graph,
      (∀ a ∈ T, G.edge a.val a.val) → (∀ j ∈ U, G.edge (x j) (x j)) →
      G.frac.edge (l i).val (l i).val := by
    let P (z : ℂ) := ∃ (T : Finset qbar) (U : Finset J), ∀ G : Graph,
      (∀ a ∈ T, G.edge a.val a.val) → (∀ j ∈ U, G.edge (x j) (x j)) →
      G.frac.edge z z
    have binary {a b c} (h : ∀ G : Graph, G.edge a a → G.edge b b → G.edge c c)
        (ha : P a) (hb : P b) : P c := by
      obtain ⟨T,U,ht⟩ := ha
      obtain ⟨V,W,hv⟩ := hb
      exact ⟨T ∪ V,U ∪ W, fun G f g => h G.frac
        (ht G (fun a ha => f a (Finset.mem_union_left _ ha))
          (fun j hj => g j (Finset.mem_union_left _ hj)))
        (hv G (fun a ha => f a (Finset.mem_union_right _ ha))
          (fun j hj => g j (Finset.mem_union_right _ hj)))⟩
    refine IntermediateField.adjoin_induction qbar (motive := fun z _ => P z)
      ?_ ?_ (fun _ _ _ _ => binary fun G => G.add) ?_
        (fun _ _ _ _ => binary fun G => G.mul) (l i).property
    · rintro _ ⟨j,rfl⟩
      exact ⟨∅, {j}, fun G _ g => G.to_frac (g j (by simp))⟩
    · intro a
      exact ⟨{a}, ∅, fun G f _ => G.to_frac (f a (by simp))⟩
    · rintro z _ ⟨T,U,h⟩
      exact ⟨T,U, fun G f g => fixed_inv G (h G f g)⟩
  choose T U h using one
  exact ⟨S.biUnion T, S.biUnion U, fun G f g i hi =>
    h i G (fun a ha => f a (Finset.mem_biUnion.mpr ⟨i,hi,ha⟩))
      (fun j hj => g j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩))⟩

/-- Linear independence over the field of constants follows by testing
finite linear relations on suitable orbits. -/
theorem independent_of_separation (v : I → ℂ) (x : J → ℂ)
    (test : ∀ (T : Finset qbar) (U : Finset J),
      ∃ (Ω : Type) (w : Ω → I → ℂ),
        (∀ s, ∃ G : Graph,
          (∀ a ∈ T, G.edge a.val a.val) ∧ (∀ j ∈ U, G.edge (x j) (x j)) ∧
          ∀ i, G.edge (v i) (w s i)) ∧
        ∀ (S : Finset I) (l : I → ℂ),
          (∀ s, ∑ i ∈ S, l i * w s i = 0) → ∀ i ∈ S, l i = 0) :
    LinearIndependent (constants x) v := by
  rw [linearIndependent_iff']
  intro S l hl
  obtain ⟨T,U,hu⟩ := finite_parameters l S
  obtain ⟨Ω,w,hG,h⟩ := test T U
  have e : ∑ i ∈ S, (l i).val * v i = 0 := hl
  have eq (s : Ω) : ∑ i ∈ S, (l i).val * w s i = 0 := by
    obtain ⟨G,ht,hx,hv⟩ := hG s
    apply G.frac.eq_zero
    rw [← e]
    have sum (V : Finset I) (hs : V ⊆ S) :
        G.frac.edge (∑ i ∈ V, (l i).val * v i) (∑ i ∈ V, (l i).val * w s i) := by
      classical
      induction V using Finset.induction_on with
      | empty => simpa using G.frac.zero
      | @insert i V hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact G.frac.add (G.frac.mul (hu G ht hx i (hs (Finset.mem_insert_self ..)))
          (G.to_frac (hv i))) (ih ((Finset.subset_insert _ _).trans hs))
    exact sum S (Finset.Subset.refl _)
  exact fun i hi => Subtype.ext (h S (fun j => (l j).val) eq i hi)



theorem integral_I : IsIntegral ℚ Complex.I := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact isIntegral_one.neg

theorem I_mem : Complex.I ∈ qbar := mem_algebraicClosure_iff.mpr integral_I.isAlgebraic

theorem pi_mem : (Real.pi : ℂ) ∈ tateField := by
  have hi : Complex.I ∈ tateField := tateField.algebraMap_mem ⟨_,I_mem⟩
  have ht : period ∈ tateField := IntermediateField.subset_adjoin _ _ ⟨(),rfl⟩
  have h2 : (2:ℂ) ∈ tateField := by simp
  have hp := tateField.div_mem (tateField.div_mem ht hi) h2
  rwa [period, mul_div_cancel_right₀ _ Complex.I_ne_zero, mul_div_cancel_left₀ _ two_ne_zero] at hp

theorem transcendental_pi (h : Transcendental qbar period) :
    Transcendental qbar (Real.pi : ℂ) := by
  intro hp
  have hi : IsAlgebraic qbar Complex.I := isAlgebraic_algebraMap (⟨_,I_mem⟩ : qbar)
  apply h
  have h2 : IsAlgebraic qbar (2:ℂ) := by
    simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := ℂ) (2 : qbar))
  exact (h2.mul hp).mul hi

theorem independent_powers {K : Type*} [Field K] [Algebra K ℂ]
    {z : ℂ} (ht : Transcendental K z) : LinearIndependent K fun n : ℕ => z^n := by
  have h := (Polynomial.basisMonomials K).linearIndependent.map'
    (Polynomial.aeval z).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  simpa [Function.comp_def] using h

theorem times_pi {v : I → ℂ} (h : LinearIndependent tateField v)
    (ht : Transcendental qbar period) :
    LinearIndependent qbar fun p : ℕ × I => (Real.pi : ℂ)^p.1 * v p.2 := by
  let z : tateField := ⟨_,pi_mem⟩
  have hl : LinearIndependent qbar (fun n : ℕ => z^n) := by
    apply LinearIndependent.of_comp tateField.val.toLinearMap
    simpa [Function.comp_def, z] using independent_powers (transcendental_pi ht)
  simpa [IntermediateField.smul_def, z] using linearIndependent_smul hl h

end TruthMines.Results.DeligneEulerSums
