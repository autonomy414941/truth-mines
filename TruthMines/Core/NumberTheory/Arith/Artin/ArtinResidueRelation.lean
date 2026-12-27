module

public import TruthMines.Core.NumberTheory.Arith.Artin.EulerInduction
public import TruthMines.Core.NumberTheory.Arith.Artin.ResidueDegreePolynomial

/-! # Residue degrees of genuine permutation-character relations -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Arith

open NumberField Polynomial Multiset
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem trivial_localPoly
    (v : FinPlace K) : (Artin.triv qbar (GK K)).localPoly v = 1-X := by
  unfold Artin.localPoly
  rw [Artin.eulerWith_of_acts _ _ _ _ 1 (by
    rw [Artin.acts_iff]
    simp)]
  rw [show (Artin.triv qbar (GK K)).invariants (inertiaGroup v) = ⊤ from by
    ext x
    rw [Artin.mem_invariants]
    simp]
  rw [finrank_top]
  change ((X + C (-(1:qbar))) ^ Module.finrank qbar qbar).reverse = _
  rw [Module.finrank_self,pow_one,Polynomial.reverse_add_C]
  have h1 : reverse (1 : qbar[X]) = 1 := by rw [← C_1,reverse_C]
  have hX : reverse (X : qbar[X]) = 1 := by rw [← mul_one X,reverse_X_mul,h1]
  simp [hX,sub_eq_add_neg]
  change (-(1 : qbar[X])) * X = -X
  exact neg_one_mul (X : qbar[X])

/-- The actual multiset of relative residue degrees at all finite places
above the specified base place, including ramified primes. -/
def residueDegrees {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L)
    (v : FinPlace K) : Multiset ℕ :=
  (Artin.above h v).val.map (fun w => w.relF (inc h))

theorem residueDegrees_positive {L : IntermediateField ℚ ℂ} [NumberField L]
    (h : K ≤ L) (v : FinPlace K) (n : ℕ) (hn : n ∈ residueDegrees h v) : 0<n := by
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hn
  exact FinPlace.relF_pos (inc h) w

/-- The true local Euler polynomial of the induced trivial representation
is the denominator polynomial of the actual residue-degree multiset. -/
theorem localPoly_trivialInd_residueDegrees {L : IntermediateField ℚ ℂ}
    [NumberField L] (h : K ≤ L) (v : FinPlace K) :
    ((Artin.triv qbar (GK L)).ind h).localPoly v =
      residueDegreePolynomial (F := qbar) (residueDegrees h v) := by
  rw [Artin.localPoly_ind]
  simp only [trivial_localPoly,Polynomial.sub_comp,Polynomial.one_comp,Polynomial.X_comp]
  unfold residueDegreePolynomial residueDegrees
  rw [Multiset.map_map]
  rfl

private theorem degreePolynomial_add (m n : Multiset ℕ) :
    residueDegreePolynomial (F := qbar) (m+n) =
      residueDegreePolynomial m * residueDegreePolynomial n := by
  simp [residueDegreePolynomial,Multiset.map_add,Multiset.prod_add]

private theorem degreePolynomial_sum {ι : Type*} (s : Finset ι) (m : ι → Multiset ℕ) :
    residueDegreePolynomial (F := qbar) (∑ i ∈ s,m i) =
      ∏ i ∈ s,residueDegreePolynomial (F := qbar) (m i) := by
  induction s using Finset.induction_on with
  | empty => simp [residueDegreePolynomial]
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,degreePolynomial_add,ih]

private theorem positive_sum {ι : Type*} (s : Finset ι) (m : ι → Multiset ℕ)
    (hm : ∀ i n, n ∈ m i → 0 < n) : ∀ n ∈ ∑ i ∈ s, m i, 0 < n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    intro n hn
    rw [Multiset.mem_add] at hn
    exact hn.elim (hm a n) (ih n)

/-- Actual finite-place residue-degree equality follows from an equality
of genuine induced trivial characters. No choice of Frobenius trace or
unramified hypothesis is needed. Multiplicities are represented by repeated
indices in the two finite families. -/
theorem residueDegrees_sum_eq_of_character_eq
    {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (L : ι → IntermediateField ℚ ℂ) (M : κ → IntermediateField ℚ ℂ)
    [∀ i, NumberField (L i)] [∀ j, NumberField (M j)]
    (hL : ∀ i, K ≤ L i) (hM : ∀ j, K ≤ M j)
    (h : (∑ i ∈ s, ((Artin.triv qbar (GK (L i))).ind (hL i)).character) =
      ∑ j ∈ t, ((Artin.triv qbar (GK (M j))).ind (hM j)).character)
    (v : FinPlace K) :
    (∑ i ∈ s,residueDegrees (hL i) v) = ∑ j ∈ t,residueDegrees (hM j) v := by
  let A := fun i => (Artin.triv qbar (GK (L i))).ind (hL i)
  let B := fun j => (Artin.triv qbar (GK (M j))).ind (hM j)
  have hc : (Artin.sumOver s A).character = (Artin.sumOver t B).character := by
    rw [Artin.character_sumOver,Artin.character_sumOver]
    exact h
  have hp := (Artin.isMultiplicative_localPoly v).congr hc
  rw [(Artin.isMultiplicative_localPoly v).sumOver,
    (Artin.isMultiplicative_localPoly v).sumOver] at hp
  apply residueDegreePolynomial_injective_positive (F := qbar)
  · exact positive_sum s (fun i => residueDegrees (hL i) v)
      (fun i n hn => residueDegrees_positive (hL i) v n hn)
  · exact positive_sum t (fun j => residueDegrees (hM j) v)
      (fun j n hn => residueDegrees_positive (hM j) v n hn)
  · rw [degreePolynomial_sum,degreePolynomial_sum]
    dsimp [A,B] at hp
    simpa only [localPoly_trivialInd_residueDegrees] using hp

end TruthMines.Core.NumberTheory.Arith
