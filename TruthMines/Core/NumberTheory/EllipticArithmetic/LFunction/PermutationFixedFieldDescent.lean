module

public import TruthMines.Core.NumberTheory.Arith.Artin.ActualGaloisPermutation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.PermutationOrders
public import Mathlib.Data.Fintype.BigOperators

/-! # Central orders and meromorphic descent for relations of fixed fields

This is the fixed-field form of permutation Artin formalism: the
subgroups are subgroups of the actual finite Galois group and the
counting characters are those of the genuine coset actions. Only the
fields in the specified relation enter the continuation hypotheses.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField WeierstrassCurve
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open Filter Set Topology
open scoped Classical BigOperators

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (h : K≤L) [(GKrel K L).Normal]
  {G : Type*} [Group G]
  (e : letI := incAlg h; (L ≃ₐ[K] L) ≃* G)

/-- The permutation character of the genuine left coset action, valued in natural numbers. -/
def subgroupFixedCount (H : Subgroup G) (g : G) : ℕ :=
  Nat.card {x : G ⧸ H // g • x=x}

/-- A permutation relation of the actual Galois group gives an exact
central-order relation for the corresponding fixed fields. The two
nonnegative multiplicity families are the positive and negative
parts of an integral relation. -/
theorem fixedField_permutation_weightedOrder
    {ι : Type} [Fintype ι] (S : ι → Subgroup G)
    (F : ι → IntermediateField ℚ ℂ) [∀ i, NumberField (F i)]
    (hF : ∀ i,K≤F i)
    (hFix : ∀ i, GKrel K (F i) = (S i).comap (actualQuotient h e))
    (a b : ι → ℕ)
    (hrel : ∀ g : G, (∑ i,a i * subgroupFixedCount (S i) g) =
      ∑ i,b i * subgroupFixedCount (S i) g)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (M : ι → ℂ → ℂ) (hm : ∀ i, HasMeromorphicFieldLSeries (hF i) W (M i)) :
    (∑ i,(a i:ℤ)*fieldCentralOrder (hm i)) =
      ∑ i,(b i:ℤ)*fieldCentralOrder (hm i) := by
  apply fieldLSeries_permutation_weightedOrder F hF W M hm a b
  ext g
  have hc (i : ι) :
      ((Artin.triv qbar (GK (F i))).ind (hF i)).character g =
        (subgroupFixedCount (S i) (e (restrictRel h g)) : qbar) :=
    character_of_exact_fixedField h e (S i) (hF i) (hFix i) g
  simp only [Finset.sum_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,hc]
  exact_mod_cast hrel (e (restrictRel h g))

private theorem fieldLSeries_ne_zero_aux {F : IntermediateField ℚ ℂ} [NumberField F]
    (hF : K≤F) (W : WeierstrassCurve K) {z : ℂ} (hz : (3:ℝ)/2<z.re) :
    fieldLSeries hF W z ≠ 0 := by
  letI := incAlg hF
  exact weierstrassLSeries_ne_zero (W.baseChange F) hz

private theorem fieldLSeries_self (W : WeierstrassCurve K) (z : ℂ) :
    fieldLSeries (le_rfl : K≤K) W z = W.LSeries z := by
  letI := incAlg (le_rfl:K≤K)
  have he : W.baseChange K = W := by ext <;> rfl
  change (W.baseChange K).LSeries z = W.LSeries z
  rw [he]

/-- If an integral permutation relation expresses the trivial character
with coefficient one, meromorphic continuations of the actual fields
appearing on the other terms suffice to construct a meromorphic
continuation over the base. This is the analytic continuation argument
in Dokchitser, *Notes on the parity conjecture*, Proposition 4.2 and
Remark 4.3; no functional equation or central holomorphy is asserted. -/
theorem baseContinuation_of_fixedField_relation
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : ι → Subgroup G) (Q : κ → Subgroup G)
    (F : ι → IntermediateField ℚ ℂ) (J : κ → IntermediateField ℚ ℂ)
    [∀ i, NumberField (F i)] [∀ j, NumberField (J j)]
    (hF : ∀ i,K≤F i) (hJ : ∀ j,K≤J j)
    (hFP : ∀ i, GKrel K (F i) = (P i).comap (actualQuotient h e))
    (hJQ : ∀ j, GKrel K (J j) = (Q j).comap (actualQuotient h e))
    (hrel : ∀ g : G, (∑ i,subgroupFixedCount (P i) g) =
      1 + ∑ j,subgroupFixedCount (Q j) g)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (M : ι → ℂ → ℂ) (N : κ → ℂ → ℂ)
    (hM : ∀ i,HasMeromorphicFieldLSeries (hF i) W (M i))
    (hN : ∀ j,HasMeromorphicFieldLSeries (hJ j) W (N j)) :
    ∃ H, HasMeromorphicHasseWeilContinuation W H := by
  let E : Option κ → IntermediateField ℚ ℂ := fun j =>
    match j with
    | none => K
    | some j => J j
  letI (j : Option κ) : NumberField (E j) := by
    cases j with
    | none => exact inferInstanceAs (NumberField K)
    | some j => exact inferInstanceAs (NumberField (J j))
  have hE (j : Option κ) : K≤E j := by
    cases j with
    | none => exact le_rfl
    | some j => exact hJ j
  have hc : (∑ i ∈ (Finset.univ:Finset ι),((Artin.triv qbar (GK (F i))).ind (hF i)).character) =
      ∑ j ∈ (Finset.univ:Finset (Option κ)),((Artin.triv qbar (GK (E j))).ind (hE j)).character := by
    ext g
    simp only [Finset.sum_apply,Fintype.sum_option]
    have hp (i : ι) :
        ((Artin.triv qbar (GK (F i))).ind (hF i)).character g =
           (subgroupFixedCount (P i) (e (restrictRel h g)) : qbar) :=
      character_of_exact_fixedField h e (P i) (hF i) (hFP i) g
    have hq (j : κ) :
        ((Artin.triv qbar (GK (E (some j)))).ind (hE (some j))).character g =
           (subgroupFixedCount (Q j) (e (restrictRel h g)) : qbar) :=
      character_of_exact_fixedField h e (Q j) (hJ j) (hJQ j) g
    have h0 : ((Artin.triv qbar (GK (E none))).ind (hE none)).character g = 1 := by
      change ((Artin.triv qbar (GK K)).ind le_rfl).character g=1
      rw [Artin.character_ind_refl,Artin.character_triv]
      rfl
    simp only [hp,hq,h0]
    exact_mod_cast hrel (e (restrictRel h g))
  obtain ⟨_,_,_,U,_,_,hu,hunit,hfactor⟩ :=
    fieldLSeries_permutation_correction_general Finset.univ Finset.univ F E hF hE hc W
  let A : ℂ→ℂ := ∏ i,M i
  let B : ℂ→ℂ := ∏ j,N j
  have ha : Meromorphic A := fun z => MeromorphicAt.prod fun i _ => (hM i).1 z
  have hb : Meromorphic B := fun z => MeromorphicAt.prod fun j _ => (hN j).1 z
  refine ⟨A/(U*B),ha.div (hu.mul hb),?_⟩
  intro z hz
  have ha' : A z=∏ i,fieldLSeries (hF i) W z := by
    simp only [A,Finset.prod_apply]
    exact Finset.prod_congr rfl fun i _ => (hM i).2 z hz
  have hb' : B z=∏ j,fieldLSeries (hE (some j)) W z := by
    simp only [B,Finset.prod_apply]
    exact Finset.prod_congr rfl fun j _ => (hN j).2 z hz
  have hfactor' := hfactor z hz
  rw [Fintype.prod_option] at hfactor'
  change (∏ i,fieldLSeries (hF i) W z) =
    U z * (fieldLSeries (le_rfl:K≤K) W z * ∏ j,fieldLSeries (hE (some j)) W z) at hfactor'
  rw [fieldLSeries_self] at hfactor'
  change A z/(U z*B z)=W.LSeries z
  rw [ha',hb',hfactor']
  have hne : (∏ j,fieldLSeries (hE (some j)) W z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => fieldLSeries_ne_zero_aux (hE (some j)) W hz
  field_simp [(hunit z (by linarith)).2,hne]

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
