/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartWordCumulants
public import TruthMines.Core.Probability.FreeProbability.ClassicalCumulantScaling

/-! # Exact multiannular permutation formula for Wishart trace cumulants

Opposite colored pairings of the doubled boundary are in bijection with
the ordinary color-preserving permutations on the word positions. Their
row and column cycle counts are the two exponents in the exact classical
cumulant formula of Mingo–Nica, Proposition 9.3.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory IncidenceAlgebra Filter Topology
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open scoped GaussianWick
open TruthMines.Core.Probability.FreeProbability
variable {α β ι : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β] [Fintype ι] [DecidableEq ι]

def PermColorRespect (σ : Perm α) (c : α→ι) : Prop := ∀ i,c i=c (σ i)

local instance (σ : Perm α) (c : α→ι) : Decidable (PermColorRespect σ c) := Classical.propDecidable _
local instance (δ σ : Perm α) : Decidable (PermConnected δ σ) := Classical.propDecidable _
local instance (P : FullPairing (α⊕α)) (γ : Perm (α⊕α)) : Decidable (WickConnected P γ) := Classical.propDecidable _

theorem permutationPairing_color (σ : Perm α) (c : α→ι) :
    colorRespect (permutationPairing σ) (c∘doubleProject) ↔ PermColorRespect σ c := by
  constructor
  · intro h i
    have he := h (.inr i)
    rw [permutationPairing_col] at he
    exact he
  · intro h i
    cases i with
    | inl a =>
      rw [permutationPairing_row]
      have he := h (σ.symm a)
      rw [Equiv.apply_symm_apply] at he
      exact he.symm
    | inr a => rw [permutationPairing_col]; exact h a

/-- Exchanging the factors in a product of permutations preserves the
actual cycle quotient via conjugation by the second factor. -/
def boundaryVertex_mulComm (δ σ : Perm α) : BoundaryVertex (δ*σ) ≃ BoundaryVertex (σ*δ) := by
  have hpow (k : ℕ) (i : α) : σ (((δ*σ)^k) i)=((σ*δ)^k) (σ i) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pow_succ',Perm.mul_apply,ih]
  have he (i j : α) : (δ*σ).SameCycle i j ↔ (σ*δ).SameCycle (σ i) (σ j) := by
    constructor
    · rintro h
      obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
      exact ⟨k,by rw [zpow_natCast,← hpow,hk]⟩
    · rintro h
      obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
      rw [← hpow] at hk
      exact ⟨k,by rw [zpow_natCast]; exact σ.injective hk⟩
  let q : BoundaryVertex (δ*σ)→BoundaryVertex (σ*δ) :=
    Quotient.lift (fun i=>boundaryVertex _ (σ i)) (fun i j h=>Quotient.sound ((he i j).mp h))
  refine Equiv.ofBijective q ⟨?_,?_⟩
  · intro i j
    refine Quotient.inductionOn₂ i j ?_
    intro a b hab
    exact Quotient.sound ((he a b).mpr (Quotient.exact hab))
  · intro i
    refine Quotient.inductionOn i ?_
    intro a
    exact ⟨boundaryVertex _ (σ.symm a),by change boundaryVertex _ (σ (σ.symm a))=boundaryVertex _ a; rw [Equiv.apply_symm_apply]⟩

def wishPermutationTerm (N M : ℕ) (δ σ : Perm α) : ℂ :=
  (N:ℂ)^Nat.card (BoundaryVertex (σ⁻¹*δ))*(M:ℂ)^Nat.card (BoundaryVertex σ)

theorem permutationPairing_wishTerm (N M : ℕ) (δ σ : Perm α) :
    wishPairTerm N M (permutationPairing σ) (doubleBoundary δ) (doubleBoundary_alternating δ)=
      wishPermutationTerm N M δ σ := by
  rw [wishPairTerm,dite_eq_left (permutationPairing_opposite σ),wishPermutationTerm,
    ← Nat.card_congr (permutationPairing_rowEquiv δ σ),← Nat.card_congr (permutationPairing_colEquiv δ σ),
    Nat.card_congr (boundaryVertex_mulComm δ σ⁻¹)]

theorem doubleWish_connectedSum (N M : ℕ) (δ : Perm α) (c : α→ι) :
    (∑ P : FullPairing (α⊕α),if WickConnected P (doubleBoundary δ) then
      (if colorRespect P (c∘doubleProject) then wishPairTerm N M P (doubleBoundary δ) (doubleBoundary_alternating δ) else 0) else 0)=
      ∑ σ : Perm α,if PermConnected δ σ ∧ PermColorRespect σ c then wishPermutationTerm N M δ σ else 0 := by
  classical
  let F (P : FullPairing (α⊕α)) : ℂ :=
    if WickConnected P (doubleBoundary δ) then
      (if colorRespect P (c∘doubleProject) then wishPairTerm N M P (doubleBoundary δ) (doubleBoundary_alternating δ) else 0) else 0
  calc
    _ = ∑ P : FullPairing (α⊕α),if OppositePairs P doubleSide then F P else 0 := by
      apply sum_congr rfl
      intro P _
      by_cases hp : OppositePairs P doubleSide
      · simp [F,hp]
      · simp [F,hp,wishPairTerm]
    _ = ∑ P : {P : FullPairing (α⊕α) // OppositePairs P doubleSide},F P.val := by
      rw [←sum_filter,Finset.sum_subtype (p:=fun P : FullPairing (α⊕α)=>OppositePairs P doubleSide) _ (by simp)]
    _ = _ := by
      symm
      apply Fintype.sum_equiv (oppositePairingEquiv (α:=α))
      intro σ
      change _=F (permutationPairing σ)
      unfold F
      simp_rw [permutationPairing_connected,permutationPairing_color,permutationPairing_wishTerm]
      by_cases h₁ : PermConnected δ σ <;> by_cases h₂ : PermColorRespect σ c <;> simp [h₁,h₂]

/-- Proposition 9.3 of Mingo–Nica, with ordinary unnormalized traces. -/
theorem wishWordJointCumulant_permutations (N M : ℕ) (n : β→ℕ) [Nonempty β]
    (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι) :
    wishWordJointCumulant N M n c=
      ((N:ℂ)⁻¹)^(∑ b,n b) *
        ∑ σ : Perm (WordPositions n),
          if PermConnected (wordBoundaryPerm n) σ ∧ PermColorRespect σ (wordBoundaryColor n c)
          then wishPermutationTerm N M (wordBoundaryPerm n) σ else 0 := by
  rw [wishWordJointCumulant_eq_polynomial N M n hn c]
  unfold wishWordPolynomial
  rw [classicalCumulant_scale,prod_pow_eq_pow_sum]
  congr 1
  unfold wishWordRawPolynomial
  have he := coloredWishBoundary_connectedCumulant N M (doubleWordBoundary n)
    (doubleBoundary_alternating (wordBoundaryPerm n)) (doubleWordLabel n)
    (doubleWordLabel_surj n hn) (doubleWordLabel_sameCycle n) (doubleWordColor n c)
  rw [he]
  exact doubleWish_connectedSum N M (wordBoundaryPerm n) (wordBoundaryColor n c)

/-- The actual joint classical cumulant of normalized Wishart trace
words, using the normalized traces inside every expectation. -/
def normalizedWishWordJointCumulant (N M : ℕ) (n : β→ℕ) (c : ∀ b,Fin (n b)→ι) : ℂ :=
  ∑ Q : Finpartition (univ : Finset β),mu ℂ Q ⊤ *
    ∏ B∈Q.parts,∫ z,∏ b∈B,(N:ℂ)⁻¹*(List.ofFn (fun i=>coloredWishMatrix N M z (c b i))).prod.trace
      ∂iidComplexGaussian (ι×(Fin N×Fin M))

theorem normalizedWishWordJointCumulant_eq (N M : ℕ) (n : β→ℕ) (c : ∀ b,Fin (n b)→ι) :
    normalizedWishWordJointCumulant N M n c=((N:ℂ)⁻¹)^Fintype.card β * wishWordJointCumulant N M n c := by
  have he (B : Finset β) :
      (∫ z,∏ b∈B,(N:ℂ)⁻¹*(List.ofFn (fun i=>coloredWishMatrix N M z (c b i))).prod.trace
        ∂iidComplexGaussian (ι×(Fin N×Fin M)))=
      ((N:ℂ)⁻¹)^B.card *
        (∫ z,∏ b∈B,(List.ofFn (fun i=>coloredWishMatrix N M z (c b i))).prod.trace
          ∂iidComplexGaussian (ι×(Fin N×Fin M))) := by
    simp_rw [prod_mul_distrib,prod_const,integral_const_mul]
  unfold normalizedWishWordJointCumulant wishWordJointCumulant
  rw [mul_sum]
  apply sum_congr rfl
  intro Q _
  simp_rw [he]
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,Q.sum_card_parts,card_univ]
  ring

/-- The exact formula in the normalized convention of Proposition 9.3. -/
theorem normalizedWishWordJointCumulant_permutations (N M : ℕ) (n : β→ℕ) [Nonempty β]
    (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι) :
    normalizedWishWordJointCumulant N M n c=
      ((N:ℂ)⁻¹)^(Fintype.card β+(∑ b,n b)) *
        ∑ σ : Perm (WordPositions n),
          if PermConnected (wordBoundaryPerm n) σ ∧ PermColorRespect σ (wordBoundaryColor n c)
          then wishPermutationTerm N M (wordBoundaryPerm n) σ else 0 := by
  rw [normalizedWishWordJointCumulant_eq,wishWordJointCumulant_permutations N M n hn c,
    ← mul_assoc,← pow_add]

end TruthMines.Core.Probability.GaussianWick.Wishart
