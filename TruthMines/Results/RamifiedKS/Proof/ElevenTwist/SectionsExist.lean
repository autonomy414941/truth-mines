module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Many
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Supply
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Different
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.PartnerEmbedding
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.MovedGram
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Extension
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Detect

/-!
# Simultaneous sections with arbitrarily many odd obstruction primes

Every member has both integral realizations inside the same pair
of eight-spaces. The statement records no geometric algebraicity.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

theorem moving_injective (t n : ℕ) : Function.Injective (moving t n).mulVec := by
  intro x y h
  let m := Q (height t) (n^2*height t)
  have he := congrArg (fun z => m.adjugate *ᵥ ((moving t n)ᵀ * eight) *ᵥ z) h
  change m.adjugate *ᵥ ((moving t n)ᵀ * eight) *ᵥ (moving t n) *ᵥ x =
    m.adjugate *ᵥ ((moving t n)ᵀ * eight) *ᵥ (moving t n) *ᵥ y at he
  simp only [mulVec_mulVec,eight_gram] at he
  change (m.adjugate * m) *ᵥ x = (m.adjugate * m) *ᵥ y at he
  rw [Matrix.adjugate_mul,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec] at he
  funext i
  exact mul_left_cancel₀ (det_ne _ _ (height_pos t)) (congrFun he i)

theorem with_lifts {g : Sq 8} (e : Lifts g) :
    ∃ (b : Rect 20 8) (a₁ a₂ a₃ a₄ : Sq 20),
      Function.Injective b.mulVec ∧ bᵀ * k3 * b = g ∧
      FiniteLift b axis1 a₁ ∧ FiniteLift b axis2 a₂ ∧
      FiniteLift b axis3 a₃ ∧ FiniteLift b axis4 a₄ ∧
      (a₁*a₂*a₃*a₄*a₄)^10 = 1 ∧
      ∀ t n : ℕ, Function.Injective (b * moving t n).mulVec ∧
        (b * moving t n)ᵀ * k3 * (b * moving t n) = (moving t n)ᵀ * g * moving t n := by
  obtain ⟨b,a₁,a₂,a₃,a₄,hi,hg,h₁,h₂,h₃,h₄,hr⟩ := e
  refine ⟨b,a₁,a₂,a₃,a₄,hi,hg,h₁,h₂,h₃,h₄,hr,fun t n => ⟨?_,?_⟩⟩
  · intro x y h
    rw [← mulVec_mulVec,← mulVec_mulVec] at h
    exact moving_injective t n (hi h)
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ bᵀ,Matrix.mul_assoc _ (bᵀ * k3),hg]

def firstForm (t n : ℕ) := Q (height t) (n^2 * height t)
def secondForm (t n : ℕ) := R (height t) (n^2 * height t)

theorem sections_exist {S : Finset ℕ} (hs : Admissible S) :
    ∃ t : ℕ, ∃ f : ℕ → ℕ,
    (∀ i j, i ≠ j → ¬IsSquare (((firstForm t (f i)).det : ℚ) * ((firstForm t (f j)).det : ℚ))) ∧
    ∀ n, Function.Injective (moving t n).mulVec ∧ squareRoot * moving t n = moving t n * root ∧
      (moving t n)ᵀ * eight * moving t n = firstForm t n ∧
      (moving t n)ᵀ * scaled * moving t n = secondForm t n ∧
      Spin.Ramified 3 (coeff (height t)) (firstForm t n) ∧
      Spin.Ramified 11 66 (firstForm t n) ∧
      (∀ p ∈ S, ∀ [Fact (Nat.Prime p)], Spin.Ramified p (coeff (height t)) (firstForm t n)) ∧
      ∃ m : ℤ, 0 < m ∧ ∃ g : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ),
        Function.Injective g ∧ ∀ x, form ℚ (kummer m) (g x) = form ℚ (secondForm t n) x := by
  obtain ⟨t,hr,ht⟩ := unbounded hs
  refine ⟨t,parameter (height t), fun _ _ => different (height_pos t) hr,fun n => ?_⟩
  obtain ⟨h₃,h₁₁,he⟩ := ht n
  exact ⟨moving_injective t n,commutes t n,eight_gram t n,scaled_gram t n,h₃,h₁₁,he,
    kummer_embedding _ _ (height_pos t)⟩

end Pencil

end Bend

end

end TruthMines.ElevenTwist
