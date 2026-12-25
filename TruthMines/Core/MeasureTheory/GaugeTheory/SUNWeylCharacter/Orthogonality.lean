module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.SchurCharacter
public import Mathlib.Order.Preorder.Finite

/-! # Exact orthogonality of all normalized Weyl alternants

Strictly increasing nonnegative exponents with minimum zero provide
the determinant-one normalization of dominant weights. Laurent
character orthogonality on the actual torus distinguishes even weights
of different total degree, modulo the common exponent shift.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset MeasureTheory Classical
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open SUNWeylIntegration CompactHarmonic
variable {N : ℕ}

/-- Strictly ordered Weyl exponents, normalized by the determinant-one
common shift. For positive N these are the dominant SU(N) weights
written in reverse order and shifted by the staircase (0,1,...,N−1). -/
@[ext] structure AlternantIndex (N : ℕ) where
  exp : Fin N → ℕ
  strict : StrictMono exp
  normalized : ∀ i : Fin N, i.val = 0 → exp i = 0

def altExponent (k : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℤ :=
  k (σ⁻¹ i)

/-- Determinant expansion for all signed alternant exponents. -/
theorem alternant_expansion (k : Fin N → ℤ) :
    alternant k = ∑ σ : Equiv.Perm (Fin N), permSign σ • torusMonomial (altExponent k σ) := by
  ext t
  change (Matrix.of fun i j : Fin N => coord t i ^ k j).det = _
  rw [Matrix.det_apply']
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,torusMonomial_apply,
    permSign,altExponent,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  exact Fintype.prod_equiv σ _ _ (fun i => by simp)

private theorem altExponent_difference_const_iff (hN : 0<N)
    (k l : AlternantIndex N) (σ τ : Equiv.Perm (Fin N)) :
    (∃ c : ℤ, ∀ i, (-altExponent (fun j => (k.exp j : ℤ)) σ +
      altExponent (fun j => (l.exp j : ℤ)) τ) i = c) ↔ k=l ∧ σ=τ := by
  constructor
  · rintro ⟨c,hc⟩
    let i0 : Fin N := ⟨0,hN⟩
    have hs (i : Fin N) : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
    have ht (i : Fin N) : τ⁻¹ (τ i) = i := τ.symm_apply_apply i
    have h1 := hc (σ i0)
    have h2 := hc (τ i0)
    simp only [Pi.add_apply,Pi.neg_apply,altExponent,hs,ht,
      k.normalized i0 rfl,l.normalized i0 rfl,Nat.cast_zero,neg_zero,zero_add,add_zero] at h1 h2
    have hc0 : c=0 := by omega
    let e : Equiv.Perm (Fin N) := σ.trans τ⁻¹
    have he (i : Fin N) : l.exp (e i) = k.exp i := by
      have hi := hc (σ i)
      simp only [Pi.add_apply,Pi.neg_apply,altExponent,hs,hc0] at hi
      change l.exp (τ⁻¹ (σ i)) = k.exp i
      omega
    have hstrict : StrictMono e := by
      intro i j hij
      apply l.strict.lt_iff_lt.mp
      rw [he i,he j]
      exact k.strict hij
    have heq (i : Fin N) : e i = i := hstrict.apply_eq
    refine ⟨AlternantIndex.ext (funext fun i => ?_),Equiv.ext fun i => ?_⟩
    · simpa only [heq i] using (he i).symm
    · have h := congrArg τ (heq i)
      simpa [e] using h
  · rintro ⟨rfl,rfl⟩
    exact ⟨0,by simp⟩

private theorem alternant_product_expansion (k l : Fin N → ℤ) :
    star (alternant k) * alternant l =
      ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (permSign σ * permSign τ) • torusMonomial (-altExponent k σ + altExponent l τ) := by
  rw [alternant_expansion,alternant_expansion,star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  rw [star_smul,permSign_star,star_torusMonomial,torusMonomial_add]
  exact smul_mul_smul_comm _ _ _ _

/-- Complete normalized-alternant orthogonality under Haar probability
of the true diagonal subgroup. -/
theorem integral_alternant_pair (hN : 0<N) (k l : AlternantIndex N) :
    (∫ t, star (alternant (fun i => (k.exp i : ℤ)) t) *
      alternant (fun i => (l.exp i : ℤ)) t ∂torusHaar N) =
      if k=l then (N.factorial : ℂ) else 0 := by
  classical
  change (∫ t, (star (alternant (fun i => (k.exp i : ℤ))) *
    alternant (fun i => (l.exp i : ℤ))) t ∂torusHaar N) = _
  rw [alternant_product_expansion]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [integral_finsetSum]
  · calc
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N), if k=l ∧ σ=τ then (1:ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro τ _
          rw [integral_const_mul,integral_monomial hN,altExponent_difference_const_iff hN k l σ τ]
          by_cases h : k=l ∧ σ=τ
          · obtain ⟨hk,hσ⟩ := h
            subst l
            subst τ
            simp [permSign_square]
          · simp [h]
        · intro τ _
          exact (continuous_const.mul (torusMonomial _).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      _ = _ := by
        by_cases h : k=l <;> simp [h,Fintype.card_perm]
  · intro σ _
    apply integrable_finsetSum
    intro τ _
    exact (continuous_const.mul (torusMonomial _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The ordinary virtual Schur characters are an orthonormal family
for the actual normalized special-unitary Haar measure. -/
theorem schurCharacter_pair (hN : 0<N) (k l : AlternantIndex N) :
    characterPair (schurCharacter k.exp) (schurCharacter l.exp) =
      if k=l then (1:ℂ) else 0 := by
  classical
  have hc : IsCentral (schurCharacter k.exp * star (schurCharacter l.exp)) := by
    rw [isCentral_iff_conj_apply]
    intro g v
    simp only [ContinuousMap.mul_apply,ContinuousMap.star_apply,
      isCentral_iff_conj_apply.mp (schurCharacter_central k.exp) g v,
      isCentral_iff_conj_apply.mp (schurCharacter_central l.exp) g v]
  rw [characterPair,class_means_eq hN _ hc,torusMean_apply]
  have he (t : Torus N) :
      weylWeight N t * (schurCharacter k.exp * star (schurCharacter l.exp)) t.val =
        star (alternant (fun i => (l.exp i:ℤ)) t) * alternant (fun i => (k.exp i:ℤ)) t := by
    change star (vandermondeDet N t)*vandermondeDet N t *
      (schurCharacter k.exp t.val * star (schurCharacter l.exp t.val)) = _
    calc
      _ = star (vandermondeDet N t * schurCharacter l.exp t.val) *
          (vandermondeDet N t * schurCharacter k.exp t.val) := by
        rw [star_mul]
        ring
      _ = _ := by rw [schurCharacter_alternant hN,schurCharacter_alternant hN]
  simp_rw [he]
  rw [integral_alternant_pair hN l k]
  have hn : (N.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  by_cases h : k=l <;> simp [h,eq_comm,hn]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
