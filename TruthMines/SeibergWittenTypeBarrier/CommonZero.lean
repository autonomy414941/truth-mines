import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Nullstellensatz

/-!
# Common zeros of few polynomials

Over an algebraically closed field, fewer than `n` polynomials in `n` variables that vanish at the
origin have another common zero. This is the affine dimension theorem at the origin.
-/

namespace TruthMines.SeibergWittenTypeBarrier

open MvPolynomial

variable {K σ : Type*} [Field K]

/-- Translation of the variables by `a`, as a ring automorphism. -/
noncomputable def translate (a : σ → K) : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (a i)) (aeval fun i => X i - C (a i))
    (by ext i; simp) (by ext i; simp)

theorem eval_translate (a x : σ → K) (f : MvPolynomial σ K) :
    eval x (translate a f) = eval (x + a) f := by
  have h : ((aeval x).comp (translate a).toAlgHom : MvPolynomial σ K →ₐ[K] K) = aeval (x + a) := by
    ext i; simp [translate]
  simpa [aeval_eq_eval] using congrArg (fun φ => φ f) h

variable [IsAlgClosed K] [Finite σ]

/-- The ideal of the origin has height equal to the number of variables. -/
theorem card_le_height_origin :
    (Nat.card σ : ℕ∞) ≤ (vanishingIdeal K ({0} : Set (σ → K))).height := by
  have key : ringKrullDim (MvPolynomial σ K) ≤
      ((vanishingIdeal K ({0} : Set (σ → K))).height : WithBot ℕ∞) := by
    rw [ringKrullDim_le_iff_isMaximal_height_le]
    intro M hM
    obtain ⟨a, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
    have h : (vanishingIdeal K ({a} : Set (σ → K))) =
        (vanishingIdeal K ({0} : Set (σ → K))).comap (translate a).toRingEquiv := by
      ext f
      have h1 : eval 0 (translate a f) = eval a f := by rw [eval_translate, zero_add]
      change f ∈ vanishingIdeal K ({a} : Set (σ → K)) ↔
        translate a f ∈ vanishingIdeal K ({0} : Set (σ → K))
      rw [mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff,
        aeval_eq_eval, aeval_eq_eval]
      exact (congrArg (· = 0) h1.symm).to_iff
    rw [h, RingEquiv.height_comap]
  rw [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add] at key
  exact_mod_cast key

/-- Fewer polynomials than variables, all vanishing at the origin, have a nonzero common zero. -/
theorem exists_common_zero_ne_zero (s : Finset (MvPolynomial σ K))
    (h0 : ∀ f ∈ s, eval 0 f = 0) (hs : s.card < Nat.card σ) :
    ∃ x : σ → K, x ≠ 0 ∧ ∀ f ∈ s, eval x f = 0 := by
  by_contra hne
  push Not at hne
  have hz : zeroLocus K (Ideal.span (s : Set (MvPolynomial σ K))) = {0} := by
    ext x
    rw [zeroLocus_span]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, aeval_eq_eval]
    constructor
    · intro hx
      by_contra hx0
      obtain ⟨f, hf, hfx⟩ := hne x hx0
      exact hfx (hx f hf)
    · rintro rfl f hf
      exact h0 f hf
  have hrad := vanishingIdeal_zeroLocus_eq_radical (K := K)
    (Ideal.span (s : Set (MvPolynomial σ K)))
  rw [hz] at hrad
  have hmax : (vanishingIdeal K ({0} : Set (σ → K))).IsMaximal :=
    isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨0, rfl⟩
  have hmin : vanishingIdeal K ({0} : Set (σ → K)) ∈
      (Ideal.span (s : Set (MvPolynomial σ K))).minimalPrimes := by
    refine ⟨⟨hmax.isPrime, hrad ▸ Ideal.le_radical⟩, fun q hq _ => ?_⟩
    rw [hrad]
    exact hq.1.radical_le_iff.mpr hq.2
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := (card_le_height_origin (K := K) (σ := σ)).trans h1
  exact absurd (by exact_mod_cast h2 : Nat.card σ ≤ s.card) (not_le.mpr hs)

end TruthMines.SeibergWittenTypeBarrier
