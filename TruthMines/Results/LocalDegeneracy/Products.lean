module

public import TruthMines.Results.LocalDegeneracy.Average

/-!
# Negative correlation for the factors of one penalty
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

namespace Law

variable {K : Type*} (L : Law K)

private theorem pair (f g : K → ℚ) (a b : ℚ)
    (exclusive : ∀ i, f i = a ∨ g i = b)
    (side : (a ≤ L.mean f ∧ b ≤ L.mean g) ∨ (L.mean f ≤ a ∧ L.mean g ≤ b)) :
    L.mean (fun i => f i * g i) ≤ L.mean f * L.mean g := by
  have eq (i) : f i * g i = a * g i + b * f i - a*b := by
    rcases exclusive i with h | h <;> rw [h] <;> ring
  simp_rw [eq]
  rw [L.sub, L.add, L.scale, L.scale, L.const]
  rcases side with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- Each factor only distinguishes the choice of its own color from all others.
For this product, the effects of choosing the various colors have a common sign. -/
theorem product (f : K → K → ℚ) (base top : K → ℚ)
    (nn : ∀ i c, 0 ≤ f i c) (bn : ∀ c, 0 ≤ base c)
    (off : ∀ i c, i ≠ c → f i c = base c)
    (side : (∀ i c, base c ≤ f i c) ∨ (∀ i c, f i c ≤ base c))
    (cap : ∀ c, L.mean (fun i => f i c) ≤ top c)
    (S : Finset K) :
    L.mean (fun i => ∏ c ∈ S, f i c) ≤ ∏ c ∈ S, top c := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert c S hc ih =>
    let g (i) := ∏ z ∈ S, f i z
    let b := ∏ z ∈ S, base z
    have exc (i) : f i c = base c ∨ g i = b := by
      by_cases e : i = c
      · subst i
        exact Or.inr (prod_congr rfl fun z hz => off c z (fun he => hc (he ▸ hz)))
      · exact Or.inl (off i c e)
    have joint : (base c ≤ L.mean (fun i => f i c) ∧ b ≤ L.mean g) ∨
        (L.mean (fun i => f i c) ≤ base c ∧ L.mean g ≤ b) := by
      rcases side with le | le
      · left
        refine ⟨(L.const _).ge.trans (L.mono fun i => le i c),
          (L.const b).ge.trans (L.mono fun i => ?_)⟩
        exact prod_le_prod₀ (fun z _ => bn z) (fun z _ => le i z)
      · right
        refine ⟨(L.mono fun i => le i c).trans (L.const _).le,
          le_trans (L.mono fun i => ?_) (L.const b).le⟩
        exact prod_le_prod₀ (fun z _ => nn i z) (fun z _ => le i z)
    simp only [prod_insert hc]
    exact (L.pair (fun i => f i c) g _ _ exc joint).trans
      (mul_le_mul (cap c) ih (L.nonneg fun i => prod_nonneg fun z _ => nn i z)
        ((L.nonneg fun i => nn i c).trans (cap c)))

end Law

end TruthMines.Results.LocalDegeneracy
