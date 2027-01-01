/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverMultiplicity

/-! # Exact decomposition of a coboundary-invariant sum

In every monopole fiber, the six flux coordinates parametrize exactly the
coboundary classes. No approximation or dropping of monopole loops occurs.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators

variable {A : Type*} [AddCommGroup A] {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

noncomputable instance [Finite A] : Fintype (B2 L A) := Fintype.ofFinite _
noncomputable instance [Finite A] : Fintype (B3 L A) := Fintype.ofFinite _

/-- A representative in each actual monopole fiber. The final sum is
independent of this choice by coboundary invariance and permutation of periods. -/
def monopoleRepresentative (m : B3 L A) : Plaquette4D L → A :=
  Classical.choose m.property

omit [∀ i, NeZero (L i)] in
theorem monopoleRepresentative_spec (m : B3 L A) :
    monopoleHom (monopoleRepresentative m) = m.1 :=
  Classical.choose_spec m.property

def monopoleRange (σ : Plaquette4D L → A) : B3 L A :=
  ⟨monopoleHom σ,⟨σ,rfl⟩⟩

def fiberEquiv (m : B3 L A) :
    (FluxLabel A × B2 L A) ≃ {σ : Plaquette4D L → A // monopoleRange σ = m} :=
  (monopoleFiberEquiv (monopoleRepresentative m)).trans
    (Equiv.subtypeEquivRight (fun σ => by
      rw [monopoleRepresentative_spec]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩))

/-- Parametrization of all plaquette fields by the actual monopole image,
a six-component period representative, and an actual coboundary. -/
def allFaceEquiv :
    (Σ _m : B3 L A, FluxLabel A × B2 L A) ≃ (Plaquette4D L → A) :=
  (Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv monopoleRange)

theorem allFaceEquiv_apply (m : B3 L A) (ω : FluxLabel A) (b : B2 L A) :
    allFaceEquiv ⟨m,(ω,b)⟩ = monopoleRepresentative m + (faceSector ω + b.1) := rfl

/-- The full sum, regrouped by monopole and flux, has the exact |B²| factor. -/
theorem sum_monopole_periods [Fintype A] (F : (Plaquette4D L → A) → ℝ)
    (hF : ∀ σ τ, F (σ + boundary τ) = F σ) :
    (∑ σ, F σ) =
      (Fintype.card A : ℝ) ^ (3 * Fintype.card (Site4D L) - 3) *
        ∑ m : B3 L A, ∑ ω : FluxLabel A, F (monopoleRepresentative m + faceSector ω) := by
  classical
  rw [← (allFaceEquiv (L:=L) (A:=A)).sum_comp F,Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,allFaceEquiv_apply]
  have h (m : B3 L A) (ω : FluxLabel A) (b : B2 L A) :
      F (monopoleRepresentative m + (faceSector ω + b.1)) =
        F (monopoleRepresentative m + faceSector ω) := by
    obtain ⟨τ,hτ⟩ := b.2
    change boundary τ = b.1 at hτ
    rw [← hτ,← add_assoc,hF]
  simp_rw [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : Fintype.card (B2 L A) = Fintype.card A ^ (3*Fintype.card (Site4D L)-3) := by
    rw [← Nat.card_eq_fintype_card,card_B2]
  simp_rw [hc,Nat.cast_pow,← Finset.mul_sum]

/-- The monopole-free sum, with precisely the six actual periods. -/
theorem sum_closed_periods [Fintype A] (F : (Plaquette4D L → A) → ℝ)
    (hF : ∀ σ τ, F (σ + boundary τ) = F σ) :
    (∑ σ : ClosedFace L A, F σ.1) =
      (Fintype.card A : ℝ) ^ (3 * Fintype.card (Site4D L) - 3) *
        ∑ ω : FluxLabel A, F (faceSector ω) := by
  classical
  rw [← (closedFaceEquiv (L:=L) (A:=A)).sum_comp (fun σ => F σ.1),
    Fintype.sum_prod_type]
  simp only [closedFaceEquiv_apply]
  have h (ω : FluxLabel A) (b : B2 L A) : F (faceSector ω + b.1) = F (faceSector ω) := by
    obtain ⟨τ,hτ⟩ := b.2
    change boundary τ = b.1 at hτ
    rw [← hτ,hF]
  simp_rw [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : Fintype.card (B2 L A) = Fintype.card A ^ (3*Fintype.card (Site4D L)-3) := by
    rw [← Nat.card_eq_fintype_card,card_B2]
  simp_rw [hc,Nat.cast_pow,← Finset.mul_sum]

end TruthMines.Results.YangMills4DMassGap.CenterCover
