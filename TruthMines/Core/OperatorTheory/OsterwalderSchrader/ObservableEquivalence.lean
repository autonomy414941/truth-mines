module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableSupport

/-! # Unitary identification of observable dynamics from consecutive Euclidean samples -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableReconstruction

variable {F H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (T : H →L[ℂ] H) (π : F → H →L[ℂ] H) (Ω : H)
  (V : K →L[ℂ] K) (ρ : F → K →L[ℂ] K) (Ξ : K)

private theorem unsandwich (hT : IsSelfAdjoint T) (hΩ : T Ω = Ω)
    (hV : IsSelfAdjoint V) (hΞ : V Ξ = Ξ)
    (U : sector (regular T π) Ω ≃ₗᵢ[ℂ] sector (regular V ρ) Ξ)
    (hs : ∀ x, U (letter (regular T π) Ω none x) = letter (regular V ρ) Ξ none (U x))
    (f : F) (hf : ∀ x, U (letter (regular T π) Ω (some f) x) = letter (regular V ρ) Ξ (some f) (U x)) :
    ∀ x, U (compress (sector (regular T π) Ω) (π f) x) =
      compress (sector (regular V ρ) Ξ) (ρ f) (U x) := by
  let L := letter (regular T π) Ω none
  let M := letter (regular V ρ) Ξ none
  let A := compress (sector (regular T π) Ω) (π f)
  let C := compress (sector (regular V ρ) Ξ) (ρ f)
  have hm (x) : U (A (L x)) = C (U (L x)) := by
    apply step_injective V ρ Ξ hV hΞ
    calc
      M (U (A (L x))) = U (L (A (L x))) := (hs _).symm
      _ = U (letter (regular T π) Ω (some f) x) := congrArg U (step_compress_step T π Ω hT f x)
      _ = letter (regular V ρ) Ξ (some f) (U x) := hf x
      _ = M (C (M (U x))) := (step_compress_step V ρ Ξ hV f (U x)).symm
      _ = M (C (U (L x))) := congrArg (fun v => M (C v)) (hs x).symm
  intro x
  exact (step_dense T π Ω hT hΩ).induction_on (p:=fun y => U (A y) = C (U y)) x
    (isClosed_eq (U.continuous.comp A.continuous) (C.continuous.comp U.continuous)) hm

private theorem resandwich (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V)
    (U : sector (regular T π) Ω ≃ₗᵢ[ℂ] sector (regular V ρ) Ξ)
    (hU : Intertwines T π Ω V ρ Ξ U) (f : F) (x) :
    U (letter (regular T π) Ω (some f) x) = letter (regular V ρ) Ξ (some f) (U x) := by
  let A := compress (sector (regular T π) Ω) (π f)
  let C := compress (sector (regular V ρ) Ξ) (ρ f)
  let M := letter (regular V ρ) Ξ none
  let L := letter (regular T π) Ω none
  calc
    _ = U (L (A (L x))) := congrArg U (step_compress_step T π Ω hT f x).symm
    _ = M (U (A (L x))) := hU.2.1 _
    _ = M (C (U (L x))) := congrArg M (hU.2.2 f _)
    _ = M (C (M (U x))) := congrArg (fun v => M (C v)) (hU.2.1 x)
    _ = _ := step_compress_step V ρ Ξ hV f (U x)

/-- Consecutive Euclidean field moments suffice to specify uniquely the
unitary equivalence of vacua, transfers, and all unregularized compressed fields.
Self-adjoint transfers may have kernels on their ambient spaces. -/
theorem unitary_of_consecutive_samples [One F] [Star F]
    (hT : IsSelfAdjoint T) (hΩ : T Ω = Ω) (hV : IsSelfAdjoint V) (hΞ : V Ξ = Ξ)
    (hπ1 : π 1 = 1) (hρ1 : ρ 1 = 1) (hπ : ∀ f, π (star f) = star (π f))
    (hρ : ∀ f, ρ (star f) = star (ρ f)) (hm : ConsecutiveAgree T π Ω V ρ Ξ) :
    ∃! U : sector (regular T π) Ω ≃ₗᵢ[ℂ] sector (regular V ρ) Ξ,
      Intertwines T π Ω V ρ Ξ U := by
  have hh (w) : inner ℂ Ω (word (regular T π) Ω w) = inner ℂ Ξ (word (regular V ρ) Ξ w) :=
    (congrArg (inner ℂ Ω) (regular_word T π hπ1 Ω w)).trans
      ((hm (expand w)).trans (congrArg (inner ℂ Ξ) (regular_word V ρ hρ1 Ξ w)).symm)
  obtain ⟨U,hU,hu⟩ := unitary_of_word_moments (Option.map star)
    (regular T π) Ω (regular V ρ) Ξ (regular_star T hT π hπ) (regular_star V hV ρ hρ) hh
  refine ⟨U,⟨hU.1,hU.2 none,fun f => unsandwich T π Ω V ρ Ξ hT hΩ hV hΞ U
    (hU.2 none) f (hU.2 (some f))⟩,?_⟩
  intro W hW
  apply hu W
  refine ⟨hW.1,?_⟩
  intro i x
  cases i with
  | none => exact hW.2.1 x
  | some f => exact resandwich T π Ω V ρ Ξ hT hV W hW f x

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableReconstruction
