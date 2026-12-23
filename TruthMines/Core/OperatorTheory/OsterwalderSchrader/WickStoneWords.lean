module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickStoneIdentification
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickWords

/-! # Imaginary-axis values of ordered correlations

The orthogonal projection is essential between arbitrary insertions: a time-zero
field can leave the positive-transfer support, even when the vacuum belongs to it.
Equality of bounded interpolations in the open tube extends to all boundary points
when their physical traces are continuous. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open Set ComplexTime
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A continuous boundary trace is already determined by the positive integer samples. -/
theorem closed_trace_unique {n : ℕ} {c : (Fin n → ℕ) → ℂ} {F G : (Fin n → ℂ) → ℂ}
    (hf : IsInterpolation c F) (hg : IsInterpolation c G) (hfc : ContinuousOn F (tube closedHalf n))
    (hgc : ContinuousOn G (tube closedHalf n)) : EqOn F G (tube closedHalf n) := by
  apply (interpolations_eqOn hf hg).of_subset_closure hfc hgc
  · intro z hz i
    exact show 0 ≤ (z i).re from (show 0 < (z i).re from hz i).le
  · have ep (D : Set ℂ) : tube D n = Set.univ.pi (fun _ : Fin n => D) := by
      ext z; simp [tube,Set.mem_pi]
    rw [ep,ep,closure_pi_set,show closure openHalf = closedHalf from Complex.closure_setOfPred_lt_re 0]

/-- Every imaginary-time ordered word equals the corresponding word in the unique
Stone group, projecting each inserted vector to the genuine support before evolution. -/
theorem wick_stone_word (T : H →L[ℂ] H) (U : AddChar ℝ (T.kerᗮ ≃ₗᵢ[ℂ] T.kerᗮ))
    (hu : IsSampledBoundary T U) (B : ℂ → H →L[ℂ] H) (hb : IsSupportedHolomorphicSemigroup B)
    (hs : ∀ n : ℕ, B ((n+1:ℕ):ℂ) = T^(n+1)) (Ω : H) (n : ℕ) (O : Fin n → H →L[ℂ] H)
    (t : Fin n → ℝ) :
    wordVector (fun z => B z) Ω n O (fun i => (t i:ℂ)*Complex.I) =
    wordVector (fun s x => (U s (T.kerᗮ.orthogonalProjectionOnto x) : H)) Ω n O t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change B ((t 0:ℂ)*Complex.I) (O 0 _) = (U (t 0) (T.kerᗮ.orthogonalProjectionOnto (O 0 _)):H)
    rw [← hu B hb hs]
    rw [ih (fun i => O i.succ) (fun i => t i.succ)]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
