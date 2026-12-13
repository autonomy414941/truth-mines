-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- JetCount.SharedFactors, JetCount.FrameSubstitution.
module

public import TruthMines.Core.NumberTheory.ABC.Witt.Defs
public import Mathlib.Computability.Partrec
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TruthMines.Core.NumberTheory.ABC.Witt.Bounds

@[expose] public section
noncomputable section
namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open TruthMines.Core.NumberTheory.ABC.Witt MvPolynomial

section
variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]

/-- Pullback to a frame by its matrix. -/
def pull (m : Matrix α α (W p s R)) :
    WP α s R →ₐ[R] WP α s R :=
  waeval <| (m.map (W.map C)).mulVec wx

/-- Degree and simultaneous divisibility. Use patterns `r` with `0 ≤ r j ≤ E`.
We count the powers of a shared factor's base, allowing also a perturbation
charged `E+s` times slot weight. Thus truncating in perturbation slots through
weight `ρ D` we retain at least
`((|r|-1)/n - |r|/E) * D` powers: `eq:witt-order`. -/
structure IsTarget [DecidableEq α] [NeZero s] (E : ℕ)
    (M : β → (Matrix α α (W p s R))ˣ) (ρ D : ℝ)
    (f : WP α s R) : Prop where
  deg : Deg (wt p) D f
  order (b : β) (r : α → ℕ) (hr : ∀ j, r j ≤ E)
    {σ : Type} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial σ R))
    (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G))
    (hΔ : ∀ j, WLow w (E + s) (Δ j)) :
    let t : ℝ := ↑(∑ j, r j)
    Low w (((t - 1) / Fintype.card α - t / E + (E + s) * ρ) * D)
      (waeval (fun j => G ^ r j * Y j + Δ j) (pull (M b).val f))

end

open Filter

/-- Avoiding `P` suffices for targeting nonvanishing,
at all scales divisible by the prescribed `T₀`. -/
def Avoids {s p : ℕ} [NeZero s] [Fact p.Prime] {α β : Type}
    [Fintype α] [DecidableEq α] (E T₀ : ℕ)
    (M : β → (Matrix α α (W p s (ZMod p)))ˣ) (ρ : ℝ)
    (P : MvPolynomial α (ZMod p)) : Prop :=
  ∀ x : α → W p s (ZMod p), eval (W.base ∘ x) P ≠ 0 →
    ∀ T : ℕ, T₀ ∣ T →
      ∃ f, IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f ∧ waeval x f ≠ 0

/-- Version of `lem:witt`. -/
def WittPolynomialBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Nontrivial α] [Fintype β],
    let d := deg (Fintype.card α) (Fintype.card β)
    Computable d ∧ ∀ E : ℕ, 10 * Fintype.card α ≤ E →
      ∃ s T₀ : ℕ, ∃ ρ : ℝ,
        10 ^ 6 ≤ s ∧ 0 < T₀ ∧ 0 < ρ ∧ ρ ≤ 1 / (10 * E) ∧
          ∀ [NeZero s], ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
          (M : β → (Matrix α α (W p s (ZMod p)))ˣ),
            ∃ P : MvPolynomial α (ZMod p),
              P ≠ 0 ∧ P.IsHomogeneous (d E) ∧ Avoids E T₀ M ρ P

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

public section
noncomputable section
namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open TruthMines.Core.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime]
  {α R : Type} [Fintype α] [CommRing R]

lemma waeval_pull {A : Type*} [CommRing A] [Algebra R A]
    (x : α → W p s A) (m : Matrix α α (W p s R)) (f : WP α s R) :
    waeval x (pull m f) = waeval ((m.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]

lemma deg_pull (m : Matrix α α (W p s R)) {d : ℝ} {f : WP α s R}
    (hf : Deg (wt p) d f) : Deg (wt p) d (pull m f) := by
  refine hf.waeval_wt fun i => ?_
  rw [← zero_add (1 : ℝ)]
  exact WDeg.sum fun _ _ => WDeg.map_C.mul WDeg.wx

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
