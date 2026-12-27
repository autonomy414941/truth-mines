/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.InteriorMoments

/-!
# No loss of cancellation inside every box
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

variable {v} {P : Parameters} {α : Satake} {W : Functions v} {ξ : Scale v}
  {f : Section v} {s : Label} {n : ℤ}

public lemma common_phase {ι : Type} (S : Finset ι) (F : ι → ℂ) (r : ι → ℤ)
    (he : ∀ i ∈ S, ∀ j ∈ S, q v ^ r i * F i = q v ^ r j * F j) :
    ∑ i ∈ S, ‖F i‖ = ‖∑ i ∈ S, F i‖ := by
  by_cases hs : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨j,hj⟩ := hs
  let z := q v ^ r j * F j
  let a := fun i => fieldSize v ^ (-r i)
  have h (i) (hi : i ∈ S) : F i = (a i : ℂ) * z := by
    unfold a z
    rw [Complex.ofReal_zpow,field_complex,zpow_neg,← he _ hi _ hj,
      inv_mul_cancel_left₀ (zpow_ne_zero _ (q_ne_zero v))]
  have ha (i) : 0 ≤ a i := (zpow_pos (field_pos v) _).le
  rw [sum_congr rfl (fun i hi => congrArg norm (h i hi)),sum_congr rfl h,
    ← sum_mul,← Complex.ofReal_sum,norm_mul,Complex.norm_of_nonneg (sum_nonneg fun i _ => ha i),
    sum_mul]
  exact sum_congr rfl fun i _ => by rw [norm_mul,Complex.norm_of_nonneg (ha i)]

public lemma interior_packet
    (hc : P.cone (rootQ v)) (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹)
    (hw : unramified v ξ α W) (hf : Admissible f) (hn : lower s ≤ n)
    (hint : ∀ x ∈ members s, n < upperBound x) :
    ∑ j ∈ packet s n, ‖zeta v ξ (project v f) P α W j‖ ≤
      ∑ j ∈ packet s n, ‖zeta v ξ f P α W j‖ := by
  have he : (∑ j ∈ packet s n, zeta v ξ (project v f) P α W j) =
      ∑ j ∈ packet s n, zeta v ξ f P α W j := by
    rw [zeta_packet hc hD hw _ hn,zeta_packet hc hD hw _ hn,projection_observations hf ξ s n hn]
  apply le_trans _ (norm_sum_le _ _)
  rw [← he,sum_packet,sum_packet]
  apply le_of_eq
  apply common_phase (v := v) _ _ upperBound
  intro x hx y hy
  rw [zeta_frequency hc hD hw _ hx hn,zeta_frequency hc hD hw _ hy hn,
    mul_left_comm,mul_left_comm (q v ^ upperBound y)]
  have h₁ := mem_members.mp hx
  have h₂ := mem_members.mp hy
  exact congrArg (spectrum v P W s n * ·) (scaled_observation (averageOf v f) ξ h₁.1 h₂.1
    (h₁.2.trans h₂.2.symm) (by rwa [h₁.2]) (hint x hx) (hint y hy))

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
