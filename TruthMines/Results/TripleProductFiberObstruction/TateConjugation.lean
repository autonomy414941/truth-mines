/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.NormTwist

/-!
# Conjugation in a ramified Tate factor

Work directly on the finite additive quotients defining the self-dual
Haar integrals. The additive character has torsion image. Conjugating
inverts it, so use the substitution w ↦ -w on each shell.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local
open Filter
open scoped ComplexConjugate

variable (E : Extension) [FiniteDimensional ℚ_[19] E]

private lemma haar_conj {Φ : E → ℂ} (h : IsBruhatSchwartz E Φ) :
    conj (haarIntegral E Φ) = haarIntegral E (fun x => conj (Φ x)) := by
  obtain ⟨a,b,h⟩ := h
  have hw : IsAdaptedWindow E (fun x => conj (Φ x)) a b := by
    refine ⟨h.1, ?_, ?_⟩
    · intro x hx
      dsimp only
      rw [h.2.1 _ hx, map_zero]
    · intro x y hy
      dsimp only
      rw [h.2.2 x y hy]
  rw [haarIntegral_eq_windowIntegral E h, haarIntegral_eq_windowIntegral E hw]
  unfold windowIntegral haarVol qHalf
  rw [map_mul, map_mul, Complex.conj_ofReal, map_zpow₀, Complex.conj_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro q _
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  rfl

variable {ψ : AddChar E ℂ} {θ : SmoothChar E}

omit [FiniteDimensional ℚ_[19] E] in
private lemma char_norm (hψ : IsLevelOneChar E ψ) (x : E) : ‖ψ x‖ = 1 := by
  have hp : ‖(19 : E)‖ < 1 := by simpa using norm_p_lt_one 19 E
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const ‖x‖
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  apply Complex.norm_eq_one_of_pow_eq_one (n := 19^n) _ (by positivity)
  rw [← AddChar.map_nsmul_eq_pow]
  apply hψ.1
  rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow]
  simpa using hn

private lemma conj_eval (hθ : ∀ t : Eˣ, ‖(θ.toHom t : ℂ)‖ = 1) (w : E) :
    conj ((θ⁻¹).evalM w) = θ.evalM w := by
  by_cases hw : w = 0
  · simp [hw,SmoothChar.evalM]
  let t := Units.mk0 w hw
  change conj ((θ⁻¹).evalM (t : E)) = θ.evalM (t : E)
  rw [SmoothChar.evalM_inv_unit,SmoothChar.evalM_unit,Units.val_inv_eq_inv_val,
    Complex.inv_eq_conj (hθ _),starRingEnd_self_apply]

private lemma conj_shell (m : ℤ) (w : E) : conj (indShell E m w) = indShell E m (-w) := by
  have h := indShell_mul_unit E m (-1) w
  rw [(ordInt_eq_zero_iff E (-1)).mpr (by simp), add_zero] at h
  have he : indShell E m (-w) = indShell E m w := by simpa using h
  rw [he]
  unfold indShell indCoset
  split_ifs <;> simp

public lemma integral_conj (hψ : IsLevelOneChar E ψ)
    (hθ : ∀ t : Eˣ, ‖(θ.toHom t : ℂ)‖ = 1) (m : ℤ) :
    conj (psiShellIntegral E ψ θ m) =
      (θ.toHom (-1) : ℂ) * psiShellIntegral E ψ θ⁻¹ m := by
  have h := isBruhatSchwartz_psiShell E ψ hψ θ⁻¹ m
  unfold psiShellIntegral
  rw [haar_conj E (isBruhatSchwartz_psiShell E ψ hψ θ m),
    ← (haarIntegral_neg E h).2, ← haarIntegral_const_mul E _ (haarIntegral_neg E h).1]
  congr 1
  funext w
  have hm := θ.evalM_mul ((-1 : Eˣ) : E) (-w)
  rw [θ.evalM_unit (-1 : Eˣ)] at hm
  have he : θ.evalM w = (θ.toHom (-1) : ℂ) * θ.evalM (-w) := by simpa using hm
  rw [map_mul,map_mul,conj_shell E,← Complex.inv_eq_conj (char_norm E hψ w),
    ← AddChar.map_neg_eq_inv,conj_eval E hθ, show (θ⁻¹)⁻¹ = θ from inv_inv θ, he]
  ring

end TruthMines.Results.TripleProductFiberObstruction
