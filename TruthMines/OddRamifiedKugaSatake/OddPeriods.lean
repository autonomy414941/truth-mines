module

public import TruthMines.OddRamifiedKugaSatake.ExactEnd
public import TruthMines.OddRamifiedKugaSatake.Signature
public import TruthMines.OddRamifiedKugaSatake.SingleTensor
public import TruthMines.OddRamifiedKugaSatake.ComplexStructure
public import TruthMines.OddRamifiedKugaSatake.OddPrimes

/-!
# Odd-ramified K3-type periods and the exact tensor comparison

The nonembedding statement refers to the original transfer. On the
changed transfer one gets an injective isometry into three hyperbolic
planes and a negative line. The transport statement holds for every
admissible period on this same space, and the theorem produces periods
whose entire rational Hodge endomorphism algebra is the real quadratic
field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM CliffordAlgebra
open scoped QuadraticAlgebra

theorem changed_v₀ (u : ℚ) : changed (ternary u) v₀ = -4 := by
  rw [changed_ternary, twist_apply]
  norm_num [v₀]

theorem original_v₁ (u : ℚ) : original (ternary u) v₁ = -2 := by
  rw [original_ternary, transfer_apply]
  norm_num [v₁]

theorem negative_push {U : Type*} [AddCommGroup U] [Module ℝ U]
    {q r : QuadraticForm ℝ U} {P : Frame q} (h : P.NegativeComplement)
    (g : q.IsometryEquiv r) : (P.push g).NegativeComplement := by
  intro z hz hx hy
  have aux (x : U) : QuadraticMap.polar q x (g.symm z) = QuadraticMap.polar r (g x) z := by
    rw [QuadraticMap.polar, QuadraticMap.polar, ← g.map_app (x + g.symm z), map_add,
      g.apply_symm_apply, g.map_app, ← g.map_app (g.symm z), g.apply_symm_apply]
  have hn : g.symm z ≠ 0 := by
    intro he
    apply hz
    rw [← g.apply_symm_apply z, he, map_zero]
  rw [← g.apply_symm_apply z, g.map_app]
  exact h _ hn ((aux P.x).trans hx) ((aux P.y).trans hy)

theorem tensor_injective {U : Type*} [AddCommGroup U] [Module ℚ U]
    (q : QuadraticForm ℚ U) {e : U} (he : q e ≠ 0) :
    Function.Injective (Spin.kappa q e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x h
  have hv : Spin.kappa q e x 1 = 0 := DFunLike.congr_fun h 1
  have hi : ι q x * ι q e = 0 := by
    simpa using congrArg (fun c : even q => c.val) hv
  have hi' := congrArg (fun c => c * ι q e) hi
  change ι q x * ι q e * ι q e = 0 * ι q e at hi'
  rw [mul_assoc, ι_sq_scalar, ← Algebra.commutes, ← Algebra.smul_def, zero_mul] at hi'
  have hz := (smul_eq_zero.mp hi').resolve_left he
  by_contra hn
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  have eq := congrArg (contractLeft (Q := q) f) hz
  rw [contractLeft_ι, hf, map_one, map_zero] at eq
  exact one_ne_zero eq

/-- A single rational family with the prescribed odd local factors,
no rational Kummer embedding, exact real multiplication periods, and
rational transport of the standard tensor from the changed form. -/
theorem odd_periods (P : Finset ℕ) (hne : P.Nonempty)
    (hP : ∀ p ∈ P, Poles.Inert p) :
    ∃ u : ℚ, 0 < Spin.disc u ∧
      (∃ i : ternary u →qᵢ ambient ℚ, Function.Injective i) ∧
      (∀ m : ℚ, IsEmpty (original (ternary u) →qᵢ seven m)) ∧
      (∃ i : changed (ternary u) →qᵢ kummer ℚ, Function.Injective i) ∧
      (∀ p, ∀ hp : p ∈ P, letI : Fact p.Prime := ⟨(hP p hp).1⟩
        Nonempty (even (transfer (u : ℚ_[p])) ≃ₐ[ℚ_[p]]
          Spin.Block (2 * (1 + (u : ℚ_[p]))) × Spin.Block (2 * (1 + (u : ℚ_[p])))) ∧
        (∀ x : Spin.D (2 * (1 + (u : ℚ_[p]))), x ≠ 0 → IsUnit x)) ∧
      (∃ D : Period (ternary u), NoExtra D ∧
        ∀ L : Module.End ℚ Six, IsHodge D L ↔ ∃ c : E ℚ, L = fieldMap Six c) ∧
      Function.Injective (Spin.kappa (original (ternary u)) v₁) ∧
      Function.Injective (Spin.kappa (changed (ternary u)) v₀) ∧
      ∀ D : Period (ternary u), D.toFrame.NegativeComplement ∧ D.target.NegativeComplement ∧
        ∀ e : Six, (fun x c => Spin.kappa (original (ternary u)) e x c) ∈
          generated D.toFrame D.target v₀ := by
  obtain ⟨u, hd, hp, hi, _, _, hn, ht, hl⟩ := prescribed_arithmetic P hne hP
  have h₀ : changed (ternary u) v₀ ≠ 0 := by rw [changed_v₀]; norm_num
  have h₁ : original (ternary u) v₁ ≠ 0 := by rw [original_v₁]; norm_num
  obtain ⟨t, hs, ha⟩ := exists_slope (sigma_positive hp)
  refine ⟨u, hd, hi, hn, ht, hl, ⟨periodAt u t ha, no_extra ha hs, exact_endomorphisms ha hs⟩,
    tensor_injective _ h₁, tensor_injective _ h₀, fun D => ?_⟩
  have hx := period_index hp D.toFrame
  exact ⟨hx, negative_push hx (normalize (ternary u) Weights.principal), D.generated_by_one h₀⟩

end KS

end TruthMines.OddRamifiedKugaSatake
