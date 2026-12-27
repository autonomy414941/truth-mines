module

public import TruthMines.Results.RingSpinMoments.Parallel
public import TruthMines.Results.RingSpinMoments.Chiral
public import TruthMines.Results.RingSpinMoments.Opposite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Pass to one nonzero half of the limiting spinor without imposing chirality on the law. -/
@[expose] public noncomputable section
open Matrix PowerSeries
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def focus (τ : Bool) (a b : ℂ) : MatFn →ₗ[ℂ] FieldFn where
  toFun M := a^2 • M (sndSpin τ) (fstSpin τ) - b^2 • M (fstSpin τ) (sndSpin τ) +
    (a*b) • (M (sndSpin τ) (sndSpin τ) - M (fstSpin τ) (fstSpin τ))
  map_add' M N := by simp only [Matrix.add_apply, smul_add,smul_sub]; abel
  map_smul' c M := by
    simp only [Matrix.smul_apply, RingHom.id_apply, smul_sub,smul_add]
    simp_rw [smul_comm c]

lemma value_focus (τ : Bool) (a b : ℂ) (p : Point) (M : MatFn) :
    value p (focus τ a b M) = project τ a b (atPoint p M) := by
  simp [focus, project, atPoint_apply]

lemma coeff_focus (τ : Bool) (a b : ℂ) (n : Vec) (k : ℕ) (M : MatFn) :
    coeff k (jet n (focus τ a b M)) = project τ a b (term n k M) := by
  simp [focus, project, term_apply]

lemma project_vanish {M N : Mat} {v : Vec} (hM : M ∈ stab v) (hN : N ∈ stab v)
    (he : ∀ i j, N i j = -(parity i * parity j) * M i j) (τ : Bool) :
    project τ (v (fstSpin τ)) (v (sndSpin τ)) M = 0 := by
  have hw := stab_iff.mp ((stab v).sub_mem hM hN) (sndSpin τ) (fstSpin τ)
  cases τ <;>
    simp [wedge, project, fstSpin, sndSpin, mulVec, dotProduct, Fin.sum_univ_four,
      he, parity] at hw ⊢ <;>
    linear_combination hw / 2

lemma ParallelLine.chiral {A : Potential} (h : ParallelLine A) (hA : Reversal A) :
    ∃ (τ : Bool) (a b : ℂ), (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ n z : Vec, Null n → n ≠ 0 → z ⬝ᵥ n = 0 →
        jet n (focus τ a b (along A z)) = 0 := by
  obtain ⟨v,hv,hh⟩ := h.holonomy
  have ex : ∃ τ, v (fstSpin τ) ≠ 0 ∨ v (sndSpin τ) ≠ 0 := by
    by_contra! ne
    apply hv
    have e := ne true
    have f := ne false
    simp [fstSpin,sndSpin] at e f
    funext i
    fin_cases i <;> simp [e,f]
  obtain ⟨τ,hτ⟩ := ex
  refine ⟨τ,_,_,hτ,fun n z hn hi hz => ?_⟩
  have hn' : Null (-n) := by simpa [Null] using hn
  have hz' : z ⬝ᵥ (-n) = 0 := by simp [dotProduct_neg,hz]
  ext k
  rw [coeff_focus,map_zero]
  exact project_vanish (hh.screen hn hi hz k)
    (hh.screen hn' (neg_ne_zero.mpr hi) hz' k) (hA.entry n z k) τ

end Kelvin

end TruthMines.Results.RingSpinMoments
