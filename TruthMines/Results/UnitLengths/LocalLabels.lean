module

public import TruthMines.Results.UnitLengths.FiniteLogs
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic

/-!
# Single-embedding logarithms and their averages
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

def scalar (u : (𝓞 F)ˣ) (σ : F →+* ℂ_[p]) : ℂ_[p] := log (σ (unitVal u))

lemma scalar_sum (u : (𝓞 F)ˣ) : ∑ σ, scalar p u σ = 0 := by
  have hn (σ : F →+* ℂ_[p]) (_ : σ ∈ Finset.univ) : σ (unitVal u) ≠ 0 :=
    (map_ne_zero σ).mpr (unitVal_ne u)
  unfold scalar
  rw [← log_prod hn]
  rcases prod_images (K := ℂ_[p]) u with h | h
  · rw [h,log_one]
  · have he := log_pow (-1 : ℂ_[p]) 2
    rw [h]
    simp only [even_two.neg_pow,one_pow,log_one,Nat.cast_ofNat] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

namespace Envelope

variable {p} {E : IntermediateField ℚ ℂ_[p]} [NumberField E]
    (hF : normalClosure ℚ F ℂ_[p] ≤ E)

def localVector (u : (𝓞 F)ˣ) : (F →+* ℂ_[p]) → ℂ_[p] :=
  let _ := action hF
  block (decomp E) (scalar p u)

lemma localVector_sum (u : (𝓞 F)ˣ) : ∑ σ, localVector hF u σ = 0 := by
  let _ := action hF
  exact block_mass (decomp E) (scalar p u) (scalar_sum p u)

lemma localVector_mem (u : (𝓞 F)ˣ) (σ : F →+* ℂ_[p]) :
    localVector hF u σ ∈ Submodule.span ℚ (logs p) := by
  let _ := action hF
  refine Submodule.sum_mem _ (fun d _ => Submodule.subset_span ?_)
  exact ⟨(move hF d.val σ) (unitVal u),
    (map_ne_zero _).mpr (unitVal_ne u), NormLog.alg _ _,rfl⟩

lemma localVector_fixed (u : (𝓞 F)ˣ) (i : decomp E) (σ : F →+* ℂ_[p]) :
    localVector hF u (move hF i.val σ) = localVector hF u σ := by
  let _ := action hF
  exact block_fixed (decomp E) (scalar p u) i σ

lemma localVector_move (g : E ≃ₐ[ℚ] E) (r : decomp E → ℂ_[p] →ₗ[ℚ] ℂ_[p])
    (hr : ∀ i : decomp E, ∀ z : E, z ≠ 0 →
      r i (log (z : ℂ_[p])) = log ((i.val * g) z : ℂ_[p]))
    (u : (𝓞 F)ˣ) (f : ℂ_[p] →ₗ[ℚ] ℚ) (σ : F →+* ℂ_[p]) :
    (∑ i, f.comp (r i)) (localVector hF u σ) =
      ∑ i : decomp E, f (localVector hF u (move hF g (move hF i.val σ))) := by
  let _ := action hF
  refine translated_sum (decomp E) (scalar p u) f g (fun i => f.comp (r i)) ?_ σ
  intro i τ
  exact congrArg f (hr i _ ((map_ne_zero (up hF τ)).mpr (unitVal_ne u)))

end Envelope
end TruthMines.Results.UnitLengths
