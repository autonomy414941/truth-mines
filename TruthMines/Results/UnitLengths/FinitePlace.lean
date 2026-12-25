module

public import TruthMines.Results.UnitLengths.Recognition
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Regulators
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Theorems
import TruthMines.Core.NumberTheory.Arith.Local.CpEmb

/-!
# The local action on embeddings above a finite place

The decomposition group in the chosen normal envelope acts
transitively on the fiber of each place. Averaging over the group
thus recovers the local norm logarithm divided by the local degree.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths.Envelope

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {E : IntermediateField ℚ ℂ_[p]} (hE : normalClosure ℚ F ℂ_[p] ≤ E)

/-- The decomposition group at the given embedding of E. -/
def decomp (E : IntermediateField ℚ ℂ_[p]) : Subgroup (E ≃ₐ[ℚ] E) where
  carrier := {g | ∀ x : E, ‖(g x : ℂ_[p])‖ = ‖(x : ℂ_[p])‖}
  one_mem' := fun _ => rfl
  mul_mem' := fun {g k} hg hk x => (hg (k x)).trans (hk x)
  inv_mem' := fun {g} hg x => by
    simpa using (hg (g⁻¹ x)).symm

lemma move_decomp (δ : decomp E) (σ : F →+* ℂ_[p]) :
    PPlace.ofHom p (move hE δ.val σ) = PPlace.ofHom p σ := by
  apply (PPlace.ofHom_eq_iff _ _).mpr
  intro x
  rw [PPlace.abv_ofHom]
  exact δ.property (up hE σ x)

variable [Normal ℚ E]

open scoped Core.NumberTheory.Arith.Local in
lemma fiber_transitive {σ τ : F →+* ℂ_[p]} (h : PPlace.ofHom p σ = PPlace.ofHom p τ) :
    ∃ δ : decomp E, move hE δ.val σ = τ := by
  obtain ⟨g,hg⟩ := (Local.ofHom_cp_eq_iff σ τ).mp h
  let f := (MulSemiringAction.toRingHom (Local.GQp p) ℂ_[p] g).toRatAlgHom
  let δ := f.restrictNormal' E
  have he (x : E) : (δ x : ℂ_[p]) = g • (x : ℂ_[p]) :=
    f.restrictNormal_commutes E x
  have hd : δ ∈ decomp E := fun x => (congrArg (‖·‖) (he x)).trans (Local.norm_smul_cp g _)
  exact ⟨⟨δ,hd⟩, RingHom.ext fun x => (he (up hE σ x)).trans (hg x)⟩

private def permuteFiber (δ : decomp E) (v : PPlace F p) :
    Equiv.Perm (NormLog.Fiber v) where
  toFun σ := ⟨move hE δ.val σ.val, (move_decomp hE _ _).trans σ.property⟩
  invFun σ := ⟨move hE (δ⁻¹).val σ.val, (move_decomp hE _ _).trans σ.property⟩
  left_inv σ := by
    refine Subtype.ext ?_
    change move hE δ.val⁻¹ (move hE δ.val σ.val) = σ.val
    rw [← move_mul, inv_mul_cancel]
    rfl
  right_inv σ := by
    refine Subtype.ext ?_
    change move hE δ.val (move hE δ.val⁻¹ σ.val) = σ.val
    rw [← move_mul, mul_inv_cancel]
    rfl

variable [NumberField E]

lemma fiber_average {K : Type} [Field K] [CharZero K]
    (f : (F →+* ℂ_[p]) → K) (σ : F →+* ℂ_[p]) :
    ∑ δ : decomp E, f (move hE δ.val σ) =
      Fintype.card (decomp E) * ((∑ τ : NormLog.Fiber (PPlace.ofHom p σ), f τ.val) /
        ((PPlace.ofHom p σ).val.deg : K)) := by
  let v := PPlace.ofHom p σ
  let S (τ : F →+* ℂ_[p]) := ∑ δ : decomp E, f (move hE δ.val τ)
  have hc (τ : NormLog.Fiber v) : S τ.val = S σ := by
    obtain ⟨ε,hε⟩ := fiber_transitive hE τ.property.symm
    rw [← hε]
    refine (Finset.sum_congr rfl fun δ _ => congrArg f
      (move_mul hE δ.val ε.val σ).symm).trans ?_
    exact Equiv.sum_comp (Equiv.mulRight ε) (fun δ => f (move hE δ.val σ))
  have hs : (v.val.deg : K) * S σ =
      Fintype.card (decomp E) * (∑ τ : NormLog.Fiber v, f τ.val) := by
    calc
      _ = ∑ τ : NormLog.Fiber v, S τ.val := by
        rw [← v.card_fiber ℂ_[p], Nat.card_eq_fintype_card]
        simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NormLog.Fiber]
      _ = ∑ _ : decomp E, (∑ τ : NormLog.Fiber v, f τ.val) := by
        unfold S
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun δ _ => ?_
        exact Equiv.sum_comp (permuteFiber hE δ v) (fun τ => f τ.val)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change S σ = _ * ((∑ τ : NormLog.Fiber v, f τ.val) / (v.val.deg : K))
  rw [← mul_div_assoc, eq_div_iff (Nat.cast_ne_zero.mpr v.val.deg_pos.ne'), mul_comm]
  exact hs

end TruthMines.Results.UnitLengths.Envelope
