module

public import TruthMines.Results.UnitLengths.LocalLength
public import TruthMines.Results.UnitLengths.Cyclotomic
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Exp

/-!
# Nonvanishing of the projected trace form in prime degree

A vanishing length kills each local average by specialization. A single
proper fiber then suffices, via all its translates, to kill every
individual logarithm. A global unit in the kernel is torsion.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

lemma torsion_of_scalar_zero {u : (𝓞 F)ˣ} (σ : F →+* ℂ_[p])
    (h : scalar p u σ = 0) : IsOfFinOrder u := by
  obtain ⟨m,hm,z,hz⟩ := (log_eq_zero ((map_ne_zero σ).mpr (unitVal_ne u))).mp h
  have he : unitVal u ^ m = (p : F)^z := by
    apply σ.injective
    rw [map_pow,map_zpow₀,map_natCast,hz]
  have hc (τ : F →+* ℂ_[p]) : τ (unitVal u)^m = σ (unitVal u)^m := by
    rw [← map_pow,he,map_zpow₀,map_natCast,hz]
  let d := Fintype.card (F →+* ℂ_[p])
  have hd : 0 < d := Fintype.card_pos
  have ht : σ (unitVal u) ^ (m*d) = (∏ τ : F →+* ℂ_[p], τ (unitVal u))^m := by
    rw [pow_mul, ← Finset.prod_pow]
    simp only [hc,Finset.prod_const,Finset.card_univ,d]
  have ht' : unitVal u ^ (m*d*2) = 1 := by
    apply σ.injective
    rw [map_pow,map_one,pow_mul,ht,← pow_mul,mul_comm m,pow_mul]
    rcases prod_images (K := ℂ_[p]) u with h | h <;> simp [h]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m*d*2,by positivity,?_⟩
  apply Units.ext
  apply RingOfIntegers.ext
  simpa [unitVal] using ht'

namespace Envelope

variable {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
    (hF : normalClosure ℚ F ℂ_[p] ≤ E)

lemma vector_zero {u : (𝓞 F)ˣ} (h : localLengthSq p u = 0) :
    localVector hF u = 0 := by
  funext σ
  by_contra hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  have he := free_padic.squares (localVector hF u) (fun _ : Fin 0 => 0)
    (localVector_mem hF u) (fun _ => Submodule.zero_mem _)
    (by rw [localVector_squares,h]; simp) f
  simp only [dotProduct, Fintype.sum_empty] at he
  exact hf (congrFun (dotProduct_self_eq_zero.mp he) σ)

lemma fiber_nonempty (v : PPlace F p) : Nonempty (NormLog.Fiber v) := by
  apply Fintype.card_pos_iff.mp
  rw [← Nat.card_eq_fintype_card,v.card_fiber ℂ_[p]]
  exact v.val.deg_pos

include hF in
lemma torsion_of_fiber (hdeg : (Module.finrank ℚ F).Prime)
    (u : (𝓞 F)ˣ) (v w : PPlace F p) (hvw : v ≠ w)
    (h : ∑ τ : NormLog.Fiber v, scalar p u τ.val = 0) : IsOfFinOrder u := by
  have : Fact (Module.finrank ℚ F).Prime := ⟨hdeg⟩
  let _ := action hF
  have := transitive hF
  let S := Finset.univ.filter (fun σ : F →+* ℂ_[p] => PPlace.ofHom p σ = v)
  have he (σ) : σ ∈ S ↔ PPlace.ofHom p σ = v := by simp [S]
  obtain ⟨σ⟩ := fiber_nonempty v
  obtain ⟨τ⟩ := fiber_nonempty w
  have hz : ∑ x ∈ S, scalar p u x = 0 :=
    (Finset.sum_subtype S he (scalar p u)).trans h
  apply torsion_of_scalar_zero σ.val
  refine congrFun (subset_detects (E ≃ₐ[ℚ] E) (Embeddings.card F ℂ_[p]) (scalar p u)
    (scalar_sum p u) S ⟨_,(he _).mpr σ.property⟩ τ.val
    (fun ht => hvw (((he _).mp ht).symm.trans τ.property)) ?_) σ.val
  intro g
  obtain ⟨r,hr⟩ := conjugate_log g
  rw [← map_zero r,← hz,map_sum]
  exact Finset.sum_congr rfl fun ρ _ => (hr _ ((map_ne_zero (up hF ρ)).mpr (unitVal_ne u))).symm

end Envelope

open Envelope

theorem local_nonzero_proof (hF : (Module.finrank ℚ F).Prime) (u : (𝓞 F)ˣ)
    (hu : ¬ IsOfFinOrder u) (hs : Nontrivial (PrimeAbove F p)) : localLengthSq p u ≠ 0 := by
  intro h
  obtain ⟨E,hE,hN,h₁,_⟩ := common F F ℂ_[p]
  obtain ⟨v,w,hvw⟩ := (primeAboveEquiv F p).nontrivial.exists_pair_ne
  obtain ⟨σ⟩ := fiber_nonempty v
  apply hu
  apply torsion_of_fiber h₁ hF u v w hvw
  have he := congrFun (vector_zero h₁ h) σ.val
  rw [localVector_eq h₁ u v σ,NormLog.sum_fiber] at he
  have hd : (v.val.deg : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr v.val.deg_pos.ne'
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).resolve_right hd

end TruthMines.Results.UnitLengths
