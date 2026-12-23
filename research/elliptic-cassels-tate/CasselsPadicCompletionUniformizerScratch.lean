import CasselsFiniteCompletionVerticalBaseScratch
import TruthMines.Core.NumberTheory.Arith.Local.Place

set_option autoImplicit false
noncomputable section

namespace CasselsPadicCompletionUniformizerScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence CasselsFiniteCompletionVerticalBaseScratch
open IsLocalRing

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
variable (ι : qbar →+* Qpbar p)
local notation "v" => finPlace K ι
local notation "B" => Place.Completion (Place.fin v)
local notation "F" => localField K ι

/-- The place uniformizer as an element of the actual pointed model's integer ring. -/
def localUniformizer (u : Bˣ) (hu : (v).ord u = 1) : integers F :=
  ⟨completionEquiv K ι u.val, by
    change ‖completionEquiv K ι u.val‖ ≤ 1
    exact (norm_completionEquiv K ι (show (pPlace K ι).place.Completion from u.val)).le.trans
      (norm_coe_le_one (liftCompletionUniformizer v u hu))⟩

theorem localUniformizer_irreducible (u : Bˣ) (hu : (v).ord u = 1) :
    Irreducible (localUniformizer ι u hu) := by
  let e := completionEquiv K ι
  let π := localUniformizer ι u hu
  let ξ := liftCompletionUniformizer v u hu
  have he (x : B) : ‖e x‖ = ‖x‖ := norm_completionEquiv K ι x
  have hπ : ‖(π : F)‖ = ‖(ξ : B)‖ := he u.val
  have hn : π ≠ 0 := by
    intro h
    apply u.ne_zero
    apply e.injective
    exact (congrArg (fun y : integers F => (y : F)) h).trans (map_zero e).symm
  apply IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hn
  ext x
  let z : integers B := ⟨e.symm x.val, by
    change ‖e.symm x.val‖ ≤ 1
    calc
      _ = ‖e (e.symm x.val)‖ := (he (e.symm x.val)).symm
      _ = ‖x.val‖ := congrArg norm (e.apply_symm_apply x.val)
      _ ≤ 1 := norm_coe_le_one x⟩
  have hz : ‖(z : B)‖ = ‖(x : F)‖ := (he _).symm.trans
    (congrArg norm (e.apply_symm_apply x.val))
  have h : z ∈ maximalIdeal (integers B) ↔ z ∈ Ideal.span {ξ} :=
    Iff.of_eq (congrArg (fun I : Ideal (integers B) => z ∈ I)
      (completion_maximalIdeal_eq_span v u hu))
  rw [mem_maximalIdeal_iff_norm,mem_span_iff_norm_le] at h ⊢
  change ‖(z : B)‖ < 1 ↔ ‖(z : B)‖ ≤ ‖(ξ : B)‖ at h
  change ‖(x : F)‖ < 1 ↔ ‖(x : F)‖ ≤ ‖(π : F)‖
  rwa [← hz,hπ]

#print axioms localUniformizer_irreducible

end CasselsPadicCompletionUniformizerScratch
