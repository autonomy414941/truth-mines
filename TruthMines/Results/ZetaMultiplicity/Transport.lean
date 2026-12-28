module

public import TruthMines.Results.ZetaMultiplicity.RelativeOrders
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.Galois
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-!
# Transport from an action by field automorphisms

The fixed field of the given group need not be the rational field.
We realize the resulting extension as a pair of subfields of ℂ and
identify the zeta orders of the top fields.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Artin NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open Filter Set Topology

namespace TruthMines.ZetaMultiplicity

variable {M L : Type} [Field M] [Field L] [NumberField M] [NumberField L]

theorem zetaOrder_congr (e : L ≃+* M) : zetaOrder L = zetaOrder M := by
  let := Thesis.assemblyStepLTheory.{0}
  have he : (1 : Hecke L).L ∅ = (1 : Hecke M).L ∅ := by
    refine Thesis.meroNF_ext (x := 2) (fun s _ => Hecke.L_meromorphicNFAt _ _ s)
      (fun s _ => Hecke.L_meromorphicNFAt _ _ s) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num)))] with s hs
    rw [trivialL_eq_dedekindZeta L hs, trivialL_eq_dedekindZeta M hs, Dedekind.transport e]
  funext s
  rw [zetaOrder, zetaOrder, he]

theorem field_quotient {G : Type} [Group G] (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    ∃ (K L : IntermediateField ℚ ℂ) (_ : NumberField K) (_ : NumberField L)
      (π : GK K →* G), K ≤ L ∧ Function.Surjective π ∧ π.ker = GKrel K L ∧
        ∃ a : L ≃+* M, ∀ (g : GK K) (x : L),
          (g : GQ) (inclAlg L x) = inclAlg L x ↔ ρ (π g) (a x) = a x := by
  let F := IntermediateField.fixedField ρ.range
  let a : G ≃* Gal(M/F) := (MonoidHom.ofInjective hρ).trans
    (IntermediateField.subgroupEquivAlgEquiv ρ.range)
  have : IsGalois F M := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [show Module.finrank F M = Nat.card ρ.range from
      IntermediateField.finrank_fixedField_eq_card ρ.range]
    exact Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv ρ.range).symm.toEquiv
  obtain ⟨K, L, e, iK, iL, hg, ⟨b⟩⟩ := exists_square F M
  let := incAlg e
  have : (GKrel K L).Normal := (normal_GKrel_iff e).mpr hg
  let c := b.gal.trans a.symm
  refine ⟨K, L, iK, iL, c.toMonoidHom.comp (restrictRel e), e,
    c.surjective.comp (restrictRel_surjective e),
    (MonoidHom.ker_comp_of_injective _ _ c.injective).trans (ker_restrictRel e),
    b.top, fun g x => ?_⟩
  have he (u : Gal(M/F)) : ρ (a.symm u) (b.top x) = u (b.top x) := by
    change a (a.symm u) (b.top x) = _
    rw [MulEquiv.apply_symm_apply]
  change (g : GQ) (inclAlg L x) = inclAlg L x ↔
    ρ (a.symm (b.gal (restrictRel e g))) (b.top x) = b.top x
  rw [he, Square.gal_apply_top, b.top.injective.eq_iff, ← inclAlg_restrictRel e,
    (inclAlg L).injective.eq_iff]

end TruthMines.ZetaMultiplicity
