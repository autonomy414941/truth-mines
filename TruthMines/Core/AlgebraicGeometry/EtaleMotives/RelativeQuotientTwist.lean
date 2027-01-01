/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.MarkedProjectiveQuotient

/-! # Pulling O(1) back along the quotient embedding

Both marks are epimorphisms from the pullback of E: the one through the
ambient tautological quotient and the one through F. The chosen line
identification is unique with this normalization. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
open Relative
universe u
variable {X : Scheme.{u}} {E F : X.Modules} {e f : ℕ}
variable (he : HasLocalFrames E e) (hf : HasLocalFrames F f) (q : E ⟶ F) [Epi q]
variable [IsAffineHom (pullback.diagonal (terminal.from X))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Local marked isomorphisms glue because the common source maps epimorphically. -/
theorem markedIso :
    ∃ z : (Scheme.Modules.pullback (map he hf q)).obj (twist E e he 1) ≅ twist F f hf 1,
      targetQuotient he hf q ≫ z.hom = sourceQuotient hf q := by
  let j (A : Index E F e f) := chartIn F f hf A.src
  have hc : ⨆ A : Index E F e f, (j A).opensRange = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨_,⟨A,rfl⟩,hA,_⟩ := Opens.isBasis_iff_nbhd.mp (index_basis he hf)
      (Opens.mem_top (projection F f hf x))
    apply Opens.mem_iSup.mpr
    exact ⟨A,by change x ∈ (chartIn F f hf A.src).opensRange; rw [chartRange]; exact hA⟩
  let _ := normalEpiOfEpi (targetQuotient he hf q)
  let _ := normalEpiOfEpi (sourceQuotient hf q)
  exact ChartDescent.quotientIsoOfLocalComparison (fun A ↦ Scheme.Modules.pullback (j A))
    (ChartDescent.faithful_chart_pullbacks j hc) (targetQuotient he hf q) (sourceQuotient hf q)
    (localPolarization he hf q 1) (comparison_on_chart he hf q)

/-- The pullback of the true tautological line under P(F)→P(E) is O(1) on P(F). -/
def twistIso : (Scheme.Modules.pullback (map he hf q)).obj (twist E e he 1) ≅ twist F f hf 1 :=
  (markedIso he hf q).choose

/-- Compatibility with the marks, characterizing this comparison rather than an
arbitrary choice of a line isomorphism. -/
theorem twistIso_quotient : targetQuotient he hf q ≫ (twistIso he hf q).hom = sourceQuotient hf q :=
  (markedIso he hf q).choose_spec

theorem twistIso_unique (z : (Scheme.Modules.pullback (map he hf q)).obj (twist E e he 1) ≅ twist F f hf 1)
    (hz : targetQuotient he hf q ≫ z.hom = sourceQuotient hf q) : z = twistIso he hf q := by
  apply Iso.ext
  exact (cancel_epi (targetQuotient he hf q)).mp (hz.trans (twistIso_quotient he hf q).symm)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
