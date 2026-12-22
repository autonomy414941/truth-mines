import TruthMines.Core.NumberTheory.Arith.Adele.Global
import TruthMines.Core.NumberTheory.Arith.CFT.LocalIndex
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

set_option autoImplicit false

noncomputable section
open TruthMines.Core.NumberTheory.Arith
open groupCohomology
open scoped Classical

namespace CasselsIdeleH90LocalScratch

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

local notation "i" => algebraMap K L

theorem stabilizer_component_action {v : Place K} {w : Place L} (h : w.comap i = v)
    (g : MulAction.stabilizer Gal(L/K) w) (x : Idele L) :
    letI := Place.mapAlgebra _ h
    (g.val • x) w = (Place.stabilizerEquiv h g) • x w := by
  let := Place.mapAlgebra _ h
  rw [Idele.smul_def,Idele.map_apply_of (Place.stabilizer_comap g)]
  rfl

/-- Local Hilbert 90 for the restriction of an idèle cocycle to the
actual stabilizer of one of its places. -/
theorem stabilizer_cocycle_is_coboundary {v : Place K} {w : Place L} (h : w.comap i = v)
    (c : Gal(L/K) → Idele L) (hc : ∀ g k, c (g*k) = (g • c k) * c g) :
    letI := Place.mapAlgebra _ h
    ∃ b : w.Completionˣ, ∀ g : MulAction.stabilizer Gal(L/K) w,
      c g.val w = (Place.stabilizerEquiv h g) • b / b := by
  let := Place.mapAlgebra _ h
  let := Place.mapAlgebra_finite _ h
  let q := Place.stabilizerEquiv h
  let f (g : Gal(w.Completion/v.Completion)) : w.Completionˣ := c (q.symm g).val w
  have hf : IsMulCocycle₁ f := by
    intro g k
    change c (q.symm (g*k)).val w = (g • c (q.symm k).val w) * c (q.symm g).val w
    rw [map_mul,Subgroup.coe_mul,hc]
    change ((q.symm g).val • c (q.symm k).val) w * c (q.symm g).val w = _
    rw [stabilizer_component_action h]
    change ((q (q.symm g)) • c (q.symm k).val w) * c (q.symm g).val w = _
    rw [q.apply_symm_apply]
  obtain ⟨b,hb⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  refine ⟨b,fun g => ?_⟩
  have he := hb (q g)
  change (q g) • b / b = c (q.symm (q g)).val w at he
  rw [q.symm_apply_apply] at he
  exact he.symm

/-- Relative ramification index one allows the Hilbert 90 witness at a
finite place to be made a valuation unit without changing its coboundary. -/
theorem adjust_local_coboundary_to_unit {v : FinPlace K} {w : FinPlace L}
    (h : (Place.fin w).comap i = Place.fin v) (he : w.relE i = 1)
    (b : (Place.fin w).Completionˣ) :
    letI := Place.mapAlgebra _ h
    ∃ u : (Place.fin w).Completionˣ, u ∈ (Place.fin w).subgroup ∧
      ∀ g : MulAction.stabilizer Gal(L/K) (Place.fin w),
        (Place.stabilizerEquiv h g) • u / u = (Place.stabilizerEquiv h g) • b / b := by
  let := Place.mapAlgebra _ h
  let b₀ := v.uniformizer ^ w.ord b
  let π := Place.mapUnits h b₀
  let u := b / π
  have hπ : w.ord π = w.ord b := by
    change w.ord (Place.mapUnits h (v.uniformizer ^ w.ord b)) = _
    rw [FinPlace.ord_mapUnits h,he,Nat.cast_one,one_mul,v.ord_zpow,v.ord_uniformizer,mul_one]
  have hu : w.ord u = 0 := by
    change w.ord (b / π) = 0
    rw [w.ord_div,hπ,sub_self]
  refine ⟨u,Idele.mem_subgroup_ord.mp hu,fun g => ?_⟩
  let q := Place.stabilizerEquiv h g
  have hq : q • π = π := by
    apply Units.ext
    change q (algebraMap (Place.fin v).Completion (Place.fin w).Completion b₀.val) =
      algebraMap (Place.fin v).Completion (Place.fin w).Completion b₀.val
    exact q.commutes _
  change (q • (b/π)) / (b/π) = (q • b) / b
  rw [smul_div',hq,div_div_div_cancel_right]

#print axioms stabilizer_cocycle_is_coboundary
#print axioms adjust_local_coboundary_to_unit

end CasselsIdeleH90LocalScratch
