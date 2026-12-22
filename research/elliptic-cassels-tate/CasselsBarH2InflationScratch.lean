import CasselsBarH2InvariantScratch

open CategoryTheory Rep groupCohomology
open CasselsCyclicBarNormScratch CasselsBarH2InvariantScratch CasselsRationalCircleTorsionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsBarH2InflationScratch

variable {G H : Type} [Group G] [Group H] {A : Rep ℤ G} {B : Rep ℤ H}
variable (q : H →* G) (φ : res q A ⟶ B)
variable (g : G) (h : H) (hq : q h = g) (n d : ℕ) [NeZero n] [NeZero d]
variable (hg : g^n = 1) (hh : h^(n*d) = 1)
variable (oA : A →+ ℤ) (oB : B →+ ℤ)
variable (hiA : ∀ s x, oA (A.ρ s x) = oA x) (hiB : ∀ s x, oB (B.ρ s x) = oB x)
variable (hord : ∀ x : A, oB (φ.hom x) = oA x)

include hq hord in
/-- The class-valued, oriented invariant is unchanged by the actual
cohomological inflation between two unramified stages. -/
theorem barH2Invariant_inflation (x : H2 A) :
    barH2Invariant B h (n*d) hh oB hiB (groupCohomology.map q φ 2 x) =
      barH2Invariant A g n hg oA hiA x := by
  induction x using H2_induction_on with
  | _ c =>
    rw [H2π_comp_map_apply,barH2Invariant_on_cocycle,barH2Invariant_on_cocycle]
    apply congrArg rationalClass
    let a (s t : G) : ℤ := oA (c (s,t))
    have a₁ :
        barOrderSum B h (n*d) oB (mapCocycles₂ q φ c) =
          ∑ j ∈ Finset.range (n*d), a (q (h^j)) (q h) := by
      change (∑ j ∈ Finset.range (n*d), oB (mapCocycles₂ q φ c (h^j,h))) = _
      apply Finset.sum_congr rfl
      intro j _
      exact hord _
    rw [a₁]
    simpa only [hq,barOrderSum,a,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using
      cyclic_bar_valuation_inflation q h n d (NeZero.ne n) (NeZero.ne d)
        (hq.symm ▸ hg) a

#print axioms barH2Invariant_inflation

end CasselsBarH2InflationScratch
