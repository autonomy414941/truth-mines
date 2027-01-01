/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHomogeneousMoments

/-! # Normalization of the projective bundle formula on arbitrary bases

The open computation is used only at the generic point of each integral
cycle closure. Lower-degree Chow groups are not treated as sheaves. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
variable {k : Type u} [Field k] {T X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T]
  [_root_.AlgebraicGeometry.IsNoetherian X]

private theorem proper_single_point {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (q : ℤ) (x : Z) (hx : (CycleDimensionFunction.ofField (i ≫ s)).dim x = q)
    (hy : (CycleDimensionFunction.ofField s).dim (i x) = q) :
    let c : degreeCycles (.ofField (i ≫ s)) q := ⟨pointBasisOne Z x,pointBasisOne_mem_degree _ _ _ hx⟩
    let b : degreeCycles (.ofField s) q := ⟨pointBasisOne X (i x),pointBasisOne_mem_degree _ _ _ hy⟩
    Graded.push i s (i ≫ s) rfl (Graded.single (i ≫ s) q (QuotientAddGroup.mk' _ c)) =
      Graded.single s q (QuotientAddGroup.mk' _ b) := by
  dsimp only; funext p
  by_cases hp : p=q
  · subst p
    simp only [Graded.push,Graded.single,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.single_eq_same]
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    change AlgebraicCycle.map i (CycleDimensionFunction.ofField (i ≫ s)).dim (CycleDimensionFunction.ofField s).dim
      (pointBasisOne Z x) = pointBasisOne X (i x)
    rw [← ofField_onClosed i s]
    exact (closedCyclePush_eq_extend i (CycleDimensionFunction.ofField s).dim _).trans (cycleExtend_pointBasisOne _ x)
  · simp only [Graded.push,Graded.single,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.single_eq_of_ne hp,map_zero]

variable (n : ℕ) (k : Type u) [Field k] (π : T ⟶ X) [IsProper π] [Flat π]
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s] {M : T.Modules}
  (hM : IsRankOneSchemeModule M) (hr : FibersOfPureDimension π n)
  (charts : IsPolarizedBundle n k π s M)

include charts in
/-- Stacks 42.36.1: proper push of c₁(O(1))^j after flat pull is zero
below the relative dimension and the identity in the relative dimension.
The Chow class, base scheme, and scheme-theoretic multiplicities are arbitrary. -/
theorem projective_moment_normalization (j : ℕ) (hj : j≤n) (a : Graded.Family s) :
    Graded.integrate π s (π ≫ s) rfl hr hM j a = if j=n then a else 0 := by
  classical
  let F := Graded.momentHom s π (π ≫ s) rfl hr hM j
  let G : Graded.Family s →+ Graded.Family s := if j=n then AddMonoidHom.id _ else 0
  have G_eval (b : Graded.Family s) : G b = if j=n then b else 0 := by by_cases h : j=n <;> simp [G,h]
  change F a = _
  rw [← G_eval]
  funext p
  let q := p+(j : ℤ)-n
  apply Graded.hom_ext_homogeneous s q p F G (fun b c h ↦ Graded.integrate_depends s π _ rfl hr hM j p b c h) _ _ a
  · intro b c h; rw [G_eval,G_eval]
    by_cases h' : j=n
    · have eq : q=p := by dsimp [q]; omega
      rw [eq] at h
      simpa [h'] using h
    · simp [h']
  · intro x hx
    let W := pointClosure X x
    let i := W.inclusion
    let y := i ≫ s
    have := noetherian_of_immersion i
    have hg : (CycleDimensionFunction.ofField y).dim (genericPoint W.carrier) = q := by
      rw [← ofField_onClosed i s]
      change (CycleDimensionFunction.ofField s).dim ((pointClosure X x).inclusion (genericPoint _)) = q
      simpa only [pointClosure_generic] using hx
    let c : degreeCycles (.ofField y) q :=
      ⟨pointBasisOne W.carrier (genericPoint _),pointBasisOne_mem_degree _ _ _ hg⟩
    let w := Graded.single y q (QuotientAddGroup.mk' _ c)
    let b : degreeCycles (.ofField s) q := ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hx⟩
    have hix : i (genericPoint W.carrier) = x := pointClosure_generic x
    have hb : Graded.push i s y rfl w = Graded.single s q (QuotientAddGroup.mk' _ b) := by
      have h' : (CycleDimensionFunction.ofField s).dim (i (genericPoint W.carrier)) = q := (congrArg (CycleDimensionFunction.ofField s).dim hix).trans hx
      have H := proper_single_point i s q (genericPoint W.carrier) hg h'
      convert H using 2
      congr 2; apply Subtype.ext; exact congrArg (pointBasisOne X) hix.symm
    let l := pullback.fst π i
    let σ := pullback.snd π i
    have := noetherian_of_immersion l
    let sq := IsPullback.of_hasPullback π i
    let hσ := ChowPush.pureDimension_of_cartesian sq hr
    let v := σ ≫ y
    have el : l ≫ π ≫ s = v := by dsimp only [v,y]; rw [← Category.assoc,pullback.condition,Category.assoc]
    have H := Graded.integrate_push sq s y rfl (π ≫ s) rfl v el rfl hr hσ hM j w
    obtain ⟨O,hO,hchart⟩ := charts.baseChange n k π s M i (genericPoint W.carrier)
    have hp : (CycleDimensionFunction.ofField y).dim (genericPoint W.carrier) ≤ p := by rw [hg]; dsimp only [q]; omega
    have J := integrate_over_integral_top n k σ y _ hσ (isRankOneSchemeModule_pullback l hM) O hO hchart j hj w p hp
    change F (Graded.single s q (QuotientAddGroup.mk' _ b)) p = G (Graded.single s q (QuotientAddGroup.mk' _ b)) p
    rw [← hb,G_eval]
    change Graded.integrate π s (π ≫ s) rfl hr hM j (Graded.push i s y rfl w) p = _
    rw [H]
    change ChowPush.properChowPush i s p (Graded.integrate σ y v rfl hσ _ j w p) = _
    rw [J]
    by_cases h : j=n <;> simp [h,Graded.push,y]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
