/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ExpectedZeroFlatRegularity
public import TruthMines.Core.Geometry.EtaleMotives.SectionZeroIncidence
public import TruthMines.Core.Geometry.EtaleMotives.RegularZeroGenerators
public import TruthMines.Core.Geometry.EtaleMotives.QuotientPivotNeighborhood

/-! # Generic regularity passes to the residual section of the kernel

A surjection onto a line has a unit pivot on the ambient stalk. One may
therefore use its quotient coordinate as the first equation in a regular
sequence generating the original zero ideal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.VectorSection
open Projectivization
universe u
variable {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem zeroIdeal_affine {E : X.Modules} {r : ℕ} (hE : HasLocalFrames E r) (s : Γ(E,⊤))
    (V : X.affineOpens) (e : OpenVectorFrame E V.val r) :
    (zeroIdeal hE s).ideal V = evaluationIdeal (sectionValue s V.val) := by
  let : IsAffine V.val.toScheme := V.prop
  have he := (ideal_restrict_affine (zeroIdeal hE s) V).symm.trans (zeroIdeal_on_frame hE s V.val e)
  have eq := (Scheme.IdealSheafData.equivOfIsAffine (X:=V.val.toScheme)).symm.injective he
  have hh := congrArg (Ideal.map V.val.topIso.hom.hom) eq
  have iden : V.val.topIso.hom.hom.comp V.val.topIso.inv.hom = RingHom.id _ := by
    ext a; exact Iso.inv_hom_id_apply V.val.topIso a
  simpa only [Ideal.map_map,iden,Ideal.map_id] using hh

omit [AlgebraicGeometry.IsNoetherian X] in
private theorem quotient_coordinates {E L : X.Modules} (q : E ⟶ L) {r : ℕ}
    {U : X.Opens} (b : Module.Basis (Fin r) Γ(X,U) Γ(E,U)) (l : Γ(X,U) ≃ₗ[Γ(X,U)] Γ(L,U))
    (s : Γ(E,⊤)) :
    l.symm (sectionValue (q.app ⊤ s) U) =
      ∑ i, l.symm (q.app U (b i)) * b.repr (sectionValue s U) i := by
  let m := l.symm.toLinearMap.comp (Quotient.sections q U)
  have hnat : sectionValue (q.app ⊤ s) U = q.app U (sectionValue s U) :=
    (PresheafOfModules.naturality_apply q.val (homOfLE (show U ≤ ⊤ from le_top)).op s).symm
  change _ = ∑ i, m (b i) * b.repr (sectionValue s U) i
  rw [hnat]
  change m (sectionValue s U) = _
  conv_lhs => rw [←b.sum_repr (sectionValue s U),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (m.map_smul _ _).trans (mul_comm _ _)

private theorem span_update_unit {R : Type u} [CommRing R] {n : ℕ}
    (c b : Fin n → R) (j : Fin n) (hu : IsUnit (c j)) :
    Ideal.span (Set.range (Function.update b j (∑ i, c i*b i))) = Ideal.span (Set.range b) := by
  classical
  let a := ∑ i, c i*b i
  let v := Function.update b j a
  let J := Ideal.span (Set.range v)
  have hm (i : Fin n) (h : i ≠ j) : b i ∈ J :=
    Ideal.subset_span ⟨i,Function.update_of_ne h ..⟩
  have ha : a ∈ J := Ideal.subset_span ⟨j,Function.update_self ..⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i=j
    · subst i
      rw [Function.update_self]
      exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k,rfl⟩)
    · rw [Function.update_of_ne h]
      exact Ideal.subset_span ⟨i,rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i=j
    · subst i
      have hrest : (∑ k ∈ Finset.univ.erase j,c k*b k) ∈ J :=
        Ideal.sum_mem _ fun k hk ↦ J.mul_mem_left _ (hm k (Finset.ne_of_mem_erase hk))
      have hsum := J.sub_mem ha hrest
      have he : a - (∑ k ∈ Finset.univ.erase j,c k*b k) = c j*b j := by
        dsimp only [a]
        rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        abel
      rw [he] at hsum
      obtain ⟨u,eu⟩ := hu
      rw [←eu] at hsum
      change b j ∈ J
      simpa only [←mul_assoc,Units.inv_mul,one_mul] using J.mul_mem_left (u⁻¹:Rˣ) hsum
    · exact hm i h

/-- The intrinsic ideal of a section provides precisely as many generators
as its rank; a prescribed line quotient may be used as the first one. -/
theorem quotient_regular_at (S : ShortComplex X.Modules) (hs : LocallySplit S) {n : ℕ}
    (he : HasLocalFrames S.X₂ (n+1)) (hl : HasLocalFrames S.X₃ 1) (s : Γ(S.X₂,⊤))
    (z : (zeroIdeal hl (S.g.app ⊤ s)).subscheme)
    (hr : HasRegularEquationsAt (zeroIdeal he s) (quotientZeroι S hl s z) (n+1)) :
    HasRegularEquationsAt ((zeroIdeal he s).comap (quotientZeroι S hl s)) z n := by
  classical
  let i := quotientZeroι S hl s
  let := noetherian_of_immersion i
  let x := i z
  let f := (i.stalkMap z).hom
  let I := zeroIdeal he s
  let J := zeroIdeal hl (S.g.app ⊤ s)
  have hr' : HasRegularEquationsAt I x (n+1) := hr
  obtain ⟨rs,hlen,hreg,hrs⟩ := hr'
  obtain ⟨U,hu,⟨frame⟩⟩ := he x
  let t := pointFrame ((hasLocalFrames_one S.X₃).mp hl) x
  obtain ⟨W,hW,hw,hsub⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ U ⊓ t.U from ⟨hu,mem_pointFrame _ x⟩)
  let A : X.affineOpens := ⟨W,hW⟩
  let e := restrictVectorFrame frame (show W ≤ U from hsub.trans inf_le_left)
  let l := restrictOpenModuleFrame t.frame (show W ≤ t.U from hsub.trans inf_le_right)
  let b := sectionBasis e (le_refl W)
  let g := (X.presheaf.germ W x hw).hom
  let w := sectionValue s W
  let c (j : Fin (n+1)) := g (quotientCoordinate S.g e l (le_refl W) (le_refl W) j)
  let v (j : Fin (n+1)) := g (b.repr w j)
  let a := (openFrameEquiv l (le_refl W)).symm (sectionValue (S.g.app ⊤ s) W)
  let a' := ∑ j, c j*v j
  have heval : g a = a' := by
    dsimp only [a,a',c,v]
    rw [quotient_coordinates S.g b (openFrameEquiv l (le_refl W)) s,map_sum]
    exact Finset.sum_congr rfl (fun k _ ↦ map_mul g _ _)
  have : Epi S.g := hs.shortExact.epi_g
  obtain ⟨j,hu⟩ := exists_mem_quotientCoordinate S.g e l (le_refl W) (le_refl W)
    (Quotient.sections_surjective he hl S.g A) x hw
  have hc : IsUnit (c j) := (X.mem_basicOpen _ x hw).mp hu
  have hI : Ideal.span (Set.range v) = Ideal.ofList rs := by
    rw [hrs,definingIdealAt_chart I A hw,zeroIdeal_affine he s A e,evaluationIdeal_eq_span b,
      Ideal.map_span,← Set.range_comp']
  have hJ : RingHom.ker f = Ideal.span {a'} := by
    let el := biproductUniqueIso (fun _ : Fin 1 ↦ SheafOfModules.unit (X.ringCatSheaf.over W)) ≪≫ l
    change RingHom.ker (J.subschemeι.stalkMap z).hom = _
    rw [←definingIdealAt_subscheme,definingIdealAt_chart J A hw,zeroIdeal_affine hl _ A el,
      evaluationIdeal_line (openFrameEquiv l (le_refl W)),Ideal.map_span,Set.image_singleton]
    exact congrArg (fun a ↦ Ideal.span {a}) heval
  let v' := Function.update v j a'
  have hI' : Ideal.span (Set.range v') = Ideal.ofList rs := (span_update_unit c v j hc).trans hI
  let w' (k : Fin (n+1)) : Ideal.ofList rs := ⟨v' k,hI' ▸ Ideal.subset_span (Set.mem_range_self k)⟩
  have hk : RingHom.ker f = Ideal.span {(w' j).val} := by
    change _ = Ideal.span {Function.update v j a' j}
    rw [Function.update_self,hJ]
  obtain ⟨l',hlen',hreg',hid⟩ := RegularZeroGenerators.regular_on_hypersurface f (i.stalkMap_surjective z)
    rs hreg hlen w' hI' j hk
  exact ⟨l',hlen',hreg',hid.trans (by rw [hrs,definingIdealAt_comap])⟩

/-- At every maximal-dimensional point of the second zero scheme the
residual section has the required number of regular local equations. -/
theorem residual_expected_regular (S : ShortComplex X.Modules) (hs : LocallySplit S) {n : ℕ}
    (hK : HasLocalFrames S.X₁ n) (he : HasLocalFrames S.X₂ (n+1)) (hl : HasLocalFrames S.X₃ 1)
    (s : Γ(S.X₂,⊤)) (δ : CycleDimensionFunction X) (k : ℤ)
    (hZ : ∀ z : (zeroIdeal he s).subscheme,δ.dim ((zeroIdeal he s).subschemeι z) ≤ k)
    (hr : RegularZeroAtExpectedPoints δ k (n+1) (zeroIdeal he s)) :
    letI := noetherian_of_immersion (quotientZeroι S hl s)
    RegularZeroAtExpectedPoints (δ.onClosed (quotientZeroι S hl s)) k n
      (zeroIdeal (hK.pullback (quotientZeroι S hl s)) (residualSection S hs hl s)) := by
  let i := quotientZeroι S hl s
  let := noetherian_of_immersion i
  rw [residual_zeroIdeal S hs hK he hl s]
  intro z _ hd
  let y := ((zeroIdeal he s).comap i).subschemeι z
  have hmem : i y ∈ Set.range (zeroIdeal he s).subschemeι := by
    have hy := ((zeroIdeal he s).comap i).range_subschemeι.le (Set.mem_range_self z)
    rw [Scheme.IdealSheafData.support_comap] at hy
    exact (zeroIdeal he s).range_subschemeι.ge hy
  have hloc := regularAt_of_bound hZ hr hmem hd
  simpa only [HasRegularEquationsAt,y,i,definingIdealAt_subscheme] using quotient_regular_at S hs he hl s y hloc

end TruthMines.Core.Geometry.EtaleMotives.VectorSection
