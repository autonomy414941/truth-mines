/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleChowClass

/-! # The effective Cartier cycle of a nonzero section
On an integral noetherian scheme the first Chow class of a line bundle is represented by the zero divisor of any actual nonzero global section. The coefficient at each codimension-one point is the length of the quotient by its local equation. -/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
universe u
variable {X : Scheme.{u}} {M : X.Modules}

/-- Coefficient of a genuine global section in an actual local frame. -/
def sectionFrameCoordinate (e : RationalFrame M) (s : Γ(M,⊤)) (W : X.Opens) (h : W ≤ e.U) : Γ(X,W) :=
  (openFrameEquiv e.frame h).symm (M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op s)

theorem sectionFrameCoordinate_restrict (e : RationalFrame M) (s : Γ(M,⊤)) {U V : X.Opens}
    (h : U ≤ e.U) (k : V ≤ U) :
    X.presheaf.map (homOfLE k).op (sectionFrameCoordinate e s U h) =
      sectionFrameCoordinate e s V (k.trans h) := by
  unfold sectionFrameCoordinate
  rw [openFrameEquiv_inv_restrict]
  congr 1
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem sectionFrameCoordinate_convert (e f : RationalFrame M) (s : Γ(M,⊤))
    (V : X.Opens) (he : V ≤ e.U) (hf : V ≤ f.U) :
    sectionFrameCoordinate e s V he =
      (openFrameTransition e.frame f.frame he hf : Γ(X,V)) * sectionFrameCoordinate f s V hf := by
  let A := openFrameEquiv e.frame he
  let B := openFrameEquiv f.frame hf
  let v := M.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op s
  change A.symm v = (basisTransitionUnit A B : Γ(X,V)) * B.symm v
  apply A.injective
  rw [LinearEquiv.apply_symm_apply, mul_comm,← smul_eq_mul, map_smul, basisTransitionUnit_spec]
  calc v = B (B.symm v) := (B.apply_symm_apply v).symm
    _ = B ((B.symm v) • (1 : Γ(X,V))) := by rw [smul_eq_mul,mul_one]
    _ = _ := B.map_smul _ _

variable [IsIntegral X]

def rationalSectionCoordinate (e : RationalFrame M) (s : Γ(M,⊤)) : X.functionField :=
  letI := e.nonempty
  X.germToFunctionField e.U (sectionFrameCoordinate e s e.U le_rfl)

theorem rationalSectionCoordinate_on (e : RationalFrame M) (s : Γ(M,⊤))
    (V : X.Opens) (hv : Nonempty V) (h : V ≤ e.U) :
    rationalSectionCoordinate e s =
      @Scheme.germToFunctionField X _ V hv (sectionFrameCoordinate e s V h) := by
  letI := e.nonempty
  letI : Nonempty V := hv
  rw [← sectionFrameCoordinate_restrict e s le_rfl h]
  exact (X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) (nonemptyPointGenericOpen V hv) _).symm

theorem rationalSectionCoordinate_change (e f : RationalFrame M) (s : Γ(M,⊤)) :
    rationalSectionCoordinate e s =
      (rationalFrameRatio e f : X.functionField) * rationalSectionCoordinate f s := by
  let V := e.U ⊓ f.U
  let hv : Nonempty V := ⟨⟨genericPoint X,nonemptyPointGenericOpen e.U e.nonempty,nonemptyPointGenericOpen f.U f.nonempty⟩⟩
  have he : V ≤ e.U := inf_le_left
  have hf : V ≤ f.U := inf_le_right
  rw [rationalSectionCoordinate_on e s V hv he,rationalSectionCoordinate_on f s V hv hf,
      rationalFrameRatio_on e f V hv he hf,sectionFrameCoordinate_convert e f s V he hf]
  exact map_mul _ _ _

theorem rationalSectionCoordinate_ne_zero (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (hs : s ≠ 0) (b : RationalFrame M) : rationalSectionCoordinate b s ≠ 0 := by
  intro h
  apply hs
  apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
  intro x _
  let e := pointFrame hM x
  refine ⟨e.U,le_top,mem_pointFrame hM x,?_⟩
  have hq : rationalSectionCoordinate e s = 0 := by
    rw [rationalSectionCoordinate_change e b s,h,mul_zero]
  letI := e.nonempty
  have hc : sectionFrameCoordinate e s e.U le_rfl = 0 :=
    (X.germToFunctionField_injective e.U) (hq.trans (map_zero _).symm)
  change (openFrameEquiv e.frame le_rfl).symm _ = 0 at hc
  rw [map_zero]
  exact (openFrameEquiv e.frame le_rfl).symm.map_eq_zero_iff.mp hc


/-- Nonzero global sections give nonzero local coordinates in every dense frame. -/
def rationalSectionUnit (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (hs : s ≠ 0) (b : RationalFrame M) :
    X.functionFieldˣ := Units.mk0 _ (rationalSectionCoordinate_ne_zero hM s hs b)

theorem rationalSectionUnit_change (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (hs : s ≠ 0)
    (e f : RationalFrame M) : rationalSectionUnit hM s hs e =
      rationalFrameRatio e f * rationalSectionUnit hM s hs f :=
  Units.ext (rationalSectionCoordinate_change e f s)

/-- The Cartier zero divisor of an actual nonzero global section. -/
def sectionZeroCartier (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (hs : s ≠ 0) : cartierDivisors X :=
  let e := pointFrame hM (genericPoint X)
  frameSectionCartier hM e * principalCartier X (rationalSectionUnit hM s hs e)

theorem sectionZeroCartier_local (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (hs : s ≠ 0)
    (f : RationalFrame M) {x : X} (hx : x ∈ f.U) :
    (sectionZeroCartier hM s hs).val x = principalCartierGerm X x (rationalSectionUnit hM s hs f) := by
  let e := pointFrame hM (genericPoint X)
  change (frameSectionCartier hM e).val x * (principalCartierGerm X x) (rationalSectionUnit hM s hs e) = _
  rw [frameSectionCartier_eval hM f e hx,← map_mul,← rationalSectionUnit_change]

def sectionLocalEquation (s : Γ(M,⊤)) (f : RationalFrame M) {x : X} (hx : x ∈ f.U) :
    X.presheaf.stalk x :=
  X.presheaf.germ f.U x hx (sectionFrameCoordinate f s f.U le_rfl)

theorem algebraMap_sectionLocalEquation (s : Γ(M,⊤)) (f : RationalFrame M) {x : X} (hx : x ∈ f.U) :
    algebraMap (X.presheaf.stalk x) X.functionField (sectionLocalEquation s f hx) =
      rationalSectionCoordinate f s := by
  let : Nonempty f.U := f.nonempty
  exact X.algebraMap_germ_eq_germToFunctionField hx _

variable [_root_.AlgebraicGeometry.IsNoetherian X]

/-- The cycle of an actual nonzero global section represents the first Chow class. -/
theorem lineBundleChowClass_eq_section (δ : CycleDimensionFunction X) (hM : IsRankOneSchemeModule M)
    (s : Γ(M,⊤)) (hs : s ≠ 0) :
    lineBundleChowClass δ hM = cartierChow X δ (.ofMul (sectionZeroCartier hM s hs)) := by
  unfold sectionZeroCartier
  rw [cartierChow_mul_principal]
  rfl

/-- At every codimension-one point the coefficient of the zero divisor is
the actual module length of its local ring modulo the local equation. -/
theorem sectionZeroCartier_length (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (hs : s ≠ 0)
    (f : RationalFrame M) {x : X} (hx : x ∈ f.U) (hc : coheight x = 1) :
    cartierWeilCycle X (sectionZeroCartier hM s hs) x =
      ((Module.length (X.presheaf.stalk x)
        (X.presheaf.stalk x ⧸ Ideal.span {sectionLocalEquation s f hx})).toNat : ℤ) := by
  change (cartierGermOrder X x ((sectionZeroCartier hM s hs).val x)).toAdd = _
  rw [sectionZeroCartier_local hM s hs f hx, cartierGermOrder_principal]
  change X.ord (rationalSectionCoordinate f s) x = _
  rw [← algebraMap_sectionLocalEquation s f hx]
  have ha : sectionLocalEquation s f hx ≠ 0 := by
    intro h
    have := algebraMap_sectionLocalEquation s f hx
    rw [h,map_zero] at this
    exact rationalSectionCoordinate_ne_zero hM s hs f this.symm
  exact ord_of_local_equation hc ha

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
