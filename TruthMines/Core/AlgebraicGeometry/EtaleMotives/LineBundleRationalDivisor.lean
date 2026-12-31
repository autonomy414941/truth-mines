/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierAssociatedCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TensorModuleFrames

/-! # Rational sections of an invertible scheme module
A frame on one nonempty open fixes a rational section. Its coordinates in every other frame are actual function-field units satisfying the transition cocycle; changing the dense frame changes the Cartier divisor by a single principal divisor.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Set Filter
open scoped Topology
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X]

/-- A nonempty trivializing open, hence a dense open of an integral scheme. -/
structure RationalFrame (M : X.Modules) where
  U : X.Opens
  nonempty : Nonempty U
  frame : OpenModuleFrame M U

theorem nonemptyPointGenericOpen (U : X.Opens) (h : Nonempty U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)

def sectionRationalUnit (U : X.Opens) (h : Nonempty U) : Γ(X,U)ˣ →* X.functionFieldˣ :=
  letI : Nonempty U := h
  Units.map (X.germToFunctionField U).hom.toMonoidHom

theorem sectionRationalUnit_res {U V : X.Opens} (h : V ≤ U) (hU : Nonempty U) (hV : Nonempty V) (b : Γ(X,U)ˣ) :
    sectionRationalUnit V hV (Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom b) =
    sectionRationalUnit U hU b := by
  apply Units.ext
  exact X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) (nonemptyPointGenericOpen V hV) b.val

theorem sectionRationalUnit_local {U : X.Opens} (h : Nonempty U) (b : Γ(X,U)ˣ) {x : X} (hx : x ∈ U) :
    sectionRationalUnit U h b ∈ stalkRationalUnits X x := by
  refine ⟨Units.map (X.presheaf.germ U x hx).hom.toMonoidHom b, ?_⟩
  apply Units.ext
  let : Nonempty U := h
  exact X.algebraMap_germ_eq_germToFunctionField hx b.val

variable {M : X.Modules}
def rationalFrameRatio (e f : RationalFrame M) : X.functionFieldˣ :=
  sectionRationalUnit (e.U ⊓ f.U) ⟨⟨genericPoint X,
   nonemptyPointGenericOpen e.U e.nonempty,nonemptyPointGenericOpen f.U f.nonempty⟩⟩
    (openFrameTransition e.frame f.frame inf_le_left inf_le_right)

theorem rationalFrameRatio_on (e f : RationalFrame M) (V : X.Opens) (hV : Nonempty V)
    (he : V ≤ e.U) (hf : V ≤ f.U) :
    rationalFrameRatio e f = sectionRationalUnit V hV (openFrameTransition e.frame f.frame he hf) := by
  let W := e.U ⊓ f.U
  let hh : V ≤ W := le_inf he hf
  let w : Nonempty W := ⟨⟨genericPoint X,nonemptyPointGenericOpen e.U e.nonempty,nonemptyPointGenericOpen f.U f.nonempty⟩⟩
  unfold rationalFrameRatio
  rw [← sectionRationalUnit_res hh w hV,openFrameTransition_restrict]

theorem rationalFrameRatio_mul (e f g : RationalFrame M) :
    rationalFrameRatio e f * rationalFrameRatio f g = rationalFrameRatio e g := by
  let V := (e.U ⊓ f.U) ⊓ g.U
  have he : V ≤ e.U := inf_le_left.trans inf_le_left
  have hf : V ≤ f.U := inf_le_left.trans inf_le_right
  have hg : V ≤ g.U := inf_le_right
  let hv : Nonempty V := ⟨⟨genericPoint X,⟨nonemptyPointGenericOpen e.U e.nonempty,
    nonemptyPointGenericOpen f.U f.nonempty⟩,nonemptyPointGenericOpen g.U g.nonempty⟩⟩
  rw [rationalFrameRatio_on e f V hv he hf,rationalFrameRatio_on f g V hv hf hg,
      rationalFrameRatio_on e g V hv he hg,← map_mul, openFrameTransition_mul]

theorem principalCartierGerm_frameRatio (e f : RationalFrame M) {x : X} (he : x ∈ e.U) (hf : x ∈ f.U) :
    principalCartierGerm X x (rationalFrameRatio e f) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact sectionRationalUnit_local _ _ (show x ∈ e.U ⊓ f.U from ⟨he,hf⟩)

def pointFrame (hM : IsRankOneSchemeModule M) (x : X) : RationalFrame M :=
  let U := (hM x).choose
  let hx := (hM x).choose_spec
  ⟨U,⟨⟨x,hx.1⟩⟩,hx.2.some⟩

omit [IsIntegral X] in
theorem mem_pointFrame (hM : IsRankOneSchemeModule M) (x : X) :
    x ∈ (pointFrame hM x).U := (hM x).choose_spec.1

theorem rationalChartClass_eq (hM : IsRankOneSchemeModule M) (e f : RationalFrame M)
    {x : X} (hx : x ∈ e.U) :
    principalCartierGerm X x (rationalFrameRatio (pointFrame hM x) f) =
    principalCartierGerm X x (rationalFrameRatio e f) := by
  rw [← rationalFrameRatio_mul (pointFrame hM x) e f, map_mul,
      principalCartierGerm_frameRatio _ _ (mem_pointFrame hM x) hx]
  exact one_mul ((principalCartierGerm X x) (rationalFrameRatio e f))

/-- Divisor of the rational section specified by a genuine frame on a dense open. -/
def frameSectionCartier (hM : IsRankOneSchemeModule M) (f : RationalFrame M) : cartierDivisors X := by
  refine ⟨fun x ↦ principalCartierGerm X x (rationalFrameRatio (pointFrame hM x) f), ?_⟩
  intro x
  let e := pointFrame hM x
  exact ⟨e.U,mem_pointFrame hM x,rationalFrameRatio e f,fun y hy ↦ rationalChartClass_eq hM e f hy⟩

theorem frameSectionCartier_change (hM : IsRankOneSchemeModule M) (e f : RationalFrame M) :
    frameSectionCartier hM f = frameSectionCartier hM e * principalCartier X (rationalFrameRatio e f) := by
  apply Subtype.ext
  funext x
  exact (congrArg (principalCartierGerm X x) (rationalFrameRatio_mul (pointFrame hM x) e f)).symm.trans
    (map_mul (principalCartierGerm X x) (rationalFrameRatio (pointFrame hM x) e) (rationalFrameRatio e f))

theorem lineBundleDivisorClass_independence [_root_.AlgebraicGeometry.IsNoetherian X]
    (δ : CycleDimensionFunction X) (hM : IsRankOneSchemeModule M) (e f : RationalFrame M) :
    cartierChow X δ (.ofMul (frameSectionCartier hM e)) =
      cartierChow X δ (.ofMul (frameSectionCartier hM f)) := by
  rw [frameSectionCartier_change hM e f,cartierChow_mul_principal]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
