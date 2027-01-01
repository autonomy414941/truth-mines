/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SmoothGeometricDiagonal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularTestChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorProperPush
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowExteriorTransport

/-! # Integral intersection on a smooth scheme by its actual diagonal
The inputs are the ordinary Chow groups over the given field. We take
their exterior product, apply the refined pullback along the diagonal,
and identify its schematic image with the original scheme. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
variable (d : ℕ) [SmoothOfRelativeDimension d s] [IsSeparated s]
local notation "A" => pullback s s
local notation "t" => pullback.fst s s ≫ s
local notation "δ" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (pullback.diagonal s)
local notation "uZ" => Scheme.IdealSheafData.subschemeι (I) ≫ (t)

/-- Swapping the two factors preserves the actual diagonal ideal sheaf,
not just its support or its Chow class. -/
theorem ideal_swap : (I).comap (pullbackSymmetry s s).hom = (I) := by
  have eq : (δ) ≫ (pullbackSymmetry s s).hom = 𝟙 _ ≫ (δ) := by
    apply pullback.hom_ext <;> simp
  exact ker_comap_open_square (δ) (δ) (𝟙 _) _ (IsPullback.of_vert_isIso ⟨eq⟩)

theorem image_over : inv (δ).toImage ≫ s = (uZ) := by
  have e : inv (δ).toImage ≫ (δ) = (δ).imageι := by
    exact (congrArg (inv (δ).toImage ≫ ·) (δ).toImage_imageι.symm).trans (IsIso.inv_hom_id_assoc _ _)
  have h : (δ) ≫ (t) = s := by simp
  calc
    _ = inv (δ).toImage ≫ (δ) ≫ (t) := congrArg (inv (δ).toImage ≫ ·) h.symm
    _ = _ := by rw [←Category.assoc,e]

variable [LocallyOfFiniteType s] [QuasiCompact s]
variable [_root_.AlgebraicGeometry.IsNoetherian X]
local instance squareNoetherian : _root_.AlgebraicGeometry.IsNoetherian (pullback s s) :=
  noetherianOverField (pullback.fst s s ≫ s)
attribute [local instance] NormalDeformation.centerNoetherian

private abbrev swap :=  (pullbackSymmetry s s).hom
private theorem swap_over : swap s ≫ (t) = (t) := by
  rw [←Category.assoc,pullbackSymmetry_hom_comp_fst,←pullback.condition]

def exteriorAt (p q n : ℤ) (hn : n=p+q)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    ChowGroup (.ofField (t)) n := exteriorAtField s s p q n hn a b

private theorem exteriorAt_mk (p q n : ℤ) (hn : n=p+q)
    (a : degreeCycles (.ofField s) p) (b : degreeCycles (.ofField s) q) :
    exteriorAt s p q n hn (QuotientAddGroup.mk a) (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (⟨exteriorCycle s s a.val b.val,hn.symm ▸ (gradedExteriorCycle s s p q a b).property⟩ :
        degreeCycles (.ofField (t)) n) := exteriorAtField_mk s s p q n hn a b

private theorem exteriorAt_swap (p q n : ℤ) (hn : n=p+q) (hn' : n=q+p)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    properChowPushOver (swap s) (t) (t) (swap_over s) n (exteriorAt s p q n hn a b) =
      exteriorAt s q p n hn' b a := by
  induction a using QuotientAddGroup.induction_on with
  | _ a =>
    induction b using QuotientAddGroup.induction_on with
    | _ b =>
      rw [exteriorAt_mk,exteriorAt_mk]
      apply congrArg (QuotientAddGroup.mk (s:=rationalEquivalences (.ofField (t)) n))
      apply Subtype.ext
      let h := (CycleDimensionFunction.ofField (t)).dim
      have eq : h ∘ (swap s) = h :=
        congrArg CycleDimensionFunction.dim ((ofField_onClosed (swap s) (t)).trans (ofField_congr (swap_over s)))
      change AlgebraicCycle.map (swap s) h h (exteriorCycle s s a.val b.val) = exteriorCycle s s b.val a.val
      exact (congrArg (fun l ↦ AlgebraicCycle.map (swap s) l h (exteriorCycle s s a.val b.val)) eq.symm).trans
        ((closedCyclePush_eq_extend (swap s) h _).trans (exteriorCycle_swap s s a.val b.val))

/-- The refined diagonal pullback, valued on the original scheme, not on
an identically dimensioned auxiliary scheme. -/
def diagonalPull (p q : ℤ) (e : q = p + d) :
    ChowGroup (.ofField (t)) q →+ ChowGroup (.ofField s) p :=
  (properChowPushOver (inv (δ).toImage) s (uZ) (image_over s) p).comp
    (gysinOnAt (𝟙 (A)) (I) (I) (Scheme.IdealSheafData.comap_id (I)).symm d (locallyRegularSequence_diagonal s d)
      (t) p q e)

private theorem center_fixed :
    (I).subschemeι ≫ swap s = (I).subschemeι := by
  change (δ).imageι ≫ swap s = (δ).imageι
  apply (cancel_epi (δ).toImage).mp
  rw [←Category.assoc,(δ).toImage_imageι]
  apply pullback.hom_ext <;> simp [swap]

private theorem diagonalPull_swap (p q : ℤ) (e : q=p+d) (a : ChowGroup (.ofField (t)) q) :
    diagonalPull s d p q e (properChowPushOver (swap s) (t) (t) (swap_over s) q a) =
      diagonalPull s d p q e a :=
  congrArg (properChowPushOver (inv (δ).toImage) s (uZ) (image_over s) p)
    (gysinOnAt_fixedAmbient (swap s) (I) (ideal_swap s).symm (center_fixed s) d
      (locallyRegularSequence_diagonal s d) (t) (swap_over s) p q e a)

/-- Fulton, Intersection Theory, §8.1: the actual diagonal construction
of the dimension-graded, integral intersection product. -/
def intersection (p q : ℤ) :
    ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) q →+ ChowGroup (.ofField s) (p+q-d) :=
  (AddMonoidHom.compHom (diagonalPull s d (p+q-d) (p+q) (by omega))).comp
    (chowExterior s s p q)

@[simp] theorem intersection_apply (p q : ℤ)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    intersection s d p q a b =
      diagonalPull s d (p+q-d) (p+q) (by omega) (chowExterior s s p q a b) := rfl

/-- The same intersection with a displayed total input degree and output degree.
This presentation compares swapped factors without transports on Chow groups. -/
def intersectionAt (p q r n : ℤ) (e : n=p+q) (h : n=r+d)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) : ChowGroup (.ofField s) r :=
  diagonalPull s d r n h (exteriorAt s p q n e a b)

@[simp] theorem intersectionAt_default (p q : ℤ)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    intersectionAt s d p q (p+q-d) (p+q) rfl (by omega) a b = intersection s d p q a b := rfl

private theorem invariant_swap {U V : Type*} (F : U → V) (S : U → U)
    (invariant : ∀ c, F (S c) = F c) (x y : U) (h : S y = x) : F x = F y :=
  (congrArg F h.symm).trans (invariant y)

/-- The two orders of intersection give equal integral Chow classes in their
common degree. No sign survives in ordinary algebraic intersection theory. -/
theorem intersection_comm (p q r n : ℤ) (e : n=p+q) (e' : n=q+p) (h : n=r+d)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    intersectionAt s d p q r n e h a b = intersectionAt s d q p r n e' h b a :=
  invariant_swap (diagonalPull s d r n h) (properChowPushOver (swap s) (t) (t) (swap_over s) n)
    (diagonalPull_swap s d r n h) (exteriorAt s p q n e a b) (exteriorAt s q p n e' b a)
    (exteriorAt_swap s q p n e' e b a)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
