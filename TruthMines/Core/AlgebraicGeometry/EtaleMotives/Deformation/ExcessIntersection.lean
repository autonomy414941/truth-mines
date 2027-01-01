/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ExcessTestSquare
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GradedRefinedGysin
/-! # Fulton's excess intersection formula
For a Cartesian pullback of regular embeddings, their two refined Gysin
operations differ by the top Chern class of the excess normal quotient.
The equality holds after every further test, including those with irregular
inverse image. With the convention V(E) = Spec Sym E, the conormal sequence
has excess *kernel* K, so the operation for the quotient of normal bundles
is (-1)^rank(K) times c_top(K). -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open Projectivization VectorTotalSpace ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable (g : Z ⟶ Y) (f : Y ⟶ X) (I : X.IdealSheafData)
variable (n k : ℕ) (hI : LocallyRegularSequence I (n+k)) (hJ : LocallyRegularSequence (I.comap f) n)
variable (s : Z ⟶ Spec (.of K)) [_root_.AlgebraicGeometry.IsNoetherian Z] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]

set_option maxHeartbeats 1600000 in
/-- Fulton, *Intersection Theory*, Theorem 6.3. For a regular closed
immersion of codimension n+k, pulled back to a regular closed immersion of
codimension n, the excess formula holds on integral Chow groups for every
further test g and every cycle class. No regularity or flatness of g. -/
theorem excessIntersection (p : ℤ) (a : ChowGroup (.ofField s) (p+n)) :
    gysinOnAt (g ≫ f) I ((I.comap f).comap g) (I.comap_comp g f).symm
        (n+k) hI s (p-k) (p+n) (by push_cast; omega) a =
      ((-1:ℤ)^k) • Relative.chowChern (testExcessSequence g f I).X₁ (((I.comap f).comap g).subschemeι ≫ s) k
        (HasLocalFrames.pullback (centerMap g (I.comap f)) (excessFrames f I n k hI hJ)) k p
        (refinedGysin g (I.comap f) n hJ s p a) := by
  let J := I.comap f
  let P := J.comap g
  let S := testExcessSequence g f I
  have hs : S.ShortExact := testExcessSequence_shortExact g f I n k hI hJ
  have : Epi S.g := hs.epi_g
  let sw := P.subschemeι ≫ s
  let sc := (globalConeInclusion P ≫ globalToOriginal P) ≫ s
  let hk := HasLocalFrames.pullback (centerMap g J) (excessFrames f I n k hI hJ)
  let he' := HasLocalFrames.pullback (centerMap g J) (pulledFrames f I (n+k) hI)
  let hf := pulledFrames g J n hJ
  let π := VectorTotalSpace.projection S.X₂ (n+k) he'
  let ρ := VectorTotalSpace.projection S.X₃ n hf
  let i := testExcessInclusion g f I n k hI hJ
  let j := refinedConeEmbedding g J n hJ
  let et : (p+(n:ℤ)) = p-k+((n+k:ℕ):ℤ) := by push_cast; omega
  let W := refinedGysin g J n hJ s p a
  let z := specializationToNormalCone s P (p+n) a
  have wi : i ≫ π ≫ sw = ρ ≫ sw := affineQuotient_over_assoc he' hf S.g sw
  have wj : j ≫ ρ ≫ sw = sc := refinedConeEmbedding_over_field g J n hJ s
  have wc : (j ≫ i) ≫ π ≫ sw = sc := cone_field_of_over P s π (j ≫ i) (testExcess_over g f I n k hI hJ)
  let qE := fieldFlatChowPull π sw (π ≫ sw) rfl (pureFibers S.X₂ (n+k) he') (p-k) (p+n) et
  let qF := fieldFlatChowPull ρ sw (ρ ≫ sw) rfl (pureFibers S.X₃ n hf) p (p+n) rfl
  let iPush := properChowPushOver i (π ≫ sw) (ρ ≫ sw) wi (p+n)
  have small : qF W = properChowPushOver j (ρ ≫ sw) sc wj (p+n) z := flatPull_refinedGysin g J n hJ s p a
  have comp := DFunLike.congr_fun (properComp j i sc (ρ ≫ sw) (π ≫ sw) wj wi wc (p+n)) z
  have large := fieldFlat_gysinOn_model (g ≫ f) I P (I.comap_comp g f).symm (n+k) hI s S.X₂ he'
    (testExcessComparison g f I n k hI) (testExcess_cartesian g f I n k hI) (j ≫ i)
    (testExcess_over g f I n k hI hJ) (testExcess_original g f I n k hI hJ) (p-k) (p+n) et a
  have top := affineQuotient_push_chow S hs sw n k hk he' hf p W
  apply fieldFlat_bundle_injective (n+k) sw S.X₂ he' (p-k) (p+n) et
  change qE _ = qE (_ • _)
  rw [map_zsmul]
  exact large.trans (comp.symm.trans ((congrArg iPush small.symm).trans top))

/-- In the absence of excess, the two refined maps agree on the centre
itself, without a grading cast in the public statement. The final test may
still be nonflat. -/
theorem excessIntersection_sameCodimension (h : LocallyRegularSequence I n)
    (p : ℤ) (a : ChowGroup (.ofField s) (p+n)) :
    gysinOn (g ≫ f) I ((I.comap f).comap g) (I.comap_comp g f).symm n h s p a =
      refinedGysin g (I.comap f) n hJ s p a := by
  let sw := ((I.comap f).comap g).subschemeι ≫ s
  let C := cast (congrArg (ChowGroup (.ofField sw)) (show p-((0:ℕ):ℤ) = p by simp))
  have z := excessIntersection g f I n 0 h hJ s p a
  have cz := congrArg C z
  refine (cast_gysinOnAt (g ≫ f) I ((I.comap f).comap g) (I.comap_comp g f).symm n h s
    (p-((0:ℕ):ℤ)) p (by simp) a).symm.trans (cz.trans ?_)
  dsimp only [C]
  rw [pow_zero, one_smul, Relative.chowChern_zero_apply]
  exact eq_of_heq ((cast_heq ..).trans (cast_heq ..))


/-- An excess line contributes the negative Cartier action of the actual
conormal kernel line, since its dual is the excess normal line. -/
theorem excessIntersection_line (h : LocallyRegularSequence I (n+1))
    (p : ℤ) (a : ChowGroup (.ofField s) (p+n)) :
    gysinOnAt (g ≫ f) I ((I.comap f).comap g) (I.comap_comp g f).symm
        (n+1) h s (p-1) (p+n) (by push_cast; omega) a =
      -separatedChowCap (((I.comap f).comap g).subschemeι ≫ s) (p-1)
        ((hasLocalFrames_one (testExcessSequence g f I).X₁).mp (HasLocalFrames.pullback (centerMap g (I.comap f))
          (excessFrames f I n 1 h hJ)))
        (cast (congrArg (Relative.fieldChow (((I.comap f).comap g).subschemeι ≫ s))
          (show p = (p-1)+1 by omega)) (refinedGysin g (I.comap f) n hJ s p a)) := by
  refine (excessIntersection g f I n 1 h hJ s p a).trans ?_
  rw [pow_one, neg_one_zsmul]
  apply congrArg Neg.neg
  exact Relative.chowChern_line_apply _ _ _ p _

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
