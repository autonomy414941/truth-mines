/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.SelfExcessConormal
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RegularTestChange
/-! # A Cartier self-test on its geometric source

For a test map factoring through a regular divisor, the center in the test
is the entire test scheme. Under this identification the refined operator
is the negative first Chern action of the pulled-back conormal. We keep the
actual closed subscheme model, including nilpotents and multiplicities. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
open NormalDeformation ChangeAmbient Projectivization ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable {k : Type u} [Field k] {X D T : Scheme.{u}}

private theorem zeroTest_push (g : T ⟶ D) (B : D.IdealSheafData) (hb : B = ⊥)
    (hr : LocallyRegularSequence B 0) [_root_.AlgebraicGeometry.IsNoetherian T]
    (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (p q : ℤ) (e : q = p + ((0 : ℕ) : ℤ)) (a : ChowGroup (.ofField s) q) :
    properChowPush (B.comap g).subschemeι s p
      (gysinOnAt g B (B.comap g) rfl 0 hr s p q e a) =
        cast (congrArg (ChowGroup (.ofField s)) (show q = p by simpa using e)) a := by
  subst B
  have hq : q = p := by simpa using e
  cases hq
  exact DFunLike.congr_fun (bottom_refinedGysin_identity g s p) a

private theorem push_degree_cast (v : X ⟶ T) [IsProper v]
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian T]
    (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (p q : ℤ) (e : p = q) (a : ChowGroup (.ofField (v ≫ s)) p) :
    properChowPush v s q (cast (congrArg (ChowGroup (.ofField (v ≫ s))) e) a) =
    cast (congrArg (ChowGroup (.ofField s)) e) (properChowPush v s p a) := by
  subst q; rfl

variable (j : D ⟶ X) [IsClosedImmersion j] (g : T ⟶ D)
local notation "I" => j.ker
local notation "J" => j.ker.comap j
local notation "P" => (j.ker.comap j).comap g
variable (h : LocallyRegularSequence j.ker 1)
  [_root_.AlgebraicGeometry.IsNoetherian T]
  (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]

private theorem cap_pull_compare {Y T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Y]
    (v : Y ⟶ T) (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType (v ≫ s)]
    [QuasiCompact (v ≫ s)] [IsSeparated (v ≫ s)]
    (p : ℤ) (M : T.Modules) (hM : IsRankOneSchemeModule M) (L : Y.Modules)
    (i : L ≅ (Scheme.Modules.pullback v).obj M) :
    separatedChowCap (v ≫ s) p
        (isRankOneSchemeModule_iso i.symm (isRankOneSchemeModule_pullback (M := M) v hM)) =
      separatedChowCap (v ≫ s) p (isRankOneSchemeModule_pullback (M := M) v hM) :=
  separatedChowCap_iso (v ≫ s) p i _ _

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- Excess one and excess zero, applied to a factored test. In particular
`g` need not be flat, and the conormal need not admit a global generator. -/
theorem divisor_self_test (p q : ℤ) (e : q = p) (a : ChowGroup (.ofField s) q) :
    properChowPush (P).subschemeι s (p-1)
      (gysinOnAt (g ≫ j) (I) (P) ((I).comap_comp g j).symm 1 h s (p-1) q (e.trans (sub_add_cancel p 1).symm) a) =
    -separatedChowCap s (p-1) (isRankOneSchemeModule_pullback g (immersionConormal_rankOne j h))
      (cast (congrArg (ChowGroup (.ofField s)) (show q = (p-1)+1 by omega)) a) := by
  let A := (Scheme.Modules.pullback j).obj (ambientIdealModule j.ker)
  let hA : IsRankOneSchemeModule A := immersionConormal_rankOne j h
  have hb := comap_kernel_self j
  have el := selfExcessConormalIso j g
  have E (q : ℤ) (eq : q = p+((0 : ℕ) : ℤ)) (a : ChowGroup (.ofField s) q) :
      properChowPush (P).subschemeι s (p-1)
        (gysinOnAt (g ≫ j) (I) (P) ((I).comap_comp g j).symm 1 h s (p-1) q (eq.trans ((add_zero p).trans (sub_add_cancel p 1).symm)) a) =
      -separatedChowCap s (p-1) (isRankOneSchemeModule_pullback g hA)
        (cast (congrArg (ChowGroup (.ofField s)) (show q = (p-1)+1 by omega)) a) := by
    subst q
    let v := (P).subschemeι
    let M := (Scheme.Modules.pullback g).obj A
    let hM : IsRankOneSchemeModule M := isRankOneSchemeModule_pullback g hA
    have hJ : LocallyRegularSequence (J) 0 := by
      rw [hb]
      exact locallyRegularSequence_bottom D
    let z := refinedGysin g (J) 0 hJ s p a
    have H := excessIntersection_line g j (I) 0 hJ s h p a
    have Z := zeroTest_push g (J) hb hJ s p _ rfl a
    change properChowPush v s p z = _ at Z
    have L := cap_pull_compare v s (p-1) M hM (testExcessSequence g j I).X₁ el
    rw [H, map_neg, L]
    apply congrArg Neg.neg
    let w := cast (congrArg (ChowGroup (.ofField (v ≫ s))) (show p = (p-1)+1 by omega)) z
    change properChowPush v s (p-1) (separatedChowCap (v ≫ s) (p-1)
      (isRankOneSchemeModule_pullback v hM) w) = _
    have projection := DFunLike.congr_fun (proper_separatedChowCap v s (p-1) hM) w
    simp only [AddMonoidHom.comp_apply] at projection
    rw [projection]
    apply congrArg (separatedChowCap s (p-1) hM)
    dsimp only [w]
    rw [push_degree_cast v s p ((p-1)+1) (sub_add_cancel p 1).symm z, Z]
    exact eq_of_heq ((cast_heq ..).trans ((cast_heq ..).trans (cast_heq ..).symm))
  exact E q (by simpa using e) a

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end
