/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExpectedIncidenceDimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SimultaneousChowSplitting

/-! # Top Chern classes and the scheme-theoretic zero locus

Stacks Project, Lemma 42.44.1 (Tag 0FA9): for a finite locally free sheaf
and a section with the expected dimension bound, the top Chern class of the
ambient fundamental cycle is the embedded fundamental cycle of its zeros.
Only the stalks at generic points of the zeros of the expected dimension
must be complete intersections. All Chow groups have integral coefficients. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open Projectivization Relative ProjectiveSpace VectorSection
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def ExpectedRank (K : Type u) [Field K] (r : ℕ) : Prop :=
  ∀ {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    {E : X.Modules} (h : HasLocalFrames E r) (v : Γ(E,⊤)) (k : ℤ),
    letI := noetherianOverField s
    (∀ x, (CycleDimensionFunction.ofField s).dim x ≤ k+r) →
    (∀ z : (zeroIdeal h v).subscheme, (CycleDimensionFunction.ofField s).dim ((zeroIdeal h v).subschemeι z) ≤ k) →
    RegularZeroAtExpectedPoints (.ofField s) k r (zeroIdeal h v) →
    chowChernFamily E s r h r (fieldFundamentalFamily s) k =
      fieldClosedFundamentalFamily s (zeroIdeal h v) k

private theorem rankZero_expected : ExpectedRank K 0 := by
  intro X s _ _ _ E h v k _ _ _
  let := noetherianOverField s
  have e : (𝟙 E : E ⟶ E)=0 := (isZero_of_rankZero h).eq_of_src _ _
  have hv : v=0 := congrArg (fun m : E ⟶ E ↦ m.app ⊤ v) e
  rw [(zeroIdeal_eq_bot_iff h v).mpr hv,chowChernFamily_zero,AddMonoidHom.id_apply]
  have hb : closedSubschemeCycle (⊥ : X.IdealSheafData)=fundamentalCycle X := by
    rw [←Scheme.Hom.ker_eq_bot_of_isIso (𝟙 X),closedSubschemeCycle_kernel]
    ext x
    exact cycleExtend_apply_image (X:=X) (Y:=X) ⟨𝟙 X,(Scheme.Hom.isClosedEmbedding (𝟙 X)).injective⟩ _ x
  exact congrArg (fun c ↦ QuotientAddGroup.mk (cycleDimensionPart (.ofField s) k c)) hb.symm

private theorem expected_step {d : ℕ} (hd : 0<d) (ih : ExpectedRank K d) : ExpectedRank K (d+1) := by
  intro X s _ _ _ E h v k hX hZ hr
  let := noetherianOverField s
  have : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  let p := projection E (d+1) h
  let T : ProjectiveSheafTower p d := .bundle E d h
  obtain ⟨hp,hf,rp⟩ := T.geometry s
  let t := p ≫ s
  let := noetherianOverField t
  let q := tautologicalQuotient E (d+1) h
  let S := kernelSequence q
  have hs : LocallySplit S := universalQuotientLocallySplit E d h
  have he : HasLocalFrames S.X₂ (d+1) := h.pullback p
  have hl : HasLocalFrames S.X₃ 1 := (hasLocalFrames_one _).mpr (twist_isLine E (d+1) h 1)
  have hk : HasLocalFrames S.X₁ d := tautologicalKernelFrames E d h
  let m := pullModuleSection p E ⊤ v
  let I := zeroIdeal h v
  let J := zeroIdeal hl (S.g.app ⊤ m)
  let δ := CycleDimensionFunction.ofField t
  let a := k+(d:ℤ)
  have hP (x) : δ.dim x ≤ (a+d)+1 := by
    have H := fieldDimension_le_base_add s rp x
    have B := hX (p x)
    change δ.dim x ≤ (CycleDimensionFunction.ofField s).dim (p x)+d at H
    dsimp only [a]
    omega
  have hmr : ∀ z : J.subscheme, a+d ≤ δ.dim (J.subschemeι z) →
      HasRegularEquationsAt J (J.subschemeι z) 1 := by
    intro z hz
    apply incidence_regular_at h v hl z
    intro hx
    obtain ⟨y,hy⟩ := I.range_subschemeι.ge hx
    have B := hZ y
    have H := fieldDimension_le_base_add s rp (J.subschemeι z)
    change I.subschemeι y = p (J.subschemeι z) at hy
    change (CycleDimensionFunction.ofField s).dim (I.subschemeι y) ≤ k at B
    rw [hy] at B
    change δ.dim (J.subschemeι z) ≤ (CycleDimensionFunction.ofField s).dim (p (J.subschemeι z))+d at H
    dsimp only [a] at hz
    omega
  obtain ⟨hY,regY⟩ := expected_divisor_of_regular_at δ (a+d) J hP hmr
  have heq : I.comap p=zeroIdeal he m := zeroIdeal_comap p h v
  have hzp : ∀ z : (zeroIdeal he m).subscheme,δ.dim ((zeroIdeal he m).subschemeι z) ≤ a := by
    rw [←heq]
    exact fieldDimension_bound_comap p s rp hZ
  have hregp : RegularZeroAtExpectedPoints δ a (d+1) (zeroIdeal he m) := by
    rw [←heq]
    exact expectedRegular_flat p s rp hZ hr
  let i := quotientZeroι S hl m
  let := noetherianOverField (i ≫ t)
  let w := residualSection S hs hl m
  have hres : RegularZeroAtExpectedPoints (.ofField (i ≫ t)) a d (zeroIdeal (hk.pullback i) w) := by
    rw [←ofField_onClosed i t]
    exact residual_expected_regular S hs hk he hl m δ a hzp hregp
  have hresZ : ∀ z : (zeroIdeal (hk.pullback i) w).subscheme,
      (CycleDimensionFunction.ofField (i ≫ t)).dim ((zeroIdeal (hk.pullback i) w).subschemeι z) ≤ a := by
    rw [residual_zeroIdeal S hs hk he hl m,←ofField_onClosed i t]
    intro z
    let y := ((zeroIdeal he m).comap i).subschemeι z
    have hmem := ((zeroIdeal he m).comap i).range_subschemeι.le (Set.mem_range_self z)
    rw [Scheme.IdealSheafData.support_comap] at hmem
    obtain ⟨u,eu⟩ := (zeroIdeal he m).range_subschemeι.ge hmem
    change δ.dim (i y) ≤ a
    rw [←eu]
    exact hzp u
  have hresX : ∀ y, (CycleDimensionFunction.ofField (i ≫ t)).dim y ≤ a+d := by
    rw [←ofField_onClosed i t]
    exact hY
  have cr := ih (i ≫ t) (hk.pullback i) w a hresX hresZ hres
  have cq := lineChern_expectedZero t hl (S.g.app ⊤ m) (a+d) hP hY regY
  have he' : HasLocalFrames S.X₂ (1+d) := Nat.add_comm d 1 ▸ he
  have cp : chowChernFamily S.X₂ t (d+1) he (d+1) (fieldFundamentalFamily t) a =
      fieldClosedFundamentalFamily t (zeroIdeal he m) a := by
    simpa only [Nat.add_comm 1 d] using topChern_quotient_induction t S hs hk he' hl m a cq cr
  obtain ⟨_,hrp⟩ := T.homogeneousRetracts s k
  apply hrp.injective
  have eq1 := congrFun (chowChernFamily_flat p E t s rfl (d+1) h rp (d+1) (fieldFundamentalFamily s)) a
  rw [flatPull_fundamentalFamily] at eq1
  have eq2 := congrFun (flatPull_closedFundamentalFamily p s rp I) a
  rw [Graded.pull_apply p s t rfl rp a k rfl] at eq1 eq2
  exact eq1.trans (cp.trans ((congrArg (fun M ↦ fieldClosedFundamentalFamily t M a) heq.symm).trans eq2.symm))

private theorem expected_all_ranks (r : ℕ) : ExpectedRank K r := by
  induction r with
  | zero => exact rankZero_expected
  | succ d ih =>
    cases d with
    | zero =>
      intro X s _ _ _ E h v k hX hZ hr
      exact lineChern_expectedZero s h v k hX hZ hr
    | succ n => exact expected_step (Nat.succ_pos n) ih

/-- The top Chern class computes the actual integral fundamental cycle of the
scheme of zeros, including generic lengths. Valid over arbitrary fields,
for nonreduced as well as mixed-dimensional schemes, in all finite ranks. -/
theorem topChern_expectedZero {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] {E : X.Modules}
    {r : ℕ} (h : HasLocalFrames E r) (v : Γ(E,⊤)) (k : ℤ)
    (hX : ∀ x, (CycleDimensionFunction.ofField s).dim x ≤ k+r)
    (hZ : letI := noetherianOverField s; ∀ z : (zeroIdeal h v).subscheme,
      (CycleDimensionFunction.ofField s).dim ((zeroIdeal h v).subschemeι z) ≤ k)
    (hr : letI := noetherianOverField s; RegularZeroAtExpectedPoints (.ofField s) k r (zeroIdeal h v)) :
    letI := noetherianOverField s
    chowChernFamily E s r h r (fieldFundamentalFamily s) k =
      fieldClosedFundamentalFamily s (zeroIdeal h v) k :=
  expected_all_ranks r s h v k hX hZ hr

/-- The individual Chow group form on any separated finite-type test scheme
over the field, for a section of the pullback of a bundle. No flatness of the
test morphism is required; constant rank is needed only on the test scheme. The index is exactly n-r on both sides. -/
theorem chowChern_of_section_zeros {X Y : Scheme.{u}} (f : Y ⟶ X)
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    {E : X.Modules} {r : ℕ} (h : HasLocalFrames ((Scheme.Modules.pullback f).obj E) r)
    (v : Γ((Scheme.Modules.pullback f).obj E,⊤)) (n : ℤ)
    (hY : ∀ y, (CycleDimensionFunction.ofField s).dim y ≤ n)
    (hZ : letI := noetherianOverField s; ∀ z : (zeroIdeal h v).subscheme,
      (CycleDimensionFunction.ofField s).dim ((zeroIdeal h v).subschemeι z) ≤ n-r)
    (hr : letI := noetherianOverField s; RegularZeroAtExpectedPoints (.ofField s) (n-r) r
      (zeroIdeal h v)) :
    letI := noetherianOverField s
    chowChern ((Scheme.Modules.pullback f).obj E) s r h r n (fieldFundamentalFamily s n) =
      fieldClosedFundamentalFamily s (zeroIdeal h v) (n-r) := by
  let := noetherianOverField s
  rw [chowChern_evaluate]
  exact topChern_expectedZero s h v (n-r) (by simpa using hY) hZ hr

/-- The same identity written as the actual proper push along the scheme of zeros. -/
theorem chowChern_of_section_zeros_push {X Y : Scheme.{u}} (f : Y ⟶ X)
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    {E : X.Modules} {r : ℕ} (h : HasLocalFrames ((Scheme.Modules.pullback f).obj E) r)
    (v : Γ((Scheme.Modules.pullback f).obj E,⊤)) (n : ℤ)
    (hY : ∀ y, (CycleDimensionFunction.ofField s).dim y ≤ n)
    (hZ : letI := noetherianOverField s; ∀ z : (zeroIdeal h v).subscheme,
      (CycleDimensionFunction.ofField s).dim ((zeroIdeal h v).subschemeι z) ≤ n-r)
    (hr : letI := noetherianOverField s; RegularZeroAtExpectedPoints (.ofField s) (n-r) r
      (zeroIdeal h v)) :
    letI := noetherianOverField s
    let I := zeroIdeal h v
    letI := noetherianOverField (I.subschemeι ≫ s)
    chowChern ((Scheme.Modules.pullback f).obj E) s r h r n (fieldFundamentalFamily s n) =
      ChowPush.properChowPushOver I.subschemeι s (I.subschemeι ≫ s) rfl (n-r)
        (fieldFundamentalFamily (I.subschemeι ≫ s) (n-r)) := by
  let := noetherianOverField s
  let I := zeroIdeal h v
  let := noetherianOverField (I.subschemeι ≫ s)
  rw [chowChern_of_section_zeros f s h v n hY hZ hr]
  have eq := congrFun (closedPush_fundamentalFamily I.subschemeι s) (n-r)
  rw [I.ker_subschemeι] at eq
  change fieldClosedFundamentalFamily s I (n-r) =
    (Graded.push I.subschemeι s (I.subschemeι ≫ s) rfl (fieldFundamentalFamily (I.subschemeι ≫ s))) (n-r)
  exact eq.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
