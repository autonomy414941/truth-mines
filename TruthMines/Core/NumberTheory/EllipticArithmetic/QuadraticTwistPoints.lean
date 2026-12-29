module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
public import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual elliptic point groups over quadratic extensions

Fixed points descend to the base field and anti-fixed points to the
quadratic twist. Trace and anti-trace show that the quotient by both
images is killed by two.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

variable {K L : Type*} [Field K] [Field L] [DecidableEq L] [Algebra K L]

/-- The actual affine point action of a field automorphism on a base-changed curve. -/
def pointAut (W : WeierstrassCurve K) (g : L ≃ₐ[K] L) :
    (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  Point.map (W' := W.toAffine) g.toAlgHom

private theorem pointAut_sq (W : WeierstrassCurve K)
    (g : L ≃ₐ[K] L) (h : g.trans g = AlgEquiv.refl)
    (P : (W.baseChange L).toAffine.Point) :
    pointAut W g (pointAut W g P) = P := by
  unfold pointAut
  rw [Point.map_map]
  have hc : g.toAlgHom.comp g.toAlgHom = AlgHom.id K L := by
    ext x
    exact congrArg (fun e : L ≃ₐ[K] L ↦ e x) h
  rw [hc]
  exact Point.map_id P

private theorem actual_point_traces (W : WeierstrassCurve K)
    (g : L ≃ₐ[K] L) (h : g.trans g = AlgEquiv.refl)
    (P : (W.baseChange L).toAffine.Point) :
    pointAut W g (P + pointAut W g P) = P + pointAut W g P ∧
    pointAut W g (P - pointAut W g P) = -(P - pointAut W g P) ∧
    (P + pointAut W g P) + (P - pointAut W g P) = 2 • P := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, pointAut_sq W g h]
    exact add_comm _ _
  · rw [map_sub, pointAut_sq W g h]
    exact (neg_sub _ _).symm
  · rw [two_nsmul]
    abel

private theorem actual_point_fixed_descent [IsGalois K L] [DecidableEq K]
    (W : WeierstrassCurve K) (P : (W.baseChange L).toAffine.Point)
    (hP : ∀ g : L ≃ₐ[K] L, pointAut W g P = P) :
    ∃ Q : (W.toAffine⁄K).Point, Point.baseChange (W' := W.toAffine) K L Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hxy (g : L ≃ₐ[K] L) : g x = x ∧ g y = y := by
      have e := hP g
      simpa only [pointAut, Point.map_some, Point.some.injEq, AlgEquiv.coe_toAlgHom]
        using e
    exact exists_baseChangePoint_some_of_coordinate_range W.toAffine h
      ((InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 (fun g ↦ (hxy g).1))
      ((InfiniteGalois.mem_range_algebraMap_iff_fixed y).2 (fun g ↦ (hxy g).2))

private theorem actual_point_degree_two_fixed_descent
    [FiniteDimensional K L] [IsGalois K L] [DecidableEq K]
    (W : WeierstrassCurve K) (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L) (hg : g ≠ 1)
    (P : (W.baseChange L).toAffine.Point) (hP : pointAut W g P = P) :
    ∃ Q : (W.toAffine⁄K).Point, Point.baseChange (W' := W.toAffine) K L Q = P := by
  have hc : Nat.card (L ≃ₐ[K] L) = 2 :=
    (IsGalois.card_aut_eq_finrank K L).trans d
  obtain ⟨u, _, hu⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).1 hc
  apply actual_point_fixed_descent W P
  intro h
  by_cases h1 : h = 1
  · rw [h1]
    exact Point.map_id P
  · rw [(hu h h1).trans (hu g hg).symm]
    exact hP

omit [DecidableEq L] in
private theorem degree_two_coeff_descent
    [FiniteDimensional K L] [IsGalois K L] (d : Module.finrank K L = 2)
    (g : L ≃ₐ[K] L) (hg : g ≠ 1) (z : L) (hz : g z = z) :
    z ∈ Set.range (algebraMap K L) := by
  have hc : Nat.card (L ≃ₐ[K] L) = 2 :=
    (IsGalois.card_aut_eq_finrank K L).trans d
  obtain ⟨u, _, hu⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).1 hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2
  intro h
  by_cases h1 : h = 1
  · rw [h1]; rfl
  · rw [(hu h h1).trans (hu g hg).symm]
    exact hz

private theorem anti_fixed_short_coordinates
    [FiniteDimensional K L] [IsGalois K L] (d : Module.finrank K L = 2)
    (g : L ≃ₐ[K] L) (hg : g ≠ 1)
    (A B e : K) (s : L) (hs : g s = -s)
    (x y : L) (hxy : ((shortWeierstrassCurve A B).baseChange L).toAffine.Nonsingular x y)
    (hp : pointAut (shortWeierstrassCurve A B) g (Point.some x y hxy) =
      -(Point.some x y hxy)) :
    ∃ a b : K, algebraMap K L a = algebraMap K L e * x ∧
      algebraMap K L b = algebraMap K L e * s * y := by
  have hcoords : g x = x ∧ g y = -y := by
    have eqn := hp
    simp only [pointAut, Point.map_some, Point.neg_some, Point.some.injEq,
      AlgEquiv.coe_toAlgHom] at eqn
    refine ⟨eqn.1, ?_⟩
    simpa [Affine.negY, shortWeierstrassCurve, WeierstrassCurve.baseChange] using eqn.2
  have hx : g (algebraMap K L e * x) = algebraMap K L e * x := by
    rw [map_mul, g.commutes, hcoords.1]
  have hy : g (algebraMap K L e * s * y) = algebraMap K L e * s * y := by
    rw [map_mul, map_mul, g.commutes, hs, hcoords.2]
    ring
  obtain ⟨a, ha⟩ := degree_two_coeff_descent d g hg _ hx
  obtain ⟨b, hb⟩ := degree_two_coeff_descent d g hg _ hy
  exact ⟨a, b, ha, hb⟩

private theorem anti_fixed_short_twist_equation
    [FiniteDimensional K L] [IsGalois K L] (d : Module.finrank K L = 2)
    (g : L ≃ₐ[K] L) (hg : g ≠ 1)
    (A B e : K) (s : L) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e)
    (x y : L) (hxy : ((shortWeierstrassCurve A B).baseChange L).toAffine.Nonsingular x y)
    (hp : pointAut (shortWeierstrassCurve A B) g (Point.some x y hxy) =
      -(Point.some x y hxy)) :
    ∃ a b : K, algebraMap K L a = algebraMap K L e * x ∧
      algebraMap K L b = algebraMap K L e * s * y ∧
      b ^ 2 = a ^ 3 + (e ^ 2 * A) * a + e ^ 3 * B := by
  obtain ⟨a,b,ha,hb⟩ := anti_fixed_short_coordinates d g hg A B e s hsg x y hxy hp
  refine ⟨a,b,ha,hb,(algebraMap K L).injective ?_⟩
  have h0 : y ^ 2 = x ^ 3 + algebraMap K L A * x + algebraMap K L B := by
    have h := (Affine.nonsingular_iff' _ ..).mp hxy |>.1
    simpa [Affine.equation_iff, shortWeierstrassCurve, WeierstrassCurve.baseChange]
      using h
  simp only [map_pow, map_add, map_mul, ha, hb]
  calc
    (algebraMap K L e * s * y) ^ 2 = (algebraMap K L e) ^ 3 * y ^ 2 := by
      simp only [mul_pow, hs]
      ring
    _ = _ := by rw [h0]; ring

/-- Compatibility of the short Weierstrass equation with change of coefficients. -/
theorem shortWeierstrassCurve_map_ringHom
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A B : R) :
    (shortWeierstrassCurve A B).map f = shortWeierstrassCurve (f A) (f B) := by
  ext <;> simp [shortWeierstrassCurve,WeierstrassCurve.map]

/-- The actual discriminant scales by the sixth power of the twist radicand. -/
theorem shortWeierstrassCurve_twist_delta
    {R : Type*} [CommRing R] (A B e : R) :
    (shortWeierstrassCurve (e^2*A) (e^3*B)).Δ =
      e^6*(shortWeierstrassCurve A B).Δ := by
  simp [shortWeierstrassCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

/-- A nonzero quadratic twist preserves ellipticity of a short Weierstrass model. -/
theorem short_twist_elliptic (A B e : K)
    [(shortWeierstrassCurve A B).IsElliptic] (he : e ≠ 0) :
    (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic := by
  have hd : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).Δ =
      e ^ 6 * (shortWeierstrassCurve A B).Δ := shortWeierstrassCurve_twist_delta A B e
  rw [WeierstrassCurve.isElliptic_iff, hd]
  exact ((isUnit_iff_ne_zero.mpr he).pow 6).mul (shortWeierstrassCurve A B).isUnit_Δ

omit [DecidableEq L] in
/-- Scaling the genuine twist over the extension recovers the original equation. -/
theorem short_twist_change (A B e : K) (s : L) (hs0 : s ≠ 0)
    (hs : s ^ 2 = algebraMap K L e) :
    (⟨Units.mk0 s hs0, 0, 0, 0⟩ : VariableChange L) •
      (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).baseChange L =
      (shortWeierstrassCurve A B).baseChange L := by
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, shortWeierstrassCurve, WeierstrassCurve.baseChange,
    Units.val_inv_eq_inv_val] <;> rw [← hs] <;> field_simp

/-- Over the quadratic field, the original and twisted point groups are additively equivalent. -/
def short_twist_transport (A B e : K) (s : L) (hs0 : s ≠ 0)
    (hs : s ^ 2 = algebraMap K L e) :
    ((shortWeierstrassCurve A B).baseChange L).toAffine.Point ≃+
      ((shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).baseChange L).toAffine.Point :=
  (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine
    (short_twist_change A B e s hs0 hs).symm)).trans
    (variableChangePointEquiv ⟨Units.mk0 s hs0, 0, 0, 0⟩
      ((shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).baseChange L))

private theorem short_twist_transport_some
    (A B e : K) (s : L) (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap K L e)
    (x y : L) (h : ((shortWeierstrassCurve A B).baseChange L).toAffine.Nonsingular x y) :
    ∃ h' : ((shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).baseChange L).toAffine.Nonsingular
      (algebraMap K L e * x) (algebraMap K L e * s * y),
      short_twist_transport A B e s hs0 hs (Point.some x y h) =
        Point.some (algebraMap K L e * x) (algebraMap K L e * s * y) h' := by
  have hs3 : s ^ 3 = algebraMap K L e * s := by rw [← hs]; ring
  have raw : ∃ h' : ((shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).baseChange L).toAffine.Nonsingular
      (s ^ 2 * x + 0) (s ^ 3 * y + s ^ 2 * 0 * x + 0),
      short_twist_transport A B e s hs0 hs (Point.some x y h) =
        Point.some (s ^ 2 * x + 0) (s ^ 3 * y + s ^ 2 * 0 * x + 0) h' := ⟨_, rfl⟩
  simpa only [mul_zero, zero_mul, add_zero, hs, hs3] using raw

/-- Anti-invariant points in the quadratic extension descend on the quadratic twist. -/
theorem anti_fixed_short_twist_point_descent
    [FiniteDimensional K L] [IsGalois K L] [DecidableEq K] (d : Module.finrank K L = 2)
    (g : L ≃ₐ[K] L) (hg : g ≠ 1) (A B e : K) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e)
    (P : ((shortWeierstrassCurve A B).baseChange L).toAffine.Point)
    (hP : pointAut (shortWeierstrassCurve A B) g P = -P) :
    ∃ Q : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point,
      baseChangePointHom L (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) Q =
        short_twist_transport A B e s hs0 hs P := by
  let Wd := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  let _ : Wd.IsElliptic := short_twist_elliptic A B e he
  cases P with
  | zero =>
    refine ⟨0, ?_⟩
    change baseChangePointHom L Wd 0 = short_twist_transport A B e s hs0 hs 0
    rw [map_zero, map_zero]
  | some x y hxy =>
    obtain ⟨a,b,ha,hb,hab⟩ := anti_fixed_short_twist_equation d g hg A B e s
      hsg hs x y hxy hP
    have hn : Wd.toAffine.Nonsingular a b := by
      apply Affine.equation_iff_nonsingular.mp
      simpa [Affine.equation_iff, Wd, shortWeierstrassCurve] using hab
    refine ⟨Point.some a b hn, ?_⟩
    obtain ⟨_, h1⟩ := baseChangePointHom_some L Wd hn
    obtain ⟨_, h2⟩ := short_twist_transport_some A B e s hs0 hs x y hxy
    rw [h1, h2, Point.some.injEq]
    exact ⟨ha,hb⟩

omit [DecidableEq L] in
private theorem degree_two_sq [FiniteDimensional K L] [IsGalois K L]
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L) :
    g.trans g = AlgEquiv.refl := by
  have hc : Nat.card (L ≃ₐ[K] L) = 2 :=
    (IsGalois.card_aut_eq_finrank K L).trans d
  have h : g ^ 2 = 1 := by rw [← hc]; exact pow_card_eq_one'
  ext x
  change g (g x) = x
  simpa only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply]
    using congrArg (fun e : L ≃ₐ[K] L ↦ e x) h

private theorem short_twist_two_decomposition
    [FiniteDimensional K L] [IsGalois K L] [DecidableEq K]
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L) (hg : g ≠ 1)
    (A B e : K) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e)
    (P : ((shortWeierstrassCurve A B).baseChange L).toAffine.Point) :
    ∃ (Q : ((shortWeierstrassCurve A B).toAffine⁄K).Point)
      (R : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point),
      Point.baseChange (W' := (shortWeierstrassCurve A B).toAffine) K L Q +
        (short_twist_transport A B e s hs0 hs).symm
          (baseChangePointHom L (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) R) =
        2 • P := by
  let W := shortWeierstrassCurve A B
  have tr := actual_point_traces W g (degree_two_sq d g) P
  obtain ⟨Q,hQ⟩ := actual_point_degree_two_fixed_descent W d g hg
    (P + pointAut W g P) tr.1
  obtain ⟨R,hR⟩ := anti_fixed_short_twist_point_descent d g hg A B e he s hs0 hsg hs
    (P - pointAut W g P) tr.2.1
  refine ⟨Q,R,?_⟩
  rw [hQ, hR, AddEquiv.symm_apply_apply]
  exact tr.2.2

/-- The actual sum of the images of base points and twisted base points. -/
def short_twist_sum
    [DecidableEq K] (A B e : K) (s : L) (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap K L e) :
    AddSubgroup ((shortWeierstrassCurve A B).baseChange L).toAffine.Point :=
  (baseChangePointHom L (shortWeierstrassCurve A B)).range ⊔
    ((short_twist_transport A B e s hs0 hs).symm.toAddMonoidHom.comp
      (baseChangePointHom L (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))).range

/-- The quotient by the two full actual point images is annihilated by two. -/
theorem short_twist_quotient_two_torsion
    [FiniteDimensional K L] [IsGalois K L] [DecidableEq K]
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L) (hg : g ≠ 1)
    (A B e : K) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e) :
    ∀ z : ((shortWeierstrassCurve A B).baseChange L).toAffine.Point ⧸
      short_twist_sum A B e s hs0 hs, (2 : ℕ) • z = 0 := by
  let H := short_twist_sum A B e s hs0 hs
  intro z
  refine Quotient.inductionOn z ?_
  intro P
  obtain ⟨Q,R,h⟩ := short_twist_two_decomposition d g hg A B e he s hs0 hsg hs P
  have hbase :
      Point.baseChange (W' := (shortWeierstrassCurve A B).toAffine) K L Q ∈
        (baseChangePointHom L (shortWeierstrassCurve A B)).range := by
    rw [baseChangePointHom_range_eq]
    exact ⟨Q, rfl⟩
  have hm : (2 : ℕ) • P ∈ H :=
    AddSubgroup.mem_sup.mpr ⟨_, hbase, _, ⟨R, rfl⟩, h⟩
  change (2 : ℕ) • (QuotientAddGroup.mk' H P) = 0
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff ((2 : ℕ) • P)).mpr hm

/-- Every point from the base field is fixed by its extension automorphisms. -/
theorem pointAut_baseChangePointHom [DecidableEq K]
    (W : WeierstrassCurve K) (g : L ≃ₐ[K] L) (Q : W.toAffine.Point) :
    pointAut W g (baseChangePointHom L W Q) = baseChangePointHom L W Q := by
  cases Q with
  | zero =>
    change pointAut W g (baseChangePointHom L W 0) = baseChangePointHom L W 0
    simp only [map_zero]
  | some x y h =>
    obtain ⟨_, hh⟩ := baseChangePointHom_some L W h
    rw [hh]
    simp only [pointAut, Point.map_some, AlgEquiv.coe_toAlgHom, g.commutes]

private theorem short_twist_galois_sign
    (A B e : K) (s : L) (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap K L e)
    (g : L ≃ₐ[K] L) (hsg : g s = -s)
    (P : ((shortWeierstrassCurve A B).baseChange L).toAffine.Point) :
    pointAut (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) g
      (short_twist_transport A B e s hs0 hs P) =
    -short_twist_transport A B e s hs0 hs
      (pointAut (shortWeierstrassCurve A B) g P) := by
  cases P with
  | zero =>
    change pointAut (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) g
      (short_twist_transport A B e s hs0 hs 0) =
      -short_twist_transport A B e s hs0 hs (pointAut (shortWeierstrassCurve A B) g 0)
    simp only [map_zero, neg_zero]
  | some x y hx =>
    obtain ⟨_, h₁⟩ := short_twist_transport_some A B e s hs0 hs x y hx
    have hmap : ∃ h' : ((shortWeierstrassCurve A B).baseChange L).toAffine.Nonsingular (g x) (g y),
        pointAut (shortWeierstrassCurve A B) g (Point.some x y hx) =
          Point.some (g x) (g y) h' := ⟨_, rfl⟩
    obtain ⟨hy, hmap⟩ := hmap
    obtain ⟨_, h₂⟩ := short_twist_transport_some A B e s hs0 hs (g x) (g y) hy
    rw [h₁, hmap, h₂]
    simp only [pointAut, Point.map_some, Point.neg_some, Point.some.injEq,
      AlgEquiv.coe_toAlgHom]
    constructor
    · rw [map_mul, g.commutes]
    · simp [map_mul, g.commutes, hsg, Affine.negY, shortWeierstrassCurve,
        WeierstrassCurve.baseChange]

/-- Twisted base points become anti-fixed under a nontrivial quadratic conjugation. -/
theorem original_image_of_twist_is_anti [DecidableEq K]
    (A B e : K) (s : L) (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap K L e)
    (g : L ≃ₐ[K] L) (hsg : g s = -s)
    (Q : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point) :
    let P := (short_twist_transport A B e s hs0 hs).symm
      (baseChangePointHom L (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) Q)
    pointAut (shortWeierstrassCurve A B) g P = -P := by
  let F := short_twist_transport A B e s hs0 hs
  let T := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  let P := F.symm (baseChangePointHom L T Q)
  change pointAut (shortWeierstrassCurve A B) g P = -P
  have hF : F P = baseChangePointHom L T Q := F.apply_symm_apply _
  have hh := short_twist_galois_sign A B e s hs0 hs g hsg P
  change pointAut T g (F P) = -F (pointAut (shortWeierstrassCurve A B) g P) at hh
  rw [hF, pointAut_baseChangePointHom] at hh
  apply F.injective
  rw [map_neg, hF]
  simpa only [neg_neg] using congrArg Neg.neg hh.symm

/-- Concatenate the two actual point families over the quadratic field. -/
def short_twist_joined [DecidableEq K] {r n : ℕ}
    (A B e : K) (s : L) (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap K L e)
    (P : Fin r → (shortWeierstrassCurve A B).toAffine.Point)
    (Q : Fin n → (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point) :
    Fin (r + n) → ((shortWeierstrassCurve A B).baseChange L).toAffine.Point :=
  Fin.addCases
    (fun i ↦ baseChangePointHom L (shortWeierstrassCurve A B) (P i))
    (fun j ↦ (short_twist_transport A B e s hs0 hs).symm
      (baseChangePointHom L (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) (Q j)))

/-- The additive point equivalence attached to a certified Weierstrass coordinate change. -/
def curve_model_equiv {F : Type*} [Field F] [DecidableEq F]
    {U V : WeierstrassCurve F} (C : VariableChange F) (h : C • V = U) :
    U.toAffine.Point ≃+ V.toAffine.Point :=
  (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine h.symm)).trans
    (variableChangePointEquiv C V)

/-- Every Weierstrass equation over a characteristic-zero field admits a short model. -/
theorem exists_short_model [CharZero K] (W : WeierstrassCurve K) :
    ∃ (C : VariableChange K) (A B : K), C • W = shortWeierstrassCurve A B := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : K) := invertibleOfNonzero (by norm_num)
  obtain ⟨C,hC⟩ := W.exists_variableChange_isShortNF
  let _ : (C • W).IsShortNF := hC
  refine ⟨C, (C • W).a₄, (C • W).a₆, ?_⟩
  ext <;> simp [shortWeierstrassCurve, a₂_of_isShortNF]

omit [DecidableEq L] in
/-- A certified change of Weierstrass coordinates commutes with field extension. -/
theorem model_baseChange {U V : WeierstrassCurve K}
    (C : VariableChange K) (h : C • V = U) :
    C.baseChange L • V.baseChange L = U.baseChange L := by
  change C.map (algebraMap K L) • V.map (algebraMap K L) = U.map (algebraMap K L)
  rw [map_variableChange, h]

private theorem curve_model_equiv_some {F : Type*} [Field F] [DecidableEq F]
    {U V : WeierstrassCurve F} (C : VariableChange F) (h : C • V = U)
    (x y : F) (p : U.toAffine.Nonsingular x y) :
    ∃ p' : V.toAffine.Nonsingular (variableChangeX C x) (variableChangeY C x y),
      curve_model_equiv C h (Point.some x y p) =
        Point.some (variableChangeX C x) (variableChangeY C x y) p' := ⟨_, rfl⟩

private theorem curve_model_baseChange_compat [DecidableEq K] {U V : WeierstrassCurve K}
    (C : VariableChange K) (h : C • V = U) (P : U.toAffine.Point) :
    curve_model_equiv (C.baseChange L) (model_baseChange C h)
      (baseChangePointHom L U P) =
      baseChangePointHom L V (curve_model_equiv C h P) := by
  cases P with
  | zero =>
    change curve_model_equiv (C.baseChange L) (model_baseChange C h)
      (baseChangePointHom L U 0) = baseChangePointHom L V (curve_model_equiv C h 0)
    simp only [map_zero]
  | some x y hp =>
    obtain ⟨hU,hUeq⟩ := baseChangePointHom_some L U hp
    obtain ⟨hV,hVeq⟩ := curve_model_equiv_some C h x y hp
    obtain ⟨_, hVLeq⟩ := baseChangePointHom_some L V hV
    obtain ⟨_, hMeq⟩ := curve_model_equiv_some (C.baseChange L) (model_baseChange C h)
      (algebraMap K L x) (algebraMap K L y) hU
    rw [hUeq, hVeq, hVLeq, hMeq, Point.some.injEq]
    simp [variableChangeX, variableChangeY, VariableChange.baseChange, VariableChange.map,
      Units.coe_map]

/-- The joined base and twist families transported to the original equation. -/
def model_twist_joined [DecidableEq K] {r n : ℕ}
    (W : WeierstrassCurve K) (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (s : L) (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap K L e)
    (P : Fin r → W.toAffine.Point)
    (Q : Fin n → (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point) :
    Fin (r+n) → (W.baseChange L).toAffine.Point :=
  curve_model_equiv (C.baseChange L) (model_baseChange C hm) ∘
    short_twist_joined A B e s hs0 hs ((curve_model_equiv C hm).symm ∘ P) Q

omit [DecidableEq L] in
/-- A separable quadratic extension admits a nonzero square root of a base
element that is negated by the nontrivial involution. In characteristic two
this means it is fixed, not that it generates the extension. -/
theorem quadratic_extension_anti_fixed_sqrt [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (d : Module.finrank K L = 2) :
    ∃ g : L ≃ₐ[K] L, g ≠ 1 ∧ ∃ (s : L) (e : K),
      s ≠ 0 ∧ e ≠ 0 ∧ g s = -s ∧ s ^ 2 = algebraMap K L e := by
  let _ : Algebra.IsQuadraticExtension K L := ⟨d⟩
  let _ : IsGalois K L := inferInstance
  have hc : Nat.card (L ≃ₐ[K] L) = 2 := (IsGalois.card_aut_eq_finrank K L).trans d
  obtain ⟨g,hg,_⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).1 hc
  have hn : ∃ x : L, g x ≠ x := by
    by_contra! h
    apply hg
    ext x
    exact h x
  obtain ⟨x,hx⟩ := hn
  let s := x - g x
  have hs : s ≠ 0 := sub_ne_zero.mpr hx.symm
  have hgg : g (g x) = x := congrArg (fun e : L ≃ₐ[K] L ↦ e x) (degree_two_sq d g)
  have hsg : g s = -s := by
    change g (x - g x) = -(x - g x)
    rw [map_sub, hgg, neg_sub]
  obtain ⟨e,he⟩ := degree_two_coeff_descent d g hg (s^2) (by rw [map_pow, hsg, neg_sq])
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, map_zero] at he
    exact pow_ne_zero 2 hs he.symm
  exact ⟨g,hg,s,e,hs,he0,hsg,he.symm⟩

/-- The first summand in the joined family is the native base-field embedding. -/
theorem model_twist_joined_baseImage [DecidableEq K] {r n : ℕ}
    (W : WeierstrassCurve K) (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (s : L) (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap K L e)
    (P : Fin r → W.toAffine.Point)
    (Q : Fin n → (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point)
    (i : Fin r) :
    model_twist_joined W C A B e hm s hs0 hs P Q (Fin.castAdd n i) =
      baseChangePointHom L W (P i) := by
  simp only [model_twist_joined, short_twist_joined,
    Function.comp_apply, Fin.addCases_left]
  rw [curve_model_baseChange_compat C hm, AddEquiv.apply_symm_apply]

end TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
