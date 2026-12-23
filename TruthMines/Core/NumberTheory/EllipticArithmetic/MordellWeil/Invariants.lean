module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RegulatorLattice
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Rank, torsion and regulator of the Mordell–Weil group over a number field

Let `W` be an elliptic curve over a number field `K`. The Mordell–Weil theorem
makes `W(K)` a finitely generated abelian group. This file records the
invariants of `W(K)` that enter the Birch–Swinnerton-Dyer formula.

* `PointsModTorsion W` is a free `ℤ`-module of finite rank, and its rank is
  `Module.finrank ℤ W(K)` (`finrank_pointsModTorsion`).
* `nonempty_addEquiv_prod_torsion`: `W(K) ≃ ℤ^r × W(K)_tors`, and
  `index_nsmul_eq`: `[W(K) : n W(K)] = n^r · #W(K)[n]` for every `n ≠ 0`.
* `exists_basis_modTorsion`: there are `r` points whose classes form a basis of
  `W(K)` modulo torsion.
* `mordellWeilRegulator W`: the Néron–Tate regulator of `W` over `K`, the Gram
  determinant of the canonical height pairing on such a basis. It is positive
  and does not depend on the basis (`numberFieldBsdRegulator_eq_mordellWeilRegulator`).
* `numberFieldBsdRegulator_eq_index_sq_mul`: for any `r` independent points
  `Q`, the Gram determinant is `[W(K)/tors : ⟨Q⟩]² · Reg(W/K)`.

The height pairing is the `K`-relative pairing of
`Heights/CanonicalHeight.lean`, with the normalization of Dokchitser–Dokchitser.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., VIII.6.7 and VIII.9.
* T. Dokchitser and V. Dokchitser, *On the Birch–Swinnerton-Dyer quotients
  modulo squares*, Ann. of Math. 172 (2010), §2.1.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open Module

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- The Mordell–Weil group is a finitely generated `ℤ`-module. -/
instance finite_int_point : Module.Finite ℤ W.toAffine.Point :=
  Module.Finite.iff_addGroup_fg.mpr (mordellWeil W)

/-- The Mordell–Weil group modulo torsion is a finitely generated `ℤ`-module. -/
instance finite_int_pointsModTorsion : Module.Finite ℤ (PointsModTorsion W) :=
  Module.Finite.of_surjective (modTorsion W).toIntLinearMap (QuotientAddGroup.mk'_surjective _)

/-- The Mordell–Weil group modulo torsion is a free `ℤ`-module. -/
instance free_int_pointsModTorsion : Module.Free ℤ (PointsModTorsion W) :=
  have : HasUniqueDiv (PointsModTorsion W) :=
    ⟨fun _ hn a b hab ↦ eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all a b) hab⟩
  Module.free_of_finite_type_torsion_free'

omit [NumberField K] [W.IsElliptic] in
/-- Passing to the quotient by torsion does not change the rank. -/
theorem finrank_pointsModTorsion :
    finrank ℤ (PointsModTorsion W) = finrank ℤ W.toAffine.Point :=
  finrank_quotient_torsion_eq

/-- There are `r = rank W(K)` points whose classes form a basis of `W(K)` modulo torsion. -/
theorem exists_basis_modTorsion :
    ∃ P : Fin (finrank ℤ W.toAffine.Point) → W.toAffine.Point,
      LinearIndependent ℤ P ∧ pointLattice W P = ⊤ := by
  let b := Module.finBasisOfFinrankEq ℤ (PointsModTorsion W) (finrank_pointsModTorsion W)
  choose P hP using fun i ↦ QuotientAddGroup.mk'_surjective
    (AddCommGroup.torsion W.toAffine.Point) (b i)
  have hcomp : modTorsion W ∘ P = b := funext hP
  refine ⟨P, (linearIndependent_modTorsion_iff W P).mp (hcomp ▸ b.linearIndependent), ?_⟩
  rw [pointLattice_eq_span, hcomp, b.span_eq]
  rfl

/-- **Mordell–Weil, structure form.** Over a number field, `W(K) ≃ ℤ^r × W(K)_tors` with
`r = rank W(K)`. The torsion subgroup is finite by Mathlib's
`WeierstrassCurve.Affine.finite_torsion`. -/
theorem nonempty_addEquiv_prod_torsion :
    Nonempty (W.toAffine.Point ≃+
      (Fin (finrank ℤ W.toAffine.Point) → ℤ) × AddCommGroup.torsion W.toAffine.Point) := by
  let b := Module.finBasisOfFinrankEq ℤ (PointsModTorsion W) (finrank_pointsModTorsion W)
  choose P hP using fun i ↦ QuotientAddGroup.mk'_surjective
    (AddCommGroup.torsion W.toAffine.Point) (b i)
  let s : PointsModTorsion W →ₗ[ℤ] W.toAffine.Point := b.constr ℤ P
  have hs : ∀ q, modTorsion W (s q) = q := by
    intro q
    have h : (modTorsion W).toIntLinearMap ∘ₗ s = LinearMap.id :=
      b.ext fun i ↦ by simpa [s] using hP i
    exact congrArg (fun f : PointsModTorsion W →ₗ[ℤ] PointsModTorsion W ↦ f q) h
  have hmem : ∀ x : W.toAffine.Point,
      x - s (modTorsion W x) ∈ AddCommGroup.torsion W.toAffine.Point := fun x ↦
    (QuotientAddGroup.eq_zero_iff _).mp (by
      rw [QuotientAddGroup.mk_sub]
      exact sub_eq_zero.mpr (hs (modTorsion W x)).symm)
  refine ⟨{
    toFun := fun x ↦ (b.equivFun (modTorsion W x), ⟨x - s (modTorsion W x), hmem x⟩)
    invFun := fun p ↦ p.2 + s (b.equivFun.symm p.1)
    left_inv := fun x ↦ by simp
    right_inv := fun p ↦ by
      have h0 : modTorsion W (p.2 : W.toAffine.Point) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr p.2.2
      have h1 : modTorsion W ((p.2 : W.toAffine.Point) + s (b.equivFun.symm p.1)) =
          b.equivFun.symm p.1 := by
        rw [map_add, h0, zero_add, hs]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · simp only [h1, LinearEquiv.apply_symm_apply]
      · simp only [h1, add_sub_cancel_right]
    map_add' := fun x y ↦ by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · simp only [map_add, Prod.fst_add]
      · simp only [map_add, Prod.snd_add, AddSubgroup.coe_add]
        abel }⟩

/-- For a product `A ≃ ℤ^r × T` of a free group of rank `r` and a finite group and `n ≠ 0`,
`[A : n A] = n ^ r · #A[n]`. -/
private theorem index_range_nsmul_of_addEquiv {A T : Type*} [AddCommGroup A] [AddCommGroup T]
    [Finite T] {r : ℕ} (e : A ≃+ (Fin r → ℤ) × T) {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := A) n).range.index =
      n ^ r * Nat.card (nsmulAddMonoidHom (α := A) n).ker := by
  have hrange : (nsmulAddMonoidHom (α := A) n).range.map (e : A →+ (Fin r → ℤ) × T) =
      (nsmulAddMonoidHom (α := Fin r → ℤ) n).range.prod (nsmulAddMonoidHom (α := T) n).range := by
    ext x
    rw [AddSubgroup.mem_prod]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨⟨(e a).1, congrArg Prod.fst (map_nsmul e n a).symm⟩,
        ⟨(e a).2, congrArg Prod.snd (map_nsmul e n a).symm⟩⟩
    · rintro ⟨⟨u, hu⟩, ⟨t, ht⟩⟩
      refine ⟨n • e.symm (u, t), ⟨e.symm (u, t), rfl⟩, ?_⟩
      change e (n • e.symm (u, t)) = x
      rw [map_nsmul, AddEquiv.apply_symm_apply]
      exact Prod.ext hu ht
  have hker : Nat.card (nsmulAddMonoidHom (α := A) n).ker =
      Nat.card (nsmulAddMonoidHom (α := T) n).ker := by
    have hsmul : ∀ x : (nsmulAddMonoidHom (α := A) n).ker, n • e x.1 = 0 := fun x ↦
      (map_nsmul e n x.1).symm.trans ((congrArg e (AddMonoidHom.mem_ker.mp x.2)).trans (map_zero e))
    have hfst : ∀ x : (nsmulAddMonoidHom (α := A) n).ker, (e x.1).1 = 0 := fun x ↦ by
      funext i
      have h := congrFun (congrArg Prod.fst (hsmul x)) i
      simp only [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul, Prod.fst_zero, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn)
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨(e x.1).2, AddMonoidHom.mem_ker.mpr (congrArg Prod.snd (hsmul x))⟩
        invFun := fun t ↦ ⟨e.symm (0, t.1), AddMonoidHom.mem_ker.mpr ?_⟩
        left_inv := fun x ↦ Subtype.ext ?_
        right_inv := fun t ↦ Subtype.ext ?_ }
    · have ht : n • (t.1 : T) = 0 := AddMonoidHom.mem_ker.mp t.2
      change n • e.symm (0, t.1) = 0
      rw [← map_nsmul, Prod.smul_mk, smul_zero, ht, Prod.mk_zero_zero, map_zero]
    · change e.symm (0, (e x.1).2) = x.1
      rw [← hfst x, Prod.mk.eta, AddEquiv.symm_apply_apply]
    · change (e (e.symm (0, t.1))).2 = t.1
      rw [AddEquiv.apply_symm_apply]
  rw [← AddSubgroup.index_map_equiv _ e, hrange, AddSubgroup.index_prod,
    AddSubgroup.index_range_nsmul, Module.finrank_fin_fun, AddSubgroup.index_range, hker]

/-- `[W(K) : n W(K)] = n ^ r · #W(K)[n]` for every `n ≠ 0`, with `r = rank W(K)`. -/
theorem index_nsmul_eq {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index =
      n ^ finrank ℤ W.toAffine.Point *
        Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker := by
  obtain ⟨e⟩ := nonempty_addEquiv_prod_torsion W
  have : Finite (AddCommGroup.torsion W.toAffine.Point) := WeierstrassCurve.Affine.finite_torsion
  exact index_range_nsmul_of_addEquiv e hn

/-- The `n`-torsion subgroup `W(K)[n]` is finite for `n ≠ 0`. -/
theorem finite_ker_nsmul {n : ℕ} (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker := by
  have : Finite (AddCommGroup.torsion W.toAffine.Point) := WeierstrassCurve.Affine.finite_torsion
  exact Finite.of_injective
    (fun x : (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker ↦
      (⟨x.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨n, Nat.pos_of_ne_zero hn, AddMonoidHom.mem_ker.mp x.2⟩⟩ :
        AddCommGroup.torsion W.toAffine.Point))
    fun _ _ h ↦ Subtype.ext
      (congrArg (fun z : AddCommGroup.torsion W.toAffine.Point ↦ (z : W.toAffine.Point)) h)

/-- `[W(K) : 2 W(K)] = 2 ^ r · #W(K)[2]`, with `r = rank W(K)`. -/
theorem index_two_nsmul_eq :
    (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index =
      2 ^ finrank ℤ W.toAffine.Point *
        Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker :=
  index_nsmul_eq W two_ne_zero

/-- The Néron–Tate regulator `Reg(W/K)` of an elliptic curve over a number field: the Gram
determinant of the canonical height pairing on a basis of `W(K)` modulo torsion. It equals `1`
when the rank is zero. The pairing is the `K`-relative one of `Heights/CanonicalHeight.lean`; the
regulator of the degree-normalized height of Silverman VIII.9 is `[K : ℚ]⁻ʳ` times this one,
with `r = rank W(K)`. -/
noncomputable def mordellWeilRegulator : ℝ :=
  numberFieldBsdRegulator W (exists_basis_modTorsion W).choose

/-- The regulator is the Gram determinant of every basis of `W(K)` modulo torsion: it does not
depend on the basis or on the chosen lifts to points. -/
theorem numberFieldBsdRegulator_eq_mordellWeilRegulator {r : ℕ} (P : Fin r → W.toAffine.Point)
    (hP : LinearIndependent ℤ P) (htop : pointLattice W P = ⊤) :
    numberFieldBsdRegulator W P = mordellWeilRegulator W := by
  have hspan : Submodule.span ℤ (Set.range (modTorsion W ∘ P)) = ⊤ :=
    Submodule.toAddSubgroup_injective ((pointLattice_eq_span W P).symm.trans htop)
  have hr : finrank ℤ W.toAffine.Point = r := by
    rw [← finrank_pointsModTorsion, Module.finrank_eq_card_basis
      (Basis.mk ((linearIndependent_modTorsion_iff W P).mpr hP) hspan.ge), Fintype.card_fin]
  subst hr
  obtain ⟨hB, hBtop⟩ := (exists_basis_modTorsion W).choose_spec
  exact numberFieldBsdRegulator_eq_of_pointLattice_eq W _ P hB hP (htop.trans hBtop.symm)

/-- The regulator of an elliptic curve over a number field is positive. -/
theorem mordellWeilRegulator_pos : 0 < mordellWeilRegulator W :=
  numberFieldBsdRegulator_pos W (exists_basis_modTorsion W).choose_spec.1

/-- In rank zero the regulator is `1`. -/
theorem mordellWeilRegulator_eq_one_of_finrank_eq_zero (h : finrank ℤ W.toAffine.Point = 0) :
    mordellWeilRegulator W = 1 := by
  have : IsEmpty (Fin (finrank ℤ W.toAffine.Point)) := h ▸ Fin.isEmpty
  exact Matrix.det_isEmpty

/-- For `r = rank W(K)` independent points `Q`, the Gram determinant of the height pairing is
`[W(K)/tors : ⟨Q⟩]² · Reg(W/K)`. -/
theorem numberFieldBsdRegulator_eq_index_sq_mul
    (Q : Fin (finrank ℤ W.toAffine.Point) → W.toAffine.Point) (hQ : LinearIndependent ℤ Q) :
    numberFieldBsdRegulator W Q =
      ((pointLattice W Q).index : ℝ) ^ 2 * mordellWeilRegulator W := by
  obtain ⟨hB, hBtop⟩ := (exists_basis_modTorsion W).choose_spec
  have h := numberFieldBsdRegulator_eq_relIndex_sq_of_le W _ Q hB hQ (le_top.trans hBtop.ge)
  rwa [hBtop, AddSubgroup.relIndex_top_right] at h

/-- `r = rank W(K)` independent points generate a subgroup of finite index modulo torsion. -/
theorem pointLattice_index_ne_zero
    (Q : Fin (finrank ℤ W.toAffine.Point) → W.toAffine.Point) (hQ : LinearIndependent ℤ Q) :
    (pointLattice W Q).index ≠ 0 := by
  intro h0
  have h := numberFieldBsdRegulator_pos W hQ
  rw [numberFieldBsdRegulator_eq_index_sq_mul W Q hQ, h0] at h
  simp at h

end TruthMines.Core.NumberTheory.EllipticArithmetic
