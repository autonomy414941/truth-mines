module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.QuadraticRegulator
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank and regulator of the Mordell–Weil group under quadratic base change

Let `L = K(√e)` be a quadratic extension of number fields, `W` an elliptic curve over `K` with
short model `y² = x³ + A x + B`, and `Wᵉ : y² = x³ + e² A x + e³ B` its quadratic twist.
`QuadraticTwistPoints.lean` shows that the nontrivial automorphism of `L / K` fixes the image of
`W(K)` in `W(L)`, negates the image of `Wᵉ(K)`, and that the sum of the two images contains
`2 W(L)`. Hence the two images meet in two-torsion, and with the Mordell–Weil theorem:

* `finrank_quadratic_baseChange`: `rank W(L) = rank W(K) + rank Wᵉ(K)`;
* `mordellWeilRegulator_quadratic_baseChange`: there is `k ≤ ρ = rank W(L)` with
  `4 ^ k · Reg(W/L) = 2 ^ ρ · Reg(W/K) · Reg(Wᵉ/K)`. In the proof `2 ^ k` is the index of the
  image of `W(K) ⊕ Wᵉ(K)` in `W(L)` modulo torsion; the statement records only its existence;
* `exists_quadraticTwist_baseChange`: every elliptic curve over `K` and every quadratic extension
  `L / K` admit such data.

These are the Mordell–Weil counterparts of the quadratic Hasse–Weil
central-order additivity in BSD/QuadraticAnalyticDescent. That comparison
uses an explicit finite analytic-unit correction; the uncorrected bad-prime
L-series equality is not asserted.

The regulator identity is the curve-level form of the Core `regulator_relIndex_sq_quadratic`,
which is stated for given families of independent points. The regulators use the relative
normalization of `Heights/CanonicalHeight.lean`: heights over `L` are `[L : K] = 2` times the
heights over `K`, which is the source of the factor `2 ^ ρ`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Exercise 10.16, for the rank
  formula.
* Related work: K. Kramer, *Arithmetic of elliptic curves upon quadratic extension*, Trans. Amer.
  Math. Soc. 264 (1981), 121–135.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist

open WeierstrassCurve WeierstrassCurve.Affine Module

/-- If two homomorphisms into a finitely generated abelian group have joint kernel and joint
cokernel killed by two, the rank of the target is the sum of the ranks of the sources. -/
private theorem finrank_eq_add_of_two_torsion {A B M : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup M] [Module.Finite ℤ A] [Module.Finite ℤ B] [Module.Finite ℤ M]
    (f : A →+ M) (g : B →+ M)
    (hker : ∀ a b, f a + g b = 0 → a + a = 0 ∧ b + b = 0)
    (hcoker : ∀ m : M, ∃ a b, f a + g b = m + m) :
    finrank ℤ M = finrank ℤ A + finrank ℤ B := by
  let φ : A × B →ₗ[ℤ] M := f.toIntLinearMap.coprod g.toIntLinearMap
  have hφ (a : A) (b : B) : φ (a, b) = f a + g b := LinearMap.coprod_apply _ _ _
  have h2 : (2 : ℤ) ∈ nonZeroDivisors ℤ := mem_nonZeroDivisors_of_ne_zero two_ne_zero
  have hk : finrank ℤ (LinearMap.ker φ) = 0 := by
    refine Module.finrank_eq_zero_iff_isTorsion.mpr fun x ↦ ⟨⟨2, h2⟩, ?_⟩
    obtain ⟨⟨a, b⟩, hx⟩ := x
    obtain ⟨ha, hb⟩ := hker a b ((hφ a b).symm.trans (LinearMap.mem_ker.mp hx))
    refine Subtype.ext ?_
    change (2 : ℤ) • (a, b) = 0
    rw [two_smul, Prod.mk_add_mk, ha, hb]
    rfl
  have hc : finrank ℤ (M ⧸ LinearMap.range φ) = 0 := by
    refine Module.finrank_eq_zero_iff_isTorsion.mpr fun x ↦ ⟨⟨2, h2⟩, ?_⟩
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, b, hab⟩ := hcoker m
    change (2 : ℤ) • (Submodule.Quotient.mk m : M ⧸ LinearMap.range φ) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, two_smul, ← hab, ← hφ]
    exact LinearMap.mem_range_self φ (a, b)
  have hprod : finrank ℤ (A × B) = finrank ℤ A + finrank ℤ B := by
    have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.fst ℤ A B)
    rw [LinearMap.range_eq_top.mpr LinearMap.fst_surjective, finrank_top, LinearMap.ker_fst,
      LinearMap.finrank_range_of_inj LinearMap.inr_injective] at h
    exact h.symm
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  omega

variable {K L : Type*} [Field K] [NumberField K] [DecidableEq K] [Field L] [NumberField L]
  [DecidableEq L] [Algebra K L]

/-- Twice every `L`-point of a short model is the sum of a `K`-point and of the image of a
`K`-point of the quadratic twist. -/
private theorem exists_add_eq_two_nsmul_short (d : finrank K L = 2) (g : L ≃ₐ[K] L)
    (A B e : K) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e)
    (P : ((shortWeierstrassCurve A B).baseChange L).toAffine.Point) :
    ∃ (a : (shortWeierstrassCurve A B).toAffine.Point)
      (b : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point),
      baseChangePointHom L (shortWeierstrassCurve A B) a +
        (short_twist_transport A B e s hs0 hs).symm
          (baseChangePointHom L (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) b) = P + P := by
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  have : Algebra.IsQuadraticExtension K L := ⟨d⟩
  have : IsGalois K L := inferInstance
  have hg : g ≠ 1 := by
    rintro rfl
    exact hs0 (self_eq_neg.mp hsg)
  have hq := short_twist_quotient_two_torsion d g hg A B e he s hs0 hsg hs
    (QuotientAddGroup.mk P)
  have hmem : (2 : ℕ) • P ∈ short_twist_sum A B e s hs0 hs :=
    (QuotientAddGroup.eq_zero_iff _).mp hq
  obtain ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, hxy⟩ := AddSubgroup.mem_sup.mp hmem
  exact ⟨a, b, hxy.trans (two_nsmul P)⟩

/-- **Rank under quadratic base change, short model.** For `L = K(√e)` quadratic over a number
field `K`, the rank of `E : y² = x³ + A x + B` over `L` is the sum of the ranks over `K` of `E`
and of its quadratic twist `y² = x³ + e² A x + e³ B`. -/
theorem finrank_short_twist (d : finrank K L = 2) (g : L ≃ₐ[K] L)
    (A B e : K) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e) :
    finrank ℤ ((shortWeierstrassCurve A B).baseChange L).toAffine.Point =
      finrank ℤ (shortWeierstrassCurve A B).toAffine.Point +
        finrank ℤ (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point := by
  have : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic :=
    short_twist_elliptic A B e he
  let F := short_twist_transport A B e s hs0 hs
  let ι := baseChangePointHom L (shortWeierstrassCurve A B)
  let τ := F.symm.toAddMonoidHom.comp
    (baseChangePointHom L (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
  have hι : Function.Injective ι := baseChangePointHom_injective L _
  have hτ : Function.Injective τ := F.symm.injective.comp (baseChangePointHom_injective L _)
  refine finrank_eq_add_of_two_torsion ι τ (fun a b hab ↦ ?_)
    (exists_add_eq_two_nsmul_short d g A B e he s hs0 hsg hs)
  · have hfix : pointAut (shortWeierstrassCurve A B) g (ι a) = ι a :=
      pointAut_baseChangePointHom _ g a
    have hanti : pointAut (shortWeierstrassCurve A B) g (τ b) = -τ b :=
      original_image_of_twist_is_anti A B e s hs0 hs g hsg b
    have h' := congrArg (pointAut (shortWeierstrassCurve A B) g) hab
    rw [map_add, hfix, hanti, map_zero, ← sub_eq_add_neg, sub_eq_zero] at h'
    refine ⟨hι ?_, hτ ?_⟩
    · rw [map_add, map_zero]
      exact (congrArg (fun z ↦ ι a + z) h').trans hab
    · rw [map_add, map_zero]
      exact (congrArg (fun z ↦ z + τ b) h'.symm).trans hab

/-- **Rank under quadratic base change.** Let `L = K(√e)` be a quadratic extension of number
fields and `W` an elliptic curve over `K` with short model `y² = x³ + A x + B`. Then
`rank W(L) = rank W(K) + rank Wᵉ(K)`, where `Wᵉ : y² = x³ + e² A x + e³ B` is the quadratic
twist. -/
theorem finrank_quadratic_baseChange (d : finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e) :
    finrank ℤ (W.baseChange L).toAffine.Point =
      finrank ℤ W.toAffine.Point +
        finrank ℤ (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point := by
  have : (shortWeierstrassCurve A B).IsElliptic := hm ▸ (inferInstance : (C • W).IsElliptic)
  rw [← (curve_model_equiv C hm).toIntLinearEquiv.finrank_eq,
    ← (curve_model_equiv (C.baseChange L) (model_baseChange C hm)).toIntLinearEquiv.finrank_eq]
  exact finrank_short_twist d g A B e he s hs0 hsg hs

/-- A homomorphism of abelian groups carries the span of a family modulo torsion into the span
of the image family modulo torsion. -/
private theorem mk_map_mem_span {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    {ι : Type*} (P : ι → A) (a : A)
    (ha : QuotientAddGroup.mk' (AddCommGroup.torsion A) a ∈
      Submodule.span ℤ (Set.range (QuotientAddGroup.mk' (AddCommGroup.torsion A) ∘ P))) :
    QuotientAddGroup.mk' (AddCommGroup.torsion B) (f a) ∈
      Submodule.span ℤ (Set.range (QuotientAddGroup.mk' (AddCommGroup.torsion B) ∘ f ∘ P)) := by
  let fbar : A ⧸ AddCommGroup.torsion A →+ B ⧸ AddCommGroup.torsion B :=
    QuotientAddGroup.map _ _ f fun x hx ↦ f.isOfFinAddOrder hx
  have h := Submodule.mem_map_of_mem (f := fbar.toIntLinearMap) ha
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

private theorem regulator_quadratic_aux (d : finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e)
    {r n : ℕ} (hρ : finrank ℤ (W.baseChange L).toAffine.Point = r + n)
    (P : Fin r → W.toAffine.Point)
    (Q : Fin n → (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point)
    (G : Fin (r + n) → (W.baseChange L).toAffine.Point)
    (hP : LinearIndependent ℤ P) (hQ : LinearIndependent ℤ Q) (hG : LinearIndependent ℤ G)
    (hPtop : pointLattice W P = ⊤)
    (hQtop : pointLattice (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) Q = ⊤)
    (hGtop : pointLattice (W.baseChange L) G = ⊤) :
    let _ : (shortWeierstrassCurve A B).IsElliptic := hm ▸ (inferInstance : (C • W).IsElliptic)
    let _ : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic :=
      short_twist_elliptic A B e he
    ∃ k ≤ r + n, (4 : ℝ) ^ k * numberFieldBsdRegulator (W.baseChange L) G =
      2 ^ (r + n) * numberFieldBsdRegulator W P *
        numberFieldBsdRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) Q := by
  intro hS hV
  let V := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  let E := curve_model_equiv C hm
  let E' := curve_model_equiv (C.baseChange L) (model_baseChange C hm)
  let F := short_twist_transport A B e s hs0 hs
  let J := model_twist_joined W C A B e hm s hs0 hs P Q
  let ι := baseChangePointHom L W
  let τ : V.toAffine.Point →+ (W.baseChange L).toAffine.Point :=
    E'.toAddMonoidHom.comp (F.symm.toAddMonoidHom.comp (baseChangePointHom L V))
  -- the base-change maps of the two models agree
  have hcompat (x : (shortWeierstrassCurve A B).toAffine.Point) :
      E' (baseChangePointHom L (shortWeierstrassCurve A B) x) = ι (E x) := by
    have h := model_twist_joined_baseImage (L := L) W C A B e hm s hs0 hs
      (fun _ : Fin 1 ↦ curve_model_equiv C hm x) (fun j : Fin 0 ↦ j.elim0) 0
    simp only [model_twist_joined, short_twist_joined, Function.comp_apply,
      Fin.addCases_left, AddEquiv.symm_apply_apply] at h
    exact h
  have hJι (i : Fin r) : J (Fin.castAdd n i) = ι (P i) :=
    model_twist_joined_baseImage W C A B e hm s hs0 hs P Q i
  have hJτ (j : Fin n) : J (Fin.natAdd r j) = τ (Q j) := by
    simp only [J, model_twist_joined, short_twist_joined, Function.comp_apply,
      Fin.addCases_right]
    rfl
  -- twice every point is a sum of images
  have hcok (R : (W.baseChange L).toAffine.Point) : ∃ a b, ι a + τ b = R + R := by
    obtain ⟨a, b, hab⟩ := exists_add_eq_two_nsmul_short d g A B e he s hs0 hsg hs (E'.symm R)
    refine ⟨E a, b, ?_⟩
    have h := congrArg E' hab
    rw [map_add, map_add, AddEquiv.apply_symm_apply, hcompat] at h
    exact h
  -- the joined lattice contains twice the full lattice
  have h2 : (nsmulAddMonoidHom (α := PointsModTorsion (W.baseChange L)) 2).range ≤
      pointLattice (W.baseChange L) J := by
    rintro _ ⟨lam, rfl⟩
    obtain ⟨R, rfl⟩ := QuotientAddGroup.mk'_surjective _ lam
    obtain ⟨a, b, hab⟩ := hcok R
    have ha : modTorsion W a ∈ Submodule.span ℤ (Set.range (modTorsion W ∘ P)) := by
      have h : modTorsion W a ∈ pointLattice W P := hPtop ▸ AddSubgroup.mem_top _
      rwa [pointLattice_eq_span] at h
    have hb : modTorsion V b ∈ Submodule.span ℤ (Set.range (modTorsion V ∘ Q)) := by
      have h : modTorsion V b ∈ pointLattice V Q := hQtop ▸ AddSubgroup.mem_top _
      rwa [pointLattice_eq_span] at h
    rw [pointLattice_eq_span]
    change (2 : ℕ) • modTorsion (W.baseChange L) R ∈
      Submodule.span ℤ (Set.range (modTorsion (W.baseChange L) ∘ J))
    rw [two_nsmul, ← map_add, ← hab, map_add]
    refine Submodule.add_mem _ (Submodule.span_mono ?_ (mk_map_mem_span ι P a ha))
      (Submodule.span_mono ?_ (mk_map_mem_span τ Q b hb))
    · rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd n i, congrArg (modTorsion (W.baseChange L)) (hJι i)⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨Fin.natAdd r j, congrArg (modTorsion (W.baseChange L)) (hJτ j)⟩
  have hdvd : (pointLattice (W.baseChange L) J).index ∣ 2 ^ (r + n) := by
    have h := AddSubgroup.index_dvd_of_le h2
    rwa [AddSubgroup.index_range_nsmul, finrank_pointsModTorsion, hρ] at h
  obtain ⟨k, hk, hik⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have h := regulator_relIndex_sq_quadratic d g W C A B e hm he s hs0 hsg hs P Q G hP hQ hG
    (le_top.trans hGtop.ge)
  dsimp only at h
  rw [hGtop, AddSubgroup.relIndex_top_right, hik] at h
  refine ⟨k, hk, ?_⟩
  rw [← h]
  push_cast
  rw [← pow_mul, mul_comm k 2, pow_mul]
  norm_num

/-- **Regulator under quadratic base change.** Let `L = K(√e)` be a quadratic extension of number
fields, `W` an elliptic curve over `K` with short model `y² = x³ + A x + B` and
`Wᵉ : y² = x³ + e² A x + e³ B` its quadratic twist. With `ρ = rank W(L)`, there is `k ≤ ρ` such
that `4 ^ k · Reg(W/L) = 2 ^ ρ · Reg(W/K) · Reg(Wᵉ/K)`. The proof takes `2 ^ k` to be the index of
the image of `W(K) ⊕ Wᵉ(K)` in `W(L)` modulo torsion, which divides `2 ^ ρ`. The regulators use
the relative normalization of `Heights/CanonicalHeight.lean`, in which heights over `L` are twice
the heights over `K`. -/
theorem mordellWeilRegulator_quadratic_baseChange (d : finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e) :
    let _ : (shortWeierstrassCurve A B).IsElliptic := hm ▸ (inferInstance : (C • W).IsElliptic)
    let _ : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic :=
      short_twist_elliptic A B e he
    ∃ k ≤ finrank ℤ (W.baseChange L).toAffine.Point,
      (4 : ℝ) ^ k * mordellWeilRegulator (W.baseChange L) =
        2 ^ finrank ℤ (W.baseChange L).toAffine.Point * mordellWeilRegulator W *
          mordellWeilRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) := by
  intro hS hV
  have hρ := finrank_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs
  obtain ⟨P, hP, hPtop⟩ := exists_basis_modTorsion W
  obtain ⟨Q, hQ, hQtop⟩ :=
    exists_basis_modTorsion (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))
  obtain ⟨G₀, hG₀, hG₀top⟩ := exists_basis_modTorsion (W.baseChange L)
  let c := finCongr hρ.symm
  have hG : LinearIndependent ℤ (G₀ ∘ c) := hG₀.comp _ c.injective
  have hGtop : pointLattice (W.baseChange L) (G₀ ∘ c) = ⊤ := by
    rw [pointLattice_eq_span, ← Function.comp_assoc, c.surjective.range_comp,
      ← pointLattice_eq_span, hG₀top]
  obtain ⟨k, hk, h⟩ := regulator_quadratic_aux d g W C A B e hm he s hs0 hsg hs hρ P Q (G₀ ∘ c)
    hP hQ hG hPtop hQtop hGtop
  refine ⟨k, hρ ▸ hk, ?_⟩
  rw [numberFieldBsdRegulator_eq_mordellWeilRegulator _ _ hG hGtop,
    numberFieldBsdRegulator_eq_mordellWeilRegulator _ _ hP hPtop,
    numberFieldBsdRegulator_eq_mordellWeilRegulator _ _ hQ hQtop, ← hρ] at h
  exact h

/-- **Mordell–Weil under quadratic base change.** For every elliptic curve `W` over a number
field `K` and every quadratic extension `L / K` there are a short model `y² = x³ + A x + B` of
`W` and a non-square `e ∈ K` with `√e ∈ L` such that the quadratic twist
`Wᵉ : y² = x³ + e² A x + e³ B` satisfies `rank W(L) = rank W(K) + rank Wᵉ(K)` and
`4 ^ k · Reg(W/L) = 2 ^ ρ · Reg(W/K) · Reg(Wᵉ/K)` for some `k ≤ ρ = rank W(L)`. -/
theorem exists_quadraticTwist_baseChange (d : finrank K L = 2) (W : WeierstrassCurve K)
    [W.IsElliptic] :
    ∃ (C : VariableChange K) (A B e : K) (s : L)
      (_ : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic),
      C • W = shortWeierstrassCurve A B ∧ s ^ 2 = algebraMap K L e ∧
      s ∉ Set.range (algebraMap K L) ∧
      finrank ℤ (W.baseChange L).toAffine.Point =
        finrank ℤ W.toAffine.Point +
          finrank ℤ (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point ∧
      ∃ k ≤ finrank ℤ (W.baseChange L).toAffine.Point,
        (4 : ℝ) ^ k * mordellWeilRegulator (W.baseChange L) =
          2 ^ finrank ℤ (W.baseChange L).toAffine.Point * mordellWeilRegulator W *
            mordellWeilRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) := by
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  obtain ⟨C, A, B, hm⟩ := exists_short_model W
  obtain ⟨g, -, s, e, hs0, he, hsg, hs⟩ := quadratic_extension_anti_fixed_sqrt (L := L) d
  have : (shortWeierstrassCurve A B).IsElliptic := hm ▸ (inferInstance : (C • W).IsElliptic)
  refine ⟨C, A, B, e, s, short_twist_elliptic A B e he, hm, hs, ?_,
    finrank_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs,
    mordellWeilRegulator_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs⟩
  rintro ⟨x, rfl⟩
  exact hs0 (self_eq_neg.mp ((g.commutes x).symm.trans hsg))

end TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
