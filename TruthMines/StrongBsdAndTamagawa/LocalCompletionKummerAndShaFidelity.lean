module

public import TruthMines.StrongBsdAndTamagawa.KummerTwoSelmerAndCongruentRankZero
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# Classical Completion-Closure Fidelity of `Sel_m(W/ℚ)` and `Ш(W/ℚ)` Across `ℝ` and All `ℚ_[p]`

Proves unconditionally for every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`)
that the continuous Galois cohomology `m`-Selmer group `ellipticSelmer W hm` and Tate–Shafarevich
group `ellipticTateShafarevich W` (defined in `TruthMines.StrongBsdAndTamagawa.Defs` via
`ContinuousCohomology.tateShafarevich ratCompletion (ellipticTopRep W) 1` on `W(ℚ̄)`) agree
identically with the classical local completion-closure formulations over `W(ratCompletion v)` and
`W(AlgebraicClosure (ratCompletion v))` at `v = ∞` (`ℝ`) and every finite prime `v = p` (`ℚ_[p]`):

1. **`[m]`-Divisibility and `m`-Torsion Rigidity Over Arbitrary Characteristic-`0` Algebraic Closures**:
   Via `2`-generated field embeddings into `ℂ` and Steinitz shift endomorphisms over arbitrary
   intermediate fields of `ℂ`, proves surjectivity of `[m]` (`m > 0`) on `W(L)` for every
   algebraically closed field `L` of characteristic `0`, `ℚ`-algebraicity of all `m`-torsion
   coordinates in any characteristic-`0` field, and the canonical isomorphism
   `W[m](ℚ̄) ≃+ W[m](AlgebraicClosure K)` for every `[Field K] [CharZero K]`.
2. **Classical Field-Level `G_K`-Representations `W(K̄)` and Commuting Kummer Comparison Diagram**:
   Constructs `ellipticFieldTopRep W K` (`W(AlgebraicClosure K)`), `ellipticFieldTorsionTopRep W K m`
   (`W[m](AlgebraicClosure K)`), and `fieldKummerHom W K hm`, establishes the `G_K`-equivariant
   torsion cohomology isomorphism `H¹_cont(G_K, W[m](ℚ̄)) ≃+ H¹_cont(G_K, W[m](K̄))`, characterizes
   the image of `W(ℚ̄)^{G_K} →+ W(K)` as `{P ∈ W(K) | coordinates IsAlgebraic ℚ}`, and proves full
   commutativity of the local Kummer comparison squares.
3. **Uniform Banach-Contraction `[m]`-Divisibility Near `0` Over `ℝ` and `ℚ_[p]`**:
   Constructs the rational projective formal-group law `(z, w) = (-x / y, -1 / y)` near `0` on
   short Weierstrass models over any `[NontriviallyNormedField K] [CompleteSpace K] [CharZero K]`
   and proves via `ContractingWith.fixedPoint` that `m • W(K)` contains an explicit open
   formal-group neighborhood of `0`.
4. **Local `ℚ̄`-Point Density Modulo `m • W(ℚ_v)` and Kummer Quotient Isomorphism**:
   Combines Banach square-root lifting, density of `ℚ` in `ℝ` and `ℚ_[p]`, and automatic
   `ℚ`-algebraicity of `2`-torsion points to prove
   `(W(ℚ̄)^{G_{ℚ_v}} ⧸ m • W(ℚ̄)^{G_{ℚ_v}}) ≃+ (W(ℚ_v) ⧸ m • W(ℚ_v))` at every place `v : RatPlace`.
5. **Local `H¹` Isomorphism `H¹_cont(G_{ℚ_v}, W(ℚ̄)) ≃+ H¹_cont(G_{ℚ_v}, W(ℚ̄_v))` and `Ш` / `Sel_m` Fidelity**:
   Deduces by the Five Lemma on `[m]`-torsion and Galois cohomology torsion exhaustion that
   `H¹_cont(G_{ℚ_v}, W(ℚ̄)) →+ H¹_cont(G_{ℚ_v}, W(AlgebraicClosure (ratCompletion v)))` is an
   isomorphism at every place `v : RatPlace`, and proves exact subgroup equalities
   `ellipticSelmer W hm = classicalCompletionSelmer W hm` and
   `ellipticTateShafarevich W = classicalCompletionTateShafarevich W`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: `[m]`-Divisibility and `m`-Torsion Rigidity Over Characteristic-`0` Fields -/

section AlgebraicClosureDivisionAndTorsionRigidity

/-- Existence of a complex number transcendental over `ℚ` (via Liouville's number at base `2`). -/
theorem exists_transcendental_complex_over_rat :
    ∃ t : ℂ, Transcendental ℚ t := by
  let r : ℝ := liouvilleNumber 2
  have hr_Z : Transcendental ℤ r :=
    (liouville_liouvilleNumber (m := 2) (by norm_num)).transcendental
  refine ⟨(r : ℂ), ?_⟩
  rw [transcendental_iff]
  intro p hp0
  by_contra hp_ne
  have halg_Q_C : IsAlgebraic ℚ (r : ℂ) := ⟨p, hp_ne, hp0⟩
  let f : ℝ →ₐ[ℚ] ℂ := RingHom.toRatAlgHom Complex.ofRealHom
  have halg_Q_R : IsAlgebraic ℚ r := (isAlgebraic_algHom_iff f r).mpr halg_Q_C
  have halg_Z_R : IsAlgebraic ℤ r := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr halg_Q_R
  exact hr_Z halg_Z_R

/-- Every element `z : L` of a characteristic-`0` `ℚ`-algebra field `L` that is algebraic over `ℚ`
lies in the image of ANY `ℚ`-algebra homomorphism `ι : AlgebraicClosure ℚ →ₐ[ℚ] L`. -/
theorem mem_range_algHom_of_isAlgebraic_rat {L : Type*} [Field L] [CharZero L]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] L) (z : L) (hz : IsAlgebraic ℚ z) :
    z ∈ Set.range ι := by
  obtain ⟨p, hp_ne, hpz⟩ := hz
  have hsp : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
    IsAlgClosed.splits (p.map (algebraMap ℚ (AlgebraicClosure ℚ)))
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp hsp
  have hmap_eq : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).map ι.toRingHom =
      p.map (algebraMap ℚ L) := by
    rw [Polynomial.map_map]
    congr 1
    ext q
    exact ι.commutes q
  have heval : Polynomial.eval z (p.map (algebraMap ℚ L)) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpz
  rw [← hmap_eq, hm] at heval
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_apply, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.eval_multiset_prod, Polynomial.eval_sub, Polynomial.eval_X] at heval
  have hlc_ne : ι ((p.map (algebraMap ℚ (AlgebraicClosure ℚ))).leadingCoeff) ≠ 0 := by
    rw [map_ne_zero_iff ι ι.injective, Polynomial.leadingCoeff_ne_zero,
      Polynomial.map_ne_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ)).injective]
    exact hp_ne
  have hprod0 : ((m.map (fun r : AlgebraicClosure ℚ ↦ z - ι r)).prod) = 0 :=
    (mul_eq_zero.mp heval).resolve_left hlc_ne
  have hzero_mem : (0 : L) ∈ m.map (fun r : AlgebraicClosure ℚ ↦ z - ι r) :=
    Multiset.prod_eq_zero_iff.mp hprod0
  rw [Multiset.mem_map] at hzero_mem
  obtain ⟨r, _, hr_eq⟩ := hzero_mem
  exact ⟨r, (sub_eq_zero.mp hr_eq).symm⟩

/-- Every `2`-generated subfield `ℚ(x, y) ≤ L` (`[Field L] [CharZero L]`) satisfying a short
Weierstrass quadratic relation `y ^ 2 = x ^ 3 + A x + B` (`A, B ∈ ℤ`) admits a `ℚ`-algebra
embedding into `ℂ`. -/
theorem exists_shortCurve_point_algHom_to_complex {L : Type*} [Field L] [CharZero L]
    (A B : ℤ) {x y : L} (hy : y ^ 2 = x ^ 3 + (A : L) * x + (B : L)) :
    ∃ (F : IntermediateField ℚ L),
      x ∈ F ∧ y ∈ F ∧ Nonempty (F →ₐ[ℚ] ℂ) := by
  let F₁ : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({x} : Set L)
  have hxF₁ : x ∈ F₁ := IntermediateField.subset_adjoin ℚ ({x} : Set L) rfl
  have hF₁_to_C : Nonempty (F₁ →ₐ[ℚ] ℂ) := by
    by_cases hx_alg : IsAlgebraic ℚ x
    · have _ : FiniteDimensional ℚ F₁ :=
        IntermediateField.adjoin.finiteDimensional hx_alg.isIntegral
      have _ : Algebra.IsAlgebraic ℚ F₁ := Algebra.IsAlgebraic.of_finite ℚ F₁
      exact ⟨IsAlgClosed.lift⟩
    · have htrans_x : Transcendental ℚ x := hx_alg
      obtain ⟨t, ht⟩ := exists_transcendental_complex_over_rat
      have hinj_x : Function.Injective (Polynomial.aeval x : Polynomial ℚ →ₐ[ℚ] L) := by
        rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
        intro p hp
        exact (transcendental_iff.mp htrans_x) p (RingHom.mem_ker.mp hp)
      let K₁ := FractionRing (Polynomial ℚ)
      let φx : K₁ →ₐ[ℚ] L :=
        IsFractionRing.liftAlgHom (K := K₁) (g := (Polynomial.aeval x : Polynomial ℚ →ₐ[ℚ] L)) hinj_x
      let φt : K₁ →ₐ[ℚ] ℂ :=
        IsFractionRing.liftAlgHom (K := K₁) (g := (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] ℂ)) (by
          rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
          intro p hp
          exact (transcendental_iff.mp ht) p (RingHom.mem_ker.mp hp))
      have hF₁_le : F₁ ≤ φx.fieldRange := by
        rw [IntermediateField.adjoin_le_iff]
        rintro z rfl
        refine ⟨algebraMap (Polynomial ℚ) K₁ Polynomial.X, ?_⟩
        simp [φx]
      let fRange : K₁ →+* φx.fieldRange := φx.toRingHom.rangeRestrict
      have hfRange_bij : Function.Bijective fRange :=
        ⟨fun a b hab ↦ φx.injective (congrArg Subtype.val hab),
         fun u ↦ ⟨Classical.choose u.2, Subtype.ext (Classical.choose_spec u.2)⟩⟩
      let eRange : φx.fieldRange ≃+* K₁ := (RingEquiv.ofBijective fRange hfRange_bij).symm
      let emb : F₁ →+* ℂ :=
        φt.toRingHom.comp (eRange.toRingHom.comp (IntermediateField.inclusion hF₁_le).toRingHom)
      exact ⟨RingHom.toRatAlgHom emb⟩
  obtain ⟨ι₁⟩ := hF₁_to_C
  have hysq_F₁ : y ^ 2 ∈ F₁ := by
    rw [hy]
    exact add_mem
      (add_mem (pow_mem hxF₁ 3) (mul_mem (intCast_mem F₁ A) hxF₁))
      (intCast_mem F₁ B)
  let F₂ : IntermediateField F₁ L := IntermediateField.adjoin F₁ ({y} : Set L)
  have hy_int : IsIntegral F₁ y := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨y ^ 2, hysq_F₁⟩, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · simp
  have _ : FiniteDimensional F₁ F₂ := IntermediateField.adjoin.finiteDimensional hy_int
  have _ : Algebra.IsAlgebraic F₁ F₂ := Algebra.IsAlgebraic.of_finite F₁ F₂
  let algC : Algebra F₁ ℂ := ι₁.toRingHom.toAlgebra
  have _ : @Module.IsTorsionFree F₁ ℂ _ _ algC.toModule := by
    let _ : Algebra F₁ ℂ := algC
    infer_instance
  let ψ₂ : @AlgHom F₁ F₂ ℂ _ _ _ _ algC :=
    @IsAlgClosed.lift ℂ _ _ F₁ _ _ F₂ _ _ _ algC _ _ _
  let F : IntermediateField ℚ L := F₂.restrictScalars ℚ
  have hxF : x ∈ F := algebraMap_mem F₂ ⟨x, hxF₁⟩
  have hyF : y ∈ F := IntermediateField.subset_adjoin F₁ ({y} : Set L) rfl
  let ιF : F →ₐ[ℚ] ℂ := RingHom.toRatAlgHom ψ₂.toRingHom
  exact ⟨F, hxF, hyF, ⟨ιF⟩⟩

/-- Steinitz shift-homomorphism family over ANY intermediate field `K : IntermediateField ℚ ℂ`
(algebraic or transcendental): if `¬ IsAlgebraic K x` and `y ^ 2 = x ^ 3 + A x + B`, then there
exists a `ℚ`-field `E` containing `K`, `x`, `y` together with `ψ : ℕ → (E →ₐ[ℚ] ℂ)` fixing `K`
pointwise and mapping `x ↦ x + n`. -/
theorem exists_steinitz_shift_over_intermediateField (K : IntermediateField ℚ ℂ)
    (A B : ℤ) {x y : ℂ} (hx_not_alg : ¬ IsAlgebraic K x)
    (hy_sq_eq : y ^ 2 = x ^ 3 + (A : ℂ) * x + (B : ℂ)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E)
      (ιE : E →ₐ[ℚ] ℂ) (jK : K →ₐ[ℚ] E) (xE yE : E)
      (ψ : ℕ → (E →ₐ[ℚ] ℂ)),
      ιE xE = x ∧ ιE yE = y ∧ ιE.comp jK = K.val ∧
      (∀ n : ℕ, ψ n xE = x + (n : ℂ)) ∧
      (∀ n : ℕ, (ψ n).comp jK = K.val) := by
  have htrans : ∀ n : ℕ, Transcendental K (x + (n : ℂ)) := by
    intro n
    rw [transcendental_iff]
    intro p hp0
    by_contra hp_ne
    have halg_n : IsAlgebraic K (x + (n : ℂ)) := ⟨p, hp_ne, hp0⟩
    let L : IntermediateField K ℂ := IntermediateField.adjoin K ({x + (n : ℂ)} : Set ℂ)
    have _ : FiniteDimensional K L :=
      IntermediateField.adjoin.finiteDimensional halg_n.isIntegral
    have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have hxn_mem : x + (n : ℂ) ∈ L :=
      IntermediateField.subset_adjoin K ({x + (n : ℂ)} : Set ℂ) rfl
    have hx_mem : x ∈ L := by
      have hsub : (x + (n : ℂ)) - (n : ℂ) ∈ L := sub_mem hxn_mem (natCast_mem L n)
      simpa using hsub
    have hx_alg_K : IsAlgebraic K (L.val ⟨x, hx_mem⟩) :=
      (isAlgebraic_algHom_iff L.val ⟨x, hx_mem⟩).mp (Algebra.IsAlgebraic.isAlgebraic _)
    exact hx_not_alg hx_alg_K
  let K₁ := FractionRing (Polynomial K)
  have hinj : ∀ n : ℕ,
      Function.Injective (Polynomial.aeval (x + (n : ℂ)) : Polynomial K →ₐ[K] ℂ) := by
    intro n
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro p hp
    exact (transcendental_iff.mp (htrans n)) p (RingHom.mem_ker.mp hp)
  let φ : ℕ → (K₁ →ₐ[K] ℂ) := fun n ↦
    IsFractionRing.liftAlgHom (K := K₁) (g := Polynomial.aeval (x + (n : ℂ))) (hinj n)
  have hφX : ∀ n : ℕ, φ n (algebraMap (Polynomial K) K₁ Polynomial.X) = x + (n : ℂ) := by
    intro n
    simp [φ]
  obtain ⟨S₁, hS₁_mem, α, hα_X, hα_K⟩ :
      ∃ (S₁ : IntermediateField ℚ ℂ) (hS₁_mem : x ∈ S₁ ∧ K ≤ S₁)
        (α : ℕ → (S₁ →+* ℂ)),
        (∀ n : ℕ, α n ⟨x, hS₁_mem.1⟩ = x + (n : ℂ)) ∧
        (∀ (n : ℕ) (z : K), α n ⟨(z : ℂ), hS₁_mem.2 z.2⟩ = (z : ℂ)) := by
    let S₁ : IntermediateField ℚ ℂ := (φ 0).fieldRange.restrictScalars ℚ
    have hx_S₁ : x ∈ S₁ := ⟨algebraMap (Polynomial K) K₁ Polynomial.X, by simpa using hφX 0⟩
    have hK_S₁ : K ≤ S₁ := fun w hw ↦
      ⟨algebraMap K K₁ ⟨w, hw⟩, (φ 0).commutes ⟨w, hw⟩⟩
    let f0 : K₁ →+* S₁ := (φ 0).toRingHom.rangeRestrict
    have hf0_bij : Function.Bijective f0 :=
      ⟨fun a b hab ↦ (φ 0).injective (congrArg Subtype.val hab),
       fun u ↦ ⟨Classical.choose u.2, Subtype.ext (Classical.choose_spec u.2)⟩⟩
    let e0 : S₁ ≃+* K₁ := (RingEquiv.ofBijective f0 hf0_bij).symm
    have he0_apply : ∀ u : S₁, φ 0 (e0 u) = (u : ℂ) :=
      fun u ↦ congrArg Subtype.val ((RingEquiv.ofBijective f0 hf0_bij).apply_symm_apply u)
    refine ⟨S₁, ⟨hx_S₁, hK_S₁⟩, fun n ↦ (φ n).toRingHom.comp e0.toRingHom, ?_, ?_⟩
    · intro n
      have he0_x : e0 ⟨x, hx_S₁⟩ = algebraMap (Polynomial K) K₁ Polynomial.X := by
        apply (φ 0).injective
        change φ 0 (e0 ⟨x, hx_S₁⟩) = φ 0 (algebraMap (Polynomial K) K₁ Polynomial.X)
        rw [he0_apply, hφX 0, Nat.cast_zero, add_zero]
      change φ n (e0 ⟨x, hx_S₁⟩) = x + (n : ℂ)
      rw [he0_x, hφX n]
    · intro n z
      have he0_z : e0 ⟨(z : ℂ), hK_S₁ z.2⟩ = algebraMap K K₁ z := by
        apply (φ 0).injective
        change φ 0 (e0 ⟨(z : ℂ), hK_S₁ z.2⟩) = φ 0 (algebraMap K K₁ z)
        rw [he0_apply, (φ 0).commutes]
        rfl
      change φ n (e0 ⟨(z : ℂ), hK_S₁ z.2⟩) = (z : ℂ)
      rw [he0_z, (φ n).commutes]
      rfl
  have hy_sq_S₁ : y ^ 2 ∈ S₁ := by
    rw [hy_sq_eq]
    exact add_mem
      (add_mem (pow_mem hS₁_mem.1 3) (mul_mem (intCast_mem S₁ A) hS₁_mem.1))
      (intCast_mem S₁ B)
  let F₂ : IntermediateField S₁ ℂ := IntermediateField.adjoin S₁ ({y} : Set ℂ)
  have hy_int : IsIntegral S₁ y := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨y ^ 2, hy_sq_S₁⟩, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · simp
  have _ : FiniteDimensional S₁ F₂ := IntermediateField.adjoin.finiteDimensional hy_int
  have _ : Algebra.IsAlgebraic S₁ F₂ := Algebra.IsAlgebraic.of_finite S₁ F₂
  let mkShiftHom : ℕ → (F₂ →ₐ[ℚ] ℂ) := fun n ↦
    let alg_n : Algebra S₁ ℂ := (α n).toAlgebra
    have _ : @Module.IsTorsionFree S₁ ℂ _ _ alg_n.toModule := by
      let _ : Algebra S₁ ℂ := alg_n
      infer_instance
    let _ : Algebra S₁ F₂ := inferInstance
    let ψ_n : @AlgHom S₁ F₂ ℂ _ _ _ _ alg_n :=
      @IsAlgClosed.lift ℂ _ _ S₁ _ _ F₂ _ _ _ alg_n _ _ _
    RingHom.toRatAlgHom ψ_n.toRingHom
  have hmkShift_S₁ : ∀ (n : ℕ) (u : S₁),
      mkShiftHom n (algebraMap S₁ F₂ u) = α n u := by
    intro n u
    let alg_n : Algebra S₁ ℂ := (α n).toAlgebra
    have _ : @Module.IsTorsionFree S₁ ℂ _ _ alg_n.toModule := by
      let _ : Algebra S₁ ℂ := alg_n
      infer_instance
    let _ : Algebra S₁ F₂ := inferInstance
    let ψ_n : @AlgHom S₁ F₂ ℂ _ _ _ _ alg_n :=
      @IsAlgClosed.lift ℂ _ _ S₁ _ _ F₂ _ _ _ alg_n _ _ _
    exact ψ_n.commutes u
  let x_F₂ : F₂ := algebraMap S₁ F₂ ⟨x, hS₁_mem.1⟩
  let y_F₂ : F₂ := ⟨y, IntermediateField.subset_adjoin S₁ ({y} : Set ℂ) rfl⟩
  let ι_F₂ : F₂ →ₐ[ℚ] ℂ := RingHom.toRatAlgHom (algebraMap F₂ ℂ)
  let j_K : K →ₐ[ℚ] F₂ :=
    RingHom.toRatAlgHom ((algebraMap S₁ F₂).comp (IntermediateField.inclusion hS₁_mem.2).toRingHom)
  refine ⟨F₂, inferInstance, inferInstance, ι_F₂, j_K, x_F₂, y_F₂, mkShiftHom, rfl, rfl, ?_, ?_, ?_⟩
  · ext z
    rfl
  · intro n
    dsimp [x_F₂]
    rw [hmkShift_S₁ n ⟨x, hS₁_mem.1⟩, hα_X n]
  · intro n
    ext z
    change mkShiftHom n (algebraMap S₁ F₂ ⟨(z : ℂ), hS₁_mem.2 z.2⟩) = (z : ℂ)
    rw [hmkShift_S₁ n ⟨(z : ℂ), hS₁_mem.2 z.2⟩, hα_K n z]

private theorem shortWeierstrass_eq_of_nonsingular {F : Type*} [Field F] [CharZero F]
    (A B : ℤ) {x y : F}
    (hns : ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange F).Nonsingular x y) :
    y ^ 2 = x ^ 3 + (A : F) * x + (B : F) := by
  have heq := hns.1
  simp only [shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    WeierstrassCurve.Affine.baseChange,
    WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.polynomial,
    evalEval_add, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_C, evalEval_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_zero, Polynomial.eval_intCast, Polynomial.eval_X, map_zero, map_intCast] at heq
  linear_combination heq

private theorem map_cast_baseChangeVariableChangePointEquiv
    {W E : WeierstrassCurve ℚ} (C : VariableChange ℚ) (hEq : C • W = E)
    {F₁ F₂ : Type*} [Field F₁] [Field F₂] [DecidableEq F₁] [DecidableEq F₂]
    [Algebra ℚ F₁] [Algebra ℚ F₂]
    (f : F₁ →ₐ[ℚ] F₂) (P : (E.toAffine.baseChange F₁).Point) :
    Point.map (W' := W.toAffine) f ((hEq ▸ baseChangeVariableChangePointEquiv (F := F₁) C W) P) =
      (hEq ▸ baseChangeVariableChangePointEquiv (F := F₂) C W)
        (Point.map (W' := E.toAffine) f P) := by
  subst hEq
  exact map_baseChangeVariableChangePointEquiv (F := F₁) (K := F₂) C W f P

/-- **Unconditional `[m]`-Divisibility Over Arbitrary Characteristic-`0` Algebraically Closed Fields**:
For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every algebraically
closed field `L` of characteristic `0`, and every `m > 0`, multiplication by `m` on
`(W.toAffine.baseChange L).Point` is surjective. -/
theorem nsmul_surjective_baseChange_algClosed (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (L : Type*) [Field L] [CharZero L] [IsAlgClosed L]
    {m : ℕ} (hm : 0 < m) :
    Function.Surjective (fun P : (W.toAffine.baseChange L).Point ↦ m • P) := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  have hE_ell : E.IsElliptic := shortIntegralModel_isElliptic W
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hunit : IsUnit E.Δ := (WeierstrassCurve.isElliptic_iff E).mp hE_ell
    have hne : E.Δ ≠ 0 := hunit.ne_zero
    rw [shortWeierstrassCurve_Δ] at hne
    have hne_Q : (4 : ℚ) * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 :=
      fun h0 ↦ hne (by rw [h0, mul_zero])
    exact_mod_cast hne_Q
  let e_L : (E.toAffine.baseChange L).Point ≃+ (W.toAffine.baseChange L).Point :=
    hEq ▸ baseChangeVariableChangePointEquiv (F := L) C W
  suffices hE_surj : Function.Surjective (fun P : (E.toAffine.baseChange L).Point ↦ m • P) by
    intro Q
    obtain ⟨P_E, hP_E⟩ := hE_surj (e_L.symm Q)
    dsimp only at hP_E
    refine ⟨e_L P_E, ?_⟩
    dsimp only
    rw [← map_nsmul, hP_E, e_L.apply_symm_apply]
  intro Q
  rcases Q with _ | ⟨x₀, y₀, hns₀⟩
  · exact ⟨0, smul_zero m⟩
  · have hy₀_eq : y₀ ^ 2 = x₀ ^ 3 + (A : L) * x₀ + (B : L) := shortWeierstrass_eq_of_nonsingular A B hns₀
    obtain ⟨F₀, hx₀F, hy₀F, ⟨ι₀⟩⟩ := exists_shortCurve_point_algHom_to_complex A B hy₀_eq
    have hns_F₀ : (E.toAffine.baseChange F₀).Nonsingular ⟨x₀, hx₀F⟩ ⟨y₀, hy₀F⟩ := by
      refine (E.toAffine.baseChange_nonsingular F₀.val.injective ⟨x₀, hx₀F⟩ ⟨y₀, hy₀F⟩).mp ?_
      exact hns₀
    let Q_F₀ : (E.toAffine.baseChange F₀).Point := Point.some ⟨x₀, hx₀F⟩ ⟨y₀, hy₀F⟩ hns_F₀
    let Q_C : (E.toAffine.baseChange ℂ).Point := Point.map (W' := E.toAffine) ι₀ Q_F₀
    obtain ⟨hsurj_C, _⟩ := shortBaseChangeComplex_nsmul_and_torsion A B hΔ hm
    obtain ⟨P_C, hP_C⟩ := hsurj_C Q_C
    dsimp only at hP_C
    rcases P_C with _ | ⟨x₁, y₁, hns₁⟩
    · have h0C : (Point.zero : (E.toAffine.baseChange ℂ).Point) = 0 := rfl
      rw [h0C, nsmul_zero] at hP_C
      have hQ_F0 : Q_F₀ = 0 := Point.map_injective ι₀ (hP_C.symm.trans (map_zero _).symm)
      exact nomatch hQ_F0
    · have hy₁_eq : y₁ ^ 2 = x₁ ^ 3 + (A : ℂ) * x₁ + (B : ℂ) := shortWeierstrass_eq_of_nonsingular A B hns₁
      let K₀ : IntermediateField ℚ ℂ := ι₀.fieldRange
      have hx₁_alg : IsAlgebraic K₀ x₁ := by
        by_contra hx₁_not
        obtain ⟨E_fld, hFieldE, hAlgQE, ιE, jK₀, xE, yE, ψ, hιx, hιy, hιK, hψx, hψK⟩ :=
          exists_steinitz_shift_over_intermediateField K₀ A B hx₁_not hy₁_eq
        let _ : Field E_fld := hFieldE
        let _ : Algebra ℚ E_fld := hAlgQE
        have hns_E : (E.toAffine.baseChange E_fld).Nonsingular xE yE := by
          refine (E.toAffine.baseChange_nonsingular ιE.injective xE yE).mp ?_
          rw [hιx, hιy]
          exact hns₁
        let P_E : (E.toAffine.baseChange E_fld).Point := Point.some xE yE hns_E
        have hmap_PE : Point.map (W' := E.toAffine) ιE P_E = Point.some x₁ y₁ hns₁ := by
          rw [Point.map_some, Point.some.injEq]
          exact ⟨hιx, hιy⟩
        let toK₀ : F₀ →ₐ[ℚ] K₀ := ι₀.rangeRestrict
        let Q_K₀ : (E.toAffine.baseChange K₀).Point := Point.map (W' := E.toAffine) toK₀ Q_F₀
        have hQ_C_eq : Point.map (W' := E.toAffine) K₀.val Q_K₀ = Q_C := by
          dsimp [Q_K₀, Q_C]
          rcases Q_F₀ with _ | ⟨qx, qy, hq⟩
          · rfl
          · simp only [Point.map_some]
            rfl
        have hnsmul_E : m • P_E = Point.map (W' := E.toAffine) jK₀ Q_K₀ := by
          apply Point.map_injective ιE
          rw [map_nsmul, hmap_PE, hP_C, ← hQ_C_eq]
          rcases Q_K₀ with _ | ⟨kx, ky, hk⟩
          · rfl
          · simp only [Point.map_some, Point.some.injEq]
            exact ⟨AlgHom.congr_fun hιK.symm kx, AlgHom.congr_fun hιK.symm ky⟩
        let seq : ℕ → {P : (E.toAffine.baseChange ℂ).Point | m • P = Q_C} := fun n ↦
          ⟨Point.map (W' := E.toAffine) (ψ n) P_E, by
            show m • Point.map (W' := E.toAffine) (ψ n) P_E = Q_C
            rw [← map_nsmul, hnsmul_E, ← hQ_C_eq]
            rcases Q_K₀ with _ | ⟨kx, ky, hk⟩
            · rfl
            · simp only [Point.map_some, Point.some.injEq]
              exact ⟨AlgHom.congr_fun (hψK n) kx, AlgHom.congr_fun (hψK n) ky⟩⟩
        have hseq_inj : Function.Injective seq := by
          intro n₁ n₂ h12
          have hpt : Point.map (W' := E.toAffine) (ψ n₁) P_E =
              Point.map (W' := E.toAffine) (ψ n₂) P_E := congrArg Subtype.val h12
          dsimp [P_E] at hpt
          rw [Point.map_some, Point.map_some, Point.some.injEq, hψx n₁, hψx n₂] at hpt
          have hnat_C : (n₁ : ℂ) = (n₂ : ℂ) := add_left_cancel hpt.1
          exact Nat.cast_injective hnat_C
        have hfin := finite_shortBaseChangeComplex_nsmul_fiber A B hΔ hm Q_C
        have _ : Finite {P : (E.toAffine.baseChange ℂ).Point | m • P = Q_C} :=
          Set.finite_coe_iff.mpr hfin
        have _ : Finite ℕ := Finite.of_injective seq hseq_inj
        exact not_finite ℕ
      let K₁ : IntermediateField K₀ ℂ := IntermediateField.adjoin K₀ ({x₁} : Set ℂ)
      have _ : FiniteDimensional K₀ K₁ :=
        IntermediateField.adjoin.finiteDimensional hx₁_alg.isIntegral
      have hx₁_K₁ : x₁ ∈ K₁ := IntermediateField.subset_adjoin K₀ ({x₁} : Set ℂ) rfl
      have hy₁sq_K₁ : y₁ ^ 2 ∈ K₁ := by
        rw [hy₁_eq]
        exact add_mem
          (add_mem (pow_mem hx₁_K₁ 3) (mul_mem (intCast_mem K₁ A) hx₁_K₁))
          (intCast_mem K₁ B)
      let K₂ : IntermediateField K₁ ℂ := IntermediateField.adjoin K₁ ({y₁} : Set ℂ)
      have hy₁_int : IsIntegral K₁ y₁ := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨y₁ ^ 2, hy₁sq_K₁⟩, ?_, ?_⟩
        · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
        · simp
      have _ : FiniteDimensional K₁ K₂ := IntermediateField.adjoin.finiteDimensional hy₁_int
      have _ : FiniteDimensional K₀ K₂ := Module.Finite.trans K₁ K₂
      let K₂_over_K₀ : IntermediateField K₀ ℂ := K₂.restrictScalars K₀
      have _ : FiniteDimensional K₀ K₂_over_K₀ := by
        change FiniteDimensional K₀ K₂
        infer_instance
      have _ : Algebra.IsAlgebraic K₀ K₂_over_K₀ := Algebra.IsAlgebraic.of_finite K₀ K₂_over_K₀
      let fRange : F₀ →+* K₀ := ι₀.toRingHom.rangeRestrict
      have hfRange_bij : Function.Bijective fRange :=
        ⟨fun a b hab ↦ ι₀.injective (congrArg Subtype.val hab),
         fun u ↦ ⟨Classical.choose u.2, Subtype.ext (Classical.choose_spec u.2)⟩⟩
      let eK₀ : K₀ ≃+* F₀ := (RingEquiv.ofBijective fRange hfRange_bij).symm
      have heK₀_ι₀ : ∀ u : F₀, eK₀ ⟨ι₀ u, ⟨u, rfl⟩⟩ = u := fun u ↦
        (RingEquiv.ofBijective fRange hfRange_bij).symm_apply_apply u
      let k₀ToL : K₀ →+* L := F₀.val.toRingHom.comp eK₀.toRingHom
      let _ : Algebra K₀ L := k₀ToL.toAlgebra
      have _ : Module.IsTorsionFree K₀ L :=
        ⟨fun r hr x₁ x₂ h12 ↦
          mul_left_cancel₀ ((map_ne_zero_iff k₀ToL k₀ToL.injective).mpr hr.ne_zero) h12⟩
      let liftToL : K₂_over_K₀ →ₐ[K₀] L := IsAlgClosed.lift
      let lam_L : K₂_over_K₀ →ₐ[ℚ] L := RingHom.toRatAlgHom liftToL.toRingHom
      let j_C : K₂_over_K₀ →ₐ[ℚ] ℂ := K₂_over_K₀.val.restrictScalars ℚ
      have hx₁_K₂ : x₁ ∈ K₂_over_K₀ := algebraMap_mem K₂ ⟨x₁, hx₁_K₁⟩
      have hy₁_K₂ : y₁ ∈ K₂_over_K₀ := IntermediateField.subset_adjoin K₁ ({y₁} : Set ℂ) rfl
      have hns_K₂ : (E.toAffine.baseChange K₂_over_K₀).Nonsingular ⟨x₁, hx₁_K₂⟩ ⟨y₁, hy₁_K₂⟩ :=
        (E.toAffine.baseChange_nonsingular j_C.injective ⟨x₁, hx₁_K₂⟩ ⟨y₁, hy₁_K₂⟩).mp hns₁
      let P_K₂ : (E.toAffine.baseChange K₂_over_K₀).Point :=
        Point.some ⟨x₁, hx₁_K₂⟩ ⟨y₁, hy₁_K₂⟩ hns_K₂
      have hx₀_K₂ : ι₀ ⟨x₀, hx₀F⟩ ∈ K₂_over_K₀ :=
        algebraMap_mem K₂_over_K₀ ⟨ι₀ ⟨x₀, hx₀F⟩, ⟨⟨x₀, hx₀F⟩, rfl⟩⟩
      have hy₀_K₂ : ι₀ ⟨y₀, hy₀F⟩ ∈ K₂_over_K₀ :=
        algebraMap_mem K₂_over_K₀ ⟨ι₀ ⟨y₀, hy₀F⟩, ⟨⟨y₀, hy₀F⟩, rfl⟩⟩
      have hns₀_K₂ : (E.toAffine.baseChange K₂_over_K₀).Nonsingular
          ⟨ι₀ ⟨x₀, hx₀F⟩, hx₀_K₂⟩ ⟨ι₀ ⟨y₀, hy₀F⟩, hy₀_K₂⟩ := by
        refine (E.toAffine.baseChange_nonsingular j_C.injective _ _).mp ?_
        exact ((E.toAffine.baseChange_nonsingular ι₀.injective _ _).mpr hns_F₀)
      let Q_K₂ : (E.toAffine.baseChange K₂_over_K₀).Point :=
        Point.some ⟨ι₀ ⟨x₀, hx₀F⟩, hx₀_K₂⟩ ⟨ι₀ ⟨y₀, hy₀F⟩, hy₀_K₂⟩ hns₀_K₂
      have hnsmul_K₂ : m • P_K₂ = Q_K₂ := by
        apply Point.map_injective j_C
        rw [map_nsmul]
        have hP_eq : Point.map (W' := E.toAffine) j_C P_K₂ = Point.some x₁ y₁ hns₁ := by
          rw [Point.map_some, Point.some.injEq]; exact ⟨rfl, rfl⟩
        have hQ_eq : Point.map (W' := E.toAffine) j_C Q_K₂ = Q_C := by
          dsimp [Q_K₂, Q_C, Q_F₀]
          rw [Point.map_some, Point.map_some, Point.some.injEq]; exact ⟨rfl, rfl⟩
        rw [hP_eq, hQ_eq, hP_C]
      refine ⟨Point.map (W' := E.toAffine) lam_L P_K₂, ?_⟩
      dsimp only
      rw [← map_nsmul, hnsmul_K₂]
      dsimp [Q_K₂]
      rw [Point.map_some, Point.some.injEq]
      have hcomm_x := liftToL.commutes ⟨ι₀ ⟨x₀, hx₀F⟩, ⟨⟨x₀, hx₀F⟩, rfl⟩⟩
      have hcomm_y := liftToL.commutes ⟨ι₀ ⟨y₀, hy₀F⟩, ⟨⟨y₀, hy₀F⟩, rfl⟩⟩
      have hk₀_x : k₀ToL ⟨ι₀ ⟨x₀, hx₀F⟩, ⟨⟨x₀, hx₀F⟩, rfl⟩⟩ = x₀ := by
        change F₀.val (eK₀ ⟨ι₀ ⟨x₀, hx₀F⟩, ⟨⟨x₀, hx₀F⟩, rfl⟩⟩) = x₀
        rw [heK₀_ι₀]; rfl
      have hk₀_y : k₀ToL ⟨ι₀ ⟨y₀, hy₀F⟩, ⟨⟨y₀, hy₀F⟩, rfl⟩⟩ = y₀ := by
        change F₀.val (eK₀ ⟨ι₀ ⟨y₀, hy₀F⟩, ⟨⟨y₀, hy₀F⟩, rfl⟩⟩) = y₀
        rw [heK₀_ι₀]; rfl
      exact ⟨hcomm_x.trans hk₀_x, hcomm_y.trans hk₀_y⟩

/-- Every `m`-torsion point (`m > 0`) of `W(L)` over ANY characteristic-`0` field `L` has
coordinates algebraic over `ℚ`. -/
theorem isAlgebraic_rat_coords_of_nsmul_eq_zero {L : Type*} [Field L] [CharZero L]
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {m : ℕ} (hm : 0 < m)
    {x y : L} (hns : (W.toAffine.baseChange L).Nonsingular x y)
    (htors : m • (Point.some x y hns : (W.toAffine.baseChange L).Point) = 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  have hE_ell : E.IsElliptic := shortIntegralModel_isElliptic W
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hunit : IsUnit E.Δ := (WeierstrassCurve.isElliptic_iff E).mp hE_ell
    have hne : E.Δ ≠ 0 := hunit.ne_zero
    rw [shortWeierstrassCurve_Δ] at hne
    have hne_Q : (4 : ℚ) * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 :=
      fun h0 ↦ hne (by rw [h0, mul_zero])
    exact_mod_cast hne_Q
  let e_L : (E.toAffine.baseChange L).Point ≃+ (W.toAffine.baseChange L).Point :=
    hEq ▸ baseChangeVariableChangePointEquiv (F := L) C W
  let P_E := e_L.symm (Point.some x y hns)
  have hPE_tors : m • P_E = 0 := by
    apply e_L.injective
    rw [map_nsmul, e_L.apply_symm_apply, htors, map_zero]
  rcases hPE_def : P_E with _ | ⟨xE, yE, hnsE⟩
  · have h0E : (Point.zero : (E.toAffine.baseChange L).Point) = 0 := rfl
    have hsome0 : (Point.some x y hns : (W.toAffine.baseChange L).Point) = 0 := by
      rw [← e_L.apply_symm_apply (Point.some x y hns)]
      change e_L P_E = 0
      rw [hPE_def, h0E, map_zero]
    exact nomatch hsome0
  · rw [hPE_def] at hPE_tors
    have hyE_eq : yE ^ 2 = xE ^ 3 + (A : L) * xE + (B : L) := shortWeierstrass_eq_of_nonsingular A B hnsE
    obtain ⟨F, hxEF, hyEF, ⟨ιF⟩⟩ := exists_shortCurve_point_algHom_to_complex A B hyE_eq
    have hns_F : (E.toAffine.baseChange F).Nonsingular ⟨xE, hxEF⟩ ⟨yE, hyEF⟩ :=
      (E.toAffine.baseChange_nonsingular F.val.injective _ _).mp hnsE
    let P_F : (E.toAffine.baseChange F).Point := Point.some ⟨xE, hxEF⟩ ⟨yE, hyEF⟩ hns_F
    have hPF_tors : m • P_F = 0 := by
      apply Point.map_injective F.val
      rw [map_nsmul, map_zero]
      have hmap : Point.map (W' := E.toAffine) F.val P_F = Point.some xE yE hnsE := by
        rw [Point.map_some, Point.some.injEq]; exact ⟨rfl, rfl⟩
      rw [hmap, hPE_tors]
    let P_C : (E.toAffine.baseChange ℂ).Point := Point.map (W' := E.toAffine) ιF P_F
    have hPC_tors : m • P_C = ellipticAlgPointsMap E algClosureRatToComplex 0 := by
      dsimp [P_C]
      rw [← map_nsmul, hPF_tors, map_zero, map_zero]
    obtain ⟨P_bar, hmap_Pbar, _⟩ :=
      exists_algPoint_lift_of_shortBaseChangeComplex_nsmul A B hΔ hm 0 P_C hPC_tors
    let P_Wbar := (hEq ▸ ellipticAlgPointsVariableChangeEquiv C W) P_bar
    have hPW_def_ex : ∃ R : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point, P_Wbar = R :=
      ⟨P_Wbar, rfl⟩
    obtain ⟨R_Wbar, hPW_def⟩ := hPW_def_ex
    rcases R_Wbar with _ | ⟨xw_bar, yw_bar, hnsw_bar⟩
    · have h0W : (Point.zero : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point) =
          (0 : EllipticAlgPoints W) := rfl
      rw [h0W] at hPW_def
      have hPbar0 : P_bar = 0 := by
        apply (hEq ▸ ellipticAlgPointsVariableChangeEquiv C W).injective
        rw [map_zero]
        exact hPW_def
      rw [hPbar0, map_zero] at hmap_Pbar
      have hPF0 : P_F = 0 := Point.map_injective ιF (hmap_Pbar.symm.trans (map_zero _).symm)
      exact nomatch hPF0
    · have he_F : Point.map (W' := W.toAffine) F.val
          ((hEq ▸ baseChangeVariableChangePointEquiv (F := F) C W) P_F) =
          Point.some x y hns := by
        have hcomm := map_cast_baseChangeVariableChangePointEquiv C hEq F.val P_F
        rw [hcomm]
        have hPF_L : Point.map (W' := E.toAffine) F.val P_F = P_E := by
          rw [hPE_def, Point.map_some, Point.some.injEq]; exact ⟨rfl, rfl⟩
        rw [hPF_L, e_L.apply_symm_apply]
      rcases hW_F : ((hEq ▸ baseChangeVariableChangePointEquiv (F := F) C W) P_F) with
        _ | ⟨xwf, ywf, hnswf⟩
      · have h0F : (Point.zero : (W.toAffine.baseChange F).Point) = 0 := rfl
        rw [hW_F, h0F, map_zero] at he_F
        exact nomatch he_F
      · rw [hW_F, Point.map_some, Point.some.injEq] at he_F
        have hW_C :
            Point.map (W' := W.toAffine) ιF (Point.some xwf ywf hnswf) =
              ellipticAlgPointsMap W algClosureRatToComplex
                (Point.some xw_bar yw_bar hnsw_bar : EllipticAlgPoints W) := by
          have h1 := map_cast_baseChangeVariableChangePointEquiv C hEq ιF P_F
          rw [hW_F] at h1
          have h2 := map_cast_baseChangeVariableChangePointEquiv C hEq algClosureRatToComplex
            (P_bar : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point)
          have h2' :
              ellipticAlgPointsMap W algClosureRatToComplex
                (Point.some xw_bar yw_bar hnsw_bar : EllipticAlgPoints W) =
              (hEq ▸ baseChangeVariableChangePointEquiv (F := ℂ) C W)
                (ellipticAlgPointsMap E algClosureRatToComplex P_bar) := by
            rw [← hPW_def]
            exact h2
          exact h1.trans ((congrArg _ hmap_Pbar.symm).trans h2'.symm)
        change Point.map (W' := W.toAffine) ιF (Point.some xwf ywf hnswf) =
          Point.map (W' := W.toAffine) algClosureRatToComplex (Point.some xw_bar yw_bar hnsw_bar)
          at hW_C
        rw [Point.map_some, Point.map_some, Point.some.injEq] at hW_C
        have hx_alg_C : IsAlgebraic ℚ (ιF xwf) := by
          rw [hW_C.1]
          exact (isAlgebraic_algHom_iff algClosureRatToComplex xw_bar).mp
            (Algebra.IsAlgebraic.isAlgebraic xw_bar)
        have hy_alg_C : IsAlgebraic ℚ (ιF ywf) := by
          rw [hW_C.2]
          exact (isAlgebraic_algHom_iff algClosureRatToComplex yw_bar).mp
            (Algebra.IsAlgebraic.isAlgebraic yw_bar)
        have hxwf_alg : IsAlgebraic ℚ xwf := (isAlgebraic_algHom_iff ιF xwf).mpr hx_alg_C
        have hywf_alg : IsAlgebraic ℚ ywf := (isAlgebraic_algHom_iff ιF ywf).mpr hy_alg_C
        rw [← he_F.1, ← he_F.2]
        exact ⟨(isAlgebraic_algHom_iff F.val xwf).mp hxwf_alg,
          (isAlgebraic_algHom_iff F.val ywf).mp hywf_alg⟩

/-- **`m`-Torsion Rigidity `W[m](ℚ̄) ≃+ W[m](L)`**:
For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every `m > 0`, and
every characteristic-`0` `ℚ`-algebra field `L` admitting an embedding
`ι : AlgebraicClosure ℚ →ₐ[ℚ] L`, `Point.map ι` restricts to an additive isomorphism from
`ellipticTorsionAddSubgroup W m` onto `nsmulTorsionSubgroup ((W.toAffine.baseChange L).Point) m`. -/
def torsionPointMapEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {L : Type*} [Field L] [CharZero L]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] L) {m : ℕ} (hm : 0 < m) :
    ellipticTorsionAddSubgroup W m ≃+
      nsmulTorsionSubgroup ((W.toAffine.baseChange L).Point) m := by
  let f : ellipticTorsionAddSubgroup W m →+
      nsmulTorsionSubgroup ((W.toAffine.baseChange L).Point) m :=
    { toFun := fun P ↦
        ⟨ellipticAlgPointsMap W ι P.1, by
          show m • ellipticAlgPointsMap W ι P.1 = 0
          have hP2 : m • P.1 = 0 := P.2
          rw [← map_nsmul, hP2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P₁ P₂ ↦ Subtype.ext (map_add _ P₁.1 P₂.1) }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro P₁ P₂ h12
    exact Subtype.ext (ellipticAlgPointsMap_injective W ι (congrArg Subtype.val h12))
  · rintro ⟨Q, hQ⟩
    rcases Q with _ | ⟨x, y, hns⟩
    · exact ⟨0, Subtype.ext (map_zero _)⟩
    · have hQ_tors : m • (Point.some x y hns : (W.toAffine.baseChange L).Point) = 0 := hQ
      obtain ⟨hx_alg, hy_alg⟩ := isAlgebraic_rat_coords_of_nsmul_eq_zero W hm hns hQ_tors
      obtain ⟨x_bar, hx_bar⟩ := mem_range_algHom_of_isAlgebraic_rat ι x hx_alg
      obtain ⟨y_bar, hy_bar⟩ := mem_range_algHom_of_isAlgebraic_rat ι y hy_alg
      have hns_bar : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x_bar y_bar := by
        refine (W.toAffine.baseChange_nonsingular ι.injective x_bar y_bar).mp ?_
        rw [hx_bar, hy_bar]
        exact hns
      let P_bar : EllipticAlgPoints W := Point.some x_bar y_bar hns_bar
      have hmap_P : ellipticAlgPointsMap W ι P_bar = Point.some x y hns := by
        change Point.map (W' := W.toAffine) ι (Point.some x_bar y_bar hns_bar) = Point.some x y hns
        rw [Point.map_some, Point.some.injEq]
        exact ⟨hx_bar, hy_bar⟩
      have hPbar_tors : m • P_bar = 0 := by
        apply ellipticAlgPointsMap_injective W ι
        rw [map_nsmul, map_zero, hmap_P]
        exact hQ_tors
      exact ⟨⟨P_bar, hPbar_tors⟩, Subtype.ext hmap_P⟩

end AlgebraicClosureDivisionAndTorsionRigidity

/-! ## Section 2: Classical Field-Level `G_K`-Representations `W(K̄)` and Kummer Comparison -/

section ClassicalFieldGaloisRepresentationsAndKummer

/-- Discrete carrier type of `K̄`-points `(W.toAffine.baseChange (AlgebraicClosure K)).Point` over
any field `K` of characteristic `0`. -/
def EllipticFieldAlgPoints (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [CharZero K] : Type _ :=
  (W.toAffine.baseChange (AlgebraicClosure K)).Point

instance instAddCommGroupEllipticFieldAlgPoints (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] :
    AddCommGroup (EllipticFieldAlgPoints W K) := by
  dsimp [EllipticFieldAlgPoints]; infer_instance

instance instTopologicalSpaceEllipticFieldAlgPoints (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] :
    TopologicalSpace (EllipticFieldAlgPoints W K) := ⊥

instance instDiscreteTopologyEllipticFieldAlgPoints (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] :
    DiscreteTopology (EllipticFieldAlgPoints W K) := ⟨rfl⟩

instance instIsTopologicalAddGroupEllipticFieldAlgPoints (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] :
    IsTopologicalAddGroup (EllipticFieldAlgPoints W K) := by
  have : DiscreteTopology (EllipticFieldAlgPoints W K × EllipticFieldAlgPoints W K) := inferInstance
  exact
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }

/-- Canonical `ℚ`-algebra homomorphism `(σ : Field.absoluteGaloisGroup K)` on `AlgebraicClosure K`. -/
def galoisToRatAlgHom {K : Type*} [Field K] [CharZero K] (σ : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K →ₐ[ℚ] AlgebraicClosure K :=
  RingHom.toRatAlgHom σ.toAlgHom.toRingHom

/-- Action of `σ : Field.absoluteGaloisGroup K` on `EllipticFieldAlgPoints W K`. -/
def ellipticFieldGaloisCLM (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [CharZero K]
    (σ : Field.absoluteGaloisGroup K) :
    EllipticFieldAlgPoints W K →L[ℤ] EllipticFieldAlgPoints W K where
  toLinearMap := (Point.map (W' := W.toAffine) (galoisToRatAlgHom σ)).toIntLinearMap
  cont := continuous_of_discreteTopology

/-- Continuous `ℤ`-representation of `Field.absoluteGaloisGroup K` on `W(AlgebraicClosure K)`. -/
def ellipticFieldContRep (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [CharZero K] :
    ContRepresentation ℤ (Field.absoluteGaloisGroup K) (EllipticFieldAlgPoints W K) where
  toMonoidHom :=
    { toFun := ellipticFieldGaloisCLM W K
      map_one' := by
        ext P
        change Point.map (W' := W.toAffine) (galoisToRatAlgHom 1) P = P
        rcases P with _ | ⟨x, y, h⟩ <;> rfl
      map_mul' := fun σ τ ↦ by
        ext P
        change Point.map (W' := W.toAffine) (galoisToRatAlgHom (σ * τ)) P =
          Point.map (W' := W.toAffine) (galoisToRatAlgHom σ)
            (Point.map (W' := W.toAffine) (galoisToRatAlgHom τ) P)
        rcases P with _ | ⟨x, y, h⟩ <;> rfl }

/-- `TopRep ℤ (Field.absoluteGaloisGroup K)` object for `W(AlgebraicClosure K)`. -/
abbrev ellipticFieldTopRep (W : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K] :
    TopRep ℤ (Field.absoluteGaloisGroup K) :=
  TopRep.of (ellipticFieldContRep W K)

/-- `ellipticFieldContRep W K` has open stabilizers in the Krull topology of `G_K`. -/
theorem hasOpenStabilizers_ellipticFieldContRep (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] :
    HasOpenStabilizers (ellipticFieldContRep W K) := by
  intro P
  rcases P with _ | ⟨x, y, hns⟩
  · change IsOpen {σ : Field.absoluteGaloisGroup K | ellipticFieldContRep W K σ 0 = 0}
    have huniv : {σ : Field.absoluteGaloisGroup K | ellipticFieldContRep W K σ 0 = 0} = Set.univ := by
      ext σ
      change Point.map (W' := W.toAffine) (galoisToRatAlgHom σ) 0 = 0 ↔ True
      simp
    rw [huniv]
    exact isOpen_univ
  · change IsOpen
      {σ : Field.absoluteGaloisGroup K |
        ellipticFieldContRep W K σ (Point.some x y hns) = Point.some x y hns}
    have hinter :
        {σ : Field.absoluteGaloisGroup K |
          ellipticFieldContRep W K σ (Point.some x y hns) = Point.some x y hns} =
        {σ : Field.absoluteGaloisGroup K | σ.toAlgHom x = x} ∩
          {σ : Field.absoluteGaloisGroup K | σ.toAlgHom y = y} := by
      ext σ
      change Point.map (W' := W.toAffine) (galoisToRatAlgHom σ) (Point.some x y hns) =
        Point.some x y hns ↔ _
      rw [Point.map_some, Point.some.injEq]
      rfl
    rw [hinter]
    exact (isOpen_galois_fix_singleton x).inter (isOpen_galois_fix_singleton y)

/-- Additive equivalence `(W.toAffine.baseChange K).Point ≃+ (ellipticFieldContRep W K).invariants`
identifying `W(K)` with `W(K̄)^{G_K}`. -/
def fieldToAlgClosureRatAlgHom (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] :
    K →ₐ[ℚ] AlgebraicClosure K where
  toRingHom := algebraMap K (AlgebraicClosure K)
  commutes' q := by
    have h1 : (algebraMap K (AlgebraicClosure K)).comp (algebraMap ℚ K) =
        algebraMap ℚ (AlgebraicClosure K) := RingHom.ext_rat _ _
    exact RingHom.congr_fun h1 q

def ellipticFieldInvariantsEquiv (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] :
    (W.toAffine.baseChange K).Point ≃+ (ellipticFieldContRep W K).invariants := by
  let ι : K →ₐ[ℚ] AlgebraicClosure K := fieldToAlgClosureRatAlgHom K
  have hι_inv : ∀ P : (W.toAffine.baseChange K).Point,
      Point.map (W' := W.toAffine) ι P ∈ (ellipticFieldContRep W K).invariants := by
    intro P σ
    change Point.map (W' := W.toAffine) (galoisToRatAlgHom σ)
      (Point.map (W' := W.toAffine) ι P) = Point.map (W' := W.toAffine) ι P
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · rw [Point.map_some, Point.map_some, Point.some.injEq]
      exact ⟨σ.commutes x, σ.commutes y⟩
  let toInv : (W.toAffine.baseChange K).Point →+ (ellipticFieldContRep W K).invariants :=
    { toFun := fun P ↦ ⟨Point.map (W' := W.toAffine) ι P, hι_inv P⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q ↦ Subtype.ext (map_add _ P Q) }
  refine AddEquiv.ofBijective toInv ⟨?_, ?_⟩
  · intro P Q hPQ
    exact Point.map_injective ι (congrArg Subtype.val hPQ)
  · rintro ⟨P, hP⟩
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, Subtype.ext (map_zero _)⟩
    · have hx_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom x = x := by
        intro σ
        have hσ : Point.map (W' := W.toAffine) (galoisToRatAlgHom σ) (Point.some x y h) =
            Point.some x y h := hP σ
        rw [Point.map_some, Point.some.injEq] at hσ
        exact hσ.1
      have hy_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom y = y := by
        intro σ
        have hσ : Point.map (W' := W.toAffine) (galoisToRatAlgHom σ) (Point.some x y h) =
            Point.some x y h := hP σ
        rw [Point.map_some, Point.some.injEq] at hσ
        exact hσ.2
      obtain ⟨kx, hkx⟩ := mem_range_algebraMap_of_galois_fixed x hx_fix
      obtain ⟨ky, hky⟩ := mem_range_algebraMap_of_galois_fixed y hy_fix
      have hns_k : (W.toAffine.baseChange K).Nonsingular kx ky := by
        refine (W.toAffine.baseChange_nonsingular ι.injective kx ky).mp ?_
        change (W.toAffine.baseChange (AlgebraicClosure K)).Nonsingular
          (algebraMap K (AlgebraicClosure K) kx) (algebraMap K (AlgebraicClosure K) ky)
        rw [hkx, hky]
        exact h
      refine ⟨Point.some kx ky hns_k, Subtype.ext ?_⟩
      change Point.map (W' := W.toAffine) ι (Point.some kx ky hns_k) = Point.some x y h
      rw [Point.map_some, Point.some.injEq]
      exact ⟨hkx, hky⟩

/-- Discrete carrier type of `W[m](AlgebraicClosure K)`. -/
def EllipticFieldTorsionPoints (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [CharZero K]
    (m : ℕ) : Type _ :=
  nsmulTorsionSubgroup (EllipticFieldAlgPoints W K) m

instance instAddCommGroupEllipticFieldTorsionPoints (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    AddCommGroup (EllipticFieldTorsionPoints W K m) := by
  dsimp [EllipticFieldTorsionPoints]; infer_instance

instance instTopologicalSpaceEllipticFieldTorsionPoints (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    TopologicalSpace (EllipticFieldTorsionPoints W K m) := ⊥

instance instDiscreteTopologyEllipticFieldTorsionPoints (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    DiscreteTopology (EllipticFieldTorsionPoints W K m) := ⟨rfl⟩

instance instIsTopologicalAddGroupEllipticFieldTorsionPoints (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    IsTopologicalAddGroup (EllipticFieldTorsionPoints W K m) := by
  have : DiscreteTopology (EllipticFieldTorsionPoints W K m × EllipticFieldTorsionPoints W K m) :=
    inferInstance
  exact
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }

/-- Action of `σ : Field.absoluteGaloisGroup K` on `EllipticFieldTorsionPoints W K m`. -/
def ellipticFieldTorsionGaloisCLM (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [CharZero K]
    (m : ℕ) (σ : Field.absoluteGaloisGroup K) :
    EllipticFieldTorsionPoints W K m →L[ℤ] EllipticFieldTorsionPoints W K m where
  toLinearMap :=
    (AddMonoidHom.toIntLinearMap
      { toFun := fun P ↦
          ⟨ellipticFieldGaloisCLM W K σ P.1, by
            show m • ellipticFieldGaloisCLM W K σ P.1 = 0
            have hP2 : m • P.1 = 0 := P.2
            rw [← map_nsmul, hP2, map_zero]⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1) })
  cont := continuous_of_discreteTopology

/-- Continuous `ℤ`-representation of `Field.absoluteGaloisGroup K` on `W[m](AlgebraicClosure K)`. -/
def ellipticFieldTorsionContRep (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [CharZero K]
    (m : ℕ) :
    ContRepresentation ℤ (Field.absoluteGaloisGroup K) (EllipticFieldTorsionPoints W K m) where
  toMonoidHom :=
    { toFun := ellipticFieldTorsionGaloisCLM W K m
      map_one' := by
        ext P
        exact Subtype.ext (by
          change Point.map (W' := W.toAffine) (galoisToRatAlgHom 1) P.1 = P.1
          rcases P.1 with _ | ⟨x, y, h⟩ <;> rfl)
      map_mul' := fun σ τ ↦ by
        ext P
        exact Subtype.ext (by
          change Point.map (W' := W.toAffine) (galoisToRatAlgHom (σ * τ)) P.1 =
            Point.map (W' := W.toAffine) (galoisToRatAlgHom σ)
              (Point.map (W' := W.toAffine) (galoisToRatAlgHom τ) P.1)
          rcases P.1 with _ | ⟨x, y, h⟩ <;> rfl) }

/-- `TopRep ℤ (Field.absoluteGaloisGroup K)` object for `W[m](AlgebraicClosure K)`. -/
abbrev ellipticFieldTorsionTopRep (W : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K]
    (m : ℕ) :
    TopRep ℤ (Field.absoluteGaloisGroup K) :=
  TopRep.of (ellipticFieldTorsionContRep W K m)

theorem hasOpenStabilizers_ellipticFieldTorsionContRep (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    HasOpenStabilizers (ellipticFieldTorsionContRep W K m) := by
  intro P
  have hEq :
      (repStabilizerSubgroup (ellipticFieldTorsionContRep W K m) P :
        Set (Field.absoluteGaloisGroup K)) =
      (repStabilizerSubgroup (ellipticFieldContRep W K) P.1 :
        Set (Field.absoluteGaloisGroup K)) := by
    ext σ
    exact Subtype.ext_iff
  change IsOpen
    (repStabilizerSubgroup (ellipticFieldTorsionContRep W K m) P :
      Set (Field.absoluteGaloisGroup K))
  rw [hEq]
  exact hasOpenStabilizers_ellipticFieldContRep W K P.1

/-- Inclusion morphism `ellipticFieldTorsionTopRep W K m ⟶ ellipticFieldTopRep W K`. -/
def torsionFieldInclTopRep (W : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K] (m : ℕ) :
    ellipticFieldTorsionTopRep W K m ⟶ ellipticFieldTopRep W K :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap :=
            (nsmulTorsionSubgroup (EllipticFieldAlgPoints W K) m).subtype.toIntLinearMap
          cont := continuous_of_discreteTopology }
      isIntertwining' := fun _ ↦ by ext _; rfl }

theorem torsionFieldInclTopRep_inj (W : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K]
    (m : ℕ) :
    Function.Injective (torsionFieldInclTopRep W K m).hom :=
  fun _ _ h ↦ Subtype.ext h

theorem torsionFieldInclTopRep_range_iff (W : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K]
    (m : ℕ) (v : EllipticFieldAlgPoints W K) :
    (∃ t : EllipticFieldTorsionPoints W K m, (torsionFieldInclTopRep W K m).hom t = v) ↔
      m • v = 0 :=
  ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

/-- Classical field-level Kummer connecting homomorphism
`W(K) →+ H¹_cont(G_K, W[m](AlgebraicClosure K))` (`m > 0`). -/
theorem nsmul_surjective_ellipticFieldAlgPoints (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 0 < m) :
    Function.Surjective (fun P : EllipticFieldAlgPoints W K ↦ m • P) :=
  nsmul_surjective_baseChange_algClosed W (AlgebraicClosure K) hm

def fieldKummerHom (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] {m : ℕ} (hm : 0 < m) :
    (W.toAffine.baseChange K).Point →+ continuousCohomology 1 (ellipticFieldTorsionTopRep W K m) :=
  (abstractKummerHom
    (hasOpenStabilizers_ellipticFieldContRep W K)
    (hasOpenStabilizers_ellipticFieldTorsionContRep W K m)
    (torsionFieldInclTopRep W K m)
    (torsionFieldInclTopRep_inj W K m)
    (torsionFieldInclTopRep_range_iff W K m)
    (nsmul_surjective_ellipticFieldAlgPoints W K hm)).comp
    (ellipticFieldInvariantsEquiv W K).toAddMonoidHom

/-- Induced cohomology map `H¹_cont(G_K, W[m](K̄)) →+ H¹_cont(G_K, W(K̄))`. -/
def fieldTorsionInclCohomologyHom (W : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K]
    (m : ℕ) :
    continuousCohomology 1 (ellipticFieldTorsionTopRep W K m) →+
      continuousCohomology 1 (ellipticFieldTopRep W K) :=
  let idK := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let ι_res :
      TopRep.res idK.toMonoidHom (ellipticFieldTorsionTopRep W K m) ⟶ ellipticFieldTopRep W K :=
    torsionFieldInclTopRep W K m
  (ContinuousCohomology.map idK ι_res 1).hom.toAddMonoidHom

/-- Classical field-level Kummer kernel identity: `ker(fieldKummerHom W K hm) = m • W(K)`. -/
theorem fieldKummerHom_eq_zero_iff (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] {m : ℕ} (hm : 0 < m)
    (P : (W.toAffine.baseChange K).Point) :
    fieldKummerHom W K hm P = 0 ↔ P ∈ nsmulImageSubgroup (W.toAffine.baseChange K).Point m := by
  dsimp [fieldKummerHom]
  rw [abstractKummerHom_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    dsimp only at hz
    refine ⟨(ellipticFieldInvariantsEquiv W K).symm z, ?_⟩
    dsimp only
    apply (ellipticFieldInvariantsEquiv W K).injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, hz]
  · rintro ⟨Q, rfl⟩
    refine ⟨ellipticFieldInvariantsEquiv W K Q, ?_⟩
    dsimp only
    exact (map_nsmul (ellipticFieldInvariantsEquiv W K) m Q).symm

/-- Classical field-level Kummer image identity:
`s ∈ Set.range (fieldKummerHom W K hm) ↔ fieldTorsionInclCohomologyHom W K m s = 0`. -/
theorem mem_range_fieldKummerHom_iff (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] {m : ℕ} (hm : 0 < m)
    (s : continuousCohomology 1 (ellipticFieldTorsionTopRep W K m)) :
    s ∈ Set.range (fieldKummerHom W K hm) ↔ fieldTorsionInclCohomologyHom W K m s = 0 := by
  have hrange :
      Set.range (fieldKummerHom W K hm) =
        Set.range (abstractKummerHom
          (hasOpenStabilizers_ellipticFieldContRep W K)
          (hasOpenStabilizers_ellipticFieldTorsionContRep W K m)
          (torsionFieldInclTopRep W K m)
          (torsionFieldInclTopRep_inj W K m)
          (torsionFieldInclTopRep_range_iff W K m)
          (nsmul_surjective_ellipticFieldAlgPoints W K hm)) := by
    ext t
    simp only [fieldKummerHom, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
      Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨P, hP⟩ ↦ ⟨ellipticFieldInvariantsEquiv W K P, hP⟩,
      fun ⟨x, hx⟩ ↦ ⟨(ellipticFieldInvariantsEquiv W K).symm x, by simpa using hx⟩⟩
  rw [hrange]
  exact mem_range_abstractKummerHom_iff _ _ _ _ _ _ s

/-- Classical field-level torsion-image identity:
`u ∈ Set.range (fieldTorsionInclCohomologyHom W K m) ↔ m • u = 0`. -/
theorem mem_range_fieldTorsionInclCohomologyHom_iff (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [CharZero K] {m : ℕ} (hm : 0 < m)
    (u : continuousCohomology 1 (ellipticFieldTopRep W K)) :
    u ∈ Set.range (fieldTorsionInclCohomologyHom W K m) ↔ m • u = 0 :=
  mem_range_torsionInclCohomology_iff
    (hasOpenStabilizers_ellipticFieldContRep W K)
    (hasOpenStabilizers_ellipticFieldTorsionContRep W K m)
    (torsionFieldInclTopRep W K m)
    (torsionFieldInclTopRep_inj W K m)
    (torsionFieldInclTopRep_range_iff W K m)
    (nsmul_surjective_ellipticFieldAlgPoints W K hm) u

/-- Canonical `ℚ`-algebra homomorphism `AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K` induced by
`algebraMap ℚ K`. -/
def algClosureRatToFieldAlgClosure (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] :
    AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
  RingHom.toRatAlgHom (algClosureMapOfRingHom (algebraMap ℚ K))

/-- `G_K`-intertwining morphism `TopRep.res φ_K (ellipticTopRep W) ⟶ ellipticFieldTopRep W K`
induced by `algClosureRatToFieldAlgClosure K`. -/
def algClosureToFieldTopRepHom (W : WeierstrassCurve ℚ)
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] :
    TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom (ellipticTopRep W) ⟶
      ellipticFieldTopRep W K :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap :=
            (ellipticAlgPointsMap W (algClosureRatToFieldAlgClosure K)).toIntLinearMap
          cont := continuous_of_discreteTopology }
      isIntertwining' := fun σ ↦ by
        ext P
        let τ : Gal(AlgebraicClosure ℚ / ℚ) :=
          Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ
        have hP_eq :
            Point.map (W' := W.toAffine) (algClosureRatToFieldAlgClosure K)
              (Point.map (W' := W.toAffine) τ.toAlgHom P) =
            Point.map (W' := W.toAffine) (galoisToRatAlgHom σ)
              (Point.map (W' := W.toAffine) (algClosureRatToFieldAlgClosure K) P) := by
          rcases P with _ | ⟨x, y, h⟩
          · rfl
          · rw [Point.map_some, Point.map_some, Point.map_some, Point.map_some, Point.some.injEq]
            exact ⟨algClosureMapOfRingHom_comm_galois (algebraMap ℚ K) σ x,
              algClosureMapOfRingHom_comm_galois (algebraMap ℚ K) σ y⟩
        exact hP_eq }

/-- **`G_K`-Equivariant `m`-Torsion Isomorphism `W[m](ℚ̄) ≅ W[m](AlgebraicClosure K)`**:
In `TopRep ℤ (Field.absoluteGaloisGroup K)`, `algClosureRatToFieldAlgClosure K` induces a natural
isomorphism between `TopRep.res φ_K (ellipticTorsionTopRep W m)` and
`ellipticFieldTorsionTopRep W K m` (`m > 0`). -/
def algClosureToFieldTorsionTopRepIso (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] {m : ℕ} (hm : 0 < m) :
    TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
      (ellipticTorsionTopRep W m) ≅
    ellipticFieldTorsionTopRep W K m := by
  let e : EllipticTorsionAlgPoints W m ≃+ EllipticFieldTorsionPoints W K m :=
    torsionPointMapEquiv W (algClosureRatToFieldAlgClosure K) hm
  have he_comm : ∀ (σ : Field.absoluteGaloisGroup K) (P : EllipticTorsionAlgPoints W m),
      e (ellipticTorsionGaloisCLM W m (Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ) P) =
        ellipticFieldTorsionGaloisCLM W K m σ (e P) := by
    intro σ P
    apply Subtype.ext
    let τ : Gal(AlgebraicClosure ℚ / ℚ) :=
      Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ
    change Point.map (W' := W.toAffine) (algClosureRatToFieldAlgClosure K)
        (Point.map (W' := W.toAffine) τ.toAlgHom P.1) =
      Point.map (W' := W.toAffine) (galoisToRatAlgHom σ)
        (Point.map (W' := W.toAffine) (algClosureRatToFieldAlgClosure K) P.1)
    rcases P.1 with _ | ⟨x, y, h⟩
    · rfl
    · rw [Point.map_some, Point.map_some, Point.map_some, Point.map_some, Point.some.injEq]
      exact ⟨algClosureMapOfRingHom_comm_galois (algebraMap ℚ K) σ x,
        algClosureMapOfRingHom_comm_galois (algebraMap ℚ K) σ y⟩
  exact
    { hom := TopRep.ofHom
        { toContinuousLinearMap :=
            { toLinearMap := e.toAddMonoidHom.toIntLinearMap
              cont := continuous_of_discreteTopology }
          isIntertwining' := fun σ ↦ by ext P; exact he_comm σ P }
      inv := TopRep.ofHom
        { toContinuousLinearMap :=
            { toLinearMap := e.symm.toAddMonoidHom.toIntLinearMap
              cont := continuous_of_discreteTopology }
          isIntertwining' := fun σ ↦ by
            ext Q
            apply e.injective
            change e (e.symm (ellipticFieldTorsionGaloisCLM W K m σ Q)) =
              e (ellipticTorsionGaloisCLM W m
                (Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ) (e.symm Q))
            rw [e.apply_symm_apply, he_comm σ (e.symm Q), e.apply_symm_apply] }
      hom_inv_id := by ext P; exact e.symm_apply_apply P
      inv_hom_id := by ext Q; exact e.apply_symm_apply Q }

/-- Isomorphism in `TopModuleCat ℤ` between `H¹_cont(G_K, W[m](ℚ̄))` and
`H¹_cont(G_K, W[m](AlgebraicClosure K))`. -/
def algClosureToFieldTorsionCohomologyIso (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] {m : ℕ} (hm : 0 < m) :
    continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
        (ellipticTorsionTopRep W m)) ≅
    continuousCohomology 1 (ellipticFieldTorsionTopRep W K m) :=
  continuousCohomologyIsoOfTopRepIso (algClosureToFieldTorsionTopRepIso W K hm) 1

/-- Additive isomorphism `H¹_cont(G_K, W[m](ℚ̄)) ≃+ H¹_cont(G_K, W[m](AlgebraicClosure K))` (`m > 0`). -/
def algClosureToFieldTorsionCohomologyEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] {m : ℕ} (hm : 0 < m) :
    continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
        (ellipticTorsionTopRep W m)) ≃+
    continuousCohomology 1 (ellipticFieldTorsionTopRep W K m) where
  toFun := (algClosureToFieldTorsionCohomologyIso W K hm).hom.hom
  invFun := (algClosureToFieldTorsionCohomologyIso W K hm).inv.hom
  left_inv x := by
    change ((algClosureToFieldTorsionCohomologyIso W K hm).hom ≫
      (algClosureToFieldTorsionCohomologyIso W K hm).inv).hom x = x
    rw [(algClosureToFieldTorsionCohomologyIso W K hm).hom_inv_id]
    rfl
  right_inv y := by
    change ((algClosureToFieldTorsionCohomologyIso W K hm).inv ≫
      (algClosureToFieldTorsionCohomologyIso W K hm).hom).hom y = y
    rw [(algClosureToFieldTorsionCohomologyIso W K hm).inv_hom_id]
    rfl
  map_add' x y := map_add (algClosureToFieldTorsionCohomologyIso W K hm).hom.hom x y

/-- Comparison homomorphism `H¹_cont(G_K, W(ℚ̄)) →+ H¹_cont(G_K, W(AlgebraicClosure K))`. -/
def algClosureToFieldEllipticCohomologyHom (W : WeierstrassCurve ℚ)
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] :
    continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
        (ellipticTopRep W)) →+
    continuousCohomology 1 (ellipticFieldTopRep W K) :=
  let idK := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let f_res :
      TopRep.res idK.toMonoidHom
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
          (ellipticTopRep W)) ⟶
      ellipticFieldTopRep W K :=
    algClosureToFieldTopRepHom W K
  (ContinuousCohomology.map idK f_res 1).hom.toAddMonoidHom

/-- Auxiliary map `W(ℚ̄)^{G_K} →+ W(K̄)^{G_K}` induced by `algClosureRatToFieldAlgClosure K`. -/
def algClosureInvariantsToFieldInvariantsHom (W : WeierstrassCurve ℚ)
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] :
    (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
      (ellipticTopRep W)).ρ.invariants →+
    (ellipticFieldContRep W K).invariants where
  toFun P :=
    ⟨ellipticAlgPointsMap W (algClosureRatToFieldAlgClosure K) P.1, by
      intro σ
      have hcomm := congrArg (fun L ↦ L P.1)
        ((algClosureToFieldTopRepHom W K).hom.isIntertwining' σ)
      exact hcomm.symm.trans
        (congrArg (ellipticAlgPointsMap W (algClosureRatToFieldAlgClosure K)) (P.2 σ))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P.1 Q.1)

/-- Inclusion homomorphism `W(ℚ̄)^{G_K} →+ W(K)` induced by `algClosureRatToFieldAlgClosure K`. -/
def algClosureInvariantsToFieldPointsHom (W : WeierstrassCurve ℚ)
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] :
    (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
      (ellipticTopRep W)).ρ.invariants →+
    (W.toAffine.baseChange K).Point :=
  (ellipticFieldInvariantsEquiv W K).symm.toAddMonoidHom.comp
    (algClosureInvariantsToFieldInvariantsHom W K)

theorem algClosureInvariantsToFieldPointsHom_injective (W : WeierstrassCurve ℚ)
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K] :
    Function.Injective (algClosureInvariantsToFieldPointsHom W K) := by
  intro P Q hPQ
  have hinv : algClosureInvariantsToFieldInvariantsHom W K P =
      algClosureInvariantsToFieldInvariantsHom W K Q :=
    (ellipticFieldInvariantsEquiv W K).symm.injective hPQ
  exact Subtype.ext
    (ellipticAlgPointsMap_injective W (algClosureRatToFieldAlgClosure K)
      (congrArg Subtype.val hinv))

/-- Exact characterization of the image of `W(ℚ̄)^{G_K} →+ W(K)`: a point `P ∈ W(K)` lifts to
`W(ℚ̄)^{G_K}` if and only if either `P = 0` or its coordinates `(x, y)` in `K` are both algebraic
over `ℚ`. -/
theorem mem_range_algClosureInvariantsToFieldPointsHom_iff (W : WeierstrassCurve ℚ)
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K]
    (P : (W.toAffine.baseChange K).Point) :
    P ∈ Set.range (algClosureInvariantsToFieldPointsHom W K) ↔
      match P with
      | 0 => True
      | Point.some x y _ => IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  let ιK : K →ₐ[ℚ] AlgebraicClosure K := fieldToAlgClosureRatAlgHom K
  let jQ := algClosureRatToFieldAlgClosure K
  constructor
  · rintro ⟨Q, rfl⟩
    have hEq :
        Point.map (W' := W.toAffine) ιK (algClosureInvariantsToFieldPointsHom W K Q) =
          ellipticAlgPointsMap W jQ Q.1 :=
      congrArg Subtype.val
        ((ellipticFieldInvariantsEquiv W K).apply_symm_apply
          (algClosureInvariantsToFieldInvariantsHom W K Q))
    rcases hP : algClosureInvariantsToFieldPointsHom W K Q with _ | ⟨x, y, hns⟩
    · trivial
    · rw [hP] at hEq
      have hQ1_def : ∃ R : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point, Q.1 = R :=
        ⟨Q.1, rfl⟩
      obtain ⟨R, hQR⟩ := hQ1_def
      rcases R with _ | ⟨xb, yb, hnsb⟩
      · have hQ0 : Q.1 = (0 : EllipticAlgPoints W) := hQR
        rw [hQ0, map_zero, Point.map_some] at hEq
        exact False.elim (by cases hEq)
      · rw [hQR] at hEq
        change Point.map (W' := W.toAffine) ιK (Point.some x y hns) =
          Point.map (W' := W.toAffine) jQ (Point.some xb yb hnsb) at hEq
        rw [Point.map_some, Point.map_some, Point.some.injEq] at hEq
        have hx_alg : IsAlgebraic ℚ (ιK x) := by
          rw [hEq.1]
          exact (isAlgebraic_algHom_iff jQ xb).mp (Algebra.IsAlgebraic.isAlgebraic xb)
        have hy_alg : IsAlgebraic ℚ (ιK y) := by
          rw [hEq.2]
          exact (isAlgebraic_algHom_iff jQ yb).mp (Algebra.IsAlgebraic.isAlgebraic yb)

        exact ⟨(isAlgebraic_algHom_iff ιK x).mpr hx_alg,
          (isAlgebraic_algHom_iff ιK y).mpr hy_alg⟩
  · rcases P with _ | ⟨x, y, hns⟩
    · intro _
      exact ⟨0, map_zero _⟩
    · rintro ⟨hx_alg, hy_alg⟩
      have hx_alg_bar : IsAlgebraic ℚ (ιK x) := (isAlgebraic_algHom_iff ιK x).mp hx_alg
      have hy_alg_bar : IsAlgebraic ℚ (ιK y) := (isAlgebraic_algHom_iff ιK y).mp hy_alg
      obtain ⟨xb, hxb⟩ := mem_range_algHom_of_isAlgebraic_rat jQ (ιK x) hx_alg_bar
      obtain ⟨yb, hyb⟩ := mem_range_algHom_of_isAlgebraic_rat jQ (ιK y) hy_alg_bar
      have hnsb : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular xb yb := by
        refine (W.toAffine.baseChange_nonsingular jQ.injective xb yb).mp ?_
        rw [hxb, hyb]
        exact (W.toAffine.baseChange_nonsingular ιK.injective x y).mpr hns
      let Qb : EllipticAlgPoints W := Point.some xb yb hnsb
      have hQb_inv :
          Qb ∈ (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
            (ellipticTopRep W)).ρ.invariants := by
        intro σ
        let τ : Gal(AlgebraicClosure ℚ / ℚ) :=
          Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ
        apply ellipticAlgPointsMap_injective W jQ
        change Point.map (W' := W.toAffine) jQ
            (Point.map (W' := W.toAffine) τ.toAlgHom (Point.some xb yb hnsb)) =
          Point.map (W' := W.toAffine) jQ (Point.some xb yb hnsb)
        rw [Point.map_some, Point.map_some, Point.map_some, Point.some.injEq]
        have hcx : jQ (τ.toAlgHom xb) = σ.toAlgHom (jQ xb) :=
          algClosureMapOfRingHom_comm_galois (algebraMap ℚ K) σ xb
        have hcy : jQ (τ.toAlgHom yb) = σ.toAlgHom (jQ yb) :=
          algClosureMapOfRingHom_comm_galois (algebraMap ℚ K) σ yb
        rw [hcx, hcy, hxb, hyb]
        exact ⟨σ.commutes x, σ.commutes y⟩
      refine ⟨⟨Qb, hQb_inv⟩, ?_⟩
      apply (ellipticFieldInvariantsEquiv W K).injective
      apply Subtype.ext
      have hlhs :
          ((ellipticFieldInvariantsEquiv W K)
            (algClosureInvariantsToFieldPointsHom W K ⟨Qb, hQb_inv⟩)).1 =
          ellipticAlgPointsMap W jQ Qb :=
        congrArg Subtype.val
          ((ellipticFieldInvariantsEquiv W K).apply_symm_apply
            (algClosureInvariantsToFieldInvariantsHom W K ⟨Qb, hQb_inv⟩))
      rw [hlhs]
      change Point.map (W' := W.toAffine) jQ (Point.some xb yb hnsb) =
        Point.map (W' := W.toAffine) ιK (Point.some x y hns)
      rw [Point.map_some, Point.map_some, Point.some.injEq]
      exact ⟨hxb, hyb⟩

/-- **Commutativity of the Left Local Kummer Comparison Square at `v : RatPlace`**:
`algClosureToFieldTorsionCohomologyEquiv` intertwines `localKummerHom W v hm` with
`fieldKummerHom W (ratCompletion v) hm ∘ algClosureInvariantsToFieldPointsHom W (ratCompletion v)`. -/
theorem algClosureToFieldTorsionCohomologyEquiv_localKummerHom
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : RatPlace) {m : ℕ} (hm : 0 < m)
    (x : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
      (ellipticTopRep W)).ρ.invariants) :
    algClosureToFieldTorsionCohomologyEquiv W (ratCompletion v) hm (localKummerHom W v hm x) =
      fieldKummerHom W (ratCompletion v) hm
        (algClosureInvariantsToFieldPointsHom W (ratCompletion v) x) := by
  let K := ratCompletion v
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let hρ_alg := hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticContRep W) φ_v
  let hρ_m_alg := hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticTorsionContRep W m) φ_v
  let hρ_fld := hasOpenStabilizers_ellipticFieldContRep W K
  let hρ_m_fld := hasOpenStabilizers_ellipticFieldTorsionContRep W K m
  obtain ⟨y_alg, hy_alg⟩ := nsmul_surjective_ellipticAlgPoints W hm x.1
  dsimp only at hy_alg
  let mapAlgToFld : EllipticAlgPoints W →+ EllipticFieldAlgPoints W K :=
    ellipticAlgPointsMap W (algClosureRatToFieldAlgClosure K)
  let y_fld : EllipticFieldAlgPoints W K := mapAlgToFld y_alg
  let x_fld := ellipticFieldInvariantsEquiv W K (algClosureInvariantsToFieldPointsHom W K x)
  have hx_fld_val : x_fld.1 = mapAlgToFld x.1 :=
    congrArg Subtype.val
      ((ellipticFieldInvariantsEquiv W K).apply_symm_apply
        (algClosureInvariantsToFieldInvariantsHom W K x))
  have hy_fld : m • y_fld = x_fld.1 := by
    dsimp [y_fld]
    rw [hx_fld_val, ← map_nsmul, hy_alg]
  apply (continuousCohomologyOneEquiv hρ_m_fld).injective
  let idK := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let iso_m := algClosureToFieldTorsionTopRepIso W K hm
  let iso_hom_res :
      TopRep.res idK.toMonoidHom
        (TopRep.of (TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m)).ρ) ⟶
      TopRep.of (ellipticFieldTorsionContRep W K m) :=
    iso_m.hom
  have hnat := continuousCohomologyOneEquiv_map hρ_m_alg hρ_m_fld idK iso_hom_res
    (localKummerHom W v hm x)
  change continuousCohomologyOneEquiv hρ_m_fld
      ((ContinuousCohomology.map idK iso_hom_res 1).hom (localKummerHom W v hm x)) =
    continuousCohomologyOneEquiv hρ_m_fld
      (abstractKummerHom hρ_fld hρ_m_fld
        (torsionFieldInclTopRep W K m)
        (torsionFieldInclTopRep_inj W K m)
        (torsionFieldInclTopRep_range_iff W K m)
        (nsmul_surjective_ellipticFieldAlgPoints W K hm) x_fld)
  rw [hnat]
  dsimp only [localKummerHom]
  rw [abstractKummerHom_apply_of_nsmul hρ_alg hρ_m_alg
      ((TopRep.resFunctor φ_v.toMonoidHom).map (torsionInclTopRep W m))
      (torsionInclTopRep_inj W m)
      (torsionInclTopRep_range_iff W m)
      (nsmul_surjective_ellipticAlgPoints W hm) x hy_alg,
    abstractKummerHom_apply_of_nsmul hρ_fld hρ_m_fld
      (torsionFieldInclTopRep W K m)
      (torsionFieldInclTopRep_inj W K m)
      (torsionFieldInclTopRep_range_iff W K m)
      (nsmul_surjective_ellipticFieldAlgPoints W K hm) x_fld hy_fld]
  change QuotientAddGroup.mk (mapContinuousOneCocycleHom idK iso_hom_res _) =
    QuotientAddGroup.mk _
  refine congrArg QuotientAddGroup.mk ?_
  apply Subtype.ext; ext σ
  apply torsionFieldInclTopRep_inj W K m
  have hrhs :=
    abstractKummerCocycleOfDiv_spec hρ_fld
      (torsionFieldInclTopRep W K m)
      (torsionFieldInclTopRep_inj W K m)
      (torsionFieldInclTopRep_range_iff W K m)
      y_fld (nsmul_orbit_sub_eq_zero_of_invariant x_fld hy_fld) σ
  have hlhs_alg :=
    abstractKummerCocycleOfDiv_spec hρ_alg
      ((TopRep.resFunctor φ_v.toMonoidHom).map (torsionInclTopRep W m))
      (torsionInclTopRep_inj W m)
      (torsionInclTopRep_range_iff W m)
      y_alg (nsmul_orbit_sub_eq_zero_of_invariant x hy_alg) σ
  have hcomm : mapAlgToFld ((ellipticContRep W (φ_v σ)) y_alg) =
      (ellipticFieldContRep W K σ) y_fld :=
    congrArg (fun L ↦ L y_alg) ((algClosureToFieldTopRepHom W K).hom.isIntertwining' σ)
  have hstep1 :
      mapAlgToFld
        (((TopRep.resFunctor φ_v.toMonoidHom).map (torsionInclTopRep W m)).hom
          ((abstractKummerCocycleOfDiv hρ_alg
            ((TopRep.resFunctor φ_v.toMonoidHom).map (torsionInclTopRep W m))
            (torsionInclTopRep_inj W m) (torsionInclTopRep_range_iff W m) y_alg
            (nsmul_orbit_sub_eq_zero_of_invariant x hy_alg)).1 σ)) =
      (ellipticFieldContRep W K σ) y_fld - y_fld :=
    (congrArg mapAlgToFld hlhs_alg).trans
      ((map_sub mapAlgToFld _ _).trans (congrArg (fun u ↦ u - y_fld) hcomm))
  exact hstep1.trans hrhs.symm

/-- **Commutativity of the Right Local Kummer Comparison Square at `v : RatPlace`**:
`algClosureToFieldEllipticCohomologyHom` and `algClosureToFieldTorsionCohomologyEquiv` commute with
`localTorsionInclCohomologyHom` and `fieldTorsionInclCohomologyHom`. -/
theorem fieldTorsionInclCohomologyHom_comp_algClosureEquiv
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : RatPlace) {m : ℕ} (hm : 0 < m)
    (s : continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
        (ellipticTorsionTopRep W m))) :
    fieldTorsionInclCohomologyHom W (ratCompletion v) m
        (algClosureToFieldTorsionCohomologyEquiv W (ratCompletion v) hm s) =
      algClosureToFieldEllipticCohomologyHom W (ratCompletion v)
        (localTorsionInclCohomologyHom W m v s) := by
  let K := ratCompletion v
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let idK := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let iso_m := algClosureToFieldTorsionTopRepIso W K hm
  let ι_fld : TopRep.res idK.toMonoidHom (ellipticFieldTorsionTopRep W K m) ⟶
      ellipticFieldTopRep W K := torsionFieldInclTopRep W K m
  let ι_loc :
      TopRep.res idK.toMonoidHom
        (TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m)) ⟶
      TopRep.res φ_v.toMonoidHom (ellipticTopRep W) :=
    (TopRep.resFunctor φ_v.toMonoidHom).map (torsionInclTopRep W m)
  let f_fld :
      TopRep.res idK.toMonoidHom
        (TopRep.res φ_v.toMonoidHom (ellipticTopRep W)) ⟶
      ellipticFieldTopRep W K :=
    algClosureToFieldTopRepHom W K
  have h1 := (ContinuousCohomology.map_comp idK idK
    (X := TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m))
    (Y := ellipticFieldTorsionTopRep W K m)
    (Z := ellipticFieldTopRep W K)
    iso_m.hom ι_fld 1).symm
  have h2 := ContinuousCohomology.map_comp idK idK
    (X := TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W m))
    (Y := TopRep.res φ_v.toMonoidHom (ellipticTopRep W))
    (Z := ellipticFieldTopRep W K)
    ι_loc f_fld 1
  have hmor :
      ((TopRep.resFunctor idK.toMonoidHom).map iso_m.hom) ≫ ι_fld =
        ((TopRep.resFunctor idK.toMonoidHom).map ι_loc) ≫ f_fld := by
    ext P
    dsimp [iso_m, ι_fld, ι_loc, f_fld, algClosureToFieldTorsionTopRepIso,
      torsionPointMapEquiv, torsionFieldInclTopRep, torsionInclTopRep,
      torsionInclIntertwining, algClosureToFieldTopRepHom]
    rfl
  have heq_mor :
      ContinuousCohomology.map (idK.comp idK)
        (((TopRep.resFunctor idK.toMonoidHom).map iso_m.hom) ≫ ι_fld) 1 =
      ContinuousCohomology.map (idK.comp idK)
        (((TopRep.resFunctor idK.toMonoidHom).map ι_loc) ≫ f_fld) 1 :=
    congrArg (fun k ↦ ContinuousCohomology.map (idK.comp idK) k 1) hmor
  have hcomp := h1.trans (heq_mor.trans h2)
  exact congrArg (fun g ↦ TopModuleCat.Hom.hom g s) hcomp

end ClassicalFieldGaloisRepresentationsAndKummer

/-! ## Section 3: Uniform Banach-Contraction `[m]`-Divisibility Near `0` Over Normed Fields -/

section FormalGroupBanachDivisibility

/-- Reusable Banach contraction fixed-point theorem on a closed ball `{x : K | ‖x - c‖ ≤ r}` in any
complete normed field `K`: if `g : K → K` maps `{x | ‖x - c‖ ≤ r}` (`0 ≤ r`) into itself with
Lipschitz factor `0 ≤ q < 1`, then `g` has a unique fixed point in `{x | ‖x - c‖ ≤ r}`. -/
theorem existsUnique_fixedPoint_on_closedBall {K : Type*} [NormedField K] [CompleteSpace K]
    (c : K) {r q : ℝ} (hr : 0 ≤ r) (hq_nonneg : 0 ≤ q) (hq_lt : q < 1)
    (g : K → K)
    (hmap : ∀ x : K, ‖x - c‖ ≤ r → ‖g x - c‖ ≤ r)
    (hlip : ∀ x y : K, ‖x - c‖ ≤ r → ‖y - c‖ ≤ r → ‖g x - g y‖ ≤ q * ‖x - y‖) :
    ∃! x : K, ‖x - c‖ ≤ r ∧ g x = x := by
  let B := Metric.closedBall c r
  have _ : CompleteSpace B := (Metric.isClosed_closedBall (x := c) (ε := r)).completeSpace_coe
  have _ : Nonempty B := ⟨⟨c, Metric.mem_closedBall_self hr⟩⟩
  have hmem_norm : ∀ u : B, ‖u.1 - c‖ ≤ r := by
    intro u
    have hu : dist u.1 c ≤ r := Metric.mem_closedBall.mp u.2
    rwa [dist_eq_norm] at hu
  let q_nn : NNReal := ⟨q, hq_nonneg⟩
  have hq_nn_lt : q_nn < 1 := by exact_mod_cast hq_lt
  let gB : B → B := fun x ↦
    ⟨g x.1, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hmap x.1 (hmem_norm x)⟩
  have hlipB : LipschitzWith q_nn gB := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (g x.1) (g y.1) ≤ q * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip x.1 y.1 (hmem_norm x) (hmem_norm y)
  have hcontr : ContractingWith q_nn gB := ⟨hq_nn_lt, hlipB⟩
  let x₀ : B := hcontr.fixedPoint gB
  have hfp : gB x₀ = x₀ := hcontr.fixedPoint_isFixedPt
  have hx₀_ball : ‖x₀.1 - c‖ ≤ r := hmem_norm x₀
  have hx₀_eq : g x₀.1 = x₀.1 := congrArg Subtype.val hfp
  refine ⟨x₀.1, ⟨hx₀_ball, hx₀_eq⟩, ?_⟩
  rintro y ⟨hy_ball, hy_eq⟩
  have hy_mem : y ∈ B := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy_ball
  have hy_fp : Function.IsFixedPt gB ⟨y, hy_mem⟩ := Subtype.ext hy_eq
  exact congrArg Subtype.val (hcontr.fixedPoint_unique hy_fp)

/-- Upper scale `M(a, b) = max 1 (max ‖a‖ ‖b‖) ≥ 1` controlling formal-group radii on
`shortWeierstrassCurve a b`. -/
def formalScale {K : Type*} [NormedField K] (a b : K) : ℝ :=
  max 1 (max ‖a‖ ‖b‖)

theorem one_le_formalScale {K : Type*} [NormedField K] (a b : K) :
    1 ≤ formalScale a b :=
  le_max_left _ _

theorem formalScale_pos {K : Type*} [NormedField K] (a b : K) :
    0 < formalScale a b :=
  lt_of_lt_of_le zero_lt_one (one_le_formalScale a b)

theorem norm_a_le_formalScale {K : Type*} [NormedField K] (a b : K) :
    ‖a‖ ≤ formalScale a b :=
  le_trans (le_max_left ‖a‖ ‖b‖) (le_max_right 1 _)

theorem norm_b_le_formalScale {K : Type*} [NormedField K] (a b : K) :
    ‖b‖ ≤ formalScale a b :=
  le_trans (le_max_right ‖a‖ ‖b‖) (le_max_right 1 _)

/-- Radius `r_w(a, b) = 1 / (8 * formalScale a b)` on which `w = z^3 + a z w^2 + b w^3` has a
unique contraction fixed point for `‖z‖ ≤ r_w(a, b)`. -/
def formalWRadius {K : Type*} [NormedField K] (a b : K) : ℝ :=
  1 / (8 * formalScale a b)

theorem formalWRadius_pos {K : Type*} [NormedField K] (a b : K) :
    0 < formalWRadius a b := by
  unfold formalWRadius
  have hM := formalScale_pos a b
  positivity

theorem formalScale_mul_formalWRadius {K : Type*} [NormedField K] (a b : K) :
    formalScale a b * formalWRadius a b = 1 / 8 := by
  unfold formalWRadius
  have hM : formalScale a b ≠ 0 := (formalScale_pos a b).ne'
  field_simp [hM]

theorem formalWRadius_le_one_eighth {K : Type*} [NormedField K] (a b : K) :
    formalWRadius a b ≤ 1 / 8 := by
  have h1 : 1 * formalWRadius a b ≤ formalScale a b * formalWRadius a b :=
    mul_le_mul_of_nonneg_right (one_le_formalScale a b) (formalWRadius_pos a b).le
  linarith [formalScale_mul_formalWRadius a b]

/-- Key contraction step for `w ↦ z^3 + a z w^2 + b w^3` on `‖w‖ ≤ formalWRadius a b`. -/
theorem formalW_step_lip_factor {K : Type*} [NormedField K] (a b z w₁ w₂ : K)
    (hz : ‖z‖ ≤ formalWRadius a b) (hw₁ : ‖w₁‖ ≤ formalWRadius a b)
    (hw₂ : ‖w₂‖ ≤ formalWRadius a b) :
    ‖a * z * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ ≤ 1 / 2 := by
  have hM_nn : 0 ≤ formalScale a b := (formalScale_pos a b).le
  have hM_rw := formalScale_mul_formalWRadius a b
  have hrw_le := formalWRadius_le_one_eighth a b
  have hrw_nn := (formalWRadius_pos a b).le
  have ha := norm_a_le_formalScale a b
  have hb := norm_b_le_formalScale a b
  have h1 : ‖a * z * (w₁ + w₂)‖ ≤ (1 : ℝ) / 32 := by
    have hmul1 : ‖a‖ * ‖z‖ ≤ formalScale a b * formalWRadius a b :=
      mul_le_mul ha hz (norm_nonneg z) hM_nn
    have hsum1 : ‖w₁ + w₂‖ ≤ 2 * formalWRadius a b := by
      linarith [norm_add_le w₁ w₂]
    calc ‖a * z * (w₁ + w₂)‖
        = (‖a‖ * ‖z‖) * ‖w₁ + w₂‖ := by rw [norm_mul, norm_mul]
      _ ≤ (formalScale a b * formalWRadius a b) * (2 * formalWRadius a b) :=
          mul_le_mul hmul1 hsum1 (norm_nonneg _) (by positivity)
      _ = (1 / 4) * formalWRadius a b := by rw [hM_rw]; ring
      _ ≤ 1 / 32 := by linarith
  have h2 : ‖b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ ≤ (3 : ℝ) / 64 := by
    have hsq : ‖w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2‖ ≤ 3 * (formalWRadius a b) ^ 2 := by
      calc ‖w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2‖
          ≤ ‖w₁ ^ 2 + w₁ * w₂‖ + ‖w₂ ^ 2‖ := norm_add_le _ _
        _ ≤ ‖w₁ ^ 2‖ + ‖w₁ * w₂‖ + ‖w₂ ^ 2‖ := by gcongr; exact norm_add_le _ _
        _ = ‖w₁‖ ^ 2 + ‖w₁‖ * ‖w₂‖ + ‖w₂‖ ^ 2 := by
            rw [norm_pow, norm_mul, norm_pow]
        _ ≤ formalWRadius a b ^ 2 + formalWRadius a b * formalWRadius a b +
              formalWRadius a b ^ 2 := by
            nlinarith [norm_nonneg w₁, norm_nonneg w₂]
        _ = 3 * (formalWRadius a b) ^ 2 := by ring
    calc ‖b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖
        = ‖b‖ * ‖w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2‖ := norm_mul _ _
      _ ≤ formalScale a b * (3 * (formalWRadius a b) ^ 2) :=
          mul_le_mul hb hsq (norm_nonneg _) hM_nn
      _ = 3 * (formalScale a b * formalWRadius a b) * formalWRadius a b := by ring
      _ ≤ 3 / 64 := by rw [hM_rw]; linarith
  calc ‖a * z * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖
      ≤ ‖a * z * (w₁ + w₂)‖ + ‖b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ := norm_add_le _ _
    _ ≤ 1 / 2 := by linarith

/-- Existence and uniqueness of the formal-group `w`-coordinate solving
`z^3 + a z w^2 + b w^3 = w` in `‖w‖ ≤ formalWRadius a b` for `‖z‖ ≤ formalWRadius a b`. -/
theorem existsUnique_formalW {K : Type*} [NormedField K] [CompleteSpace K]
    (a b z : K) (hz : ‖z‖ ≤ formalWRadius a b) :
    ∃! w : K, ‖w‖ ≤ formalWRadius a b ∧ z ^ 3 + a * z * w ^ 2 + b * w ^ 3 = w := by
  have hrw_pos := formalWRadius_pos a b
  have hrw_le := formalWRadius_le_one_eighth a b
  let g : K → K := fun w ↦ z ^ 3 + a * z * w ^ 2 + b * w ^ 3
  have hdiff : ∀ w₁ w₂ : K,
      g w₁ - g w₂ = (w₁ - w₂) * (a * z * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
    intro w₁ w₂; dsimp [g]; ring
  have hlip : ∀ w₁ w₂ : K, ‖w₁ - 0‖ ≤ formalWRadius a b → ‖w₂ - 0‖ ≤ formalWRadius a b →
      ‖g w₁ - g w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
    intro w₁ w₂ hw₁ hw₂
    rw [sub_zero] at hw₁ hw₂
    rw [hdiff, norm_mul, mul_comm]
    gcongr
    exact formalW_step_lip_factor a b z w₁ w₂ hz hw₁ hw₂
  have hg0 : ‖g 0‖ ≤ formalWRadius a b / 2 := by
    have h1 : ‖g 0‖ = ‖z‖ ^ 3 := by dsimp [g]; simp [norm_pow]
    rw [h1]
    have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
    have hz_le_eighth : ‖z‖ ≤ 1 / 8 := le_trans hz hrw_le
    calc ‖z‖ ^ 3 = ‖z‖ ^ 2 * ‖z‖ := by ring
      _ ≤ (1 / 8) ^ 2 * formalWRadius a b := by nlinarith
      _ ≤ formalWRadius a b / 2 := by linarith
  have hmap : ∀ w : K, ‖w - 0‖ ≤ formalWRadius a b → ‖g w - 0‖ ≤ formalWRadius a b := by
    intro w hw
    have hlip0 := hlip w 0 hw (by simp [hrw_pos.le])
    rw [sub_zero] at hw hlip0 ⊢
    calc ‖g w‖ = ‖(g w - g 0) + g 0‖ := by ring_nf
      _ ≤ ‖g w - g 0‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖w‖ + formalWRadius a b / 2 := by linarith
      _ ≤ formalWRadius a b := by linarith
  simpa [sub_zero] using
    existsUnique_fixedPoint_on_closedBall (0 : K) hrw_pos.le (by norm_num) (by norm_num)
      g hmap hlip

/-- Total formal-group `w`-coordinate function `formalW a b z` on `K`. -/
def formalW {K : Type*} [NormedField K] [CompleteSpace K] (a b z : K) : K :=
  if hz : ‖z‖ ≤ formalWRadius a b then
    Classical.choose (existsUnique_formalW a b z hz).exists
  else
    0

theorem formalW_spec {K : Type*} [NormedField K] [CompleteSpace K] (a b z : K)
    (hz : ‖z‖ ≤ formalWRadius a b) :
    ‖formalW a b z‖ ≤ formalWRadius a b ∧
      z ^ 3 + a * z * (formalW a b z) ^ 2 + b * (formalW a b z) ^ 3 = formalW a b z := by
  unfold formalW
  split_ifs
  exact Classical.choose_spec (existsUnique_formalW a b z hz).exists

theorem formalW_unique {K : Type*} [NormedField K] [CompleteSpace K] (a b z w : K)
    (hz : ‖z‖ ≤ formalWRadius a b) (hw : ‖w‖ ≤ formalWRadius a b)
    (heq : z ^ 3 + a * z * w ^ 2 + b * w ^ 3 = w) :
    w = formalW a b z := by
  obtain ⟨w₀, _, huniq⟩ := existsUnique_formalW a b z hz
  have hw_eq : w = w₀ := huniq w ⟨hw, heq⟩
  have hfw_eq : formalW a b z = w₀ := huniq (formalW a b z) (formalW_spec a b z hz)
  exact hw_eq.trans hfw_eq.symm

theorem formalW_zero {K : Type*} [NormedField K] [CompleteSpace K] (a b : K) :
    formalW a b 0 = 0 :=
  (formalW_unique a b 0 0 (by simp [(formalWRadius_pos a b).le])
    (by simp [(formalWRadius_pos a b).le]) (by ring)).symm

theorem norm_formalW_le_two_cube {K : Type*} [NormedField K] [CompleteSpace K] (a b z : K)
    (hz : ‖z‖ ≤ formalWRadius a b) :
    ‖formalW a b z‖ ≤ 2 * ‖z‖ ^ 3 := by
  obtain ⟨hw_rad, heq⟩ := formalW_spec a b z hz
  let w := formalW a b z
  have hfactor : w = z ^ 3 + w * (a * z * (w + 0) + b * (w ^ 2 + w * 0 + 0 ^ 2)) := by
    calc w = z ^ 3 + a * z * w ^ 2 + b * w ^ 3 := heq.symm
      _ = z ^ 3 + w * (a * z * (w + 0) + b * (w ^ 2 + w * 0 + 0 ^ 2)) := by ring
  have hstep := formalW_step_lip_factor a b z w 0 hz hw_rad (by simp [(formalWRadius_pos a b).le])
  have h1 : ‖w‖ ≤ ‖z‖ ^ 3 + (1 / 2) * ‖w‖ := by
    calc ‖w‖ = ‖z ^ 3 + w * (a * z * (w + 0) + b * (w ^ 2 + w * 0 + 0 ^ 2))‖ :=
          congrArg norm hfactor
      _ ≤ ‖z ^ 3‖ + ‖w * (a * z * (w + 0) + b * (w ^ 2 + w * 0 + 0 ^ 2))‖ := norm_add_le _ _
      _ = ‖z‖ ^ 3 + ‖w‖ * ‖a * z * (w + 0) + b * (w ^ 2 + w * 0 + 0 ^ 2)‖ := by
          rw [norm_pow, norm_mul]
      _ ≤ ‖z‖ ^ 3 + ‖w‖ * (1 / 2) := by gcongr
      _ = ‖z‖ ^ 3 + (1 / 2) * ‖w‖ := by ring
  linarith

theorem formalW_eq_zero_iff {K : Type*} [NormedField K] [CompleteSpace K] (a b z : K)
    (hz : ‖z‖ ≤ formalWRadius a b) :
    formalW a b z = 0 ↔ z = 0 := by
  constructor
  · intro hw0
    have heq := (formalW_spec a b z hz).2
    rw [hw0] at heq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at heq
    exact eq_zero_of_pow_eq_zero heq
  · rintro rfl
    exact formalW_zero a b

theorem norm_formalW_sub_le {K : Type*} [NormedField K] [CompleteSpace K] (a b : K)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : δ ≤ formalWRadius a b)
    {z₁ z₂ : K} (hz₁ : ‖z₁‖ ≤ δ) (hz₂ : ‖z₂‖ ≤ δ) :
    ‖formalW a b z₁ - formalW a b z₂‖ ≤ 8 * δ ^ 2 * ‖z₁ - z₂‖ := by
  have hM_nn : 0 ≤ formalScale a b := (formalScale_pos a b).le
  have hz₁_rw : ‖z₁‖ ≤ formalWRadius a b := le_trans hz₁ hδ
  have hz₂_rw : ‖z₂‖ ≤ formalWRadius a b := le_trans hz₂ hδ
  obtain ⟨hw₁_rw, heq₁⟩ := formalW_spec a b z₁ hz₁_rw
  obtain ⟨hw₂_rw, heq₂⟩ := formalW_spec a b z₂ hz₂_rw
  let w₁ := formalW a b z₁
  let w₂ := formalW a b z₂
  have hdiff : w₁ - w₂ =
      (z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2) +
        (w₁ - w₂) * (a * z₂ * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
    linear_combination heq₂ - heq₁
  have hlip := formalW_step_lip_factor a b z₂ w₁ w₂ hz₂_rw hw₁_rw hw₂_rw
  have hw₁_cube := norm_formalW_le_two_cube a b z₁ hz₁_rw
  have hδ_eighth : δ ≤ 1 / 8 := le_trans hδ (formalWRadius_le_one_eighth a b)
  have haw₁ : ‖a * w₁ ^ 2‖ ≤ δ ^ 2 := by
    have hw₁_le : ‖w₁‖ ≤ 2 * δ ^ 3 := le_trans hw₁_cube (by gcongr)
    have hsq_le : ‖w₁‖ ^ 2 ≤ (2 * δ ^ 3) ^ 2 := by gcongr
    have hMδ : formalScale a b * δ ≤ 1 / 8 := by
      calc formalScale a b * δ ≤ formalScale a b * formalWRadius a b :=
            mul_le_mul_of_nonneg_left hδ hM_nn
        _ = 1 / 8 := formalScale_mul_formalWRadius a b
    have hδ3 : δ ^ 3 ≤ (1 / 8) ^ 3 := by gcongr
    have hprod : (formalScale a b * δ) * δ ^ 3 ≤ (1 / 8) * (1 / 8) ^ 3 :=
      mul_le_mul hMδ hδ3 (by positivity) (by norm_num)
    calc ‖a * w₁ ^ 2‖ = ‖a‖ * ‖w₁‖ ^ 2 := by rw [norm_mul, norm_pow]
      _ ≤ formalScale a b * (2 * δ ^ 3) ^ 2 :=
          mul_le_mul (norm_a_le_formalScale a b) hsq_le (by positivity) hM_nn
      _ = 4 * ((formalScale a b * δ) * δ ^ 3) * δ ^ 2 := by ring
      _ ≤ 4 * ((1 / 8) * (1 / 8) ^ 3) * δ ^ 2 := by
          have h4 : 4 * ((formalScale a b * δ) * δ ^ 3) ≤ 4 * ((1 / 8) * (1 / 8) ^ 3) := by
            linarith
          exact mul_le_mul_of_nonneg_right h4 (sq_nonneg δ)
      _ ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hnum : ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2‖ ≤ 4 * δ ^ 2 := by
    calc ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2‖
        ≤ ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2‖ + ‖a * w₁ ^ 2‖ := norm_add_le _ _
      _ ≤ (‖z₁ ^ 2 + z₁ * z₂‖ + ‖z₂ ^ 2‖) + δ ^ 2 := by
          gcongr; exact norm_add_le _ _
      _ ≤ (‖z₁ ^ 2‖ + ‖z₁ * z₂‖ + ‖z₂ ^ 2‖) + δ ^ 2 := by
          gcongr; exact norm_add_le _ _
      _ = ‖z₁‖ ^ 2 + ‖z₁‖ * ‖z₂‖ + ‖z₂‖ ^ 2 + δ ^ 2 := by
          rw [norm_pow, norm_mul, norm_pow]
      _ ≤ δ ^ 2 + δ * δ + δ ^ 2 + δ ^ 2 := by
          nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      _ = 4 * δ ^ 2 := by ring
  have hmain : ‖w₁ - w₂‖ ≤ 4 * δ ^ 2 * ‖z₁ - z₂‖ + (1 / 2) * ‖w₁ - w₂‖ := by
    calc ‖w₁ - w₂‖
        = ‖(z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2) +
            (w₁ - w₂) * (a * z₂ * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2))‖ :=
          congrArg norm hdiff
      _ ≤ ‖(z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2)‖ +
            ‖(w₁ - w₂) * (a * z₂ * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2))‖ :=
          norm_add_le _ _
      _ = ‖z₁ - z₂‖ * ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2‖ +
            ‖w₁ - w₂‖ * ‖a * z₂ * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖z₁ - z₂‖ * (4 * δ ^ 2) + ‖w₁ - w₂‖ * (1 / 2) := by gcongr
      _ = 4 * δ ^ 2 * ‖z₁ - z₂‖ + (1 / 2) * ‖w₁ - w₂‖ := by ring
  linarith

/-- Any point `(x, y)` on `shortWeierstrassCurve a b` (`y^2 = x^3 + a x + b`) with `y ≠ 0` is
automatically nonsingular (`2 y ≠ 0` in characteristic `0`). -/
theorem shortWeierstrassCurve_nonsingular_of_y_ne_zero {K : Type*} [Field K] [CharZero K]
    (a b x y : K) (heq : y ^ 2 = x ^ 3 + a * x + b) (hy : y ≠ 0) :
    (shortWeierstrassCurve a b).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · simp only [shortWeierstrassCurve, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.polynomial, evalEval_add, evalEval_sub, evalEval_mul, evalEval_pow,
      evalEval_C, evalEval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination heq
  · simp only [shortWeierstrassCurve, zero_mul, add_zero]
    exact mul_ne_zero two_ne_zero hy

/-- Projective formal-group parameterization `formalPt a b z ∈ (shortWeierstrassCurve a b).toAffine.Point`
for `‖z‖ ≤ formalWRadius a b`: maps `0 ↦ 0` and nonzero `z ↦ (z / w(z), -1 / w(z))`. -/
def formalPt {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b z : K) : (shortWeierstrassCurve a b).toAffine.Point :=
  if hz_rad : ‖z‖ ≤ formalWRadius a b then
    if hz0 : z = 0 then
      0
    else
      let w := formalW a b z
      have hw_ne : w ≠ 0 := fun hw0 ↦ hz0 ((formalW_eq_zero_iff a b z hz_rad).mp hw0)
      have hcurve : (-1 / w) ^ 2 = (z / w) ^ 3 + a * (z / w) + b := by
        have hw_eq := (formalW_spec a b z hz_rad).2
        have hw3_ne : w ^ 3 ≠ 0 := pow_ne_zero 3 hw_ne
        field_simp [hw_ne, hw3_ne]
        linear_combination -hw_eq
      Point.some (z / w) (-1 / w)
        (shortWeierstrassCurve_nonsingular_of_y_ne_zero a b (z / w) (-1 / w) hcurve
          (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hw_ne))
  else
    0

theorem formalPt_zero {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K] (a b : K) :
    formalPt a b 0 = 0 := by
  have h0_rad : ‖(0 : K)‖ ≤ formalWRadius a b := by simp [(formalWRadius_pos a b).le]
  unfold formalPt
  rw [dite_eq_left_of_eq_true (eq_true h0_rad), dite_eq_left_of_eq_true (eq_true rfl)]

theorem exists_formalPt_eq_some {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b z : K) (hz_rad : ‖z‖ ≤ formalWRadius a b) (hz0 : z ≠ 0) :
    ∃ hns : (shortWeierstrassCurve a b).toAffine.Nonsingular
        (z / formalW a b z) (-1 / formalW a b z),
      formalPt a b z = Point.some (z / formalW a b z) (-1 / formalW a b z) hns := by
  unfold formalPt
  rw [dite_eq_left_of_eq_true (eq_true hz_rad), dite_eq_right_of_eq_false (eq_false hz0)]
  exact ⟨_, rfl⟩

/-- Every affine point `Point.some x y hns` on `shortWeierstrassCurve a b` with `y ≠ 0`,
`‖1 / y‖ ≤ formalWRadius a b`, and `‖x / y‖ ≤ formalWRadius a b` equals `formalPt a b (-x / y)`. -/
theorem formalPt_neg_div_of_some {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b x y : K) (hns : (shortWeierstrassCurve a b).toAffine.Nonsingular x y)
    (hy : y ≠ 0) (hw_le : ‖1 / y‖ ≤ formalWRadius a b) (hz_le : ‖x / y‖ ≤ formalWRadius a b) :
    formalPt a b (-x / y) = Point.some x y hns := by
  have hy_eq : y ^ 2 = x ^ 3 + a * x + b := by
    have heq := hns.1
    simp only [shortWeierstrassCurve, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.polynomial, evalEval_add, evalEval_sub, evalEval_mul, evalEval_pow,
      evalEval_C, evalEval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at heq
    linear_combination heq
  let z := -x / y
  let w := -1 / y
  have hz_rad : ‖z‖ ≤ formalWRadius a b := by
    have h1 : z = -(x / y) := neg_div y x
    rw [h1, norm_neg]; exact hz_le
  have hw_rad : ‖w‖ ≤ formalWRadius a b := by
    have h1 : w = -(1 / y) := neg_div y 1
    rw [h1, norm_neg]; exact hw_le
  have hw_eq : z ^ 3 + a * z * w ^ 2 + b * w ^ 3 = w := by
    dsimp [z, w]
    have hy3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy
    field_simp [hy, hy3]
    linear_combination hy_eq
  have hw_formal : w = formalW a b z := formalW_unique a b z w hz_rad hw_rad hw_eq
  have hw_ne : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, formalW_zero] at hw_formal
    exact hw_ne hw_formal
  change (if hz_r : ‖z‖ ≤ formalWRadius a b then
      if hz_0 : z = 0 then 0 else _ else 0) = Point.some x y hns
  rw [dite_eq_left_of_eq_true (eq_true hz_rad), dite_eq_right_of_eq_false (eq_false hz0), Point.some.injEq]
  change (z / formalW a b z = x) ∧ (-1 / formalW a b z = y)
  rw [← hw_formal]
  dsimp [z, w]
  constructor <;> field_simp [hy]

/-- Formal-group chord/tangent slope `λ(z₁, z₂)` on `shortWeierstrassCurve a b`. -/
def formalLam {K : Type*} [NormedField K] [CompleteSpace K] (a b z₁ z₂ : K) : K :=
  let w₁ := formalW a b z₁
  let w₂ := formalW a b z₂
  (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2) /
    (1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2))

/-- Formal-group intercept `ν(z₁, z₂) = w(z₁) - λ(z₁, z₂) z₁`. -/
def formalNu {K : Type*} [NormedField K] [CompleteSpace K] (a b z₁ z₂ : K) : K :=
  formalW a b z₁ - formalLam a b z₁ z₂ * z₁

/-- Nonlinear remainder `E(z₁, z₂) = F(z₁, z₂) - (z₁ + z₂)` of the formal-group addition law. -/
def formalAddErr {K : Type*} [NormedField K] [CompleteSpace K] (a b z₁ z₂ : K) : K :=
  let lam := formalLam a b z₁ z₂
  let nu := formalNu a b z₁ z₂
  (2 * a * lam * nu + 3 * b * lam ^ 2 * nu) / (1 + a * lam ^ 2 + b * lam ^ 3)

/-- Exact formal-group addition law `F(z₁, z₂) = z₁ + z₂ + E(z₁, z₂)` near `0`. -/
def formalAdd {K : Type*} [NormedField K] [CompleteSpace K] (a b z₁ z₂ : K) : K :=
  z₁ + z₂ + formalAddErr a b z₁ z₂

/-- Safe formal-group addition radius `formalAddRadius a b = 1 / (128 * formalScale a b)`. -/
def formalAddRadius {K : Type*} [NormedField K] (a b : K) : ℝ :=
  1 / (128 * formalScale a b)

theorem formalAddRadius_pos {K : Type*} [NormedField K] (a b : K) :
    0 < formalAddRadius a b := by
  unfold formalAddRadius
  have hM := formalScale_pos a b
  positivity

theorem formalScale_mul_formalAddRadius {K : Type*} [NormedField K] (a b : K) :
    formalScale a b * formalAddRadius a b = 1 / 128 := by
  unfold formalAddRadius
  have hM : formalScale a b ≠ 0 := (formalScale_pos a b).ne'
  field_simp [hM]

theorem formalAddRadius_le_formalWRadius {K : Type*} [NormedField K] (a b : K) :
    formalAddRadius a b ≤ formalWRadius a b := by
  have hM_pos := formalScale_pos a b
  have h1 : formalWRadius a b = 16 * formalAddRadius a b := by
    unfold formalWRadius formalAddRadius
    have hM_ne : formalScale a b ≠ 0 := hM_pos.ne'
    field_simp [hM_ne]; ring
  linarith [formalAddRadius_pos a b]

theorem formalAddRadius_le_inv_128 {K : Type*} [NormedField K] (a b : K) :
    formalAddRadius a b ≤ 1 / 128 := by
  have h1 : 1 * formalAddRadius a b ≤ formalScale a b * formalAddRadius a b :=
    mul_le_mul_of_nonneg_right (one_le_formalScale a b) (formalAddRadius_pos a b).le
  linarith [formalScale_mul_formalAddRadius a b]

/-- Uniform denominator, magnitude, and curve-closure bounds for `formalLam`, `formalNu`, and
`formalAdd` when `‖z₁‖, ‖z₂‖ ≤ δ ≤ formalAddRadius a b`. -/
theorem formalAdd_bounds {K : Type*} [NormedField K] [CompleteSpace K] (a b : K)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : δ ≤ formalAddRadius a b)
    {z₁ z₂ : K} (hz₁ : ‖z₁‖ ≤ δ) (hz₂ : ‖z₂‖ ≤ δ) :
    let w₁ := formalW a b z₁
    let w₂ := formalW a b z₂
    let den_lam := 1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)
    let lam := formalLam a b z₁ z₂
    let nu := formalNu a b z₁ z₂
    let D := 1 + a * lam ^ 2 + b * lam ^ 3
    (1 / 2 : ℝ) ≤ ‖den_lam‖ ∧
    den_lam ≠ 0 ∧
    ‖lam‖ ≤ 8 * δ ^ 2 ∧
    ‖nu‖ ≤ 10 * δ ^ 3 ∧
    (1 / 2 : ℝ) ≤ ‖D‖ ∧
    D ≠ 0 ∧
    b * nu ^ 2 - 1 ≠ 0 ∧
    ‖formalAddErr a b z₁ z₂‖ ≤ δ ^ 2 ∧
    ‖formalAdd a b z₁ z₂‖ ≤ 3 * δ ∧
    ‖formalAdd a b z₁ z₂‖ ≤ formalWRadius a b ∧
    ‖lam * formalAdd a b z₁ z₂ - nu‖ ≤ formalWRadius a b := by
  intro w₁ w₂ den_lam lam nu D
  have hM_pos := formalScale_pos a b
  have hM_nn := hM_pos.le
  have hδ_rw : δ ≤ formalWRadius a b := le_trans hδ (formalAddRadius_le_formalWRadius a b)
  have hδ_128 : δ ≤ 1 / 128 := le_trans hδ (formalAddRadius_le_inv_128 a b)
  have hMδ : formalScale a b * δ ≤ 1 / 128 := by
    calc formalScale a b * δ ≤ formalScale a b * formalAddRadius a b :=
          mul_le_mul_of_nonneg_left hδ hM_nn
      _ = 1 / 128 := formalScale_mul_formalAddRadius a b
  have hz₁_rw : ‖z₁‖ ≤ formalWRadius a b := le_trans hz₁ hδ_rw
  have hz₂_rw : ‖z₂‖ ≤ formalWRadius a b := le_trans hz₂ hδ_rw
  have hw₁_rw := (formalW_spec a b z₁ hz₁_rw).1
  have hw₂_rw := (formalW_spec a b z₂ hz₂_rw).1
  have hw₁_cube : ‖w₁‖ ≤ 2 * δ ^ 3 :=
    le_trans (norm_formalW_le_two_cube a b z₁ hz₁_rw) (by gcongr)
  have hw₂_cube : ‖w₂‖ ≤ 2 * δ ^ 3 :=
    le_trans (norm_formalW_le_two_cube a b z₂ hz₂_rw) (by gcongr)
  have hden_sub : ‖1 - den_lam‖ ≤ 1 / 2 := by
    have hEq : 1 - den_lam = a * z₂ * (w₂ + w₁) + b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) := by
      dsimp [den_lam]; ring
    rw [hEq]
    exact formalW_step_lip_factor a b z₂ w₂ w₁ hz₂_rw hw₂_rw hw₁_rw
  have hden_ge : (1 / 2 : ℝ) ≤ ‖den_lam‖ := by
    have htri : ‖(1 : K)‖ ≤ ‖1 - den_lam‖ + ‖den_lam‖ := by
      simpa using norm_add_le (1 - den_lam) den_lam
    rw [norm_one] at htri
    linarith
  have hden_ne : den_lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hden_ge; linarith
  have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
  have hδ3 : δ ^ 3 ≤ (1 / 128) ^ 3 := by gcongr
  have hδ4 : δ ^ 4 ≤ (1 / 128) ^ 4 := by gcongr
  have hδ5 : δ ^ 5 ≤ (1 / 128) ^ 5 := by gcongr
  have haw₁ : ‖a * w₁ ^ 2‖ ≤ δ ^ 2 := by
    have hw₁_sq : ‖w₁‖ ^ 2 ≤ (2 * δ ^ 3) ^ 2 := by gcongr
    have hprod : (formalScale a b * δ) * δ ^ 3 ≤ (1 / 128) * (1 / 128) ^ 3 :=
      mul_le_mul hMδ hδ3 (by positivity) (by norm_num)
    calc ‖a * w₁ ^ 2‖ = ‖a‖ * ‖w₁‖ ^ 2 := by rw [norm_mul, norm_pow]
      _ ≤ formalScale a b * (2 * δ ^ 3) ^ 2 :=
          mul_le_mul (norm_a_le_formalScale a b) hw₁_sq (by positivity) hM_nn
      _ = 4 * ((formalScale a b * δ) * δ ^ 3) * δ ^ 2 := by ring
      _ ≤ 4 * ((1 / 128) * (1 / 128) ^ 3) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hnum_lam : ‖z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2‖ ≤ 4 * δ ^ 2 := by
    calc ‖z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2‖
        ≤ ‖z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2‖ + ‖a * w₁ ^ 2‖ := norm_add_le _ _
      _ ≤ (‖z₂ ^ 2 + z₁ * z₂‖ + ‖z₁ ^ 2‖) + δ ^ 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (‖z₂ ^ 2‖ + ‖z₁ * z₂‖ + ‖z₁ ^ 2‖) + δ ^ 2 := by gcongr; exact norm_add_le _ _
      _ = ‖z₂‖ ^ 2 + ‖z₁‖ * ‖z₂‖ + ‖z₁‖ ^ 2 + δ ^ 2 := by
          rw [norm_pow, norm_mul, norm_pow]
      _ ≤ δ ^ 2 + δ * δ + δ ^ 2 + δ ^ 2 := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      _ = 4 * δ ^ 2 := by ring
  have hlam_le : ‖lam‖ ≤ 8 * δ ^ 2 := by
    change ‖(z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2) / den_lam‖ ≤ 8 * δ ^ 2
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden_ge)]
    have h1 : 8 * δ ^ 2 * (1 / 2 : ℝ) ≤ 8 * δ ^ 2 * ‖den_lam‖ :=
      mul_le_mul_of_nonneg_left hden_ge (by positivity)
    linarith
  have hnu_le : ‖nu‖ ≤ 10 * δ ^ 3 := by
    calc ‖nu‖ = ‖w₁ - lam * z₁‖ := rfl
      _ ≤ ‖w₁‖ + ‖lam * z₁‖ := norm_sub_le _ _
      _ = ‖w₁‖ + ‖lam‖ * ‖z₁‖ := by rw [norm_mul]
      _ ≤ 2 * δ ^ 3 + (8 * δ ^ 2) * δ := by gcongr
      _ = 10 * δ ^ 3 := by ring
  have hD_sub : ‖D - 1‖ ≤ 1 / 2 := by
    have hEq : D - 1 = a * lam ^ 2 + b * lam ^ 3 := by dsimp [D]; ring
    rw [hEq]
    have hlam2 : ‖lam‖ ^ 2 ≤ (8 * δ ^ 2) ^ 2 := by gcongr
    have hlam3 : ‖lam‖ ^ 3 ≤ (8 * δ ^ 2) ^ 3 := by gcongr
    have hprod3 : (formalScale a b * δ) * δ ^ 3 ≤ (1 / 128) * (1 / 128) ^ 3 :=
      mul_le_mul hMδ hδ3 (by positivity) (by norm_num)
    have hprod5 : (formalScale a b * δ) * δ ^ 5 ≤ (1 / 128) * (1 / 128) ^ 5 :=
      mul_le_mul hMδ hδ5 (by positivity) (by norm_num)
    have h1 : ‖a * lam ^ 2‖ ≤ 1 / 4 := by
      calc ‖a * lam ^ 2‖ = ‖a‖ * ‖lam‖ ^ 2 := by rw [norm_mul, norm_pow]
        _ ≤ formalScale a b * (8 * δ ^ 2) ^ 2 :=
            mul_le_mul (norm_a_le_formalScale a b) hlam2 (by positivity) hM_nn
        _ = 64 * ((formalScale a b * δ) * δ ^ 3) := by ring
        _ ≤ 1 / 4 := by linarith
    have h2 : ‖b * lam ^ 3‖ ≤ 1 / 4 := by
      calc ‖b * lam ^ 3‖ = ‖b‖ * ‖lam‖ ^ 3 := by rw [norm_mul, norm_pow]
        _ ≤ formalScale a b * (8 * δ ^ 2) ^ 3 :=
            mul_le_mul (norm_b_le_formalScale a b) hlam3 (by positivity) hM_nn
        _ = 512 * ((formalScale a b * δ) * δ ^ 5) := by ring
        _ ≤ 1 / 4 := by linarith
    calc ‖a * lam ^ 2 + b * lam ^ 3‖ ≤ ‖a * lam ^ 2‖ + ‖b * lam ^ 3‖ := norm_add_le _ _
      _ ≤ 1 / 2 := by linarith
  have hD_ge : (1 / 2 : ℝ) ≤ ‖D‖ := by
    have htri : ‖(1 : K)‖ ≤ ‖D - 1‖ + ‖D‖ := by
      have h1 : (1 : K) = -(D - 1) + D := by ring
      calc ‖(1 : K)‖ = ‖-(D - 1) + D‖ := congrArg norm h1
        _ ≤ ‖-(D - 1)‖ + ‖D‖ := norm_add_le _ _
        _ = ‖D - 1‖ + ‖D‖ := by rw [norm_neg]
    rw [norm_one] at htri
    linarith
  have hD_ne : D ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hD_ge; linarith
  have hbnu_ne : b * nu ^ 2 - 1 ≠ 0 := by
    intro h0
    have hbeq : b * nu ^ 2 = 1 := sub_eq_zero.mp h0
    have hnu2 : ‖nu‖ ^ 2 ≤ (10 * δ ^ 3) ^ 2 := by gcongr
    have hprod5 : (formalScale a b * δ) * δ ^ 5 ≤ (1 / 128) * (1 / 128) ^ 5 :=
      mul_le_mul hMδ hδ5 (by positivity) (by norm_num)
    have hbnorm : ‖b * nu ^ 2‖ < 1 := by
      calc ‖b * nu ^ 2‖ = ‖b‖ * ‖nu‖ ^ 2 := by rw [norm_mul, norm_pow]
        _ ≤ formalScale a b * (10 * δ ^ 3) ^ 2 :=
            mul_le_mul (norm_b_le_formalScale a b) hnu2 (by positivity) hM_nn
        _ = 100 * ((formalScale a b * δ) * δ ^ 5) := by ring
        _ < 1 := by linarith
    rw [hbeq, norm_one] at hbnorm
    linarith
  have hC2_le : ‖2 * a * lam * nu + 3 * b * lam ^ 2 * nu‖ ≤ (1 / 2) * δ ^ 2 := by
    have h2norm : ‖(2 : K)‖ ≤ 2 := by
      simpa [one_add_one_eq_two] using norm_add_le (1 : K) 1
    have h3norm : ‖(3 : K)‖ ≤ 3 := by
      have h3eq : (3 : K) = (2 : K) + 1 := by norm_num
      calc ‖(3 : K)‖ = ‖(2 : K) + 1‖ := congrArg norm h3eq
        _ ≤ ‖(2 : K)‖ + ‖(1 : K)‖ := norm_add_le _ _
        _ ≤ 3 := by rw [norm_one]; linarith
    have h1 : ‖2 * a * lam * nu‖ ≤ (1 / 4) * δ ^ 2 := by
      have hm1 : ‖(2 : K)‖ * ‖a‖ ≤ 2 * formalScale a b :=
        mul_le_mul h2norm (norm_a_le_formalScale a b) (norm_nonneg a) (by norm_num)
      have hm2 : ‖lam‖ * ‖nu‖ ≤ (8 * δ ^ 2) * (10 * δ ^ 3) :=
        mul_le_mul hlam_le hnu_le (norm_nonneg nu) (by positivity)
      have hprod2 : (formalScale a b * δ) * δ ^ 2 ≤ (1 / 128) * (1 / 128) ^ 2 :=
        mul_le_mul hMδ hδ2 (by positivity) (by norm_num)
      calc ‖2 * a * lam * nu‖ = (‖(2 : K)‖ * ‖a‖) * (‖lam‖ * ‖nu‖) := by
            rw [norm_mul, norm_mul, norm_mul]; ring
        _ ≤ (2 * formalScale a b) * ((8 * δ ^ 2) * (10 * δ ^ 3)) :=
            mul_le_mul hm1 hm2 (by positivity) (by positivity)
        _ = 160 * ((formalScale a b * δ) * δ ^ 2) * δ ^ 2 := by ring
        _ ≤ 160 * ((1 / 128) * (1 / 128) ^ 2) * δ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
        _ ≤ (1 / 4) * δ ^ 2 := by nlinarith [sq_nonneg δ]
    have h2 : ‖3 * b * lam ^ 2 * nu‖ ≤ (1 / 4) * δ ^ 2 := by
      have hm1 : ‖(3 : K)‖ * ‖b‖ ≤ 3 * formalScale a b :=
        mul_le_mul h3norm (norm_b_le_formalScale a b) (norm_nonneg b) (by norm_num)
      have hlam2 : ‖lam‖ ^ 2 ≤ (8 * δ ^ 2) ^ 2 := by gcongr
      have hm2 : ‖lam‖ ^ 2 * ‖nu‖ ≤ (8 * δ ^ 2) ^ 2 * (10 * δ ^ 3) :=
        mul_le_mul hlam2 hnu_le (norm_nonneg nu) (by positivity)
      have hprod4 : (formalScale a b * δ) * δ ^ 4 ≤ (1 / 128) * (1 / 128) ^ 4 :=
        mul_le_mul hMδ hδ4 (by positivity) (by norm_num)
      calc ‖3 * b * lam ^ 2 * nu‖ = (‖(3 : K)‖ * ‖b‖) * (‖lam‖ ^ 2 * ‖nu‖) := by
            rw [norm_mul, norm_mul, norm_mul, norm_pow]; ring
        _ ≤ (3 * formalScale a b) * ((8 * δ ^ 2) ^ 2 * (10 * δ ^ 3)) :=
            mul_le_mul hm1 hm2 (by positivity) (by positivity)
        _ = 1920 * ((formalScale a b * δ) * δ ^ 4) * δ ^ 2 := by ring
        _ ≤ 1920 * ((1 / 128) * (1 / 128) ^ 4) * δ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
        _ ≤ (1 / 4) * δ ^ 2 := by nlinarith [sq_nonneg δ]
    calc ‖2 * a * lam * nu + 3 * b * lam ^ 2 * nu‖
        ≤ ‖2 * a * lam * nu‖ + ‖3 * b * lam ^ 2 * nu‖ := norm_add_le _ _
      _ ≤ (1 / 2) * δ ^ 2 := by linarith
  have herr_le : ‖formalAddErr a b z₁ z₂‖ ≤ δ ^ 2 := by
    change ‖(2 * a * lam * nu + 3 * b * lam ^ 2 * nu) / D‖ ≤ δ ^ 2
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hD_ge)]
    have h1 : δ ^ 2 * (1 / 2 : ℝ) ≤ δ ^ 2 * ‖D‖ :=
      mul_le_mul_of_nonneg_left hD_ge (sq_nonneg δ)
    linarith
  have hadd_le : ‖formalAdd a b z₁ z₂‖ ≤ 3 * δ := by
    calc ‖formalAdd a b z₁ z₂‖ = ‖z₁ + z₂ + formalAddErr a b z₁ z₂‖ := rfl
      _ ≤ ‖z₁ + z₂‖ + ‖formalAddErr a b z₁ z₂‖ := norm_add_le _ _
      _ ≤ (‖z₁‖ + ‖z₂‖) + δ ^ 2 := by gcongr; exact norm_add_le _ _
      _ ≤ δ + δ + (1 / 128) * δ := by nlinarith
      _ ≤ 3 * δ := by linarith
  have hrw_eq_16 : formalWRadius a b = 16 * formalAddRadius a b := by
    unfold formalWRadius formalAddRadius
    have hM_ne : formalScale a b ≠ 0 := hM_pos.ne'
    field_simp [hM_ne]; ring
  have h3δ_le_rw : 3 * δ ≤ formalWRadius a b := by
    rw [hrw_eq_16]
    linarith [formalAddRadius_pos a b]
  have hadd_rw : ‖formalAdd a b z₁ z₂‖ ≤ formalWRadius a b := le_trans hadd_le h3δ_le_rw
  have hw3_rw : ‖lam * formalAdd a b z₁ z₂ - nu‖ ≤ formalWRadius a b := by
    calc ‖lam * formalAdd a b z₁ z₂ - nu‖
        ≤ ‖lam * formalAdd a b z₁ z₂‖ + ‖nu‖ := norm_sub_le _ _
      _ = ‖lam‖ * ‖formalAdd a b z₁ z₂‖ + ‖nu‖ := by rw [norm_mul]
      _ ≤ (8 * δ ^ 2) * (3 * δ) + 10 * δ ^ 3 := by gcongr
      _ = (34 * δ ^ 2) * δ := by ring
      _ ≤ (34 * (1 / 128) ^ 2) * formalAddRadius a b :=
          mul_le_mul (by linarith) hδ hδ_nn (by norm_num)
      _ ≤ formalWRadius a b := by
          rw [hrw_eq_16]
          linarith [formalAddRadius_pos a b]
  exact ⟨hden_ge, hden_ne, hlam_le, hnu_le, hD_ge, hD_ne, hbnu_ne, herr_le, hadd_le, hadd_rw,
    hw3_rw⟩

/-- **Exact Group-Homomorphism Property of `formalPt` Near `0`**:
For all `z₁, z₂ ∈ K` with `‖z₁‖, ‖z₂‖ ≤ formalAddRadius a b`,
`formalPt a b z₁ + formalPt a b z₂ = formalPt a b (formalAdd a b z₁ z₂)`. -/
theorem formalPt_add {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b z₁ z₂ : K) (hz₁ : ‖z₁‖ ≤ formalAddRadius a b) (hz₂ : ‖z₂‖ ≤ formalAddRadius a b) :
    formalPt a b z₁ + formalPt a b z₂ = formalPt a b (formalAdd a b z₁ z₂) := by
  have hrad_nn := (formalAddRadius_pos a b).le
  obtain ⟨_, hden_ne, _, _, _, hD_ne, _, _, _, hadd_rw, hw3_rw⟩ :=
    formalAdd_bounds a b hrad_nn le_rfl hz₁ hz₂
  have hz₁_rw : ‖z₁‖ ≤ formalWRadius a b :=
    le_trans hz₁ (formalAddRadius_le_formalWRadius a b)
  have hz₂_rw : ‖z₂‖ ≤ formalWRadius a b :=
    le_trans hz₂ (formalAddRadius_le_formalWRadius a b)
  let w₁ := formalW a b z₁
  let w₂ := formalW a b z₂
  have heq₁ := (formalW_spec a b z₁ hz₁_rw).2
  have heq₂ := (formalW_spec a b z₂ hz₂_rw).2
  let den_lam := 1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)
  let lam := formalLam a b z₁ z₂
  let nu := formalNu a b z₁ z₂
  let D := 1 + a * lam ^ 2 + b * lam ^ 3
  let C₂ := 2 * a * lam * nu + 3 * b * lam ^ 2 * nu
  let C₁ := a * nu ^ 2 + 3 * b * lam * nu ^ 2 - lam
  let C₀ := b * nu ^ 3 - nu
  have hlam_mul : lam * den_lam = z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2 :=
    div_mul_cancel₀ _ hden_ne
  have hw₁_line : lam * z₁ + nu = w₁ := by dsimp [nu, formalNu]; ring
  have hw₂_sub_den : (w₂ - w₁) * den_lam =
      (z₂ - z₁) * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2) := by
    dsimp [den_lam, w₁, w₂]
    linear_combination heq₁ - heq₂
  have hw₂_sub : w₂ - w₁ = lam * (z₂ - z₁) := by
    apply mul_right_cancel₀ hden_ne
    rw [hw₂_sub_den]
    calc (z₂ - z₁) * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2)
        = (z₂ - z₁) * (lam * den_lam) := by rw [hlam_mul]
      _ = lam * (z₂ - z₁) * den_lam := by ring
  have hw₂_line : lam * z₂ + nu = w₂ := by
    dsimp [nu, formalNu]
    linear_combination -hw₂_sub
  -- Case 1: z₁ = 0
  by_cases hz₁0 : z₁ = 0
  · subst hz₁0
    have hw₁0 : w₁ = 0 := formalW_zero a b
    have hnu0 : nu = 0 := by dsimp [nu, formalNu, w₁] at hw₁0 ⊢; rw [hw₁0, mul_zero, sub_self]
    have herr0 : formalAddErr a b 0 z₂ = 0 := by
      change (2 * a * lam * nu + 3 * b * lam ^ 2 * nu) / D = 0
      rw [hnu0]; simp
    have hF : formalAdd a b 0 z₂ = z₂ := by
      unfold formalAdd; rw [herr0, zero_add, add_zero]
    rw [formalPt_zero, zero_add, hF]
  -- Case 2: z₂ = 0
  by_cases hz₂0 : z₂ = 0
  · subst hz₂0
    have hw₂0 : w₂ = 0 := formalW_zero a b
    have hnu0 : nu = 0 := by
      have h1 := hw₂_line
      rw [mul_zero, zero_add] at h1
      exact h1.trans hw₂0
    have herr0 : formalAddErr a b z₁ 0 = 0 := by
      change (2 * a * lam * nu + 3 * b * lam ^ 2 * nu) / D = 0
      rw [hnu0]; simp
    have hF : formalAdd a b z₁ 0 = z₁ := by
      unfold formalAdd; rw [herr0, add_zero, add_zero]
    rw [formalPt_zero, add_zero, hF]
  -- Both z₁ ≠ 0 and z₂ ≠ 0 (so w₁ ≠ 0 and w₂ ≠ 0)
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ hz₁0 ((formalW_eq_zero_iff a b z₁ hz₁_rw).mp h0)
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ hz₂0 ((formalW_eq_zero_iff a b z₂ hz₂_rw).mp h0)
  let F := formalAdd a b z₁ z₂
  let z_int := -F
  let w_int := lam * z_int + nu
  have hE₁ : D * z₁ ^ 3 + C₂ * z₁ ^ 2 + C₁ * z₁ + C₀ = 0 := by
    have h1 : D * z₁ ^ 3 + C₂ * z₁ ^ 2 + C₁ * z₁ + C₀ =
        z₁ ^ 3 + a * z₁ * (lam * z₁ + nu) ^ 2 + b * (lam * z₁ + nu) ^ 3 - (lam * z₁ + nu) := by
      dsimp [D, C₂, C₁, C₀]; ring
    rw [h1, hw₁_line, heq₁, sub_self]
  have hP₂ : D * z₂ ^ 3 + C₂ * z₂ ^ 2 + C₁ * z₂ + C₀ = 0 := by
    have h1 : D * z₂ ^ 3 + C₂ * z₂ ^ 2 + C₁ * z₂ + C₀ =
        z₂ ^ 3 + a * z₂ * (lam * z₂ + nu) ^ 2 + b * (lam * z₂ + nu) ^ 3 - (lam * z₂ + nu) := by
      dsimp [D, C₂, C₁, C₀]; ring
    rw [h1, hw₂_line, heq₂, sub_self]
  have hE₂ : D * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) + C₂ * (z₂ + z₁) + C₁ = 0 := by
    by_cases hz12 : z₂ = z₁
    · have hw12 : w₂ = w₁ := by dsimp [w₂, w₁]; rw [hz12]
      have hden1 : den_lam = 1 - 2 * a * z₁ * w₁ - 3 * b * w₁ ^ 2 := by
        dsimp [den_lam]; rw [hz12, hw12]; ring
      have hlam1 : lam * (1 - 2 * a * z₁ * w₁ - 3 * b * w₁ ^ 2) = 3 * z₁ ^ 2 + a * w₁ ^ 2 := by
        rw [← hden1, hlam_mul, hz12]; ring
      have hrew : D * (z₁ ^ 2 + z₁ * z₁ + z₁ ^ 2) + C₂ * (z₁ + z₁) + C₁ =
          3 * z₁ ^ 2 + a * (lam * z₁ + nu) ^ 2 -
            lam * (1 - 2 * a * z₁ * (lam * z₁ + nu) - 3 * b * (lam * z₁ + nu) ^ 2) := by
        dsimp [D, C₂, C₁]; ring
      rw [hz12, hrew, hw₁_line, hlam1, sub_self]
    · have hsub : (z₂ - z₁) * (D * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) + C₂ * (z₂ + z₁) + C₁) = 0 := by
        linear_combination hP₂ - hE₁
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hz12)
  have hE₃ : D * (z₁ + z₂ + z_int) + C₂ = 0 := by
    have hF_def : F = z₁ + z₂ + C₂ / D := rfl
    have hCD : (C₂ / D) * D = C₂ := div_mul_cancel₀ C₂ hD_ne
    dsimp [z_int]
    rw [hF_def]
    linear_combination -hCD
  have hV₂ : D * (z₁ + z₂ + z_int) + C₂ = 0 := hE₃
  have hV₁ : D * (z₁ * z₂ + z₁ * z_int + z₂ * z_int) - C₁ = 0 := by
    linear_combination (z₁ + z₂) * hE₃ - hE₂
  have hV₀ : D * z₁ * z₂ * z_int + C₀ = 0 := by
    linear_combination z₁ * z₂ * hE₃ - z₁ * hE₂ + hE₁
  have hP_int : z_int ^ 3 + a * z_int * w_int ^ 2 + b * w_int ^ 3 - w_int = 0 := by
    have h1 : z_int ^ 3 + a * z_int * w_int ^ 2 + b * w_int ^ 3 - w_int =
        D * z_int ^ 3 + C₂ * z_int ^ 2 + C₁ * z_int + C₀ := by
      dsimp [w_int, D, C₂, C₁, C₀]; ring
    rw [h1]
    linear_combination z_int ^ 2 * hV₂ - z_int * hV₁ + hV₀
  let w₃ := lam * F - nu
  have hw₃_neg : w₃ = -w_int := by dsimp [w₃, w_int, z_int]; ring
  have hw₃_curve : F ^ 3 + a * F * w₃ ^ 2 + b * w₃ ^ 3 = w₃ := by
    have h1 : F = -z_int := by dsimp [z_int]; ring
    rw [h1, hw₃_neg]
    linear_combination -hP_int
  have hw₃_formal : w₃ = formalW a b F := formalW_unique a b F w₃ hadd_rw hw3_rw hw₃_curve
  let x₁ := z₁ / w₁
  let y₁ := -1 / w₁
  let x₂ := z₂ / w₂
  let y₂ := -1 / w₂
  have hpt₁ : ∃ hns₁, formalPt a b z₁ = Point.some x₁ y₁ hns₁ :=
    exists_formalPt_eq_some a b z₁ hz₁_rw hz₁0
  have hpt₂ : ∃ hns₂, formalPt a b z₂ = Point.some x₂ y₂ hns₂ :=
    exists_formalPt_eq_some a b z₂ hz₂_rw hz₂0
  obtain ⟨hns₁, hpt₁_eq⟩ := hpt₁
  obtain ⟨hns₂, hpt₂_eq⟩ := hpt₂
  rw [hpt₁_eq, hpt₂_eq]
  -- Subcase A: nu = 0 (opposite points)
  by_cases hnu0 : nu = 0
  · have hC₀0 : C₀ = 0 := by dsimp [C₀]; rw [hnu0]; ring
    have hprod0 : D * z₁ * z₂ * z_int = 0 := by linear_combination hV₀ - hC₀0
    have hz_int0 : z_int = 0 := by
      rcases mul_eq_zero.mp hprod0 with h12 | hz3
      · rcases mul_eq_zero.mp h12 with h1 | hz2
        · rcases mul_eq_zero.mp h1 with hD0 | hz1
          · exact False.elim (hD_ne hD0)
          · exact False.elim (hz₁0 hz1)
        · exact False.elim (hz₂0 hz2)
      · exact hz3
    have hF0 : F = 0 := by dsimp [z_int] at hz_int0; exact neg_eq_zero.mp hz_int0
    have hw₁_lam : w₁ = lam * z₁ := by linear_combination -hw₁_line + hnu0
    have hw₂_lam : w₂ = lam * z₂ := by linear_combination -hw₂_line + hnu0
    have hlam_ne : lam ≠ 0 := fun h0 ↦ hw₁_ne (by rw [hw₁_lam, h0, zero_mul])
    have hx_eq : x₁ = x₂ := by
      dsimp [x₁, x₂]
      rw [hw₁_lam, hw₂_lam]
      field_simp [hlam_ne, hz₁0, hz₂0]
    have hz_sum0 : z₁ + z₂ = 0 := by
      have hC₂0 : C₂ = 0 := by dsimp [C₂]; rw [hnu0]; ring
      have h1 : D * (z₁ + z₂) = 0 := by
        rw [hz_int0, add_zero] at hV₂
        linear_combination hV₂ - hC₂0
      exact (mul_eq_zero.mp h1).resolve_left hD_ne
    have hy_neg : y₁ = (shortWeierstrassCurve a b).toAffine.negY x₂ y₂ := by
      have hz2_eq : z₂ = -z₁ := eq_neg_of_add_eq_zero_right hz_sum0
      have hw2_eq : w₂ = -w₁ := by rw [hw₂_lam, hz2_eq, hw₁_lam]; ring
      unfold WeierstrassCurve.Affine.negY
      simp only [shortWeierstrassCurve, zero_mul]
      dsimp [y₁, y₂]
      rw [hw2_eq]
      field_simp [hw₁_ne]
      ring
    change Point.some x₁ y₁ hns₁ + Point.some x₂ y₂ hns₂ = formalPt a b F
    rw [Point.add_of_Y_eq hx_eq hy_neg, hF0, formalPt_zero]
  -- Subcase B: nu ≠ 0
  have hprod_w : D * w₁ * w₂ * w_int = nu ^ 3 := by
    have h1 : D * (lam * z₁ + nu) * (lam * z₂ + nu) * (lam * z_int + nu) - nu ^ 3 =
        lam ^ 3 * (D * z₁ * z₂ * z_int + C₀) +
          lam ^ 2 * nu * (D * (z₁ * z₂ + z₁ * z_int + z₂ * z_int) - C₁) +
          lam * nu ^ 2 * (D * (z₁ + z₂ + z_int) + C₂) := by
      dsimp [D, C₂, C₁, C₀]; ring
    have h2 : D * w₁ * w₂ * w_int - nu ^ 3 = 0 := by
      rw [← hw₁_line, ← hw₂_line]
      dsimp [w_int]
      rw [h1, hV₀, hV₁, hV₂]
      ring
    exact sub_eq_zero.mp h2
  have hw_int_ne : w_int ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod_w
    exact pow_ne_zero 3 hnu0 hprod_w.symm
  have hw₃_ne : w₃ ≠ 0 := by
    rw [hw₃_neg]; exact neg_ne_zero.mpr hw_int_ne
  have hF_ne : F ≠ 0 := by
    intro hF0
    have hwF0 : formalW a b F = 0 := by rw [hF0, formalW_zero]
    exact hw₃_ne (hw₃_formal.trans hwF0)
  let x₃ := F / w₃
  let y₃ := -1 / w₃
  have hpt₃ : ∃ hns₃, formalPt a b F = Point.some x₃ y₃ hns₃ := by
    obtain ⟨hnsF, hF_pt⟩ := exists_formalPt_eq_some a b F hadd_rw hF_ne
    have hx3_eq : F / formalW a b F = x₃ := by dsimp [x₃]; rw [← hw₃_formal]
    have hy3_eq : -1 / formalW a b F = y₃ := by dsimp [y₃]; rw [← hw₃_formal]
    have hns₃ : (shortWeierstrassCurve a b).toAffine.Nonsingular x₃ y₃ := by
      rwa [← hx3_eq, ← hy3_eq]
    refine ⟨hns₃, hF_pt.trans ?_⟩
    rw [Point.some.injEq]
    exact ⟨hx3_eq, hy3_eq⟩
  obtain ⟨hns₃, hpt₃_eq⟩ := hpt₃
  change Point.some x₁ y₁ hns₁ + Point.some x₂ y₂ hns₂ = formalPt a b F
  rw [hpt₃_eq]
  let m_sl := lam / nu
  let c_sl := -1 / nu
  have hy₁_line : y₁ = m_sl * x₁ + c_sl := by
    dsimp [y₁, x₁, m_sl, c_sl]
    have h1 := hw₁_line
    field_simp [hw₁_ne, hnu0]
    linear_combination -h1
  have hy₂_line : y₂ = m_sl * x₂ + c_sl := by
    dsimp [y₂, x₂, m_sl, c_sl]
    have h2 := hw₂_line
    field_simp [hw₂_ne, hnu0]
    linear_combination -h2
  have hx₃_eq_int : x₃ = z_int / w_int := by
    dsimp [x₃, z_int]
    rw [hw₃_neg]
    field_simp [hw_int_ne]
  have hy₃_line : y₃ = -(m_sl * x₃ + c_sl) := by
    rw [hx₃_eq_int]
    dsimp [y₃, m_sl, c_sl]
    rw [hw₃_neg]
    have h3 : lam * z_int + nu = w_int := rfl
    field_simp [hw_int_ne, hnu0]
    linear_combination -h3
  have hsum_zw : D * (z₁ * w₂ * w_int + w₁ * z₂ * w_int + w₁ * w₂ * z_int) = lam ^ 2 * nu := by
    have h1 :
        D * (z₁ * (lam * z₂ + nu) * (lam * z_int + nu) +
          (lam * z₁ + nu) * z₂ * (lam * z_int + nu) +
          (lam * z₁ + nu) * (lam * z₂ + nu) * z_int) - lam ^ 2 * nu =
        3 * lam ^ 2 * (D * z₁ * z₂ * z_int + C₀) +
          2 * lam * nu * (D * (z₁ * z₂ + z₁ * z_int + z₂ * z_int) - C₁) +
          nu ^ 2 * (D * (z₁ + z₂ + z_int) + C₂) := by
      dsimp [D, C₂, C₁, C₀]; ring
    have h2 : D * (z₁ * w₂ * w_int + w₁ * z₂ * w_int + w₁ * w₂ * z_int) - lam ^ 2 * nu = 0 := by
      rw [← hw₁_line, ← hw₂_line]
      dsimp [w_int]
      rw [h1, hV₀, hV₁, hV₂]
      ring
    exact sub_eq_zero.mp h2
  have hx₃_vieta : x₃ = m_sl ^ 2 - x₁ - x₂ := by
    rw [hx₃_eq_int]
    dsimp [x₁, x₂, m_sl]
    have hnu3_ne : nu ^ 3 ≠ 0 := pow_ne_zero 3 hnu0
    apply mul_right_cancel₀ (show D * w₁ * w₂ * w_int * nu ^ 2 ≠ 0 from
      mul_ne_zero (by rw [hprod_w]; exact hnu3_ne) (pow_ne_zero 2 hnu0))
    have hlhs :
        (z_int / w_int) * (D * w₁ * w₂ * w_int * nu ^ 2) =
          D * (w₁ * w₂ * z_int) * nu ^ 2 := by
      field_simp [hw_int_ne]
    have hrhs :
        ((lam / nu) ^ 2 - z₁ / w₁ - z₂ / w₂) * (D * w₁ * w₂ * w_int * nu ^ 2) =
          lam ^ 2 * (D * w₁ * w₂ * w_int) -
            D * (z₁ * w₂ * w_int + w₁ * z₂ * w_int) * nu ^ 2 := by
      field_simp [hnu0, hw₁_ne, hw₂_ne]; ring
    rw [hlhs, hrhs, hprod_w]
    linear_combination nu ^ 2 * hsum_zw
  have hy₃_vieta : y₃ = -m_sl * (x₃ - x₁) - y₁ := by
    rw [hy₃_line, hy₁_line]; ring
  have haddX_eq : (shortWeierstrassCurve a b).toAffine.addX x₁ x₂ m_sl = x₃ := by
    unfold WeierstrassCurve.Affine.addX
    simp only [shortWeierstrassCurve, zero_mul]
    linear_combination -hx₃_vieta
  have haddY_eq : (shortWeierstrassCurve a b).toAffine.addY x₁ x₂ y₁ m_sl = y₃ := by
    unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY
      WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.addX
    simp only [shortWeierstrassCurve, zero_mul]
    linear_combination -hy₃_vieta + m_sl * hx₃_vieta
  by_cases hx12 : x₁ ≠ x₂
  · have hslope : (shortWeierstrassCurve a b).toAffine.slope x₁ x₂ y₁ y₂ = m_sl := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx12, hy₁_line, hy₂_line]
      have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
      field_simp [hsub]; ring
    rw [Point.add_of_X_ne hx12, Point.some.injEq, hslope]
    exact ⟨haddX_eq, haddY_eq⟩
  · have hx12_eq : x₁ = x₂ := Classical.not_not.mp hx12
    have hy12 : y₁ = y₂ := by rw [hy₁_line, hy₂_line, hx12_eq]
    have hw12 : w₁ = w₂ := by
      dsimp [y₁, y₂] at hy12
      have h2 : (-1 / w₁) * (w₂ * w₁) = (-1 / w₂) * (w₂ * w₁) :=
        congrArg (fun t ↦ t * (w₂ * w₁)) hy12
      field_simp [hw₁_ne, hw₂_ne] at h2
      exact (neg_inj.mp h2).symm
    have hz12 : z₁ = z₂ := by
      have h1 : x₁ * w₁ = x₂ * w₂ := by rw [hx12_eq, hw12]
      dsimp [x₁, x₂] at h1
      field_simp [hw₁_ne, hw₂_ne] at h1
      exact h1
    have hy₁_ne : y₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hw₁_ne
    have hy₁_ne_negY : y₁ ≠ (shortWeierstrassCurve a b).toAffine.negY x₁ y₁ := by
      unfold WeierstrassCurve.Affine.negY
      simp only [shortWeierstrassCurve, zero_mul]
      intro h
      have h2y : (2 : K) * y₁ = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2y).elim two_ne_zero hy₁_ne
    have htan_rel : nu * (3 * z₁ ^ 2 + a * w₁ ^ 2) + 2 * w₁ * lam = 0 := by
      have hE₂_diag : 3 * D * z₁ ^ 2 + 2 * C₂ * z₁ + C₁ = 0 := by
        rw [← hz12] at hE₂
        linear_combination hE₂
      have h1 : nu * (3 * z₁ ^ 2 + a * (lam * z₁ + nu) ^ 2) + 2 * (lam * z₁ + nu) * lam =
          -3 * lam * (D * z₁ ^ 3 + C₂ * z₁ ^ 2 + C₁ * z₁ + C₀) +
            (lam * z₁ + nu) * (3 * D * z₁ ^ 2 + 2 * C₂ * z₁ + C₁) := by
        dsimp [D, C₂, C₁, C₀]; ring
      rw [← hw₁_line, h1, hE₁, hE₂_diag]; ring
    have hslope : (shortWeierstrassCurve a b).toAffine.slope x₁ x₁ y₁ y₁ = m_sl := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy₁_ne_negY]
      unfold WeierstrassCurve.Affine.negY
      simp only [shortWeierstrassCurve, zero_mul]
      dsimp [x₁, y₁, m_sl]
      field_simp [hw₁_ne, hnu0, two_ne_zero]
      linear_combination (-1 / 2 : K) * htan_rel
    have hpt2_eq1 : Point.some x₂ y₂ hns₂ = Point.some x₁ y₁ hns₁ := by
      rw [Point.some.injEq]
      exact ⟨hx12_eq.symm, hy12.symm⟩
    rw [hpt2_eq1, Point.add_of_Y_ne (hy := hy₁_ne_negY), Point.some.injEq, hslope]
    have haddX1 : (shortWeierstrassCurve a b).toAffine.addX x₁ x₁ m_sl = x₃ := by
      rw [hx12_eq] at haddX_eq ⊢
      simpa [hx12_eq] using haddX_eq
    have haddY1 : (shortWeierstrassCurve a b).toAffine.addY x₁ x₁ y₁ m_sl = y₃ := by
      simpa [hx12_eq] using haddY_eq
    exact ⟨haddX1, haddY1⟩

/-- Product difference bound `‖x₁ y₁ - x₂ y₂‖ ≤ ‖x₁ - x₂‖ ‖y₁‖ + ‖x₂‖ ‖y₁ - y₂‖`. -/
theorem norm_mul_sub_mul_le {K : Type*} [NormedField K] (x₁ x₂ y₁ y₂ : K) :
    ‖x₁ * y₁ - x₂ * y₂‖ ≤ ‖x₁ - x₂‖ * ‖y₁‖ + ‖x₂‖ * ‖y₁ - y₂‖ := by
  have h : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by ring
  calc ‖x₁ * y₁ - x₂ * y₂‖ = ‖(x₁ - x₂) * y₁ + x₂ * (y₁ - y₂)‖ := congrArg norm h
    _ ≤ ‖(x₁ - x₂) * y₁‖ + ‖x₂ * (y₁ - y₂)‖ := norm_add_le _ _
    _ = ‖x₁ - x₂‖ * ‖y₁‖ + ‖x₂‖ * ‖y₁ - y₂‖ := by rw [norm_mul, norm_mul]

/-- Quotient difference bound when both denominators satisfy `1 / 2 ≤ ‖v_i‖`:
`‖u₁ / v₁ - u₂ / v₂‖ ≤ 2 L_u + 4 M_u L_v`. -/
theorem norm_div_sub_div_le {K : Type*} [NormedField K] {u₁ u₂ v₁ v₂ : K}
    {M_u L_u L_v : ℝ} (hMu_nn : 0 ≤ M_u)
    (hv₁ : (1 / 2 : ℝ) ≤ ‖v₁‖) (hv₂ : (1 / 2 : ℝ) ≤ ‖v₂‖)
    (hu₁ : ‖u₁‖ ≤ M_u) (hdu : ‖u₁ - u₂‖ ≤ L_u) (hdv : ‖v₁ - v₂‖ ≤ L_v) :
    ‖u₁ / v₁ - u₂ / v₂‖ ≤ 2 * L_u + 4 * M_u * L_v := by
  have hv₁_pos : 0 < ‖v₁‖ := lt_of_lt_of_le (by norm_num) hv₁
  have hv₂_pos : 0 < ‖v₂‖ := lt_of_lt_of_le (by norm_num) hv₂
  have hv₁_ne : v₁ ≠ 0 := norm_ne_zero_iff.mp hv₁_pos.ne'
  have hv₂_ne : v₂ ≠ 0 := norm_ne_zero_iff.mp hv₂_pos.ne'
  have hEq : u₁ / v₁ - u₂ / v₂ = (u₁ - u₂) / v₂ + (u₁ * (v₂ - v₁)) / (v₁ * v₂) := by
    field_simp [hv₁_ne, hv₂_ne]; ring
  have h1 : ‖(u₁ - u₂) / v₂‖ ≤ 2 * L_u := by
    rw [norm_div, div_le_iff₀ hv₂_pos]
    have hLu_nn : 0 ≤ L_u := le_trans (norm_nonneg _) hdu
    have hm : 2 * L_u * (1 / 2 : ℝ) ≤ 2 * L_u * ‖v₂‖ :=
      mul_le_mul_of_nonneg_left hv₂ (by positivity)
    linarith
  have h2 : ‖(u₁ * (v₂ - v₁)) / (v₁ * v₂)‖ ≤ 4 * M_u * L_v := by
    rw [norm_div, norm_mul, norm_mul, norm_sub_rev,
      div_le_iff₀ (mul_pos hv₁_pos hv₂_pos)]
    have hLv_nn : 0 ≤ L_v := le_trans (norm_nonneg _) hdv
    have hv12 : (1 / 4 : ℝ) ≤ ‖v₁‖ * ‖v₂‖ := by
      calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ ‖v₁‖ * ‖v₂‖ := mul_le_mul hv₁ hv₂ (by norm_num) hv₁_pos.le
    have hnum : ‖u₁‖ * ‖v₁ - v₂‖ ≤ M_u * L_v :=
      mul_le_mul hu₁ hdv (norm_nonneg _) hMu_nn
    have hden : (4 * M_u * L_v) * (1 / 4 : ℝ) ≤ (4 * M_u * L_v) * (‖v₁‖ * ‖v₂‖) :=
      mul_le_mul_of_nonneg_left hv12 (by positivity)
    linarith
  calc ‖u₁ / v₁ - u₂ / v₂‖
      = ‖(u₁ - u₂) / v₂ + (u₁ * (v₂ - v₁)) / (v₁ * v₂)‖ := congrArg norm hEq
    _ ≤ ‖(u₁ - u₂) / v₂‖ + ‖(u₁ * (v₂ - v₁)) / (v₁ * v₂)‖ := norm_add_le _ _
    _ ≤ 2 * L_u + 4 * M_u * L_v := by linarith

private theorem num_lam_sub_id {K : Type*} [CommRing K] (a z₁ z₂ z₁' z₂' w₁ w₁' : K) :
    (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2) -
      (z₂' ^ 2 + z₁' * z₂' + z₁' ^ 2 + a * w₁' ^ 2) =
    (z₂ - z₂') * (z₂ + z₂' + z₁') + (z₁ - z₁') * (z₂ + z₁ + z₁') +
      a * (w₁ + w₁') * (w₁ - w₁') := by ring

private theorem den_lam_sub_id {K : Type*} [CommRing K] (a b z₂ z₂' w₁ w₂ w₁' w₂' : K) :
    (1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) -
      (1 - a * z₂' * (w₂' + w₁') - b * (w₂' ^ 2 + w₂' * w₁' + w₁' ^ 2)) =
    -(a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))) -
      b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁')) := by ring

private theorem nu_sub_id {K : Type*} [CommRing K] (w₁ w₁' lam lam' z₁ z₁' : K) :
    (w₁ - lam * z₁) - (w₁' - lam' * z₁') = (w₁ - w₁') - (lam * z₁ - lam' * z₁') := by ring

private theorem q_sub_id {K : Type*} [CommRing K] (a b lam lam' : K) :
    (2 * a * lam + 3 * b * lam ^ 2) - (2 * a * lam' + 3 * b * lam' ^ 2) =
      (lam - lam') * (2 * a + 3 * b * (lam + lam')) := by ring

private theorem c2_mul_id {K : Type*} [CommRing K] (a b lam nu : K) :
    2 * a * lam * nu + 3 * b * lam ^ 2 * nu = nu * (2 * a * lam + 3 * b * lam ^ 2) := by ring

private theorem c2_sub_id {K : Type*} [CommRing K] (nu nu' q q' : K) :
    nu * q - nu' * q' = (nu - nu') * q' + nu * (q - q') := by ring

private theorem d_sub_id {K : Type*} [CommRing K] (a b lam lam' : K) :
    (1 + a * lam ^ 2 + b * lam ^ 3) - (1 + a * lam' ^ 2 + b * lam' ^ 3) =
      (lam - lam') * (a * (lam + lam') + b * (lam ^ 2 + lam * lam' + lam' ^ 2)) := by ring

private theorem norm_natCast_le_real (K : Type*) [NormedField K] :
    ∀ n : ℕ, ‖(n : K)‖ ≤ (n : ℝ)
  | 0 => by simp
  | n + 1 => by
      push_cast
      calc ‖(n : K) + 1‖ ≤ ‖(n : K)‖ + ‖(1 : K)‖ := norm_add_le _ _
        _ ≤ (n : ℝ) + 1 := by rw [norm_one]; linarith [norm_natCast_le_real K n]

/-- **Uniform Linear-in-`δ` Lipschitz Bound on the Formal-Group Nonlinear Error `formalAddErr`**:
For all `0 ≤ δ ≤ formalAddRadius a b` and `z₁, z₂, z₁', z₂' ∈ closedBall 0 δ`,
`‖formalAddErr a b z₁ z₂ - formalAddErr a b z₁' z₂'‖ ≤ 24 * formalScale a b * δ * (‖z₁ - z₁'‖ + ‖z₂ - z₂'‖)`. -/
theorem norm_formalAddErr_sub_le {K : Type*} [NormedField K] [CompleteSpace K] (a b : K)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : δ ≤ formalAddRadius a b)
    {z₁ z₂ z₁' z₂' : K}
    (hz₁ : ‖z₁‖ ≤ δ) (hz₂ : ‖z₂‖ ≤ δ) (hz₁' : ‖z₁'‖ ≤ δ) (hz₂' : ‖z₂'‖ ≤ δ) :
    ‖formalAddErr a b z₁ z₂ - formalAddErr a b z₁' z₂'‖ ≤
      24 * formalScale a b * δ * (‖z₁ - z₁'‖ + ‖z₂ - z₂'‖) := by
  have hM_pos := formalScale_pos a b
  have hM_nn := hM_pos.le
  have h1_le_M := one_le_formalScale a b
  have hδ_rw : δ ≤ formalWRadius a b := le_trans hδ (formalAddRadius_le_formalWRadius a b)
  have hδ_128 : δ ≤ 1 / 128 := le_trans hδ (formalAddRadius_le_inv_128 a b)
  have hMδ : formalScale a b * δ ≤ 1 / 128 := by
    calc formalScale a b * δ ≤ formalScale a b * formalAddRadius a b :=
          mul_le_mul_of_nonneg_left hδ hM_nn
      _ = 1 / 128 := formalScale_mul_formalAddRadius a b
  have hδ2_128 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
  have hMδ2 : (formalScale a b * δ) * δ ≤ (1 / 128) * (1 / 128) :=
    mul_le_mul hMδ hδ_128 hδ_nn (by norm_num)
  have hd1_nn : 0 ≤ δ * ‖z₁ - z₁'‖ := mul_nonneg hδ_nn (norm_nonneg _)
  have hd2_nn : 0 ≤ δ * ‖z₂ - z₂'‖ := mul_nonneg hδ_nn (norm_nonneg _)
  have hd1_sq_nn : 0 ≤ δ ^ 2 * ‖z₁ - z₁'‖ := mul_nonneg (sq_nonneg δ) (norm_nonneg _)
  have hd2_sq_nn : 0 ≤ δ ^ 2 * ‖z₂ - z₂'‖ := mul_nonneg (sq_nonneg δ) (norm_nonneg _)
  have hden_ge := (formalAdd_bounds a b hδ_nn hδ hz₁ hz₂).1
  have hlam_le := (formalAdd_bounds a b hδ_nn hδ hz₁ hz₂).2.2.1
  have hnu_le := (formalAdd_bounds a b hδ_nn hδ hz₁ hz₂).2.2.2.1
  have hD_ge := (formalAdd_bounds a b hδ_nn hδ hz₁ hz₂).2.2.2.2.1
  have hden'_ge := (formalAdd_bounds a b hδ_nn hδ hz₁' hz₂').1
  have hlam'_le := (formalAdd_bounds a b hδ_nn hδ hz₁' hz₂').2.2.1
  have hnu'_le := (formalAdd_bounds a b hδ_nn hδ hz₁' hz₂').2.2.2.1
  have hD'_ge := (formalAdd_bounds a b hδ_nn hδ hz₁' hz₂').2.2.2.2.1
  set S := ‖z₁ - z₁'‖ + ‖z₂ - z₂'‖
  have hS_nn : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set w₁ := formalW a b z₁
  set w₂ := formalW a b z₂
  set w₁' := formalW a b z₁'
  set w₂' := formalW a b z₂'
  set lam := formalLam a b z₁ z₂
  set lam' := formalLam a b z₁' z₂'
  set nu := formalNu a b z₁ z₂
  set nu' := formalNu a b z₁' z₂'
  set err := formalAddErr a b z₁ z₂
  set err' := formalAddErr a b z₁' z₂'
  have hlam_def : lam = (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2) /
      (1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) := rfl
  have hlam'_def : lam' = (z₂' ^ 2 + z₁' * z₂' + z₁' ^ 2 + a * w₁' ^ 2) /
      (1 - a * z₂' * (w₂' + w₁') - b * (w₂' ^ 2 + w₂' * w₁' + w₁' ^ 2)) := rfl
  have hnu_def : nu = w₁ - lam * z₁ := rfl
  have hnu'_def : nu' = w₁' - lam' * z₁' := rfl
  have herr_def : err = (2 * a * lam * nu + 3 * b * lam ^ 2 * nu) /
      (1 + a * lam ^ 2 + b * lam ^ 3) := rfl
  have herr'_def : err' = (2 * a * lam' * nu' + 3 * b * lam' ^ 2 * nu') /
      (1 + a * lam' ^ 2 + b * lam' ^ 3) := rfl
  have hw₁_sq : ‖w₁‖ ≤ δ ^ 2 := by
    have h1 : ‖w₁‖ ≤ 2 * δ ^ 3 :=
      le_trans (norm_formalW_le_two_cube a b z₁ (le_trans hz₁ hδ_rw)) (by gcongr)
    calc ‖w₁‖ ≤ (2 * δ) * δ ^ 2 := by linarith [show 2 * δ ^ 3 = (2 * δ) * δ ^ 2 by ring]
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  have hw₂_sq : ‖w₂‖ ≤ δ ^ 2 := by
    have h1 : ‖w₂‖ ≤ 2 * δ ^ 3 :=
      le_trans (norm_formalW_le_two_cube a b z₂ (le_trans hz₂ hδ_rw)) (by gcongr)
    calc ‖w₂‖ ≤ (2 * δ) * δ ^ 2 := by linarith [show 2 * δ ^ 3 = (2 * δ) * δ ^ 2 by ring]
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  have hw₁'_sq : ‖w₁'‖ ≤ δ ^ 2 := by
    have h1 : ‖w₁'‖ ≤ 2 * δ ^ 3 :=
      le_trans (norm_formalW_le_two_cube a b z₁' (le_trans hz₁' hδ_rw)) (by gcongr)
    calc ‖w₁'‖ ≤ (2 * δ) * δ ^ 2 := by linarith [show 2 * δ ^ 3 = (2 * δ) * δ ^ 2 by ring]
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  have hw₂'_sq : ‖w₂'‖ ≤ δ ^ 2 := by
    have h1 : ‖w₂'‖ ≤ 2 * δ ^ 3 :=
      le_trans (norm_formalW_le_two_cube a b z₂' (le_trans hz₂' hδ_rw)) (by gcongr)
    calc ‖w₂'‖ ≤ (2 * δ) * δ ^ 2 := by linarith [show 2 * δ ^ 3 = (2 * δ) * δ ^ 2 by ring]
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  have hdw₁ : ‖w₁ - w₁'‖ ≤ δ * ‖z₁ - z₁'‖ := by
    have h1 := norm_formalW_sub_le a b hδ_nn hδ_rw hz₁ hz₁'
    have h2 : 8 * δ ^ 2 ≤ δ := by calc 8 * δ ^ 2 = (8 * δ) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_nn
      _ = δ := one_mul δ
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hdw₂ : ‖w₂ - w₂'‖ ≤ δ * ‖z₂ - z₂'‖ := by
    have h1 := norm_formalW_sub_le a b hδ_nn hδ_rw hz₂ hz₂'
    have h2 : 8 * δ ^ 2 ≤ δ := by calc 8 * δ ^ 2 = (8 * δ) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_nn
      _ = δ := one_mul δ
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  clear_value w₁ w₂ w₁' w₂' lam lam' nu nu' err err'
  -- Step 1: Difference of lam = num_lam / den_lam
  let num_lam := z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2
  let num_lam' := z₂' ^ 2 + z₁' * z₂' + z₁' ^ 2 + a * w₁' ^ 2
  let den_lam := 1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)
  let den_lam' := 1 - a * z₂' * (w₂' + w₁') - b * (w₂' ^ 2 + w₂' * w₁' + w₁' ^ 2)
  have hnum_lam_le : ‖num_lam‖ ≤ 4 * δ ^ 2 := by
    have haw₁ : ‖a * w₁ ^ 2‖ ≤ δ ^ 2 := by
      have hw1_4 : ‖w₁‖ ^ 2 ≤ (δ ^ 2) ^ 2 := by gcongr
      have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
      have hprod : (formalScale a b * δ) * δ ≤ (1 / 128) * (1 / 128) :=
        mul_le_mul hMδ hδ_128 hδ_nn (by norm_num)
      calc ‖a * w₁ ^ 2‖ = ‖a‖ * ‖w₁‖ ^ 2 := by rw [norm_mul, norm_pow]
        _ ≤ formalScale a b * (δ ^ 2) ^ 2 :=
            mul_le_mul (norm_a_le_formalScale a b) hw1_4 (by positivity) hM_nn
        _ = ((formalScale a b * δ) * δ) * δ ^ 2 := by ring
        _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
        _ = δ ^ 2 := one_mul _
    calc ‖num_lam‖ ≤ ‖z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2‖ + ‖a * w₁ ^ 2‖ := norm_add_le _ _
      _ ≤ (‖z₂ ^ 2 + z₁ * z₂‖ + ‖z₁ ^ 2‖) + δ ^ 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (‖z₂ ^ 2‖ + ‖z₁ * z₂‖ + ‖z₁ ^ 2‖) + δ ^ 2 := by gcongr; exact norm_add_le _ _
      _ = ‖z₂‖ ^ 2 + ‖z₁‖ * ‖z₂‖ + ‖z₁‖ ^ 2 + δ ^ 2 := by rw [norm_pow, norm_mul, norm_pow]
      _ ≤ δ ^ 2 + δ * δ + δ ^ 2 + δ ^ 2 := by gcongr
      _ = 4 * δ ^ 2 := by ring
  have hd_num_lam : ‖num_lam - num_lam'‖ ≤ 4 * δ * S := by
    have hEq : num_lam - num_lam' =
        (z₂ - z₂') * (z₂ + z₂' + z₁') + (z₁ - z₁') * (z₂ + z₁ + z₁') +
          a * (w₁ + w₁') * (w₁ - w₁') :=
      num_lam_sub_id a z₁ z₂ z₁' z₂' w₁ w₁'
    have ht1 : ‖(z₂ - z₂') * (z₂ + z₂' + z₁')‖ ≤ 3 * δ * ‖z₂ - z₂'‖ := by
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖z₂ + z₂' + z₁'‖ ≤ ‖z₂ + z₂'‖ + ‖z₁'‖ := norm_add_le _ _
        _ ≤ ‖z₂‖ + ‖z₂'‖ + ‖z₁'‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 3 * δ := by linarith
    have ht2 : ‖(z₁ - z₁') * (z₂ + z₁ + z₁')‖ ≤ 3 * δ * ‖z₁ - z₁'‖ := by
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖z₂ + z₁ + z₁'‖ ≤ ‖z₂ + z₁‖ + ‖z₁'‖ := norm_add_le _ _
        _ ≤ ‖z₂‖ + ‖z₁‖ + ‖z₁'‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 3 * δ := by linarith
    have ht3 : ‖a * (w₁ + w₁') * (w₁ - w₁')‖ ≤ δ * ‖z₁ - z₁'‖ := by
      have hww : ‖w₁ + w₁'‖ ≤ 2 * δ ^ 2 := by linarith [norm_add_le w₁ w₁']
      have hm1 : ‖a‖ * ‖w₁ + w₁'‖ ≤ formalScale a b * (2 * δ ^ 2) :=
        mul_le_mul (norm_a_le_formalScale a b) hww (norm_nonneg _) hM_nn
      calc ‖a * (w₁ + w₁') * (w₁ - w₁')‖
          = (‖a‖ * ‖w₁ + w₁'‖) * ‖w₁ - w₁'‖ := by rw [norm_mul, norm_mul]
        _ ≤ (formalScale a b * (2 * δ ^ 2)) * (δ * ‖z₁ - z₁'‖) :=
            mul_le_mul hm1 hdw₁ (norm_nonneg _) (by positivity)
        _ = (2 * (formalScale a b * δ) * δ) * (δ * ‖z₁ - z₁'‖) := by ring
        _ ≤ 1 * (δ * ‖z₁ - z₁'‖) :=
            mul_le_mul_of_nonneg_right (by linarith [hMδ2]) (by positivity)
        _ = δ * ‖z₁ - z₁'‖ := one_mul _
    rw [hEq]
    calc ‖(z₂ - z₂') * (z₂ + z₂' + z₁') + (z₁ - z₁') * (z₂ + z₁ + z₁') +
            a * (w₁ + w₁') * (w₁ - w₁')‖
        ≤ ‖(z₂ - z₂') * (z₂ + z₂' + z₁') + (z₁ - z₁') * (z₂ + z₁ + z₁')‖ +
            ‖a * (w₁ + w₁') * (w₁ - w₁')‖ := norm_add_le _ _
      _ ≤ ‖(z₂ - z₂') * (z₂ + z₂' + z₁')‖ + ‖(z₁ - z₁') * (z₂ + z₁ + z₁')‖ +
            ‖a * (w₁ + w₁') * (w₁ - w₁')‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 4 * δ * S := by dsimp [S]; linarith [ht1, ht2, ht3, hd1_nn, hd2_nn]
  have hd_den_lam : ‖den_lam - den_lam'‖ ≤ δ * S := by
    have hEq : den_lam - den_lam' =
        -(a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))) -
          b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁')) :=
      den_lam_sub_id a b z₂ z₂' w₁ w₂ w₁' w₂'
    have hpartA : ‖a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))‖ ≤
        (1 / 2) * δ * S := by
      have hinner :
          ‖(z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁'))‖ ≤ 3 * δ ^ 2 * S := by
        have hi1 : ‖(z₂ - z₂') * (w₂ + w₁)‖ ≤ 2 * δ ^ 2 * ‖z₂ - z₂'‖ := by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith [norm_add_le w₂ w₁]) (norm_nonneg _)
        have hi2 : ‖z₂' * ((w₂ - w₂') + (w₁ - w₁'))‖ ≤ δ * (δ * S) := by
          rw [norm_mul]
          refine mul_le_mul hz₂' ?_ (norm_nonneg _) hδ_nn
          calc ‖(w₂ - w₂') + (w₁ - w₁')‖ ≤ ‖w₂ - w₂'‖ + ‖w₁ - w₁'‖ := norm_add_le _ _
            _ ≤ δ * S := by dsimp [S]; linarith
        calc ‖(z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁'))‖
            ≤ ‖(z₂ - z₂') * (w₂ + w₁)‖ + ‖z₂' * ((w₂ - w₂') + (w₁ - w₁'))‖ := norm_add_le _ _
          _ ≤ 2 * δ ^ 2 * ‖z₂ - z₂'‖ + δ * (δ * S) := by linarith
          _ ≤ 3 * δ ^ 2 * S := by
              dsimp [S]
              linarith [hd1_sq_nn, hd2_sq_nn]
      calc ‖a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))‖
          = ‖a‖ * ‖(z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁'))‖ := norm_mul _ _
        _ ≤ formalScale a b * (3 * δ ^ 2 * S) :=
            mul_le_mul (norm_a_le_formalScale a b) hinner (norm_nonneg _) hM_nn
        _ = (3 * (formalScale a b * δ)) * (δ * S) := by ring
        _ ≤ (1 / 2) * (δ * S) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / 2) * δ * S := by ring
    have hpartB :
        ‖b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁'))‖ ≤
          (1 / 2) * δ * S := by
      have h3w1 : ‖w₂ + w₂' + w₁‖ ≤ 3 * δ ^ 2 := by
        calc ‖w₂ + w₂' + w₁‖ ≤ ‖w₂ + w₂'‖ + ‖w₁‖ := norm_add_le _ _
          _ ≤ ‖w₂‖ + ‖w₂'‖ + ‖w₁‖ := by gcongr; exact norm_add_le _ _
          _ ≤ 3 * δ ^ 2 := by linarith
      have h3w2 : ‖w₂' + w₁ + w₁'‖ ≤ 3 * δ ^ 2 := by
        calc ‖w₂' + w₁ + w₁'‖ ≤ ‖w₂' + w₁‖ + ‖w₁'‖ := norm_add_le _ _
          _ ≤ ‖w₂'‖ + ‖w₁‖ + ‖w₁'‖ := by gcongr; exact norm_add_le _ _
          _ ≤ 3 * δ ^ 2 := by linarith
      have hinner :
          ‖(w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁')‖ ≤ 3 * δ ^ 3 * S := by
        have hb1 : ‖(w₂ - w₂') * (w₂ + w₂' + w₁)‖ ≤ (δ * ‖z₂ - z₂'‖) * (3 * δ ^ 2) := by
          rw [norm_mul]
          exact mul_le_mul hdw₂ h3w1 (norm_nonneg _) (by positivity)
        have hb2 : ‖(w₁ - w₁') * (w₂' + w₁ + w₁')‖ ≤ (δ * ‖z₁ - z₁'‖) * (3 * δ ^ 2) := by
          rw [norm_mul]
          exact mul_le_mul hdw₁ h3w2 (norm_nonneg _) (by positivity)
        calc ‖(w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁')‖
            ≤ ‖(w₂ - w₂') * (w₂ + w₂' + w₁)‖ + ‖(w₁ - w₁') * (w₂' + w₁ + w₁')‖ :=
              norm_add_le _ _
          _ ≤ 3 * δ ^ 3 * S := by dsimp [S]; linarith
      calc ‖b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁'))‖
          = ‖b‖ * ‖(w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁')‖ :=
            norm_mul _ _
        _ ≤ formalScale a b * (3 * δ ^ 3 * S) :=
            mul_le_mul (norm_b_le_formalScale a b) hinner (norm_nonneg _) hM_nn
        _ = (3 * (formalScale a b * δ) * δ) * (δ * S) := by ring
        _ ≤ (1 / 2) * (δ * S) :=
            mul_le_mul_of_nonneg_right (by linarith [hMδ2]) (by positivity)
        _ = (1 / 2) * δ * S := by ring
    rw [hEq]
    calc ‖-(a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))) -
            b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁'))‖
        ≤ ‖-(a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁'))))‖ +
            ‖b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁'))‖ :=
          norm_sub_le _ _
      _ = ‖a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))‖ +
            ‖b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁'))‖ := by
          rw [norm_neg]
      _ ≤ δ * S := by linarith
  have hd_lam : ‖lam - lam'‖ ≤ 10 * δ * S := by
    have hdiv := norm_div_sub_div_le (by positivity) hden_ge hden'_ge hnum_lam_le
      hd_num_lam hd_den_lam
    rw [← hlam_def, ← hlam'_def] at hdiv
    have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
    calc ‖lam - lam'‖ ≤ 2 * (4 * δ * S) + 4 * (4 * δ ^ 2) * (δ * S) := hdiv
      _ = (8 + 16 * δ ^ 2) * (δ * S) := by ring
      _ ≤ 10 * (δ * S) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 10 * δ * S := by ring
  -- Step 2: Difference of nu = w₁ - lam * z₁
  have hd_nu : ‖nu - nu'‖ ≤ 12 * δ * S := by
    have hEq : nu - nu' = (w₁ - w₁') - (lam * z₁ - lam' * z₁') := by
      rw [hnu_def, hnu'_def]; exact nu_sub_id w₁ w₁' lam lam' z₁ z₁'
    have hprod := norm_mul_sub_mul_le lam lam' z₁ z₁'
    have hm1 : ‖lam - lam'‖ * ‖z₁‖ ≤ (10 * δ * S) * δ :=
      mul_le_mul hd_lam hz₁ (norm_nonneg _) (by positivity)
    have hm2 : ‖lam'‖ * ‖z₁ - z₁'‖ ≤ (8 * δ ^ 2) * S :=
      mul_le_mul hlam'_le (by dsimp [S]; linarith [norm_nonneg (z₂ - z₂')])
        (norm_nonneg _) (by positivity)
    have hw_S : ‖w₁ - w₁'‖ ≤ δ * S :=
      le_trans hdw₁ (mul_le_mul_of_nonneg_left
        (by dsimp [S]; linarith [norm_nonneg (z₂ - z₂')]) hδ_nn)
    calc ‖nu - nu'‖ ≤ ‖w₁ - w₁'‖ + ‖lam * z₁ - lam' * z₁'‖ := by
          rw [hEq]; exact norm_sub_le _ _
      _ ≤ δ * S + ((10 * δ * S) * δ + (8 * δ ^ 2) * S) := by linarith
      _ = (1 + 18 * δ) * (δ * S) := by ring
      _ ≤ 12 * (δ * S) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 12 * δ * S := by ring
  -- Step 3: Difference of C₂ = nu * Q and D
  let Q := 2 * a * lam + 3 * b * lam ^ 2
  let Q' := 2 * a * lam' + 3 * b * lam' ^ 2
  have h2norm : ‖(2 : K)‖ ≤ 2 := by
    simpa [one_add_one_eq_two] using norm_add_le (1 : K) 1
  have h3norm : ‖(3 : K)‖ ≤ 3 := by
    have h3eq : (3 : K) = (2 : K) + 1 := by norm_num
    calc ‖(3 : K)‖ = ‖(2 : K) + 1‖ := congrArg norm h3eq
      _ ≤ ‖(2 : K)‖ + ‖(1 : K)‖ := norm_add_le _ _
      _ ≤ 3 := by rw [norm_one]; linarith
  have hQ'_le : ‖Q'‖ ≤ 20 * formalScale a b * δ ^ 2 := by
    have hq1 : ‖2 * a * lam'‖ ≤ 16 * formalScale a b * δ ^ 2 := by
      have hm : ‖(2 : K)‖ * ‖a‖ ≤ 2 * formalScale a b :=
        mul_le_mul h2norm (norm_a_le_formalScale a b) (norm_nonneg _) (by norm_num)
      calc ‖2 * a * lam'‖ = (‖(2 : K)‖ * ‖a‖) * ‖lam'‖ := by rw [norm_mul, norm_mul]
        _ ≤ (2 * formalScale a b) * (8 * δ ^ 2) :=
            mul_le_mul hm hlam'_le (norm_nonneg _) (by positivity)
        _ = 16 * formalScale a b * δ ^ 2 := by ring
    have hq2 : ‖3 * b * lam' ^ 2‖ ≤ 4 * formalScale a b * δ ^ 2 := by
      have hm : ‖(3 : K)‖ * ‖b‖ ≤ 3 * formalScale a b :=
        mul_le_mul h3norm (norm_b_le_formalScale a b) (norm_nonneg _) (by norm_num)
      have hlam'2 : ‖lam'‖ ^ 2 ≤ (8 * δ ^ 2) ^ 2 := by gcongr
      have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
      calc ‖3 * b * lam' ^ 2‖ = (‖(3 : K)‖ * ‖b‖) * ‖lam'‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_pow]
        _ ≤ (3 * formalScale a b) * (8 * δ ^ 2) ^ 2 :=
            mul_le_mul hm hlam'2 (by positivity) (by positivity)
        _ = (192 * δ ^ 2) * (formalScale a b * δ ^ 2) := by ring
        _ ≤ 4 * (formalScale a b * δ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * formalScale a b * δ ^ 2 := by ring
    calc ‖Q'‖ ≤ ‖2 * a * lam'‖ + ‖3 * b * lam' ^ 2‖ := norm_add_le _ _
      _ ≤ 20 * formalScale a b * δ ^ 2 := by linarith
  have hd_Q : ‖Q - Q'‖ ≤ 30 * formalScale a b * δ * S := by
    have hEq : Q - Q' = (lam - lam') * (2 * a + 3 * b * (lam + lam')) :=
      q_sub_id a b lam lam'
    have hfac : ‖2 * a + 3 * b * (lam + lam')‖ ≤ 3 * formalScale a b := by
      have hf1 : ‖2 * a‖ ≤ 2 * formalScale a b := by
        rw [norm_mul]
        exact mul_le_mul h2norm (norm_a_le_formalScale a b) (norm_nonneg _) (by norm_num)
      have hf2 : ‖3 * b * (lam + lam')‖ ≤ formalScale a b := by
        have hm : ‖(3 : K)‖ * ‖b‖ ≤ 3 * formalScale a b :=
          mul_le_mul h3norm (norm_b_le_formalScale a b) (norm_nonneg _) (by norm_num)
        have hsum_lam : ‖lam + lam'‖ ≤ 16 * δ ^ 2 := by linarith [norm_add_le lam lam']
        have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
        calc ‖3 * b * (lam + lam')‖ = (‖(3 : K)‖ * ‖b‖) * ‖lam + lam'‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ (3 * formalScale a b) * (16 * δ ^ 2) :=
              mul_le_mul hm hsum_lam (norm_nonneg _) (by positivity)
          _ = (48 * δ ^ 2) * formalScale a b := by ring
          _ ≤ 1 * formalScale a b := mul_le_mul_of_nonneg_right (by linarith) hM_nn
          _ = formalScale a b := one_mul _
      calc ‖2 * a + 3 * b * (lam + lam')‖ ≤ ‖2 * a‖ + ‖3 * b * (lam + lam')‖ := norm_add_le _ _
        _ ≤ 3 * formalScale a b := by linarith
    rw [hEq, norm_mul]
    calc ‖lam - lam'‖ * ‖2 * a + 3 * b * (lam + lam')‖
        ≤ (10 * δ * S) * (3 * formalScale a b) :=
          mul_le_mul hd_lam hfac (norm_nonneg _) (by positivity)
      _ = 30 * formalScale a b * δ * S := by ring
  let C₂ := 2 * a * lam * nu + 3 * b * lam ^ 2 * nu
  let C₂' := 2 * a * lam' * nu' + 3 * b * lam' ^ 2 * nu'
  have hd_C₂ : ‖C₂ - C₂'‖ ≤ 8 * formalScale a b * δ * S := by
    have hEq : C₂ - C₂' = nu * Q - nu' * Q' := by
      dsimp [C₂, C₂', Q]
      rw [c2_mul_id a b lam nu, c2_mul_id a b lam' nu']
    have hC_eq : nu * Q - nu' * Q' = (nu - nu') * Q' + nu * (Q - Q') :=
      c2_sub_id nu nu' Q Q'
    have hm1 : ‖nu - nu'‖ * ‖Q'‖ ≤ (12 * δ * S) * (20 * formalScale a b * δ ^ 2) :=
      mul_le_mul hd_nu hQ'_le (norm_nonneg _) (by positivity)
    have hm2 : ‖nu‖ * ‖Q - Q'‖ ≤ (10 * δ ^ 3) * (30 * formalScale a b * δ * S) :=
      mul_le_mul hnu_le hd_Q (norm_nonneg _) (by positivity)
    have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
    have hδ3 : δ ^ 3 ≤ (1 / 128) ^ 3 := by gcongr
    rw [hEq, hC_eq]
    calc ‖(nu - nu') * Q' + nu * (Q - Q')‖
        ≤ ‖(nu - nu') * Q'‖ + ‖nu * (Q - Q')‖ := norm_add_le _ _
      _ = ‖nu - nu'‖ * ‖Q'‖ + ‖nu‖ * ‖Q - Q'‖ := by rw [norm_mul, norm_mul]
      _ ≤ (12 * δ * S) * (20 * formalScale a b * δ ^ 2) +
            (10 * δ ^ 3) * (30 * formalScale a b * δ * S) := by linarith
      _ = (240 * δ ^ 2 + 300 * δ ^ 3) * (formalScale a b * δ * S) := by ring
      _ ≤ 8 * (formalScale a b * δ * S) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 8 * formalScale a b * δ * S := by ring
  have hC₂_le : ‖C₂‖ ≤ δ ^ 2 := by
    have hQ_le : ‖Q‖ ≤ 20 * formalScale a b * δ ^ 2 := by
      have hq1 : ‖2 * a * lam‖ ≤ 16 * formalScale a b * δ ^ 2 := by
        have hm : ‖(2 : K)‖ * ‖a‖ ≤ 2 * formalScale a b :=
          mul_le_mul h2norm (norm_a_le_formalScale a b) (norm_nonneg _) (by norm_num)
        calc ‖2 * a * lam‖ = (‖(2 : K)‖ * ‖a‖) * ‖lam‖ := by rw [norm_mul, norm_mul]
          _ ≤ (2 * formalScale a b) * (8 * δ ^ 2) :=
              mul_le_mul hm hlam_le (norm_nonneg _) (by positivity)
          _ = 16 * formalScale a b * δ ^ 2 := by ring
      have hq2 : ‖3 * b * lam ^ 2‖ ≤ 4 * formalScale a b * δ ^ 2 := by
        have hm : ‖(3 : K)‖ * ‖b‖ ≤ 3 * formalScale a b :=
          mul_le_mul h3norm (norm_b_le_formalScale a b) (norm_nonneg _) (by norm_num)
        have hlam2 : ‖lam‖ ^ 2 ≤ (8 * δ ^ 2) ^ 2 := by gcongr
        have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
        calc ‖3 * b * lam ^ 2‖ = (‖(3 : K)‖ * ‖b‖) * ‖lam‖ ^ 2 := by
              rw [norm_mul, norm_mul, norm_pow]
          _ ≤ (3 * formalScale a b) * (8 * δ ^ 2) ^ 2 :=
              mul_le_mul hm hlam2 (by positivity) (by positivity)
          _ = (192 * δ ^ 2) * (formalScale a b * δ ^ 2) := by ring
          _ ≤ 4 * (formalScale a b * δ ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 4 * formalScale a b * δ ^ 2 := by ring
      calc ‖Q‖ ≤ ‖2 * a * lam‖ + ‖3 * b * lam ^ 2‖ := norm_add_le _ _
        _ ≤ 20 * formalScale a b * δ ^ 2 := by linarith
    have hEq : C₂ = nu * Q := c2_mul_id a b lam nu
    have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
    have hprod : (formalScale a b * δ) * δ ^ 2 ≤ (1 / 128) * (1 / 128) ^ 2 :=
      mul_le_mul hMδ hδ2 (sq_nonneg δ) (by norm_num)
    rw [hEq, norm_mul]
    calc ‖nu‖ * ‖Q‖ ≤ (10 * δ ^ 3) * (20 * formalScale a b * δ ^ 2) :=
          mul_le_mul hnu_le hQ_le (norm_nonneg _) (by positivity)
      _ = (200 * ((formalScale a b * δ) * δ ^ 2)) * δ ^ 2 := by ring
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  let D := 1 + a * lam ^ 2 + b * lam ^ 3
  let D' := 1 + a * lam' ^ 2 + b * lam' ^ 3
  have hd_D : ‖D - D'‖ ≤ 2 * formalScale a b * δ * S := by
    have hEq : D - D' =
        (lam - lam') * (a * (lam + lam') + b * (lam ^ 2 + lam * lam' + lam' ^ 2)) :=
      d_sub_id a b lam lam'
    have hfac : ‖a * (lam + lam') + b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖ ≤
        (1 / 5) * formalScale a b := by
      have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
      have hδ4 : δ ^ 4 ≤ (1 / 128) ^ 4 := by gcongr
      have hf1 : ‖a * (lam + lam')‖ ≤ (1 / 10) * formalScale a b := by
        have hsum : ‖lam + lam'‖ ≤ 16 * δ ^ 2 := by linarith [norm_add_le lam lam']
        calc ‖a * (lam + lam')‖ = ‖a‖ * ‖lam + lam'‖ := norm_mul _ _
          _ ≤ formalScale a b * (16 * δ ^ 2) :=
              mul_le_mul (norm_a_le_formalScale a b) hsum (norm_nonneg _) hM_nn
          _ = (16 * δ ^ 2) * formalScale a b := by ring
          _ ≤ (1 / 10) * formalScale a b := mul_le_mul_of_nonneg_right (by linarith) hM_nn
      have hf2 : ‖b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖ ≤ (1 / 10) * formalScale a b := by
        have hsq : ‖lam ^ 2 + lam * lam' + lam' ^ 2‖ ≤ 192 * δ ^ 4 := by
          calc ‖lam ^ 2 + lam * lam' + lam' ^ 2‖
              ≤ ‖lam ^ 2 + lam * lam'‖ + ‖lam' ^ 2‖ := norm_add_le _ _
            _ ≤ ‖lam ^ 2‖ + ‖lam * lam'‖ + ‖lam' ^ 2‖ := by gcongr; exact norm_add_le _ _
            _ = ‖lam‖ ^ 2 + ‖lam‖ * ‖lam'‖ + ‖lam'‖ ^ 2 := by
                rw [norm_pow, norm_mul, norm_pow]
            _ ≤ (8 * δ ^ 2) ^ 2 + (8 * δ ^ 2) * (8 * δ ^ 2) + (8 * δ ^ 2) ^ 2 := by gcongr
            _ = 192 * δ ^ 4 := by ring
        calc ‖b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖
            = ‖b‖ * ‖lam ^ 2 + lam * lam' + lam' ^ 2‖ := norm_mul _ _
          _ ≤ formalScale a b * (192 * δ ^ 4) :=
              mul_le_mul (norm_b_le_formalScale a b) hsq (norm_nonneg _) hM_nn
          _ = (192 * δ ^ 4) * formalScale a b := by ring
          _ ≤ (1 / 10) * formalScale a b := mul_le_mul_of_nonneg_right (by linarith) hM_nn
      calc ‖a * (lam + lam') + b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖
          ≤ ‖a * (lam + lam')‖ + ‖b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖ := norm_add_le _ _
        _ ≤ (1 / 5) * formalScale a b := by linarith
    rw [hEq, norm_mul]
    calc ‖lam - lam'‖ * ‖a * (lam + lam') + b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖
        ≤ (10 * δ * S) * ((1 / 5) * formalScale a b) :=
          mul_le_mul hd_lam hfac (norm_nonneg _) (by positivity)
      _ = 2 * formalScale a b * δ * S := by ring
  have hdiv := norm_div_sub_div_le (sq_nonneg δ) hD_ge hD'_ge hC₂_le hd_C₂ hd_D
  rw [← herr_def, ← herr'_def] at hdiv
  have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
  calc ‖err - err'‖
      ≤ 2 * (8 * formalScale a b * δ * S) +
          4 * δ ^ 2 * (2 * formalScale a b * δ * S) := hdiv
    _ = (16 + 8 * δ ^ 2) * (formalScale a b * δ * S) := by ring
    _ ≤ 24 * (formalScale a b * δ * S) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 24 * formalScale a b * δ * S := by ring

/-- Formal-group `[k]`-multiplication series `formalNsmul a b k z` near `0`. -/
def formalNsmul {K : Type*} [NormedField K] [CompleteSpace K] (a b : K) : ℕ → K → K
  | 0, _ => 0
  | k + 1, z => formalAdd a b z (formalNsmul a b k z)

/-- Nonlinear remainder `formalNsmulRem a b k z = formalNsmul a b k z - (k : K) * z`. -/
def formalNsmulRem {K : Type*} [NormedField K] [CompleteSpace K] (a b : K) (k : ℕ) (z : K) : K :=
  formalNsmul a b k z - (k : K) * z

theorem formalNsmul_zero_right {K : Type*} [NormedField K] [CompleteSpace K] (a b : K) :
    ∀ k : ℕ, formalNsmul a b k 0 = 0
  | 0 => rfl
  | k + 1 => by
      simp only [formalNsmul]
      rw [formalNsmul_zero_right a b k]
      unfold formalAdd formalAddErr formalNu
      rw [formalW_zero, mul_zero, sub_self]
      simp

theorem formalNsmulRem_zero_right {K : Type*} [NormedField K] [CompleteSpace K]
    (a b : K) (k : ℕ) :
    formalNsmulRem a b k 0 = 0 := by
  unfold formalNsmulRem
  rw [formalNsmul_zero_right, mul_zero, sub_self]

/-- Growth and group-homomorphism law for `formalNsmul`: whenever `3^k * δ ≤ formalAddRadius a b`
and `‖z‖ ≤ δ`, `‖formalNsmul a b k z‖ ≤ 3^k * δ` and
`formalPt a b (formalNsmul a b k z) = k • formalPt a b z`. -/
theorem formalNsmul_norm_and_pt {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b : K) {δ : ℝ} (hδ_nn : 0 ≤ δ) :
    ∀ (k : ℕ), (3 : ℝ) ^ k * δ ≤ formalAddRadius a b →
      ∀ z : K, ‖z‖ ≤ δ →
        ‖formalNsmul a b k z‖ ≤ (3 : ℝ) ^ k * δ ∧
          formalPt a b (formalNsmul a b k z) = k • formalPt a b z
  | 0, _, z, _ => by
      simp only [formalNsmul, norm_zero, pow_zero, one_mul, zero_nsmul]
      exact ⟨hδ_nn, formalPt_zero a b⟩
  | k + 1, hk_rad, z, hz => by
      have hk_le : (3 : ℝ) ^ k * δ ≤ (3 : ℝ) ^ (k + 1) * δ := by
        have h3 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; linarith [ (by positivity : (0 : ℝ) < (3 : ℝ) ^ k) ]
        exact mul_le_mul_of_nonneg_right h3 hδ_nn
      have hk_rad' : (3 : ℝ) ^ k * δ ≤ formalAddRadius a b := le_trans hk_le hk_rad
      obtain ⟨hfk_norm, hfk_pt⟩ := formalNsmul_norm_and_pt a b hδ_nn k hk_rad' z hz
      have h1_le_3k : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hz_3k : ‖z‖ ≤ (3 : ℝ) ^ k * δ :=
        le_trans hz (by simpa using mul_le_mul_of_nonneg_right h1_le_3k hδ_nn)
      have h3kδ_nn : 0 ≤ (3 : ℝ) ^ k * δ := by positivity
      obtain ⟨_, _, _, _, _, _, _, herr_le, _, _, _⟩ :=
        formalAdd_bounds a b h3kδ_nn hk_rad' hz_3k hfk_norm
      have h3kδ_le_1 : (3 : ℝ) ^ k * δ ≤ 1 :=
        le_trans hk_rad' (le_trans (formalAddRadius_le_inv_128 a b) (by norm_num))
      have hnorm_succ : ‖formalNsmul a b (k + 1) z‖ ≤ (3 : ℝ) ^ (k + 1) * δ := by
        change ‖z + formalNsmul a b k z + formalAddErr a b z (formalNsmul a b k z)‖ ≤ _
        calc ‖z + formalNsmul a b k z + formalAddErr a b z (formalNsmul a b k z)‖
            ≤ ‖z + formalNsmul a b k z‖ + ‖formalAddErr a b z (formalNsmul a b k z)‖ :=
              norm_add_le _ _
          _ ≤ (‖z‖ + ‖formalNsmul a b k z‖) + ((3 : ℝ) ^ k * δ) ^ 2 := by
              gcongr; exact norm_add_le _ _
          _ ≤ (3 : ℝ) ^ k * δ + (3 : ℝ) ^ k * δ + 1 * ((3 : ℝ) ^ k * δ) := by
              have hsq : ((3 : ℝ) ^ k * δ) ^ 2 ≤ 1 * ((3 : ℝ) ^ k * δ) := by
                rw [sq]; exact mul_le_mul_of_nonneg_right h3kδ_le_1 h3kδ_nn
              linarith
          _ = (3 : ℝ) ^ (k + 1) * δ := by rw [pow_succ]; ring
      have hz_rad : ‖z‖ ≤ formalAddRadius a b := le_trans hz_3k hk_rad'
      have hfk_rad : ‖formalNsmul a b k z‖ ≤ formalAddRadius a b := le_trans hfk_norm hk_rad'
      have hpt_succ :
          formalPt a b (formalNsmul a b (k + 1) z) = (k + 1) • formalPt a b z := by
        change formalPt a b (formalAdd a b z (formalNsmul a b k z)) = _
        rw [← formalPt_add a b z (formalNsmul a b k z) hz_rad hfk_rad, hfk_pt, succ_nsmul']
      exact ⟨hnorm_succ, hpt_succ⟩

/-- Lipschitz estimate on the nonlinear `[m]`-multiplication remainder `formalNsmulRem a b k`:
when `R = 3^m * δ ≤ formalAddRadius a b` and `η = 24 * formalScale a b * R ≤ 1`, for every `k ≤ m`
and `z₁, z₂ ∈ closedBall 0 δ`,
`‖formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂‖ ≤ ((2 : ℝ) ^ k - 1) * (m : ℝ) * η * ‖z₁ - z₂‖`. -/
theorem norm_formalNsmulRem_sub_le {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b : K) (m : ℕ) {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hR : (3 : ℝ) ^ m * δ ≤ formalAddRadius a b)
    (hη_le : 24 * formalScale a b * ((3 : ℝ) ^ m * δ) ≤ 1) :
    ∀ (k : ℕ), k ≤ m →
      ∀ z₁ z₂ : K, ‖z₁‖ ≤ δ → ‖z₂‖ ≤ δ →
        ‖formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂‖ ≤
          ((2 : ℝ) ^ k - 1) * (m : ℝ) *
            (24 * formalScale a b * ((3 : ℝ) ^ m * δ)) * ‖z₁ - z₂‖
  | 0, _, z₁, z₂, _, _ => by
      have h0 : ∀ z : K, formalNsmulRem a b 0 z = 0 := fun z ↦ by
        unfold formalNsmulRem formalNsmul; simp
      rw [h0 z₁, h0 z₂, sub_self, norm_zero, pow_zero, sub_self, zero_mul, zero_mul, zero_mul]
  | k + 1, hk_succ_le, z₁, z₂, hz₁, hz₂ => by
      let R := (3 : ℝ) ^ m * δ
      let η := 24 * formalScale a b * R
      have hR_nn : 0 ≤ R := by positivity
      have hη_nn : 0 ≤ η := by
        dsimp [η]; have := formalScale_pos a b; positivity
      have hk_le : k ≤ m := Nat.le_of_succ_le hk_succ_le
      have h3k_le_3m : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hk_le
      have hk_rad : (3 : ℝ) ^ k * δ ≤ formalAddRadius a b :=
        le_trans (mul_le_mul_of_nonneg_right h3k_le_3m hδ_nn) hR
      have hIH := norm_formalNsmulRem_sub_le a b m hδ_nn hR hη_le k hk_le z₁ z₂ hz₁ hz₂
      have hf₁_R : ‖formalNsmul a b k z₁‖ ≤ R :=
        le_trans (formalNsmul_norm_and_pt a b hδ_nn k hk_rad z₁ hz₁).1
          (mul_le_mul_of_nonneg_right h3k_le_3m hδ_nn)
      have hf₂_R : ‖formalNsmul a b k z₂‖ ≤ R :=
        le_trans (formalNsmul_norm_and_pt a b hδ_nn k hk_rad z₂ hz₂).1
          (mul_le_mul_of_nonneg_right h3k_le_3m hδ_nn)
      have h1_le_3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hz₁_R : ‖z₁‖ ≤ R :=
        le_trans hz₁ (by simpa [R] using mul_le_mul_of_nonneg_right h1_le_3m hδ_nn)
      have hz₂_R : ‖z₂‖ ≤ R :=
        le_trans hz₂ (by simpa [R] using mul_le_mul_of_nonneg_right h1_le_3m hδ_nn)
      have herr := norm_formalAddErr_sub_le a b hR_nn hR hz₁_R hf₁_R hz₂_R hf₂_R
      let L_k := ((2 : ℝ) ^ k - 1) * (m : ℝ) * η
      have hLk_nn : 0 ≤ L_k := by
        dsimp [L_k]
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h2k) (Nat.cast_nonneg m)) hη_nn
      have hdf_k : ‖formalNsmul a b k z₁ - formalNsmul a b k z₂‖ ≤
          ((k : ℝ) + L_k) * ‖z₁ - z₂‖ := by
        have hEq : formalNsmul a b k z₁ - formalNsmul a b k z₂ =
            (k : K) * (z₁ - z₂) + (formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂) := by
          unfold formalNsmulRem; ring
        have hknorm : ‖(k : K)‖ ≤ (k : ℝ) := norm_natCast_le_real K k
        calc ‖formalNsmul a b k z₁ - formalNsmul a b k z₂‖
            ≤ ‖(k : K) * (z₁ - z₂)‖ +
                ‖formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂‖ := by
              rw [hEq]; exact norm_add_le _ _
          _ = ‖(k : K)‖ * ‖z₁ - z₂‖ +
                ‖formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂‖ := by rw [norm_mul]
          _ ≤ (k : ℝ) * ‖z₁ - z₂‖ + L_k * ‖z₁ - z₂‖ := by
              have hm : ‖(k : K)‖ * ‖z₁ - z₂‖ ≤ (k : ℝ) * ‖z₁ - z₂‖ :=
                mul_le_mul_of_nonneg_right hknorm (norm_nonneg _)
              dsimp [L_k, η, R] at hIH ⊢
              linarith
          _ = ((k : ℝ) + L_k) * ‖z₁ - z₂‖ := by ring
      have hRem_eq :
          formalNsmulRem a b (k + 1) z₁ - formalNsmulRem a b (k + 1) z₂ =
            (formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂) +
              (formalAddErr a b z₁ (formalNsmul a b k z₁) -
                formalAddErr a b z₂ (formalNsmul a b k z₂)) := by
        simp only [formalNsmulRem, formalNsmul, formalAdd, Nat.cast_add, Nat.cast_one]
        set e₁ := formalAddErr a b z₁ (formalNsmul a b k z₁)
        set e₂ := formalAddErr a b z₂ (formalNsmul a b k z₂)
        set f₁ := formalNsmul a b k z₁
        set f₂ := formalNsmul a b k z₂
        clear_value e₁ e₂ f₁ f₂
        ring
      have hk1_le_m : (1 : ℝ) + (k : ℝ) ≤ (m : ℝ) := by
        have hk_cast : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk_succ_le
        linarith
      calc ‖formalNsmulRem a b (k + 1) z₁ - formalNsmulRem a b (k + 1) z₂‖
          ≤ ‖formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂‖ +
              ‖formalAddErr a b z₁ (formalNsmul a b k z₁) -
                formalAddErr a b z₂ (formalNsmul a b k z₂)‖ := by
            rw [hRem_eq]; exact norm_add_le _ _
        _ ≤ L_k * ‖z₁ - z₂‖ + η * (‖z₁ - z₂‖ + ((k : ℝ) + L_k) * ‖z₁ - z₂‖) := by
            have herr' :
                ‖formalAddErr a b z₁ (formalNsmul a b k z₁) -
                  formalAddErr a b z₂ (formalNsmul a b k z₂)‖ ≤
                  η * (‖z₁ - z₂‖ + ((k : ℝ) + L_k) * ‖z₁ - z₂‖) := by
              refine le_trans herr ?_
              exact mul_le_mul_of_nonneg_left (by linarith) hη_nn
            dsimp [L_k, η, R] at hIH ⊢
            linarith
        _ = (L_k * (1 + η) + ((1 : ℝ) + (k : ℝ)) * η) * ‖z₁ - z₂‖ := by ring
        _ ≤ (L_k * 2 + (m : ℝ) * η) * ‖z₁ - z₂‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have h1 : L_k * (1 + η) ≤ L_k * 2 :=
              mul_le_mul_of_nonneg_left (by dsimp [η, R]; linarith) hLk_nn
            have h2 : ((1 : ℝ) + (k : ℝ)) * η ≤ (m : ℝ) * η :=
              mul_le_mul_of_nonneg_right hk1_le_m hη_nn
            linarith
        _ = ((2 : ℝ) ^ (k + 1) - 1) * (m : ℝ) * η * ‖z₁ - z₂‖ := by
            dsimp [L_k]; rw [pow_succ]; ring

/-- **Uniform Banach-Contraction Formal-Group `[m]`-Divisibility Near `0`**:
Over ANY complete normed field `K` of characteristic `0` (`ℝ`, `ℚ_[p]`, etc.), for every short
Weierstrass curve `shortWeierstrassCurve a b` and every `m > 0`, there exists `η_m > 0`
(`η_m ≤ formalWRadius a b`) such that every affine point `Point.some x y hns` with `y ≠ 0`,
`‖1 / y‖ ≤ η_m`, and `‖x / y‖ ≤ η_m` lies in `m • (shortWeierstrassCurve a b).toAffine.Point`. -/
theorem exists_formalNsmul_neighborhood {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b : K) {m : ℕ} (hm : 0 < m) :
    ∃ η : ℝ, 0 < η ∧ η ≤ formalWRadius a b ∧
      ∀ (x y : K) (hns : (shortWeierstrassCurve a b).toAffine.Nonsingular x y),
        y ≠ 0 → ‖1 / y‖ ≤ η → ‖x / y‖ ≤ η →
          ∃ S : (shortWeierstrassCurve a b).toAffine.Point,
            m • S = Point.some x y hns := by
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hμ_pos : 0 < ‖(m : K)‖ := norm_pos_iff.mpr hm_ne
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hM_pos := formalScale_pos a b
  have hrad_pos := formalAddRadius_pos a b
  let δ₁ := formalAddRadius a b / (3 : ℝ) ^ m
  let δ₂ := ‖(m : K)‖ / (48 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b)
  let δ₃ := 1 / (48 * (3 : ℝ) ^ m * formalScale a b)
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hδ₃_pos : 0 < δ₃ := by dsimp [δ₃]; positivity
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  have hδ_le_1 : δ ≤ δ₁ := min_le_left _ _
  have hδ_le_2 : δ ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_3 : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hR_le : (3 : ℝ) ^ m * δ ≤ formalAddRadius a b := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    calc (3 : ℝ) ^ m * δ ≤ (3 : ℝ) ^ m * δ₁ := mul_le_mul_of_nonneg_left hδ_le_1 h3pos.le
      _ = formalAddRadius a b := mul_div_cancel₀ _ h3pos.ne'
  have hη_bound : 24 * formalScale a b * ((3 : ℝ) ^ m * δ) ≤ 1 := by
    have hden_pos : (0 : ℝ) < 48 * (3 : ℝ) ^ m * formalScale a b := by positivity
    calc 24 * formalScale a b * ((3 : ℝ) ^ m * δ)
        = (24 * (3 : ℝ) ^ m * formalScale a b) * δ := by ring
      _ ≤ (24 * (3 : ℝ) ^ m * formalScale a b) * δ₃ :=
          mul_le_mul_of_nonneg_left hδ_le_3 (by positivity)
      _ = (24 * (3 : ℝ) ^ m * formalScale a b) /
            (48 * (3 : ℝ) ^ m * formalScale a b) := by dsimp [δ₃]; ring
      _ ≤ 1 := by rw [div_le_one hden_pos]; linarith
  have hLip_m :
      ((2 : ℝ) ^ m - 1) * (m : ℝ) * (24 * formalScale a b * ((3 : ℝ) ^ m * δ)) ≤
        ‖(m : K)‖ / 2 := by
    have h6eq : (2 : ℝ) ^ m * (3 : ℝ) ^ m = (6 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    have h2m_sub : (2 : ℝ) ^ m - 1 ≤ (2 : ℝ) ^ m := by linarith
    have hden_pos : (0 : ℝ) < 48 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b := by positivity
    calc ((2 : ℝ) ^ m - 1) * (m : ℝ) * (24 * formalScale a b * ((3 : ℝ) ^ m * δ))
        ≤ (2 : ℝ) ^ m * (m : ℝ) * (24 * formalScale a b * ((3 : ℝ) ^ m * δ)) := by
          gcongr
      _ = (24 * ((2 : ℝ) ^ m * (3 : ℝ) ^ m) * (m : ℝ) * formalScale a b) * δ := by ring
      _ = (24 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b) * δ := by rw [h6eq]
      _ ≤ (24 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b) * δ₂ :=
          mul_le_mul_of_nonneg_left hδ_le_2 (by positivity)
      _ = ‖(m : K)‖ * ((24 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b) /
            (48 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b)) := by dsimp [δ₂]; ring
      _ ≤ ‖(m : K)‖ * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hμ_pos.le
          rw [div_le_iff₀ hden_pos]
          linarith
      _ = ‖(m : K)‖ / 2 := by ring
  let η := min (formalWRadius a b) ((‖(m : K)‖ / 2) * δ)
  have hη_pos : 0 < η := lt_min (formalWRadius_pos a b) (by positivity)
  have hη_rw : η ≤ formalWRadius a b := min_le_left _ _
  have hη_target : η ≤ (‖(m : K)‖ / 2) * δ := min_le_right _ _
  refine ⟨η, hη_pos, hη_rw, ?_⟩
  intro x y hns hy hw_η hz_η
  have hw_rw : ‖1 / y‖ ≤ formalWRadius a b := le_trans hw_η hη_rw
  have hz_rw : ‖x / y‖ ≤ formalWRadius a b := le_trans hz_η hη_rw
  have hpt_target : formalPt a b (-x / y) = Point.some x y hns :=
    formalPt_neg_div_of_some a b x y hns hy hw_rw hz_rw
  let z_t := -x / y
  have hzt_norm : ‖z_t‖ ≤ (‖(m : K)‖ / 2) * δ := by
    have h1 : z_t = -(x / y) := neg_div y x
    rw [h1, norm_neg]
    exact le_trans hz_η hη_target
  let g : K → K := fun z ↦ (z_t - formalNsmulRem a b m z) / (m : K)
  have hrem_lip : ∀ z₁ z₂ : K, ‖z₁‖ ≤ δ → ‖z₂‖ ≤ δ →
      ‖formalNsmulRem a b m z₁ - formalNsmulRem a b m z₂‖ ≤
        (‖(m : K)‖ / 2) * ‖z₁ - z₂‖ := by
    intro z₁ z₂ hz₁ hz₂
    exact le_trans
      (norm_formalNsmulRem_sub_le a b m hδ_pos.le hR_le hη_bound m le_rfl z₁ z₂ hz₁ hz₂)
      (mul_le_mul_of_nonneg_right hLip_m (norm_nonneg _))
  have hlip_g : ∀ z₁ z₂ : K, ‖z₁ - 0‖ ≤ δ → ‖z₂ - 0‖ ≤ δ →
      ‖g z₁ - g z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ z₂ hz₁ hz₂
    rw [sub_zero] at hz₁ hz₂
    have hEq : g z₁ - g z₂ = (formalNsmulRem a b m z₂ - formalNsmulRem a b m z₁) / (m : K) := by
      dsimp [g]; field_simp [hm_ne]; ring
    rw [hEq, norm_div, norm_sub_rev, div_le_iff₀ hμ_pos]
    have hl := hrem_lip z₁ z₂ hz₁ hz₂
    linarith
  have hmap_g : ∀ z : K, ‖z - 0‖ ≤ δ → ‖g z - 0‖ ≤ δ := by
    intro z hz
    rw [sub_zero] at hz ⊢
    have hrem0 : ‖formalNsmulRem a b m z‖ ≤ (‖(m : K)‖ / 2) * δ := by
      have hl0 := hrem_lip z 0 hz (by simpa using hδ_pos.le)
      rw [formalNsmulRem_zero_right, sub_zero, sub_zero] at hl0
      exact le_trans hl0 (mul_le_mul_of_nonneg_left hz (by positivity))
    dsimp [g]
    rw [norm_div, div_le_iff₀ hμ_pos]
    have htri : ‖z_t - formalNsmulRem a b m z‖ ≤ ‖z_t‖ + ‖formalNsmulRem a b m z‖ :=
      norm_sub_le _ _
    linarith
  obtain ⟨z_star, ⟨hz_star_ball, hz_star_fp⟩, _⟩ :=
    existsUnique_fixedPoint_on_closedBall (0 : K) hδ_pos.le (by norm_num) (by norm_num)
      g hmap_g hlip_g
  rw [sub_zero] at hz_star_ball
  have hfm_eq : formalNsmul a b m z_star = z_t := by
    have hmul : (z_t - formalNsmulRem a b m z_star) = z_star * (m : K) :=
      (div_eq_iff hm_ne).mp hz_star_fp
    unfold formalNsmulRem at hmul
    linear_combination -hmul
  have hpt_nsmul := (formalNsmul_norm_and_pt a b hδ_pos.le m hR_le z_star hz_star_ball).2
  refine ⟨formalPt a b z_star, ?_⟩
  rw [← hpt_nsmul, hfm_eq, hpt_target]

end FormalGroupBanachDivisibility

/-! ## Section 4: Local `ℚ̄`-Point Density Modulo `m • W(ℚ_v)` and Kummer Quotient Isomorphism -/

section LocalAlgebraicPointDensityAndKummerIsomorphism

private theorem isAlgebraic_rat_congr {K : Type*} [CommRing K]
    (alg₁ alg₂ : Algebra ℚ K) (x : K) :
    @IsAlgebraic ℚ K _ _ alg₁ x ↔ @IsAlgebraic ℚ K _ _ alg₂ x := by
  have hmap : @algebraMap ℚ K _ _ alg₁ = @algebraMap ℚ K _ _ alg₂ :=
    RingHom.ext_rat _ _
  simp only [IsAlgebraic, Polynomial.aeval_def, hmap]

private theorem affinePointEquivOfEq_some {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂)
    (x y : F) (hns : W₁.Nonsingular x y) :
    affinePointEquivOfEq h (Point.some x y hns) = Point.some x y (h ▸ hns) := by
  subst h
  rfl

/-- Uniform Banach square-root lifting near any nonzero `y₀` in a complete normed field `K` of
characteristic `0`: for every `ε > 0`, there exists `δ > 0` such that every `u ∈ K` with
`‖u - y₀ ^ 2‖ ≤ δ` admits `y ∈ K` satisfying `y ^ 2 = u` and `‖y - y₀‖ < ε`. -/
theorem exists_banach_sqrt_near {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    {y₀ : K} (hy₀ : y₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u : K, ‖u - y₀ ^ 2‖ ≤ δ → ∃ y : K, y ^ 2 = u ∧ ‖y - y₀‖ < ε := by
  have h2y₀_ne : (2 : K) * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy₀
  let μ := ‖(2 : K) * y₀‖
  have hμ_pos : 0 < μ := norm_pos_iff.mpr h2y₀_ne
  let r := min (ε / 2) (μ / 4)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by positivity)
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hr_μ : 2 * r ≤ μ / 2 := by
    have h1 : r ≤ μ / 4 := min_le_right _ _
    linarith
  let δ := (μ * r) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro u hu
  let g : K → K := fun y ↦ y - (y ^ 2 - u) / ((2 : K) * y₀)
  have hlip : ∀ y₁ y₂ : K, ‖y₁ - y₀‖ ≤ r → ‖y₂ - y₀‖ ≤ r →
      ‖g y₁ - g y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro y₁ y₂ hy₁ hy₂
    have hEq : g y₁ - g y₂ = -((y₁ - y₂) * ((y₁ - y₀) + (y₂ - y₀))) / ((2 : K) * y₀) := by
      dsimp [g]; field_simp [h2y₀_ne]; ring
    rw [hEq, norm_div, norm_neg, norm_mul]
    change (‖y₁ - y₂‖ * ‖(y₁ - y₀) + (y₂ - y₀)‖) / μ ≤ (1 / 2) * ‖y₁ - y₂‖
    rw [div_le_iff₀ hμ_pos]
    have hsum : ‖(y₁ - y₀) + (y₂ - y₀)‖ ≤ μ / 2 := by
      calc ‖(y₁ - y₀) + (y₂ - y₀)‖ ≤ ‖y₁ - y₀‖ + ‖y₂ - y₀‖ := norm_add_le _ _
        _ ≤ 2 * r := by linarith
        _ ≤ μ / 2 := hr_μ
    calc ‖y₁ - y₂‖ * ‖(y₁ - y₀) + (y₂ - y₀)‖
        ≤ ‖y₁ - y₂‖ * (μ / 2) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = (1 / 2) * ‖y₁ - y₂‖ * μ := by ring
  have hg₀ : ‖g y₀ - y₀‖ ≤ r / 2 := by
    have hEq : g y₀ - y₀ = (u - y₀ ^ 2) / ((2 : K) * y₀) := by
      dsimp [g]; field_simp [h2y₀_ne]; ring
    rw [hEq, norm_div]
    change ‖u - y₀ ^ 2‖ / μ ≤ r / 2
    rw [div_le_iff₀ hμ_pos]
    dsimp [δ] at hu
    linarith
  have hmap : ∀ y : K, ‖y - y₀‖ ≤ r → ‖g y - y₀‖ ≤ r := by
    intro y hy
    have hl0 := hlip y y₀ hy (by simpa using hr_pos.le)
    have hEq : g y - y₀ = (g y - g y₀) + (g y₀ - y₀) := by ring
    calc ‖g y - y₀‖ ≤ ‖g y - g y₀‖ + ‖g y₀ - y₀‖ := by rw [hEq]; exact norm_add_le _ _
      _ ≤ (1 / 2) * ‖y - y₀‖ + r / 2 := by linarith
      _ ≤ r := by linarith
  obtain ⟨y, ⟨hy_ball, hy_fp⟩, _⟩ :=
    existsUnique_fixedPoint_on_closedBall y₀ hr_pos.le (by norm_num) (by norm_num)
      g hmap hlip
  refine ⟨y, ?_, lt_of_le_of_lt hy_ball hr_lt_ε⟩
  have hdiv0 : (y ^ 2 - u) / ((2 : K) * y₀) = 0 := by
    dsimp [g] at hy_fp
    linear_combination -hy_fp
  have hnum0 : y ^ 2 - u = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right h2y₀_ne
  exact sub_eq_zero.mp hnum0

/-- Punctured rational density in any `NontriviallyNormedField K` (`[CharZero K]`) in which
`Rat.cast : ℚ → K` has dense range: every `x₀ ∈ K` and `ε > 0` admits `q : ℚ` with
`(q : K) ≠ x₀` and `‖(q : K) - x₀‖ < ε`. -/
theorem exists_rat_approx_ne_of_denseRange {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (hdense : DenseRange (Rat.cast : ℚ → K)) (x₀ : K) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, (q : K) ≠ x₀ ∧ ‖(q : K) - x₀‖ < ε := by
  obtain ⟨z₁, hz₁⟩ := NontriviallyNormedField.non_trivial (α := K)
  let z₀ : K := z₁⁻¹
  have hz₀_norm : ‖z₀‖ = ‖z₁‖⁻¹ := norm_inv z₁
  have hz₀_pos : 0 < ‖z₀‖ := by
    have hz₁_pos : 0 < ‖z₁‖ := lt_trans zero_lt_one hz₁
    rw [hz₀_norm]; positivity
  have hz₀_lt_one : ‖z₀‖ < 1 := by
    rw [hz₀_norm, inv_lt_one_iff₀]
    exact Or.inr hz₁
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) hz₀_lt_one
  let w : K := z₀ ^ n
  have hw_norm : ‖w‖ = ‖z₀‖ ^ n := norm_pow z₀ n
  have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; exact pow_pos hz₀_pos n
  have hw_lt : ‖w‖ < ε / 2 := by rwa [hw_norm]
  have hball_nhds : Metric.ball (x₀ + w) (‖w‖ / 2) ∈ 𝓝 (x₀ + w) :=
    Metric.ball_mem_nhds (x₀ + w) (half_pos hw_pos)
  obtain ⟨q, hq_mem⟩ := hdense.mem_nhds hball_nhds
  rw [Metric.mem_ball, dist_eq_norm] at hq_mem
  refine ⟨q, ?_, ?_⟩
  · intro hqx
    rw [hqx] at hq_mem
    have h1 : x₀ - (x₀ + w) = -w := by ring
    rw [h1, norm_neg] at hq_mem
    linarith
  · have h1 : (q : K) - x₀ = ((q : K) - (x₀ + w)) + w := by ring
    calc ‖(q : K) - x₀‖ ≤ ‖(q : K) - (x₀ + w)‖ + ‖w‖ := by rw [h1]; exact norm_add_le _ _
      _ < ‖w‖ / 2 + ‖w‖ := by linarith
      _ < ε := by linarith

/-- Every point `P ∈ E(K)` on `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` over a complete normed
characteristic-`0` field `K` admitting punctured rational density is congruent modulo `m • E(K)`
(`m > 0`) to a point `Q ∈ E(K)` whose coordinates are algebraic over `ℚ`. -/
theorem exists_alg_point_mod_nsmul_short {K : Type*} [NormedField K] [CompleteSpace K]
    [CharZero K] [Algebra ℚ K] (A B : ℤ) {m : ℕ} (hm : 0 < m)
    (hdense : ∀ (x₀ : K) (ε : ℝ), 0 < ε →
      ∃ q : ℚ, algebraMap ℚ K q ≠ x₀ ∧ ‖algebraMap ℚ K q - x₀‖ < ε)
    (P : ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange K).Point) :
    ∃ Q : ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange K).Point,
      (match Q with
       | 0 => True
       | Point.some x y _ => IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y) ∧
      Q - P ∈ nsmulImageSubgroup
        ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.baseChange K).Point m := by
  let E_Q := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let a : K := (A : K)
  let b : K := (B : K)
  have halg_eq : ∀ q : ℚ, algebraMap ℚ K q = (q : K) := fun q ↦
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ K) (Rat.castHom K)) q
  have hW_eq : E_Q.toAffine.baseChange K = (shortWeierstrassCurve a b).toAffine := by
    ext <;> simp [E_Q, a, b, shortWeierstrassCurve, halg_eq]
  let e_aff : (E_Q.toAffine.baseChange K).Point ≃+ (shortWeierstrassCurve a b).toAffine.Point :=
    affinePointEquivOfEq hW_eq
  rcases P with _ | ⟨x₀, y₀, hns₀⟩
  · refine ⟨0, trivial, ⟨0, ?_⟩⟩
    change m • (0 : (E_Q.toAffine.baseChange K).Point) =
      (0 : (E_Q.toAffine.baseChange K).Point) - (0 : (E_Q.toAffine.baseChange K).Point)
    rw [nsmul_zero, sub_self]
  · have hy₀_eq : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := by
      have heq := hns₀.1
      simp only [shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        WeierstrassCurve.Affine.baseChange, WeierstrassCurve.Affine.Equation,
        WeierstrassCurve.Affine.polynomial, evalEval_add, evalEval_sub, evalEval_mul,
        evalEval_pow, evalEval_C, evalEval_X, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        halg_eq, Rat.cast_zero, Rat.cast_intCast] at heq
      dsimp [a, b]
      linear_combination heq
    by_cases hy₀0 : y₀ = 0
    · -- 2-torsion point: x₀^3 + A x₀ + B = 0, so x₀ and y₀ = 0 are ALREADY algebraic over ℚ!
      have hx₀_alg : IsAlgebraic ℚ x₀ := by
        let p_cub : Polynomial ℚ :=
          Polynomial.X ^ 3 + Polynomial.C (A : ℚ) * Polynomial.X + Polynomial.C (B : ℚ)
        have hp_monic : p_cub.Monic := by
          have hdeg :
              (Polynomial.C (A : ℚ) * Polynomial.X + Polynomial.C (B : ℚ)).degree <
                (Polynomial.X ^ 3 : Polynomial ℚ).degree := by
            rw [Polynomial.degree_X_pow]
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
            · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
          have h1 : p_cub = Polynomial.X ^ 3 +
              (Polynomial.C (A : ℚ) * Polynomial.X + Polynomial.C (B : ℚ)) := by
            dsimp [p_cub]; ring
          rw [h1]
          exact (Polynomial.monic_X_pow 3).add_of_left hdeg
        refine ⟨p_cub, hp_monic.ne_zero, ?_⟩
        dsimp [p_cub]
        simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, halg_eq,
          Rat.cast_intCast]
        rw [hy₀0] at hy₀_eq
        dsimp [a, b] at hy₀_eq
        linear_combination -hy₀_eq
      have hy₀_alg : IsAlgebraic ℚ y₀ := by
        rw [hy₀0]
        exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp⟩
      refine ⟨Point.some x₀ y₀ hns₀, ⟨hx₀_alg, hy₀_alg⟩, ⟨0, ?_⟩⟩
      change m • (0 : (E_Q.toAffine.baseChange K).Point) = _
      rw [nsmul_zero, sub_self]
    · -- Non-2-torsion point y₀ ≠ 0: rational x near x₀, Banach y near y₀, chord R = Q - P near 0
      obtain ⟨η, hη_pos, _, hη_div⟩ := exists_formalNsmul_neighborhood a b hm
      have h2y₀_ne : (2 : K) * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy₀0
      let μ₂ := ‖(2 : K) * y₀‖
      have hμ₂_pos : 0 < μ₂ := norm_pos_iff.mpr h2y₀_ne
      have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀0
      let ε_y := min (‖y₀‖ / 2) (μ₂ / 2)
      have hε_y_pos : 0 < ε_y := lt_min (half_pos hy₀_pos) (half_pos hμ₂_pos)
      obtain ⟨δ_sqrt, hδ_sqrt_pos, hsqrt⟩ := exists_banach_sqrt_near hy₀0 hε_y_pos
      let C_x : ℝ := 3 * (‖x₀‖ + 1) + 1
      let C_y : ℝ := ‖y₀‖ + μ₂ + 1
      let C_f : ℝ := 3 * (‖x₀‖ + 1) ^ 2 + ‖a‖ + 1
      have hCx_pos : 0 < C_x := by dsimp [C_x]; positivity
      have hCy_pos : 0 < C_y := by dsimp [C_y]; positivity
      have hCf_pos : 0 < C_f := by dsimp [C_f]; positivity
      let u_max : ℝ := min 1 (min (1 / (4 * C_x)) (min (1 / (4 * C_y)) (η / 4)))
      have hu_max_pos : 0 < u_max :=
        lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
      let δ_x : ℝ := min 1 (min (δ_sqrt / C_f) ((μ₂ / 2) * u_max))
      have hδ_x_pos : 0 < δ_x :=
        lt_min zero_lt_one (lt_min (by positivity) (by positivity))
      obtain ⟨q, hq_ne, hq_dist⟩ := hdense x₀ δ_x hδ_x_pos
      let x : K := algebraMap ℚ K q
      have hx_ne : x ≠ x₀ := hq_ne
      have hx_le_1 : ‖x - x₀‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hq_dist (min_le_left _ _))
      have hx_le_cf : ‖x - x₀‖ ≤ δ_sqrt / C_f :=
        le_of_lt (lt_of_lt_of_le hq_dist (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hx_le_umax : ‖x - x₀‖ ≤ (μ₂ / 2) * u_max :=
        le_of_lt (lt_of_lt_of_le hq_dist (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have h1 : x = (x - x₀) + x₀ := by ring
        calc ‖x‖ = ‖(x - x₀) + x₀‖ := congrArg norm h1
          _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + 1 := by linarith
      have hfx_diff : ‖(x ^ 3 + a * x + b) - y₀ ^ 2‖ ≤ δ_sqrt := by
        have hEq : (x ^ 3 + a * x + b) - y₀ ^ 2 =
            (x - x₀) * (x ^ 2 + x * x₀ + x₀ ^ 2 + a) := by
          rw [hy₀_eq]; ring
        have hfac : ‖x ^ 2 + x * x₀ + x₀ ^ 2 + a‖ ≤ C_f := by
          have hx0_le : ‖x₀‖ ≤ ‖x₀‖ + 1 := by linarith
          calc ‖x ^ 2 + x * x₀ + x₀ ^ 2 + a‖
              ≤ ‖x ^ 2 + x * x₀ + x₀ ^ 2‖ + ‖a‖ := norm_add_le _ _
            _ ≤ (‖x ^ 2 + x * x₀‖ + ‖x₀ ^ 2‖) + ‖a‖ := by gcongr; exact norm_add_le _ _
            _ ≤ (‖x ^ 2‖ + ‖x * x₀‖ + ‖x₀ ^ 2‖) + ‖a‖ := by gcongr; exact norm_add_le _ _
            _ = ‖x‖ ^ 2 + ‖x‖ * ‖x₀‖ + ‖x₀‖ ^ 2 + ‖a‖ := by
                rw [norm_pow, norm_mul, norm_pow]
            _ ≤ (‖x₀‖ + 1) ^ 2 + (‖x₀‖ + 1) * (‖x₀‖ + 1) + (‖x₀‖ + 1) ^ 2 + ‖a‖ := by gcongr
            _ ≤ C_f := by dsimp [C_f]; linarith
        rw [hEq, norm_mul]
        calc ‖x - x₀‖ * ‖x ^ 2 + x * x₀ + x₀ ^ 2 + a‖
            ≤ (δ_sqrt / C_f) * C_f :=
              mul_le_mul hx_le_cf hfac (norm_nonneg _) (by positivity)
          _ = δ_sqrt := div_mul_cancel₀ _ hCf_pos.ne'
      obtain ⟨y, hy_sq, hy_near⟩ := hsqrt (x ^ 3 + a * x + b) hfx_diff
      have hy_near_y0 : ‖y - y₀‖ < ‖y₀‖ / 2 := lt_of_lt_of_le hy_near (min_le_left _ _)
      have hy_near_μ2 : ‖y - y₀‖ < μ₂ / 2 := lt_of_lt_of_le hy_near (min_le_right _ _)
      have hy_ne : y ≠ 0 := by
        intro hy0
        rw [hy0, zero_sub, norm_neg] at hy_near_y0
        linarith
      have hy_sum_ge : μ₂ / 2 ≤ ‖y + y₀‖ := by
        have hEq : (2 : K) * y₀ = (y + y₀) - (y - y₀) := by ring
        have htri : μ₂ ≤ ‖y + y₀‖ + ‖y - y₀‖ := by
          dsimp [μ₂]; rw [hEq]; exact norm_sub_le _ _
        linarith
      have hy_sum_pos : 0 < ‖y + y₀‖ := lt_of_lt_of_le (half_pos hμ₂_pos) hy_sum_ge
      have hy_sum_ne : y + y₀ ≠ 0 := norm_ne_zero_iff.mp hy_sum_pos.ne'
      have hns_short_Q : (shortWeierstrassCurve a b).toAffine.Nonsingular x y :=
        shortWeierstrassCurve_nonsingular_of_y_ne_zero a b x y hy_sq hy_ne
      have hns_Q : (E_Q.toAffine.baseChange K).Nonsingular x y := hW_eq ▸ hns_short_Q
      have hx_alg : IsAlgebraic ℚ x :=
        ⟨Polynomial.X - Polynomial.C q, Polynomial.X_sub_C_ne_zero q, by simp [x]⟩
      have hy_alg : IsAlgebraic ℚ y := by
        let rq : ℚ := q ^ 3 + (A : ℚ) * q + (B : ℚ)
        refine ⟨Polynomial.X ^ 2 - Polynomial.C rq,
          (Polynomial.monic_X_pow_sub_C rq (by norm_num)).ne_zero, ?_⟩
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        have hrq : algebraMap ℚ K rq = x ^ 3 + a * x + b := by
          dsimp [rq, x, a, b]
          rw [halg_eq, halg_eq]
          push_cast
          rfl
        rw [hrq, hy_sq, sub_self]
      have hns_short_P : (shortWeierstrassCurve a b).toAffine.Nonsingular x₀ y₀ :=
        hW_eq ▸ hns₀
      have hns_short_negP : (shortWeierstrassCurve a b).toAffine.Nonsingular x₀ (-y₀) :=
        shortWeierstrassCurve_nonsingular_of_y_ne_zero a b x₀ (-y₀)
          (by rw [neg_sq]; exact hy₀_eq) (neg_ne_zero.mpr hy₀0)
      have hneg_P :
          -(Point.some x₀ y₀ hns_short_P : (shortWeierstrassCurve a b).toAffine.Point) =
            Point.some x₀ (-y₀) hns_short_negP := by
        apply neg_eq_of_add_eq_zero_right
        refine Point.add_of_Y_eq rfl ?_
        unfold WeierstrassCurve.Affine.negY
        simp [shortWeierstrassCurve]
      let u : K := (x - x₀) / (y + y₀)
      have hu_ne : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx_ne) hy_sum_ne
      have hu_le : ‖u‖ ≤ u_max := by
        dsimp [u]
        rw [norm_div, div_le_iff₀ hy_sum_pos]
        have hm : u_max * (μ₂ / 2) ≤ u_max * ‖y + y₀‖ :=
          mul_le_mul_of_nonneg_left hy_sum_ge hu_max_pos.le
        linarith
      have hu_le_1 : ‖u‖ ≤ 1 := le_trans hu_le (min_le_left _ _)
      have hu_le_cx : ‖u‖ ≤ 1 / (4 * C_x) :=
        le_trans hu_le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hu_le_cy : ‖u‖ ≤ 1 / (4 * C_y) :=
        le_trans hu_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hu_le_η : ‖u‖ ≤ η / 4 :=
        le_trans hu_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      let m_d : K := (y + y₀) / (x - x₀)
      let x₃ : K := m_d ^ 2 - x - x₀
      let y₃ : K := -m_d * (x₃ - x) - y
      have hdiff_pt : ∃ hns₃,
          (Point.some x y hns_short_Q - Point.some x₀ y₀ hns_short_P :
            (shortWeierstrassCurve a b).toAffine.Point) =
          Point.some x₃ y₃ hns₃ := by
        rw [sub_eq_add_neg, hneg_P]
        have hsl : (shortWeierstrassCurve a b).toAffine.slope x x₀ y (-y₀) = m_d := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
          dsimp [m_d]; ring
        have haX : (shortWeierstrassCurve a b).toAffine.addX x x₀ m_d = x₃ := by
          unfold WeierstrassCurve.Affine.addX
          simp only [shortWeierstrassCurve, zero_mul]
          dsimp [x₃]; ring
        have haY : (shortWeierstrassCurve a b).toAffine.addY x x₀ y m_d = y₃ := by
          unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY
            WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.addX
          simp only [shortWeierstrassCurve, zero_mul]
          dsimp [y₃, x₃]; ring
        have hadd_pt :=
          Point.add_of_X_ne (W := (shortWeierstrassCurve a b).toAffine)
            (h₁ := hns_short_Q) (h₂ := hns_short_negP) hx_ne
        rcases hsum :
            (Point.some x y hns_short_Q + Point.some x₀ (-y₀) hns_short_negP :
              (shortWeierstrassCurve a b).toAffine.Point) with _ | ⟨xs, ys, hns_s⟩
        · rw [hsum] at hadd_pt
          exact nomatch hadd_pt
        · rw [hsum, Point.some.injEq] at hadd_pt
          have hx_eq3 : xs = x₃ := by rw [hadd_pt.1, hsl, haX]
          have hy_eq3 : ys = y₃ := by rw [hadd_pt.2, hsl, haY]
          have hns₃ : (shortWeierstrassCurve a b).toAffine.Nonsingular x₃ y₃ := by
            rwa [← hx_eq3, ← hy_eq3]
          refine ⟨hns₃, ?_⟩
          rw [Point.some.injEq]
          exact ⟨hx_eq3, hy_eq3⟩
      obtain ⟨hns₃, hdiff_eq⟩ := hdiff_pt
      let den_y : K := 1 - (2 * x + x₀) * u ^ 2 + y * u ^ 3
      let num_x : K := 1 - (x + x₀) * u ^ 2
      have hmd_u : m_d * u = 1 := by
        dsimp [m_d, u]
        field_simp [sub_ne_zero.mpr hx_ne, hy_sum_ne]
      have hx₃_u : x₃ * u ^ 2 = num_x := by
        dsimp [x₃, num_x]
        calc (m_d ^ 2 - x - x₀) * u ^ 2 = (m_d * u) ^ 2 - (x + x₀) * u ^ 2 := by ring
          _ = 1 - (x + x₀) * u ^ 2 := by rw [hmd_u]; ring
      have hy₃_u : y₃ * u ^ 3 = -den_y := by
        dsimp [y₃, den_y]
        calc (-m_d * (x₃ - x) - y) * u ^ 3
            = -(m_d * u) * (x₃ * u ^ 2 - x * u ^ 2) - y * u ^ 3 := by ring
          _ = -1 * (num_x - x * u ^ 2) - y * u ^ 3 := by rw [hmd_u, hx₃_u]
          _ = -(1 - (2 * x + x₀) * u ^ 2 + y * u ^ 3) := by dsimp [num_x]; ring
      have h2x_le : ‖2 * x + x₀‖ ≤ C_x := by
        have h2norm : ‖(2 : K)‖ ≤ 2 := by
          simpa [one_add_one_eq_two] using norm_add_le (1 : K) 1
        calc ‖2 * x + x₀‖ ≤ ‖(2 : K) * x‖ + ‖x₀‖ := norm_add_le _ _
          _ = ‖(2 : K)‖ * ‖x‖ + ‖x₀‖ := by rw [norm_mul]
          _ ≤ 2 * (‖x₀‖ + 1) + ‖x₀‖ := by
              have hm := mul_le_mul h2norm hx_norm (norm_nonneg x) (by norm_num)
              linarith
          _ ≤ C_x := by dsimp [C_x]; linarith
      have hxx_le : ‖x + x₀‖ ≤ C_x := by
        calc ‖x + x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ C_x := by dsimp [C_x]; linarith [norm_nonneg x₀]
      have hy_le : ‖y‖ ≤ C_y := by
        have h1 : y = (y - y₀) + y₀ := by ring
        calc ‖y‖ = ‖(y - y₀) + y₀‖ := congrArg norm h1
          _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
          _ ≤ C_y := by dsimp [C_y]; linarith [hμ₂_pos]
      have hu2_le_u : ‖u‖ ^ 2 ≤ ‖u‖ := by
        rw [sq]
        exact le_trans (mul_le_mul_of_nonneg_left hu_le_1 (norm_nonneg u)) (mul_one ‖u‖).le
      have hu3_le_u : ‖u‖ ^ 3 ≤ ‖u‖ := by
        calc ‖u‖ ^ 3 = ‖u‖ ^ 2 * ‖u‖ := by ring
          _ ≤ ‖u‖ * 1 := mul_le_mul hu2_le_u hu_le_1 (norm_nonneg u) (norm_nonneg u)
          _ = ‖u‖ := mul_one _
      have hden_y_ge : (1 / 2 : ℝ) ≤ ‖den_y‖ := by
        have hsub : ‖1 - den_y‖ ≤ 1 / 2 := by
          have hEq : 1 - den_y = (2 * x + x₀) * u ^ 2 - y * u ^ 3 := by dsimp [den_y]; ring
          have ht1 : ‖(2 * x + x₀) * u ^ 2‖ ≤ 1 / 4 := by
            rw [norm_mul, norm_pow]
            calc ‖2 * x + x₀‖ * ‖u‖ ^ 2 ≤ C_x * ‖u‖ :=
                  mul_le_mul h2x_le hu2_le_u (sq_nonneg _) hCx_pos.le
              _ ≤ C_x * (1 / (4 * C_x)) := mul_le_mul_of_nonneg_left hu_le_cx hCx_pos.le
              _ = 1 / 4 := by field_simp [hCx_pos.ne']
          have ht2 : ‖y * u ^ 3‖ ≤ 1 / 4 := by
            rw [norm_mul, norm_pow]
            calc ‖y‖ * ‖u‖ ^ 3 ≤ C_y * ‖u‖ :=
                  mul_le_mul hy_le hu3_le_u (by positivity) hCy_pos.le
              _ ≤ C_y * (1 / (4 * C_y)) := mul_le_mul_of_nonneg_left hu_le_cy hCy_pos.le
              _ = 1 / 4 := by field_simp [hCy_pos.ne']
          rw [hEq]
          calc ‖(2 * x + x₀) * u ^ 2 - y * u ^ 3‖
              ≤ ‖(2 * x + x₀) * u ^ 2‖ + ‖y * u ^ 3‖ := norm_sub_le _ _
            _ ≤ 1 / 2 := by linarith
        have htri : ‖(1 : K)‖ ≤ ‖1 - den_y‖ + ‖den_y‖ := by
          simpa using norm_add_le (1 - den_y) den_y
        rw [norm_one] at htri
        linarith
      have hden_y_pos : 0 < ‖den_y‖ := lt_of_lt_of_le (by norm_num) hden_y_ge
      have hden_y_ne : den_y ≠ 0 := norm_ne_zero_iff.mp hden_y_pos.ne'
      have hy₃_ne : y₃ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hy₃_u
        exact hden_y_ne (neg_eq_zero.mp hy₃_u.symm)
      have hnum_x_le : ‖num_x‖ ≤ 2 := by
        have ht : ‖(x + x₀) * u ^ 2‖ ≤ 1 := by
          rw [norm_mul, norm_pow]
          calc ‖x + x₀‖ * ‖u‖ ^ 2 ≤ C_x * ‖u‖ :=
                mul_le_mul hxx_le hu2_le_u (sq_nonneg _) hCx_pos.le
            _ ≤ C_x * (1 / (4 * C_x)) := mul_le_mul_of_nonneg_left hu_le_cx hCx_pos.le
            _ = 1 / 4 := by field_simp [hCx_pos.ne']
            _ ≤ 1 := by norm_num
        calc ‖num_x‖ = ‖(1 : K) - (x + x₀) * u ^ 2‖ := rfl
          _ ≤ ‖(1 : K)‖ + ‖(x + x₀) * u ^ 2‖ := norm_sub_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
      have hw₃_le_η : ‖1 / y₃‖ ≤ η := by
        have hEq : 1 / y₃ = -u ^ 3 / den_y := by
          rw [div_eq_div_iff hy₃_ne hden_y_ne]
          calc 1 * den_y = -(-den_y) := by ring
            _ = -(y₃ * u ^ 3) := by rw [← hy₃_u]
            _ = -u ^ 3 * y₃ := by ring
        rw [hEq, norm_div, norm_neg, norm_pow, div_le_iff₀ hden_y_pos]
        have hm : η * (1 / 2 : ℝ) ≤ η * ‖den_y‖ :=
          mul_le_mul_of_nonneg_left hden_y_ge hη_pos.le
        linarith
      have hz₃_le_η : ‖x₃ / y₃‖ ≤ η := by
        have hEq : x₃ / y₃ = -(u * num_x) / den_y := by
          rw [div_eq_div_iff hy₃_ne hden_y_ne]
          calc x₃ * den_y = -(x₃ * -den_y) := by ring
            _ = -(x₃ * (y₃ * u ^ 3)) := by rw [← hy₃_u]
            _ = -(y₃ * u * (x₃ * u ^ 2)) := by ring
            _ = -(u * num_x) * y₃ := by rw [hx₃_u]; ring
        rw [hEq, norm_div, norm_neg, norm_mul, div_le_iff₀ hden_y_pos]
        have hm1 : ‖u‖ * ‖num_x‖ ≤ (η / 4) * 2 :=
          mul_le_mul hu_le_η hnum_x_le (norm_nonneg _) (by positivity)
        have hm2 : η * (1 / 2 : ℝ) ≤ η * ‖den_y‖ :=
          mul_le_mul_of_nonneg_left hden_y_ge hη_pos.le
        linarith
      obtain ⟨S_short, hS_short⟩ := hη_div x₃ y₃ hns₃ hy₃_ne hw₃_le_η hz₃_le_η
      refine ⟨Point.some x y hns_Q, ⟨hx_alg, hy_alg⟩, ⟨e_aff.symm S_short, ?_⟩⟩
      change m • e_aff.symm S_short = Point.some x y hns_Q - Point.some x₀ y₀ hns₀
      apply e_aff.injective
      rw [map_nsmul, e_aff.apply_symm_apply, hS_short, map_sub]
      have heQ : e_aff (Point.some x y hns_Q) = Point.some x y hns_short_Q :=
        affinePointEquivOfEq_some hW_eq x y hns_Q
      have heP : e_aff (Point.some x₀ y₀ hns₀) = Point.some x₀ y₀ hns_short_P :=
        affinePointEquivOfEq_some hW_eq x₀ y₀ hns₀
      rw [heQ, heP, hdiff_eq]

/-- `VariableChange ℚ` compatibility of `algClosureInvariantsToFieldPointsHom`. -/
theorem baseChangeVariableChange_algClosureInvariantsToFieldPointsHom
    (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K]
    (Qb : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
      (ellipticTopRep (C • W))).ρ.invariants) :
    let Qb_W : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
        (ellipticTopRep W)).ρ.invariants :=
      ⟨ellipticAlgPointsVariableChangeEquiv C W Qb.1, fun σ ↦ by
        have hPσ : ellipticGaloisCLM (C • W)
            (Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ) Qb.1 = Qb.1 := Qb.2 σ
        exact (ellipticAlgPointsVariableChangeEquiv_comm_galois C W _ Qb.1).symm.trans
          (congrArg (ellipticAlgPointsVariableChangeEquiv C W) hPσ)⟩
    baseChangeVariableChangePointEquiv (F := K) C W
        (algClosureInvariantsToFieldPointsHom (C • W) K Qb) =
      algClosureInvariantsToFieldPointsHom W K Qb_W := by
  intro Qb_W
  let ιK : K →ₐ[ℚ] AlgebraicClosure K := fieldToAlgClosureRatAlgHom K
  let jQ := algClosureRatToFieldAlgClosure K
  apply Point.map_injective ιK
  have hlhs := map_baseChangeVariableChangePointEquiv
    (F := K) (K := AlgebraicClosure K) C W ιK
    (algClosureInvariantsToFieldPointsHom (C • W) K Qb)
  have h1 :
      Point.map (W' := (C • W).toAffine) ιK
        (algClosureInvariantsToFieldPointsHom (C • W) K Qb) =
      ellipticAlgPointsMap (C • W) jQ Qb.1 :=
    congrArg Subtype.val
      ((ellipticFieldInvariantsEquiv (C • W) K).apply_symm_apply
        (algClosureInvariantsToFieldInvariantsHom (C • W) K Qb))
  have h2 :
      Point.map (W' := W.toAffine) ιK
        (algClosureInvariantsToFieldPointsHom W K Qb_W) =
      ellipticAlgPointsMap W jQ Qb_W.1 :=
    congrArg Subtype.val
      ((ellipticFieldInvariantsEquiv W K).apply_symm_apply
        (algClosureInvariantsToFieldInvariantsHom W K Qb_W))
  rw [hlhs, h1, h2]
  exact (map_baseChangeVariableChangePointEquiv
    (F := AlgebraicClosure ℚ) (K := AlgebraicClosure K) C W jQ Qb.1).symm

/-- Curve-isomorphism transfer of local `ℚ̄`-point surjectivity modulo `m • W(K)` over any complete
normed characteristic-`0` field `K` admitting punctured rational density. -/
theorem exists_algClosureInvariants_mod_nsmul_of_dense
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (K : Type) [NormedField K] [CompleteSpace K] [CharZero K] [Algebra ℚ K]
    {m : ℕ} (hm : 0 < m)
    (hdense : ∀ (x₀ : K) (ε : ℝ), 0 < ε →
      ∃ q : ℚ, algebraMap ℚ K q ≠ x₀ ∧ ‖algebraMap ℚ K q - x₀‖ < ε)
    (P : (W.toAffine.baseChange K).Point) :
    ∃ Qb : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
        (ellipticTopRep W)).ρ.invariants,
      algClosureInvariantsToFieldPointsHom W K Qb - P ∈
        nsmulImageSubgroup (W.toAffine.baseChange K).Point m := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  let e_K : ((C • W).toAffine.baseChange K).Point ≃+ (W.toAffine.baseChange K).Point :=
    baseChangeVariableChangePointEquiv (F := K) C W
  have hShort_E := exists_alg_point_mod_nsmul_short (K := K) A B hm hdense
  have hCW :
      ∃ Qb_CW : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
          (ellipticTopRep (C • W))).ρ.invariants,
        algClosureInvariantsToFieldPointsHom (C • W) K Qb_CW - e_K.symm P ∈
          nsmulImageSubgroup ((C • W).toAffine.baseChange K).Point m := by
    let P_E : (E.toAffine.baseChange K).Point := hEq ▸ e_K.symm P
    obtain ⟨Q_E, hQE_alg, hQE_mod⟩ := hShort_E P_E
    have hQE_range : Q_E ∈ Set.range (algClosureInvariantsToFieldPointsHom E K) := by
      rw [mem_range_algClosureInvariantsToFieldPointsHom_iff E K Q_E]
      rcases Q_E with _ | ⟨qx, qy, hns_q⟩
      · trivial
      · exact ⟨(isAlgebraic_rat_congr _ _ qx).mp hQE_alg.1,
          (isAlgebraic_rat_congr _ _ qy).mp hQE_alg.2⟩
    obtain ⟨Qb_E, hQb_E⟩ := hQE_range
    rw [← hQb_E] at hQE_mod
    have htrans :
        ∀ (E' : WeierstrassCurve ℚ) (hEq' : C • W = E')
          (P_E' : (E'.toAffine.baseChange K).Point)
          (hP_E' : P_E' = hEq' ▸ e_K.symm P)
          (Qb_E' : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
            (ellipticTopRep E')).ρ.invariants),
          algClosureInvariantsToFieldPointsHom E' K Qb_E' - P_E' ∈
            nsmulImageSubgroup (E'.toAffine.baseChange K).Point m →
          ∃ Qb_CW : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
              (ellipticTopRep (C • W))).ρ.invariants,
            algClosureInvariantsToFieldPointsHom (C • W) K Qb_CW - e_K.symm P ∈
              nsmulImageSubgroup ((C • W).toAffine.baseChange K).Point m := by
      intro E' hEq' P_E' hP_E' Qb_E' hmod'
      subst hEq'
      subst hP_E'
      exact ⟨Qb_E', hmod'⟩
    exact htrans E hEq P_E rfl Qb_E hQE_mod
  obtain ⟨Qb_CW, S_CW, hS_CW⟩ := hCW
  dsimp only at hS_CW
  let Qb_W : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom
      (ellipticTopRep W)).ρ.invariants :=
    ⟨ellipticAlgPointsVariableChangeEquiv C W Qb_CW.1, fun σ ↦ by
      have hPσ : ellipticGaloisCLM (C • W)
          (Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ) Qb_CW.1 = Qb_CW.1 := Qb_CW.2 σ
      exact (ellipticAlgPointsVariableChangeEquiv_comm_galois C W _ Qb_CW.1).symm.trans
        (congrArg (ellipticAlgPointsVariableChangeEquiv C W) hPσ)⟩
  refine ⟨Qb_W, ⟨e_K S_CW, ?_⟩⟩
  dsimp only
  have hmap_Qb :
      e_K (algClosureInvariantsToFieldPointsHom (C • W) K Qb_CW) =
        algClosureInvariantsToFieldPointsHom W K Qb_W :=
    baseChangeVariableChange_algClosureInvariantsToFieldPointsHom C W K Qb_CW
  calc m • e_K S_CW = e_K (m • S_CW) := (map_nsmul e_K m S_CW).symm
    _ = e_K (algClosureInvariantsToFieldPointsHom (C • W) K Qb_CW - e_K.symm P) :=
        congrArg e_K hS_CW
    _ = algClosureInvariantsToFieldPointsHom W K Qb_W - P := by
        rw [map_sub, hmap_Qb, e_K.apply_symm_apply]

/-- **Local `ℚ̄`-Point Surjectivity Modulo `m • W(ℚ_v)` Across All Places `v : RatPlace`**:
For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every place
`v : RatPlace` (`ℝ` and all `ℚ_[p]`), every `m > 0`, and every local completion point
`P ∈ W(ratCompletion v)`, there exists `Qb ∈ W(ℚ̄)^{G_{ℚ_v}}` such that
`algClosureInvariantsToFieldPointsHom W (ratCompletion v) Qb - P ∈ m • W(ratCompletion v)`. -/
theorem exists_algClosureInvariants_mod_nsmul_ratCompletion
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : RatPlace) {m : ℕ} (hm : 0 < m)
    (P : (W.toAffine.baseChange (ratCompletion v)).Point) :
    ∃ Qb : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
        (ellipticTopRep W)).ρ.invariants,
      algClosureInvariantsToFieldPointsHom W (ratCompletion v) Qb - P ∈
        nsmulImageSubgroup (W.toAffine.baseChange (ratCompletion v)).Point m := by
  cases v with
  | inl _ =>
      dsimp [ratCompletion] at P ⊢
      refine exists_algClosureInvariants_mod_nsmul_of_dense W ℝ hm (fun x₀ ε hε ↦ ?_) P
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show x₀ < x₀ + ε by linarith)
      refine ⟨q, by change (q : ℝ) ≠ x₀; linarith, ?_⟩
      change ‖(q : ℝ) - x₀‖ < ε
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  | inr p =>
      have : Fact p.1.Prime := ⟨p.2⟩
      dsimp [ratCompletion] at P ⊢
      refine exists_algClosureInvariants_mod_nsmul_of_dense W ℚ_[p.1] hm (fun x₀ ε hε ↦ ?_) P
      exact exists_rat_approx_ne_of_denseRange (Padic.denseRange_ratCast p.1) x₀ hε

/-- Injectivity modulo `m`: a point `Qb ∈ W(ℚ̄)^{G_{ℚ_v}}` maps into `m • W(ratCompletion v)` if and
only if `Qb ∈ m • W(ℚ̄)^{G_{ℚ_v}}`. -/
theorem algClosureInvariantsToFieldPointsHom_mem_nsmul_iff
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : RatPlace) {m : ℕ} (hm : 0 < m)
    (Qb : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
      (ellipticTopRep W)).ρ.invariants) :
    algClosureInvariantsToFieldPointsHom W (ratCompletion v) Qb ∈
      nsmulImageSubgroup (W.toAffine.baseChange (ratCompletion v)).Point m ↔
    Qb ∈ nsmulImageSubgroup
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
        (ellipticTopRep W)).ρ.invariants m := by
  rw [← fieldKummerHom_eq_zero_iff W (ratCompletion v) hm,
    ← algClosureToFieldTorsionCohomologyEquiv_localKummerHom W v hm Qb]
  have heq0 :
      algClosureToFieldTorsionCohomologyEquiv W (ratCompletion v) hm (localKummerHom W v hm Qb) = 0 ↔
        localKummerHom W v hm Qb = 0 :=
    map_eq_zero_iff _ (algClosureToFieldTorsionCohomologyEquiv W (ratCompletion v) hm).injective
  rw [heq0]
  dsimp [localKummerHom]
  exact abstractKummerHom_eq_zero_iff _ _ _ _ _ _ Qb

/-- **Canonical Local Kummer Quotient Isomorphism Across All Places `v : RatPlace`**:
`(W(ℚ̄)^{G_{ℚ_v}} ⧸ m • W(ℚ̄)^{G_{ℚ_v}}) ≃+ (W(ratCompletion v) ⧸ m • W(ratCompletion v))` for all
`v : RatPlace` (`ℝ` and every `ℚ_[p]`) and all `m > 0`. -/
def localKummerQuotientCompletionEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : RatPlace) {m : ℕ} (hm : 0 < m) :
    ((TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
        (ellipticTopRep W)).ρ.invariants ⧸
      nsmulImageSubgroup
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
          (ellipticTopRep W)).ρ.invariants m) ≃+
    ((W.toAffine.baseChange (ratCompletion v)).Point ⧸
      nsmulImageSubgroup (W.toAffine.baseChange (ratCompletion v)).Point m) := by
  let A_alg :=
    (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
      (ellipticTopRep W)).ρ.invariants
  let A_comp := (W.toAffine.baseChange (ratCompletion v)).Point
  let f := (QuotientAddGroup.mk' (nsmulImageSubgroup A_comp m)).comp
    (algClosureInvariantsToFieldPointsHom W (ratCompletion v))
  have hker : ∀ x : A_alg, x ∈ nsmulImageSubgroup A_alg m → f x = 0 := by
    intro x hx
    change QuotientAddGroup.mk (algClosureInvariantsToFieldPointsHom W (ratCompletion v) x) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact (algClosureInvariantsToFieldPointsHom_mem_nsmul_iff W v hm x).mpr hx
  let qHom : (A_alg ⧸ nsmulImageSubgroup A_alg m) →+ (A_comp ⧸ nsmulImageSubgroup A_comp m) :=
    QuotientAddGroup.lift (nsmulImageSubgroup A_alg m) f hker
  refine AddEquiv.ofBijective qHom ⟨?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk (algClosureInvariantsToFieldPointsHom W (ratCompletion v) x) = 0
      at hq
    rw [QuotientAddGroup.eq_zero_iff,
      algClosureInvariantsToFieldPointsHom_mem_nsmul_iff W v hm x] at hq
    change QuotientAddGroup.mk x = 0
    rwa [QuotientAddGroup.eq_zero_iff]
  · intro q_comp
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q_comp
    obtain ⟨Qb, hQb⟩ := exists_algClosureInvariants_mod_nsmul_ratCompletion W v hm P
    refine ⟨QuotientAddGroup.mk Qb, ?_⟩
    change QuotientAddGroup.mk (algClosureInvariantsToFieldPointsHom W (ratCompletion v) Qb) =
      QuotientAddGroup.mk P
    rw [QuotientAddGroup.eq]
    have hneg : -(algClosureInvariantsToFieldPointsHom W (ratCompletion v) Qb) + P =
        -(algClosureInvariantsToFieldPointsHom W (ratCompletion v) Qb - P) := by abel
    rw [hneg]
    exact neg_mem hQb

/-- Exact matching of local Kummer images under `algClosureToFieldTorsionCohomologyEquiv` at every
place `v : RatPlace` (`m > 0`). -/
theorem algClosureToFieldTorsionCohomologyEquiv_mem_range_fieldKummerHom_iff
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : RatPlace) {m : ℕ} (hm : 0 < m)
    (s_v : continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
        (ellipticTorsionTopRep W m))) :
    algClosureToFieldTorsionCohomologyEquiv W (ratCompletion v) hm s_v ∈
      Set.range (fieldKummerHom W (ratCompletion v) hm) ↔
    s_v ∈ Set.range (localKummerHom W v hm) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨Qb, ⟨S, hS⟩⟩ := exists_algClosureInvariants_mod_nsmul_ratCompletion W v hm P
    dsimp only at hS
    have hP_eq : P = algClosureInvariantsToFieldPointsHom W (ratCompletion v) Qb - m • S := by
      exact eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hS.symm).symm)
    have hS_ker : fieldKummerHom W (ratCompletion v) hm (m • S) = 0 :=
      (fieldKummerHom_eq_zero_iff W (ratCompletion v) hm (m • S)).mpr ⟨S, rfl⟩
    have hfk :
        fieldKummerHom W (ratCompletion v) hm P =
          algClosureToFieldTorsionCohomologyEquiv W (ratCompletion v) hm
            (localKummerHom W v hm Qb) := by
      rw [hP_eq, map_sub, hS_ker, sub_zero,
        algClosureToFieldTorsionCohomologyEquiv_localKummerHom W v hm Qb]
    rw [hfk] at hP
    exact ⟨Qb, (algClosureToFieldTorsionCohomologyEquiv W (ratCompletion v) hm).injective hP⟩
  · rintro ⟨Qb, rfl⟩
    exact ⟨algClosureInvariantsToFieldPointsHom W (ratCompletion v) Qb,
      (algClosureToFieldTorsionCohomologyEquiv_localKummerHom W v hm Qb).symm⟩

end LocalAlgebraicPointDensityAndKummerIsomorphism

/-! ## Section 5: Local `H¹` Isomorphism and Classical Completion-Closure `Sel_m` & `Ш` Fidelity -/

section CompletionClosureSelmerAndShaFidelity

/-- **Bijectivity of `H¹_cont(G_{ℚ_v}, W(ℚ̄)) →+ H¹_cont(G_{ℚ_v}, W(AlgebraicClosure (ratCompletion v)))`**:
At every place `v : RatPlace` (`ℝ` and all `ℚ_[p]`), `algClosureToFieldEllipticCohomologyHom` is
bijective. -/
theorem algClosureToFieldEllipticCohomologyHom_bijective
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : RatPlace) :
    Function.Bijective (algClosureToFieldEllipticCohomologyHom W (ratCompletion v)) := by
  let K := ratCompletion v
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let hρ_loc := hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticContRep W) φ_v
  let hρ_fld := hasOpenStabilizers_ellipticFieldContRep W K
  refine ⟨?_, ?_⟩
  · -- Injectivity via Galois cohomology torsion exhaustion + Five Lemma on [m]-torsion
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro u hu
    change algClosureToFieldEllipticCohomologyHom W K u = 0 at hu
    have hu_fin : IsOfFinAddOrder u :=
      isOfFinAddOrder_continuousCohomology_one_galois hρ_loc u
    obtain ⟨m, hm_pos, hmu0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hu_fin
    have hu_range : u ∈ Set.range (localTorsionInclCohomologyHom W m v) := by
      have hr := (mem_range_torsionInclCohomology_iff
        hρ_loc
        (hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticTorsionContRep W m) φ_v)
        ((TopRep.resFunctor φ_v.toMonoidHom).map (torsionInclTopRep W m))
        (torsionInclTopRep_inj W m)
        (torsionInclTopRep_range_iff W m)
        (nsmul_surjective_ellipticAlgPoints W hm_pos) u).mpr hmu0
      obtain ⟨s_v, hs_v⟩ := hr
      exact ⟨s_v, hs_v⟩
    obtain ⟨s_v, rfl⟩ := hu_range
    have hcomm := fieldTorsionInclCohomologyHom_comp_algClosureEquiv W v hm_pos s_v
    rw [hu] at hcomm
    have hmem_fk :
        algClosureToFieldTorsionCohomologyEquiv W K hm_pos s_v ∈
          Set.range (fieldKummerHom W K hm_pos) :=
      (mem_range_fieldKummerHom_iff W K hm_pos _).mpr hcomm
    have hmem_lk : s_v ∈ Set.range (localKummerHom W v hm_pos) :=
      (algClosureToFieldTorsionCohomologyEquiv_mem_range_fieldKummerHom_iff W v hm_pos s_v).mp
        hmem_fk
    exact (mem_range_localKummerHom_iff W v hm_pos s_v).mp hmem_lk
  · -- Surjectivity via Galois cohomology torsion exhaustion on H¹_cont(G_{ℚ_v}, W(ℚ̄_v))
    intro w
    have hw_fin : IsOfFinAddOrder w :=
      isOfFinAddOrder_continuousCohomology_one_galois hρ_fld w
    obtain ⟨m, hm_pos, hmw0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hw_fin
    obtain ⟨t, rfl⟩ := (mem_range_fieldTorsionInclCohomologyHom_iff W K hm_pos w).mpr hmw0
    let s_v := (algClosureToFieldTorsionCohomologyEquiv W K hm_pos).symm t
    refine ⟨localTorsionInclCohomologyHom W m v s_v, ?_⟩
    rw [← fieldTorsionInclCohomologyHom_comp_algClosureEquiv W v hm_pos s_v]
    dsimp [s_v]
    rw [AddEquiv.apply_symm_apply]

/-- **Canonical Local Galois Cohomology Completion Isomorphism**:
`H¹_cont(G_{ℚ_v}, W(ℚ̄)) ≃+ H¹_cont(G_{ℚ_v}, W(AlgebraicClosure (ratCompletion v)))` at every place
`v : RatPlace` (`v = ∞` / `ℝ` and `v = p` / `ℚ_[p]`). -/
def localCohomologyCompletionEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : RatPlace) :
    continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
        (ellipticTopRep W)) ≃+
    continuousCohomology 1 (ellipticFieldTopRep W (ratCompletion v)) :=
  AddEquiv.ofBijective
    (algClosureToFieldEllipticCohomologyHom W (ratCompletion v))
    (algClosureToFieldEllipticCohomologyHom_bijective W v)

/-- **Classical Completion-Closure `m`-Selmer Group `Sel_m^{\mathrm{comp}}(W/ℚ)`**:
Classes `s ∈ H¹_cont(G_ℚ, W[m](ℚ̄))` whose restriction at every place `v : RatPlace` maps under
`W[m](ℚ̄) ≃+ W[m](AlgebraicClosure (ratCompletion v))` into the image of the classical completion
Kummer homomorphism `W(ratCompletion v) →+ H¹_cont(G_{ℚ_v}, W[m](AlgebraicClosure (ratCompletion v)))`. -/
def classicalCompletionSelmer (W : WeierstrassCurve ℚ) [W.IsElliptic] {m : ℕ} (hm : 0 < m) :
    AddSubgroup (continuousCohomology 1 (ellipticTorsionTopRep W m)) where
  carrier :=
    {s | ∀ v : RatPlace,
      algClosureToFieldTorsionCohomologyEquiv W (ratCompletion v) hm
        (resTorsionCohomologyHom W m v s) ∈
      Set.range (fieldKummerHom W (ratCompletion v) hm)}
  zero_mem' v := ⟨0, by rw [map_zero, map_zero, map_zero]⟩
  add_mem' {s₁ s₂} hs₁ hs₂ v := by
    obtain ⟨P₁, hP₁⟩ := hs₁ v
    obtain ⟨P₂, hP₂⟩ := hs₂ v
    exact ⟨P₁ + P₂, by rw [map_add, map_add, map_add, hP₁, hP₂]⟩
  neg_mem' {s} hs v := by
    obtain ⟨P, hP⟩ := hs v
    exact ⟨-P, by rw [map_neg, map_neg, map_neg, hP]⟩

/-- **Exact Identity of `ellipticSelmer` and `classicalCompletionSelmer` (`Sel_m` Model Fidelity)**:
For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every `m > 0`,
`ellipticSelmer W hm = classicalCompletionSelmer W hm` as subgroups of `H¹_cont(G_ℚ, W[m](ℚ̄))`. -/
theorem ellipticSelmer_eq_classicalCompletionSelmer (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    ellipticSelmer W hm = classicalCompletionSelmer W hm := by
  ext s
  exact forall_congr' fun v ↦
    (algClosureToFieldTorsionCohomologyEquiv_mem_range_fieldKummerHom_iff W v hm
      (resTorsionCohomologyHom W m v s)).symm

/-- Classical local restriction homomorphism
`H¹_cont(G_ℚ, W(ℚ̄)) →+ H¹_cont(G_{ℚ_v}, W(AlgebraicClosure (ratCompletion v)))` at `v : RatPlace`. -/
def resToCompletionCohomologyHom (W : WeierstrassCurve ℚ) (v : RatPlace) :
    continuousCohomology 1 (ellipticTopRep W) →+
      continuousCohomology 1 (ellipticFieldTopRep W (ratCompletion v)) :=
  (algClosureToFieldEllipticCohomologyHom W (ratCompletion v)).comp
    (resEllipticCohomologyHom W v)

/-- **Classical Completion-Closure Tate–Shafarevich Group `Ш^{\mathrm{comp}}(W/ℚ)`**:
`ker(H¹_cont(G_ℚ, W(ℚ̄)) → ∏_v H¹_cont(G_{ℚ_v}, W(AlgebraicClosure (ratCompletion v))))` across
`v = ∞` (`ℝ`) and all finite primes `v = p` (`ℚ_[p]`). -/
def classicalCompletionTateShafarevich (W : WeierstrassCurve ℚ) :
    AddSubgroup (continuousCohomology 1 (ellipticTopRep W)) where
  carrier := {x | ∀ v : RatPlace, resToCompletionCohomologyHom W v x = 0}
  zero_mem' v := map_zero _
  add_mem' {x y} hx hy v := by rw [map_add, hx v, hy v, add_zero]
  neg_mem' {x} hx v := by rw [map_neg, hx v, neg_zero]

/-- **Exact Identity of `ellipticTateShafarevich` and `classicalCompletionTateShafarevich`
(`Ш(W/ℚ)` Model Fidelity)**:
For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`),
`ellipticTateShafarevich W = classicalCompletionTateShafarevich W` as subgroups of
`H¹_cont(G_ℚ, W(ℚ̄))`. -/
theorem ellipticTateShafarevich_eq_classicalCompletionTateShafarevich
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ellipticTateShafarevich W = classicalCompletionTateShafarevich W := by
  ext x
  change x ∈ ContinuousCohomology.tateShafarevich ratCompletion (ellipticTopRep W) 1 ↔
    ∀ v : RatPlace,
      algClosureToFieldEllipticCohomologyHom W (ratCompletion v)
        (resEllipticCohomologyHom W v x) = 0
  rw [ContinuousCohomology.mem_tateShafarevich]
  refine forall_congr' fun v ↦ ?_
  have hinj := (algClosureToFieldEllipticCohomologyHom_bijective W v).1
  exact (map_eq_zero_iff (algClosureToFieldEllipticCohomologyHom W (ratCompletion v)) hinj).symm

/-- Equivalence of finiteness between `ellipticTateShafarevich W` and
`classicalCompletionTateShafarevich W`. -/
theorem finite_ellipticTateShafarevich_iff_classicalCompletion
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Finite (ellipticTateShafarevich W) ↔ Finite (classicalCompletionTateShafarevich W) := by
  rw [ellipticTateShafarevich_eq_classicalCompletionTateShafarevich W]

/-- Exact equality of `#Ш(W/ℚ) = shaCard W` with `Nat.card (classicalCompletionTateShafarevich W)`. -/
theorem card_classicalCompletionTateShafarevich_eq_shaCard
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Nat.card (classicalCompletionTateShafarevich W) = shaCard W := by
  unfold shaCard
  rw [ellipticTateShafarevich_eq_classicalCompletionTateShafarevich W]

end CompletionClosureSelmerAndShaFidelity

end TruthMines.StrongBsdAndTamagawa

end
