import TruthMines.SmoothPoincare4D.BasepointDotActionAndNegativeCrossingFlip
import TruthMines.SmoothPoincare4D.WritheZeroEvaluationAndLassoBridge

/-!
# Manolescu–Neithalath `ψ[1]` vs. Belt Quotient, Basepoint Lasso Derivation, Lee Counterexample, and Identity-Double `S⁴` Obstruction

This module resolves **Early Draft Feedback #18 Risks 3, 4, 6 & Suggestions 2, 3** on Campaign
Draft PR #386:

1. **Reconciling Manolescu–Neithalath's `ψ[1]` Cable System with the Geometric Belt-Disk Quotient,
   and Deriving `hopf12OneHandleLassoMap` from the `1`-Handle Basepoint Dot Operator
   (Feedback #18 Risk 3 & Suggestion 2)**:
   - Proves `im_twoUnlinkBeltSplitMap_eq_psiZero_sup_psiOne`: over *every* commutative ring `R` and
     `(h, t) ∈ R × R`, the `2`-handle belt-split image `im(twoUnlinkBeltSplitMap R h t)` equals
     `im(mnPsiZeroLocalState R h t) ⊔ im(mnPsiOneLocalState R h t)` (`⟨Δ(1), Δ(X)⟩`).
   - Proves `imposing_psiOne_ident_and_full_beltSplit_collapses_vacuum`: simultaneously imposing
     Manolescu–Neithalath's cable-transition identification `ev₁ ∘ ψ_local[1] = ev₀`
     ([`arXiv:2009.08520`, Def. 3.4, p. 8](https://arxiv.org/pdf/2009.08520#page=8)) **and**
     quotienting that *same* `2`-strand stage by the full belt-split image `im(Δ)` forces
     `ev₀ = 0` (collapsing the vacuum!). This formalizes why the two constructions operate on
     different stages: in Manolescu–Neithalath's `(0, 2)`-handle directed system at cable stage
     `(1, 1)` only `im(ψ_local[0])` (undotted `S²`) is killed while `ψ_local[1](1) = Δ(X)` embeds
     split-injectively via `twoCoreDiskCounitCap`, whereas `TwoUnlinkGeometricBeltQuotient =
     coker(Δ_belt) ≃ H²(Cone(Δ_belt))` is the mapping-cone belt-surgery quotient on an existing
     `2`-component link whose vacuum class is `[1 ⊗ 1]` (`hopf12BeltLassoVacuumFunctional = 1`).
   - Proves `oneHandleBaseDot_on_twoUnlinkVacuum_eq_lassoMap`: derives the coordinate vector
     `![0, r, 0, 0]` (`r • (X ⊗ 1)`) of `hopf12OneHandleLassoMap R h t` **intrinsically** from the
     Montague–Sullivan ([`arXiv:2606.29452`](https://arxiv.org/pdf/2606.29452)) / Rozansky–Willis
     `1`-handle dotted `S²`-lasso action `diagramDartDotHZeroMap R h t twoUnlinkDiagram 0` acting
     on the `2`-component unlink vacuum `r • (1 ⊗ 1)`.

2. **`1`-Dimensionality Alone Does Not Kill `ω_opp`: Counterexample `leeFirstCoordFunctional` vs.
   Unique `ι_Lee`-Invariant Characterization (Feedback #18 Risk 4)**:
   - Constructs `leeFirstCoordFunctional : TwoUnlinkGeometricBeltQuotient R 0 t →ₗ[R] R` (`v₁ - v₂`),
     a surjective linear map onto a `1`-dimensional target `R` sending
     `eval(hopfOppositePairClass) ↦ 2` (`≠ 0` over `ℚ`) and `eval(hopfQuadraticPairClass) ↦ 0` —
     demonstrating that Ren–Willis Theorem 4.1's `1`-dimensionality
     ([`arXiv:2402.10452`, Thm. 4.1, p. 21](https://arxiv.org/pdf/2402.10452#page=21)) **alone**
     does not kill `ω_opp`, and `ι_Lee` charge-conjugation symmetry is genuinely required.
   - Proves `lee_involution_uniquely_characterizes_vacuumFunctional`: when `IsUnit (2 : R)` (e.g.
     `R = ℚ`), an arbitrary `φ : TwoUnlinkGeometricBeltQuotient R 0 t →ₗ[R] R` is `ι_Lee`-invariant
     **if and only if** `φ` is a scalar multiple of `leeZeroZeroVacuumFunctional R t`.

3. **Akbulut–Kirby / Mazur Untwisted Identity-Double `S⁴` Obstruction to `WritheZeroDotted12Bridge`
   (Feedback #18 Risk 6 & Suggestion 3)**:
   - Because `W × I ≅ B⁵` for every contractible Mazur `(1, 2)`-handlebody `W` (and for `♮^m W`),
     its untwisted identity double `W ∪_{id_{∂W}} (-W) = ∂(W × I)` is `C^∞`-diffeomorphic to the
     **standard** `4`-sphere `StandardSphere 4` (Mazur 1961; Akbulut–Kirby, cf.
     [`JS-Universal-2005.pdf`, p. 7](https://mural.maynoothuniversity.ie/id/eprint/10555/1/JS-Universal-2005.pdf#page=7)
     and Q. Ren [`2026-12-05-initial-thoughts.html`](https://web.stanford.edu/~qren18/blog/s4pc/2026-12-05-initial-thoughts.html)).
   - Proves `standardSphereClosure_kills_writheZero_seedPair` and
     `untwistedIdentityDouble_excludes_writheZeroBridge`: any `fam.close4` realizing `StandardSphere 4`
     on `W` (or on `iterFamBdySum fam (m + 1) W`) forces `pkg.H (...) ≃ₗ[k] k` (`finrank = 1`) and
     **strictly excludes** `WritheZeroDotted12Bridge`, certifying why nontrivial cork-twisted
     gluing `W ∪_τ (-W)` or Ren's non-ball exterior torus-bar sewing `O ∪_Y Z` is mandatory.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u

/-! ## Section 1: `ψ[1]` Cable Colimit vs. Belt-Split Quotient & Intrinsic `1`-Handle Lasso Derivation -/

/-- Over *every* commutative ring `R` and *all* `(h, t) ∈ R × R`, the `2`-handle belt-disk split
image `im(twoUnlinkBeltSplitMap R h t)` in `H⁰(twoUnlinkDiagram; R, h, t)` is spanned precisely by
Manolescu–Neithalath's undotted birth `im(mnPsiZeroLocalState R h t)` (`Δ(1) = [-h, 1, 1, 0]ᵀ`) and
`1`-dotted birth `im(mnPsiOneLocalState R h t)` (`Δ(X) = [t, 0, 0, 1]ᵀ`). -/
theorem im_twoUnlinkBeltSplitMap_eq_psiZero_sup_psiOne
    (R : Type u) [CommRing R] (h t : R) :
    LinearMap.range (twoUnlinkBeltSplitMap R h t) =
      LinearMap.range (mnPsiZeroLocalState R h t) ⊔ LinearMap.range (mnPsiOneLocalState R h t) := by
  let B := LinearMap.range (twoUnlinkBeltSplitMap R h t)
  obtain ⟨hc0, hc1⟩ := hopfToTwoUnlinkZeroStateMap_coords R h t
  obtain ⟨hq0, hq1, _, _⟩ := hopfGeometricBeltQuotientEval_coords R h t
  have hpsi0_one : mnPsiZeroLocalState R h t 1 ∈ B := by
    have hmk : Submodule.Quotient.mk (p := B) ((twoUnlinkHZeroEquiv R h t).symm ![-h, (2 : R), 0, 0]) =
        Submodule.Quotient.mk (p := B) (hopfToTwoUnlinkZeroStateMap R h t (hopfOppositePairClass R h t)) := by
      simpa [hopfGeometricBeltQuotientEval] using
        (congrArg (twoUnlinkGeometricBeltQuotientEquiv R h t).symm hq0).symm.trans
          ((twoUnlinkGeometricBeltQuotientEquiv R h t).symm_apply_apply _)
    have hdiff : (twoUnlinkHZeroEquiv R h t).symm ![-h, (2 : R), 0, 0] -
        hopfToTwoUnlinkZeroStateMap R h t (hopfOppositePairClass R h t) ∈ B := by
      rw [← Submodule.Quotient.mk_eq_zero B, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact hmk
    have heq : (twoUnlinkHZeroEquiv R h t).symm ![-h, (2 : R), 0, 0] -
        hopfToTwoUnlinkZeroStateMap R h t (hopfOppositePairClass R h t) =
        mnPsiZeroLocalState R h t 1 := by
      apply (twoUnlinkHZeroEquiv R h t).injective
      rw [map_sub, (twoUnlinkHZeroEquiv R h t).apply_symm_apply, hc0]
      dsimp [mnPsiZeroLocalState]
      rw [(twoUnlinkHZeroEquiv R h t).apply_symm_apply]
      funext i; fin_cases i <;> dsimp <;> ring
    rwa [← heq]
  have hpsi1_one : mnPsiOneLocalState R h t 1 ∈ B := by
    have hmk : Submodule.Quotient.mk (p := B) ((twoUnlinkHZeroEquiv R h t).symm ![-(2 * t), -h, 0, 0]) =
        Submodule.Quotient.mk (p := B) (hopfToTwoUnlinkZeroStateMap R h t (hopfQuadraticPairClass R h t)) := by
      simpa [hopfGeometricBeltQuotientEval] using
        (congrArg (twoUnlinkGeometricBeltQuotientEquiv R h t).symm hq1).symm.trans
          ((twoUnlinkGeometricBeltQuotientEquiv R h t).symm_apply_apply _)
    have hdiff : hopfToTwoUnlinkZeroStateMap R h t (hopfQuadraticPairClass R h t) -
        (twoUnlinkHZeroEquiv R h t).symm ![-(2 * t), -h, 0, 0] ∈ B := by
      rw [← Submodule.Quotient.mk_eq_zero B, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact hmk.symm
    have heq : hopfToTwoUnlinkZeroStateMap R h t (hopfQuadraticPairClass R h t) -
        (twoUnlinkHZeroEquiv R h t).symm ![-(2 * t), -h, 0, 0] =
        mnPsiOneLocalState R h t 1 := by
      apply (twoUnlinkHZeroEquiv R h t).injective
      rw [map_sub, hc1, (twoUnlinkHZeroEquiv R h t).apply_symm_apply]
      dsimp [mnPsiOneLocalState]
      rw [(twoUnlinkHZeroEquiv R h t).apply_symm_apply]
      funext i; fin_cases i <;> dsimp <;> ring
    rwa [← heq]
  apply le_antisymm
  · intro z hz
    let v := twoUnlinkHZeroEquiv R h t z
    let w : Fin 2 → R := ![v 1 - v 2, v 0 + h * v 2 - t * v 3]
    have hdecomp : z = (twoUnlinkHZeroEquiv R h t).symm ![w 1, w 0, 0, 0] +
        mnPsiZeroLocalState R h t (v 2) + mnPsiOneLocalState R h t (v 3) := by
      apply (twoUnlinkHZeroEquiv R h t).injective
      rw [map_add, map_add, (twoUnlinkHZeroEquiv R h t).apply_symm_apply]
      dsimp [mnPsiZeroLocalState, mnPsiOneLocalState, w]
      rw [(twoUnlinkHZeroEquiv R h t).apply_symm_apply,
          (twoUnlinkHZeroEquiv R h t).apply_symm_apply]
      funext i; fin_cases i <;> dsimp [v] <;> ring
    have hw_in_B : (twoUnlinkHZeroEquiv R h t).symm ![w 1, w 0, 0, 0] ∈ B := by
      have h0 : mnPsiZeroLocalState R h t (v 2) ∈ B := by
        rw [show v 2 = (v 2) • (1 : R) by simp, map_smul]; exact B.smul_mem (v 2) hpsi0_one
      have h1 : mnPsiOneLocalState R h t (v 3) ∈ B := by
        rw [show v 3 = (v 3) • (1 : R) by simp, map_smul]; exact B.smul_mem (v 3) hpsi1_one
      have hsub : (twoUnlinkHZeroEquiv R h t).symm ![w 1, w 0, 0, 0] =
          z - mnPsiZeroLocalState R h t (v 2) - mnPsiOneLocalState R h t (v 3) := by
        rw [hdecomp]; abel
      rw [hsub]; exact B.sub_mem (B.sub_mem hz h0) h1
    have hw_zero : w = 0 := by
      apply (twoUnlinkGeometricBeltQuotientEquiv R h t).symm.injective
      rw [map_zero]
      exact (Submodule.Quotient.mk_eq_zero B).mpr hw_in_B
    have hrem_zero : (twoUnlinkHZeroEquiv R h t).symm ![w 1, w 0, 0, 0] = 0 := by
      rw [hw_zero]
      have hvec : (![(0 : Fin 2 → R) 1, (0 : Fin 2 → R) 0, 0, 0] : Fin 4 → R) = 0 := by
        funext i; fin_cases i <;> rfl
      rw [hvec, map_zero]
    rw [hdecomp, hrem_zero, zero_add]
    exact Submodule.add_mem_sup ⟨v 2, rfl⟩ ⟨v 3, rfl⟩
  · apply sup_le
    · rintro _ ⟨r, rfl⟩
      rw [show r = r • (1 : R) by simp, map_smul]; exact B.smul_mem r hpsi0_one
    · rintro _ ⟨s, rfl⟩
      rw [show s = s • (1 : R) by simp, map_smul]; exact B.smul_mem s hpsi1_one

/-- **Simultaneous `ψ[1]`-Identification + Full Belt-Split Quotient Collapse Theorem
(Feedback #18 Risk 3)**:
if an `R`-linear evaluation `(ev₀, ev₁)` simultaneously identifies `ev₀ = ev₁ ∘ ψ_local[1]` (the
`(0, 0) → (1, 1)` cable colimit transition of Manolescu–Neithalath Def. 3.4) AND kills the entire
belt-split image `im(twoUnlinkBeltSplitMap)` on that same `(1, 1)` stage, then **`ev₀ = 0`**. -/
theorem imposing_psiOne_ident_and_full_beltSplit_collapses_vacuum
    (R : Type u) [CommRing R] (h t : R)
    {Q : Type u} [AddCommGroup Q] [Module R Q]
    (ev₀ : R →ₗ[R] Q)
    (ev₁ : (twoUnlinkDiagram.toNatCochainComplex R h t).HZero →ₗ[R] Q)
    (hpsi1 : ev₁.comp (mnPsiOneLocalState R h t) = ev₀)
    (hbelt : LinearMap.range (twoUnlinkBeltSplitMap R h t) ≤ LinearMap.ker ev₁) :
    ev₀ = 0 := by
  apply LinearMap.ext; intro r
  rw [← hpsi1, LinearMap.comp_apply, ← LinearMap.mem_ker]
  apply hbelt
  rw [im_twoUnlinkBeltSplitMap_eq_psiZero_sup_psiOne]
  exact Submodule.mem_sup_right ⟨r, rfl⟩

/-- Restriction of the intrinsic basepoint Frobenius dot chain endomorphism `diagramDartDotEndo`
(`BasepointDotActionAndNegativeCrossingFlip.lean`) to `H⁰(D; R, h, t) = ker(d⁰)`. -/
def diagramDartDotHZeroMap (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) :
    (D.toNatCochainComplex R h t).HZero →ₗ[R] (D.toNatCochainComplex R h t).HZero where
  toFun z := ⟨(diagramDartDotEndo R h t D d₀).f 0 z.1,
    diagramDartDotEndo_preserves_ker R h t D d₀ 0 z.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

/-- Canonical `R`-linear vacuum inclusion `r ↦ r • (1 ⊗ 1)` (`![r, 0, 0, 0]`) into
`H⁰(twoUnlinkDiagram; R, h, t)`. -/
def twoUnlinkVacuumHZero (R : Type u) [CommRing R] (h t : R) :
    R →ₗ[R] (twoUnlinkDiagram.toNatCochainComplex R h t).HZero :=
  (twoUnlinkHZeroEquiv R h t).symm.toLinearMap.comp
    ({ toFun := fun r => ![r, 0, 0, 0]
       map_add' := fun r s => by funext i; fin_cases i <;> dsimp <;> ring
       map_smul' := fun c r => by funext i; fin_cases i <;> dsimp <;> ring } :
      R →ₗ[R] (Fin 4 → R))

/-- **Intrinsic Derivation of `hopf12OneHandleLassoMap` from the `1`-Handle Basepoint Dot Operator
(Feedback #18 Suggestion 2; Montague–Sullivan `arXiv:2606.29452`)**:
over *every* commutative ring `R` and *all* `(h, t) ∈ R × R`, applying the intrinsic Frobenius dot
operator `diagramDartDotHZeroMap R h t twoUnlinkDiagram 0` (dot on the `1`-handle unknot circle
`d₀ = 0`) to the `2`-component unlink vacuum `twoUnlinkVacuumHZero R h t` (`r • (1 ⊗ 1)`) equals
`hopf12OneHandleLassoMap R h t` (`![0, r, 0, 0]`). -/
theorem oneHandleBaseDot_on_twoUnlinkVacuum_eq_lassoMap
    (R : Type u) [CommRing R] (h t : R) :
    (diagramDartDotHZeroMap R h t twoUnlinkDiagram 0).comp (twoUnlinkVacuumHZero R h t) =
      hopf12OneHandleLassoMap R h t := by
  apply LinearMap.ext; intro r
  apply (twoUnlinkHZeroEquiv R h t).injective
  dsimp only [LinearMap.comp_apply, hopf12OneHandleLassoMap, LinearEquiv.coe_toLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [(twoUnlinkHZeroEquiv R h t).apply_symm_apply]
  have h0 : smoothedPerm twoUnlinkDiagram (fun _ => false) = twoUnlinkDiagram.basePerm := rfl
  have hsm : smoothedPerm_zeroCubeVertex twoUnlinkDiagram = h0 := rfl
  dsimp only [twoUnlinkHZeroEquiv, diagramDartDotHZeroMap, diagramDartDotEndo,
    diagramDartMulEndo, twoUnlinkVacuumHZero, diagramObjZeroEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  funext i
  fin_cases i <;>
    (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
       Matrix.head_cons, circleFrobeniusMul, LinearMap.coe_mk, AddHom.coe_mk,
       boolSum, frobeniusActCoeff, Function.update, cycleRepOf]
     try simp only [hsm]; try ring)

/-! ## Section 2: `1`-Dimensionality Counterexample (`leeFirstCoordFunctional`) vs. `ι_Lee` Uniqueness -/

/-- First-coordinate projection `v₁ - v₂` on `TwoUnlinkGeometricBeltQuotient R 0 t`
(`![w₀, w₁] ↦ w₀`), providing an explicit `1`-dimensional linear functional that is `ι_Lee`-odd
rather than `ι_Lee`-invariant. -/
def leeFirstCoordFunctional (R : Type u) [CommRing R] (t : R) :
    TwoUnlinkGeometricBeltQuotient R 0 t →ₗ[R] R :=
  (LinearMap.proj (0 : Fin 2)).comp (twoUnlinkGeometricBeltQuotientEquiv R 0 t).toLinearMap

/-- **Counterexample Showing `1`-Dimensionality Alone Does Not Kill `ω_opp` (Feedback #18 Risk 4)**:
`leeFirstCoordFunctional R t` maps `TwoUnlinkGeometricBeltQuotient R 0 t` surjectively onto the
`1`-dimensional target `R`, yet sends `eval(hopfOppositePairClass)` to `2` (`≠ 0` over `ℚ`) and
`eval(hopfQuadraticPairClass)` to `0`. Thus `ι_Lee` charge-conjugation symmetry — not
`1`-dimensionality in Ren–Willis Theorem 4.1 by itself — is what forces `eval(ω_opp) ↦ 0`. -/
theorem leeFirstCoordFunctional_counterexample (R : Type u) [CommRing R] (t : R) :
    Function.Surjective (leeFirstCoordFunctional R t) ∧
    leeFirstCoordFunctional R t
      (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) = 2 ∧
    leeFirstCoordFunctional R t
      (hopfGeometricBeltQuotientEval R 0 t (hopfQuadraticPairClass R 0 t)) = 0 := by
  obtain ⟨hq0, hq1, _, _⟩ := hopfGeometricBeltQuotientEval_coords R 0 t
  refine ⟨fun r => ⟨(twoUnlinkGeometricBeltQuotientEquiv R 0 t).symm ![r, 0], ?_⟩, ?_, ?_⟩
  · dsimp [leeFirstCoordFunctional]
    rw [(twoUnlinkGeometricBeltQuotientEquiv R 0 t).apply_symm_apply]; rfl
  · dsimp [leeFirstCoordFunctional]; rw [hq0]; rfl
  · dsimp [leeFirstCoordFunctional]; rw [hq1]; simp

/-- **Exact Classification of `ι_Lee`-Invariant Functionals on `TwoUnlinkGeometricBeltQuotient R 0 t`
(Feedback #18 Risk 4)**:
when `IsUnit (2 : R)` (e.g. `R = ℚ`), an `R`-linear functional
`φ : TwoUnlinkGeometricBeltQuotient R 0 t →ₗ[R] R` satisfies `∀ q, φ (ι_Lee q) = φ q` **if and only
if** `φ` is a scalar multiple of `leeZeroZeroVacuumFunctional R t`. -/
theorem lee_involution_uniquely_characterizes_vacuumFunctional
    (R : Type u) [CommRing R] (t : R) (h2 : IsUnit (2 : R))
    (φ : TwoUnlinkGeometricBeltQuotient R 0 t →ₗ[R] R) :
    (∀ q, φ (leeBeltQuotientInvolution R t q) = φ q) ↔
      φ = (φ ((twoUnlinkGeometricBeltQuotientEquiv R 0 t).symm ![0, 1])) •
        leeZeroZeroVacuumFunctional R t := by
  let e := twoUnlinkGeometricBeltQuotientEquiv R 0 t
  constructor
  · intro hinv
    have he0 : φ (e.symm ![1, 0]) = 0 := by
      have hq := hinv (e.symm ![1, 0])
      have hneg : leeBeltQuotientInvolution R t (e.symm ![1, 0]) = -e.symm ![1, 0] := by
        apply e.injective
        rw [map_neg, e.apply_symm_apply]
        dsimp [leeBeltQuotientInvolution]
        rw [e.apply_symm_apply, e.apply_symm_apply]
        funext i; fin_cases i <;> simp
      rw [hneg, map_neg] at hq
      have h2z : (2 : R) * φ (e.symm ![1, 0]) = 0 := by linear_combination -hq
      rcases h2 with ⟨u, hu⟩
      rw [← hu] at h2z
      simpa using congrArg (fun x => (↑u⁻¹ : R) * x) h2z
    apply LinearMap.ext; intro q
    let w := e q
    have hq_decomp : q = w 0 • e.symm ![1, 0] + w 1 • e.symm ![0, 1] := by
      apply e.injective
      rw [map_add, map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply]
      funext i; fin_cases i <;> simp [w]
    conv_lhs => rw [hq_decomp]
    rw [map_add, map_smul, map_smul, he0, smul_zero, zero_add]
    dsimp [leeZeroZeroVacuumFunctional]
    change w 1 * φ (e.symm ![0, 1]) = φ (e.symm ![0, 1]) * w 1
    ring
  · intro hφ q
    rw [hφ]
    simp only [LinearMap.smul_apply]
    congr 1
    exact (renWillis_lee_finalQuotient_kills_oppositePairClass R t).2.2.2.1 q

/-! ## Section 3: Akbulut–Kirby / Mazur Untwisted Identity-Double `S⁴` Obstruction -/

/-- **Standard-`S⁴` Closure Obstruction (`finrank = 1`, Feedback #18 Risk 6 & Suggestion 3)**:
if the closed `4`-manifold `fam.close4 X` associated to `X : Ball4` is `C^∞`-diffeomorphic to
`StandardSphere 4` (as holds for the Akbulut–Kirby / Mazur untwisted identity double
`W ∪_{id_{∂W}} (-W) = ∂(W × I) ≅ S⁴`), then `pkg.H X ≃ₗ[k] k` has `finrank = 1` and **cannot**
admit a `k`-linear evaluation preserving linear independence of any `2`-element seed pair. -/
theorem standardSphereClosure_kills_writheZero_seedPair
    {k : Type} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam) (X : Ball4)
    (hdiffeo : Nonempty (fam.close4 X ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4)) :
    Nonempty (pkg.H X ≃ₗ[k] k) ∧
    (∀ {V : Type} [AddCommGroup V] [Module k V]
       (eval : V →ₗ[k] pkg.H X) (c₀ c₁ : V),
       LinearIndependent k ![c₀, c₁] →
         ¬ Disjoint (Submodule.span k ({c₀, c₁} : Set V)) (LinearMap.ker eval)) := by
  rcases hdiffeo with ⟨φ⟩
  let e : pkg.H X ≃ₗ[k] k :=
    (pkg.mapDiffeo (φ.trans fam.close4B4Diffeo.symm)).trans pkg.equivB4
  refine ⟨⟨e⟩, fun eval c₀ c₁ hlin hdisj => ?_⟩
  have hpair := linearIndependent_pair_of_disjoint_span_ker eval hlin hdisj
  have hlin_k : LinearIndependent k (e.toLinearMap ∘ ![eval c₀, eval c₁]) :=
    hpair.map' e.toLinearMap (LinearEquiv.ker e)
  have hle := hlin_k.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_self] at hle
  omega

/-- **Akbulut–Kirby / Mazur Untwisted Identity-Double Exclusion of `WritheZeroDotted12Bridge`
(Feedback #18 Risk 6 & Suggestion 3)**:
if `fam.close4` realizes a manifold `C^∞`-diffeomorphic to `StandardSphere 4` on
`iterFamBdySum fam (m + 1) W` for *some* `m : ℕ` (in particular at `m = 0` for `W` itself under
untwisted identity doubling `W ∪_{id} (-W) = ∂(W × I) ≅ S⁴`, or for any `(♮^{m+1} W) ∪_{id} -(♮^{m+1} W)`),
then **no** `WritheZeroDotted12Bridge k fam pkg` can use `W` as its realized seed `realizeGeometric12 seed12`. -/
theorem untwistedIdentityDouble_excludes_writheZeroBridge
    {k : Type} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam)
    (W : Ball4) (m : ℕ)
    (hdoubleS4 : Nonempty (fam.close4 (iterFamBdySum fam (m + 1) W) ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4)) :
    IsEmpty { B : WritheZeroDotted12Bridge k fam pkg // B.realizeGeometric12 B.seed12 = W } := by
  refine ⟨fun ⟨B, hW⟩ => ?_⟩
  rcases hdoubleS4 with ⟨φ⟩
  rw [← hW] at φ
  let X := iterFamBdySum fam (m + 1) (B.realizeGeometric12 B.seed12)
  let e : pkg.H X ≃ₗ[k] k :=
    (pkg.mapDiffeo (φ.trans fam.close4B4Diffeo.symm)).trans pkg.equivB4
  let idx0 : Fin (m + 1) → Bool := fun _ => false
  let idx1 : Fin (m + 1) → Bool := Function.update (fun _ => false) 0 true
  have hne : idx0 ≠ idx1 := by
    intro h; have h0 := congrFun h 0; simp [idx0, idx1] at h0
  have hprof := B.iterSurvivingProfile_linearIndependent m
  let emb : Fin 2 ↪ (Fin (m + 1) → Bool) :=
    { toFun := ![idx0, idx1]
      inj' := fun i j hij => by
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hne hij).elim
        · exact (hne hij.symm).elim
        · rfl }
  have hpair : LinearIndependent k (B.iterSurvivingProfile m ∘ emb) :=
    hprof.comp emb emb.injective
  have hlin_k : LinearIndependent k (e.toLinearMap ∘ (B.iterSurvivingProfile m ∘ emb)) :=
    hpair.map' e.toLinearMap (LinearEquiv.ker e)
  have hle := hlin_k.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_self] at hle
  omega

end TruthMines.SmoothPoincare4D
