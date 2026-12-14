/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.KirbyHandlebodyEvaluationBridge

/-!
# Torus Collar vs. Solid-Torus Filling Audit, Direct Two-Class Evaluation & Split-R1 Sharpness

Compact micro-module (~240 lines) addressing Early Draft Feedback #13 Risks 1–3 and Suggestions 1–3:

1. **Solid-Torus Meridian Filling Counterexample vs. Collar / Bar-Cylinder `SL₂(ℤ)` Incompressibility**:
   - `solidTorusMeridianFilling_coOriented_counterexample`: two co-oriented meridians `(1, 0)` on
     `T² = ∂(D² × S¹)` have nonzero torus class `(2, 0) ≠ (0, 0)` in `H₁(T²; ℤ)` yet vanish in
     `H₁(D² × S¹; ℤ)` (and in `H₁(B⁴; ℤ) = 0`), refuting any claim that `H₁ = 0` of an ambient
     filling alone forces opposite sheet orientations.
   - `incompressibleInclusion_nullHomologous_iff_oppositeOrientation` and
     `barCylinder_matchMatrix_incompressible_forces_oppositeOrientation`: for any `2`-torsion-free
     target `H₁(E; ℤ)`, vanishing in `H₁(E; ℤ)` forces `ε₁ = !ε₀` **if and only if** `i_*(pq) ≠ 0`,
     which holds unconditionally for every essential slope `pq ≠ (0, 0)` on all four 4D bar
     cylinders `B_{ij} ≅ T² × [0, 1]` (`det_matchMatrix = 1`).
2. **Direct Two-Class Linear-Independence Criterion Without Dimension-Transfer Detours**:
   - `injective_of_two_mapped_classes_linearIndependent` and
     `smoothLasagna_direct_twoClass_independence_yields_exotic_family`: keeping two concrete classes
     `c_plus, c_minus ∈ (geometricHandlebodySewedExtK ... true 1).H2` `k`-linearly independent under
     `ev` implies `Function.Injective ev` and `2^m ≤ finrank_k H(X₁^{♮ m})` directly, without passing
     through `evalInj_of_finrank_two` or `intrinsicGMSewedExtK`.
3. **Counit Injectivity of `planarSplitMap` & Split-Type R1 Raw Unshifted `H⁰ = 0` Sharpness**:
   - `planarSplitMap_injective_of_counit`, `r1LeftCurl_raw_unshifted_HZero_eq_zero`, and
     `oneUnknot_r1LeftCurl_no_unshifted_HZero_equiv`.
-/

namespace TruthMines.SmoothPoincare4D

open scoped Manifold ContDiff BigOperators TensorProduct

noncomputable section

universe u

/-! ## Section 1: Solid-Torus Meridian Filling Counterexample vs. Collar / Bar-Cylinder Incompressibility -/

section TorusCollarVsSolidTorusFillingAudit

/-- Boundary homology map `i_* : H₁(T²; ℤ) = ℤ × ℤ →+ H₁(D² × S¹; ℤ) = ℤ` (`(p, q) ↦ q`) for the
standard solid torus `D² × S¹`, where the meridian `(1, 0) = [∂D² × {*}]` generates `ker i_*`. -/
def solidTorusH1Inclusion : ℤ × ℤ →+ ℤ :=
  AddMonoidHom.snd ℤ ℤ

/-- **Solid-Torus Meridian Disk Filling Counterexample**:
two **co-oriented** parallel meridians `pq = (1, 0)` (`ε₀ = true, ε₁ = true`) on `T² = ∂(D² × S¹)`
have **nonzero** homology class `(2, 0) ≠ (0, 0)` on `T²`, yet map to `0` in `H₁(D² × S¹; ℤ)` (and
bound two disjoint meridian disks pushed into `B⁴` where `H₁(B⁴; ℤ) = 0`). -/
theorem solidTorusMeridianFilling_coOriented_counterexample :
    parallelTorusPairHomologyClass (1, 0) true true = (2, 0) ∧
      parallelTorusPairHomologyClass (1, 0) true true ≠ (0, 0) ∧
      solidTorusH1Inclusion (parallelTorusPairHomologyClass (1, 0) true true) = 0 :=
  ⟨by decide, by decide, rfl⟩

/-- **Exact Necessary-and-Sufficient Collar / Incompressibility Criterion**:
for any homomorphism `ι : ℤ × ℤ →+ G` into a `2`-torsion-free abelian group `G`, vanishing of the
parallel pair class in `G` is equivalent to `ε₁ = !ε₀` **if and only if** `ι pq ≠ 0`. -/
theorem incompressibleInclusion_nullHomologous_iff_oppositeOrientation
    {G : Type*} [AddCommGroup G] (hNo2Tors : ∀ g : G, (2 : ℤ) • g = 0 → g = 0)
    (ι : ℤ × ℤ →+ G) (pq : ℤ × ℤ) :
    (∀ ε₀ ε₁ : Bool, ι (parallelTorusPairHomologyClass pq ε₀ ε₁) = 0 ↔ ε₁ = !ε₀) ↔
      ι pq ≠ 0 := by
  have hmap : ∀ ε₀ ε₁ : Bool,
      ι (parallelTorusPairHomologyClass pq ε₀ ε₁) =
        ((boolSign ε₀ : ℤ) + (boolSign ε₁ : ℤ)) • ι pq := by
    intro ε₀ ε₁
    cases ε₀ <;> cases ε₁
    · have hpair : parallelTorusPairHomologyClass pq false false = -(pq + pq) := by
        ext <;> simp [parallelTorusPairHomologyClass, boolSign]
      rw [hpair, map_neg, map_add]; simp [boolSign, two_zsmul]
    · have hpair : parallelTorusPairHomologyClass pq false true = 0 := by
        ext <;> simp [parallelTorusPairHomologyClass, boolSign]
      rw [hpair, map_zero]; simp [boolSign]
    · have hpair : parallelTorusPairHomologyClass pq true false = 0 := by
        ext <;> simp [parallelTorusPairHomologyClass, boolSign]
      rw [hpair, map_zero]; simp [boolSign]
    · have hpair : parallelTorusPairHomologyClass pq true true = pq + pq := by
        ext <;> simp [parallelTorusPairHomologyClass, boolSign]
      rw [hpair, map_add]; simp [boolSign, two_zsmul]
  constructor
  · intro hiff hzero
    have hfalse := (hiff true true).mp (by rw [hmap, hzero, smul_zero])
    cases hfalse
  · intro hne ε₀ ε₁
    rw [hmap]
    cases ε₀ <;> cases ε₁
    · simp only [boolSign, Bool.not_false, Bool.false_eq_true, iff_false]
      intro h0
      have hz : -((2 : ℤ) • ι pq) = 0 := by
        simpa [neg_zsmul] using h0
      rw [neg_eq_zero] at hz
      exact hne (hNo2Tors (ι pq) hz)
    · simp [boolSign]
    · simp [boolSign]
    · simp only [boolSign, Bool.not_true, Bool.true_eq_false, iff_false]
      intro h0
      exact hne (hNo2Tors (ι pq) (by simpa using h0))

/-- Induced `H₁(T²; ℤ) = ℤ × ℤ →+ ℤ × ℤ` transport of a 4D bar cylinder `matchMatrix k ε`. -/
def matchMatrixH1Map (k ε : ℤ) : ℤ × ℤ →+ ℤ × ℤ where
  toFun pq :=
    (matchMatrix k ε 0 0 * pq.1 + matchMatrix k ε 0 1 * pq.2,
     matchMatrix k ε 1 0 * pq.1 + matchMatrix k ε 1 1 * pq.2)
  map_zero' := by simp
  map_add' a b := by ext <;> dsimp <;> ring

/-- **4D Bar-Cylinder `SL₂(ℤ)` Incompressibility Forces Opposite Sheet Orientations**:
on every 4D bar cylinder `B_{ij} ≅ T² × [0, 1]` (`det_matchMatrix = 1`), `matchMatrixH1Map k ε`
has trivial kernel, so every essential seam slope `pq ≠ (0, 0)` satisfies
`matchMatrixH1Map k ε (parallelTorusPairHomologyClass pq ε₀ ε₁) = (0, 0) ↔ ε₁ = !ε₀`. -/
theorem barCylinder_matchMatrix_incompressible_forces_oppositeOrientation
    (k ε : ℤ) (hε : ε ^ 2 = 1) (pq : ℤ × ℤ) (hpq : pq ≠ (0, 0)) :
    matchMatrixH1Map k ε pq ≠ (0, 0) ∧
      (∀ ε₀ ε₁ : Bool,
        matchMatrixH1Map k ε (parallelTorusPairHomologyClass pq ε₀ ε₁) = (0, 0) ↔ ε₁ = !ε₀) := by
  have hdet := det_matchMatrix k ε hε
  have hdet_exp :
      matchMatrix k ε 0 0 * matchMatrix k ε 1 1 -
        matchMatrix k ε 0 1 * matchMatrix k ε 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hne : matchMatrixH1Map k ε pq ≠ (0, 0) := by
    intro h0
    have h1 : matchMatrix k ε 0 0 * pq.1 + matchMatrix k ε 0 1 * pq.2 = 0 :=
      congrArg Prod.fst h0
    have h2 : matchMatrix k ε 1 0 * pq.1 + matchMatrix k ε 1 1 * pq.2 = 0 :=
      congrArg Prod.snd h0
    have hp0 : pq.1 = 0 := by
      linear_combination matchMatrix k ε 1 1 * h1 - matchMatrix k ε 0 1 * h2 - pq.1 * hdet_exp
    have hq0 : pq.2 = 0 := by
      linear_combination -matchMatrix k ε 1 0 * h1 + matchMatrix k ε 0 0 * h2 - pq.2 * hdet_exp
    exact hpq (Prod.ext hp0 hq0)
  refine ⟨hne, ?_⟩
  exact (incompressibleInclusion_nullHomologous_iff_oppositeOrientation
    (fun ⟨g1, g2⟩ hg => by
      have h1 : g1 + g1 = 0 := by simpa [two_zsmul] using congrArg Prod.fst hg
      have h2 : g2 + g2 = 0 := by simpa [two_zsmul] using congrArg Prod.snd hg
      exact Prod.ext (by simp; omega) (by simp; omega))
    (matchMatrixH1Map k ε) pq).mpr hne

end TorusCollarVsSolidTorusFillingAudit

/-! ## Section 2: Direct Two-Class Linear Independence Criterion & Split-R1 Sharpness -/

section DirectTwoClassAndSplitR1Audit

/-- **Direct Two-Class Linear-Independence Evaluation Theorem**:
for *any* `2`-dimensional `k`-vector space `U` (`finrank_k U = 2`) and any `k`-linear map
`ev : U →ₗ[k] W`, linear independence of `![ev c_plus, ev c_minus]` in `W` directly implies
`![c_plus, c_minus]` is a `k`-basis of `U` and `Function.Injective ev`. -/
theorem injective_of_two_mapped_classes_linearIndependent
    {k : Type*} [Field k] {U W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (hdim : Module.finrank k U = 2)
    (ev : U →ₗ[k] W) (c_plus c_minus : U)
    (hind : LinearIndependent k ![ev c_plus, ev c_minus]) :
    LinearIndependent k ![c_plus, c_minus] ∧ Function.Injective ev := by
  have hcomp : ![ev c_plus, ev c_minus] = ev ∘ ![c_plus, c_minus] := by
    funext i; fin_cases i <;> rfl
  have hindU : LinearIndependent k ![c_plus, c_minus] := by
    rw [hcomp] at hind
    exact LinearIndependent.of_comp ev hind
  have : FiniteDimensional k U :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank k U)
  let bU : Module.Basis (Fin 2) k U :=
    basisOfLinearIndependentOfCardEqFinrank hindU (by simp [hdim])
  refine ⟨hindU, ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hbu : u = bU.repr u 0 • c_plus + bU.repr u 1 • c_minus := by
    have hsum := (bU.sum_repr u).symm
    rw [Fin.sum_univ_two] at hsum
    simpa [bU, coe_basisOfLinearIndependentOfCardEqFinrank] using hsum
  have hev0 : bU.repr u 0 • ev c_plus + bU.repr u 1 • ev c_minus = 0 := by
    have h1 := congrArg ev hbu
    rw [hu, map_add, map_smul, map_smul] at h1
    exact h1.symm
  have hsum0 : ∑ i : Fin 2, bU.repr u i • (![ev c_plus, ev c_minus] i) = 0 := by
    rw [Fin.sum_univ_two]; exact hev0
  have hr0 : bU.repr u 0 = 0 :=
    Fintype.linearIndependent_iff.mp hind (bU.repr u) hsum0 0
  have hr1 : bU.repr u 1 = 0 :=
    Fintype.linearIndependent_iff.mp hind (bU.repr u) hsum0 1
  rw [hbu, hr0, hr1, zero_smul, zero_smul, add_zero]

/-- **Direct Two-Class `SmoothLasagnaFunctorPackage` Exotic 4-Sphere Theorem**:
directly connects linear independence of two evaluated classes `![ev c_plus, ev c_minus]` from
`(geometricHandlebodySewedExtK ... true 1).H2` in `pkg.H X₁` to `2^m ≤ finrank_k H(X₁^{♮ m})` and
`ExoticFourSphere`, without `evalInj_of_finrank_two` or `intrinsicGMSewedExtK`. -/
theorem smoothLasagna_direct_twoClass_independence_yields_exotic_family
    {k : Type} [Field k] [CharZero k]
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (pkg : SmoothLasagnaFunctorPackage k fam)
    (X₁ : Ball4)
    {V : Type} [CommRing V]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V) (w_V : Vˣ)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (gpkg : GeometricTorusSeamDVRPackage resV π ι_kV w_V F_V F_k hFV_red 1)
    (ev : (geometricHandlebodySewedExtK resV hFV_red w_V gpkg.h2_k true 1).H2 →ₗ[k] pkg.H X₁)
    (c_plus c_minus : (geometricHandlebodySewedExtK resV hFV_red w_V gpkg.h2_k true 1).H2)
    (hind : LinearIndependent k ![ev c_plus, ev c_minus]) :
    Function.Injective ev ∧
      (∀ m : ℕ, 2 ^ m ≤
        Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁))) ∧
      (∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ →
        IsEmpty (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m₁ X₁) ≃ₘ⟮𝓡 4, 𝓡 4⟯
          fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m₂ X₁))) ∧
      (∀ {m : ℕ}, 1 ≤ m →
        Nonempty (ContinuousMap.HomotopyEquiv
          (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) (StandardSphere 4)) →
        ExoticFourSphere (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) ∧
          ¬ SmoothPoincareConjecture4D) := by
  have hdim2 : Module.finrank k
      (geometricHandlebodySewedExtK resV hFV_red w_V gpkg.h2_k true 1).H2 = 2 :=
    gpkg.pos_sewed_finrank_H2_eq.trans (pow_one 2)
  have hinj : Function.Injective ev :=
    (injective_of_two_mapped_classes_linearIndependent hdim2 ev c_plus c_minus hind).2
  have hX₁ : 2 ≤ pkg.toSkeinLasagnaSystem.lasagnaDim X₁ := by
    change 2 ≤ Module.finrank k (pkg.H X₁)
    rw [← hdim2]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  refine ⟨hinj, ?_, ?_, ?_⟩
  · intro m
    exact lasagnaDim_iterBdySum_ge_pow pkg.toSkeinLasagnaSystem X₁ hX₁ m
  · intro m₁ m₂ hne
    refine ⟨fun φ => ?_⟩
    exact infinitely_many_pairwise_non_diffeomorph_powers_of_ge_two
      pkg.toSkeinLasagnaSystem hX₁ hne ⟨φ⟩
  · intro m hm hheq
    have hpow : 2 ^ m ≤
        Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) :=
      lasagnaDim_iterBdySum_ge_pow pkg.toSkeinLasagnaSystem X₁ hX₁ m
    have h2le : 2 ≤ 2 ^ m := by
      have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      simpa using h1
    have hex : ExoticFourSphere (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) :=
      { homotopyEquiv := hheq
        not_diffeomorph := ⟨fun φ => by
          let ψ : fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁) ≃ₘ⟮𝓡 4, 𝓡 4⟯
              fam.close4 fam.B4 := φ.trans fam.close4B4Diffeo.symm
          have hfin : Module.finrank k
              (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) = 1 := by
            rw [(pkg.mapDiffeo ψ).finrank_eq, pkg.finrank_B4]
          omega⟩ }
    exact ⟨hex, not_smoothPoincareConjecture4D_iff_exists_exoticFourSphere.mpr
      ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, hex⟩⟩

/-- **Counit Left-Inverse Implies `planarSplitMap` Is Injective Over Every Commutative Ring `R`**. -/
theorem planarSplitMap_injective_of_counit (R : Type u) [CommRing R] (h t : R) :
    Function.Injective (planarSplitMap (R := R) h t) ∧
      LinearMap.ker (planarSplitMap (R := R) h t) = ⊥ := by
  have hinj : Function.Injective (planarSplitMap (R := R) h t) := fun x y hxy => by
    have hx := (planar_barNatan_frobenius_identities h t x 1).2.2.1
    have hy := (planar_barNatan_frobenius_identities h t y 1).2.2.1
    rw [← hx, ← hy, hxy]
  exact ⟨hinj, LinearMap.ker_eq_bot.mpr hinj⟩

/-- **Split-Type (Left-Curl) R1 Raw Unshifted `H⁰ = 0` Theorem**:
in the unshifted Hamming-weight complex `toNatCochainComplex`, `H⁰(D.r1LeftCurl d₀ hd₀) = 0`
for *every* diagram `D`, *every* crossing-free dart `d₀`, and *every* commutative ring `R`. -/
theorem r1LeftCurl_raw_unshifted_HZero_eq_zero
    (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀)
    (z : ((D.r1LeftCurl d₀ hd₀).toNatCochainComplex R h t).HZero) :
    z = 0 := by
  let E := diagram_reidemeister1_left_shifted_natChainHomotopyEquiv R h t D d₀ hd₀
  let eH0 := E.HZeroLinearEquiv
  apply eH0.injective
  rw [map_zero]
  exact shiftSuccNatComplex_HZero_eq_zero (D.toNatCochainComplex R h t) (eH0 z)

/-- Exact `R`-linear basis equivalence `H⁰(oneUnknotDiagram; R, h, t) ≃ₗ[R] (Fin 2 → R)`. -/
def oneUnknotHZeroEquiv (R : Type u) [CommRing R] (h t : R) :
    (oneUnknotDiagram.toNatCochainComplex R h t).HZero ≃ₗ[R] (Fin 2 → R) where
  toFun z :=
    let f := diagramObjZeroEquiv R h t oneUnknotDiagram z.1
    ![f (fun _ => false), f (fun _ => true)]
  map_add' x y := by
    have hm : diagramObjZeroEquiv R h t oneUnknotDiagram (x + y).1 =
        diagramObjZeroEquiv R h t oneUnknotDiagram x.1 +
          diagramObjZeroEquiv R h t oneUnknotDiagram y.1 := map_add _ x.1 y.1
    funext i; fin_cases i <;>
      (dsimp only; rw [hm]; simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one])
  map_smul' r x := by
    have hm : diagramObjZeroEquiv R h t oneUnknotDiagram (r • x).1 =
        r • diagramObjZeroEquiv R h t oneUnknotDiagram x.1 := map_smul _ r x.1
    funext i; fin_cases i <;>
      (dsimp only; rw [hm]; simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one])
  invFun v :=
    ⟨(diagramObjZeroEquiv R h t oneUnknotDiagram).symm
      (fun σ => if σ ⟨0, by decide⟩ = false then v 0 else v 1), by
      rw [LinearMap.mem_ker]
      funext w
      have hw := w.2
      have h0 : cubeWeight w.1 = 0 := by simp [cubeWeight]
      omega⟩
  left_inv z := by
    apply Subtype.ext
    apply (diagramObjZeroEquiv R h t oneUnknotDiagram).injective
    dsimp only
    rw [(diagramObjZeroEquiv R h t oneUnknotDiagram).apply_symm_apply]
    funext σ
    have hσ : σ = (fun _ => σ ⟨0, by decide⟩) := by
      funext c; rcases c with ⟨x, _⟩; fin_cases x; rfl
    cases h0 : σ ⟨0, by decide⟩
    · simp only [↓reduceIte, Matrix.cons_val_zero]
      exact congrArg (diagramObjZeroEquiv R h t oneUnknotDiagram z.1) (hσ.trans (by rw [h0])).symm
    · simp only [Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_one]
      exact congrArg (diagramObjZeroEquiv R h t oneUnknotDiagram z.1) (hσ.trans (by rw [h0])).symm
  right_inv v := by
    funext i; dsimp only
    rw [(diagramObjZeroEquiv R h t oneUnknotDiagram).apply_symm_apply]
    fin_cases i <;> simp

/-- **Unshifted Split-R1 Degree-`0` Non-Equivalence Sharpness Theorem**:
over *every* nontrivial commutative ring `R` and *all* `(h, t) ∈ R × R`, raw unshifted
`H⁰(oneUnknotDiagram.r1LeftCurl)` (`= 0`) is **not** `R`-linearly isomorphic to
`H⁰(oneUnknotDiagram)` (`≃ R²`). -/
theorem oneUnknot_r1LeftCurl_no_unshifted_HZero_equiv
    (R : Type u) [CommRing R] [Nontrivial R] (h t : R) :
    ¬ Nonempty
      (((oneUnknotDiagram.r1LeftCurl 0 (fun i => Fin.elim0 i)).toNatCochainComplex R h t).HZero ≃ₗ[R]
        (oneUnknotDiagram.toNatCochainComplex R h t).HZero) := by
  rintro ⟨e⟩
  let eAll := e.trans (oneUnknotHZeroEquiv R h t)
  let v1 : Fin 2 → R := ![1, 0]
  have hz0 : eAll.symm v1 = 0 :=
    r1LeftCurl_raw_unshifted_HZero_eq_zero R h t oneUnknotDiagram 0 (fun i => Fin.elim0 i)
      (eAll.symm v1)
  have hv0 : v1 = 0 := by
    rw [← eAll.apply_symm_apply v1, hz0, map_zero]
  exact one_ne_zero (congrFun hv0 0)

end DirectTwoClassAndSplitR1Audit

end

end TruthMines.SmoothPoincare4D
