module

public import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelBundle
public import TruthMines.Core.Geometry.Hodge.ChernWeil.BundleChernOperations
public import TruthMines.Core.Geometry.Hodge.ChernWeil.ProjectorDegreeTwo
public import TruthMines.Core.Geometry.Hodge.ComplexTori.AppellHumbertChern
public import TruthMines.Core.Geometry.Hodge.HodgeCovectorWedge

/-!
# Exact Chern Character, Rationality, and Horizontal `(p, p)`-Purity of `E₀` (`Task D3`)

Establishes all Chern-character properties of the untwisted rank-`4` native holomorphic witness
bundle `ppavWitnessBundle g hg` (`g ≥ 3`) required by `Claim.markmanQuestion11_4Disproof`:
1. Multilinear pigeonhole vanishing for alternating covectors factoring through `ℂ` (`2 < 4`,
   yielding `η_d ∧ η_d = 0`) or through `AbelianCover 3` (`6 < 2n` for `n ≥ 4`), together with the
   universal rank-`1` native bundle Chern character power law
   `(n.factorial : ℝ) • ch_n(L) = (c₁(L)^n)_n` and
   `6 * bundleTotalChernCharacter L = 6 + 6 c₁ + 3 c₁² + c₁³` when `c₁^n = 0` for `n ≥ 4`.
2. Smooth matrix-cocycle vector bundles `cocycleBundleCore L J` on `ComplexTorus L`, invariance of
   `bundleTotalChernCharacter` under smooth matrix gauge transformations, additivity across split
   exact / block-diagonal decompositions via `SmoothProjectorRep.ofProjectiveModule`, and `C^∞`
   identification of unit-norm-character-twisted line-bundle cocycles with
   `AppellHumbert.LineFiber`.
3. Explicit equivariant `C^∞` Hermitian splitting `E₀ ⊕ ℱ̃_6 ≃_{C^∞} ℰ̃_{10}` via the positive
   diagonal inverse metric `D_{10}(z)` and `2 × 2` level-`2` theta diagonalization `ppavPhi2`,
   proving for all `g ≥ 3`:
   `3 * bundleTotalChernCharacter (ppavWitnessBundle g hg) = 12 - 6 * θ_g ^ 2 - 4 * θ_g ^ 3`,
   `bundleChernCharacterComponent (ppavWitnessBundle g hg) 1 = 0`, specialization to
   `principalThetaClass (ppavPeriodData 3)` at `g = 3`, lattice `ℚ`-rationality, and horizontal
   Hodge `(p, p)`-purity across all `t ∈ (ppavPeriodData g).base`.
-/

@[expose] public section

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum ComplexConjugate

noncomputable section

local instance instClosedFormsAddCommGroupLocal
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (k : ℕ) :
    AddCommGroup ↥(closedForms (E := E) (M := M) k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M k) (closedForms (E := E) (M := M) k)

/-! ### 1. Multilinear pigeonhole vanishing & universal rank-`1` Chern character power law -/

/-- Any continuous alternating `k`-covector factoring through a real vector space `W` spanned over
`ℝ` by `m < k` vectors vanishes identically by the pigeonhole principle. -/
theorem alt_eq_zero_of_span_lt
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m k : ℕ} (hmk : m < k) (e : Fin m → W)
    (hspan : ∀ y : W, ∃ c : Fin m → ℝ, y = ∑ a : Fin m, c a • e a)
    (B : W [⋀^Fin k]→L[ℝ] ℂ) (proj : E →L[ℝ] W) :
    B.compContinuousLinearMap proj = 0 := by
  ext v
  change B (proj ∘ v) = 0
  choose c hc using fun j : Fin k => hspan (proj (v j))
  have hv : (proj ∘ v) = fun j : Fin k => ∑ a : Fin m, c j a • e a := by
    funext j; exact hc j
  rw [hv]
  change B.toAlternatingMap.toMultilinearMap (fun j : Fin k => ∑ a : Fin m, c j a • e a) = 0
  rw [MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [MultilinearMap.map_smul_univ]
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin k) := by simpa using hmk
  obtain ⟨j₁, j₂, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hzero : B.toAlternatingMap (fun j : Fin k => e (f j)) = 0 :=
    B.toAlternatingMap.map_eq_zero_of_eq (fun j => e (f j)) (congrArg e hfeq) hjne
  change (∏ i : Fin k, c i (f i)) • B.toAlternatingMap (fun j : Fin k => e (f j)) = 0
  rw [hzero, smul_zero]

theorem complex_span_fin2 (z : ℂ) :
    ∃ c : Fin 2 → ℝ, z = ∑ a : Fin 2, c a • (![(1 : ℂ), Complex.I] a) := by
  refine ⟨![z.re, z.im], ?_⟩
  rw [Fin.sum_univ_two]
  simp [Complex.real_smul, Complex.re_add_im]

/-- Six-element real basis `(e₀, e₁, e₂, i e₀, i e₁, i e₂)` of `AbelianCover 3`. -/
def ppavRealBasis6 (a : Fin 6) : AbelianCover 3 :=
  if h : a.val < 3 then
    Pi.single ⟨a.val, h⟩ (1 : ℂ)
  else
    Pi.single ⟨a.val - 3, by omega⟩ Complex.I

theorem abelianCover3_span_fin6 (y : AbelianCover 3) :
    ∃ c : Fin 6 → ℝ,
      y = ∑ a : Fin 6, c a • ppavRealBasis6 a := by
  refine ⟨fun a =>
    if h : a.val < 3 then (y ⟨a.val, h⟩).re else (y ⟨a.val - 3, by omega⟩).im, ?_⟩
  funext d
  simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_six, ppavRealBasis6]
  fin_cases d <;>
    (apply Complex.ext <;> simp [Complex.real_smul])

/-- The exterior square of any `2`-covector pulled back from `ℂ` vanishes (`2 < 4`). -/
theorem wedgeCovector_self_eq_zero_of_comp_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (proj : E →L[ℝ] ℂ) :
    wedgeCovector (B.compContinuousLinearMap proj) (B.compContinuousLinearMap proj) = 0 := by
  rw [← wedgeCovector_compContinuousLinearMap]
  exact alt_eq_zero_of_span_lt (by norm_num : 2 < 2 + 2) ![(1 : ℂ), Complex.I]
    complex_span_fin2 (wedgeCovector B B) proj

/-- Any `k`-covector with `6 < k` pulled back from `AbelianCover 3` vanishes (`6 < k`). -/
theorem covector_eq_zero_of_comp_cover3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 6 < k) (B : AbelianCover 3 [⋀^Fin k]→L[ℝ] ℂ)
    (proj : E →L[ℝ] AbelianCover 3) :
    B.compContinuousLinearMap proj = 0 :=
  alt_eq_zero_of_span_lt hk ppavRealBasis6 abelianCover3_span_fin6 B proj

/-- `torusSmoothDeRhamClass` intertwines `wedgeCovector` with `deRhamCup`. -/
theorem torusSmoothDeRhamClass_cup
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] {k l : ℕ}
    (a : V [⋀^Fin k]→L[ℝ] ℂ) (b : V [⋀^Fin l]→L[ℝ] ℂ) :
    letI := torusChartedSpace L
    letI := torus_isRealManifold L
    deRhamCup (torusSmoothDeRhamClass L k a) (torusSmoothDeRhamClass L l b) =
      torusSmoothDeRhamClass L (k + l) (wedgeCovector a b) := by
  let _ := torusChartedSpace L
  let _ := torus_isRealManifold L
  rw [torusSmoothDeRhamClass_apply, torusSmoothDeRhamClass_apply, torusSmoothDeRhamClass_apply,
    deRhamCup_class]
  apply congrArg deRhamClass
  apply Subtype.ext
  apply SmoothForm.ext
  funext x
  rw [closedWedge_val, SmoothForm.wedge_field,
    Semiregularity.Torus.invariant_field,
    Semiregularity.Torus.invariant_field,
    Semiregularity.Torus.invariant_field]
  rfl

private theorem of_cast_smoothForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k l : ℕ} (h : k = l) (a : SmoothForm E M k) :
    DirectSum.of (SmoothForm E M) l (cast (congrArg (SmoothForm E M) h) a) =
      DirectSum.of (SmoothForm E M) k a := by
  cases h; rfl

private theorem wedge_degreeZero_right_field
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (a : SmoothForm E M k) (b : SmoothForm E M 0) (x : M) (w : Fin k → E) :
    (a.wedge b).field x w = a.field x w * b.field x Fin.elim0 := by
  have heq : DirectSum.of (SmoothForm E M) k (a.wedge b) =
      DirectSum.of (SmoothForm E M) (0 + k) (b.wedge a) := by
    change DirectSum.of (SmoothForm E M) (k + 0) (a.wedge b) = _
    rw [← smoothExterior_of_mul, ← smoothExterior_of_mul]
    exact (SmoothFormMatrix.zeroForm_commute b (DirectSum.of (SmoothForm E M) k a)).symm.eq
  have hcast : a.wedge b = cast (congrArg (SmoothForm E M) (Nat.zero_add k)) (b.wedge a) := by
    apply DirectSum.of_injective (β := SmoothForm E M) k
    rw [of_cast_smoothForm (Nat.zero_add k), heq]
  have hba := wedge_degreeZero_field b a x w
  have hcast_eval : ∀ {m n : ℕ} (h : m = n) (η : SmoothForm E M m) (v : Fin n → E),
      (cast (congrArg (SmoothForm E M) h) η).field x v =
        η.field x (v ∘ finCongr h) := by
    intro m n h η v; cases h; rfl
  rw [hcast, hcast_eval (Nat.zero_add k), hba, mul_comm]

private theorem evenDegree_commute_exterior
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    (a : SmoothForm E M (2 * n)) (z : SmoothExteriorRing E M) :
    Commute (DirectSum.of (SmoothForm E M) (2 * n) a) z := by
  refine DirectSum.induction_on z (Commute.zero_right _) (fun k b => ?_) (fun _ _ hx hy => hx.add_right hy)
  show DirectSum.of (SmoothForm E M) (2 * n) a * DirectSum.of (SmoothForm E M) k b =
    DirectSum.of (SmoothForm E M) k b * DirectSum.of (SmoothForm E M) (2 * n) a
  rw [smoothExterior_of_mul, smoothExterior_of_mul,
    ← of_cast_smoothForm (Nat.add_comm k (2 * n)) (b.wedge a), SmoothForm.wedge_swap a b]
  have hs : (-1 : ℝ) ^ (2 * n * k) = 1 := by rw [Nat.mul_assoc, pow_mul]; norm_num
  rw [hs, one_smul]

/-- Closed-form powers of a closed `2`-form in `closedForms (2 * n)`. -/
def closedFormPow
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (η : ↥(closedForms (E := E) (M := M) 2)) :
    (n : ℕ) → ↥(closedForms (E := E) (M := M) (2 * n))
  | 0 => closedConstantZeroForm 1
  | n + 1 => closedWedge (closedFormPow η n) η

private theorem of_closedFormPow
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (η : ↥(closedForms (E := E) (M := M) 2)) (n : ℕ) :
    DirectSum.of (SmoothForm E M) (2 * n) (closedFormPow η n).val =
      (DirectSum.of (SmoothForm E M) 2 η.val) ^ n := by
  induction n with
  | zero =>
      simp only [closedFormPow, Nat.mul_zero, pow_zero, closedConstantZeroForm_val]
      exact (DirectSum.one_def (SmoothForm E M)).symm
  | succ n ih =>
      have hdeg : 2 * (n + 1) = 2 * n + 2 := by ring
      change DirectSum.of (SmoothForm E M) (2 * n + 2) (closedWedge (closedFormPow η n) η).val = _
      rw [closedWedge_val, ← smoothExterior_of_mul, ih, pow_succ]

private theorem evenCup_zero_left
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {i j : ℕ} (b : EvenDeRhamGrade E M j) :
    evenCup (0 : EvenDeRhamGrade E M i) b = 0 := by
  rw [evenCup_eq]
  refine Quotient.inductionOn b fun y => ?_
  have hy_eq : (⟦y⟧ : SmoothDeRhamCohomology (E := E) (M := M) (2 * j)) = deRhamClass y := rfl
  have h0 : closedWedge (0 : ↥(closedForms (E := E) (M := M) (2 * i))) y = 0 := by
    apply Subtype.ext
    rw [closedWedge_val, Submodule.coe_zero, Submodule.coe_zero]
    exact (SmoothForm.wedgeFixedRight y.val).map_zero
  rw [hy_eq, ← deRhamClass_zero (2 * i), deRhamCup_class, h0, deRhamClass_zero]
  have hcast : ∀ {k l : ℕ} (h : k = l),
      cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) h) 0 = 0 := by
    intro k l h; cases h; rfl
  exact hcast (by ring)

private theorem evenCup_zero_right
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {i j : ℕ} (a : EvenDeRhamGrade E M i) :
    evenCup a (0 : EvenDeRhamGrade E M j) = 0 := by
  rw [evenCup_eq]
  refine Quotient.inductionOn a fun x => ?_
  have hx_eq : (⟦x⟧ : SmoothDeRhamCohomology (E := E) (M := M) (2 * i)) = deRhamClass x := rfl
  have h0 : closedWedge x (0 : ↥(closedForms (E := E) (M := M) (2 * j))) = 0 := by
    apply Subtype.ext
    rw [closedWedge_val, Submodule.coe_zero, Submodule.coe_zero]
    exact (SmoothForm.wedgeFixedLeft x.val).map_zero
  rw [hx_eq, ← deRhamClass_zero (2 * j), deRhamCup_class, h0, deRhamClass_zero]
  have hcast : ∀ {k l : ℕ} (h : k = l),
      cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) h) 0 = 0 := by
    intro k l h; cases h; rfl
  exact hcast (by ring)

private theorem evenGrade_pow_apply
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (η : ↥(closedForms (E := E) (M := M) 2)) (n : ℕ) :
    ((DirectSum.of (EvenDeRhamGrade E M) 1 (deRhamClass η)) ^ n) n =
      deRhamClass (closedFormPow η n) := by
  induction n with
  | zero =>
      rw [pow_zero, evenSmoothDeRham_one, DirectSum.of_eq_same, closedFormPow,
        deRhamConstant_eq_class]
  | succ n ih =>
      rw [pow_succ]
      let a := (DirectSum.of (EvenDeRhamGrade E M) 1 (deRhamClass η)) ^ n
      have hmul : (a * DirectSum.of (EvenDeRhamGrade E M) 1 (deRhamClass η)) (n + 1) =
          evenCup (a n) (deRhamClass η) := by
        have hsupp : ∀ m : ℕ, m ≠ 1 →
            (DirectSum.of (EvenDeRhamGrade E M) 1 (deRhamClass η)) m = 0 := by
          intro m hm; exact DirectSum.of_eq_of_ne _ _ _ hm
        rw [evenDeRham_mul_apply]
        have hpair : (⟨(n, 1), Finset.mem_antidiagonal.mpr rfl⟩ :
            ↥(Finset.antidiagonal (n + 1))) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.sum_eq_single ⟨(n, 1), Finset.mem_antidiagonal.mpr rfl⟩]
        · simp only [DirectSum.of_eq_same, cast_eq]
        · intro p _ hp
          have hp2 : p.val.2 ≠ 1 := by
            intro h2
            have h1 : p.val.1 = n := by
              have := Finset.mem_antidiagonal.mp p.property; omega
            exact hp (Subtype.ext (Prod.ext h1 h2))
          rw [hsupp p.val.2 hp2, evenCup_zero_right]
          have hcast0 : ∀ {i j : ℕ} (h : i = j),
              cast (congrArg (EvenDeRhamGrade E M) h) (0 : EvenDeRhamGrade E M i) = 0 := by
            intro i j h; cases h; rfl
          exact hcast0 (Finset.mem_antidiagonal.mp p.property)
        · intro h; exact (h hpair).elim
      rw [hmul, ih, evenCup_eq, deRhamCup_class]
      rfl

/-- **Universal rank-`1` Chern character power law**: for any native smooth complex line bundle
(`κ = Unit`) over a compact manifold `M`, `(n! : ℝ) • ch_n(V) = (ch₁(V)^n)_n` for every `n : ℕ`. -/
theorem rankOne_factorial_smul_chern
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M]
    {V : M → Type*} [TopologicalSpace (TotalSpace (Unit → ℂ) V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [FiberBundle (Unit → ℂ) V] [VectorBundle ℝ (Unit → ℂ) V]
    [VectorBundle ℂ (Unit → ℂ) V] [ContMDiffVectorBundle ∞ (Unit → ℂ) V 𝓘(ℝ, E)]
    (n : ℕ) :
    (n.factorial : ℝ) •
        bundleChernCharacterComponent (E := E) (M := M) (κ := Unit) (V := V) n =
      ((DirectSum.of (EvenDeRhamGrade E M) 1
          (bundleChernCharacterComponent (E := E) (M := M) (κ := Unit) (V := V) 1)) ^ n) n := by
  classical
  let q := chosenWeightedBundleCharts (E := E) (M := M) (κ := Unit) (V := V)
  let c := q.2
  let p := c.projector
  let hp := c.isProjector
  rw [bundleChernCharacterComponent_eq c n, bundleChernCharacterComponent_eq c 1,
    WeightedBundleCharts.chernComponent_eq_projector,
    WeightedBundleCharts.chernComponent_eq_projector,
    SmoothFormMatrix.projectorChernClass_eq, SmoothFormMatrix.projectorChernClass_eq,
    evenGrade_pow_apply]
  let P := SmoothFormMatrix.ofHomogeneous p
  let T := SmoothFormMatrix.ofHomogeneous (SmoothFormMatrix.exteriorDerivative p)
  have hP : P * P = P := SmoothFormMatrix.ofHomogeneous_projector hp
  have hPT : P * T + T * P = T := SmoothFormMatrix.ofHomogeneous_derivative_projector hp
  have hcomm_T2 : P * T ^ 2 = T ^ 2 * P := by
    have hL : P * T ^ 2 + T * P * T = T ^ 2 := by
      calc P * T ^ 2 + T * P * T = (P * T + T * P) * T := by simp only [sq, add_mul, mul_assoc]
        _ = T ^ 2 := by rw [hPT, sq]
    have hR : T * P * T + T ^ 2 * P = T ^ 2 := by
      calc T * P * T + T ^ 2 * P = T * (P * T + T * P) := by simp only [sq, mul_add, mul_assoc]
        _ = T ^ 2 := by rw [hPT, sq]
    calc P * T ^ 2 = (P * T ^ 2 + T * P * T) - T * P * T := by abel
      _ = (T * P * T + T ^ 2 * P) - T * P * T := by rw [hL, hR]
      _ = T ^ 2 * P := by abel
  let B₂ := SmoothFormMatrix.wedge
    (SmoothFormMatrix.exteriorDerivative p) (SmoothFormMatrix.exteriorDerivative p)
  generalize hQ₂_def :
      (SmoothFormMatrix.wedge B₂ p : Matrix (↥q.1 × Unit) (↥q.1 × Unit) (SmoothForm E M 2)) = Q₂
  have hQ₂_hom : SmoothFormMatrix.ofHomogeneous Q₂ = P * T ^ 2 := by
    rw [← hQ₂_def, SmoothFormMatrix.ofHomogeneous_wedge, SmoothFormMatrix.ofHomogeneous_wedge,
      ← sq]
    exact hcomm_T2.symm
  let τ₁ : SmoothForm E M 2 := SmoothFormMatrix.projectorCurvatureForm p 1
  have hof_trace : ∀ (A : Matrix (↥q.1 × Unit) (↥q.1 × Unit) (SmoothForm E M 2)),
      Matrix.trace (SmoothFormMatrix.ofHomogeneous A) =
        DirectSum.of (SmoothForm E M) 2 (Matrix.trace A) := by
    intro A
    simp only [Matrix.trace, Matrix.diag, SmoothFormMatrix.ofHomogeneous_apply]
    exact (map_sum (DirectSum.of (SmoothForm E M) 2) (fun i => A i i) Finset.univ).symm
  have hτ₁_eq : τ₁ = Matrix.trace Q₂ := by
    apply DirectSum.of_injective (β := SmoothForm E M) 2
    rw [← hof_trace Q₂, hQ₂_hom]
    simpa [τ₁] using SmoothFormMatrix.of_projectorCurvatureForm hp 1
  have hQ₂_right : SmoothFormMatrix.wedge Q₂ p = Q₂ := by
    apply SmoothFormMatrix.ofHomogeneous_injective
    dsimp only
    rw [SmoothFormMatrix.ofHomogeneous_wedge, hQ₂_hom, hcomm_T2, mul_assoc, hP]
  have hQ₂_left : ∀ i j, Q₂ i j = ∑ k, (Q₂ k j).wedge (p i k) := by
    intro i j
    apply DirectSum.of_injective (β := SmoothForm E M) 2
    rw [map_sum]
    have hsum : (∑ k, DirectSum.of (SmoothForm E M) 2 ((Q₂ k j).wedge (p i k))) =
        (P * SmoothFormMatrix.ofHomogeneous Q₂) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [P]
      rw [SmoothFormMatrix.ofHomogeneous_apply, SmoothFormMatrix.ofHomogeneous_apply]
      change DirectSum.of (SmoothForm E M) (2 + 0) ((Q₂ k j).wedge (p i k)) =
        DirectSum.of (SmoothForm E M) 0 (p i k) * DirectSum.of (SmoothForm E M) 2 (Q₂ k j)
      rw [← smoothExterior_of_mul]
      exact (SmoothFormMatrix.zeroForm_commute (p i k)
        (DirectSum.of (SmoothForm E M) 2 (Q₂ k j))).symm.eq
    rw [hsum, hQ₂_hom, ← mul_assoc, hP, ← hQ₂_hom, SmoothFormMatrix.ofHomogeneous_apply]
  have hQ₂_rank1 : ∀ i j, Q₂ i j = τ₁.wedge (p i j) := by
    intro i j
    apply SmoothForm.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro (w : Fin 2 → E)
    change evalForm x w (Q₂ i j) = evalForm x w (τ₁.wedge (p i j))
    let e := trivializationAt (Unit → ℂ) V x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt (Unit → ℂ) V x
    have hp_eval : ∀ a b, (p a b).field x Fin.elim0 =
        c.frameInclusion e x a () * c.frameRetraction e x () b := by
      intro a b
      have h := c.frameInclusion_mul_frameRetraction e hx a b
      rw [Matrix.mul_apply, Fintype.sum_unique] at h
      exact h.symm
    have hw_zero : ∀ (a : SmoothForm E M 2) (b : SmoothForm E M 0),
        evalForm x w (a.wedge b) = evalForm x w a * b.field x Fin.elim0 :=
      fun a b => wedge_degreeZero_right_field a b x w
    rw [hw_zero τ₁ (p i j), hQ₂_left i j, map_sum]
    have hstep1 : ∀ k, evalForm x w ((Q₂ k j).wedge (p i k)) =
        (∑ l, evalForm x w (Q₂ k l) *
          (c.frameInclusion e x l () * c.frameRetraction e x () j)) *
        (c.frameInclusion e x i () * c.frameRetraction e x () k) := by
      intro k
      rw [hw_zero, hp_eval i k]
      conv_lhs => rw [← hQ₂_right, SmoothFormMatrix.wedge_apply]
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hw_zero, hp_eval l j]
    simp_rw [hstep1]
    rw [hτ₁_eq]
    dsimp only [Matrix.trace, Matrix.diag]
    rw [map_sum, hp_eval i j]
    have hdiag : ∀ k, evalForm x w (Q₂ k k) =
        ∑ l, evalForm x w (Q₂ k l) *
          (c.frameInclusion e x l () * c.frameRetraction e x () k) := by
      intro k
      conv_lhs => rw [← hQ₂_right, SmoothFormMatrix.wedge_apply]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hw_zero, hp_eval l k]
    simp_rw [hdiag, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have htrace_P : Matrix.trace P = 1 := by
    have hp_tr : Matrix.trace p = constantZeroForm 1 := by
      apply SmoothForm.ext
      funext x
      apply ContinuousAlternatingMap.ext
      intro v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      rw [hv, ← evalDegreeZero_apply, ← evalDegreeZero_apply]
      rw [evalDegreeZero_apply x (constantZeroForm 1), constantZeroForm_apply]
      dsimp only [Matrix.trace, Matrix.diag]
      rw [map_sum]
      let e := trivializationAt (Unit → ℂ) V x
      have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt (Unit → ℂ) V x
      have h1 := congrArg (fun M : Matrix Unit Unit ℂ => M () ())
        (c.frameRetraction_mul_frameInclusion e hx)
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := c.frameInclusion_mul_frameRetraction e hx i i
      rw [Matrix.mul_apply, Fintype.sum_unique] at h
      rw [evalDegreeZero_apply, ← h, mul_comm]
    have hsum_P : Matrix.trace P = DirectSum.of (SmoothForm E M) 0 (Matrix.trace p) := by
      simp only [Matrix.trace, Matrix.diag, P, SmoothFormMatrix.ofHomogeneous_apply]
      exact (map_sum (DirectSum.of (SmoothForm E M) 0) (fun i => p i i) Finset.univ).symm
    rw [hsum_P, hp_tr]
    exact (DirectSum.one_def (SmoothForm E M)).symm
  let z₁ : SmoothExteriorRing E M := DirectSum.of (SmoothForm E M) 2 τ₁
  have hz₁_comm : ∀ u : SmoothExteriorRing E M, Commute z₁ u :=
    evenDegree_commute_exterior (n := 1) τ₁
  have hQ₂_mat : ∀ i j, (P * T ^ 2) i j = z₁ * P i j := by
    intro i j
    rw [← hQ₂_hom, SmoothFormMatrix.ofHomogeneous_apply, hQ₂_rank1 i j]
    dsimp only [P]
    rw [SmoothFormMatrix.ofHomogeneous_apply]
    change DirectSum.of (SmoothForm E M) (2 + 0) (τ₁.wedge (p i j)) =
      z₁ * DirectSum.of (SmoothForm E M) 0 (p i j)
    rw [← smoothExterior_of_mul]
  have hpow_mat : ∀ m : ℕ, 1 ≤ m → ∀ i j, (P * T ^ (2 * m)) i j = z₁ ^ m * P i j := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        intro i j; simpa using hQ₂_mat i j
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        intro i j
        have hsplit : P * T ^ (2 * (m + 1)) = (P * T ^ (2 * m)) * (P * T ^ 2) := by
          have hexp : T ^ (2 * (m + 1)) = T ^ (2 * m) * T ^ 2 := by
            rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
          have hcomm_m : ∀ k : ℕ, T ^ (2 * k) * P = P * T ^ (2 * k) := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, mul_assoc, ← hcomm_T2,
                ← mul_assoc, ihk, mul_assoc]
          calc P * T ^ (2 * (m + 1))
              = P * T ^ (2 * m) * T ^ 2 := by rw [hexp, mul_assoc]
            _ = (P * P) * T ^ (2 * m) * T ^ 2 := by rw [hP]
            _ = P * (P * T ^ (2 * m)) * T ^ 2 := by simp only [mul_assoc]
            _ = P * (T ^ (2 * m) * P) * T ^ 2 := by rw [hcomm_m m]
            _ = (P * T ^ (2 * m)) * (P * T ^ 2) := by simp only [mul_assoc]
        rw [hsplit, Matrix.mul_apply]
        have hsum : (∑ k, (P * T ^ (2 * m)) i k * (P * T ^ 2) k j) =
            (z₁ ^ m * z₁) * ∑ k, P i k * P k j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ih hm1 i k, hQ₂_mat k j]
          calc (z₁ ^ m * P i k) * (z₁ * P k j)
              = z₁ ^ m * (P i k * z₁) * P k j := by simp only [mul_assoc]
            _ = z₁ ^ m * (z₁ * P i k) * P k j := by rw [(hz₁_comm (P i k)).symm.eq]
            _ = (z₁ ^ m * z₁) * (P i k * P k j) := by simp only [mul_assoc]
        rw [hsum, ← Matrix.mul_apply, hP, pow_succ]
  have htrace_pow : ∀ m : ℕ, Matrix.trace (P * T ^ (2 * m)) = z₁ ^ m := by
    intro m
    cases m with
    | zero => simpa using htrace_P
    | succ m =>
      have htr_eq : Matrix.trace (P * T ^ (2 * (m + 1))) = z₁ ^ (m + 1) * Matrix.trace P := by
        simp only [Matrix.trace, Matrix.diag]
        simp_rw [hpow_mat (m + 1) (Nat.succ_pos m)]
        rw [← Finset.mul_sum]
      rw [htr_eq, htrace_P, mul_one]
  let _ : AddCommGroup ↥(closedForms (E := E) (M := M) (2 * n)) :=
    Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M (2 * n)) (closedForms (2 * n))
  have hmk_smul : (n.factorial : ℝ) •
      deRhamClass (SmoothFormMatrix.projectorChernClosedForm p hp n) =
      deRhamClass ((n.factorial : ℝ) • SmoothFormMatrix.projectorChernClosedForm p hp n) :=
    (Submodule.Quotient.mk_smul (exactForms (E := E) (M := M) (2 * n)) (n.factorial : ℝ) _).symm
  rw [hmk_smul]
  apply congrArg deRhamClass
  apply Subtype.ext
  apply DirectSum.of_injective (β := SmoothForm E M) (2 * n)
  have hsmul_of : DirectSum.of (SmoothForm E M) (2 * n)
      (((n.factorial : ℝ) • SmoothFormMatrix.projectorChernClosedForm p hp n :
        ↥(closedForms (E := E) (M := M) (2 * n))).val) =
      smoothExteriorConstants (E := E) (M := M) (n.factorial : ℂ) *
        DirectSum.of (SmoothForm E M) (2 * n)
          (SmoothFormMatrix.projectorChernClosedForm p hp n).val := by
    change DirectSum.of (SmoothForm E M) (2 * n)
        ((n.factorial : ℝ) • (SmoothFormMatrix.projectorChernClosedForm p hp n).val) = _
    rw [smoothExteriorConstants_apply, smoothExterior_of_mul]
    have hsmul_eq : (n.factorial : ℝ) • (SmoothFormMatrix.projectorChernClosedForm p hp n).val =
        cast (congrArg (SmoothForm E M) (Nat.zero_add (2 * n)))
          ((constantZeroForm (n.factorial : ℂ)).wedge
            (SmoothFormMatrix.projectorChernClosedForm p hp n).val) := by
      apply SmoothForm.ext
      funext x
      ext w
      have hcast_eval : ∀ {k l : ℕ} (h : k = l) (η : SmoothForm E M k) (v : Fin l → E),
          (cast (congrArg (SmoothForm E M) h) η).field x v =
            η.field x (v ∘ finCongr h) := by
        intro k l h η v; cases h; rfl
      rw [hcast_eval (Nat.zero_add (2 * n)) _ w]
      have h0 := wedge_degreeZero_field (constantZeroForm (n.factorial : ℂ))
        (SmoothFormMatrix.projectorChernClosedForm p hp n).val x w
      simpa [Complex.real_smul] using h0.symm
    rw [hsmul_eq, of_cast_smoothForm (Nat.zero_add (2 * n))]
  rw [hsmul_of, SmoothFormMatrix.of_projectorChernClosedForm, htrace_pow n,
    of_closedFormPow]
  have hω1 : DirectSum.of (SmoothForm E M) 2
      (SmoothFormMatrix.projectorChernClosedForm p hp 1).val =
      smoothExteriorConstants (E := E) (M := M) (SmoothFormMatrix.chernNormalization 1) * z₁ := by
    have h := SmoothFormMatrix.of_projectorChernClosedForm p hp 1
    rw [htrace_pow 1, pow_one] at h
    exact h
  rw [hω1]
  have hcomm_c : Commute
      (smoothExteriorConstants (E := E) (M := M) (SmoothFormMatrix.chernNormalization 1)) z₁ := by
    rw [smoothExteriorConstants_apply]
    exact SmoothFormMatrix.zeroForm_commute _ z₁
  rw [hcomm_c.mul_pow, ← mul_assoc,
    ← map_pow (smoothExteriorConstants (E := E) (M := M)),
    ← map_mul (smoothExteriorConstants (E := E) (M := M))]
  congr 2
  rw [SmoothFormMatrix.chernNormalization_eq, SmoothFormMatrix.chernNormalization_eq,
    Nat.factorial_one, Nat.cast_one, one_mul, pow_one, mul_inv, ← inv_pow, ← mul_assoc]
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_inv_cancel₀ hfac_ne, one_mul]

private theorem evenGrade_pow_eq_zero_of_ne
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (a : EvenDeRhamGrade E M 1) (k : ℕ) :
    ∀ n : ℕ, n ≠ k → ((DirectSum.of (EvenDeRhamGrade E M) 1 a) ^ k) n = 0 := by
  induction k with
  | zero =>
    intro n hn
    rw [pow_zero, evenSmoothDeRham_one]
    exact DirectSum.of_eq_of_ne _ _ _ hn
  | succ k ih =>
    intro n hn
    rw [pow_succ, evenDeRham_mul_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hcast0 : ∀ {i j : ℕ} (h : i = j),
        cast (congrArg (EvenDeRhamGrade E M) h) (0 : EvenDeRhamGrade E M i) = 0 := by
      intro i j h; cases h; rfl
    by_cases hp2 : p.val.2 = 1
    · have hp1 : p.val.1 ≠ k := by
        have hsum := Finset.mem_antidiagonal.mp p.property
        omega
      rw [ih p.val.1 hp1, evenCup_zero_left]
      exact hcast0 (Finset.mem_antidiagonal.mp p.property)
    · have h0 : (DirectSum.of (EvenDeRhamGrade E M) 1 a) p.val.2 = 0 :=
        DirectSum.of_eq_of_ne _ _ _ hp2
      rw [h0, evenCup_zero_right]
      exact hcast0 (Finset.mem_antidiagonal.mp p.property)

/-- When `(c₁(V)^n)_n = 0` for all `n ≥ 4`, six times the total Chern character of any native
rank-`1` complex line bundle `V` (`κ = Unit`) equals `6 + 6 x + 3 x² + x³` (`x = DirectSum.of _ 1 ch₁`). -/
theorem rankOne_six_mul_totalChern
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M]
    {V : M → Type*} [TopologicalSpace (TotalSpace (Unit → ℂ) V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [FiberBundle (Unit → ℂ) V] [VectorBundle ℝ (Unit → ℂ) V]
    [VectorBundle ℂ (Unit → ℂ) V] [ContMDiffVectorBundle ∞ (Unit → ℂ) V 𝓘(ℝ, E)]
    (hvanish : ∀ n : ℕ, 4 ≤ n →
      ((DirectSum.of (EvenDeRhamGrade E M) 1
        (bundleChernCharacterComponent (E := E) (M := M) (κ := Unit) (V := V) 1)) ^ n) n = 0) :
    let x := DirectSum.of (EvenDeRhamGrade E M) 1
      (bundleChernCharacterComponent (E := E) (M := M) (κ := Unit) (V := V) 1)
    (6 : EvenSmoothDeRham E M) *
        bundleTotalChernCharacter (E := E) (M := M) (κ := Unit) (V := V) =
      6 + 6 * x + 3 * x ^ 2 + x ^ 3 := by
  intro x
  dsimp only [x]
  clear x
  have htot_apply : ∀ n : ℕ,
      (bundleTotalChernCharacter (E := E) (M := M) (κ := Unit) (V := V)) n =
        bundleChernCharacterComponent (E := E) (M := M) (κ := Unit) (V := V) n :=
    fun n => bundleTotalChernCharacter_apply _
  have hpow_all : ∀ n : ℕ, (n.factorial : ℝ) •
      bundleChernCharacterComponent (E := E) (M := M) (κ := Unit) (V := V) n =
      ((DirectSum.of (EvenDeRhamGrade E M) 1
        (bundleChernCharacterComponent (E := E) (M := M) (κ := Unit) (V := V) 1)) ^ n) n :=
    rankOne_factorial_smul_chern (E := E) (M := M) (V := V)
  have hzero_ne : ∀ (k n : ℕ), n ≠ k →
      ((DirectSum.of (EvenDeRhamGrade E M) 1
        (bundleChernCharacterComponent (E := E) (M := M) (κ := Unit) (V := V) 1)) ^ k) n = 0 :=
    evenGrade_pow_eq_zero_of_ne _
  generalize hy_def :
      DirectSum.of (EvenDeRhamGrade E M) 1
        (bundleChernCharacterComponent (E := E) (M := M) (κ := Unit) (V := V) 1) = y
      at hpow_all hzero_ne hvanish ⊢
  generalize htot_def :
      bundleTotalChernCharacter (E := E) (M := M) (κ := Unit) (V := V) = tot
      at htot_apply ⊢
  generalize hc_def :
      bundleChernCharacterComponent (E := E) (M := M) (κ := Unit) (V := V) = ch_comp
      at htot_apply hpow_all
  clear hy_def htot_def hc_def
  have hnsmul : ∀ (m : ℕ) (z : EvenSmoothDeRham E M) (n : ℕ),
      (((m : ℕ) : EvenSmoothDeRham E M) * z) n = m • (z n) := by
    intro m z n
    rw [← nsmul_eq_mul, DFinsupp.nsmul_apply]
  have hreal_nsmul : ∀ {k : ℕ} (m : ℕ) (a : EvenDeRhamGrade E M k),
      m • a = (m : ℝ) • a :=
    fun m a => (Nat.cast_smul_eq_nsmul ℝ m a).symm
  apply DFinsupp.ext
  intro n
  have h6_one : ∀ m : ℕ, (((6 : ℕ) : EvenSmoothDeRham E M) : EvenSmoothDeRham E M) m =
      (6 : ℕ) • ((1 : EvenSmoothDeRham E M) m) := by
    intro m
    conv_lhs => rw [← mul_one ((6 : ℕ) : EvenSmoothDeRham E M)]
    exact hnsmul 6 1 m
  rw [show (6 : EvenSmoothDeRham E M) = ((6 : ℕ) : EvenSmoothDeRham E M) from rfl,
    show (3 : EvenSmoothDeRham E M) = ((3 : ℕ) : EvenSmoothDeRham E M) from rfl,
    hnsmul 6 tot n, htot_apply n,
    DirectSum.add_apply, DirectSum.add_apply, DirectSum.add_apply,
    h6_one n, hnsmul 6 y n, hnsmul 3 (y ^ 2) n]
  have h1_eq : ∀ m : ℕ, (1 : EvenSmoothDeRham E M) m = (y ^ 0) m := by
    intro m; rw [pow_zero]
  have hy_eq : ∀ m : ℕ, y m = (y ^ 1) m := by
    intro m; rw [pow_one]
  rw [h1_eq n, hy_eq n]
  have hpow := hpow_all n
  obtain rfl | rfl | rfl | rfl | hn4 :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  · rw [hzero_ne 1 0 (by omega), hzero_ne 2 0 (by omega), hzero_ne 3 0 (by omega),
      nsmul_zero, nsmul_zero, add_zero, add_zero, add_zero]
    have hf0 : (Nat.factorial 0 : ℝ) = 1 := by norm_num
    rw [hf0, one_smul] at hpow
    exact congrArg (fun a => (6 : ℕ) • a) hpow
  · rw [hzero_ne 0 1 (by omega), hzero_ne 2 1 (by omega), hzero_ne 3 1 (by omega),
      nsmul_zero, nsmul_zero, zero_add, add_zero, add_zero]
    have hf1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num
    rw [hf1, one_smul] at hpow
    exact congrArg (fun a => (6 : ℕ) • a) hpow
  · rw [hzero_ne 0 2 (by omega), hzero_ne 1 2 (by omega), hzero_ne 3 2 (by omega),
      nsmul_zero, zero_add, zero_add, add_zero, hreal_nsmul 6, hreal_nsmul 3]
    have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hf2] at hpow
    calc ((6 : ℕ) : ℝ) • ch_comp 2
        = (((3 : ℕ) : ℝ) * (2 : ℝ)) • ch_comp 2 :=
            congrArg (fun r : ℝ => r • ch_comp 2) (by norm_num)
      _ = ((3 : ℕ) : ℝ) • ((2 : ℝ) • ch_comp 2) := mul_smul _ _ _
      _ = ((3 : ℕ) : ℝ) • (y ^ 2) 2 := congrArg (fun a => ((3 : ℕ) : ℝ) • a) hpow
  · rw [hzero_ne 0 3 (by omega), hzero_ne 1 3 (by omega), hzero_ne 2 3 (by omega),
      nsmul_zero, nsmul_zero, zero_add, zero_add, zero_add, hreal_nsmul 6]
    have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hf3] at hpow
    exact (congrArg (fun r : ℝ => r • ch_comp 3) (by norm_num : ((6 : ℕ) : ℝ) = (6 : ℝ))).trans hpow
  · rw [hzero_ne 0 n (by omega), hzero_ne 1 n (by omega), hzero_ne 2 n (by omega),
      hzero_ne 3 n (by omega), nsmul_zero, nsmul_zero, add_zero, add_zero, add_zero]
    have hpow0 : (n.factorial : ℝ) • ch_comp n = 0 := hpow.trans (hvanish n hn4)
    have hfnz : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hch0 : ch_comp n = 0 := (smul_eq_zero.mp hpow0).resolve_left hfnz
    rw [hch0, nsmul_zero]

/-! ### 2. Smooth bundle splitting & matrix-cocycle vector bundles on `ComplexTorus L` -/

/-- Local matrix criterion for `ContMDiff` of `complexBundleMapTotal`: if around every base point
`x₀ : M` there are atlas trivializations `e, f` and a smooth matrix function `A` representing `φ`
on `e.baseSet ∩ f.baseSet`, then `complexBundleMapTotal φ` is `C^∞` on total spaces. -/
theorem contMDiff_complexBundleMapTotal_of_coord
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η]
    {V W : M → Type*}
    [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
    [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)]
    [TopologicalSpace (TotalSpace (η → ℂ) W)] [∀ x, TopologicalSpace (W x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
    [FiberBundle (η → ℂ) W] [VectorBundle ℝ (η → ℂ) W] [VectorBundle ℂ (η → ℂ) W]
    [ContMDiffVectorBundle ∞ (η → ℂ) W 𝓘(ℝ, E)]
    (φ : ∀ x, V x →ₗ[ℂ] W x)
    (hcoord : ∀ x₀ : M, ∃ (e : Trivialization (κ → ℂ) (π (κ → ℂ) V))
      (_ : MemTrivializationAtlas e)
      (f : Trivialization (η → ℂ) (π (η → ℂ) W))
      (_ : MemTrivializationAtlas f)
      (A : M → Matrix η κ ℂ),
      x₀ ∈ e.baseSet ∩ f.baseSet ∧
      (∀ a b, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => A y a b) x₀) ∧
      (∀ y ∈ e.baseSet ∩ f.baseSet, ∀ u : κ → ℂ,
        f.continuousLinearMapAt ℂ y (φ y (e.symmL ℂ y u)) = (A y).mulVec u)) :
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ))
      (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, η → ℂ)) ∞
      (complexBundleMapTotal (κ := κ) (η := η) φ) := by
  intro p
  obtain ⟨e, he_mem, f, hf_mem, A, hx₀, hA_smooth, hA_eq⟩ := hcoord p.proj
  have hp_e : p ∈ e.source := e.mem_source.mpr hx₀.1
  have hfp_f : complexBundleMapTotal (κ := κ) (η := η) φ p ∈ f.source :=
    f.mem_source.mpr hx₀.2
  have he_on : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ))
      (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ)) ∞ e p :=
    (e.contMDiffOn (IB := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt (e.open_source.mem_nhds hp_e)
  have hf_symm : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, η → ℂ))
      (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, η → ℂ)) ∞ f.toOpenPartialHomeomorph.symm
      (f (complexBundleMapTotal (κ := κ) (η := η) φ p)) :=
    (f.contMDiffOn_symm (IB := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
      (f.open_target.mem_nhds (f.map_source hfp_f))
  have hbase : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ)) 𝓘(ℝ, E) ∞
      (fun q : TotalSpace (κ → ℂ) V => q.proj) p :=
    contMDiff_proj (F := κ → ℂ) (E := V) p
  have hfiber_e : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ)) 𝓘(ℝ, κ → ℂ) ∞
      (fun q : TotalSpace (κ → ℂ) V => (e q).2) p :=
    contMDiff_snd.contMDiffAt.comp p he_on
  have hfiber_f : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ)) 𝓘(ℝ, η → ℂ) ∞
      (fun q : TotalSpace (κ → ℂ) V => (A q.proj).mulVec (e q).2) p := by
    rw [contMDiffAt_pi_module_iff]
    intro a
    simp only [Matrix.mulVec, dotProduct]
    refine ContMDiffAt.sum fun b _ => ?_
    exact ((hA_smooth a b).comp p hbase).mul
      (((ContinuousLinearMap.proj (R := ℝ) b).contMDiff.contMDiffAt).comp p hfiber_e)
  have hpair : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ))
      (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, η → ℂ)) ∞
      (fun q : TotalSpace (κ → ℂ) V => (q.proj, (A q.proj).mulVec (e q).2)) p :=
    hbase.prodMk hfiber_f
  have hsymm_snd : ∀ q : TotalSpace (κ → ℂ) V, q.proj ∈ e.baseSet →
      e.symmL ℂ q.proj (e q).2 = q.snd := by
    intro q hq1
    have hq_e : q ∈ e.source := e.mem_source.mpr hq1
    have heq : TotalSpace.mk' (κ → ℂ) q.proj (e.symmL ℂ q.proj (e q).2) = q := by
      rw [e.symmL_apply hq1]
      have hpair_eq : (q.proj, (e q).2) = e.toOpenPartialHomeomorph q := by
        ext
        · exact (e.coe_fst hq_e).symm
        · rfl
      exact (e.mk_symm hq1 (e q).2).trans
        ((congrArg e.toOpenPartialHomeomorph.symm hpair_eq).trans (e.left_inv hq_e))
    exact TotalSpace.mk_inj.mp heq
  have hpt : f (complexBundleMapTotal (κ := κ) (η := η) φ p) =
      (p.proj, (A p.proj).mulVec (e p).2) := by
    have h2 := hA_eq p.proj hx₀ (e p).2
    rw [hsymm_snd p hx₀.1, f.continuousLinearMapAt_apply_of_mem ℂ hx₀.2] at h2
    exact Prod.ext (f.coe_fst hfp_f) h2
  rw [hpt] at hf_symm
  refine (hf_symm.comp p hpair).congr_of_eventuallyEq ?_
  have hopen : IsOpen (TotalSpace.proj ⁻¹' (e.baseSet ∩ f.baseSet) : Set (TotalSpace (κ → ℂ) V)) :=
    (e.open_baseSet.inter f.open_baseSet).preimage (FiberBundle.continuous_proj (κ → ℂ) V)
  filter_upwards [hopen.mem_nhds hx₀] with q hq
  have hfq_f : complexBundleMapTotal (κ := κ) (η := η) φ q ∈ f.source := f.mem_source.mpr hq.2
  have h2 := hA_eq q.proj hq (e q).2
  rw [hsymm_snd q hq.1, f.continuousLinearMapAt_apply_of_mem ℂ hq.2] at h2
  have hfq_eq : f (complexBundleMapTotal (κ := κ) (η := η) φ q) =
      (q.proj, (A q.proj).mulVec (e q).2) :=
    Prod.ext (f.coe_fst hfq_f) h2
  dsimp only [Function.comp_apply]
  rw [← hfq_eq]
  exact (f.left_inv hfq_f).symm

/-- Additivity of `bundleTotalChernCharacter` across any `C^∞`-split direct sum decomposition
`U ≃_{C^∞} V ⊕ W` of native smooth complex vector bundles over a compact manifold `M`. -/
theorem bundleTotalChernCharacter_eq_add_of_split
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M]
    {τ κ η : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η]
    {U : M → Type*} [TopologicalSpace (TotalSpace (τ → ℂ) U)]
    [∀ x, TopologicalSpace (U x)] [∀ x, AddCommGroup (U x)]
    [∀ x, Module ℝ (U x)] [∀ x, Module ℂ (U x)]
    [FiberBundle (τ → ℂ) U] [VectorBundle ℝ (τ → ℂ) U]
    [VectorBundle ℂ (τ → ℂ) U] [ContMDiffVectorBundle ∞ (τ → ℂ) U 𝓘(ℝ, E)]
    {V : M → Type*} [TopologicalSpace (TotalSpace (κ → ℂ) V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V]
    [VectorBundle ℂ (κ → ℂ) V] [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)]
    {W : M → Type*} [TopologicalSpace (TotalSpace (η → ℂ) W)]
    [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
    [FiberBundle (η → ℂ) W] [VectorBundle ℝ (η → ℂ) W]
    [VectorBundle ℂ (η → ℂ) W] [ContMDiffVectorBundle ∞ (η → ℂ) W 𝓘(ℝ, E)]
    (i₁ : ∀ x, V x →ₗ[ℂ] U x) (i₂ : ∀ x, W x →ₗ[ℂ] U x)
    (p₁ : ∀ x, U x →ₗ[ℂ] V x) (p₂ : ∀ x, U x →ₗ[ℂ] W x)
    (hi₁ : ContMDiff (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ))
      (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, τ → ℂ)) ∞ (complexBundleMapTotal (κ := κ) (η := τ) i₁))
    (hi₂ : ContMDiff (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, η → ℂ))
      (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, τ → ℂ)) ∞ (complexBundleMapTotal (κ := η) (η := τ) i₂))
    (hp₁ : ContMDiff (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, τ → ℂ))
      (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ)) ∞ (complexBundleMapTotal (κ := τ) (η := κ) p₁))
    (hp₂ : ContMDiff (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, τ → ℂ))
      (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, η → ℂ)) ∞ (complexBundleMapTotal (κ := τ) (η := η) p₂))
    (hp₁i₁ : ∀ x v, p₁ x (i₁ x v) = v)
    (hp₁i₂ : ∀ x w, p₁ x (i₂ x w) = 0)
    (hp₂i₁ : ∀ x v, p₂ x (i₁ x v) = 0)
    (hp₂i₂ : ∀ x w, p₂ x (i₂ x w) = w)
    (hsum : ∀ x u, i₁ x (p₁ x u) + i₂ x (p₂ x u) = u) :
    bundleTotalChernCharacter (E := E) (M := M) (κ := τ) (V := U) =
      bundleTotalChernCharacter (E := E) (M := M) (κ := κ) (V := V) +
        bundleTotalChernCharacter (E := E) (M := M) (κ := η) (V := W) := by
  let S := SmoothProjectorRep.SmoothScalarRing E M
  let ΓU := ContMDiffSection 𝓘(ℝ, E) (τ → ℂ) ∞ U
  let ΓV := ContMDiffSection 𝓘(ℝ, E) (κ → ℂ) ∞ V
  let ΓW := ContMDiffSection 𝓘(ℝ, E) (η → ℂ) ∞ W
  let _ : Module S ΓU := nativeComplexSectionModule (E := E) (F := τ → ℂ) (V := U)
  let _ : Module S ΓV := nativeComplexSectionModule (E := E) (F := κ → ℂ) (V := V)
  let _ : Module S ΓW := nativeComplexSectionModule (E := E) (F := η → ℂ) (V := W)
  let hU := WeightedBundleCharts.finite_projective_smoothSections (E := E) (κ := τ) (V := U)
  let hV := WeightedBundleCharts.finite_projective_smoothSections (E := E) (κ := κ) (V := V)
  let hW := WeightedBundleCharts.finite_projective_smoothSections (E := E) (κ := η) (V := W)
  let _ : Module.Finite S ΓU := hU.1
  let _ : Module.Projective S ΓU := hU.2
  let _ : Module.Finite S ΓV := hV.1
  let _ : Module.Projective S ΓV := hV.2
  let _ : Module.Finite S ΓW := hW.1
  let _ : Module.Projective S ΓW := hW.2
  let eSec : ΓU ≃ₗ[S] (ΓV × ΓW) :=
    { toFun := fun s =>
        (⟨fun x => p₁ x (s x), hp₁.comp s.contMDiff⟩,
         ⟨fun x => p₂ x (s x), hp₂.comp s.contMDiff⟩)
      invFun := fun vw =>
        (⟨fun x => i₁ x (vw.1 x), hi₁.comp vw.1.contMDiff⟩ : ΓU) +
        (⟨fun x => i₂ x (vw.2 x), hi₂.comp vw.2.contMDiff⟩ : ΓU)
      left_inv := fun s => ContMDiffSection.ext fun x => hsum x (s x)
      right_inv := fun vw => Prod.ext
        (ContMDiffSection.ext fun x => by
          change p₁ x (i₁ x (vw.1 x) + i₂ x (vw.2 x)) = vw.1 x
          rw [map_add, hp₁i₁, hp₁i₂, add_zero])
        (ContMDiffSection.ext fun x => by
          change p₂ x (i₁ x (vw.1 x) + i₂ x (vw.2 x)) = vw.2 x
          rw [map_add, hp₂i₁, hp₂i₂, zero_add])
      map_add' := fun s t => Prod.ext
        (ContMDiffSection.ext fun x => (p₁ x).map_add (s x) (t x))
        (ContMDiffSection.ext fun x => (p₂ x).map_add (s x) (t x))
      map_smul' := fun a s => Prod.ext
        (ContMDiffSection.ext fun x => (p₁ x).map_smul (a x) (s x))
        (ContMDiffSection.ext fun x => (p₂ x).map_smul (a x) (s x)) }
  rw [← grothendieckChernCharacter_bundle (E := E) (M := M) (κ := τ) (V := U),
    ← grothendieckChernCharacter_bundle (E := E) (M := M) (κ := κ) (V := V),
    ← grothendieckChernCharacter_bundle (E := E) (M := M) (κ := η) (V := W),
    ← map_add]
  congr 1
  rw [← ofProjectiveModule_nativeSections (E := E) (M := M) (κ := τ) (V := U),
    ← ofProjectiveModule_nativeSections (E := E) (M := M) (κ := κ) (V := V),
    ← ofProjectiveModule_nativeSections (E := E) (M := M) (κ := η) (V := W),
    ← SmoothProjectorRep.ofProjectiveModule_add ΓV ΓW]
  exact SmoothProjectorRep.ofProjectiveModule_eq_of_iso ΓU (ΓV × ΓW) eSec


/-- Elementary matrix unit `(κ → ℂ) →L[ℂ] (η → ℂ)` sending `v` to `(v b) • Pi.single a 1`. -/
def matrixBasisCLM (κ η : Type*) [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (a : η) (b : κ) : (κ → ℂ) →L[ℂ] (η → ℂ) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) b).smulRight
    (Pi.single a (1 : ℂ))

/-- Canonical promotion of an `η × κ` complex matrix to `(κ → ℂ) →L[ℂ] (η → ℂ)`. -/
def matrixToCLM {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (M : Matrix η κ ℂ) : (κ → ℂ) →L[ℂ] (η → ℂ) :=
  ∑ a : η, ∑ b : κ, M a b • matrixBasisCLM κ η a b

theorem matrixToCLM_apply {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (M : Matrix η κ ℂ) (v : κ → ℂ) :
    matrixToCLM M v = M *ᵥ v := by
  funext a
  simp only [matrixToCLM, matrixBasisCLM, FunLike.coe_sum, FunLike.coe_smul,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a]
  · simp [Pi.single_eq_same]
  · intro a' _ ha'
    simp [Pi.single_eq_of_ne (Ne.symm ha')]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

@[simp] theorem matrixToCLM_one (κ : Type*) [Fintype κ] [DecidableEq κ] :
    matrixToCLM (1 : Matrix κ κ ℂ) = ContinuousLinearMap.id ℂ (κ → ℂ) := by
  ext v a
  rw [matrixToCLM_apply, Matrix.one_mulVec, ContinuousLinearMap.id_apply]

theorem matrixToCLM_mul {κ η τ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] [Fintype τ] [DecidableEq τ]
    (A : Matrix τ η ℂ) (B : Matrix η κ ℂ) (v : κ → ℂ) :
    matrixToCLM A (matrixToCLM B v) = matrixToCLM (A * B) v := by
  rw [matrixToCLM_apply, matrixToCLM_apply, matrixToCLM_apply, Matrix.mulVec_mulVec]

theorem contDiff_matrixToCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    {M : V → Matrix η κ ℂ} (hM : ∀ a b, ContDiff ℂ ∞ (fun w => M w a b)) :
    ContDiff ℂ ∞ (fun w => matrixToCLM (M w)) := by
  unfold matrixToCLM
  exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => (hM a b).smul contDiff_const

/-- Holomorphic `GL_κ(ℂ)` factor of automorphy on a complex torus cover `V` with lattice `L`. -/
structure HolomorphicCocycle {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] (L : Submodule ℤ V) (κ : Type*) [Fintype κ] [DecidableEq κ] where
  J : L → V → Matrix κ κ ℂ
  zero : ∀ w : V, J 0 w = 1
  add : ∀ (l₁ l₂ : L) (w : V), J l₂ (w + l₁.val) * J l₁ w = J (l₁ + l₂) w
  holomorphic : ∀ (l : L) (a b : κ), ContDiff ℂ ∞ (fun w => J l w a b)

/-- `VectorBundleCore` on `ComplexTorus L` glued from a `HolomorphicCocycle`. -/
def HolomorphicCocycle.bundleCore {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (C : HolomorphicCocycle L κ) :
    VectorBundleCore ℂ (ComplexTorus L) (κ → ℂ) (ComplexTorus L) where
  baseSet i := (AppellHumbert.chart L i).source
  isOpen_baseSet i := (AppellHumbert.chart L i).open_source
  indexAt := id
  mem_baseSet_at := AppellHumbert.in_chart L
  coordChange i j x :=
    matrixToCLM (C.J (AppellHumbert.displacement L i j x) (AppellHumbert.chart L i x))
  coordChange_self i x hx v := by
    rw [AppellHumbert.displacement_self L i x hx, C.zero, matrixToCLM_one,
      ContinuousLinearMap.id_apply]
  continuousOn_coordChange i j x hx := by
    let _ := torusChartedSpace L
    have hc : ContinuousAt
        (fun y => matrixToCLM
          (C.J (AppellHumbert.displacement L i j x) (AppellHumbert.chart L i y))) x :=
      (contDiff_matrixToCLM (C.holomorphic _)).continuous.continuousAt.comp
        ((AppellHumbert.chart L i).continuousAt hx.1)
    refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [AppellHumbert.displacement_eventually_const L i j x hx] with y hy
    rw [hy]
  coordChange_comp i j k x hx v := by
    rw [matrixToCLM_mul, AppellHumbert.chart_eq_add_displacement L i j x hx.1,
      C.add, add_comm, AppellHumbert.displacement_comp L i j k x hx]

/-- Native vector bundle fiber of a `HolomorphicCocycle` on `ComplexTorus L`. -/
abbrev HolomorphicCocycle.Fiber {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (C : HolomorphicCocycle L κ)
    (x : ComplexTorus L) : Type _ :=
  C.bundleCore.Fiber x

instance instHolomorphicCocycleTopTotal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (C : HolomorphicCocycle L κ) :
    TopologicalSpace (TotalSpace (κ → ℂ) C.Fiber) :=
  C.bundleCore.toTopologicalSpace

instance instHolomorphicCocycleFiberBundle {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (C : HolomorphicCocycle L κ) :
    FiberBundle (κ → ℂ) C.Fiber :=
  C.bundleCore.fiberBundle

instance instHolomorphicCocycleVectorBundleC {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (C : HolomorphicCocycle L κ) :
    VectorBundle ℂ (κ → ℂ) C.Fiber :=
  C.bundleCore.vectorBundle

instance instHolomorphicCocycleModuleReal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (C : HolomorphicCocycle L κ)
    (x : ComplexTorus L) :
    Module ℝ (C.Fiber x) :=
  Module.restrictScalars ℝ ℂ (C.Fiber x)

instance instHolomorphicCocycleTower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (C : HolomorphicCocycle L κ)
    (x : ComplexTorus L) :
    IsScalarTower ℝ ℂ (C.Fiber x) :=
  IsScalarTower.restrictScalars ℝ ℂ (C.Fiber x)

instance instHolomorphicCocycleVectorBundleR {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (C : HolomorphicCocycle L κ) :
    VectorBundle ℝ (κ → ℂ) C.Fiber :=
  nativeVectorBundleRealification (F := κ → ℂ) (V := C.Fiber)

theorem HolomorphicCocycle.isHolomorphic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (C : HolomorphicCocycle L κ) :
    letI := torusChartedSpace L
    ContMDiffVectorBundle ∞ (κ → ℂ) C.Fiber 𝓘(ℂ, V) := by
  let _ := torusChartedSpace L
  let _ : IsManifold 𝓘(ℂ, V) ∞ (ComplexTorus L) :=
    have : IsManifold 𝓘(ℂ, V) (⊤ : ℕ∞ω) (ComplexTorus L) := torus_isManifold L
    IsManifold.of_le le_top
  have hcore : C.bundleCore.IsContMDiff 𝓘(ℂ, V) ∞ := by
    constructor
    intro i j x hx
    have hch : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, V) ∞ (AppellHumbert.chart L i) x :=
      (contMDiffOn_chart (I := 𝓘(ℂ, V)) (n := ∞) (x := i)).contMDiffAt
        ((AppellHumbert.chart L i).open_source.mem_nhds hx.1)
    have hg : ContDiff ℂ ∞
        (fun w : V => matrixToCLM (C.J (AppellHumbert.displacement L i j x) w)) :=
      contDiff_matrixToCLM (C.holomorphic _)
    refine (hg.contMDiff.contMDiffAt.comp x hch |>.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [AppellHumbert.displacement_eventually_const L i j x hx] with y hy
    change matrixToCLM (C.J (AppellHumbert.displacement L i j y) (AppellHumbert.chart L i y)) =
      matrixToCLM (C.J (AppellHumbert.displacement L i j x) (AppellHumbert.chart L i y))
    rw [hy]
  exact C.bundleCore.instContMDiffVectorBundle

instance instHolomorphicCocycleSmoothBundleR {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (C : HolomorphicCocycle L κ) :
    letI := torusChartedSpace L
    ContMDiffVectorBundle ∞ (κ → ℂ) C.Fiber 𝓘(ℝ, V) := by
  let _ := torusChartedSpace L
  let _ := C.isHolomorphic
  exact nativeSmoothBundleRealification (E := V) (F := κ → ℂ) (V := C.Fiber)

/-- Fiberwise `ℂ`-linear bundle morphism `C₁.Fiber y →ₗ[ℂ] C₂.Fiber y` defined by an intertwining
matrix family `M : V → Matrix η κ ℂ` (`M (w + l) * C₁.J l w = C₂.J l w * M w`). -/
def cocycleBundleMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (C₁ : HolomorphicCocycle L κ) (C₂ : HolomorphicCocycle L η)
    (M : V → Matrix η κ ℂ) (y : ComplexTorus L) :
    C₁.Fiber y →ₗ[ℂ] C₂.Fiber y :=
  let e₁ := trivializationAt (κ → ℂ) C₁.Fiber y
  let e₂ := trivializationAt (η → ℂ) C₂.Fiber y
  (e₂.symmL ℂ y).toLinearMap.comp
    ((Matrix.toLin' (M (AppellHumbert.chart L y y))).comp
      (e₁.continuousLinearMapAt ℂ y).toLinearMap)

theorem cocycleBundleMap_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : HolomorphicCocycle L κ) (y : ComplexTorus L) (v : C.Fiber y) :
    cocycleBundleMap C C (fun _ => 1) y v = v := by
  let e := trivializationAt (κ → ℂ) C.Fiber y
  have hy : y ∈ e.baseSet := mem_baseSet_trivializationAt (κ → ℂ) C.Fiber y
  dsimp only [cocycleBundleMap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Matrix.toLin'_one, LinearMap.id_apply]
  exact e.symmL_continuousLinearMapAt (R := ℂ) hy v

theorem cocycleBundleMap_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ η τ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] [Fintype τ] [DecidableEq τ]
    (C₁ : HolomorphicCocycle L κ) (C₂ : HolomorphicCocycle L η)
    (C₃ : HolomorphicCocycle L τ)
    (N : V → Matrix τ η ℂ) (M : V → Matrix η κ ℂ)
    (y : ComplexTorus L) (v : C₁.Fiber y) :
    cocycleBundleMap C₂ C₃ N y (cocycleBundleMap C₁ C₂ M y v) =
      cocycleBundleMap C₁ C₃ (fun w => N w * M w) y v := by
  let e₂ := trivializationAt (η → ℂ) C₂.Fiber y
  have hy₂ : y ∈ e₂.baseSet := mem_baseSet_trivializationAt (η → ℂ) C₂.Fiber y
  dsimp only [cocycleBundleMap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [e₂.continuousLinearMapAt_symmL (R := ℂ) hy₂, Matrix.toLin'_mul, LinearMap.comp_apply]

theorem cocycleBundleMap_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (C₁ : HolomorphicCocycle L κ) (C₂ : HolomorphicCocycle L η)
    (M₁ M₂ : V → Matrix η κ ℂ) (y : ComplexTorus L) (v : C₁.Fiber y) :
    cocycleBundleMap C₁ C₂ M₁ y v + cocycleBundleMap C₁ C₂ M₂ y v =
      cocycleBundleMap C₁ C₂ (fun w => M₁ w + M₂ w) y v := by
  dsimp only [cocycleBundleMap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [← map_add, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
    Matrix.add_mulVec]

theorem cocycleBundleMap_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (C₁ : HolomorphicCocycle L κ) (C₂ : HolomorphicCocycle L η)
    (y : ComplexTorus L) (v : C₁.Fiber y) :
    cocycleBundleMap C₁ C₂ (fun _ => 0) y v = 0 := by
  dsimp only [cocycleBundleMap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Matrix.toLin'_apply, Matrix.zero_mulVec, map_zero]

theorem cocycleBundleMap_coord {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ η : Type} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (C₁ : HolomorphicCocycle L κ) (C₂ : HolomorphicCocycle L η)
    (M : V → Matrix η κ ℂ)
    (hintertwine : ∀ (l : L) (w : V), M (w + l.val) * C₁.J l w = C₂.J l w * M w)
    (x₀ y : ComplexTorus L) (hy : y ∈ (AppellHumbert.chart L x₀).source) (u : κ → ℂ) :
    (trivializationAt (η → ℂ) C₂.Fiber x₀).continuousLinearMapAt ℂ y
        (cocycleBundleMap C₁ C₂ M y
          ((trivializationAt (κ → ℂ) C₁.Fiber x₀).symmL ℂ y u)) =
      (M (AppellHumbert.chart L x₀ y)).mulVec u := by
  let e₀ := trivializationAt (κ → ℂ) C₁.Fiber x₀
  let e_y := trivializationAt (κ → ℂ) C₁.Fiber y
  let f₀ := trivializationAt (η → ℂ) C₂.Fiber x₀
  let f_y := trivializationAt (η → ℂ) C₂.Fiber y
  have hy_self : y ∈ (AppellHumbert.chart L y).source := AppellHumbert.in_chart L y
  have he_inter : y ∈ e₀.baseSet ∩ e_y.baseSet := ⟨hy, hy_self⟩
  have hf_inter : y ∈ f_y.baseSet ∩ f₀.baseSet := ⟨hy_self, hy⟩
  dsimp only [cocycleBundleMap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  have h1 : e_y.continuousLinearMapAt ℂ y (e₀.symmL ℂ y u) =
      (C₁.J (AppellHumbert.displacement L x₀ y y) (AppellHumbert.chart L x₀ y)).mulVec u := by
    rw [e₀.symmL_apply he_inter.1, e_y.continuousLinearMapAt_apply_of_mem ℂ he_inter.2,
      ← e₀.coordChangeL_apply (R := ℂ) e_y he_inter u,
      VectorBundleCore.trivializationAt_coordChange_eq C₁.bundleCore he_inter]
    exact matrixToCLM_apply _ u
  rw [h1, Matrix.toLin'_apply]
  let v_mid := (M (AppellHumbert.chart L y y)).mulVec
    ((C₁.J (AppellHumbert.displacement L x₀ y y) (AppellHumbert.chart L x₀ y)).mulVec u)
  have h2 : f₀.continuousLinearMapAt ℂ y (f_y.symmL ℂ y v_mid) =
      (C₂.J (AppellHumbert.displacement L y x₀ y) (AppellHumbert.chart L y y)).mulVec v_mid := by
    rw [f_y.symmL_apply hf_inter.1, f₀.continuousLinearMapAt_apply_of_mem ℂ hf_inter.2,
      ← f_y.coordChangeL_apply (R := ℂ) f₀ hf_inter v_mid,
      VectorBundleCore.trivializationAt_coordChange_eq C₂.bundleCore hf_inter]
    exact matrixToCLM_apply _ v_mid
  rw [h2]
  dsimp only [v_mid]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  have hch : AppellHumbert.chart L y y =
      AppellHumbert.chart L x₀ y + (AppellHumbert.displacement L x₀ y y).val :=
    AppellHumbert.chart_eq_add_displacement L x₀ y y ⟨hy, hy_self⟩
  have hdisp0 : AppellHumbert.displacement L x₀ y y + AppellHumbert.displacement L y x₀ y = 0 := by
    rw [add_comm, AppellHumbert.displacement_comp L x₀ y x₀ y ⟨⟨hy, hy_self⟩, hy⟩,
      AppellHumbert.displacement_self L x₀ y hy]
  calc (C₂.J (AppellHumbert.displacement L y x₀ y) (AppellHumbert.chart L y y) *
          M (AppellHumbert.chart L y y)) *
          C₁.J (AppellHumbert.displacement L x₀ y y) (AppellHumbert.chart L x₀ y)
      = (C₂.J (AppellHumbert.displacement L y x₀ y)
            (AppellHumbert.chart L x₀ y + (AppellHumbert.displacement L x₀ y y).val) *
          C₂.J (AppellHumbert.displacement L x₀ y y) (AppellHumbert.chart L x₀ y)) *
          M (AppellHumbert.chart L x₀ y) := by
        rw [Matrix.mul_assoc, hch, hintertwine, ← Matrix.mul_assoc]
    _ = C₂.J (AppellHumbert.displacement L x₀ y y + AppellHumbert.displacement L y x₀ y)
          (AppellHumbert.chart L x₀ y) * M (AppellHumbert.chart L x₀ y) := by
        rw [C₂.add]
    _ = M (AppellHumbert.chart L x₀ y) := by
        rw [hdisp0, C₂.zero, Matrix.one_mul]

theorem contMDiff_cocycleBundleMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    {κ η : Type} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (C₁ : HolomorphicCocycle L κ) (C₂ : HolomorphicCocycle L η)
    (M : V → Matrix η κ ℂ)
    (hM_smooth : ∀ a b, ContDiff ℝ ∞ (fun w => M w a b))
    (hintertwine : ∀ (l : L) (w : V), M (w + l.val) * C₁.J l w = C₂.J l w * M w) :
    letI := torusChartedSpace L
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ, V) 𝓘(ℝ, κ → ℂ))
      (ModelWithCorners.prod 𝓘(ℝ, V) 𝓘(ℝ, η → ℂ)) ∞
      (complexBundleMapTotal (κ := κ) (η := η) (cocycleBundleMap C₁ C₂ M)) := by
  let _ := torusChartedSpace L
  let _ : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) := torus_isRealManifold L
  refine contMDiff_complexBundleMapTotal_of_coord (cocycleBundleMap C₁ C₂ M) fun x₀ => ?_
  refine ⟨trivializationAt (κ → ℂ) C₁.Fiber x₀, inferInstance,
    trivializationAt (η → ℂ) C₂.Fiber x₀, inferInstance,
    fun y => M (AppellHumbert.chart L x₀ y),
    ⟨AppellHumbert.in_chart L x₀, AppellHumbert.in_chart L x₀⟩,
    fun a b => ?_,
    fun y hy u => cocycleBundleMap_coord C₁ C₂ M hintertwine x₀ y hy.1 u⟩
  have hch : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (AppellHumbert.chart L x₀) x₀ :=
    (contMDiffOn_chart (I := 𝓘(ℝ, V)) (n := ∞) (x := x₀)).contMDiffAt
      ((AppellHumbert.chart L x₀).open_source.mem_nhds (AppellHumbert.in_chart L x₀))
  exact (hM_smooth a b).contMDiff.contMDiffAt.comp x₀ hch

/-- Smooth matrix gauge invariance of `bundleTotalChernCharacter` for `HolomorphicCocycle`s. -/
theorem cocycleBundle_chern_eq_of_gauge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    [T2Space (ComplexTorus L)] [CompactSpace (ComplexTorus L)]
    {κ η : Type} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (C₁ : HolomorphicCocycle L κ) (C₂ : HolomorphicCocycle L η)
    (M : V → Matrix η κ ℂ) (MInv : V → Matrix κ η ℂ)
    (hM : ∀ a b, ContDiff ℝ ∞ (fun w => M w a b))
    (hMInv : ∀ a b, ContDiff ℝ ∞ (fun w => MInv w a b))
    (hleft : ∀ w, MInv w * M w = 1)
    (hright : ∀ w, M w * MInv w = 1)
    (hinter : ∀ (l : L) (w : V), M (w + l.val) * C₁.J l w = C₂.J l w * M w) :
    letI := torusChartedSpace L
    letI : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) := torus_isRealManifold L
    bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := κ) (V := C₁.Fiber) =
      bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := η) (V := C₂.Fiber) := by
  let _ := torusChartedSpace L
  let _ : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) := torus_isRealManifold L
  have hinter_inv : ∀ (l : L) (w : V), MInv (w + l.val) * C₂.J l w = C₁.J l w * MInv w := by
    intro l w
    calc MInv (w + l.val) * C₂.J l w
        = MInv (w + l.val) * C₂.J l w * (M w * MInv w) := by rw [hright, Matrix.mul_one]
      _ = MInv (w + l.val) * (C₂.J l w * M w) * MInv w := by simp only [Matrix.mul_assoc]
      _ = (MInv (w + l.val) * M (w + l.val)) * C₁.J l w * MInv w := by
        rw [← hinter]; simp only [Matrix.mul_assoc]
      _ = C₁.J l w * MInv w := by rw [hleft, Matrix.one_mul]
  let φ : ∀ x : ComplexTorus L, C₁.Fiber x ≃ₗ[ℂ] C₂.Fiber x := fun x =>
    { cocycleBundleMap C₁ C₂ M x with
      invFun := cocycleBundleMap C₂ C₁ MInv x
      left_inv := fun v => by
        change cocycleBundleMap C₂ C₁ MInv x (cocycleBundleMap C₁ C₂ M x v) = v
        rw [cocycleBundleMap_comp]
        have hfun : (fun w => MInv w * M w) = fun _ => 1 := funext hleft
        rw [hfun, cocycleBundleMap_id]
      right_inv := fun u => by
        change cocycleBundleMap C₁ C₂ M x (cocycleBundleMap C₂ C₁ MInv x u) = u
        rw [cocycleBundleMap_comp]
        have hfun : (fun w => M w * MInv w) = fun _ => 1 := funext hright
        rw [hfun, cocycleBundleMap_id] }
  apply DFinsupp.ext
  intro n
  rw [bundleTotalChernCharacter_apply, bundleTotalChernCharacter_apply]
  exact bundleChernCharacterComponent_eq_of_smoothIso φ
    (contMDiff_cocycleBundleMap C₁ C₂ M hM hinter)
    (contMDiff_cocycleBundleMap C₂ C₁ MInv hMInv hinter_inv) n

/-- Direct-sum block-diagonal cocycle `fromBlocks C₁.J 0 0 C₂.J` on `κ ⊕ η`. -/
def HolomorphicCocycle.fromBlocks {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] {L : Submodule ℤ V}
    {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (C₁ : HolomorphicCocycle L κ) (C₂ : HolomorphicCocycle L η) :
    HolomorphicCocycle L (κ ⊕ η) where
  J l w := Matrix.fromBlocks (C₁.J l w) 0 0 (C₂.J l w)
  zero w := by simp [C₁.zero, C₂.zero, Matrix.fromBlocks_one]
  add l₁ l₂ w := by
    simp [Matrix.fromBlocks_multiply, C₁.add, C₂.add]
  holomorphic l a b := by
    cases a <;> cases b <;>
      dsimp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact C₁.holomorphic l _ _
    · exact contDiff_const
    · exact contDiff_const
    · exact C₂.holomorphic l _ _

/-- Additivity of `bundleTotalChernCharacter` for block-diagonal `HolomorphicCocycle.fromBlocks`. -/
theorem cocycleBundle_chern_fromBlocks {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    [T2Space (ComplexTorus L)] [CompactSpace (ComplexTorus L)]
    {κ η : Type} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (C₁ : HolomorphicCocycle L κ) (C₂ : HolomorphicCocycle L η) :
    letI := torusChartedSpace L
    letI : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) := torus_isRealManifold L
    bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := κ ⊕ η)
        (V := (C₁.fromBlocks C₂).Fiber) =
      bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := κ) (V := C₁.Fiber) +
        bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := η) (V := C₂.Fiber) := by
  let _ := torusChartedSpace L
  let _ : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) := torus_isRealManifold L
  let U := C₁.fromBlocks C₂
  let I₁ : Matrix (κ ⊕ η) κ ℂ := Matrix.of fun s b =>
    match s with | Sum.inl a => (1 : Matrix κ κ ℂ) a b | Sum.inr _ => 0
  let I₂ : Matrix (κ ⊕ η) η ℂ := Matrix.of fun s b =>
    match s with | Sum.inl _ => 0 | Sum.inr a => (1 : Matrix η η ℂ) a b
  let P₁ : Matrix κ (κ ⊕ η) ℂ := Matrix.of fun a s =>
    match s with | Sum.inl b => (1 : Matrix κ κ ℂ) a b | Sum.inr _ => 0
  let P₂ : Matrix η (κ ⊕ η) ℂ := Matrix.of fun a s =>
    match s with | Sum.inl _ => 0 | Sum.inr b => (1 : Matrix η η ℂ) a b
  have hI₁ : ∀ (l : L) (w : V), I₁ * C₁.J l w = U.J l w * I₁ := by
    intro l w; ext s b
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    cases s <;> simp [U, HolomorphicCocycle.fromBlocks, I₁, Matrix.one_apply]
  have hI₂ : ∀ (l : L) (w : V), I₂ * C₂.J l w = U.J l w * I₂ := by
    intro l w; ext s b
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    cases s <;> simp [U, HolomorphicCocycle.fromBlocks, I₂, Matrix.one_apply]
  have hP₁ : ∀ (l : L) (w : V), P₁ * U.J l w = C₁.J l w * P₁ := by
    intro l w; ext a s
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    cases s <;> simp [U, HolomorphicCocycle.fromBlocks, P₁, Matrix.one_apply]
  have hP₂ : ∀ (l : L) (w : V), P₂ * U.J l w = C₂.J l w * P₂ := by
    intro l w; ext a s
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    cases s <;> simp [U, HolomorphicCocycle.fromBlocks, P₂, Matrix.one_apply]
  have hP₁I₁ : P₁ * I₁ = 1 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [P₁, I₁, Matrix.one_apply]
  have hP₁I₂ : P₁ * I₂ = 0 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [P₁, I₂]
  have hP₂I₁ : P₂ * I₁ = 0 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [P₂, I₁]
  have hP₂I₂ : P₂ * I₂ = 1 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [P₂, I₂, Matrix.one_apply]
  have hsum_mat : I₁ * P₁ + I₂ * P₂ = 1 := by
    ext s₁ s₂
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    cases s₁ <;> cases s₂ <;>
      simp [I₁, I₂, P₁, P₂, Matrix.one_apply]
  refine bundleTotalChernCharacter_eq_add_of_split
    (cocycleBundleMap C₁ U (fun _ => I₁))
    (cocycleBundleMap C₂ U (fun _ => I₂))
    (cocycleBundleMap U C₁ (fun _ => P₁))
    (cocycleBundleMap U C₂ (fun _ => P₂))
    (contMDiff_cocycleBundleMap C₁ U _ (fun _ _ => contDiff_const) (fun l w => hI₁ l w))
    (contMDiff_cocycleBundleMap C₂ U _ (fun _ _ => contDiff_const) (fun l w => hI₂ l w))
    (contMDiff_cocycleBundleMap U C₁ _ (fun _ _ => contDiff_const) (fun l w => hP₁ l w))
    (contMDiff_cocycleBundleMap U C₂ _ (fun _ _ => contDiff_const) (fun l w => hP₂ l w))
    (fun x v => by rw [cocycleBundleMap_comp]; simp only [hP₁I₁]; exact cocycleBundleMap_id C₁ x v)
    (fun x w => by rw [cocycleBundleMap_comp]; simp only [hP₁I₂]; exact cocycleBundleMap_zero C₂ C₁ x w)
    (fun x v => by rw [cocycleBundleMap_comp]; simp only [hP₂I₁]; exact cocycleBundleMap_zero C₁ C₂ x v)
    (fun x w => by rw [cocycleBundleMap_comp]; simp only [hP₂I₂]; exact cocycleBundleMap_id C₂ x w)
    (fun x u => by
      rw [cocycleBundleMap_comp, cocycleBundleMap_comp, cocycleBundleMap_add]
      simp only [hsum_mat]
      exact cocycleBundleMap_id U x u)

/-- Reindexed `HolomorphicCocycle` along a bijection `e : κ ≃ η`. -/
def HolomorphicCocycle.reindex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] {L : Submodule ℤ V}
    {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (C : HolomorphicCocycle L κ) (e : κ ≃ η) :
    HolomorphicCocycle L η where
  J l w := Matrix.reindex e e (C.J l w)
  zero w := by simp [C.zero]
  add l₁ l₂ w := by
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, C.add]
  holomorphic l a b := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact C.holomorphic l (e.symm a) (e.symm b)

theorem cocycleBundle_chern_reindex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L]
    [T2Space (ComplexTorus L)] [CompactSpace (ComplexTorus L)]
    {κ η : Type} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (C : HolomorphicCocycle L κ) (e : κ ≃ η) :
    letI := torusChartedSpace L
    letI : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) := torus_isRealManifold L
    bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := η)
        (V := (C.reindex e).Fiber) =
      bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := κ) (V := C.Fiber) := by
  let P : Matrix η κ ℂ := Matrix.of fun a b => if e b = a then 1 else 0
  let PInv : Matrix κ η ℂ := Matrix.of fun b a => if e b = a then 1 else 0
  have hleft : PInv * P = 1 := by
    ext b₁ b₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases h : b₁ = b₂
    · subst h
      rw [Finset.sum_eq_single (e b₁)]
      · simp [PInv, P]
      · intro a _ ha; simp [PInv, P, Ne.symm ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · refine (Finset.sum_eq_zero fun a _ => ?_).trans (ite_eq_right h).symm
      by_cases h1 : e b₁ = a
      · subst h1
        have h2 : e b₂ ≠ e b₁ := fun heq => h (e.injective heq).symm
        simp [PInv, P, h2]
      · simp [PInv, P, h1]
  have hright : P * PInv = 1 := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases h : a₁ = a₂
    · subst h
      rw [Finset.sum_eq_single (e.symm a₁)]
      · simp [P, PInv]
      · intro b _ hb
        have hne : e b ≠ a₁ := fun heq => hb (e.symm_apply_eq.mpr heq.symm).symm
        simp [P, PInv, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · refine (Finset.sum_eq_zero fun b _ => ?_).trans (ite_eq_right h).symm
      by_cases h1 : e b = a₁
      · subst h1; simp [P, PInv, h]
      · simp [P, PInv, h1]
  have hinter : ∀ (l : L) (w : V), P * C.J l w = (C.reindex e).J l w * P := by
    intro l w; ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (e.symm a), Finset.sum_eq_single (e b)]
    · simp [P, HolomorphicCocycle.reindex]
    · intro a' _ ha'; simp [P, Ne.symm ha']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro b' _ hb'
      have hne : e b' ≠ a := fun heq => hb' (e.symm_apply_eq.mpr heq.symm).symm
      simp [P, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  exact (cocycleBundle_chern_eq_of_gauge C (C.reindex e) (fun _ => P) (fun _ => PInv)
    (fun _ _ => contDiff_const) (fun _ _ => contDiff_const)
    (fun _ => hleft) (fun _ => hright) hinter).symm

/-- `1 × 1` `HolomorphicCocycle` on index `Unit` from a scalar holomorphic cocycle `c : L → V → ℂ`. -/
def HolomorphicCocycle.ofScalar {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] {L : Submodule ℤ V}
    (c : L → V → ℂ)
    (h0 : ∀ w, c 0 w = 1)
    (hadd : ∀ (l₁ l₂ : L) (w : V), c l₂ (w + l₁.val) * c l₁ w = c (l₁ + l₂) w)
    (hholo : ∀ l, ContDiff ℂ ∞ (c l)) :
    HolomorphicCocycle L Unit where
  J l w := Matrix.of fun _ _ => c l w
  zero w := by ext i j; cases i; cases j; simp [h0]
  add l₁ l₂ w := by
    ext i j; cases i; cases j
    rw [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton]
    simp [hadd]
  holomorphic l _ _ := hholo l

/-- `AppellHumbert.factor Ω s` packaged as a `HolomorphicCocycle L Unit`. -/
def appellHumbertCocycle {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {L : Submodule ℤ V}
    (Ω : AppellHumbert.IntegralHodgeForm L) (s : AppellHumbert.Splitting Ω) :
    HolomorphicCocycle L Unit :=
  HolomorphicCocycle.ofScalar
    (fun l w => AppellHumbert.factor Ω s l w)
    (AppellHumbert.factor_zero Ω s)
    (fun l₁ l₂ w => by
      rw [← AppellHumbert.factor_add Ω s l₂ l₁ w, add_comm])
    (fun l => AppellHumbert.contDiff_factor Ω s l)

/-- `appellHumbertCocycle Ω s` has first Chern character `deRhamClass (AppellHumbert.formClosed Ω)`. -/
theorem appellHumbertCocycle_firstChern {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    [T2Space (ComplexTorus L)]
    (Ω : AppellHumbert.IntegralHodgeForm L) (s : AppellHumbert.Splitting Ω) :
    letI := torusChartedSpace L
    letI : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) := torus_isRealManifold L
    letI : CompactSpace (ComplexTorus L) := torus_compact L
    bundleChernCharacterComponent (E := V) (M := ComplexTorus L) (κ := Unit)
        (V := (appellHumbertCocycle Ω s).Fiber) 1 =
      deRhamClass (AppellHumbert.formClosed Ω) := by
  let _ := torusChartedSpace L
  let _ : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) := torus_isRealManifold L
  let _ : CompactSpace (ComplexTorus L) := torus_compact L
  let _ : ∀ x, Module ℝ (AppellHumbert.LineFiber Ω s x) :=
    fun x => Module.restrictScalars ℝ ℂ (AppellHumbert.LineFiber Ω s x)
  let _ : ∀ x, IsScalarTower ℝ ℂ (AppellHumbert.LineFiber Ω s x) :=
    fun x => IsScalarTower.restrictScalars ℝ ℂ (AppellHumbert.LineFiber Ω s x)
  let _ : VectorBundle ℝ (Unit → ℂ) (AppellHumbert.LineFiber Ω s) :=
    nativeVectorBundleRealification
  let _ : ContMDiffVectorBundle ∞ (Unit → ℂ) (AppellHumbert.LineFiber Ω s) 𝓘(ℂ, V) :=
    have := AppellHumbert.line_isHolomorphic Ω s
    ContMDiffVectorBundle.of_le le_top
  let _ : ContMDiffVectorBundle ∞ (Unit → ℂ) (AppellHumbert.LineFiber Ω s) 𝓘(ℝ, V) :=
    nativeSmoothBundleRealification
  let φ : ∀ y : ComplexTorus L,
      (appellHumbertCocycle Ω s).Fiber y ≃ₗ[ℂ] AppellHumbert.LineFiber Ω s y := fun y =>
    let e₁ := trivializationAt (Unit → ℂ) (appellHumbertCocycle Ω s).Fiber y
    let e₂ := trivializationAt (Unit → ℂ) (AppellHumbert.LineFiber Ω s) y
    have hy₁ : y ∈ e₁.baseSet := mem_baseSet_trivializationAt _ _ y
    have hy₂ : y ∈ e₂.baseSet := mem_baseSet_trivializationAt _ _ y
    { (e₂.symmL ℂ y).toLinearMap.comp (e₁.continuousLinearMapAt ℂ y).toLinearMap with
      invFun := (e₁.symmL ℂ y).toLinearMap.comp (e₂.continuousLinearMapAt ℂ y).toLinearMap
      left_inv := fun v => by
        change e₁.symmL ℂ y (e₂.continuousLinearMapAt ℂ y (e₂.symmL ℂ y (e₁.continuousLinearMapAt ℂ y v))) = v
        rw [e₂.continuousLinearMapAt_symmL (R := ℂ) hy₂,
          e₁.symmL_continuousLinearMapAt (R := ℂ) hy₁]
      right_inv := fun w => by
        change e₂.symmL ℂ y (e₁.continuousLinearMapAt ℂ y (e₁.symmL ℂ y (e₂.continuousLinearMapAt ℂ y w))) = w
        rw [e₁.continuousLinearMapAt_symmL (R := ℂ) hy₁,
          e₂.symmL_continuousLinearMapAt (R := ℂ) hy₂] }
  have hcoord₁ : ∀ x₀ : ComplexTorus L,
      ∃ (e : Trivialization (Unit → ℂ) (π (Unit → ℂ) (appellHumbertCocycle Ω s).Fiber))
        (_ : MemTrivializationAtlas e)
        (f : Trivialization (Unit → ℂ) (π (Unit → ℂ) (AppellHumbert.LineFiber Ω s)))
        (_ : MemTrivializationAtlas f)
        (A : ComplexTorus L → Matrix Unit Unit ℂ),
        x₀ ∈ e.baseSet ∩ f.baseSet ∧
        (∀ a b, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun y => A y a b) x₀) ∧
        (∀ y ∈ e.baseSet ∩ f.baseSet, ∀ u : Unit → ℂ,
          f.continuousLinearMapAt ℂ y ((φ y).toLinearMap (e.symmL ℂ y u)) = (A y).mulVec u) := by
    intro x₀
    refine ⟨trivializationAt (Unit → ℂ) (appellHumbertCocycle Ω s).Fiber x₀, inferInstance,
      trivializationAt (Unit → ℂ) (AppellHumbert.LineFiber Ω s) x₀, inferInstance,
      fun _ => 1, ⟨AppellHumbert.in_chart L x₀, AppellHumbert.in_chart L x₀⟩,
      fun _ _ => contMDiffAt_const, fun y hy u => ?_⟩
    rw [Matrix.one_mulVec]
    let e₀ := trivializationAt (Unit → ℂ) (appellHumbertCocycle Ω s).Fiber x₀
    let e_y := trivializationAt (Unit → ℂ) (appellHumbertCocycle Ω s).Fiber y
    let f₀ := trivializationAt (Unit → ℂ) (AppellHumbert.LineFiber Ω s) x₀
    let f_y := trivializationAt (Unit → ℂ) (AppellHumbert.LineFiber Ω s) y
    have hy_self : y ∈ (AppellHumbert.chart L y).source := AppellHumbert.in_chart L y
    have he_int : y ∈ e₀.baseSet ∩ e_y.baseSet := ⟨hy.1, hy_self⟩
    have hf_int : y ∈ f_y.baseSet ∩ f₀.baseSet := ⟨hy_self, hy.2⟩
    change f₀.continuousLinearMapAt ℂ y
      (f_y.symmL ℂ y (e_y.continuousLinearMapAt ℂ y (e₀.symmL ℂ y u))) = u
    have hstep_e : e_y.continuousLinearMapAt ℂ y (e₀.symmL ℂ y u) =
        ((appellHumbertCocycle Ω s).bundleCore.coordChange x₀ y y) u := by
      rw [e₀.symmL_apply he_int.1, e_y.continuousLinearMapAt_apply_of_mem ℂ he_int.2,
        ← e₀.coordChangeL_apply (R := ℂ) e_y he_int u,
        VectorBundleCore.trivializationAt_coordChange_eq (appellHumbertCocycle Ω s).bundleCore he_int]
      rfl
    rw [hstep_e]
    let v_mid := ((appellHumbertCocycle Ω s).bundleCore.coordChange x₀ y y) u
    change f₀.continuousLinearMapAt ℂ y (f_y.symmL ℂ y v_mid) = u
    rw [f_y.symmL_apply hf_int.1, f₀.continuousLinearMapAt_apply_of_mem ℂ hf_int.2,
      ← f_y.coordChangeL_apply (R := ℂ) f₀ hf_int v_mid,
      VectorBundleCore.trivializationAt_coordChange_eq
        (AppellHumbert.bundleCore Ω s (Unit → ℂ)) hf_int,
      AppellHumbert.bundleCore_coordChange]
    change (AppellHumbert.factor Ω s (AppellHumbert.displacement L y x₀ y)
      (AppellHumbert.chart L y y) • ContinuousLinearMap.id ℂ (Unit → ℂ)) v_mid = u
    dsimp only [v_mid, HolomorphicCocycle.bundleCore, appellHumbertCocycle,
      HolomorphicCocycle.ofScalar, id_eq]
    funext a; cases a
    rw [smul_apply, ContinuousLinearMap.id_apply, matrixToCLM_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.of_apply]
    have hch : AppellHumbert.chart L y y =
        AppellHumbert.chart L x₀ y + (AppellHumbert.displacement L x₀ y y).val :=
      AppellHumbert.chart_eq_add_displacement L x₀ y y ⟨hy.1, hy_self⟩
    have hdisp0 : AppellHumbert.displacement L y x₀ y + AppellHumbert.displacement L x₀ y y = 0 := by
      rw [AppellHumbert.displacement_comp L x₀ y x₀ y ⟨⟨hy.1, hy_self⟩, hy.1⟩,
        AppellHumbert.displacement_self L x₀ y hy.1]
    rw [hch, ← mul_assoc, ← AppellHumbert.factor_add Ω s, hdisp0, AppellHumbert.factor_zero,
      one_mul]
  have hcoord₂ : ∀ x₀ : ComplexTorus L,
      ∃ (f : Trivialization (Unit → ℂ) (π (Unit → ℂ) (AppellHumbert.LineFiber Ω s)))
        (_ : MemTrivializationAtlas f)
        (e : Trivialization (Unit → ℂ) (π (Unit → ℂ) (appellHumbertCocycle Ω s).Fiber))
        (_ : MemTrivializationAtlas e)
        (A : ComplexTorus L → Matrix Unit Unit ℂ),
        x₀ ∈ f.baseSet ∩ e.baseSet ∧
        (∀ a b, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun y => A y a b) x₀) ∧
        (∀ y ∈ f.baseSet ∩ e.baseSet, ∀ u : Unit → ℂ,
          e.continuousLinearMapAt ℂ y ((φ y).symm.toLinearMap (f.symmL ℂ y u)) = (A y).mulVec u) := by
    intro x₀
    refine ⟨trivializationAt (Unit → ℂ) (AppellHumbert.LineFiber Ω s) x₀, inferInstance,
      trivializationAt (Unit → ℂ) (appellHumbertCocycle Ω s).Fiber x₀, inferInstance,
      fun _ => 1, ⟨AppellHumbert.in_chart L x₀, AppellHumbert.in_chart L x₀⟩,
      fun _ _ => contMDiffAt_const, fun y hy u => ?_⟩
    rw [Matrix.one_mulVec]
    let e₀ := trivializationAt (Unit → ℂ) (appellHumbertCocycle Ω s).Fiber x₀
    let e_y := trivializationAt (Unit → ℂ) (appellHumbertCocycle Ω s).Fiber y
    let f₀ := trivializationAt (Unit → ℂ) (AppellHumbert.LineFiber Ω s) x₀
    let f_y := trivializationAt (Unit → ℂ) (AppellHumbert.LineFiber Ω s) y
    have hy_self : y ∈ (AppellHumbert.chart L y).source := AppellHumbert.in_chart L y
    have hf_int : y ∈ f₀.baseSet ∩ f_y.baseSet := ⟨hy.1, hy_self⟩
    have he_int : y ∈ e_y.baseSet ∩ e₀.baseSet := ⟨hy_self, hy.2⟩
    change e₀.continuousLinearMapAt ℂ y
      (e_y.symmL ℂ y (f_y.continuousLinearMapAt ℂ y (f₀.symmL ℂ y u))) = u
    have hstep_f : f_y.continuousLinearMapAt ℂ y (f₀.symmL ℂ y u) =
        (AppellHumbert.factor Ω s (AppellHumbert.displacement L x₀ y y)
          (AppellHumbert.chart L x₀ y) • ContinuousLinearMap.id ℂ (Unit → ℂ)) u := by
      rw [f₀.symmL_apply hf_int.1, f_y.continuousLinearMapAt_apply_of_mem ℂ hf_int.2,
        ← f₀.coordChangeL_apply (R := ℂ) f_y hf_int u,
        VectorBundleCore.trivializationAt_coordChange_eq
          (AppellHumbert.bundleCore Ω s (Unit → ℂ)) hf_int,
        AppellHumbert.bundleCore_coordChange]
      rfl
    rw [hstep_f]
    let v_mid := (AppellHumbert.factor Ω s (AppellHumbert.displacement L x₀ y y)
      (AppellHumbert.chart L x₀ y) • ContinuousLinearMap.id ℂ (Unit → ℂ)) u
    change e₀.continuousLinearMapAt ℂ y (e_y.symmL ℂ y v_mid) = u
    rw [e_y.symmL_apply he_int.1, e₀.continuousLinearMapAt_apply_of_mem ℂ he_int.2,
      ← e_y.coordChangeL_apply (R := ℂ) e₀ he_int v_mid,
      VectorBundleCore.trivializationAt_coordChange_eq (appellHumbertCocycle Ω s).bundleCore he_int]
    change (((appellHumbertCocycle Ω s).bundleCore).coordChange y x₀ y) v_mid = u
    dsimp only [v_mid, HolomorphicCocycle.bundleCore, appellHumbertCocycle,
      HolomorphicCocycle.ofScalar, id_eq]
    funext a; cases a
    rw [matrixToCLM_apply]
    simp only [Matrix.mulVec, dotProduct, Fintype.univ_punit, Finset.sum_singleton,
      Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul]
    have hch : AppellHumbert.chart L y y =
        AppellHumbert.chart L x₀ y + (AppellHumbert.displacement L x₀ y y).val :=
      AppellHumbert.chart_eq_add_displacement L x₀ y y ⟨hy.1, hy_self⟩
    have hdisp0 : AppellHumbert.displacement L y x₀ y + AppellHumbert.displacement L x₀ y y = 0 := by
      rw [AppellHumbert.displacement_comp L x₀ y x₀ y ⟨⟨hy.1, hy_self⟩, hy.1⟩,
        AppellHumbert.displacement_self L x₀ y hy.1]
    rw [hch, ← mul_assoc, ← AppellHumbert.factor_add Ω s, hdisp0, AppellHumbert.factor_zero,
      one_mul]
  rw [bundleChernCharacterComponent_eq_of_smoothIso φ
    (contMDiff_complexBundleMapTotal_of_coord _ hcoord₁)
    (contMDiff_complexBundleMapTotal_of_coord _ hcoord₂) 1]
  exact AppellHumbert.appellHumbert_firstChern Ω s

/-- Universal `ZLattice` character-gauge identification: if a holomorphic scalar cocycle `C`
differs from `AppellHumbert.factor Ω s` by `exp(g(w + l) - g(w))` times a `w`-independent factor,
then `C` is `C^∞`-gauge-equivalent to `appellHumbertCocycle Ω s` and has
`ch₁ = deRhamClass (AppellHumbert.formClosed Ω)`. -/
theorem cocycleLine_firstChern_eq_appellHumbert {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    [T2Space (ComplexTorus L)]
    (c : L → V → ℂ)
    (h0 : ∀ w, c 0 w = 1)
    (hadd : ∀ (l₁ l₂ : L) (w : V), c l₂ (w + l₁.val) * c l₁ w = c (l₁ + l₂) w)
    (hholo : ∀ l, ContDiff ℂ ∞ (c l))
    (hne : ∀ l, c l 0 ≠ 0)
    (Ω : AppellHumbert.IntegralHodgeForm L) (s : AppellHumbert.Splitting Ω)
    (g : V → ℂ) (hg_smooth : ContDiff ℝ ∞ g)
    (hconst : ∀ (l : L) (w : V),
      c l w * Complex.exp (g w - g (w + l.val)) * (AppellHumbert.factor Ω s l w)⁻¹ =
        c l 0 * Complex.exp (g 0 - g (0 + l.val)) * (AppellHumbert.factor Ω s l 0)⁻¹) :
    letI := torusChartedSpace L
    letI : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) := torus_isRealManifold L
    letI : CompactSpace (ComplexTorus L) := torus_compact L
    let C := HolomorphicCocycle.ofScalar c h0 hadd hholo
    bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := Unit) (V := C.Fiber) =
      bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := Unit)
        (V := (appellHumbertCocycle Ω s).Fiber) ∧
    bundleChernCharacterComponent (E := V) (M := ComplexTorus L) (κ := Unit) (V := C.Fiber) 1 =
      deRhamClass (AppellHumbert.formClosed Ω) := by
  classical
  let _ := torusChartedSpace L
  let _ : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) := torus_isRealManifold L
  let _ : CompactSpace (ComplexTorus L) := torus_compact L
  have _ := ZLattice.module_free ℝ L
  have _ := ZLattice.module_finite ℝ L
  let C := HolomorphicCocycle.ofScalar c h0 hadd hholo
  let ρ : L → ℂ := fun l =>
    c l 0 * Complex.exp (g 0 - g (0 + l.val)) * (AppellHumbert.factor Ω s l 0)⁻¹
  have hfac_ne : ∀ (l : L) (w : V), AppellHumbert.factor Ω s l w ≠ 0 :=
    fun _ _ => Complex.exp_ne_zero _
  have hρ_ne : ∀ l : L, ρ l ≠ 0 := fun l =>
    mul_ne_zero (mul_ne_zero (hne l) (Complex.exp_ne_zero _)) (inv_ne_zero (hfac_ne l 0))
  have hρ_zero : ρ 0 = 1 := by
    dsimp only [ρ]
    rw [h0, Submodule.coe_zero, add_zero, sub_self, Complex.exp_zero,
      AppellHumbert.factor_zero, inv_one, mul_one, mul_one]
  have hρ_add : ∀ l₁ l₂ : L, ρ (l₁ + l₂) = ρ l₁ * ρ l₂ := by
    intro l₁ l₂
    have h1 := hconst l₂ (0 + l₁.val)
    dsimp only [ρ] at h1 ⊢
    rw [← hadd l₁ l₂ 0,
      show 0 + (l₁ + l₂).val = (0 + l₁.val) + l₂.val by rw [Submodule.coe_add, add_assoc],
      show g 0 - g ((0 + l₁.val) + l₂.val) =
        (g 0 - g (0 + l₁.val)) + (g (0 + l₁.val) - g ((0 + l₁.val) + l₂.val)) by ring,
      Complex.exp_add,
      show l₁ + l₂ = l₂ + l₁ from add_comm l₁ l₂,
      AppellHumbert.factor_add Ω s l₂ l₁ 0, mul_inv]
    calc (c l₂ (0 + l₁.val) * c l₁ 0) *
          (Complex.exp (g 0 - g (0 + l₁.val)) *
            Complex.exp (g (0 + l₁.val) - g ((0 + l₁.val) + l₂.val))) *
          ((AppellHumbert.factor Ω s l₂ (0 + l₁.val))⁻¹ * (AppellHumbert.factor Ω s l₁ 0)⁻¹)
        = (c l₁ 0 * Complex.exp (g 0 - g (0 + l₁.val)) * (AppellHumbert.factor Ω s l₁ 0)⁻¹) *
            (c l₂ (0 + l₁.val) *
              Complex.exp (g (0 + l₁.val) - g ((0 + l₁.val) + l₂.val)) *
              (AppellHumbert.factor Ω s l₂ (0 + l₁.val))⁻¹) := by ring
      _ = (c l₁ 0 * Complex.exp (g 0 - g (0 + l₁.val)) * (AppellHumbert.factor Ω s l₁ 0)⁻¹) *
            (c l₂ 0 * Complex.exp (g 0 - g (0 + l₂.val)) *
              (AppellHumbert.factor Ω s l₂ 0)⁻¹) := by rw [h1]
  have hρ_nsmul : ∀ (k : ℕ) (l : L), ρ (k • l) = (ρ l) ^ k := by
    intro k l
    induction k with
    | zero => simp [hρ_zero]
    | succ k ih => rw [succ_nsmul, hρ_add, ih, pow_succ]
  have hρ_neg : ∀ l : L, ρ (-l) = (ρ l)⁻¹ := by
    intro l
    have hmul : ρ l * ρ (-l) = 1 := by
      rw [← hρ_add, add_neg_cancel, hρ_zero]
    exact mul_left_cancel₀ (hρ_ne l) (hmul.trans (mul_inv_cancel₀ (hρ_ne l)).symm)
  have hρ_zsmul : ∀ (n : ℤ) (l : L), ρ (n • l) = (ρ l) ^ n := by
    intro n l
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, hρ_nsmul]
    | negSucc k =>
      rw [negSucc_zsmul, hρ_neg, zpow_negSucc, hρ_nsmul]
  let b := Module.Free.chooseBasis ℤ L
  let bR : Module.Basis (Module.Free.ChooseBasisIndex ℤ L) ℝ V := b.ofZLatticeBasis ℝ L
  let Lα_lin : V →ₗ[ℝ] ℂ :=
    ∑ i, (Complex.ofRealLI.toLinearMap.comp (bR.coord i)).smulRight (Complex.log (ρ (b i)))
  let Lα : V →L[ℝ] ℂ := Lα_lin.toContinuousLinearMap
  have hLα_exp : ∀ l : L, Complex.exp (Lα l.val) = ρ l := by
    intro l
    have hl_sum : l = ∑ i, (b.repr l i) • b i := (b.sum_repr l).symm
    have hl_val : l.val = ∑ i, ((b.repr l i : ℤ) : ℝ) • bR i := by
      conv_lhs => rw [hl_sum]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb_coe : bR i = (b i).val := by simp [bR]
      rw [hb_coe, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ]
    have hLα_apply : Lα l.val =
        ∑ i, ((b.repr l i : ℤ) : ℂ) * Complex.log (ρ (b i)) := by
      change Lα_lin l.val = _
      dsimp only [Lα_lin]
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [LinearMap.smulRight_apply, LinearMap.comp_apply,
        LinearIsometry.coe_toLinearMap, Complex.ofRealLI_apply, smul_eq_mul]
      congr 1
      rw [hl_val, map_sum]
      rw [Finset.sum_eq_single i]
      · simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      · intro j _ hj
        simp [Module.Basis.coord_apply, Module.Basis.repr_self, hj.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hLα_apply, Complex.exp_sum]
    have hρ_prod : ∀ (s : Finset (Module.Free.ChooseBasisIndex ℤ L)),
        ρ (∑ i ∈ s, (b.repr l i) • b i) = ∏ i ∈ s, (ρ (b i)) ^ (b.repr l i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hρ_zero]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, hρ_add, hρ_zsmul, ih, Finset.prod_insert hi]
    conv_rhs => rw [hl_sum]
    rw [hρ_prod Finset.univ]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_int_mul, Complex.exp_log (hρ_ne (b i))]
  let ψ : V → ℂ := fun w => Complex.exp (g w + Lα w)
  let ψInv : V → ℂ := fun w => Complex.exp (-(g w + Lα w))
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    Complex.contDiff_exp.comp (hg_smooth.add Lα.contDiff)
  have hψInv_smooth : ContDiff ℝ ∞ ψInv :=
    Complex.contDiff_exp.comp (hg_smooth.add Lα.contDiff).neg
  have htot : bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := Unit) (V := C.Fiber) =
      bundleTotalChernCharacter (E := V) (M := ComplexTorus L) (κ := Unit)
        (V := (appellHumbertCocycle Ω s).Fiber) := by
    refine cocycleBundle_chern_eq_of_gauge C (appellHumbertCocycle Ω s)
      (fun w => Matrix.of fun _ _ => ψInv w) (fun w => Matrix.of fun _ _ => ψ w)
      (fun _ _ => hψInv_smooth) (fun _ _ => hψ_smooth)
      (fun w => by
        ext i j; cases i; cases j
        rw [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton]
        simp only [Matrix.of_apply, Matrix.one_apply_eq, ψ, ψInv,
          ← Complex.exp_add, add_neg_cancel, Complex.exp_zero])
      (fun w => by
        ext i j; cases i; cases j
        rw [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton]
        simp only [Matrix.of_apply, Matrix.one_apply_eq, ψ, ψInv,
          ← Complex.exp_add, neg_add_cancel, Complex.exp_zero])
      (fun l w => by
        ext i j; cases i; cases j
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
          Finset.sum_singleton]
        simp only [Matrix.of_apply, C, appellHumbertCocycle, HolomorphicCocycle.ofScalar]
        have hrel : c l w * Complex.exp (g w - g (w + l.val)) =
            ρ l * AppellHumbert.factor Ω s l w := by
          have hc := hconst l w
          change c l w * Complex.exp (g w - g (w + l.val)) * (AppellHumbert.factor Ω s l w)⁻¹ =
            ρ l at hc
          calc c l w * Complex.exp (g w - g (w + l.val))
              = (c l w * Complex.exp (g w - g (w + l.val)) *
                  (AppellHumbert.factor Ω s l w)⁻¹) * AppellHumbert.factor Ω s l w := by
                rw [mul_assoc, inv_mul_cancel₀ (hfac_ne l w), mul_one]
            _ = ρ l * AppellHumbert.factor Ω s l w := by rw [hc]
        dsimp only [ψInv]
        have hexp_split : Complex.exp (-(g (w + l.val) + Lα (w + l.val))) =
            Complex.exp (-(g w + Lα w)) * Complex.exp (g w - g (w + l.val)) *
              (Complex.exp (Lα l.val))⁻¹ := by
          rw [← Complex.exp_neg (Lα l.val), ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          rw [map_add Lα]
          ring
        rw [hexp_split, hLα_exp l]
        calc (Complex.exp (-(g w + Lα w)) * Complex.exp (g w - g (w + l.val)) * (ρ l)⁻¹) * c l w
            = Complex.exp (-(g w + Lα w)) * ((c l w * Complex.exp (g w - g (w + l.val))) * (ρ l)⁻¹) := by
              ring
          _ = Complex.exp (-(g w + Lα w)) * ((ρ l * AppellHumbert.factor Ω s l w) * (ρ l)⁻¹) := by
              rw [hrel]
          _ = AppellHumbert.factor Ω s l w * Complex.exp (-(g w + Lα w)) := by
              have hinv : ρ l * (ρ l)⁻¹ = 1 := mul_inv_cancel₀ (hρ_ne l)
              linear_combination (Complex.exp (-(g w + Lα w)) * AppellHumbert.factor Ω s l w) * hinv)
  refine ⟨htot, ?_⟩
  rw [← bundleTotalChernCharacter_apply, htot, bundleTotalChernCharacter_apply,
    appellHumbertCocycle_firstChern]

/-! ### 3. Equivariant `C^∞` Hermitian splitting `E₀ ⊕ ℱ̃_6 ≃_{C^∞} ℰ̃_{10}` -/

/-- Projection of the `g`-dimensional central period lattice `(ppavPeriodData g).L₀` onto
`(ppavPeriodData 3).L₀`. -/
def ppavProjL0 {g : ℕ} (hg : 3 ≤ g) (l : (ppavPeriodData g).L₀) : (ppavPeriodData 3).L₀ :=
  ⟨ppavCoverProj g hg l.val, ppavCoverProj_mem_L0 hg l.property⟩

@[simp] theorem ppavProjL0_zero {g : ℕ} (hg : 3 ≤ g) : ppavProjL0 hg 0 = 0 := by
  apply Subtype.ext
  exact (ppavCoverProj g hg).map_zero

theorem ppavProjL0_add {g : ℕ} (hg : 3 ≤ g) (l₁ l₂ : (ppavPeriodData g).L₀) :
    ppavProjL0 hg (l₁ + l₂) = ppavProjL0 hg l₁ + ppavProjL0 hg l₂ := by
  apply Subtype.ext
  exact (ppavCoverProj g hg).map_add l₁.val l₂.val

/-- Pulled-back holomorphic rank-`10` cocycle `ℰ̃_{10}` on `AbelianCover g`. -/
def ppavCocycle10 {g : ℕ} (hg : 3 ≤ g) :
    HolomorphicCocycle (ppavPeriodData g).L₀ (Fin 10) where
  J l w := ppavJTilde10 (ppavProjL0 hg l) (ppavCoverProj g hg w)
  zero w := by simp [ppavProjL0_zero]
  add l₁ l₂ w := by
    rw [ppavProjL0_add, (ppavCoverProj g hg).map_add]
    exact ppavJTilde10_add (ppavProjL0 hg l₁) (ppavProjL0 hg l₂) (ppavCoverProj g hg w)
  holomorphic l i j :=
    (contDiff_ppavJTilde10_entry (ppavProjL0 hg l) i j).comp (ppavCoverProj g hg).contDiff

/-- Pulled-back holomorphic rank-`6` cocycle `ℱ̃_6` on `AbelianCover g`. -/
def ppavCocycle6 {g : ℕ} (hg : 3 ≤ g) :
    HolomorphicCocycle (ppavPeriodData g).L₀ (Fin 6) where
  J l w := ppavJTilde6 (ppavProjL0 hg l) (ppavCoverProj g hg w)
  zero w := by simp [ppavProjL0_zero]
  add l₁ l₂ w := by
    rw [ppavProjL0_add, (ppavCoverProj g hg).map_add]
    exact ppavJTilde6_add (ppavProjL0 hg l₁) (ppavProjL0 hg l₂) (ppavCoverProj g hg w)
  holomorphic l i j :=
    (contDiff_ppavJTilde6_entry (ppavProjL0 hg l) i j).comp (ppavCoverProj g hg).contDiff

/-- Real lift of `ppavPBaseEB n l`. -/
def ppavPBaseEBReal (n : Fin 6) (l : (ppavPeriodData 3).L₀) : ℝ :=
  let m := ppavLatticeM l
  let s := ppavLatticeS l
  match n with
  | 0 => 0
  | 1 => 0
  | 2 => (1 / 4 : ℝ) * (s 1 : ℝ)
  | 3 => (1 / 4 : ℝ) * (s 1 : ℝ) + (1 / 4 : ℝ) * (s 2 : ℝ)
  | 4 => (1 / 4 : ℝ) * (s 0 : ℝ) + (1 / 4 : ℝ) * (s 2 : ℝ)
  | 5 => (1 / 4 : ℝ) * (s 0 : ℝ) - (1 / 2 : ℝ) * (m 1 : ℝ)

theorem ppavPBaseEB_eq_ofReal (n : Fin 6) (l : (ppavPeriodData 3).L₀) :
    ppavPBaseEB n l = (ppavPBaseEBReal n l : ℂ) := by
  fin_cases n <;> simp [ppavPBaseEB, ppavPBaseEBReal]

/-- Real lift of `ppavNodeEB r l`. -/
def ppavNodeEBReal (r : Fin 6) (l : (ppavPeriodData 3).L₀) : ℝ :=
  let m := ppavLatticeM l
  let s := ppavLatticeS l
  match r with
  | 0 => 0
  | 1 => (1 / 4 : ℝ) * (s 1 : ℝ)
  | 2 => (1 / 4 : ℝ) * (s 1 : ℝ) + (1 / 4 : ℝ) * (s 2 : ℝ)
  | 3 => (1 / 4 : ℝ) * (s 0 : ℝ) + (1 / 4 : ℝ) * (s 1 : ℝ) + (1 / 4 : ℝ) * (s 2 : ℝ)
  | 4 => (1 / 4 : ℝ) * (s 0 : ℝ) + (1 / 4 : ℝ) * (s 2 : ℝ) - (1 / 2 : ℝ) * (m 1 : ℝ)
  | 5 => (1 / 4 : ℝ) * (s 0 : ℝ) - (1 / 2 : ℝ) * (m 1 : ℝ) - (1 / 2 : ℝ) * (m 2 : ℝ)

theorem ppavNodeEB_eq_ofReal (r : Fin 6) (l : (ppavPeriodData 3).L₀) :
    ppavNodeEB r l = (ppavNodeEBReal r l : ℂ) := by
  fin_cases r <;> simp [ppavNodeEB, ppavNodeEBReal]

private theorem unit_phase_mul_star (x : ℝ) :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) *
      star (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) = 1 := by
  change Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) = 1
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h0 : (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) +
      (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = 0 := by
    apply Complex.ext <;> simp
  rw [h0, Complex.exp_zero]

theorem ppavJ6_mul_conjTranspose (l : (ppavPeriodData 3).L₀) :
    ppavJ6 l * (ppavJ6 l)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [ppavJ6, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, ppavNodeEB_eq_ofReal]
      exact unit_phase_mul_star (ppavNodeEBReal i l)
    · intro k _ hki
      simp [ppavJ6, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik
      simp [ppavJ6, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    · simp [ppavJ6, Matrix.diagonal_apply_ne _ hik]

theorem ppavJ6_conjTranspose_mul (l : (ppavPeriodData 3).L₀) :
    (ppavJ6 l)ᴴ * ppavJ6 l = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [ppavJ6, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, ppavNodeEB_eq_ofReal]
      rw [mul_comm]
      exact unit_phase_mul_star (ppavNodeEBReal i l)
    · intro k _ hki
      simp [ppavJ6, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki
      simp [ppavJ6, Matrix.diagonal_apply_ne _ hij]
    · simp [ppavJ6, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hki]

theorem ppavDiagSign_mul_conjTranspose (m : ℤ) :
    ppavDiagSign m * (ppavDiagSign m)ᴴ = 1 := by
  have hm2 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [ppavDiagSign, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hm2]

theorem ppavPermParity_mul_conjTranspose (s : ℤ) :
    ppavPermParity s * (ppavPermParity s)ᴴ = 1 := by
  unfold ppavPermParity
  by_cases hs : s % 2 = 0 <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [hs, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two])

/-- `1 × 1` inverse Hermitian metric block `exp(-2 π (Im w)²)`. -/
def ppavD1 (w : ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ => (Real.exp (-2 * Real.pi * w.im ^ 2) : ℂ)

/-- `2 × 2` inverse Hermitian metric block `exp(-π (Im w)²) • 1_2`. -/
def ppavD2 (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.exp (-Real.pi * w.im ^ 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem ppavBlock1_mul_D1 (eb α : ℝ) (w : ℂ) (m s : ℤ) :
    ppavBlock1 (eb : ℂ) (α : ℂ) w s * ppavD1 w *
        (ppavBlock1 (eb : ℂ) (α : ℂ) w s)ᴴ =
      ppavD1 (w + (m : ℂ) + (s : ℂ) * Complex.I) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    ppavBlock1, ppavD1, Matrix.of_apply]
  change (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb : ℂ) -
        (Real.pi : ℂ) * (s : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((α : ℂ) + w)) *
      ((Real.exp (-2 * Real.pi * w.im ^ 2) : ℝ) : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb : ℂ) -
        (Real.pi : ℂ) * (s : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((α : ℂ) + w))) =
    ((Real.exp (-2 * Real.pi * (w + (m : ℂ) + (s : ℂ) * Complex.I).im ^ 2) : ℝ) : ℂ)
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_conj, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [sq] <;> ring

theorem ppavBlock2_mul_D2 (eb : ℝ) (w : ℂ) (m s : ℤ) :
    ppavBlock2 (eb : ℂ) w m s * ppavD2 w * (ppavBlock2 (eb : ℂ) w m s)ᴴ =
      ppavD2 (w + (m : ℂ) + (s : ℂ) * Complex.I) := by
  unfold ppavBlock2 ppavD2
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hU : (ppavDiagSign m * ppavPermParity s) *
      ((ppavPermParity s)ᴴ * (ppavDiagSign m)ᴴ) = 1 := by
    calc (ppavDiagSign m * ppavPermParity s) *
          ((ppavPermParity s)ᴴ * (ppavDiagSign m)ᴴ)
        = ppavDiagSign m * (ppavPermParity s * (ppavPermParity s)ᴴ) *
            (ppavDiagSign m)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [ppavPermParity_mul_conjTranspose, Matrix.mul_one,
            ppavDiagSign_mul_conjTranspose]
  rw [hU]
  congr 1
  change (starRingEnd ℂ) (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb : ℂ) -
        ((Real.pi : ℂ) / 2) * (s : ℂ) ^ 2 +
        (Real.pi : ℂ) * Complex.I * (s : ℂ) * w)) *
      (((Real.exp (-Real.pi * w.im ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb : ℂ) -
        ((Real.pi : ℂ) / 2) * (s : ℂ) ^ 2 +
        (Real.pi : ℂ) * Complex.I * (s : ℂ) * w)) =
    ((Real.exp (-Real.pi * (w + (m : ℂ) + (s : ℂ) * Complex.I).im ^ 2) : ℝ) : ℂ)
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_conj, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [sq, map_ofNat] <;> ring

/-- Block-diagonal `10 × 10` positive inverse Hermitian metric on `PPAVBlockIdx10`. -/
def ppavD10Raw (z : AbelianCover 3) : Matrix PPAVBlockIdx10 PPAVBlockIdx10 ℂ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.fromBlocks (ppavD1 (z 0)) 0 0 (ppavD2 (z 1))) 0 0
      (Matrix.fromBlocks (ppavD2 (z 2)) 0 0 (ppavD1 (z 0))))
    0 0
    (Matrix.fromBlocks (ppavD2 (z 1)) 0 0 (ppavD2 (z 2)))

/-- Positive diagonal `10 × 10` inverse Hermitian metric `D_{10}(z)` on `Fin 10`. -/
def ppavD10 (z : AbelianCover 3) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.reindex ppavBlock10Equiv ppavBlock10Equiv (ppavD10Raw z)

/-- Real positive diagonal entries of `ppavD10 z`. -/
def ppavD10DiagReal (z : AbelianCover 3) (i : Fin 10) : ℝ :=
  match ppavBlock10Equiv.symm i with
  | Sum.inl (Sum.inl (Sum.inl _)) => Real.exp (-2 * Real.pi * (z 0).im ^ 2)
  | Sum.inl (Sum.inl (Sum.inr _)) => Real.exp (-Real.pi * (z 1).im ^ 2)
  | Sum.inl (Sum.inr (Sum.inl _)) => Real.exp (-Real.pi * (z 2).im ^ 2)
  | Sum.inl (Sum.inr (Sum.inr _)) => Real.exp (-2 * Real.pi * (z 0).im ^ 2)
  | Sum.inr (Sum.inl _) => Real.exp (-Real.pi * (z 1).im ^ 2)
  | Sum.inr (Sum.inr _) => Real.exp (-Real.pi * (z 2).im ^ 2)

theorem ppavD10DiagReal_pos (z : AbelianCover 3) (i : Fin 10) :
    0 < ppavD10DiagReal z i := by
  unfold ppavD10DiagReal
  rcases ppavBlock10Equiv.symm i with (((_ | _) | (_ | _)) | (_ | _)) <;>
    exact Real.exp_pos _

theorem ppavD10_apply (z : AbelianCover 3) (i j : Fin 10) :
    ppavD10 z i j = if i = j then (ppavD10DiagReal z i : ℂ) else 0 := by
  have hraw_ne : ∀ {a b : PPAVBlockIdx10}, a ≠ b → ppavD10Raw z a b = 0 := by
    intro a b hab
    rcases a with (((a0 | a1) | (a2 | a3)) | (a4 | a5)) <;>
      rcases b with (((b0 | b1) | (b2 | b3)) | (b4 | b5))
    all_goals
      first
      | (have : a0 = b0 := Subsingleton.elim _ _; exact (hab (by subst this; rfl)).elim)
      | (have : a3 = b3 := Subsingleton.elim _ _; exact (hab (by subst this; rfl)).elim)
      | simp_all [ppavD10Raw, ppavD1, ppavD2]
  unfold ppavD10 ppavD10DiagReal
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rcases ppavBlock10Equiv.symm i with (((_ | _) | (_ | _)) | (_ | _)) <;>
      simp [ppavD10Raw, ppavD1, ppavD2]
  · simp only [hij, ↓reduceIte]
    exact hraw_ne fun h => hij (ppavBlock10Equiv.symm.injective h)

theorem contDiff_ppavD10_entry (i j : Fin 10) :
    ContDiff ℝ ∞ (fun z : AbelianCover 3 => ppavD10 z i j) := by
  have him : ∀ d : Fin 3, ContDiff ℝ ∞ (fun z : AbelianCover 3 => (z d).im) :=
    fun d => Complex.imCLM.contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) d).contDiff)
  have hdiag : ContDiff ℝ ∞ (fun z : AbelianCover 3 => (ppavD10DiagReal z i : ℂ)) := by
    unfold ppavD10DiagReal
    rcases ppavBlock10Equiv.symm i with (((_ | _) | (_ | _)) | (_ | _)) <;>
      exact Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul ((him _).pow 2)))
  have hfun : (fun z : AbelianCover 3 => ppavD10 z i j) =
      if i = j then (fun z => (ppavD10DiagReal z i : ℂ)) else fun _ => 0 := by
    funext z; rw [ppavD10_apply]; split_ifs <;> rfl
  rw [hfun]
  split_ifs
  · exact hdiag
  · exact contDiff_const

theorem ppavJE10_mul_D10 (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    ppavJE10 l z * ppavD10 z * (ppavJE10 l z)ᴴ = ppavD10 (z + ppavZCoord l.val) := by
  have hreindex_conj : ∀ M : Matrix PPAVBlockIdx10 PPAVBlockIdx10 ℂ,
      (Matrix.reindex ppavBlock10Equiv ppavBlock10Equiv M)ᴴ =
        Matrix.reindex ppavBlock10Equiv ppavBlock10Equiv (Mᴴ) := by
    intro M; ext a b; rfl
  unfold ppavJE10 ppavD10
  rw [hreindex_conj]
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  unfold ppavJE10Raw ppavD10Raw
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hz : ∀ d : Fin 3, (z + ppavZCoord l.val) d =
      z d + (ppavLatticeM l d : ℂ) + (ppavLatticeS l d : ℂ) * Complex.I := by
    intro d; rw [Pi.add_apply, ppavZCoord_L0, ← add_assoc]
  have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by norm_num
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp only [hz, ppavPBaseEB_eq_ofReal]
  rw [h0, hhalf,
    ppavBlock1_mul_D1 _ 0 (z 0) (ppavLatticeM l 0) (ppavLatticeS l 0),
    ppavBlock2_mul_D2 _ (z 1) (ppavLatticeM l 1) (ppavLatticeS l 1),
    ppavBlock2_mul_D2 _ (z 2) (ppavLatticeM l 2) (ppavLatticeS l 2),
    ppavBlock1_mul_D1 _ (1 / 2) (z 0) (ppavLatticeM l 0) (ppavLatticeS l 0),
    ppavBlock2_mul_D2 _ (z 1) (ppavLatticeM l 1) (ppavLatticeS l 1),
    ppavBlock2_mul_D2 _ (z 2) (ppavLatticeM l 2) (ppavLatticeS l 2)]

/-- Smooth `6 × 6` positive Hermitian Gram matrix `H_6(z) = G_0(z) D_{10}(z) G_0(z)ᴴ`. -/
def ppavH6 (z : AbelianCover 3) : Matrix (Fin 6) (Fin 6) ℂ :=
  ppavG0 z * ppavD10 z * (ppavG0 z)ᴴ

theorem ppavH6_injective (z : AbelianCover 3) :
    Function.Injective (Matrix.toLin' (ppavH6 z)) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  apply (injective_iff_map_eq_zero (Matrix.toLin' (ppavG0 z)ᴴ)).mp (ppavG0_conjTranspose_injective z)
  let w : Fin 10 → ℂ := (ppavG0 z)ᴴ *ᵥ c
  have hdot : ∑ j : Fin 10, (ppavD10DiagReal z j : ℂ) * (star (w j) * w j) = 0 := by
    have h0 : dotProduct (star c) (ppavH6 z *ᵥ c) = 0 := by
      change dotProduct (star c) (Matrix.toLin' (ppavH6 z) c) = 0
      rw [hc, dotProduct_zero]
    rw [← h0]
    unfold ppavH6
    simp only [w, dotProduct, Matrix.mulVec, Matrix.mul_apply, ppavD10_apply,
      Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      enter [2, j]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_rhs =>
      enter [2, r₁]
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ =>
      Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r₂ _ => ?_
    ring
  have hre : ∑ j : Fin 10, ppavD10DiagReal z j * ‖w j‖ ^ 2 = 0 := by
    have h0 := congrArg Complex.re hdot
    simp only [Complex.re_sum, Complex.zero_re] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnorm : (star (w j) * w j).re = ‖w j‖ ^ 2 := by
      change ((starRingEnd ℂ) (w j) * w j).re = ‖w j‖ ^ 2
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hmul_re : ((ppavD10DiagReal z j : ℂ) * (star (w j) * w j)).re =
        ppavD10DiagReal z j * (star (w j) * w j).re := by
      simp
    rw [hmul_re, hnorm]
  change w = 0
  funext j
  have hterm0 : ppavD10DiagReal z j * ‖w j‖ ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum
        (fun k _ => mul_nonneg (ppavD10DiagReal_pos z k).le (sq_nonneg ‖w k‖))
        (Finset.mem_univ j)).trans hre.le)
      (mul_nonneg (ppavD10DiagReal_pos z j).le (sq_nonneg _))
  have hj0 : ‖w j‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hterm0).resolve_left (ppavD10DiagReal_pos z j).ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)

theorem ppavH6_det_ne_zero (z : AbelianCover 3) : (ppavH6 z).det ≠ 0 := by
  have hbij : Function.Bijective (Matrix.toLin' (ppavH6 z)) :=
    ⟨ppavH6_injective z, LinearMap.injective_iff_surjective.mp (ppavH6_injective z)⟩
  let e := LinearEquiv.ofBijective _ hbij
  have hmul : ppavH6 z * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    apply LinearMap.ext; intro v; exact e.apply_symm_apply v
  have hunit : IsUnit (ppavH6 z).det :=
    isUnit_iff_exists_inv.mpr
      ⟨(LinearMap.toMatrix' e.symm.toLinearMap).det,
        by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  exact hunit.ne_zero

/-- Smooth inverse `H_6(z)⁻¹ = (det H_6(z))⁻¹ • adj(H_6(z))`. -/
def ppavH6Inv (z : AbelianCover 3) : Matrix (Fin 6) (Fin 6) ℂ :=
  ((ppavH6 z).det)⁻¹ • (ppavH6 z).adjugate

theorem ppavH6_mul_inv (z : AbelianCover 3) : ppavH6 z * ppavH6Inv z = 1 := by
  unfold ppavH6Inv
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
    inv_mul_cancel₀ (ppavH6_det_ne_zero z), one_smul]

theorem ppavH6Inv_mul (z : AbelianCover 3) : ppavH6Inv z * ppavH6 z = 1 := by
  unfold ppavH6Inv
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
    inv_mul_cancel₀ (ppavH6_det_ne_zero z), one_smul]

theorem ppavH6_shift (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    ppavH6 (z + ppavZCoord l.val) = ppavJ6 l * ppavH6 z * (ppavJ6 l)ᴴ := by
  unfold ppavH6
  rw [← ppavJE10_mul_D10]
  have hinter := ppavG0_intertwine_JE10 l z
  calc ppavG0 (z + ppavZCoord l.val) *
          (ppavJE10 l z * ppavD10 z * (ppavJE10 l z)ᴴ) *
          (ppavG0 (z + ppavZCoord l.val))ᴴ
      = (ppavG0 (z + ppavZCoord l.val) * ppavJE10 l z) * ppavD10 z *
          (ppavG0 (z + ppavZCoord l.val) * ppavJE10 l z)ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (ppavJ6 l * ppavG0 z) * ppavD10 z * (ppavJ6 l * ppavG0 z)ᴴ := by
          rw [hinter]
    _ = ppavJ6 l * (ppavG0 z * ppavD10 z * (ppavG0 z)ᴴ) * (ppavJ6 l)ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]

theorem ppavH6Inv_shift_mul (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    ppavH6Inv (z + ppavZCoord l.val) * ppavJ6 l = ppavJ6 l * ppavH6Inv z := by
  have hcancel : ppavH6 (z + ppavZCoord l.val) *
      (ppavH6Inv (z + ppavZCoord l.val) * ppavJ6 l) =
      ppavH6 (z + ppavZCoord l.val) * (ppavJ6 l * ppavH6Inv z) := by
    rw [← Matrix.mul_assoc, ppavH6_mul_inv, Matrix.one_mul, ppavH6_shift]
    symm
    calc (ppavJ6 l * ppavH6 z * (ppavJ6 l)ᴴ) * (ppavJ6 l * ppavH6Inv z)
        = ppavJ6 l * ppavH6 z * ((ppavJ6 l)ᴴ * ppavJ6 l) * ppavH6Inv z := by
            simp only [Matrix.mul_assoc]
      _ = ppavJ6 l * (ppavH6 z * ppavH6Inv z) := by
            rw [ppavJ6_conjTranspose_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = ppavJ6 l := by rw [ppavH6_mul_inv, Matrix.mul_one]
  calc ppavH6Inv (z + ppavZCoord l.val) * ppavJ6 l
      = (ppavH6Inv (z + ppavZCoord l.val) * ppavH6 (z + ppavZCoord l.val)) *
          (ppavH6Inv (z + ppavZCoord l.val) * ppavJ6 l) := by
          rw [ppavH6Inv_mul, Matrix.one_mul]
    _ = ppavH6Inv (z + ppavZCoord l.val) *
          (ppavH6 (z + ppavZCoord l.val) *
            (ppavH6Inv (z + ppavZCoord l.val) * ppavJ6 l)) := by
          rw [Matrix.mul_assoc]
    _ = ppavH6Inv (z + ppavZCoord l.val) *
          (ppavH6 (z + ppavZCoord l.val) * (ppavJ6 l * ppavH6Inv z)) := by
          rw [hcancel]
    _ = (ppavH6Inv (z + ppavZCoord l.val) * ppavH6 (z + ppavZCoord l.val)) *
          (ppavJ6 l * ppavH6Inv z) := by
          rw [Matrix.mul_assoc]
    _ = ppavJ6 l * ppavH6Inv z := by
          rw [ppavH6Inv_mul, Matrix.one_mul]

/-- Smooth `10 × 6` Hermitian right inverse `R_0(z) = D_{10}(z) G_0(z)ᴴ H_6(z)⁻¹` of `ppavG0 z`. -/
def ppavRightInv0 (z : AbelianCover 3) : Matrix (Fin 10) (Fin 6) ℂ :=
  ppavD10 z * (ppavG0 z)ᴴ * ppavH6Inv z

/-- Smooth `10 × 6` Hermitian right inverse `R(y) = R_0(2 P y)` on `AbelianCover 3`. -/
def ppavRightInv (y : AbelianCover 3) : Matrix (Fin 10) (Fin 6) ℂ :=
  ppavRightInv0 (ppavZCoord y)

/-- Equivariant smooth `10 × 10` kernel projector `Π(y) = 1 - R(y) G_0(2 P y)`. -/
def ppavKerProj (y : AbelianCover 3) : Matrix (Fin 10) (Fin 10) ℂ :=
  1 - ppavRightInv y * ppavG0 (ppavZCoord y)

theorem ppavG0_mul_rightInv (y : AbelianCover 3) :
    ppavG0 (ppavZCoord y) * ppavRightInv y = 1 := by
  unfold ppavRightInv ppavRightInv0
  calc ppavG0 (ppavZCoord y) *
          (ppavD10 (ppavZCoord y) * (ppavG0 (ppavZCoord y))ᴴ * ppavH6Inv (ppavZCoord y))
      = ppavH6 (ppavZCoord y) * ppavH6Inv (ppavZCoord y) := by
          unfold ppavH6; simp only [Matrix.mul_assoc]
    _ = 1 := ppavH6_mul_inv (ppavZCoord y)

theorem ppavRightInv_intertwine (l : (ppavPeriodData 3).L₀) (y : AbelianCover 3) :
    ppavRightInv (y + l.val) * ppavJTilde6 l y = ppavJTilde10 l y * ppavRightInv y := by
  unfold ppavRightInv ppavJTilde6 ppavJTilde10
  rw [map_add ppavZCoord, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  let z := ppavZCoord y
  change ppavRightInv0 (z + ppavZCoord l.val) * ppavJ6 l = ppavJE10 l z * ppavRightInv0 z
  unfold ppavRightInv0
  calc ppavD10 (z + ppavZCoord l.val) * (ppavG0 (z + ppavZCoord l.val))ᴴ *
          ppavH6Inv (z + ppavZCoord l.val) * ppavJ6 l
      = (ppavJE10 l z * ppavD10 z * (ppavJE10 l z)ᴴ) *
          (ppavG0 (z + ppavZCoord l.val))ᴴ *
          (ppavH6Inv (z + ppavZCoord l.val) * ppavJ6 l) := by
          rw [← ppavJE10_mul_D10]
          simp only [Matrix.mul_assoc]
    _ = ppavJE10 l z * ppavD10 z *
          (ppavG0 (z + ppavZCoord l.val) * ppavJE10 l z)ᴴ *
          (ppavJ6 l * ppavH6Inv z) := by
          rw [ppavH6Inv_shift_mul, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = ppavJE10 l z * ppavD10 z * (ppavJ6 l * ppavG0 z)ᴴ * (ppavJ6 l * ppavH6Inv z) := by
          rw [ppavG0_intertwine_JE10]
    _ = ppavJE10 l z * ppavD10 z * (ppavG0 z)ᴴ * ((ppavJ6 l)ᴴ * ppavJ6 l) * ppavH6Inv z := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = ppavJE10 l z * (ppavD10 z * (ppavG0 z)ᴴ * ppavH6Inv z) := by
          rw [ppavJ6_conjTranspose_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

theorem ppavG0_mul_kerProj (y : AbelianCover 3) :
    ppavG0 (ppavZCoord y) * ppavKerProj y = 0 := by
  unfold ppavKerProj
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ppavG0_mul_rightInv,
    Matrix.one_mul, sub_self]

theorem ppavKerProj_mul_rightInv (y : AbelianCover 3) :
    ppavKerProj y * ppavRightInv y = 0 := by
  unfold ppavKerProj
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ppavG0_mul_rightInv,
    Matrix.mul_one, sub_self]

theorem ppavKerProj_mul_of_ker {m : ℕ} {y : AbelianCover 3}
    {M : Matrix (Fin 10) (Fin m) ℂ} (hM : ppavG0 (ppavZCoord y) * M = 0) :
    ppavKerProj y * M = M := by
  unfold ppavKerProj
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hM, Matrix.mul_zero, sub_zero]

theorem ppavKerProj_intertwine (l : (ppavPeriodData 3).L₀) (y : AbelianCover 3) :
    ppavKerProj (y + l.val) * ppavJTilde10 l y = ppavJTilde10 l y * ppavKerProj y := by
  unfold ppavKerProj
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, ppavG0_intertwine, ← Matrix.mul_assoc, ppavRightInv_intertwine,
    Matrix.mul_assoc]

private theorem contDiff_real_matrix_det {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun y => M y i j)) :
    ContDiff ℝ ∞ (fun y => (M y).det) := by
  have hrewrite : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i : Fin n, M y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hrewrite]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  have hprod : ∀ (s : Finset (Fin n)),
      ContDiff ℝ ∞ (fun y => ∏ i ∈ s, M y (σ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E => (1 : ℂ)))
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

private theorem contDiff_real_matrix_adjugate {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun y => M y i j)) (i j : Fin n) :
    ContDiff ℝ ∞ (fun y => (M y).adjugate i j) := by
  have hrewrite : (fun y => (M y).adjugate i j) =
      fun y => ((M y).updateRow j (Pi.single i (1 : ℂ))).det := by
    funext y; exact Matrix.adjugate_apply (M y) i j
  rw [hrewrite]
  refine contDiff_real_matrix_det fun k l => ?_
  by_cases hk : k = j
  · subst hk; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hk]; exact hM k l

theorem contDiff_ppavRightInv_entry (i : Fin 10) (r : Fin 6) :
    ContDiff ℝ ∞ (fun y : AbelianCover 3 => ppavRightInv y i r) := by
  have hG0 : ∀ a b, ContDiff ℝ ∞ (fun z : AbelianCover 3 => ppavG0 z a b) :=
    fun a b => (contDiff_ppavG0_entry a b).restrict_scalars ℝ
  have hG0H : ∀ b a, ContDiff ℝ ∞ (fun z : AbelianCover 3 => (ppavG0 z)ᴴ b a) :=
    fun b a => Complex.conjCLE.contDiff.comp (hG0 a b)
  have hH6 : ∀ a b, ContDiff ℝ ∞ (fun z : AbelianCover 3 => ppavH6 z a b) := by
    intro a b
    unfold ppavH6
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ =>
      (ContDiff.sum fun m _ => (hG0 a m).mul (contDiff_ppavD10_entry m k)).mul (hG0H k b)
  have hH6Inv : ∀ a b, ContDiff ℝ ∞ (fun z : AbelianCover 3 => ppavH6Inv z a b) := by
    intro a b
    have hdet : ContDiff ℝ ∞ (fun z : AbelianCover 3 => ((ppavH6 z).det)⁻¹) :=
      contDiff_iff_contDiffAt.mpr fun z =>
        (contDiff_real_matrix_det hH6).contDiffAt.inv (ppavH6_det_ne_zero z)
    unfold ppavH6Inv
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact hdet.mul (contDiff_real_matrix_adjugate hH6 a b)
  have hR0 : ContDiff ℝ ∞ (fun z : AbelianCover 3 => ppavRightInv0 z i r) := by
    unfold ppavRightInv0
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ =>
      (ContDiff.sum fun m _ => (contDiff_ppavD10_entry i m).mul (hG0H m k)).mul (hH6Inv k r)
  exact hR0.comp (ppavZCoord.contDiff.restrict_scalars ℝ)

theorem contDiff_ppavKerProj_entry (i j : Fin 10) :
    ContDiff ℝ ∞ (fun y : AbelianCover 3 => ppavKerProj y i j) := by
  unfold ppavKerProj
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  refine contDiff_const.sub (ContDiff.sum fun r _ => ?_)
  exact (contDiff_ppavRightInv_entry i r).mul
    (((contDiff_ppavG0_entry r j).comp contDiff_ppavZCoord).restrict_scalars ℝ)

/-- Equivariant `C^∞` direct sum splitting `ch(ℰ̃_{10}) = ch(E₀) + ch(ℱ̃_6)` on
`ComplexTorus (ppavPeriodData g).L₀` (`g ≥ 3`). -/
theorem ppavWitnessBundle_add_chern6_eq_chern10 {g : ℕ} (hg : 3 ≤ g) :
    let L₀ := (ppavPeriodData g).L₀
    letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
    letI : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
    letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
    letI : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
    letI : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
    letI : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) (ppavWitnessBundle g hg) 𝓘(ℂ, AbelianCover g) :=
      ppavWitnessBundle_isHolomorphic g hg
    letI : VectorBundle ℝ (Fin 4 → ℂ) (ppavWitnessBundle g hg) :=
      nativeVectorBundleRealification (F := Fin 4 → ℂ) (V := ppavWitnessBundle g hg)
    letI : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) (ppavWitnessBundle g hg) 𝓘(ℝ, AbelianCover g) :=
      nativeSmoothBundleRealification (E := AbelianCover g) (F := Fin 4 → ℂ)
        (V := ppavWitnessBundle g hg)
    bundleTotalChernCharacter
        (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Fin 10)
        (V := (ppavCocycle10 hg).Fiber) =
      bundleTotalChernCharacter
          (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Fin 4)
          (V := ppavWitnessBundle g hg) +
        bundleTotalChernCharacter
          (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Fin 6)
          (V := (ppavCocycle6 hg).Fiber) := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  let _ : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
  let _ : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
  let _ : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
  let _ : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) (ppavWitnessBundle g hg) 𝓘(ℂ, AbelianCover g) :=
    ppavWitnessBundle_isHolomorphic g hg
  let _ : VectorBundle ℝ (Fin 4 → ℂ) (ppavWitnessBundle g hg) :=
    nativeVectorBundleRealification (F := Fin 4 → ℂ) (V := ppavWitnessBundle g hg)
  let _ : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) (ppavWitnessBundle g hg) 𝓘(ℝ, AbelianCover g) :=
    nativeSmoothBundleRealification (E := AbelianCover g) (F := Fin 4 → ℂ)
      (V := ppavWitnessBundle g hg)
  let C10 := ppavCocycle10 hg
  let C6 := ppavCocycle6 hg
  let i₁ : ∀ x : ComplexTorus L₀, ppavWitnessBundle g hg x →ₗ[ℂ] C10.Fiber x := fun x =>
    let eV := trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) x
    let eU := trivializationAt (Fin 10 → ℂ) C10.Fiber x
    let yx := ppavChartCenter hg x
    ((eU.symmL ℂ x).toLinearMap.comp (Matrix.toLin' (ppavLocalFrame yx yx))).comp
      (eV.continuousLinearMapAt ℂ x).toLinearMap
  let p₁ : ∀ x : ComplexTorus L₀, C10.Fiber x →ₗ[ℂ] ppavWitnessBundle g hg x := fun x =>
    let eV := trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) x
    let eU := trivializationAt (Fin 10 → ℂ) C10.Fiber x
    let yx := ppavChartCenter hg x
    ((eV.symmL ℂ x).toLinearMap.comp
      (Matrix.toLin' (ppavBotProj yx * ppavKerProj yx))).comp
      (eU.continuousLinearMapAt ℂ x).toLinearMap
  let i₂ := cocycleBundleMap C6 C10 (fun w => ppavRightInv (ppavCoverProj g hg w))
  let p₂ := cocycleBundleMap C10 C6 (fun w => ppavG0 (ppavZCoord (ppavCoverProj g hg w)))
  have hi₂_smooth := contMDiff_cocycleBundleMap C6 C10
    (fun w => ppavRightInv (ppavCoverProj g hg w))
    (fun a b => (contDiff_ppavRightInv_entry a b).comp
      ((ppavCoverProj g hg).contDiff.restrict_scalars ℝ))
    (fun l w => by
      dsimp only [C6, C10, ppavCocycle6, ppavCocycle10]
      rw [(ppavCoverProj g hg).map_add]
      exact ppavRightInv_intertwine (ppavProjL0 hg l) (ppavCoverProj g hg w))
  have hp₂_smooth := contMDiff_cocycleBundleMap C10 C6
    (fun w => ppavG0 (ppavZCoord (ppavCoverProj g hg w)))
    (fun a b => (((contDiff_ppavG0_entry a b).comp contDiff_ppavZCoord).comp
      (ppavCoverProj g hg).contDiff).restrict_scalars ℝ)
    (fun l w => by
      dsimp only [C6, C10, ppavCocycle6, ppavCocycle10]
      rw [(ppavCoverProj g hg).map_add]
      exact ppavG0_intertwine (ppavProjL0 hg l) (ppavCoverProj g hg w))
  have hi₁_coord : ∀ x₀ : ComplexTorus L₀,
      ∃ (e : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) (ppavWitnessBundle g hg)))
        (_ : MemTrivializationAtlas e)
        (f : Trivialization (Fin 10 → ℂ) (π (Fin 10 → ℂ) C10.Fiber))
        (_ : MemTrivializationAtlas f)
        (A : ComplexTorus L₀ → Matrix (Fin 10) (Fin 4) ℂ),
        x₀ ∈ e.baseSet ∩ f.baseSet ∧
        (∀ a b, ContMDiffAt 𝓘(ℝ, AbelianCover g) 𝓘(ℝ, ℂ) ∞ (fun y => A y a b) x₀) ∧
        (∀ y ∈ e.baseSet ∩ f.baseSet, ∀ u : Fin 4 → ℂ,
          f.continuousLinearMapAt ℂ y (i₁ y (e.symmL ℂ y u)) = (A y).mulVec u) := by
    intro x₀
    let e₀ := trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) x₀
    let f₀ := trivializationAt (Fin 10 → ℂ) C10.Fiber x₀
    let y₀ := ppavChartCenter hg x₀
    refine ⟨e₀, inferInstance, f₀, inferInstance,
      fun y => ppavLocalFrame y₀ (ppavChartLift hg x₀ y),
      ⟨self_mem_ppavBaseSet hg x₀, AppellHumbert.in_chart L₀ x₀⟩,
      fun a b => ?_, fun y hy u => ?_⟩
    · have h0_mem : x₀ ∈ ppavBaseSet hg x₀ := self_mem_ppavBaseSet hg x₀
      have hch_smooth : ContMDiffAt 𝓘(ℝ, AbelianCover g) 𝓘(ℝ, AbelianCover g) ∞
          (AppellHumbert.chart L₀ x₀) x₀ :=
        (contMDiffOn_chart (I := 𝓘(ℝ, AbelianCover g)) (n := ∞) (x := x₀)).contMDiffAt
          ((AppellHumbert.chart L₀ x₀).open_source.mem_nhds h0_mem.1)
      have hlf : ContDiffAt ℝ ∞
          (fun w : AbelianCover g => ppavLocalFrame y₀ (ppavCoverProj g hg w) a b)
          (AppellHumbert.chart L₀ x₀ x₀) :=
        ((contDiffAt_ppavLocalFrame_entry h0_mem.2 a b).comp
          (AppellHumbert.chart L₀ x₀ x₀) (ppavCoverProj g hg).contDiff.contDiffAt).restrict_scalars ℝ
      exact hlf.contMDiffAt.comp x₀ hch_smooth
    · let e_y := trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) y
      let f_y := trivializationAt (Fin 10 → ℂ) C10.Fiber y
      let y_y := ppavChartCenter hg y
      let y_lift := ppavChartLift hg x₀ y
      have hyV : y ∈ e₀.baseSet ∩ e_y.baseSet := ⟨hy.1, self_mem_ppavBaseSet hg y⟩
      have hyU : y ∈ f_y.baseSet ∩ f₀.baseSet := ⟨AppellHumbert.in_chart L₀ y, hy.2⟩
      have h1 : e_y.continuousLinearMapAt ℂ y (e₀.symmL ℂ y u) =
          (ppavTransitionMat y₀ y_y (ppavDisp3 hg x₀ y y) y_lift).mulVec u := by
        rw [e₀.symmL_apply hyV.1, e_y.continuousLinearMapAt_apply_of_mem ℂ hyV.2,
          ← e₀.coordChangeL_apply (R := ℂ) e_y hyV u,
          VectorBundleCore.trivializationAt_coordChange_eq (ppavBundleCore g hg) hyV]
        exact ppavMatrixToCLM4_apply _ u
      dsimp only [i₁, LinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.coe_coe]
      change f₀.continuousLinearMapAt ℂ y
        (f_y.symmL ℂ y (Matrix.toLin' (ppavLocalFrame y_y y_y)
          (e_y.continuousLinearMapAt ℂ y (e₀.symmL ℂ y u)))) = _
      rw [h1]
      let v_mid := Matrix.toLin' (ppavLocalFrame y_y y_y)
        ((ppavTransitionMat y₀ y_y (ppavDisp3 hg x₀ y y) y_lift).mulVec u)
      have h2 : f₀.continuousLinearMapAt ℂ y (f_y.symmL ℂ y v_mid) =
          (C10.J (AppellHumbert.displacement L₀ y x₀ y) (AppellHumbert.chart L₀ y y)).mulVec v_mid := by
        rw [f_y.symmL_apply hyU.1, f₀.continuousLinearMapAt_apply_of_mem ℂ hyU.2,
          ← f_y.coordChangeL_apply (R := ℂ) f₀ hyU v_mid,
          VectorBundleCore.trivializationAt_coordChange_eq C10.bundleCore hyU]
        exact matrixToCLM_apply _ v_mid
      change f₀.continuousLinearMapAt ℂ y (f_y.symmL ℂ y v_mid) = _
      rw [h2]
      dsimp only [v_mid, Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      have hsrc : y ∈ (AppellHumbert.chart L₀ x₀).source ∩ (AppellHumbert.chart L₀ y).source :=
        ⟨hy.2, AppellHumbert.in_chart L₀ y⟩
      have hlift_add : y_y = y_lift + (ppavDisp3 hg x₀ y y).val := by
        dsimp only [y_y, y_lift, ppavChartCenter, ppavChartLift, ppavDisp3]
        rw [← (ppavCoverProj g hg).map_add,
          ← AppellHumbert.chart_eq_add_displacement L₀ x₀ y y hsrc]
      have hdet0 : (ppavAugMatrix y₀ y_lift).det ≠ 0 := hy.1.2
      have hkerM : ppavG0 (ppavZCoord y_y) *
          (ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift * ppavLocalFrame y₀ y_lift) = 0 := by
        rw [hlift_add, ← Matrix.mul_assoc, ppavG0_intertwine, Matrix.mul_assoc,
          ppavG0_mul_localFrame hdet0, Matrix.mul_zero]
      have hdisp_inv : ppavProjL0 hg (AppellHumbert.displacement L₀ y x₀ y) +
          ppavDisp3 hg x₀ y y = 0 := by
        apply Subtype.ext
        change ppavCoverProj g hg (AppellHumbert.displacement L₀ y x₀ y).val +
            ppavCoverProj g hg (AppellHumbert.displacement L₀ x₀ y y).val = 0
        rw [← (ppavCoverProj g hg).map_add, ← Submodule.coe_add,
          AppellHumbert.displacement_comp L₀ x₀ y x₀ y ⟨hsrc, hy.2⟩,
          AppellHumbert.displacement_self L₀ x₀ y hy.2,
          Submodule.coe_zero, (ppavCoverProj g hg).map_zero]
      unfold ppavTransitionMat
      dsimp only [C10, ppavCocycle10]
      change (ppavJTilde10 (ppavProjL0 hg (AppellHumbert.displacement L₀ y x₀ y)) y_y *
          ppavLocalFrame y_y y_y) *
          (ppavBotProj y_y * ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift *
            ppavLocalFrame y₀ y_lift) =
        ppavLocalFrame y₀ y_lift
      rw [Matrix.mul_assoc]
      have hassoc : ppavBotProj y_y * ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift *
          ppavLocalFrame y₀ y_lift =
          ppavBotProj y_y *
            (ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift * ppavLocalFrame y₀ y_lift) := by
        rw [Matrix.mul_assoc]
      rw [hassoc, ppavLocalFrame_mul_botProj_mul (ppavAugMatrix_self_det_ne_zero y_y) hkerM,
        ← Matrix.mul_assoc, hlift_add, ppavJTilde10_add, add_comm, hdisp_inv,
        ppavJTilde10_zero, Matrix.one_mul]
  have hp₁_coord : ∀ x₀ : ComplexTorus L₀,
      ∃ (f : Trivialization (Fin 10 → ℂ) (π (Fin 10 → ℂ) C10.Fiber))
        (_ : MemTrivializationAtlas f)
        (e : Trivialization (Fin 4 → ℂ) (π (Fin 4 → ℂ) (ppavWitnessBundle g hg)))
        (_ : MemTrivializationAtlas e)
        (A : ComplexTorus L₀ → Matrix (Fin 4) (Fin 10) ℂ),
        x₀ ∈ f.baseSet ∩ e.baseSet ∧
        (∀ a b, ContMDiffAt 𝓘(ℝ, AbelianCover g) 𝓘(ℝ, ℂ) ∞ (fun y => A y a b) x₀) ∧
        (∀ y ∈ f.baseSet ∩ e.baseSet, ∀ v : Fin 10 → ℂ,
          e.continuousLinearMapAt ℂ y (p₁ y (f.symmL ℂ y v)) = (A y).mulVec v) := by
    intro x₀
    let e₀ := trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) x₀
    let f₀ := trivializationAt (Fin 10 → ℂ) C10.Fiber x₀
    let y₀ := ppavChartCenter hg x₀
    refine ⟨f₀, inferInstance, e₀, inferInstance,
      fun y => ppavBotProj y₀ * ppavKerProj (ppavChartLift hg x₀ y),
      ⟨AppellHumbert.in_chart L₀ x₀, self_mem_ppavBaseSet hg x₀⟩,
      fun a b => ?_, fun y hy v => ?_⟩
    · have hch_smooth : ContMDiffAt 𝓘(ℝ, AbelianCover g) 𝓘(ℝ, AbelianCover g) ∞
          (AppellHumbert.chart L₀ x₀) x₀ :=
        (contMDiffOn_chart (I := 𝓘(ℝ, AbelianCover g)) (n := ∞) (x := x₀)).contMDiffAt
          ((AppellHumbert.chart L₀ x₀).open_source.mem_nhds (AppellHumbert.in_chart L₀ x₀))
      simp only [Matrix.mul_apply]
      refine ContMDiffAt.sum fun k _ => contMDiffAt_const.mul ?_
      exact (((contDiff_ppavKerProj_entry k b).comp
        ((ppavCoverProj g hg).contDiff.restrict_scalars ℝ)).contMDiff.contMDiffAt).comp
        x₀ hch_smooth
    · let e_y := trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) y
      let f_y := trivializationAt (Fin 10 → ℂ) C10.Fiber y
      let y_y := ppavChartCenter hg y
      let y_lift := ppavChartLift hg x₀ y
      have hyU : y ∈ f₀.baseSet ∩ f_y.baseSet := ⟨hy.1, AppellHumbert.in_chart L₀ y⟩
      have hyV : y ∈ e_y.baseSet ∩ e₀.baseSet := ⟨self_mem_ppavBaseSet hg y, hy.2⟩
      have h1 : f_y.continuousLinearMapAt ℂ y (f₀.symmL ℂ y v) =
          (C10.J (AppellHumbert.displacement L₀ x₀ y y) (AppellHumbert.chart L₀ x₀ y)).mulVec v := by
        rw [f₀.symmL_apply hyU.1, f_y.continuousLinearMapAt_apply_of_mem ℂ hyU.2,
          ← f₀.coordChangeL_apply (R := ℂ) f_y hyU v,
          VectorBundleCore.trivializationAt_coordChange_eq C10.bundleCore hyU]
        exact matrixToCLM_apply _ v
      dsimp only [p₁, LinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.coe_coe]
      change e₀.continuousLinearMapAt ℂ y
        (e_y.symmL ℂ y (Matrix.toLin' (ppavBotProj y_y * ppavKerProj y_y)
          (f_y.continuousLinearMapAt ℂ y (f₀.symmL ℂ y v)))) = _
      rw [h1]
      let v_mid := Matrix.toLin' (ppavBotProj y_y * ppavKerProj y_y)
        ((C10.J (AppellHumbert.displacement L₀ x₀ y y) (AppellHumbert.chart L₀ x₀ y)).mulVec v)
      have h2 : e₀.continuousLinearMapAt ℂ y (e_y.symmL ℂ y v_mid) =
          (ppavTransitionMat y_y y₀ (ppavDisp3 hg y x₀ y) y_y).mulVec v_mid := by
        rw [e_y.symmL_apply hyV.1, e₀.continuousLinearMapAt_apply_of_mem ℂ hyV.2,
          ← e_y.coordChangeL_apply (R := ℂ) e₀ hyV v_mid,
          VectorBundleCore.trivializationAt_coordChange_eq (ppavBundleCore g hg) hyV]
        exact ppavMatrixToCLM4_apply _ v_mid
      change e₀.continuousLinearMapAt ℂ y (e_y.symmL ℂ y v_mid) = _
      rw [h2]
      dsimp only [v_mid, Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      have hsrc : y ∈ (AppellHumbert.chart L₀ x₀).source ∩ (AppellHumbert.chart L₀ y).source :=
        ⟨hy.1, AppellHumbert.in_chart L₀ y⟩
      have hlift_add : y_y = y_lift + (ppavDisp3 hg x₀ y y).val := by
        dsimp only [y_y, y_lift, ppavChartCenter, ppavChartLift, ppavDisp3]
        rw [← (ppavCoverProj g hg).map_add,
          ← AppellHumbert.chart_eq_add_displacement L₀ x₀ y y hsrc]
      have hkerM : ppavG0 (ppavZCoord y_y) *
          (ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift * ppavKerProj y_lift) = 0 := by
        rw [hlift_add, ← Matrix.mul_assoc, ppavG0_intertwine, Matrix.mul_assoc,
          ppavG0_mul_kerProj, Matrix.mul_zero]
      have hdisp_inv : ppavDisp3 hg x₀ y y + ppavDisp3 hg y x₀ y = 0 := by
        apply Subtype.ext
        change ppavCoverProj g hg (AppellHumbert.displacement L₀ x₀ y y).val +
            ppavCoverProj g hg (AppellHumbert.displacement L₀ y x₀ y).val = 0
        rw [add_comm, ← (ppavCoverProj g hg).map_add, ← Submodule.coe_add,
          AppellHumbert.displacement_comp L₀ x₀ y x₀ y ⟨hsrc, hy.1⟩,
          AppellHumbert.displacement_self L₀ x₀ y hy.1,
          Submodule.coe_zero, (ppavCoverProj g hg).map_zero]
      unfold ppavTransitionMat
      dsimp only [C10, ppavCocycle10]
      change ((ppavBotProj y₀ * ppavJTilde10 (ppavDisp3 hg y x₀ y) y_y *
          ppavLocalFrame y_y y_y) *
          (ppavBotProj y_y * ppavKerProj y_y)) *
            ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift =
        ppavBotProj y₀ * ppavKerProj y_lift
      rw [Matrix.mul_assoc (ppavBotProj y₀ * ppavJTilde10 (ppavDisp3 hg y x₀ y) y_y *
        ppavLocalFrame y_y y_y)]
      have hinter_ker : (ppavBotProj y_y * ppavKerProj y_y) *
          ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift =
          ppavBotProj y_y *
            (ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift * ppavKerProj y_lift) := by
        calc (ppavBotProj y_y * ppavKerProj y_y) *
              ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift
            = ppavBotProj y_y *
                (ppavKerProj y_y * ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift) := by
                rw [Matrix.mul_assoc]
          _ = ppavBotProj y_y *
                (ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift * ppavKerProj y_lift) := by
                rw [hlift_add, ppavKerProj_intertwine]
      rw [hinter_ker]
      calc (ppavBotProj y₀ * ppavJTilde10 (ppavDisp3 hg y x₀ y) y_y *
              ppavLocalFrame y_y y_y) *
            (ppavBotProj y_y *
              (ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift * ppavKerProj y_lift))
          = ppavBotProj y₀ * ppavJTilde10 (ppavDisp3 hg y x₀ y) y_y *
              (ppavLocalFrame y_y y_y *
                (ppavBotProj y_y *
                  (ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift * ppavKerProj y_lift))) := by
              simp only [Matrix.mul_assoc]
        _ = ppavBotProj y₀ *
              (ppavJTilde10 (ppavDisp3 hg y x₀ y) y_y *
                ppavJTilde10 (ppavDisp3 hg x₀ y y) y_lift) *
              ppavKerProj y_lift := by
              rw [ppavLocalFrame_mul_botProj_mul (ppavAugMatrix_self_det_ne_zero y_y) hkerM]
              simp only [Matrix.mul_assoc]
        _ = ppavBotProj y₀ * ppavKerProj y_lift := by
              rw [hlift_add, ppavJTilde10_add, hdisp_inv, ppavJTilde10_zero, Matrix.mul_one]
  refine bundleTotalChernCharacter_eq_add_of_split i₁ i₂ p₁ p₂
    (contMDiff_complexBundleMapTotal_of_coord _ hi₁_coord)
    hi₂_smooth
    (contMDiff_complexBundleMapTotal_of_coord _ hp₁_coord)
    hp₂_smooth
    (fun x v => ?_) (fun x w => ?_) (fun x v => ?_) (fun x w => ?_) (fun x u => ?_)
  · let eV := trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) x
    let eU := trivializationAt (Fin 10 → ℂ) C10.Fiber x
    let yx := ppavChartCenter hg x
    have hdet : (ppavAugMatrix yx yx).det ≠ 0 := ppavAugMatrix_self_det_ne_zero yx
    dsimp only [i₁, p₁, LinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_coe, Matrix.toLin'_apply]
    rw [eU.continuousLinearMapAt_symmL (AppellHumbert.in_chart L₀ x),
      Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ppavKerProj_mul_of_ker (ppavG0_mul_localFrame hdet),
      ppavBotProj_mul_localFrame hdet, Matrix.one_mulVec,
      eV.symmL_continuousLinearMapAt (self_mem_ppavBaseSet hg x)]
  · let eV := trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) x
    let eU := trivializationAt (Fin 10 → ℂ) C10.Fiber x
    let eW := trivializationAt (Fin 6 → ℂ) C6.Fiber x
    let yx := ppavChartCenter hg x
    dsimp only [i₂, p₁, cocycleBundleMap, LinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, Matrix.toLin'_apply]
    rw [eU.continuousLinearMapAt_symmL (AppellHumbert.in_chart L₀ x),
      Matrix.mulVec_mulVec]
    change eV.symmL ℂ x (((ppavBotProj yx * ppavKerProj yx) * ppavRightInv yx).mulVec
      (eW.continuousLinearMapAt ℂ x w)) = 0
    rw [Matrix.mul_assoc, ppavKerProj_mul_rightInv, Matrix.mul_zero,
      Matrix.zero_mulVec, map_zero]
  · let eV := trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) x
    let eU := trivializationAt (Fin 10 → ℂ) C10.Fiber x
    let eW := trivializationAt (Fin 6 → ℂ) C6.Fiber x
    let yx := ppavChartCenter hg x
    have hdet : (ppavAugMatrix yx yx).det ≠ 0 := ppavAugMatrix_self_det_ne_zero yx
    dsimp only [i₁, p₂, cocycleBundleMap, LinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, Matrix.toLin'_apply]
    rw [eU.continuousLinearMapAt_symmL (AppellHumbert.in_chart L₀ x),
      Matrix.mulVec_mulVec]
    change eW.symmL ℂ x ((ppavG0 (ppavZCoord yx) * ppavLocalFrame yx yx).mulVec
      (eV.continuousLinearMapAt ℂ x v)) = 0
    rw [ppavG0_mul_localFrame hdet, Matrix.zero_mulVec, map_zero]
  · let eU := trivializationAt (Fin 10 → ℂ) C10.Fiber x
    let eW := trivializationAt (Fin 6 → ℂ) C6.Fiber x
    let yx := ppavChartCenter hg x
    dsimp only [i₂, p₂, cocycleBundleMap, LinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, Matrix.toLin'_apply]
    rw [eU.continuousLinearMapAt_symmL (AppellHumbert.in_chart L₀ x),
      Matrix.mulVec_mulVec]
    change eW.symmL ℂ x ((ppavG0 (ppavZCoord yx) * ppavRightInv yx).mulVec
      (eW.continuousLinearMapAt ℂ x w)) = w
    rw [ppavG0_mul_rightInv, Matrix.one_mulVec,
      eW.symmL_continuousLinearMapAt (AppellHumbert.in_chart L₀ x)]
  · let eV := trivializationAt (Fin 4 → ℂ) (ppavWitnessBundle g hg) x
    let eU := trivializationAt (Fin 10 → ℂ) C10.Fiber x
    let eW := trivializationAt (Fin 6 → ℂ) C6.Fiber x
    let yx := ppavChartCenter hg x
    have hdet : (ppavAugMatrix yx yx).det ≠ 0 := ppavAugMatrix_self_det_ne_zero yx
    dsimp only [i₁, p₁, i₂, p₂, cocycleBundleMap, LinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, Matrix.toLin'_apply]
    rw [eV.continuousLinearMapAt_symmL (self_mem_ppavBaseSet hg x),
      eW.continuousLinearMapAt_symmL (AppellHumbert.in_chart L₀ x),
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_add, ← Matrix.add_mulVec]
    change eU.symmL ℂ x
      ((ppavLocalFrame yx yx * (ppavBotProj yx * ppavKerProj yx) +
          ppavRightInv yx * ppavG0 (ppavZCoord yx)).mulVec
        (eU.continuousLinearMapAt ℂ x u)) = u
    rw [ppavLocalFrame_mul_botProj_mul hdet (ppavG0_mul_kerProj yx)]
    have hsum1 : ppavKerProj yx + ppavRightInv yx * ppavG0 (ppavZCoord yx) = 1 :=
      sub_add_cancel 1 _
    rw [hsum1, Matrix.one_mulVec,
      eU.symmL_continuousLinearMapAt (AppellHumbert.in_chart L₀ x)]

/-! ### 4. Smooth `2 × 2` level-`2` diagonalization `ppavPhi2` and Appell–Humbert line decomposition -/

/-- Level-`2` theta pair `v_a(w) = H^{(2)}_a(0, w)` (`a ∈ Fin 2`). -/
def ppavV2 (a : Fin 2) (w : ℂ) : ℂ := thetaH2 a 0 w

/-- Positive smooth squared norm `N(w) = ‖v₀(w)‖² + ‖v₁(w)‖² > 0`. -/
def ppavN2 (w : ℂ) : ℝ := ‖ppavV2 0 w‖ ^ 2 + ‖ppavV2 1 w‖ ^ 2

theorem ppavN2_pos (w : ℂ) : 0 < ppavN2 w := by
  by_contra hle
  have hle' : ppavN2 w ≤ 0 := not_lt.mp hle
  have h0 : ‖ppavV2 0 w‖ ^ 2 = 0 :=
    le_antisymm (by unfold ppavN2 at hle'; linarith [sq_nonneg ‖ppavV2 1 w‖]) (sq_nonneg _)
  have h1 : ‖ppavV2 1 w‖ ^ 2 = 0 :=
    le_antisymm (by unfold ppavN2 at hle'; linarith [sq_nonneg ‖ppavV2 0 w‖]) (sq_nonneg _)
  exact thetaH2_not_both_zero 0 w
    ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h0), norm_eq_zero.mp (sq_eq_zero_iff.mp h1)⟩

theorem ppavN2_ne_zero (w : ℂ) : (ppavN2 w : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ppavN2_pos w).ne'

theorem ppavV2_mul_star_sum (w : ℂ) :
    ppavV2 0 w * star (ppavV2 0 w) + ppavV2 1 w * star (ppavV2 1 w) = (ppavN2 w : ℂ) := by
  change ppavV2 0 w * (starRingEnd ℂ) (ppavV2 0 w) +
      ppavV2 1 w * (starRingEnd ℂ) (ppavV2 1 w) = (ppavN2 w : ℂ)
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp [ppavN2]

/-- Smooth `2 × 2` frame `Φ₂(w) = [[-v₁(w), conj(v₀(w))/N(w)], [v₀(w), conj(v₁(w))/N(w)]]`. -/
def ppavPhi2 (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ -ppavV2 1 w, star (ppavV2 0 w) / (ppavN2 w : ℂ);
       ppavV2 0 w, star (ppavV2 1 w) / (ppavN2 w : ℂ) ]

/-- Smooth `2 × 2` inverse frame `Φ₂(w)⁻¹`. -/
def ppavPhi2Inv (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ -star (ppavV2 1 w) / (ppavN2 w : ℂ), star (ppavV2 0 w) / (ppavN2 w : ℂ);
       ppavV2 0 w,                         ppavV2 1 w ]

theorem ppavPhi2Inv_mul_phi2 (w : ℂ) : ppavPhi2Inv w * ppavPhi2 w = 1 := by
  have hsum := ppavV2_mul_star_sum w
  have hne := ppavN2_ne_zero w
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [ppavPhi2Inv, ppavPhi2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
  · calc (-star (ppavV2 1 w) / (ppavN2 w : ℂ)) * (-ppavV2 1 w) +
          (star (ppavV2 0 w) / (ppavN2 w : ℂ)) * ppavV2 0 w
        = (ppavV2 0 w * star (ppavV2 0 w) + ppavV2 1 w * star (ppavV2 1 w)) / (ppavN2 w : ℂ) := by
          ring
      _ = 1 := by rw [hsum, div_self hne]
  · ring
  · ring
  · calc ppavV2 0 w * (star (ppavV2 0 w) / (ppavN2 w : ℂ)) +
          ppavV2 1 w * (star (ppavV2 1 w) / (ppavN2 w : ℂ))
        = (ppavV2 0 w * star (ppavV2 0 w) + ppavV2 1 w * star (ppavV2 1 w)) / (ppavN2 w : ℂ) := by
          ring
      _ = 1 := by rw [hsum, div_self hne]

theorem ppavPhi2_mul_phi2Inv (w : ℂ) : ppavPhi2 w * ppavPhi2Inv w = 1 := by
  have hsum := ppavV2_mul_star_sum w
  have hne := ppavN2_ne_zero w
  have hv0 : ppavV2 0 w * star (ppavV2 0 w) =
      (ppavN2 w : ℂ) - ppavV2 1 w * star (ppavV2 1 w) := by linear_combination hsum
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [ppavPhi2Inv, ppavPhi2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
  · calc -ppavV2 1 w * (-star (ppavV2 1 w) / (ppavN2 w : ℂ)) +
          (star (ppavV2 0 w) / (ppavN2 w : ℂ)) * ppavV2 0 w
        = (ppavV2 0 w * star (ppavV2 0 w) + ppavV2 1 w * star (ppavV2 1 w)) / (ppavN2 w : ℂ) := by
          ring
      _ = 1 := by rw [hsum, div_self hne]
  · ring
  · ring
  · calc ppavV2 0 w * (star (ppavV2 0 w) / (ppavN2 w : ℂ)) +
          (star (ppavV2 1 w) / (ppavN2 w : ℂ)) * ppavV2 1 w
        = (ppavV2 0 w * star (ppavV2 0 w) + ppavV2 1 w * star (ppavV2 1 w)) / (ppavN2 w : ℂ) := by
          ring
      _ = 1 := by rw [hsum, div_self hne]

theorem ppavPhi2_det (w : ℂ) : (ppavPhi2 w).det = -1 := by
  have hsum := ppavV2_mul_star_sum w
  have hne := ppavN2_ne_zero w
  rw [Matrix.det_fin_two]
  simp only [ppavPhi2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc -ppavV2 1 w * (star (ppavV2 1 w) / (ppavN2 w : ℂ)) -
        (star (ppavV2 0 w) / (ppavN2 w : ℂ)) * ppavV2 0 w
      = -((ppavV2 0 w * star (ppavV2 0 w) + ppavV2 1 w * star (ppavV2 1 w)) / (ppavN2 w : ℂ)) := by
        ring
    _ = -1 := by rw [hsum, div_self hne]

theorem ppavPhi2Inv_det (w : ℂ) : (ppavPhi2Inv w).det = -1 := by
  have hmul := congrArg Matrix.det (ppavPhi2Inv_mul_phi2 w)
  rw [Matrix.det_mul, ppavPhi2_det, Matrix.det_one] at hmul
  linear_combination -hmul

theorem contDiff_ppavPhi2_entry (a b : Fin 2) :
    ContDiff ℝ ∞ (fun w : ℂ => ppavPhi2 w a b) := by
  have hv : ∀ c : Fin 2, ContDiff ℝ ∞ (fun w : ℂ => ppavV2 c w) :=
    fun c => (contDiff_thetaH2 c 0).restrict_scalars ℝ
  have hv_star : ∀ c : Fin 2, ContDiff ℝ ∞ (fun w : ℂ => star (ppavV2 c w)) :=
    fun c => Complex.conjCLE.contDiff.comp (hv c)
  have hN : ContDiff ℝ ∞ (fun w : ℂ => (ppavN2 w : ℂ)) := by
    have hfun : (fun w : ℂ => (ppavN2 w : ℂ)) =
        fun w => ppavV2 0 w * star (ppavV2 0 w) + ppavV2 1 w * star (ppavV2 1 w) := by
      funext w; exact (ppavV2_mul_star_sum w).symm
    rw [hfun]
    exact ((hv 0).mul (hv_star 0)).add ((hv 1).mul (hv_star 1))
  have hN_inv : ContDiff ℝ ∞ (fun w : ℂ => ((ppavN2 w : ℂ))⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun w => hN.contDiffAt.inv (ppavN2_ne_zero w)
  fin_cases a <;> fin_cases b <;>
    dsimp only [ppavPhi2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    simp only [div_eq_mul_inv]
  · exact (hv 1).neg
  · exact (hv_star 0).mul hN_inv
  · exact hv 0
  · exact (hv_star 1).mul hN_inv

theorem contDiff_ppavPhi2Inv_entry (a b : Fin 2) :
    ContDiff ℝ ∞ (fun w : ℂ => ppavPhi2Inv w a b) := by
  have hv : ∀ c : Fin 2, ContDiff ℝ ∞ (fun w : ℂ => ppavV2 c w) :=
    fun c => (contDiff_thetaH2 c 0).restrict_scalars ℝ
  have hv_star : ∀ c : Fin 2, ContDiff ℝ ∞ (fun w : ℂ => star (ppavV2 c w)) :=
    fun c => Complex.conjCLE.contDiff.comp (hv c)
  have hN : ContDiff ℝ ∞ (fun w : ℂ => (ppavN2 w : ℂ)) := by
    have hfun : (fun w : ℂ => (ppavN2 w : ℂ)) =
        fun w => ppavV2 0 w * star (ppavV2 0 w) + ppavV2 1 w * star (ppavV2 1 w) := by
      funext w; exact (ppavV2_mul_star_sum w).symm
    rw [hfun]
    exact ((hv 0).mul (hv_star 0)).add ((hv 1).mul (hv_star 1))
  have hN_inv : ContDiff ℝ ∞ (fun w : ℂ => ((ppavN2 w : ℂ))⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun w => hN.contDiffAt.inv (ppavN2_ne_zero w)
  fin_cases a <;> fin_cases b <;>
    dsimp only [ppavPhi2Inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    simp only [div_eq_mul_inv]
  · exact (hv_star 1).neg.mul hN_inv
  · exact (hv_star 0).mul hN_inv
  · exact hv 0
  · exact hv 1

/-- Top-left diagonal character `ψ(eb, w, m, s) = (-1)^(m + s) exp(-2π i eb - π s² + 2π i s w)`. -/
def ppavPsiScalar (eb : ℝ) (w : ℂ) (m s : ℤ) : ℂ :=
  (-1 : ℂ) ^ (m + s) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb : ℂ) -
      (Real.pi : ℂ) * (s : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * w)

/-- Bottom-right flat character `χ(eb) = exp(-2π i eb)`. -/
def ppavChiScalar (eb : ℝ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb : ℂ))

/-- Exact `C^∞` diagonalization of the rank-`2` theta block `ppavBlock2`. -/
theorem ppavPhi2Inv_intertwine_block2 (eb : ℝ) (w : ℂ) (m s : ℤ) :
    let w' := w + (m : ℂ) + (s : ℂ) * Complex.I
    ppavPhi2Inv w' * ppavBlock2 (eb : ℂ) w m s =
      !![ppavPsiScalar eb w m s, 0; 0, ppavChiScalar eb] * ppavPhi2Inv w := by
  intro w'
  let B₂ := ppavBlock2 (eb : ℂ) w m s
  let χ := ppavChiScalar eb
  let ψ := ppavPsiScalar eb w m s
  let D := ppavPhi2Inv w' * B₂ * ppavPhi2 w
  have hrow : ∀ b : Fin 2,
      ppavV2 0 w' * B₂ 0 b + ppavV2 1 w' * B₂ 1 b = χ * ppavV2 b w := by
    intro b
    have h := ppavEvalH2_intertwine 0 0 (eb : ℂ) w m s b
    rw [Fin.sum_univ_two] at h
    simpa [ppavEvalH2, ppavV2, B₂, χ, ppavChiScalar] using h
  have hD10 : D 1 0 = 0 := by
    simp only [D, ppavPhi2Inv, ppavPhi2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-ppavV2 1 w) * (hrow 0) + (ppavV2 0 w) * (hrow 1)
  have hD11 : D 1 1 = χ := by
    have hsum := ppavV2_mul_star_sum w
    have hne := ppavN2_ne_zero w
    simp only [D, ppavPhi2Inv, ppavPhi2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (ppavV2 0 w' * B₂ 0 0 + ppavV2 1 w' * B₂ 1 0) * (star (ppavV2 0 w) / (ppavN2 w : ℂ)) +
          (ppavV2 0 w' * B₂ 0 1 + ppavV2 1 w' * B₂ 1 1) * (star (ppavV2 1 w) / (ppavN2 w : ℂ))
        = (χ * ppavV2 0 w) * (star (ppavV2 0 w) / (ppavN2 w : ℂ)) +
            (χ * ppavV2 1 w) * (star (ppavV2 1 w) / (ppavN2 w : ℂ)) := by
          rw [hrow 0, hrow 1]
      _ = χ * ((ppavV2 0 w * star (ppavV2 0 w) + ppavV2 1 w * star (ppavV2 1 w)) /
            (ppavN2 w : ℂ)) := by ring
      _ = χ := by rw [hsum, div_self hne, mul_one]
  have hD01 : D 0 1 = 0 := by
    let U := ppavDiagSign m * ppavPermParity s
    let lam := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb : ℂ) -
      ((Real.pi : ℂ) / 2) * (s : ℂ) ^ 2 + (Real.pi : ℂ) * Complex.I * (s : ℂ) * w)
    have hB_eq : ∀ a b : Fin 2, B₂ a b = lam * U a b := fun _ _ => rfl
    have hU_real : ∀ a b : Fin 2, star (U a b) = U a b := by
      unfold U ppavDiagSign ppavPermParity
      by_cases hs : s % 2 = 0 <;>
        (intro a b; fin_cases a <;> fin_cases b <;>
          simp [hs, Matrix.mul_apply, Fin.sum_univ_two])
    have hUUH : U * Uᴴ = 1 := by
      dsimp only [U]
      calc (ppavDiagSign m * ppavPermParity s) * (ppavDiagSign m * ppavPermParity s)ᴴ
          = ppavDiagSign m * (ppavPermParity s * (ppavPermParity s)ᴴ) * (ppavDiagSign m)ᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [ppavPermParity_mul_conjTranspose, Matrix.mul_one, ppavDiagSign_mul_conjTranspose]
    have hU_orth : ∀ a c : Fin 2,
        U a 0 * U c 0 + U a 1 * U c 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) a c := by
      intro a c
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a c) hUUH
      simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hU_real] using h
    have hχ_unit : χ * star χ = 1 := unit_phase_mul_star eb
    have hrow_star : ∀ b : Fin 2,
        star lam * (star (ppavV2 0 w') * U 0 b + star (ppavV2 1 w') * U 1 b) =
          star χ * star (ppavV2 b w) := by
      intro b
      have hs := congrArg star (hrow b)
      simp only [hB_eq, star_add, star_mul', hU_real] at hs
      linear_combination hs
    have hcol : ∀ a : Fin 2,
        B₂ a 0 * star (ppavV2 0 w) + B₂ a 1 * star (ppavV2 1 w) =
          (lam * star lam * χ) * star (ppavV2 a w') := by
      intro a
      have hcomb :
          (lam * χ * U a 0) * (star χ * star (ppavV2 0 w)) +
            (lam * χ * U a 1) * (star χ * star (ppavV2 1 w)) =
          (lam * χ * U a 0) *
              (star lam * (star (ppavV2 0 w') * U 0 0 + star (ppavV2 1 w') * U 1 0)) +
            (lam * χ * U a 1) *
              (star lam * (star (ppavV2 0 w') * U 0 1 + star (ppavV2 1 w') * U 1 1)) := by
        rw [hrow_star 0, hrow_star 1]
      have hlhs : (lam * χ * U a 0) * (star χ * star (ppavV2 0 w)) +
            (lam * χ * U a 1) * (star χ * star (ppavV2 1 w)) =
          B₂ a 0 * star (ppavV2 0 w) + B₂ a 1 * star (ppavV2 1 w) := by
        simp only [hB_eq]
        linear_combination
          (lam * U a 0 * star (ppavV2 0 w) + lam * U a 1 * star (ppavV2 1 w)) * hχ_unit
      have hrhs : (lam * χ * U a 0) *
              (star lam * (star (ppavV2 0 w') * U 0 0 + star (ppavV2 1 w') * U 1 0)) +
            (lam * χ * U a 1) *
              (star lam * (star (ppavV2 0 w') * U 0 1 + star (ppavV2 1 w') * U 1 1)) =
          (lam * star lam * χ) *
            (star (ppavV2 0 w') * (U a 0 * U 0 0 + U a 1 * U 0 1) +
              star (ppavV2 1 w') * (U a 0 * U 1 0 + U a 1 * U 1 1)) := by ring
      rw [hlhs, hrhs, hU_orth a 0, hU_orth a 1] at hcomb
      fin_cases a <;> simpa [Matrix.one_apply] using hcomb
    simp only [D, ppavPhi2Inv, ppavPhi2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hrewrite :
        ((-star (ppavV2 1 w') / (ppavN2 w' : ℂ) * B₂ 0 0 +
            star (ppavV2 0 w') / (ppavN2 w' : ℂ) * B₂ 1 0) *
          (star (ppavV2 0 w) / (ppavN2 w : ℂ)) +
        (-star (ppavV2 1 w') / (ppavN2 w' : ℂ) * B₂ 0 1 +
            star (ppavV2 0 w') / (ppavN2 w' : ℂ) * B₂ 1 1) *
          (star (ppavV2 1 w) / (ppavN2 w : ℂ))) =
        (-star (ppavV2 1 w') / (ppavN2 w' : ℂ)) *
            ((B₂ 0 0 * star (ppavV2 0 w) + B₂ 0 1 * star (ppavV2 1 w)) / (ppavN2 w : ℂ)) +
          (star (ppavV2 0 w') / (ppavN2 w' : ℂ)) *
            ((B₂ 1 0 * star (ppavV2 0 w) + B₂ 1 1 * star (ppavV2 1 w)) / (ppavN2 w : ℂ)) := by
      ring
    rw [hrewrite, hcol 0, hcol 1]
    ring
  have hD00 : D 0 0 = ψ := by
    have hdetD : D.det = D 0 0 * χ := by
      rw [Matrix.det_fin_two, hD11, hD01, hD10]; ring
    have hdet_prod : D.det = ψ * χ := by
      dsimp only [D]
      rw [Matrix.det_mul, Matrix.det_mul, ppavPhi2Inv_det, ppavPhi2_det, ppavBlock2_det]
      dsimp only [ψ, χ, ppavPsiScalar, ppavChiScalar]
      have hexp : Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * (eb : ℂ) -
            (Real.pi : ℂ) * (s : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * w) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb : ℂ) -
            (Real.pi : ℂ) * (s : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * w) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hdetD.symm.trans hdet_prod)
  have hD_mat : D = !![ψ, 0; 0, χ] := by
    ext a b; fin_cases a <;> fin_cases b
    · exact hD00
    · exact hD01
    · exact hD10
    · exact hD11
  calc ppavPhi2Inv w' * B₂
      = ppavPhi2Inv w' * B₂ * (ppavPhi2 w * ppavPhi2Inv w) := by
          rw [ppavPhi2_mul_phi2Inv, Matrix.mul_one]
    _ = D * ppavPhi2Inv w := by simp only [D, Matrix.mul_assoc]
    _ = !![ψ, 0; 0, χ] * ppavPhi2Inv w := by rw [hD_mat]

/-- Explicit `2 P`-coordinate formula for the central principal Riemann form
`((ppavPeriodData 3).R 0).bilin` on `AbelianCover 3`. -/
theorem ppavR0_three_bilin_eq (u v : AbelianCover 3) :
    ((ppavPeriodData 3).R 0).bilin u v =
      (1 / 2 : ℝ) * ∑ d : Fin 3,
        ((ppavZCoord u d).re * (ppavZCoord v d).im -
          (ppavZCoord u d).im * (ppavZCoord v d).re) := by
  let _ : DiscreteTopology (ppavPeriodData 3).L₀ := (ppavPeriodData 3).fiberDiscrete 0
  let _ : IsZLattice ℝ (ppavPeriodData 3).L₀ := (ppavPeriodData 3).fiberLattice 0
  let zR : Fin 3 → AbelianCover 3 →ₗ[ℝ] ℂ := fun d =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) d).comp
      ppavZCoord).toLinearMap.restrictScalars ℝ
  let reZ : Fin 3 → AbelianCover 3 →ₗ[ℝ] ℝ := fun d =>
    Complex.reCLM.toLinearMap.comp (zR d)
  let imZ : Fin 3 → AbelianCover 3 →ₗ[ℝ] ℝ := fun d =>
    Complex.imCLM.toLinearMap.comp (zR d)
  let rhs : AbelianCover 3 →ₗ[ℝ] AbelianCover 3 →ₗ[ℝ] ℝ :=
    (1 / 2 : ℝ) • ∑ d : Fin 3,
      (LinearMap.compl₂ (LinearMap.mul ℝ ℝ) (imZ d)).comp (reZ d) -
        (1 / 2 : ℝ) • ∑ d : Fin 3,
      (LinearMap.compl₂ (LinearMap.mul ℝ ℝ) (reZ d)).comp (imZ d)
  have hrhs_apply : ∀ a b : AbelianCover 3,
      rhs a b = (1 / 2 : ℝ) * ∑ d : Fin 3,
        ((ppavZCoord a d).re * (ppavZCoord b d).im -
          (ppavZCoord a d).im * (ppavZCoord b d).re) := by
    intro a b
    simp only [rhs, reZ, imZ, zR, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
      LinearMap.mul_apply', smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      mul_sub]
    rfl
  rw [← hrhs_apply u v]
  let bR : Module.Basis (Fin 3 ⊕ Fin 3) ℝ (AbelianCover 3) :=
    ppavBasis0.ofZLatticeBasis ℝ (ppavPeriodData 3).L₀
  have hz_inl : ∀ (i d : Fin 3), ppavZCoord (bR (Sum.inl i)) d = (ppavTwoPInt d i : ℂ) := by
    intro i d
    have hcoe : bR (Sum.inl i) = (ppavBasis0 (Sum.inl i)).val := by simp [bR]
    rw [hcoe, ppavZCoord_L0]
    have hP : ppavLatticeP (ppavBasis0 (Sum.inl i)) = Pi.single i 1 := by
      funext k
      simp [ppavLatticeP, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
    have hQ : ppavLatticeQ (ppavBasis0 (Sum.inl i)) = 0 := by
      funext k; simp [ppavLatticeQ, Module.Basis.repr_self]
    simp [ppavLatticeM, ppavLatticeS, hP, hQ]
  have hz_inr : ∀ (j d : Fin 3),
      ppavZCoord (bR (Sum.inr j)) d = (ppavTwoQInt d j : ℂ) * Complex.I := by
    intro j d
    have hcoe : bR (Sum.inr j) = (ppavBasis0 (Sum.inr j)).val := by simp [bR]
    rw [hcoe, ppavZCoord_L0]
    have hP : ppavLatticeP (ppavBasis0 (Sum.inr j)) = 0 := by
      funext k; simp [ppavLatticeP, Module.Basis.repr_self]
    have hQ : ppavLatticeQ (ppavBasis0 (Sum.inr j)) = Pi.single j 1 := by
      funext k
      simp [ppavLatticeQ, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
    simp [ppavLatticeM, ppavLatticeS, hP, hQ]
  have hbasis : ∀ s₁ s₂ : Fin 3 ⊕ Fin 3,
      ((ppavPeriodData 3).R 0).bilin (bR s₁) (bR s₂) = rhs (bR s₁) (bR s₂) := by
    intro s₁ s₂
    rw [hrhs_apply]
    have hcoe1 : bR s₁ = (((ppavPeriodData 3).marking 0).basis s₁).val := by simp [bR, ppavBasis0]
    have hcoe2 : bR s₂ = (((ppavPeriodData 3).marking 0).basis s₂).val := by simp [bR, ppavBasis0]
    cases s₁ with
    | inl i =>
      cases s₂ with
      | inl j =>
        simp only [hz_inl]
        rw [hcoe1, hcoe2]
        change ((ppavPeriodData 3).R 0).bilin (((ppavPeriodData 3).marking 0).a i)
            (((ppavPeriodData 3).marking 0).a j) = _
        rw [((ppavPeriodData 3).marking 0).aa]
        simp
      | inr j =>
        simp only [hz_inl, hz_inr]
        rw [hcoe1, hcoe2]
        change ((ppavPeriodData 3).R 0).bilin (((ppavPeriodData 3).marking 0).a i)
            (((ppavPeriodData 3).marking 0).b j) = _
        rw [((ppavPeriodData 3).marking 0).ab]
        fin_cases i <;> fin_cases j <;>
          norm_num [Fin.sum_univ_three, ppavTwoPInt, ppavTwoQInt]
    | inr i =>
      cases s₂ with
      | inl j =>
        simp only [hz_inr, hz_inl]
        rw [hcoe1, hcoe2]
        change ((ppavPeriodData 3).R 0).bilin (((ppavPeriodData 3).marking 0).b i)
            (((ppavPeriodData 3).marking 0).a j) = _
        rw [← ((ppavPeriodData 3).R 0).alternating.neg_eq,
          ((ppavPeriodData 3).marking 0).ab]
        fin_cases i <;> fin_cases j <;>
          norm_num [Fin.sum_univ_three, ppavTwoPInt, ppavTwoQInt]
      | inr j =>
        simp only [hz_inr]
        rw [hcoe1, hcoe2]
        change ((ppavPeriodData 3).R 0).bilin (((ppavPeriodData 3).marking 0).b i)
            (((ppavPeriodData 3).marking 0).b j) = _
        rw [((ppavPeriodData 3).marking 0).bb]
        simp
  conv_lhs => rw [← bR.sum_repr u, ← bR.sum_repr v]
  conv_rhs => rw [← bR.sum_repr u, ← bR.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [hbasis s₂ s₁]

/-- `d`-th `2 P` complex coordinate `z_g(w)_d` on `AbelianCover g` (`g ≥ 3`). -/
def ppavCoordZ {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) : AbelianCover g →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) d).comp
    (ppavZCoord.comp (ppavCoverProj g hg))

theorem ppavCoordZ_apply {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) (w : AbelianCover g) :
    ppavCoordZ hg d w = ppavZCoord (ppavCoverProj g hg w) d := rfl

theorem ppavCoordZ_L0 {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) (l : (ppavPeriodData g).L₀) :
    ppavCoordZ hg d l.val =
      (ppavLatticeM (ppavProjL0 hg l) d : ℂ) +
        (ppavLatticeS (ppavProjL0 hg l) d : ℂ) * Complex.I :=
  ppavZCoord_L0 (ppavProjL0 hg l) d

/-- Pulled-back principal theta `IntegralHodgeForm` `Ω_{θ, g}` (`-R_3(0) ∘ π_g`) on
`(ppavPeriodData g).L₀`. -/
def ppavThetaHodgeForm {g : ℕ} (hg : 3 ≤ g) :
    AppellHumbert.IntegralHodgeForm (ppavPeriodData g).L₀ where
  form :=
    -((LinearMap.compl₂ (((ppavPeriodData 3).R 0).bilin)
        ((ppavCoverProj g hg).toLinearMap.restrictScalars ℝ)).comp
      ((ppavCoverProj g hg).toLinearMap.restrictScalars ℝ))
  form_self u := by
    simp
    exact ((ppavPeriodData 3).R 0).alternating _
  form_I u v := by
    change -(((ppavPeriodData 3).R 0).bilin
        (ppavCoverProj g hg (Complex.I • u)) (ppavCoverProj g hg (Complex.I • v))) =
      -(((ppavPeriodData 3).R 0).bilin (ppavCoverProj g hg u) (ppavCoverProj g hg v))
    rw [(ppavCoverProj g hg).map_smul, (ppavCoverProj g hg).map_smul,
      ((ppavPeriodData 3).R 0).compatible]
  form_int u hu v hv := by
    obtain ⟨n, hn⟩ := ((ppavPeriodData 3).R 0).integral
      ⟨ppavCoverProj g hg u, ppavCoverProj_mem_L0 hg hu⟩
      ⟨ppavCoverProj g hg v, ppavCoverProj_mem_L0 hg hv⟩
    exact ⟨-n, by
      change -(((ppavPeriodData 3).R 0).bilin (ppavCoverProj g hg u) (ppavCoverProj g hg v)) =
        ((-n : ℤ) : ℝ)
      rw [← hn]; push_cast; ring⟩

theorem ppavThetaHodgeForm_form_eq {g : ℕ} (hg : 3 ≤ g) (u v : AbelianCover g) :
    (ppavThetaHodgeForm hg).form u v =
      (1 / 2 : ℝ) * ∑ d : Fin 3,
        ((ppavCoordZ hg d u).im * (ppavCoordZ hg d v).re -
          (ppavCoordZ hg d u).re * (ppavCoordZ hg d v).im) := by
  change -(((ppavPeriodData 3).R 0).bilin (ppavCoverProj g hg u) (ppavCoverProj g hg v)) = _
  rw [ppavR0_three_bilin_eq]
  simp only [ppavCoordZ_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => by ring

theorem ppavThetaHodgeForm_covector {g : ℕ} (hg : 3 ≤ g) :
    (ppavThetaHodgeForm hg).covector = ppavPulledThetaCovector hg := by
  let _ : DiscreteTopology (ppavPeriodData g).L₀ := (ppavPeriodData g).fiberDiscrete 0
  ext w
  have hw : w = ![w 0, w 1] := by funext k; fin_cases k <;> rfl
  rw [hw, (ppavThetaHodgeForm hg).covector_apply, ppavPulledThetaCovector_apply]
  change ((-( ((ppavPeriodData 3).R 0).bilin
      (ppavCoverProj g hg (w 0)) (ppavCoverProj g hg (w 1))) : ℝ) : ℂ) = _
  push_cast; rfl

theorem ppavThetaHodgeForm_herm_L0 {g : ℕ} (hg : 3 ≤ g)
    (w : AbelianCover g) (l : (ppavPeriodData g).L₀) :
    (ppavThetaHodgeForm hg).herm w l.val =
      (1 / 2 : ℂ) * ∑ d : Fin 3,
        ppavCoordZ hg d w *
          ((ppavLatticeM (ppavProjL0 hg l) d : ℂ) -
            (ppavLatticeS (ppavProjL0 hg l) d : ℂ) * Complex.I) := by
  unfold AppellHumbert.IntegralHodgeForm.herm
  rw [ppavThetaHodgeForm_form_eq, ppavThetaHodgeForm_form_eq]
  have hI : ∀ d : Fin 3, ppavCoordZ hg d (Complex.I • w) = Complex.I * ppavCoordZ hg d w :=
    fun d => (ppavCoordZ hg d).map_smul Complex.I w
  simp only [hI, ppavCoordZ_L0]
  apply Complex.ext <;> (simp [Fin.sum_univ_three]; try ring)

/-- Standard `(1, 1)` alternating form `Im(z₁) Re(z₂) - Re(z₁) Im(z₂)` on `ℂ`. -/
def stdComplexHodgeForm : AppellHumbert.IntegralHodgeForm (⊥ : Submodule ℤ ℂ) where
  form :=
    (LinearMap.compl₂ (LinearMap.mul ℝ ℝ) Complex.reCLM.toLinearMap).comp
        Complex.imCLM.toLinearMap -
      (LinearMap.compl₂ (LinearMap.mul ℝ ℝ) Complex.imCLM.toLinearMap).comp
        Complex.reCLM.toLinearMap
  form_self u := by simp; ring
  form_I u v := by simp; ring
  form_int u hu v hv := by
    rw [Submodule.mem_bot] at hu hv
    subst hu; subst hv
    exact ⟨0, by simp⟩

/-- `d`-th elliptic factor `IntegralHodgeForm` `Ω_{η_d, g}` on `(ppavPeriodData g).L₀`. -/
def ppavEtaHodgeForm {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) :
    AppellHumbert.IntegralHodgeForm (ppavPeriodData g).L₀ where
  form :=
    (LinearMap.compl₂ stdComplexHodgeForm.form
        ((ppavCoordZ hg d).toLinearMap.restrictScalars ℝ)).comp
      ((ppavCoordZ hg d).toLinearMap.restrictScalars ℝ)
  form_self u := stdComplexHodgeForm.form_self _
  form_I u v := by
    change stdComplexHodgeForm.form (ppavCoordZ hg d (Complex.I • u))
        (ppavCoordZ hg d (Complex.I • v)) = _
    rw [(ppavCoordZ hg d).map_smul, (ppavCoordZ hg d).map_smul]
    exact stdComplexHodgeForm.form_I _ _
  form_int u hu v hv := by
    let lu : (ppavPeriodData g).L₀ := ⟨u, hu⟩
    let lv : (ppavPeriodData g).L₀ := ⟨v, hv⟩
    refine ⟨ppavLatticeS (ppavProjL0 hg lu) d * ppavLatticeM (ppavProjL0 hg lv) d -
      ppavLatticeM (ppavProjL0 hg lu) d * ppavLatticeS (ppavProjL0 hg lv) d, ?_⟩
    change (ppavCoordZ hg d lu.val).im * (ppavCoordZ hg d lv.val).re -
        (ppavCoordZ hg d lu.val).re * (ppavCoordZ hg d lv.val).im = _
    simp [ppavCoordZ_L0]

theorem ppavEtaHodgeForm_covector_eq_comp {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) :
    (ppavEtaHodgeForm hg d).covector =
      stdComplexHodgeForm.covector.compContinuousLinearMap
        ((ppavCoordZ hg d).restrictScalars ℝ) := by
  let _ : DiscreteTopology (ppavPeriodData g).L₀ := (ppavPeriodData g).fiberDiscrete 0
  ext w
  have hw : w = ![w 0, w 1] := by funext k; fin_cases k <;> rfl
  have hw' : ((ppavCoordZ hg d).restrictScalars ℝ ∘ ![w 0, w 1]) =
      ![ppavCoordZ hg d (w 0), ppavCoordZ hg d (w 1)] := by
    funext k; fin_cases k <;> rfl
  rw [hw, (ppavEtaHodgeForm hg d).covector_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hw',
    stdComplexHodgeForm.covector_apply]
  rfl

theorem ppavEtaHodgeForm_wedge_self_eq_zero {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) :
    wedgeCovector (ppavEtaHodgeForm hg d).covector (ppavEtaHodgeForm hg d).covector = 0 := by
  rw [ppavEtaHodgeForm_covector_eq_comp]
  exact wedgeCovector_self_eq_zero_of_comp_complex stdComplexHodgeForm.covector _

theorem ppavEtaHodgeForm_sum_covector {g : ℕ} (hg : 3 ≤ g) :
    ∑ d : Fin 3, (ppavEtaHodgeForm hg d).covector =
      (2 : ℝ) • (ppavThetaHodgeForm hg).covector := by
  let _ : DiscreteTopology (ppavPeriodData g).L₀ := (ppavPeriodData g).fiberDiscrete 0
  ext w
  have hw : w = ![w 0, w 1] := by funext k; fin_cases k <;> rfl
  rw [hw, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    (ppavThetaHodgeForm hg).covector_apply, ppavThetaHodgeForm_form_eq, Complex.real_smul]
  simp only [(ppavEtaHodgeForm hg _).covector_apply]
  change (∑ d : Fin 3, (((ppavCoordZ hg d (w 0)).im * (ppavCoordZ hg d (w 1)).re -
      (ppavCoordZ hg d (w 0)).re * (ppavCoordZ hg d (w 1)).im : ℝ) : ℂ)) = _
  push_cast
  simp only [Fin.sum_univ_three]
  ring

theorem ppavEtaHodgeForm_herm_L0 {g : ℕ} (hg : 3 ≤ g) (d : Fin 3)
    (w : AbelianCover g) (l : (ppavPeriodData g).L₀) :
    (ppavEtaHodgeForm hg d).herm w l.val =
      ppavCoordZ hg d w *
        ((ppavLatticeM (ppavProjL0 hg l) d : ℂ) -
          (ppavLatticeS (ppavProjL0 hg l) d : ℂ) * Complex.I) := by
  unfold AppellHumbert.IntegralHodgeForm.herm
  have hI : ppavCoordZ hg d (Complex.I • w) = Complex.I * ppavCoordZ hg d w :=
    (ppavCoordZ hg d).map_smul Complex.I w
  change (((ppavCoordZ hg d (Complex.I • w)).im * (ppavCoordZ hg d l.val).re -
        (ppavCoordZ hg d (Complex.I • w)).re * (ppavCoordZ hg d l.val).im : ℝ) : ℂ) +
      Complex.I * (((ppavCoordZ hg d w).im * (ppavCoordZ hg d l.val).re -
        (ppavCoordZ hg d w).re * (ppavCoordZ hg d l.val).im : ℝ) : ℂ) = _
  rw [hI, ppavCoordZ_L0]
  apply Complex.ext <;> (simp; try ring)

/-- Difference `IntegralHodgeForm` `Ω_{θ - η_d, g}` on `(ppavPeriodData g).L₀`. -/
def ppavThetaSubEtaHodgeForm {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) :
    AppellHumbert.IntegralHodgeForm (ppavPeriodData g).L₀ where
  form := (ppavThetaHodgeForm hg).form - (ppavEtaHodgeForm hg d).form
  form_self u := by
    simp [(ppavThetaHodgeForm hg).form_self, (ppavEtaHodgeForm hg d).form_self]
  form_I u v := by
    simp [(ppavThetaHodgeForm hg).form_I, (ppavEtaHodgeForm hg d).form_I]
  form_int u hu v hv := by
    obtain ⟨n₁, hn₁⟩ := (ppavThetaHodgeForm hg).form_int u hu v hv
    obtain ⟨n₂, hn₂⟩ := (ppavEtaHodgeForm hg d).form_int u hu v hv
    exact ⟨n₁ - n₂, by
      change (ppavThetaHodgeForm hg).form u v - (ppavEtaHodgeForm hg d).form u v = _
      rw [hn₁, hn₂]; push_cast; rfl⟩

theorem ppavThetaSubEtaHodgeForm_covector {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) :
    (ppavThetaSubEtaHodgeForm hg d).covector =
      (ppavThetaHodgeForm hg).covector - (ppavEtaHodgeForm hg d).covector := by
  let _ : DiscreteTopology (ppavPeriodData g).L₀ := (ppavPeriodData g).fiberDiscrete 0
  ext w
  have hw : w = ![w 0, w 1] := by funext k; fin_cases k <;> rfl
  rw [hw, (ppavThetaSubEtaHodgeForm hg d).covector_apply,
    ContinuousAlternatingMap.sub_apply,
    (ppavThetaHodgeForm hg).covector_apply,
    (ppavEtaHodgeForm hg d).covector_apply]
  change (((ppavThetaHodgeForm hg).form (w 0) (w 1) -
      (ppavEtaHodgeForm hg d).form (w 0) (w 1) : ℝ) : ℂ) = _
  push_cast; rfl

theorem ppavThetaSubEtaHodgeForm_herm_L0 {g : ℕ} (hg : 3 ≤ g) (d : Fin 3)
    (w : AbelianCover g) (l : (ppavPeriodData g).L₀) :
    (ppavThetaSubEtaHodgeForm hg d).herm w l.val =
      (ppavThetaHodgeForm hg).herm w l.val - (ppavEtaHodgeForm hg d).herm w l.val := by
  unfold AppellHumbert.IntegralHodgeForm.herm
  change (((ppavThetaHodgeForm hg).form (Complex.I • w) l.val -
        (ppavEtaHodgeForm hg d).form (Complex.I • w) l.val : ℝ) : ℂ) +
      Complex.I * (((ppavThetaHodgeForm hg).form w l.val -
        (ppavEtaHodgeForm hg d).form w l.val : ℝ) : ℂ) = _
  push_cast; ring

/-- Pulled-back principal theta class `θ_g` in `EvenSmoothDeRham (AbelianCover g) (ComplexTorus L₀)`. -/
def ppavThetaEvenClass {g : ℕ} (hg : 3 ≤ g) :
    let L₀ := (ppavPeriodData g).L₀
    letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
    letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
    EvenSmoothDeRham (AbelianCover g) (ComplexTorus L₀) :=
  let L₀ := (ppavPeriodData g).L₀
  letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
  DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
    (deRhamClass (AppellHumbert.formClosed (ppavThetaHodgeForm hg)))

/-- `d`-th elliptic factor class `η_{g, d}` in `EvenSmoothDeRham (AbelianCover g) (ComplexTorus L₀)`. -/
def ppavEtaEvenClass {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) :
    let L₀ := (ppavPeriodData g).L₀
    letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
    letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
    EvenSmoothDeRham (AbelianCover g) (ComplexTorus L₀) :=
  let L₀ := (ppavPeriodData g).L₀
  letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
  DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
    (deRhamClass (AppellHumbert.formClosed (ppavEtaHodgeForm hg d)))

theorem torusSmoothDeRhamClass_evenPow {g : ℕ}
    (L : Submodule ℤ (AbelianCover g)) [DiscreteTopology L]
    (c : Alt 2 (AbelianCover g)) :
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L) := torusChartedSpace L
    letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L) := torus_isRealManifold L
    let a := DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L)) 1
      (torusSmoothDeRhamClass L 2 c)
    (a ^ 1) 1 = torusSmoothDeRhamClass L 2 c ∧
    (a ^ 2) 2 = torusSmoothDeRhamClass L 4 (wedgeCovector c c) ∧
    (a ^ 3) 3 = torusSmoothDeRhamClass L 6 (wedgeCovector (wedgeCovector c c) c) ∧
    (a ^ 4) 4 = torusSmoothDeRhamClass L 8
      (wedgeCovector (wedgeCovector (wedgeCovector c c) c) c) := by
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L) := torusChartedSpace L
  let _ : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L) := torus_isRealManifold L
  let η : ↥(closedForms (E := AbelianCover g) (M := ComplexTorus L) 2) :=
    ⟨Semiregularity.Torus.invariant L c, Semiregularity.Torus.invariant_closed L c⟩
  have hη : torusSmoothDeRhamClass L 2 c = deRhamClass η := torusSmoothDeRhamClass_apply L c
  have h1 : deRhamClass (closedFormPow η 1) = torusSmoothDeRhamClass L 2 c := by
    rw [← evenGrade_pow_apply η 1, pow_one, DirectSum.of_eq_same, ← hη]
  have h2 : deRhamClass (closedFormPow η 2) = torusSmoothDeRhamClass L 4 (wedgeCovector c c) := by
    change deRhamClass (closedWedge (closedFormPow η 1) η) = _
    rw [← deRhamCup_class, h1, ← hη, torusSmoothDeRhamClass_cup]
  have h3 : deRhamClass (closedFormPow η 3) =
      torusSmoothDeRhamClass L 6 (wedgeCovector (wedgeCovector c c) c) := by
    change deRhamClass (closedWedge (closedFormPow η 2) η) = _
    rw [← deRhamCup_class, h2, ← hη, torusSmoothDeRhamClass_cup]
  have h4 : deRhamClass (closedFormPow η 4) =
      torusSmoothDeRhamClass L 8 (wedgeCovector (wedgeCovector (wedgeCovector c c) c) c) := by
    change deRhamClass (closedWedge (closedFormPow η 3) η) = _
    rw [← deRhamCup_class, h3, ← hη, torusSmoothDeRhamClass_cup]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_one, DirectSum.of_eq_same]
  · rw [hη, evenGrade_pow_apply η 2, h2]
  · rw [hη, evenGrade_pow_apply η 3, h3]
  · rw [hη, evenGrade_pow_apply η 4, h4]

theorem ppavEtaEvenClass_sq_eq_zero {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) :
    (ppavEtaEvenClass hg d) ^ 2 = 0 := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  let _ : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
  apply DFinsupp.ext
  intro n
  rw [DFinsupp.zero_apply]
  by_cases hn2 : n = 2
  · subst hn2
    dsimp only [ppavEtaEvenClass]
    change ((DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
      (torusSmoothDeRhamClass L₀ 2 (ppavEtaHodgeForm hg d).covector)) ^ 2) 2 = 0
    rw [(torusSmoothDeRhamClass_evenPow L₀ (ppavEtaHodgeForm hg d).covector).2.1,
      ppavEtaHodgeForm_wedge_self_eq_zero, map_zero]
  · exact evenGrade_pow_eq_zero_of_ne _ 2 n hn2

theorem ppavEtaEvenClass_sum {g : ℕ} (hg : 3 ≤ g) :
    ppavEtaEvenClass hg 0 + ppavEtaEvenClass hg 1 + ppavEtaEvenClass hg 2 =
      2 * ppavThetaEvenClass hg := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  let _ : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
  have h2 : 2 * ppavThetaEvenClass hg = ppavThetaEvenClass hg + ppavThetaEvenClass hg :=
    two_mul _
  rw [h2]
  dsimp only [ppavEtaEvenClass, ppavThetaEvenClass]
  have h_add : ∀ a b : EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀) 1,
      DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1 a +
        DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1 b =
      DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1 (a + b) :=
    fun a b => (map_add (DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1) a b).symm
  rw [h_add, h_add, h_add]
  congr 1
  change torusSmoothDeRhamClass L₀ 2 (ppavEtaHodgeForm hg 0).covector +
      torusSmoothDeRhamClass L₀ 2 (ppavEtaHodgeForm hg 1).covector +
      torusSmoothDeRhamClass L₀ 2 (ppavEtaHodgeForm hg 2).covector =
    torusSmoothDeRhamClass L₀ 2 (ppavThetaHodgeForm hg).covector +
      torusSmoothDeRhamClass L₀ 2 (ppavThetaHodgeForm hg).covector
  have he := ppavEtaHodgeForm_sum_covector hg
  rw [Fin.sum_univ_three] at he
  rw [← map_add, ← map_add, ← map_add, he]
  have hc : (2 : ℝ) • (ppavThetaHodgeForm hg).covector =
      (ppavThetaHodgeForm hg).covector + (ppavThetaHodgeForm hg).covector := by
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      Complex.real_smul]
    push_cast
    ring
  exact congrArg (torusSmoothDeRhamClass L₀ 2) hc

theorem ppavThetaSubEta_evenClass {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) :
    let L₀ := (ppavPeriodData g).L₀
    letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
    letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
    DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
        (deRhamClass (AppellHumbert.formClosed (ppavThetaSubEtaHodgeForm hg d))) =
      ppavThetaEvenClass hg - ppavEtaEvenClass hg d := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  let _ : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
  dsimp only [ppavThetaEvenClass, ppavEtaEvenClass]
  rw [← map_sub]
  congr 1
  change torusSmoothDeRhamClass L₀ 2 (ppavThetaSubEtaHodgeForm hg d).covector =
    torusSmoothDeRhamClass L₀ 2 (ppavThetaHodgeForm hg).covector -
      torusSmoothDeRhamClass L₀ 2 (ppavEtaHodgeForm hg d).covector
  rw [ppavThetaSubEtaHodgeForm_covector, map_sub]

private theorem pulled_cover3_pow_vanish {g : ℕ} (hg : 3 ≤ g)
    (c3 : Alt 2 (AbelianCover 3)) (n : ℕ) (hn : 4 ≤ n) :
    let L₀ := (ppavPeriodData g).L₀
    letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
    letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
    let projR := (ppavCoverProj g hg).restrictScalars ℝ
    ((DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
      (torusSmoothDeRhamClass L₀ 2 (c3.compContinuousLinearMap projR))) ^ n) n = 0 := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  let _ : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
  let projR := (ppavCoverProj g hg).restrictScalars ℝ
  let c := c3.compContinuousLinearMap projR
  let a := DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
    (torusSmoothDeRhamClass L₀ 2 c)
  have ha4 : a ^ 4 = 0 := by
    apply DFinsupp.ext
    intro m
    rw [DFinsupp.zero_apply]
    by_cases hm4 : m = 4
    · subst hm4
      rw [(torusSmoothDeRhamClass_evenPow L₀ c).2.2.2]
      dsimp only [c]
      rw [← wedgeCovector_compContinuousLinearMap,
        ← wedgeCovector_compContinuousLinearMap,
        ← wedgeCovector_compContinuousLinearMap,
        covector_eq_zero_of_comp_cover3 (by norm_num : 6 < 8) _ projR,
        map_zero]
    · dsimp only [a]
      rw [torusSmoothDeRhamClass_apply]
      exact evenGrade_pow_eq_zero_of_ne _ 4 m hm4
  have hn_eq : n = 4 + (n - 4) := by omega
  have ha_n : a ^ n = 0 := by
    rw [hn_eq, pow_add, ha4, zero_mul]
  change (a ^ n) n = 0
  rw [ha_n, DFinsupp.zero_apply]

/-- Shape-A scalar cocycle `ppavJTheta(l₃, z_g(w)) * exp(-2π i eb(l₃))`. -/
def ppavScalarThetaCocycle {g : ℕ} (hg : 3 ≤ g)
    (eb : (ppavPeriodData 3).L₀ → ℝ)
    (heb0 : eb 0 = 0)
    (heb_add : ∀ l₁ l₂, eb (l₁ + l₂) = eb l₁ + eb l₂) :
    HolomorphicCocycle (ppavPeriodData g).L₀ Unit :=
  HolomorphicCocycle.ofScalar
    (fun l w =>
      ppavJTheta (ppavProjL0 hg l) (ppavZCoord (ppavCoverProj g hg w)) *
        ppavChiScalar (eb (ppavProjL0 hg l)))
    (fun w => by simp [ppavProjL0_zero, heb0, ppavChiScalar])
    (fun l₁ l₂ w => by
      rw [ppavProjL0_add, heb_add, (ppavCoverProj g hg).map_add, map_add ppavZCoord]
      have hp1 : ppavCoverProj g hg l₁.val = (ppavProjL0 hg l₁).val := rfl
      dsimp only [ppavChiScalar]
      calc (ppavJTheta (ppavProjL0 hg l₂)
              (ppavZCoord (ppavCoverProj g hg w) +
                ppavZCoord (ppavCoverProj g hg l₁.val)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              (eb (ppavProjL0 hg l₂) : ℂ))) *
          (ppavJTheta (ppavProjL0 hg l₁) (ppavZCoord (ppavCoverProj g hg w)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              (eb (ppavProjL0 hg l₁) : ℂ)))
          = (ppavJTheta (ppavProjL0 hg l₂)
                (ppavZCoord (ppavCoverProj g hg w) +
                  ppavZCoord (ppavCoverProj g hg l₁.val)) *
              ppavJTheta (ppavProjL0 hg l₁) (ppavZCoord (ppavCoverProj g hg w))) *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                (eb (ppavProjL0 hg l₂) : ℂ)) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                (eb (ppavProjL0 hg l₁) : ℂ))) := by ring
        _ = ppavJTheta (ppavProjL0 hg l₁ + ppavProjL0 hg l₂)
              (ppavZCoord (ppavCoverProj g hg w)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((eb (ppavProjL0 hg l₁) + eb (ppavProjL0 hg l₂) : ℝ) : ℂ)) := by
            rw [hp1, ppavJTheta_cocycle, ← Complex.exp_add]
            congr 2; push_cast; ring)
    (fun l =>
      ((contDiff_ppavJTheta (ppavProjL0 hg l)).comp (ppavCoverProj g hg).contDiff).mul
        contDiff_const)

theorem ppavScalarTheta_six_mul_chern {g : ℕ} (hg : 3 ≤ g)
    (eb : (ppavPeriodData 3).L₀ → ℝ)
    (heb0 : eb 0 = 0)
    (heb_add : ∀ l₁ l₂, eb (l₁ + l₂) = eb l₁ + eb l₂) :
    let L₀ := (ppavPeriodData g).L₀
    letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
    letI : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
    letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
    letI : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
    letI : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
    let θ := ppavThetaEvenClass hg
    (6 : EvenSmoothDeRham (AbelianCover g) (ComplexTorus L₀)) *
        bundleTotalChernCharacter
          (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Unit)
          (V := (ppavScalarThetaCocycle hg eb heb0 heb_add).Fiber) =
      6 + 6 * θ + 3 * θ ^ 2 + θ ^ 3 := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  let _ : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
  let _ : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
  let _ : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
  let Ω := ppavThetaHodgeForm hg
  let s_split := Classical.choice (AppellHumbert.exists_splitting Ω)
  let gA : AbelianCover g → ℂ :=
    fun w => -((Real.pi : ℂ) / 4) * ∑ k : Fin 3, (ppavCoordZ hg k w) ^ 2
  have hgA_smooth : ContDiff ℝ ∞ gA := by
    refine (contDiff_const.mul (ContDiff.sum fun k _ => (ppavCoordZ hg k).contDiff.pow 2)).restrict_scalars ℝ
  have hch1 : bundleChernCharacterComponent
      (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Unit)
      (V := (ppavScalarThetaCocycle hg eb heb0 heb_add).Fiber) 1 =
      deRhamClass (AppellHumbert.formClosed Ω) := by
    refine (cocycleLine_firstChern_eq_appellHumbert
      (fun l w =>
        ppavJTheta (ppavProjL0 hg l) (ppavZCoord (ppavCoverProj g hg w)) *
          ppavChiScalar (eb (ppavProjL0 hg l)))
      _ _ _
      (fun l => mul_ne_zero (ppavJTheta_ne_zero _ _) (Complex.exp_ne_zero _))
      Ω s_split gA hgA_smooth (fun l w => ?_)).2
    have hshift : ∀ (u : AbelianCover g) (k : Fin 3),
        ppavCoordZ hg k (u + l.val) =
          ppavCoordZ hg k u + (ppavLatticeM (ppavProjL0 hg l) k : ℂ) +
            (ppavLatticeS (ppavProjL0 hg l) k : ℂ) * Complex.I := by
      intro u k
      rw [map_add, ppavCoordZ_L0, ← add_assoc]
    have hz0 : ∀ k : Fin 3, ppavCoordZ hg k 0 = 0 := fun k => (ppavCoordZ hg k).map_zero
    have hz0' : ∀ k : Fin 3, ppavZCoord (ppavCoverProj g hg 0) k = 0 :=
      fun k => (ppavCoordZ hg k).map_zero
    dsimp only [ppavJTheta, ppavChiScalar, AppellHumbert.factor, gA]
    rw [← Complex.exp_neg, ← Complex.exp_neg,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [ppavThetaHodgeForm_herm_L0 hg w l, ppavThetaHodgeForm_herm_L0 hg 0 l]
    simp only [hshift w, hshift 0, hz0, hz0', ppavCoordZ_apply, Fin.sum_univ_three]
    ring
  have hvanish : ∀ n : ℕ, 4 ≤ n →
      ((DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
        (bundleChernCharacterComponent
          (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Unit)
          (V := (ppavScalarThetaCocycle hg eb heb0 heb_add).Fiber) 1)) ^ n) n = 0 := by
    intro n hn
    rw [hch1]
    let c3 : Alt 2 (AbelianCover 3) :=
      -(AppellHumbert.IntegralHodgeForm.ofRiemannForm ((ppavPeriodData 3).R 0)).covector
    have hcov : Ω.covector = c3.compContinuousLinearMap ((ppavCoverProj g hg).restrictScalars ℝ) := by
      rw [ppavThetaHodgeForm_covector]
      ext v; simp [ppavPulledThetaCovector, c3]
    change ((DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
      (torusSmoothDeRhamClass L₀ 2 Ω.covector)) ^ n) n = 0
    rw [hcov]
    exact pulled_cover3_pow_vanish hg c3 n hn
  have h6 := rankOne_six_mul_totalChern
    (E := AbelianCover g) (M := ComplexTorus L₀)
    (V := (ppavScalarThetaCocycle hg eb heb0 heb_add).Fiber) hvanish
  dsimp only at h6
  rw [hch1] at h6
  exact h6

/-- Shape-B scalar cocycle with class `θ_g - η_{g, d}` (`signBit = false` for `B0, B3`;
`signBit = true` for the `ψ`-summands of `B1, B2, B4, B5`). -/
def ppavScalarThetaSubEtaCocycle {g : ℕ} (hg : 3 ≤ g) (d : Fin 3)
    (eb : (ppavPeriodData 3).L₀ → ℝ)
    (heb0 : eb 0 = 0)
    (heb_add : ∀ l₁ l₂, eb (l₁ + l₂) = eb l₁ + eb l₂)
    (α : ℝ) (signBit : Bool) :
    HolomorphicCocycle (ppavPeriodData g).L₀ Unit :=
  HolomorphicCocycle.ofScalar
    (fun l w =>
      let l₃ := ppavProjL0 hg l
      let m := ppavLatticeM l₃ d
      let s := ppavLatticeS l₃ d
      ppavJTheta l₃ (ppavZCoord (ppavCoverProj g hg w)) *
        ((if signBit then (-1 : ℂ) ^ (m + s) else 1) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb l₃ : ℂ) -
            (Real.pi : ℂ) * (s : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((α : ℂ) + ppavCoordZ hg d w))))
    (fun w => by
      simp [ppavProjL0_zero, heb0])
    (fun l₁ l₂ w => by
      let a₁ := ppavProjL0 hg l₁
      let a₂ := ppavProjL0 hg l₂
      have hproj_add : ppavProjL0 hg (l₁ + l₂) = a₁ + a₂ := ppavProjL0_add hg l₁ l₂
      have htheta : ppavJTheta a₂ (ppavZCoord (ppavCoverProj g hg (w + l₁.val))) *
          ppavJTheta a₁ (ppavZCoord (ppavCoverProj g hg w)) =
          ppavJTheta (a₁ + a₂) (ppavZCoord (ppavCoverProj g hg w)) := by
        rw [(ppavCoverProj g hg).map_add, map_add ppavZCoord]
        exact ppavJTheta_cocycle a₁ a₂ _
      have hsign : (if signBit then (-1 : ℂ) ^ (ppavLatticeM a₂ d + ppavLatticeS a₂ d) else 1) *
          (if signBit then (-1 : ℂ) ^ (ppavLatticeM a₁ d + ppavLatticeS a₁ d) else 1) =
          (if signBit then (-1 : ℂ) ^
            (ppavLatticeM (a₁ + a₂) d + ppavLatticeS (a₁ + a₂) d) else 1) := by
        cases signBit
        · simp
        · simp only [↓reduceIte, ppavLatticeM_add, ppavLatticeS_add, Pi.add_apply,
            ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
          congr 1; ring
      have hexp :
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb a₂ : ℂ) -
              (Real.pi : ℂ) * (ppavLatticeS a₂ d : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS a₂ d : ℂ) *
                ((α : ℂ) + ppavCoordZ hg d (w + l₁.val))) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb a₁ : ℂ) -
              (Real.pi : ℂ) * (ppavLatticeS a₁ d : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS a₁ d : ℂ) *
                ((α : ℂ) + ppavCoordZ hg d w)) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb (a₁ + a₂) : ℂ) -
              (Real.pi : ℂ) * (ppavLatticeS (a₁ + a₂) d : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS (a₁ + a₂) d : ℂ) *
                ((α : ℂ) + ppavCoordZ hg d w)) := by
        rw [← Complex.exp_add, map_add (ppavCoordZ hg d), ppavCoordZ_L0, heb_add,
          ppavLatticeS_add]
        have hsplit :
            (-2 * (Real.pi : ℂ) * Complex.I * (eb a₂ : ℂ) -
              (Real.pi : ℂ) * (ppavLatticeS a₂ d : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS a₂ d : ℂ) *
                ((α : ℂ) + (ppavCoordZ hg d w +
                  ((ppavLatticeM a₁ d : ℂ) + (ppavLatticeS a₁ d : ℂ) * Complex.I)))) +
            (-2 * (Real.pi : ℂ) * Complex.I * (eb a₁ : ℂ) -
              (Real.pi : ℂ) * (ppavLatticeS a₁ d : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS a₁ d : ℂ) *
                ((α : ℂ) + ppavCoordZ hg d w)) =
            (-2 * (Real.pi : ℂ) * Complex.I * ((eb a₁ + eb a₂ : ℝ) : ℂ) -
              (Real.pi : ℂ) * ((ppavLatticeS a₁ d + ppavLatticeS a₂ d : ℤ) : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I *
                ((ppavLatticeS a₁ d + ppavLatticeS a₂ d : ℤ) : ℂ) *
                ((α : ℂ) + ppavCoordZ hg d w)) +
            ((ppavLatticeS a₂ d * ppavLatticeM a₁ d : ℤ) : ℂ) *
              (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination
            (2 * (Real.pi : ℂ) * (ppavLatticeS a₂ d : ℂ) * (ppavLatticeS a₁ d : ℂ)) * hI2
        rw [Pi.add_apply, hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      dsimp only
      rw [hproj_add]
      calc (ppavJTheta a₂ (ppavZCoord (ppavCoverProj g hg (w + l₁.val))) *
              ((if signBit then (-1 : ℂ) ^ (ppavLatticeM a₂ d + ppavLatticeS a₂ d) else 1) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb a₂ : ℂ) -
                  (Real.pi : ℂ) * (ppavLatticeS a₂ d : ℂ) ^ 2 +
                  2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS a₂ d : ℂ) *
                    ((α : ℂ) + ppavCoordZ hg d (w + l₁.val))))) *
            (ppavJTheta a₁ (ppavZCoord (ppavCoverProj g hg w)) *
              ((if signBit then (-1 : ℂ) ^ (ppavLatticeM a₁ d + ppavLatticeS a₁ d) else 1) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb a₁ : ℂ) -
                  (Real.pi : ℂ) * (ppavLatticeS a₁ d : ℂ) ^ 2 +
                  2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS a₁ d : ℂ) *
                    ((α : ℂ) + ppavCoordZ hg d w))))
          = (ppavJTheta a₂ (ppavZCoord (ppavCoverProj g hg (w + l₁.val))) *
              ppavJTheta a₁ (ppavZCoord (ppavCoverProj g hg w))) *
            (((if signBit then (-1 : ℂ) ^ (ppavLatticeM a₂ d + ppavLatticeS a₂ d) else 1) *
              (if signBit then (-1 : ℂ) ^ (ppavLatticeM a₁ d + ppavLatticeS a₁ d) else 1)) *
              (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb a₂ : ℂ) -
                  (Real.pi : ℂ) * (ppavLatticeS a₂ d : ℂ) ^ 2 +
                  2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS a₂ d : ℂ) *
                    ((α : ℂ) + ppavCoordZ hg d (w + l₁.val))) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb a₁ : ℂ) -
                  (Real.pi : ℂ) * (ppavLatticeS a₁ d : ℂ) ^ 2 +
                  2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS a₁ d : ℂ) *
                    ((α : ℂ) + ppavCoordZ hg d w)))) := by ring
        _ = _ := by rw [htheta, hsign, hexp])
    (fun l =>
      ((contDiff_ppavJTheta (ppavProjL0 hg l)).comp (ppavCoverProj g hg).contDiff).mul
        (contDiff_const.mul
          (Complex.contDiff_exp.comp
            (contDiff_const.add (contDiff_const.mul
              (contDiff_const.add (ppavCoordZ hg d).contDiff))))))

theorem ppavScalarThetaSubEta_six_mul_chern {g : ℕ} (hg : 3 ≤ g) (d : Fin 3)
    (eb : (ppavPeriodData 3).L₀ → ℝ)
    (heb0 : eb 0 = 0)
    (heb_add : ∀ l₁ l₂, eb (l₁ + l₂) = eb l₁ + eb l₂)
    (α : ℝ) (signBit : Bool) :
    let L₀ := (ppavPeriodData g).L₀
    letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
    letI : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
    letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
    letI : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
    letI : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
    let x := ppavThetaEvenClass hg - ppavEtaEvenClass hg d
    (6 : EvenSmoothDeRham (AbelianCover g) (ComplexTorus L₀)) *
        bundleTotalChernCharacter
          (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Unit)
          (V := (ppavScalarThetaSubEtaCocycle hg d eb heb0 heb_add α signBit).Fiber) =
      6 + 6 * x + 3 * x ^ 2 + x ^ 3 := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  let _ : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
  let _ : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
  let _ : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
  let Ω := ppavThetaSubEtaHodgeForm hg d
  let s_split := Classical.choice (AppellHumbert.exists_splitting Ω)
  let gB : AbelianCover g → ℂ :=
    fun w => -((Real.pi : ℂ) / 4) * (∑ k : Fin 3, (ppavCoordZ hg k w) ^ 2) +
      ((Real.pi : ℂ) / 2) * (ppavCoordZ hg d w) ^ 2
  have hgB_smooth : ContDiff ℝ ∞ gB :=
    ((contDiff_const.mul (ContDiff.sum fun k _ => (ppavCoordZ hg k).contDiff.pow 2)).add
      (contDiff_const.mul ((ppavCoordZ hg d).contDiff.pow 2))).restrict_scalars ℝ
  have hsign_ne : ∀ l : L₀,
      (if signBit then (-1 : ℂ) ^
        (ppavLatticeM (ppavProjL0 hg l) d + ppavLatticeS (ppavProjL0 hg l) d) else 1) ≠ 0 := by
    intro l; cases signBit <;> simp [zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)]
  have hch1 : bundleChernCharacterComponent
      (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Unit)
      (V := (ppavScalarThetaSubEtaCocycle hg d eb heb0 heb_add α signBit).Fiber) 1 =
      deRhamClass (AppellHumbert.formClosed Ω) := by
    refine (cocycleLine_firstChern_eq_appellHumbert
      (fun l w =>
        let l₃ := ppavProjL0 hg l
        let m := ppavLatticeM l₃ d
        let s := ppavLatticeS l₃ d
        ppavJTheta l₃ (ppavZCoord (ppavCoverProj g hg w)) *
          ((if signBit then (-1 : ℂ) ^ (m + s) else 1) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (eb l₃ : ℂ) -
              (Real.pi : ℂ) * (s : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((α : ℂ) + ppavCoordZ hg d w))))
      _ _ _
      (fun l => mul_ne_zero (ppavJTheta_ne_zero _ _)
        (mul_ne_zero (hsign_ne l) (Complex.exp_ne_zero _)))
      Ω s_split gB hgB_smooth (fun l w => ?_)).2
    have hshift : ∀ (u : AbelianCover g) (k : Fin 3),
        ppavCoordZ hg k (u + l.val) =
          ppavCoordZ hg k u + (ppavLatticeM (ppavProjL0 hg l) k : ℂ) +
            (ppavLatticeS (ppavProjL0 hg l) k : ℂ) * Complex.I := by
      intro u k
      rw [map_add, ppavCoordZ_L0, ← add_assoc]
    have hz0 : ∀ k : Fin 3, ppavCoordZ hg k 0 = 0 := fun k => (ppavCoordZ hg k).map_zero
    have hz0' : ∀ k : Fin 3, ppavZCoord (ppavCoverProj g hg 0) k = 0 :=
      fun k => (ppavCoordZ hg k).map_zero
    let signC : ℂ := if signBit then (-1 : ℂ) ^
      (ppavLatticeM (ppavProjL0 hg l) d + ppavLatticeS (ppavProjL0 hg l) d) else 1
    have hpull : ∀ (a b c e : ℂ), (a * (signC * b)) * c * e = signC * (a * b * c * e) :=
      fun _ _ _ _ => by ring
    change _ * (signC * _) * _ * _ = _ * (signC * _) * _ * _
    rw [hpull, hpull]
    congr 1
    dsimp only [ppavJTheta, AppellHumbert.factor, gB]
    rw [← Complex.exp_neg, ← Complex.exp_neg,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [ppavThetaSubEtaHodgeForm_herm_L0 hg d w l,
      ppavThetaSubEtaHodgeForm_herm_L0 hg d 0 l,
      ppavThetaHodgeForm_herm_L0 hg w l,
      ppavThetaHodgeForm_herm_L0 hg 0 l,
      ppavEtaHodgeForm_herm_L0 hg d w l,
      ppavEtaHodgeForm_herm_L0 hg d 0 l]
    simp only [hshift w, hshift 0, hz0, hz0', ppavCoordZ_apply]
    fin_cases d <;> (simp only [Fin.sum_univ_three]; ring)
  have hvanish : ∀ n : ℕ, 4 ≤ n →
      ((DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
        (bundleChernCharacterComponent
          (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Unit)
          (V := (ppavScalarThetaSubEtaCocycle hg d eb heb0 heb_add α signBit).Fiber) 1)) ^ n) n = 0 := by
    intro n hn
    rw [hch1]
    let c3 : Alt 2 (AbelianCover 3) :=
      (ppavThetaSubEtaHodgeForm (le_rfl : 3 ≤ 3) d).covector
    have hcov : Ω.covector = c3.compContinuousLinearMap ((ppavCoverProj g hg).restrictScalars ℝ) := by
      ext v
      have hv : v = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
      have hv' : ((ppavCoverProj g hg).restrictScalars ℝ ∘ ![v 0, v 1]) =
          ![ppavCoverProj g hg (v 0), ppavCoverProj g hg (v 1)] := by
        funext k; fin_cases k <;> rfl
      have hproj3 : ∀ u : AbelianCover 3, ppavCoverProj 3 le_rfl u = u := by
        intro u; funext k; simp [ppavCoverProj]
      rw [hv, Ω.covector_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        hv', (ppavThetaSubEtaHodgeForm (le_rfl : 3 ≤ 3) d).covector_apply]
      dsimp only [Ω, ppavThetaSubEtaHodgeForm, ppavThetaHodgeForm, ppavEtaHodgeForm,
        ppavCoordZ]
      simp [hproj3]
    change ((DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
      (torusSmoothDeRhamClass L₀ 2 Ω.covector)) ^ n) n = 0
    rw [hcov]
    exact pulled_cover3_pow_vanish hg c3 n hn
  have h6 := rankOne_six_mul_totalChern
    (E := AbelianCover g) (M := ComplexTorus L₀)
    (V := (ppavScalarThetaSubEtaCocycle hg d eb heb0 heb_add α signBit).Fiber) hvanish
  dsimp only at h6
  rw [hch1, ppavThetaSubEta_evenClass hg d] at h6
  exact h6

/-! ### 5. Exact scalar decomposition of both ambient bundles -/

@[simp] theorem ppavNodeEBReal_zero (r : Fin 6) : ppavNodeEBReal r 0 = 0 := by
  exact_mod_cast (ppavNodeEB_eq_ofReal r 0).symm.trans (ppavNodeEB_zero r)

theorem ppavNodeEBReal_add (r : Fin 6) (l₁ l₂ : (ppavPeriodData 3).L₀) :
    ppavNodeEBReal r (l₁ + l₂) = ppavNodeEBReal r l₁ + ppavNodeEBReal r l₂ := by
  have h := ppavNodeEB_add r l₁ l₂
  rw [ppavNodeEB_eq_ofReal,ppavNodeEB_eq_ofReal,ppavNodeEB_eq_ofReal] at h
  exact_mod_cast h

@[simp] theorem ppavPBaseEBReal_zero (r : Fin 6) : ppavPBaseEBReal r 0 = 0 := by
  exact_mod_cast (ppavPBaseEB_eq_ofReal r 0).symm.trans (ppavPBaseEB_zero r)

theorem ppavPBaseEBReal_add (r : Fin 6) (l₁ l₂ : (ppavPeriodData 3).L₀) :
    ppavPBaseEBReal r (l₁ + l₂) = ppavPBaseEBReal r l₁ + ppavPBaseEBReal r l₂ := by
  have h := ppavPBaseEB_add r l₁ l₂
  rw [ppavPBaseEB_eq_ofReal,ppavPBaseEB_eq_ofReal,ppavPBaseEB_eq_ofReal] at h
  exact_mod_cast h

private def ppavUnitFin1 : Unit ≃ Fin 1 :=
  { toFun := fun _ => 0
    invFun := fun _ => ()
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }

def ppavUnit6Equiv : (((Unit ⊕ Unit) ⊕ Unit) ⊕ ((Unit ⊕ Unit) ⊕ Unit)) ≃ Fin 6 where
  toFun
    | .inl (.inl (.inl _)) => 0
    | .inl (.inl (.inr _)) => 1
    | .inl (.inr _) => 2
    | .inr (.inl (.inl _)) => 3
    | .inr (.inl (.inr _)) => 4
    | .inr (.inr _) => 5
  invFun := ![.inl (.inl (.inl ())), .inl (.inl (.inr ())), .inl (.inr ()),
      .inr (.inl (.inl ())), .inr (.inl (.inr ())), .inr (.inr ())]
  left_inv := by
    rintro (((u|u)|u)|((u|u)|u)) <;> cases u <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

section ExactAmbientChernSums

variable {g : ℕ} (hg : 3 ≤ g)
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
noncomputable local instance : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
local instance : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
local notation "EDeRham" => EvenSmoothDeRham (AbelianCover g) (ComplexTorus L₀)
local notation "θ" => ppavThetaEvenClass hg

private def ppavNodeLine (r : Fin 6) :=
  ppavScalarThetaCocycle hg (ppavNodeEBReal r) (ppavNodeEBReal_zero r) (ppavNodeEBReal_add r)

private def ppavComponentLine (r : Fin 6) :=
  ppavScalarThetaCocycle hg (ppavPBaseEBReal r) (ppavPBaseEBReal_zero r) (ppavPBaseEBReal_add r)

private def ppavNegativeComponentLine (r : Fin 6) (d : Fin 3) (α : ℝ) (s : Bool) :=
  ppavScalarThetaSubEtaCocycle hg d (ppavPBaseEBReal r) (ppavPBaseEBReal_zero r)
    (ppavPBaseEBReal_add r) α s

private def ppavSixLines :=
  (((ppavNodeLine hg 0).fromBlocks (ppavNodeLine hg 1)).fromBlocks (ppavNodeLine hg 2)).fromBlocks
    (((ppavNodeLine hg 3).fromBlocks (ppavNodeLine hg 4)).fromBlocks (ppavNodeLine hg 5))

private theorem ppavJ6_eq_lines (l : L₀) (w : AbelianCover g) :
    (ppavCocycle6 hg).J l w = ((ppavSixLines hg).reindex ppavUnit6Equiv).J l w := by
  ext a b
  obtain ⟨a, rfl⟩ := ppavUnit6Equiv.surjective a
  obtain ⟨b, rfl⟩ := ppavUnit6Equiv.surjective b
  simp only [HolomorphicCocycle.reindex,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases a with (((a|a)|a)|((a|a)|a)) <;> rcases b with (((b|b)|b)|((b|b)|b)) <;>
    cases a <;> cases b <;>
    simp [ppavCocycle6,ppavJTilde6,ppavJ6,ppavSixLines,ppavNodeLine,ppavScalarThetaCocycle,
      HolomorphicCocycle.fromBlocks,HolomorphicCocycle.ofScalar,
      ppavUnit6Equiv,ppavChiScalar,ppavNodeEB_eq_ofReal,Matrix.diagonal,Matrix.of_apply]

theorem ppavCocycle6_six_mul_chern :
    (6 : EDeRham) * bundleTotalChernCharacter (E := AbelianCover g) (M := ComplexTorus L₀)
      (κ := Fin 6) (V := (ppavCocycle6 hg).Fiber) =
      36 + 36 * θ + 18 * θ^2 + 6 * θ^3 := by
  have he := cocycleBundle_chern_eq_of_gauge (ppavCocycle6 hg)
    ((ppavSixLines hg).reindex ppavUnit6Equiv) (fun _ => 1) (fun _ => 1)
    (fun _ _ => contDiff_const) (fun _ _ => contDiff_const)
    (fun _ => Matrix.one_mul _) (fun _ => Matrix.one_mul _)
    (fun l w => by rw [Matrix.one_mul,Matrix.mul_one,ppavJ6_eq_lines hg])
  rw [he,cocycleBundle_chern_reindex]
  unfold ppavSixLines
  simp only [cocycleBundle_chern_fromBlocks,mul_add]
  unfold ppavNodeLine
  simp only [ppavScalarTheta_six_mul_chern]
  ring

private def ppavBlock1Line (r : Fin 6) (α : ℝ) :=
  (ppavNegativeComponentLine hg r 0 α false).reindex ppavUnitFin1

private def ppavUnit2Equiv : Unit ⊕ Unit ≃ Fin 2 where
  toFun
    | .inl _ => 0
    | .inr _ => 1
  invFun := ![.inl (), .inr ()]
  left_inv := by rintro (u|u) <;> cases u <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def ppavBlock2Lines (r : Fin 6) (d : Fin 3) :=
  ((ppavNegativeComponentLine hg r d 0 true).fromBlocks (ppavComponentLine hg r)).reindex ppavUnit2Equiv

private def ppavAllBlockLines : HolomorphicCocycle L₀ PPAVBlockIdx10 :=
  (((ppavBlock1Line hg 0 0).fromBlocks (ppavBlock2Lines hg 1 1)).fromBlocks
    ((ppavBlock2Lines hg 2 2).fromBlocks (ppavBlock1Line hg 3 (1/2)))).fromBlocks
    ((ppavBlock2Lines hg 4 1).fromBlocks (ppavBlock2Lines hg 5 2))

private def ppavBlockGauge (inv : Bool) (d : Fin 3) (w : AbelianCover g) : Matrix (Fin 2) (Fin 2) ℂ :=
  if inv then ppavPhi2Inv (ppavCoordZ hg d w) else ppavPhi2 (ppavCoordZ hg d w)

private def ppavTenGauge (inv : Bool) (w : AbelianCover g) : Matrix PPAVBlockIdx10 PPAVBlockIdx10 ℂ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.fromBlocks 1 0 0 (ppavBlockGauge hg inv 1 w)) 0 0
      (Matrix.fromBlocks (ppavBlockGauge hg inv 2 w) 0 0 1))
    0 0
    (Matrix.fromBlocks (ppavBlockGauge hg inv 1 w) 0 0 (ppavBlockGauge hg inv 2 w))

private theorem ppavTenGauge_inverse (w : AbelianCover g) :
    ppavTenGauge hg false w * ppavTenGauge hg true w = 1 ∧
    ppavTenGauge hg true w * ppavTenGauge hg false w = 1 := by
  constructor <;> simp [ppavTenGauge,ppavBlockGauge,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,
    ppavPhi2_mul_phi2Inv,ppavPhi2Inv_mul_phi2]

private theorem ppavTenGauge_smooth (inv : Bool) (a b : PPAVBlockIdx10) :
    ContDiff ℝ ∞ (fun w : AbelianCover g => ppavTenGauge hg inv w a b) := by
  rcases a with (((a|a)|(a|a))|(a|a)) <;> rcases b with (((b|b)|(b|b))|(b|b)) <;>
    simp only [ppavTenGauge,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]
  all_goals first | exact contDiff_const |
    (cases inv <;> simp only [ppavBlockGauge,Bool.false_eq_true,ite_false,ite_true] <;>
      first | exact (contDiff_ppavPhi2_entry _ _).comp ((ppavCoordZ hg _).restrictScalars ℝ).contDiff |
        exact (contDiff_ppavPhi2Inv_entry _ _).comp ((ppavCoordZ hg _).restrictScalars ℝ).contDiff)

private theorem ppavBlock1Line_J (r : Fin 6) (α : ℝ) (l : L₀) (w : AbelianCover g) :
    (ppavBlock1Line hg r α).J l w =
      ppavJTheta (ppavProjL0 hg l) (ppavZCoord (ppavCoverProj g hg w)) •
        ppavBlock1 (ppavPBaseEB r (ppavProjL0 hg l)) (α : ℂ) (ppavCoordZ hg 0 w)
          (ppavLatticeS (ppavProjL0 hg l) 0) := by
  ext a b
  fin_cases a
  fin_cases b
  simp [ppavBlock1Line,ppavNegativeComponentLine,ppavScalarThetaSubEtaCocycle,
    HolomorphicCocycle.reindex,HolomorphicCocycle.ofScalar,ppavBlock1,ppavUnitFin1,
    ppavPBaseEB_eq_ofReal,Matrix.smul_apply,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.of_apply]

private theorem ppavBlock2Lines_J (r : Fin 6) (d : Fin 3) (l : L₀) (w : AbelianCover g) :
    (ppavBlock2Lines hg r d).J l w =
      ppavJTheta (ppavProjL0 hg l) (ppavZCoord (ppavCoverProj g hg w)) •
        !![ppavPsiScalar (ppavPBaseEBReal r (ppavProjL0 hg l)) (ppavCoordZ hg d w)
            (ppavLatticeM (ppavProjL0 hg l) d) (ppavLatticeS (ppavProjL0 hg l) d),0;
          0,ppavChiScalar (ppavPBaseEBReal r (ppavProjL0 hg l))] := by
  ext a b
  obtain ⟨a, rfl⟩ := ppavUnit2Equiv.surjective a
  obtain ⟨b, rfl⟩ := ppavUnit2Equiv.surjective b
  simp only [ppavBlock2Lines,HolomorphicCocycle.reindex,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases a with (a|a) <;> rcases b with (b|b) <;> cases a <;> cases b <;>
    simp [ppavNegativeComponentLine,ppavComponentLine,ppavScalarThetaSubEtaCocycle,
      ppavScalarThetaCocycle,HolomorphicCocycle.fromBlocks,HolomorphicCocycle.ofScalar,ppavUnit2Equiv,
      ppavPsiScalar,Matrix.smul_apply,Complex.ofReal_zero,mul_assoc,Matrix.of_apply]

private theorem ppavBlock2_gauge (r : Fin 6) (d : Fin 3) (l : L₀) (w : AbelianCover g) :
    ppavBlockGauge hg true d (w+l.val) *
      (ppavJTheta (ppavProjL0 hg l) (ppavZCoord (ppavCoverProj g hg w)) •
        ppavBlock2 (ppavPBaseEB r (ppavProjL0 hg l)) (ppavCoordZ hg d w)
          (ppavLatticeM (ppavProjL0 hg l) d) (ppavLatticeS (ppavProjL0 hg l) d)) =
      (ppavBlock2Lines hg r d).J l w * ppavBlockGauge hg true d w := by
  rw [ppavBlock2Lines_J]
  simp only [ppavBlockGauge,ite_true,Matrix.mul_smul,Matrix.smul_mul,
    ppavPBaseEB_eq_ofReal,map_add,ppavCoordZ_L0]
  congr 1
  simpa only [add_assoc] using ppavPhi2Inv_intertwine_block2
    (ppavPBaseEBReal r (ppavProjL0 hg l)) (ppavCoordZ hg d w)
    (ppavLatticeM (ppavProjL0 hg l) d) (ppavLatticeS (ppavProjL0 hg l) d)

-- The block-intertwining calculation and Chern sum use only the actual
-- cocycles above. The diagonalization is smooth; it is not claimed holomorphic.



private theorem ppavCocycle10_raw_J (l : L₀) (w : AbelianCover g) :
    ((ppavCocycle10 hg).reindex ppavBlock10Equiv.symm).J l w =
      ppavJTheta (ppavProjL0 hg l) (ppavZCoord (ppavCoverProj g hg w)) •
        ppavJE10Raw (ppavProjL0 hg l) (ppavZCoord (ppavCoverProj g hg w)) := by
  ext a b
  simp [HolomorphicCocycle.reindex,ppavCocycle10,ppavJTilde10,ppavJE10,
    Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.smul_apply]

private theorem ppavTenGauge_intertwine (l : L₀) (w : AbelianCover g) :
    ppavTenGauge hg true (w+l.val) * ((ppavCocycle10 hg).reindex ppavBlock10Equiv.symm).J l w =
      (ppavAllBlockLines hg).J l w * ppavTenGauge hg true w := by
  rw [ppavCocycle10_raw_J]
  simp only [ppavTenGauge,ppavJE10Raw,ppavAllBlockLines,HolomorphicCocycle.fromBlocks,
    ← ppavCoordZ_apply]
  simp only [Matrix.fromBlocks_smul,smul_zero,Matrix.fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.one_mul,Matrix.mul_one]
  rw [ppavBlock1Line_J hg 0 0,ppavBlock1Line_J hg 3 (1/2)]
  rw [ppavBlock2_gauge hg 1 1,ppavBlock2_gauge hg 2 2,
    ppavBlock2_gauge hg 4 1,ppavBlock2_gauge hg 5 2]
  simp only [ppavCoordZ_apply,ppavPBaseEB_eq_ofReal]
  norm_num

theorem ppavCocycle10_six_mul_chern :
    (6 : EDeRham) * bundleTotalChernCharacter (E := AbelianCover g) (M := ComplexTorus L₀)
      (κ := Fin 10) (V := (ppavCocycle10 hg).Fiber) =
      60 + 36 * θ + 6 * θ^2 - 2 * θ^3 := by
  rw [←cocycleBundle_chern_reindex (ppavCocycle10 hg) ppavBlock10Equiv.symm]
  rw [cocycleBundle_chern_eq_of_gauge ((ppavCocycle10 hg).reindex ppavBlock10Equiv.symm)
    (ppavAllBlockLines hg) (ppavTenGauge hg true) (ppavTenGauge hg false)
    (ppavTenGauge_smooth hg true) (ppavTenGauge_smooth hg false)
    (fun w => (ppavTenGauge_inverse hg w).1) (fun w => (ppavTenGauge_inverse hg w).2)
    (ppavTenGauge_intertwine hg)]
  unfold ppavAllBlockLines ppavBlock1Line ppavBlock2Lines
  simp only [cocycleBundle_chern_fromBlocks,cocycleBundle_chern_reindex,mul_add]
  unfold ppavNegativeComponentLine ppavComponentLine
  simp only [ppavScalarThetaSubEta_six_mul_chern,ppavScalarTheta_six_mul_chern]
  have e₀:=ppavEtaEvenClass_sq_eq_zero hg 0
  have e₁:=ppavEtaEvenClass_sq_eq_zero hg 1
  have e₂:=ppavEtaEvenClass_sq_eq_zero hg 2
  have es:=ppavEtaEvenClass_sum hg
  -- Each eta occurs twice; the only quadratic/cubic eta terms cancel.
  linear_combination -(12+12*θ+6*θ^2)*es +
    (6+6*θ-2*ppavEtaEvenClass hg 0)*e₀ +
    (6+6*θ-2*ppavEtaEvenClass hg 1)*e₁ +
    (6+6*θ-2*ppavEtaEvenClass hg 2)*e₂


/-! ### 6. The exact witness Chern character, with all degrees and fibers -/

local instance : IsManifold 𝓘(ℂ, AbelianCover g) ∞ (ComplexTorus L₀) :=
  haveI : IsManifold 𝓘(ℂ, AbelianCover g) (⊤ : ℕ∞ω) (ComplexTorus L₀) := torus_isManifold L₀
  IsManifold.of_le le_top

local instance : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) (ppavWitnessBundle g hg)
    𝓘(ℂ, AbelianCover g) := ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4 → ℂ) (ppavWitnessBundle g hg) :=
  nativeVectorBundleRealification (F := Fin 4 → ℂ) (V := ppavWitnessBundle g hg)
local instance : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) (ppavWitnessBundle g hg)
    𝓘(ℝ, AbelianCover g) :=
  nativeSmoothBundleRealification (E := AbelianCover g) (F := Fin 4 → ℂ)
    (V := ppavWitnessBundle g hg)

local notation "chTot" => bundleTotalChernCharacter
    (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Fin 4) (V := ppavWitnessBundle g hg)
local notation "chComp" => bundleChernCharacterComponent
    (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Fin 4) (V := ppavWitnessBundle g hg)
local notation "cθ" => ppavPulledThetaCovector hg
local notation "γ" => fun p => LinearEquiv.symm (torusSmoothDeRhamEquiv L₀ (2*p)) (chComp p)

private theorem ppavGrade_natCast_mul (m : ℕ) (a : EDeRham) (p : ℕ) :
    (((m : ℕ) : EDeRham) * a) p = (m : ℝ) • a p := by
  rw [← nsmul_eq_mul, DFinsupp.nsmul_apply, Nat.cast_smul_eq_nsmul]

/-- The Chern character is a polynomial in the pulled-back principal theta, not
merely its numerical Chern numbers. -/
theorem ppavWitnessBundle_three_mul_chern :
    (3 : EDeRham) * chTot = 12 - 6 * θ ^ 2 - 4 * θ ^ 3 := by
  have hsplit := ppavWitnessBundle_add_chern6_eq_chern10 hg
  have h6 := ppavCocycle6_six_mul_chern hg
  have h10 := ppavCocycle10_six_mul_chern hg
  have h : (6 : EDeRham) * chTot = 24 - 12 * θ ^ 2 - 8 * θ ^ 3 := by
    linear_combination h10 - h6 - 6 * hsplit
  have h' : (2 : EDeRham) * ((3 : EDeRham) * chTot) =
      2 * (12 - 6 * θ ^ 2 - 4 * θ ^ 3) := by linear_combination h
  apply DFinsupp.ext
  intro p
  have hp := congrArg (fun a : EDeRham => a p) h'
  rw [show (2 : EDeRham) = ((2 : ℕ) : EDeRham) from rfl,
    ppavGrade_natCast_mul, ppavGrade_natCast_mul] at hp
  exact (smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)) hp

private theorem ppavThetaEvenClass_eq :
    θ = DirectSum.of (EvenDeRhamGrade (AbelianCover g) (ComplexTorus L₀)) 1
      (torusSmoothDeRhamClass L₀ 2 cθ) := by
  dsimp only [ppavThetaEvenClass]
  congr 1
  change torusSmoothDeRhamClass L₀ 2 (ppavThetaHodgeForm hg).covector = _
  rw [ppavThetaHodgeForm_covector]

private theorem ppavChernComponent_eq (p : ℕ) :
    (3 : ℝ) • chComp p =
      (12 : ℝ) • ((1 : EDeRham) p) - (6 : ℝ) • (θ ^ 2) p -
        (4 : ℝ) • (θ ^ 3) p := by
  have h := congrArg (fun a : EDeRham => a p) (ppavWitnessBundle_three_mul_chern hg)
  change ((3 : EDeRham) * chTot) p = (12 - 6*θ^2 - 4*θ^3 : EDeRham) p at h
  rw [show (12 : EDeRham) = (12 : EDeRham) * (1 : EDeRham) from (mul_one _).symm,
    show (3 : EDeRham) = ((3 : ℕ) : EDeRham) from rfl,
    ppavGrade_natCast_mul, bundleTotalChernCharacter_apply,
    DFinsupp.sub_apply, DFinsupp.sub_apply,
    show (12 : EDeRham) = ((12 : ℕ) : EDeRham) from rfl, ppavGrade_natCast_mul,
    show (6 : EDeRham) = ((6 : ℕ) : EDeRham) from rfl, ppavGrade_natCast_mul,
    show (4 : EDeRham) = ((4 : ℕ) : EDeRham) from rfl, ppavGrade_natCast_mul] at h
  exact h

private theorem ppavThetaEvenClass_offDegree (n k : ℕ) (h : n ≠ k) :
    (θ ^ k) n = 0 := by
  rw [ppavThetaEvenClass_eq hg]
  exact evenGrade_pow_eq_zero_of_ne _ k n h

private theorem ppavOne_offDegree (n : ℕ) (h : n ≠ 0) : (1 : EDeRham) n = 0 := by
  rw [evenSmoothDeRham_one]
  exact DirectSum.of_eq_of_ne _ _ _ h

theorem ppavWitnessBundle_chern1_eq_zero : chComp 1 = 0 := by
  have h := ppavChernComponent_eq hg 1
  rw [ppavOne_offDegree 1 (by omega), ppavThetaEvenClass_offDegree hg 1 2 (by omega),
    ppavThetaEvenClass_offDegree hg 1 3 (by omega)] at h
  simp only [smul_zero, sub_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

private theorem ppavChernCovector_eq_zero (p : ℕ) (h0 : p ≠ 0) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    γ p = 0 := by
  have h := ppavChernComponent_eq hg p
  rw [ppavOne_offDegree p h0, ppavThetaEvenClass_offDegree hg p 2 h2,
    ppavThetaEvenClass_offDegree hg p 3 h3] at h
  simp only [smul_zero, sub_zero] at h
  have hc := (smul_eq_zero.mp h).resolve_left (by norm_num : (3 : ℝ) ≠ 0)
  simp [hc]

private theorem ppavChernCovector_two :
    γ 2 = (-2 : ℝ) • wedgeCovector cθ cθ := by
  have h := ppavChernComponent_eq hg 2
  rw [ppavOne_offDegree 2 (by omega), ppavThetaEvenClass_offDegree hg 2 3 (by omega),
    ppavThetaEvenClass_eq hg, (torusSmoothDeRhamClass_evenPow L₀ cθ).2.1] at h
  apply (smul_right_injective _ (by norm_num : (3 : ℝ) ≠ 0))
  have hclass : torusSmoothDeRhamClass L₀ 4 (wedgeCovector cθ cθ) =
      torusSmoothDeRhamEquiv L₀ 4 (wedgeCovector cθ cθ) := rfl
  rw [hclass] at h
  have hv := congrArg (torusSmoothDeRhamEquiv L₀ 4).symm h
  simp only [map_smul, smul_zero, zero_sub, sub_zero, map_neg,
    LinearEquiv.symm_apply_apply] at hv
  change (3 : ℝ) • γ 2 = (3 : ℝ) • ((-2 : ℝ) • wedgeCovector cθ cθ)
  rw [smul_smul, show (3 : ℝ) * (-2) = -(6 : ℝ) by norm_num]
  exact hv.trans (neg_smul (6 : ℝ) (wedgeCovector cθ cθ)).symm

private theorem ppavChernCovector_three :
    γ 3 = (-4 / 3 : ℝ) • wedgeCovector (wedgeCovector cθ cθ) cθ := by
  have h := ppavChernComponent_eq hg 3
  rw [ppavOne_offDegree 3 (by omega), ppavThetaEvenClass_offDegree hg 3 2 (by omega),
    ppavThetaEvenClass_eq hg, (torusSmoothDeRhamClass_evenPow L₀ cθ).2.2.1] at h
  apply (smul_right_injective _ (by norm_num : (3 : ℝ) ≠ 0))
  have hclass : torusSmoothDeRhamClass L₀ 6 (wedgeCovector (wedgeCovector cθ cθ) cθ) =
      torusSmoothDeRhamEquiv L₀ 6 (wedgeCovector (wedgeCovector cθ cθ) cθ) := rfl
  rw [hclass] at h
  have hv := congrArg (torusSmoothDeRhamEquiv L₀ 6).symm h
  simp only [map_smul, smul_zero, zero_sub, sub_zero, map_neg,
    LinearEquiv.symm_apply_apply] at hv
  change (3 : ℝ) • γ 3 = (3 : ℝ) • ((-4 / 3 : ℝ) • wedgeCovector (wedgeCovector cθ cθ) cθ)
  rw [smul_smul, show (3 : ℝ) * (-4 / 3) = -(4 : ℝ) by norm_num]
  exact hv.trans (neg_smul (4 : ℝ) (wedgeCovector (wedgeCovector cθ cθ) cθ)).symm

private theorem ppavChernCovector_zero :
    γ 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ (AbelianCover g) (Fin 0) (4 : ℂ) := by
  have h := ppavChernComponent_eq hg 0
  rw [ppavThetaEvenClass_offDegree hg 0 2 (by omega), ppavThetaEvenClass_offDegree hg 0 3 (by omega),
    evenSmoothDeRham_one, DirectSum.of_eq_same] at h
  have hconst : torusSmoothDeRhamEquiv L₀ 0
      (ContinuousAlternatingMap.constOfIsEmpty ℝ (AbelianCover g) (Fin 0) (1 : ℂ)) =
      deRhamConstant (E := AbelianCover g) (M := ComplexTorus L₀) 1 := by
    rw [torusSmoothDeRhamEquiv_apply, deRhamConstant_eq_class]
    congr 1
    apply Subtype.ext
    apply SmoothForm.ext
    funext x
    ext v
    rw [Semiregularity.Torus.invariant_field, closedConstantZeroForm_val, constantZeroForm_apply]
    rfl
  have hv := congrArg (torusSmoothDeRhamEquiv L₀ 0).symm h
  simp only [map_smul, smul_zero, sub_zero, ← hconst, LinearEquiv.symm_apply_apply] at hv
  apply (smul_right_injective _ (by norm_num : (3 : ℝ) ≠ 0))
  rw [show ContinuousAlternatingMap.constOfIsEmpty ℝ (AbelianCover g) (Fin 0) (4 : ℂ) =
      (4 : ℝ) • ContinuousAlternatingMap.constOfIsEmpty ℝ (AbelianCover g) (Fin 0) 1 by
      ext v; norm_num [ContinuousAlternatingMap.smul_apply, Complex.real_smul]]
  change (3 : ℝ) • γ 0 = (3 : ℝ) • ((4 : ℝ) •
      ContinuousAlternatingMap.constOfIsEmpty ℝ (AbelianCover g) (Fin 0) 1)
  rw [smul_smul, show (3 : ℝ) * 4 = 12 by norm_num]
  exact hv

/-- The actual theta class at dimension three is the principal polarization. -/
private theorem ppavThetaEvenClass_three :
    ppavThetaEvenClass (le_refl 3) = principalThetaClass (ppavPeriodData 3) := by
  let L3 := (ppavPeriodData 3).L₀
  let _ : DiscreteTopology L3 := (ppavPeriodData 3).fiberDiscrete 0
  let _ : IsZLattice ℝ L3 := (ppavPeriodData 3).fiberLattice 0
  let _ : ChartedSpace (AbelianCover 3) (ComplexTorus L3) := torusChartedSpace L3
  let _ : IsManifold 𝓘(ℝ, AbelianCover 3) ∞ (ComplexTorus L3) := torus_isRealManifold L3
  rw [ppavThetaEvenClass_eq]
  unfold principalThetaClass
  congr 1
  change torusSmoothDeRhamClass (ppavPeriodData 3).L₀ 2 (ppavPulledThetaCovector (le_refl 3)) =
    -torusSmoothDeRhamClass (ppavPeriodData 3).L₀ 2
      (AppellHumbert.IntegralHodgeForm.ofRiemannForm ((ppavPeriodData 3).R 0)).covector
  rw [← map_neg]
  congr 1

theorem ppavWitnessBundle_chern_threefold (hg3 : g = 3) :
    (3 : EDeRham) * chTot =
      12 - 6 * principalThetaClass (ppavPeriodData g) ^ 2 -
        4 * principalThetaClass (ppavPeriodData g) ^ 3 := by
  subst g
  rw [ppavWitnessBundle_three_mul_chern, ppavThetaEvenClass_three]


private def ppavRationalScalars : Subring ℂ := (⊤ : Subring ℚ).map (Rat.castHom ℂ)

private theorem ppavRationalScalars_iff (z : ℂ) :
    z ∈ ppavRationalScalars ↔ ∃ r : ℚ, z = (r : ℂ) := by
  constructor
  · rintro ⟨r, _, hr⟩
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, trivial, rfl⟩

private theorem ppavTheta_rational (v : Fin 2 → L₀) :
    cθ (fun i => (v i).val) ∈ ppavRationalScalars := by
  have hv : (fun i => (v i).val) = ![(v 0).val, (v 1).val] := by
    funext k
    fin_cases k <;> rfl
  rw [hv]
  obtain ⟨r,hr⟩ := ppavPulledThetaCovector_int_on_L0 hg (v 0) (v 1)
  exact (ppavRationalScalars_iff _).2 ⟨(r : ℚ), by simpa using hr⟩

private theorem ppavWedge_rational {a b : ℕ} {A : Alt a (AbelianCover g)}
    {B : Alt b (AbelianCover g)}
    (hA : ∀ v : Fin a → L₀, A (fun i => (v i).val) ∈ ppavRationalScalars)
    (hB : ∀ v : Fin b → L₀, B (fun i => (v i).val) ∈ ppavRationalScalars)
    (v : Fin (a+b) → L₀) :
    wedgeCovector A B (fun i => (v i).val) ∈ ppavRationalScalars := by
  classical
  change wedgeAlt A B (fun i => (v i).val) ∈ ppavRationalScalars
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, sum_apply, map_sum]
  apply Subring.sum_mem
  intro q _
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply]
    change Equiv.Perm.sign σ •
      (A (fun i => (v (finSumFinEquiv (σ (Sum.inl i)))).val) *
       B (fun i => (v (finSumFinEquiv (σ (Sum.inr i)))).val)) ∈ ppavRationalScalars
    rw [Units.smul_def]
    exact ppavRationalScalars.zsmul_mem
      (ppavRationalScalars.mul_mem (hA _) (hB _)) _

private theorem ppavRational_smul {a:ℕ} {A:Alt a (AbelianCover g)}
    (r:ℚ) (hA : ∀ v : Fin a → L₀, A (fun i => (v i).val) ∈ ppavRationalScalars)
    (v : Fin a → L₀) :
    ((r : ℝ) • A) (fun i => (v i).val) ∈ ppavRationalScalars := by
  rw [ContinuousAlternatingMap.smul_apply, Complex.real_smul]
  exact ppavRationalScalars.mul_mem ((ppavRationalScalars_iff _).2 ⟨r,by norm_cast⟩) (hA v)

private theorem ppavGamma_rational (p : ℕ) (v : Fin (2*p) → L₀) :
    ∃ r : ℚ, γ p (fun i => (v i).val) = (r : ℂ) := by
  apply (ppavRationalScalars_iff _).1
  obtain rfl | rfl | rfl | rfl | hp4 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ 4 ≤ p := by omega
  · rw [ppavChernCovector_zero hg]
    exact (ppavRationalScalars_iff _).2 ⟨4, by norm_num⟩
  · rw [ppavChernCovector_eq_zero hg 1 (by omega) (by omega) (by omega)]
    exact ppavRationalScalars.zero_mem
  · rw [ppavChernCovector_two hg]
    simpa using ppavRational_smul (-2) (ppavWedge_rational (ppavTheta_rational hg) (ppavTheta_rational hg)) v
  · rw [ppavChernCovector_three hg]
    simpa using ppavRational_smul (-4/3) (ppavWedge_rational
      (ppavWedge_rational (ppavTheta_rational hg) (ppavTheta_rational hg)) (ppavTheta_rational hg)) v
  · rw [ppavChernCovector_eq_zero hg p (by omega) (by omega) (by omega)]
    exact ppavRationalScalars.zero_mem

private theorem ppavWedge_pullback_rotate {a b : ℕ}
    (A : Alt a (AbelianCover g)) (B : Alt b (AbelianCover g))
    (T : AbelianCover g →L[ℝ] AbelianCover g)
    (hA : ∀ v φ, (A.compContinuousLinearMap T) (rotateSlots v φ) = (A.compContinuousLinearMap T) v)
    (hB : ∀ v φ, (B.compContinuousLinearMap T) (rotateSlots v φ) = (B.compContinuousLinearMap T) v) :
    ∀ v φ, ((wedgeCovector A B).compContinuousLinearMap T) (rotateSlots v φ) =
      ((wedgeCovector A B).compContinuousLinearMap T) v := by
  rw [wedgeCovector_compContinuousLinearMap]
  intro v φ
  have h := wedgeCovector_rotation (A.compContinuousLinearMap T) (B.compContinuousLinearMap T)
    φ 1 1 (fun w => (hA w φ).trans (one_mul _).symm)
      (fun w => (hB w φ).trans (one_mul _).symm) v
  simpa only [one_mul] using h

private theorem ppavSmul_pullback_rotate {k : ℕ} (r : ℝ) (A : Alt k (AbelianCover g))
    (T : AbelianCover g →L[ℝ] AbelianCover g)
    (hA : ∀ v φ, (A.compContinuousLinearMap T) (rotateSlots v φ) = (A.compContinuousLinearMap T) v) :
    ∀ v φ, ((r • A).compContinuousLinearMap T) (rotateSlots v φ) =
      ((r • A).compContinuousLinearMap T) v := by
  intro v φ
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply] using congrArg (fun z : ℂ => r • z) (hA v φ)

set_option maxRecDepth 1024 in
private theorem ppavCubic_pullback_rotate (r : ℝ) (A : Alt 2 (AbelianCover g))
    (T : AbelianCover g →L[ℝ] AbelianCover g)
    (hA : ∀ v φ, (A.compContinuousLinearMap T) (rotateSlots v φ) = (A.compContinuousLinearMap T) v) :
    ∀ (v : Fin 6 → AbelianCover g) φ,
      ((r • wedgeCovector (wedgeCovector A A) A).compContinuousLinearMap T) (rotateSlots v φ) =
      ((r • wedgeCovector (wedgeCovector A A) A).compContinuousLinearMap T) v := by
  have h₂ := ppavWedge_pullback_rotate (g := g) (a := 2) (b := 2) A A T hA hA
  generalize h₂eq : wedgeCovector A A = A₂ at h₂ ⊢
  have h₃ := ppavWedge_pullback_rotate (g := g) (a := 4) (b := 2) A₂ A T h₂ hA
  generalize h₃eq : wedgeCovector A₂ A = A₃ at h₃ ⊢
  exact ppavSmul_pullback_rotate (g := g) (k := 6) r A₃ T h₃

set_option maxRecDepth 1024 in
private theorem ppavGamma_rotate (p:ℕ) {t:ℂ} (ht:t∈(ppavPeriodData g).base) :
    ∀ (v:Fin (2*p)→AbelianCover g) (φ:ℝ),
      (γ p).compContinuousLinearMap ((ppavPeriodData g).gmTransport t).symm.toContinuousLinearMap
          (rotateSlots v φ) =
      (γ p).compContinuousLinearMap ((ppavPeriodData g).gmTransport t).symm.toContinuousLinearMap v := by
  let T := ((ppavPeriodData g).gmTransport t).symm.toContinuousLinearMap
  have hA : ∀ (v:Fin 2→AbelianCover g) (φ:ℝ),
      (cθ).compContinuousLinearMap T (rotateSlots v φ) = (cθ).compContinuousLinearMap T v :=
    ppavPulledThetaCovector_gm_rotate hg ht
  have h₂ := ppavWedge_pullback_rotate cθ cθ T hA hA
  intro v φ
  obtain rfl | rfl | rfl | rfl | hp4 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ 4 ≤ p := by omega
  · rw [ppavChernCovector_zero hg]
    rfl
  · rw [ppavChernCovector_eq_zero hg 1 (by omega) (by omega) (by omega)]
    simp
  · rw [ppavChernCovector_two hg]
    exact ppavSmul_pullback_rotate (-2) (wedgeCovector cθ cθ) T h₂ v φ
  · rw [ppavChernCovector_three hg]
    have h := ppavCubic_pullback_rotate (g := g) (-4/3) cθ T hA
    generalize hW : wedgeCovector (wedgeCovector cθ cθ) cθ = W at h ⊢
    exact h v φ
  · rw [ppavChernCovector_eq_zero hg p (by omega) (by omega) (by omega)]
    simp

/-- The lattice-rational Chern classes stay of type `(p,p)` on every actual
fiber of the marked Gauss–Manin family. -/
theorem ppavWitnessBundle_chern_rational_and_pure (p : ℕ) :
    (∀ v : Fin (2*p) → L₀, ∃ r : ℚ, γ p (fun i => (v i).val) = (r : ℂ)) ∧
    (∀ (t:ℂ) (_ht:t∈(ppavPeriodData g).base),
      letI : DiscreteTopology (periodLattice ((ppavPeriodData g).Ω t)) :=
        (ppavPeriodData g).fiberDiscrete t
      letI : IsZLattice ℝ (periodLattice ((ppavPeriodData g).Ω t)) :=
        (ppavPeriodData g).fiberLattice t
      torusDeRhamEquiv (periodLattice ((ppavPeriodData g).Ω t)) (2*p)
        ((γ p).compContinuousLinearMap ((ppavPeriodData g).gmTransport t).symm.toContinuousLinearMap) ∈
      torusPureClasses (k := 2*p) (periodLattice ((ppavPeriodData g).Ω t)) p) := by
  refine ⟨ppavGamma_rational hg p, ?_⟩
  intro t ht
  let _ : DiscreteTopology (periodLattice ((ppavPeriodData g).Ω t)) := (ppavPeriodData g).fiberDiscrete t
  let _ : IsZLattice ℝ (periodLattice ((ppavPeriodData g).Ω t)) := (ppavPeriodData g).fiberLattice t
  let a := (γ p).compContinuousLinearMap ((ppavPeriodData g).gmTransport t).symm.toContinuousLinearMap
  apply (torusDeRham_type_iff_constant _ ⟨p,by omega⟩ _).2
  rw [LinearEquiv.symm_apply_apply]
  apply (hodgeWeight_iff_rotationCharacter a p).2
  have hw : weight (2*p) p = 0 := by simp [weight]
  simpa only [hw,smul_zero,Complex.exp_zero,one_mul] using ppavGamma_rotate hg p ht

private theorem ppavAltDomCongr_rotate {a b:ℕ} (h:a=b) (A:Alt a (AbelianCover g))
    (hA:∀ v φ,A (rotateSlots v φ)=A v) :
    ∀ v φ,altDomCongr h A (rotateSlots v φ)=altDomCongr h A v := by
  subst b
  have heq : altDomCongr (rfl : a = a) A = A := by
    apply ContinuousAlternatingMap.ext
    intro v
    change A.toAlternatingMap.domDomCongr (finCongr rfl) v = A v
    rw [show finCongr (rfl : a = a) = Equiv.refl (Fin a) from rfl,
      AlternatingMap.domDomCongr_refl]
    rfl
  simpa only [heq] using hA

theorem ppavWitnessBundle_chernCovectorPure_pure (p:ℕ) :
    torusDeRhamEquiv L₀ (p+p)
      (chernCovectorPure L₀ (ppavWitnessBundle g hg) p) ∈
        torusPureClasses (k := p+p) L₀ p := by
  apply (torusDeRham_type_iff_constant _ ⟨p,by omega⟩ _).2
  rw [LinearEquiv.symm_apply_apply]
  apply (hodgeWeight_iff_rotationCharacter _ p).2
  have hw : weight (p+p) p = 0 := by simp [weight]; ring
  have ht : (0:ℂ) ∈ (ppavPeriodData g).base := Metric.mem_ball_self (ppavPeriodData g).ε_pos
  have hr := ppavGamma_rotate hg p ht
  rw [(ppavPeriodData g).gmTransport_zero] at hr
  have hr' : ∀ v φ,γ p (rotateSlots v φ)=γ p v := by
    intro v φ
    have h := hr v φ
    change γ p (fun i => (ContinuousLinearEquiv.refl ℝ (AbelianCover g)).symm (rotateSlots v φ i)) =
      γ p (fun i => (ContinuousLinearEquiv.refl ℝ (AbelianCover g)).symm (v i)) at h
    simpa only [ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.refl_apply] using h
  simp only [hw,smul_zero,Complex.exp_zero,one_mul]
  exact ppavAltDomCongr_rotate (two_mul p) (γ p) hr'


end ExactAmbientChernSums

end

end TruthMines.Results.WeakSemiregularityObstruction
