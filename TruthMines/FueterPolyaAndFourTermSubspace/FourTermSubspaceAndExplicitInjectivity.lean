import TruthMines.FueterPolyaAndFourTermSubspace.FueterPolyaConstantSpineAndPairings

/-!
# `EffectiveSubspace` → All-Number-Field 4-Term Linear Weak `abc`, `FueterPolyaExplicit.Statement`, and `FueterPolyaConjecture.RatInjective`

Formalizes `EffectiveSubspace.lean` from Levent Alpöge's December 7, 2026 release verbatim
(`infiniteNorm`, `finiteNorm`, `relativeLogHeight`, `affineHeight`, `formHeight`, `listHeight`,
`leftHandSide`, `Frames`, `singleBound`, `EffectiveSubspaceStatement`) and proves three
unconditional deductions in pure-kernel Lean 4:

1. **Flexible-`T` 3-Term (`r = 2, R = 3`) & All-Number-Field Non-Degenerate 4-Term
   (`(r = 3, R = 4) + (r = 2, R = 3)`) Linear Weak `abc`
   (`effectiveSubspace_threeTerm_height_le_of_mem`,
   `effectiveSubspace_implies_numberField_fourTerm_weak_abc`)**:
   Reconstructs over **every** algebraic number field `K` (`[Field K] [NumberField K]`) the
   two-stage Subspace mechanism underlying `sumOfTwoBounds A = A 2 1 0 + A 3 1 0` in
   `FueterPolyaConjecture.lean`:
   - Stage 1 applies `EffectiveSubspaceStatement` at `(r, R, n) = (3, 4, 0)` to `x = ![z₀, z₁, 1]`
     with the zero-height linear-form quadruple
     `fourTermForms K = (![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, -1])` and an exact 3-branch
     local frame selector `fourTermFrame`, turning the global Product Formula on
     `z₀`, `z₁`, and `z₀ + z₁ - 1` into `leftHandSide = exp (-4 * [K : ℚ] * affineHeight ![z₀, z₁, 1])`.
   - Whenever `affineHeight ![z₀, z₁, 1]` exceeds the `singleBound 3 4 [K : ℚ] 0` threshold,
     any bounded-height hyperplane `y₀ z₀ + y₁ z₁ + y₂ = 0` (`affineHeight y ≤ 1024`) substitutes
     into `z₀ + z₁ + (1 - z₀ - z₁) = 1`; under 2-term subsum non-degeneracy
     (`z₀ ≠ 1`, `z₁ ≠ 1`, `z₀ + z₁ ≠ 0`), each subcase (`y₁ = 0`, `y₀ = 0`, `y₂ = 0`, or all three
     nonzero via `w = -(α / β) z₀`, `1 - w = z₁ / β`) produces a genuine 3-term point `w ∈ K \ {0, 1}`
     whose extra valuation support is bounded via `sum_log_absNorm_le_two_mul_logHeight₁`,
     closing Stage 2 at `(r, R, n) = (2, 3, 0)` with combined constant
     `singleBound 3 4 [K : ℚ] 0 + 8200 * [K : ℚ] * singleBound 2 3 [K : ℚ] 0`.

2. **Unconditional Deduction `EffectiveSubspace.Statement → FueterPolyaExplicit.Statement`
   (`effectiveSubspace_implies_injective_above_double_exp`,
   `effectiveSubspace_implies_fueterPolyaExplicit`)**:
   For any distinct rational collision `p ≠ q : ℚ × ℚ` of `(x, y) ↦ x ^ n + 3 * y ^ n` at odd
   `n ≥ 3`, all six 2-term subsums of `(p.1^n, 3*p.2^n, -q.1^n, -3*q.2^n)` are nonzero, so at most
   one of the four terms vanishes. Projectively normalizing by a nonzero coordinate `x i₀` makes
   the `n`-th power support independent of `n` (`∑_{v ∈ T} log N(v) ≤ 2 * log 3 + 8 * H` where
   `H = Height.logHeight ![p.1, p.2, q.1, q.2] ≥ log 2 > 1/2`), forcing
   `n ≤ 8 + 72 * (singleBound 3 4 1 0 + 8200 * singleBound 2 3 1 0) ≤ 2 ^ (2 ^ 568) < (2^·)^[3] 421 ≤ (2^·)^[6] 421`,
   thereby proving `FueterPolyaExplicitStatement` (`InjectiveFrom 421`) unconditionally from
   `EffectiveSubspaceStatement`.

3. **Unconditional End-to-End Deduction of the `RatInjective` Clause of `FueterPolyaConjecture`
   (`effectiveSubspace_implies_fueterPolya_ratInjective_clause`)**:
   Composing with `fueterPolyaExplicit_implies_fueterPolya_ratInjective_clause` yields
   `EffectiveSubspaceStatement → ∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A)`.
-/

set_option autoImplicit false

namespace TruthMines.FueterPolyaAndFourTermSubspace

open scoped Classical NumberField Matrix

/-! ## Section 1: Verbatim `EffectiveSubspace` Definitions -/

/-- Verbatim `Arithmetic.Roth.Subspace.infiniteNorm` from `EffectiveSubspace.lean`. -/
noncomputable def infiniteNorm {K : Type} [Field K] [NumberField K] {n : ℕ}
    (w : NumberField.InfinitePlace K) (x : Fin n → K) : ℝ :=
  ⨆ i : Fin n, w (x i)

/-- Verbatim `Arithmetic.Roth.Subspace.finiteNorm` from `EffectiveSubspace.lean`. -/
noncomputable def finiteNorm {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : NumberField.FinitePlace K) (x : Fin n → K) : ℝ :=
  ⨆ i : Fin n, v (x i)

/-- Verbatim `Arithmetic.Roth.Subspace.relativeLogHeight` from `EffectiveSubspace.lean`. -/
noncomputable def relativeLogHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : ℝ :=
  (∏ w : NumberField.InfinitePlace K, infiniteNorm w x ^ w.mult) *
    ∏ᶠ v : NumberField.FinitePlace K, finiteNorm v x

/-- Verbatim `Arithmetic.Roth.Subspace.affineHeight` from `EffectiveSubspace.lean`. -/
noncomputable def affineHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : ℝ :=
  Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

/-- Verbatim `Arithmetic.Roth.Subspace.formHeight` from `EffectiveSubspace.lean`. -/
noncomputable def formHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (l : Fin n → K) : ℝ :=
  affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

/-- Verbatim `Arithmetic.Roth.Subspace.listHeight` from `EffectiveSubspace.lean`. -/
noncomputable def listHeight {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) : ℝ :=
  ⨆ r : Fin R, formHeight (L r)

/-- Verbatim `Arithmetic.Roth.Subspace.leftHandSide` from `EffectiveSubspace.lean`. -/
noncomputable def leftHandSide {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) (T : Finset (NumberField.FinitePlace K))
    (fI : NumberField.InfinitePlace K → Fin n → Fin R)
    (fF : NumberField.FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : NumberField.InfinitePlace K,
      ∏ i : Fin n, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finiteNorm v x

/-- Verbatim `Arithmetic.Roth.Subspace.Frames` from `EffectiveSubspace.lean`. -/
def Frames {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) (T : Finset (NumberField.FinitePlace K))
    (fI : NumberField.InfinitePlace K → Fin n → Fin R)
    (fF : NumberField.FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧
    ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

/-- Verbatim `Arithmetic.Roth.Subspace.singleBound` from `EffectiveSubspace.lean`. -/
def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) *
    ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

/-- Verbatim `EffectiveSubspace.Statement` (`exists_hyperplane_of_singleBound`) from
`EffectiveSubspace.lean`. -/
def EffectiveSubspaceStatement : Prop :=
  ∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (NumberField.FinitePlace K))
    (fI : NumberField.InfinitePlace K → Fin r → Fin R)
    (fF : NumberField.FinitePlace K → Fin r → Fin R),
    2 ≤ r → Frames L T fI fF →
    ∀ (x : Fin r → K), x ≠ 0 →
      leftHandSide L T fI fF x ≤
        Real.exp (-((r : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) * affineHeight x) →
      (singleBound r R (Module.finrank ℚ K) n : ℝ) *
        (1 + listHeight L + Real.log |(NumberField.discr K : ℝ)| +
          ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
        affineHeight x →
      ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
        affineHeight y ≤ (4 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (1 + listHeight L)

/-! ## Section 2: Height Bridges, Valuation-Support Sets, and 3-Term (`r = 2, R = 3`) Weak `abc` -/

private lemma finrank_rat_pos (K : Type) [Field K] [NumberField K] :
    0 < Module.finrank ℚ K := by
  have h := NumberField.totalWeight_pos K
  rwa [NumberField.totalWeight_eq_finrank] at h

private lemma finrank_rat_cast_pos (K : Type) [Field K] [NumberField K] :
    (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast finrank_rat_pos K

private lemma finrank_rat_cast_ge_one (K : Type) [Field K] [NumberField K] :
    (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
  have h : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt (finrank_rat_pos K)
  exact_mod_cast h

lemma relativeLogHeight_eq_mulHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x :=
  (NumberField.mulHeight_eq hx).symm

lemma affineHeight_eq_logHeight_div {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    affineHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight, relativeLogHeight_eq_mulHeight hx, Height.logHeight_eq_log_mulHeight]

private lemma pair_one_ne_zero {K : Type} [Field K] (z : K) : (![z, (1 : K)] : Fin 2 → K) ≠ 0 :=
  Function.ne_iff.mpr ⟨1, by simp⟩

private lemma triple_one_ne_zero {K : Type} [Field K] (z₀ z₁ : K) :
    (![z₀, z₁, (1 : K)] : Fin 3 → K) ≠ 0 :=
  Function.ne_iff.mpr ⟨2, by simp⟩

private lemma iSup_pair_one_eq_max {K : Type} [Field K] (φ : AbsoluteValue K ℝ) (z : K) :
    (⨆ i : Fin 2, φ (![z, (1 : K)] i)) = max (φ z) 1 := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · simp
    · simp [map_one]
  · refine max_le ?_ ?_
    · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp)
    · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp [map_one])

private lemma iSup_triple_one_eq_max {K : Type} [Field K] (φ : AbsoluteValue K ℝ) (z₀ z₁ : K) :
    (⨆ i : Fin 3, φ (![z₀, z₁, (1 : K)] i)) = max (max (φ z₀) (φ z₁)) 1 := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · simp [map_one]
  · refine max_le (max_le ?_ ?_) ?_
    · exact Finite.le_ciSup_of_le (0 : Fin 3) (by simp)
    · exact Finite.le_ciSup_of_le (1 : Fin 3) (by simp)
    · exact Finite.le_ciSup_of_le (2 : Fin 3) (by simp [map_one])

lemma affineHeight_pair_one {K : Type} [Field K] [NumberField K] (z : K) :
    affineHeight ![z, (1 : K)] = Height.logHeight₁ z / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight_eq_logHeight_div (pair_one_ne_zero z), ← Height.logHeight₁_eq_logHeight]

private lemma log_discr_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
  have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
  exact Real.log_nonneg (by exact_mod_cast h1)

private lemma sum_log_absNorm_nonneg {K : Type} [Field K] [NumberField K]
    (T : Finset (NumberField.FinitePlace K)) :
    0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  refine Finset.sum_nonneg fun v _ => Real.log_nonneg ?_
  have h1 : 1 < Ideal.absNorm v.maximalIdeal.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  exact_mod_cast h1.le

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  calc
    Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
    _ = 1 := Real.log_exp 1

lemma singleBound_two_three_ge_1000 (d n : ℕ) : 1000 ≤ singleBound 2 3 d n := by
  rw [singleBound]
  have ha : 10 ≤ (16 * (2 + 3 + 1)) ^ (3 * 2 + 70) := by
    calc
      10 ≤ (16 * (2 + 3 + 1)) ^ 1 := by decide
      _ ≤ (16 * (2 + 3 + 1)) ^ (3 * 2 + 70) :=
        Nat.pow_le_pow_right (by decide) (by decide)
  have hb : 1 ≤ (d + 1) ^ 7 * (n + 1) ^ 6 * (Nat.log 2 ((d + 1) * (n + 1)) + 1) ^ 7 := by
    refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_
    · exact pow_pos (Nat.succ_pos d) 7
    · exact pow_pos (Nat.succ_pos n) 6
    · exact pow_pos (Nat.succ_pos _) 7
  have hexp : 10 ≤ (16 * (2 + 3 + 1)) ^ (3 * 2 + 70) *
      ((d + 1) ^ 7 * (n + 1) ^ 6 * (Nat.log 2 ((d + 1) * (n + 1)) + 1) ^ 7) :=
    ha.trans (Nat.le_mul_of_pos_right _ hb)
  exact (by decide : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by decide) hexp)

/-- Finite set of finite places of `K` at which `γ : K` fails to be a `v`-adic unit (empty if
`γ = 0`). -/
noncomputable def elemFinSupport {K : Type} [Field K] [NumberField K] (γ : K) :
    Finset (NumberField.FinitePlace K) :=
  if hγ : γ = 0 then ∅
  else
    let hfin : (Function.mulSupport fun v : NumberField.FinitePlace K => v γ).Finite :=
      NumberField.FinitePlace.hasFiniteMulSupport hγ
    hfin.toFinset

lemma mem_elemFinSupport_of_ne_one {K : Type} [Field K] [NumberField K]
    {γ : K} (hγ : γ ≠ 0) {v : NumberField.FinitePlace K} (hv : v γ ≠ 1) :
    v ∈ elemFinSupport γ := by
  simp only [elemFinSupport, hγ, ↓reduceDIte]
  have hfin : (Function.mulSupport fun w : NumberField.FinitePlace K => w γ).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hγ
  exact (Set.Finite.mem_toFinset hfin).mpr hv

lemma sum_elemFinSupport_le {K : Type} [Field K] [NumberField K] (γ : K) :
    (∑ v ∈ elemFinSupport γ, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      2 * Height.logHeight₁ γ := by
  by_cases hγ : γ = 0
  · simp [elemFinSupport, hγ, Height.logHeight₁_zero]
  · refine sum_log_absNorm_le_two_mul_logHeight₁ hγ (elemFinSupport γ) ?_
    intro v hv
    simp only [elemFinSupport, hγ, ↓reduceDIte] at hv
    have hfin : (Function.mulSupport fun w : NumberField.FinitePlace K => w γ).Finite :=
      NumberField.FinitePlace.hasFiniteMulSupport hγ
    exact (Set.Finite.mem_toFinset hfin).mp hv

private lemma sum_union_log_absNorm_le {K : Type} [Field K] [NumberField K]
    (A B : Finset (NumberField.FinitePlace K)) :
    (∑ v ∈ A ∪ B, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      (∑ v ∈ A, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
        ∑ v ∈ B, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
    (f := fun v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
  have hnn := sum_log_absNorm_nonneg (A ∩ B)
  linarith

/-- Zero-height 3-term linear forms `(X₀, X₁, X₀ - X₁)` over `K`. -/
def threeTermForms (K : Type) [Field K] : Fin 3 → Fin 2 → K :=
  ![![1, 0], ![0, 1], ![1, -1]]

private lemma iSup_unit_vec_eq_one {K : Type} [Field K] {m : ℕ} [NeZero m]
    (φ : AbsoluteValue K ℝ) (v : Fin m → K) (h0 : v 0 = 1)
    (hv : ∀ i : Fin m, v i = 0 ∨ v i = 1 ∨ v i = -1) :
    (⨆ i : Fin m, φ (v i)) = 1 := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    rcases hv i with h | h | h <;> simp [h]
  · exact Finite.le_ciSup_of_le (0 : Fin m) (by simp [h0])

lemma listHeight_threeTermForms (K : Type) [Field K] [NumberField K] :
    listHeight (threeTermForms K) = 0 := by
  have hform : ∀ r : Fin 3, formHeight (threeTermForms K r) = 0 := by
    intro r
    unfold formHeight affineHeight relativeLogHeight
    let vec : Fin 3 → K := Fin.cons (1 : K) (threeTermForms K r)
    have hv0 : vec 0 = 1 := by simp [vec]
    have hvals : ∀ i : Fin 3, vec i = 0 ∨ vec i = 1 ∨ vec i = -1 := by
      intro i
      fin_cases r <;> fin_cases i <;> simp [vec, threeTermForms]
    have hinf : ∀ w : NumberField.InfinitePlace K, infiniteNorm w vec = 1 :=
      fun w => iSup_unit_vec_eq_one w.val vec hv0 hvals
    have hfin : ∀ v : NumberField.FinitePlace K, finiteNorm v vec = 1 :=
      fun v => iSup_unit_vec_eq_one v.val vec hv0 hvals
    change Real.log ((∏ w : NumberField.InfinitePlace K, infiniteNorm w vec ^ w.mult) *
      ∏ᶠ v : NumberField.FinitePlace K, finiteNorm v vec) / (Module.finrank ℚ K : ℝ) = 0
    simp [hinf, hfin]
  unfold listHeight
  simp [hform]

/-- Local 3-term Subspace frame selector at `φ : K → ℝ`. -/
noncomputable def threeTermFrame {K : Type} [Field K] (φ : K → ℝ) (z : K) : Fin 2 → Fin 3 :=
  if 1 < φ z then ![1, 2] else ![0, 2]

private lemma linearIndependent_threeTermFrame {K : Type} [Field K] (φ : K → ℝ) (z : K) :
    LinearIndependent K (fun i : Fin 2 => threeTermForms K (threeTermFrame φ z i)) := by
  unfold threeTermFrame
  split_ifs
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    simp [Fin.sum_univ_two, threeTermForms] at h0 h1
    fin_cases i
    · simpa [h0] using h1
    · exact h0
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    simp [Fin.sum_univ_two, threeTermForms] at h0 h1
    fin_cases i
    · simpa [h1] using h0
    · exact h1

private lemma local_threeTermFrame_prod_mul_max_cube {K : Type} [Field K]
    (φ : K → ℝ) (h1 : φ 1 = 1) (z : K) :
    (∏ i : Fin 2, φ (threeTermForms K (threeTermFrame φ z i) ⬝ᵥ ![z, 1]) / max (φ z) 1) *
      (max (φ z) 1) ^ 3 = φ z * φ (z - 1) := by
  have hd0 : threeTermForms K 0 ⬝ᵥ ![z, (1 : K)] = z := by
    change ∑ i : Fin 2, threeTermForms K 0 i * ![z, (1 : K)] i = z
    simp [threeTermForms, Fin.sum_univ_two]
  have hd1 : threeTermForms K 1 ⬝ᵥ ![z, (1 : K)] = 1 := by
    change ∑ i : Fin 2, threeTermForms K 1 i * ![z, (1 : K)] i = 1
    simp [threeTermForms, Fin.sum_univ_two]
  have hd2 : threeTermForms K 2 ⬝ᵥ ![z, (1 : K)] = z - 1 := by
    change ∑ i : Fin 2, threeTermForms K 2 i * ![z, (1 : K)] i = z - 1
    simp [threeTermForms, Fin.sum_univ_two]
    ring
  unfold threeTermFrame
  split_ifs with h
  · have hmax : max (φ z) 1 = φ z := max_eq_left h.le
    have hpos : (0 : ℝ) < φ z := by linarith
    rw [Fin.prod_univ_two, hmax]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd1, hd2, h1]
    field_simp [hpos.ne']
  · have hmax : max (φ z) 1 = 1 := max_eq_right (not_lt.mp h)
    rw [Fin.prod_univ_two, hmax]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd0, hd2]
    ring

/-- **Flexible-`T` All-Number-Field 3-Term (`r = 2, R = 3`) Linear Weak `abc`**:
Assuming `EffectiveSubspaceStatement`, for every number field `K`, every `z ∈ K \ {0, 1}`, and
every finite place set `T` containing all `v` where `v z ≠ 1 ∨ v (1 - z) ≠ 1`,
`affineHeight ![z, 1] ≤ singleBound 2 3 [K : ℚ] 0 * (1 + log |discr K| + ∑_{v ∈ T} log N(v))`. -/
theorem effectiveSubspace_threeTerm_height_le_of_mem
    (hSub : EffectiveSubspaceStatement) (K : Type) [Field K] [NumberField K]
    {z : K} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (T : Finset (NumberField.FinitePlace K))
    (hT : ∀ v : NumberField.FinitePlace K, (v z ≠ 1 ∨ v (1 - z) ≠ 1) → v ∈ T) :
    affineHeight ![z, (1 : K)] ≤
      (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) *
        (1 + Real.log |(NumberField.discr K : ℝ)| +
          ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
  by_contra hnot
  have hnot' :
      (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) *
        (1 + Real.log |(NumberField.discr K : ℝ)| +
          ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
        affineHeight ![z, 1] := not_le.mp hnot
  clear hnot
  have hgt :
      (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) *
        (1 + listHeight (threeTermForms K) + Real.log |(NumberField.discr K : ℝ)| +
          ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
        affineHeight ![z, 1] := by
    rw [listHeight_threeTermForms K, add_zero]
    exact hnot'
  have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hout_z : ∀ v : NumberField.FinitePlace K, v ∉ T → v z = 1 := by
    intro v hv
    by_contra hne
    exact hv (hT v (Or.inl hne))
  have hout_z1 : ∀ v : NumberField.FinitePlace K, v ∉ T → v (z - 1) = 1 := by
    intro v hv
    have h1z : v (1 - z) = 1 := by
      by_contra hne
      exact hv (hT v (Or.inr hne))
    rw [show z - 1 = -(1 - z) by ring, map_neg_eq_map]
    exact h1z
  have hfin_z : (∏ᶠ v : NumberField.FinitePlace K, v z) = ∏ v ∈ T, v z := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot_mem
    exact hv (hout_z v hnot_mem)
  have hfin_z1 : (∏ᶠ v : NumberField.FinitePlace K, v (z - 1)) = ∏ v ∈ T, v (z - 1) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot_mem
    exact hv (hout_z1 v hnot_mem)
  have hfin_norm :
      (∏ᶠ v : NumberField.FinitePlace K, finiteNorm v ![z, 1]) = ∏ v ∈ T, max (v z) 1 := by
    have hrew : (fun v : NumberField.FinitePlace K => finiteNorm v ![z, 1]) =
        fun v => max (v z) 1 := funext fun v => iSup_pair_one_eq_max v.val z
    rw [hrew]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot_mem
    exact hv (by simp [hout_z v hnot_mem])
  have hrel_eq :
      relativeLogHeight ![z, 1] =
        (∏ w : NumberField.InfinitePlace K, (max (w z) 1) ^ w.mult) * ∏ v ∈ T, max (v z) 1 := by
    unfold relativeLogHeight
    rw [hfin_norm]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [show infiniteNorm w ![z, 1] = max (w z) 1 from iSup_pair_one_eq_max w.val z]
  have hrel_pos : 0 < relativeLogHeight ![z, 1] := by
    rw [relativeLogHeight_eq_mulHeight (pair_one_ne_zero z)]
    exact Height.mulHeight_pos ![z, 1]
  let fI := fun w : NumberField.InfinitePlace K => threeTermFrame (w : K → ℝ) z
  let fF := fun v : NumberField.FinitePlace K => threeTermFrame (v : K → ℝ) z
  have hframes : Frames (threeTermForms K) T fI fF :=
    ⟨fun w => linearIndependent_threeTermFrame (w : K → ℝ) z,
     fun v _ => linearIndependent_threeTermFrame (v : K → ℝ) z⟩
  have hmul : leftHandSide (threeTermForms K) T fI fF ![z, 1] * (relativeLogHeight ![z, 1]) ^ 3 = 1 := by
    unfold leftHandSide
    rw [hrel_eq, mul_pow]
    have harch :
        (∏ w : NumberField.InfinitePlace K,
            ∏ i : Fin 2, (w (threeTermForms K (fI w i) ⬝ᵥ ![z, 1]) /
              infiniteNorm w ![z, 1]) ^ w.mult) *
          (∏ w : NumberField.InfinitePlace K, (max (w z) 1) ^ w.mult) ^ 3 =
        (∏ w : NumberField.InfinitePlace K, w z ^ w.mult) *
          (∏ w : NumberField.InfinitePlace K, w (z - 1) ^ w.mult) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hloc := local_threeTermFrame_prod_mul_max_cube (w : K → ℝ) (map_one w) z
      rw [Fin.prod_univ_two] at hloc ⊢
      rw [show infiniteNorm w ![z, 1] = max (w z) 1 from iSup_pair_one_eq_max w.val z,
        ← mul_pow, pow_right_comm (max (w z) 1) w.mult 3, ← mul_pow, hloc, mul_pow]
    have hnonarch :
        (∏ v ∈ T, ∏ i : Fin 2, v (threeTermForms K (fF v i) ⬝ᵥ ![z, 1]) /
            finiteNorm v ![z, 1]) *
          (∏ v ∈ T, max (v z) 1) ^ 3 =
        (∏ v ∈ T, v z) * (∏ v ∈ T, v (z - 1)) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [show finiteNorm v ![z, 1] = max (v z) 1 from iSup_pair_one_eq_max v.val z,
        local_threeTermFrame_prod_mul_max_cube (v : K → ℝ) (map_one v) z]
    rw [mul_mul_mul_comm, harch, hnonarch, ← hfin_z, ← hfin_z1, mul_mul_mul_comm,
      NumberField.prod_abs_eq_one hz0, NumberField.prod_abs_eq_one hz1_ne, mul_one]
  have hexp3 :
      (relativeLogHeight ![z, 1]) ^ 3 =
        Real.exp (3 * (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1]) := by
    have hlog :
        (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1] = Real.log (relativeLogHeight ![z, 1]) := by
      unfold affineHeight
      exact mul_div_cancel₀ _ (finrank_rat_cast_pos K).ne'
    have h3 : 3 * (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1] =
        Real.log ((relativeLogHeight ![z, 1]) ^ 3) := by
      rw [mul_assoc, hlog, Real.log_pow]
      ring
    rw [h3, Real.exp_log (pow_pos hrel_pos 3)]
  rw [hexp3] at hmul
  have hlhs_eq :
      leftHandSide (threeTermForms K) T fI fF ![z, 1] =
        Real.exp (-((2 : ℝ) + 1 / ((0 : ℕ) + 1 : ℝ)) *
          (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1]) := by
    have hneg :
        -((2 : ℝ) + 1 / ((0 : ℕ) + 1 : ℝ)) * (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1] =
          -(3 * (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1]) := by
      push_cast
      ring
    rw [hneg, Real.exp_neg]
    exact eq_inv_of_mul_eq_one_left hmul
  obtain ⟨y, hy_ne, hy_dot, hy_h⟩ :=
    hSub 2 3 0 K (threeTermForms K) T fI fF (by decide) hframes ![z, 1]
      (pair_one_ne_zero z) hlhs_eq.le hgt
  clear hgt
  have hsb : (1000 : ℝ) ≤ (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) := by
    exact_mod_cast singleBound_two_three_ge_1000 (Module.finrank ℚ K) 0
  revert hnot' hsb
  generalize (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) = B₂
  intro hnot' hsb
  rw [listHeight_threeTermForms K] at hy_h
  have hy_eq : y 0 * z + y 1 = 0 := by
    have hd : ∑ i : Fin 2, y i * ![z, (1 : K)] i = 0 := hy_dot
    simpa [Fin.sum_univ_two] using hd
  have hy0_ne : y 0 ≠ 0 := by
    intro h0
    apply hy_ne
    ext i
    fin_cases i
    · exact h0
    · simpa [h0] using hy_eq
  have hy_smul : y = (y 0) • (![1, -z] : Fin 2 → K) := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
        mul_neg]
      linear_combination hy_eq
  have haff_eq : affineHeight ![z, 1] = affineHeight y := by
    rw [affineHeight_eq_logHeight_div (pair_one_ne_zero z), affineHeight_eq_logHeight_div hy_ne]
    congr 1
    rw [hy_smul, Height.logHeight_smul_eq_logHeight _ hy0_ne,
      Height.logHeight_swap 1 (-z), ← Height.logHeight₁_eq_logHeight (-z),
      Height.logHeight₁_neg, Height.logHeight₁_eq_logHeight z]
  have haff_le : affineHeight ![z, 1] ≤ 144 := by
    rw [haff_eq]
    norm_num at hy_h
    exact hy_h
  have h1 : (1 : ℝ) ≤ 1 + Real.log |(NumberField.discr K : ℝ)| +
      ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    linarith [log_discr_nonneg K, sum_log_absNorm_nonneg T]
  have h1000 : (1000 : ℝ) ≤ B₂ *
      (1 + Real.log |(NumberField.discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
    calc
      (1000 : ℝ) = 1000 * 1 := by ring
      _ ≤ _ := mul_le_mul hsb h1 zero_le_one (by linarith)
  linarith

/-! ## Section 3: All-Number-Field Non-Degenerate 4-Term (`(r = 3, R = 4) + (r = 2, R = 3)`) Linear Weak `abc` -/

/-- Zero-height 4-term linear forms `(X₀, X₁, X₂, X₀ + X₁ - X₂)` over `K`. -/
def fourTermForms (K : Type) [Field K] : Fin 4 → Fin 3 → K :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, -1]]

lemma listHeight_fourTermForms (K : Type) [Field K] [NumberField K] :
    listHeight (fourTermForms K) = 0 := by
  have hform : ∀ r : Fin 4, formHeight (fourTermForms K r) = 0 := by
    intro r
    unfold formHeight affineHeight relativeLogHeight
    let vec : Fin 4 → K := Fin.cons (1 : K) (fourTermForms K r)
    have hv0 : vec 0 = 1 := by simp [vec]
    have hvals : ∀ i : Fin 4, vec i = 0 ∨ vec i = 1 ∨ vec i = -1 := by
      intro i
      fin_cases r <;> fin_cases i <;> simp [vec, fourTermForms]
    have hinf : ∀ w : NumberField.InfinitePlace K, infiniteNorm w vec = 1 :=
      fun w => iSup_unit_vec_eq_one w.val vec hv0 hvals
    have hfin : ∀ v : NumberField.FinitePlace K, finiteNorm v vec = 1 :=
      fun v => iSup_unit_vec_eq_one v.val vec hv0 hvals
    change Real.log ((∏ w : NumberField.InfinitePlace K, infiniteNorm w vec ^ w.mult) *
      ∏ᶠ v : NumberField.FinitePlace K, finiteNorm v vec) / (Module.finrank ℚ K : ℝ) = 0
    simp [hinf, hfin]
  unfold listHeight
  simp [hform]

/-- Local 4-term Subspace frame selector at `φ : K → ℝ`: omits whichever of `{L₀, L₁, L₂}` attains
`max (max (φ z₀) (φ z₁)) 1`. -/
noncomputable def fourTermFrame {K : Type} [Field K] (φ : K → ℝ) (z₀ z₁ : K) :
    Fin 3 → Fin 4 :=
  if 1 < φ z₀ ∧ φ z₁ ≤ φ z₀ then ![1, 2, 3]
  else if 1 < φ z₁ ∧ φ z₀ < φ z₁ then ![0, 2, 3]
  else ![0, 1, 3]

private lemma linearIndependent_fourTermFrame {K : Type} [Field K]
    (φ : K → ℝ) (z₀ z₁ : K) :
    LinearIndependent K (fun i : Fin 3 => fourTermForms K (fourTermFrame φ z₀ z₁ i)) := by
  unfold fourTermFrame
  split_ifs
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    have h2 := congr_fun hg 2
    simp [Fin.sum_univ_three, fourTermForms] at h0 h1 h2
    fin_cases i
    · simpa [h0] using h1
    · have : g 1 - g 2 = 0 := by linear_combination h2
      simpa [h0] using this
    · exact h0
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    have h2 := congr_fun hg 2
    simp [Fin.sum_univ_three, fourTermForms] at h0 h1 h2
    fin_cases i
    · simpa [h1] using h0
    · have : g 1 - g 2 = 0 := by linear_combination h2
      simpa [h1] using this
    · exact h1
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    have h2 := congr_fun hg 2
    simp [Fin.sum_univ_three, fourTermForms] at h0 h1 h2
    fin_cases i
    · simpa [h2] using h0
    · simpa [h2] using h1
    · exact h2

private lemma local_fourTermFrame_prod_mul_max_fourth {K : Type} [Field K]
    (φ : K → ℝ) (h1 : φ 1 = 1) (z₀ z₁ : K) :
    (∏ i : Fin 3,
        φ (fourTermForms K (fourTermFrame φ z₀ z₁ i) ⬝ᵥ ![z₀, z₁, 1]) /
          max (max (φ z₀) (φ z₁)) 1) *
      (max (max (φ z₀) (φ z₁)) 1) ^ 4 =
      φ z₀ * φ z₁ * φ (z₀ + z₁ - 1) := by
  have hd0 : fourTermForms K 0 ⬝ᵥ ![z₀, z₁, (1 : K)] = z₀ := by
    change ∑ i : Fin 3, fourTermForms K 0 i * ![z₀, z₁, (1 : K)] i = z₀
    simp [fourTermForms, Fin.sum_univ_three]
  have hd1 : fourTermForms K 1 ⬝ᵥ ![z₀, z₁, (1 : K)] = z₁ := by
    change ∑ i : Fin 3, fourTermForms K 1 i * ![z₀, z₁, (1 : K)] i = z₁
    simp [fourTermForms, Fin.sum_univ_three]
  have hd2 : fourTermForms K 2 ⬝ᵥ ![z₀, z₁, (1 : K)] = 1 := by
    change ∑ i : Fin 3, fourTermForms K 2 i * ![z₀, z₁, (1 : K)] i = 1
    simp [fourTermForms, Fin.sum_univ_three]
  have hd3 : fourTermForms K 3 ⬝ᵥ ![z₀, z₁, (1 : K)] = z₀ + z₁ - 1 := by
    change ∑ i : Fin 3, fourTermForms K 3 i * ![z₀, z₁, (1 : K)] i = z₀ + z₁ - 1
    simp [fourTermForms, Fin.sum_univ_three]
    ring
  unfold fourTermFrame
  split_ifs with hA hB
  · have hmax0 : max (φ z₀) (φ z₁) = φ z₀ := max_eq_left hA.2
    have hmax : max (max (φ z₀) (φ z₁)) 1 = φ z₀ := by
      rw [hmax0]; exact max_eq_left hA.1.le
    have hpos : (0 : ℝ) < φ z₀ := by linarith [hA.1]
    rw [Fin.prod_univ_three, hmax]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd1, hd2, hd3, h1]
    field_simp [hpos.ne']
  · have hmax1 : max (φ z₀) (φ z₁) = φ z₁ := max_eq_right hB.2.le
    have hmax : max (max (φ z₀) (φ z₁)) 1 = φ z₁ := by
      rw [hmax1]; exact max_eq_left hB.1.le
    have hpos : (0 : ℝ) < φ z₁ := by linarith [hB.1]
    rw [Fin.prod_univ_three, hmax]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd0, hd2, hd3, h1]
    field_simp [hpos.ne']
  · have hz0_le : φ z₀ ≤ 1 := by
      by_contra hnot
      have hgt0 : 1 < φ z₀ := not_le.mp hnot
      rcases le_or_gt (φ z₁) (φ z₀) with hle | hlt
      · exact hA ⟨hgt0, hle⟩
      · exact hB ⟨hgt0.trans hlt, hlt⟩
    have hz1_le : φ z₁ ≤ 1 := by
      by_contra hnot
      have hgt1 : 1 < φ z₁ := not_le.mp hnot
      rcases le_or_gt (φ z₁) (φ z₀) with hle | hlt
      · exact hA ⟨hgt1.trans_le hle, hle⟩
      · exact hB ⟨hgt1, hlt⟩
    have hmax : max (max (φ z₀) (φ z₁)) 1 = 1 :=
      max_eq_right (max_le hz0_le hz1_le)
    rw [Fin.prod_univ_three, hmax]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd0, hd1, hd3]
    ring

private lemma logHeight_triple_one_le_add {K : Type} [Field K] [NumberField K] (z₀ z₁ : K) :
    Height.logHeight ![z₀, z₁, (1 : K)] ≤ Height.logHeight₁ z₀ + Height.logHeight₁ z₁ := by
  let u : Fin 2 → K := ![z₀, 1]
  let v : Fin 2 → K := ![z₁, 1]
  let idx : Fin 3 → Fin 2 × Fin 2 := ![(0, 1), (1, 0), (1, 1)]
  have hcomp : (![z₀, z₁, (1 : K)] : Fin 3 → K) = (fun a : Fin 2 × Fin 2 => u a.1 * v a.2) ∘ idx := by
    ext i
    fin_cases i <;> simp [u, v, idx]
  rw [hcomp]
  calc
    Height.logHeight ((fun a : Fin 2 × Fin 2 => u a.1 * v a.2) ∘ idx)
      ≤ Height.logHeight (fun a : Fin 2 × Fin 2 => u a.1 * v a.2) :=
        Height.logHeight_comp_le idx _
    _ = Height.logHeight u + Height.logHeight v :=
        Height.logHeight_fun_mul_eq (pair_one_ne_zero z₀) (pair_one_ne_zero z₁)
    _ = Height.logHeight₁ z₀ + Height.logHeight₁ z₁ := by
        rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight]

private lemma logHeight₁_neg_div_coord_le {K : Type} [Field K] [NumberField K]
    (y : Fin 3 → K) (i j : Fin 3) :
    Height.logHeight₁ (-y i / y j) ≤ Height.logHeight y := by
  rw [neg_div, Height.logHeight₁_neg, Height.logHeight₁_div_eq_logHeight]
  have hcomp : (![y i, y j] : Fin 2 → K) = y ∘ ![i, j] := by
    ext k
    fin_cases k <;> rfl
  rw [hcomp]
  exact Height.logHeight_comp_le ![i, j] y

private lemma logHeight₁_one_add_le {K : Type} [Field K] [NumberField K] (γ : K) :
    Height.logHeight₁ (1 + γ) ≤ (Module.finrank ℚ K : ℝ) + Height.logHeight₁ γ := by
  have h := Height.logHeight₁_add_le (1 : K) γ
  rw [NumberField.totalWeight_eq_finrank, Height.logHeight₁_one] at h
  have hd_nn : 0 ≤ (Module.finrank ℚ K : ℝ) := (finrank_rat_cast_pos K).le
  have hmul : (Module.finrank ℚ K : ℝ) * Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left log_two_le_one hd_nn
  linarith

private lemma logHeight₁_one_sub_le {K : Type} [Field K] [NumberField K] (γ : K) :
    Height.logHeight₁ (1 - γ) ≤ (Module.finrank ℚ K : ℝ) + Height.logHeight₁ γ := by
  rw [sub_eq_add_neg, ← Height.logHeight₁_neg γ]
  exact logHeight₁_one_add_le (-γ)

/-- **All-Number-Field Non-Degenerate 4-Term Linear Weak `abc` From `EffectiveSubspaceStatement`**:
Assuming `EffectiveSubspaceStatement`, for every algebraic number field `K` (`[Field K] [NumberField K]`),
every non-degenerate 4-term tuple `(z₀, z₁)` (`z₀ ≠ 0`, `z₁ ≠ 0`, `z₀ + z₁ ≠ 1`, `z₀ ≠ 1`,
`z₁ ≠ 1`, `z₀ + z₁ ≠ 0`), and every finite place set `T` containing all `v` where
`v z₀ ≠ 1 ∨ v z₁ ≠ 1 ∨ v (1 - z₀ - z₁) ≠ 1`,
`affineHeight ![z₀, z₁, 1] ≤ (singleBound 3 4 [K : ℚ] 0 + 8200 * [K : ℚ] * singleBound 2 3 [K : ℚ] 0) * (1 + log |discr K| + ∑_{v ∈ T} log N(v))`. -/
theorem effectiveSubspace_implies_numberField_fourTerm_weak_abc
    (hSub : EffectiveSubspaceStatement) (K : Type) [Field K] [NumberField K]
    {z₀ z₁ : K} (hz0 : z₀ ≠ 0) (hz1 : z₁ ≠ 0) (hsum1 : z₀ + z₁ ≠ 1)
    (hz0_ne1 : z₀ ≠ 1) (hz1_ne1 : z₁ ≠ 1) (hsum0 : z₀ + z₁ ≠ 0)
    (T : Finset (NumberField.FinitePlace K))
    (hT : ∀ v : NumberField.FinitePlace K,
      (v z₀ ≠ 1 ∨ v z₁ ≠ 1 ∨ v (1 - z₀ - z₁) ≠ 1) → v ∈ T) :
    affineHeight ![z₀, z₁, (1 : K)] ≤
      ((singleBound 3 4 (Module.finrank ℚ K) 0 : ℝ) +
        8200 * (Module.finrank ℚ K : ℝ) * (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ)) *
        (1 + Real.log |(NumberField.discr K : ℝ)| +
          ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d := finrank_rat_cast_pos K
  have hd_ge1 : 1 ≤ d := finrank_rat_cast_ge_one K
  set Δ : ℝ := 1 + Real.log |(NumberField.discr K : ℝ)| +
      ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hΔ_ge1 : 1 ≤ Δ := by
    dsimp only [Δ]
    linarith [log_discr_nonneg K, sum_log_absNorm_nonneg T]
  rcases le_or_gt (affineHeight ![z₀, z₁, (1 : K)])
      ((singleBound 3 4 (Module.finrank ℚ K) 0 : ℝ) * Δ) with hle_B3 | hgt_B3
  · have hB2_nn : 0 ≤ (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) := Nat.cast_nonneg _
    revert hle_B3 hB2_nn
    generalize (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) = B₂
    generalize (singleBound 3 4 (Module.finrank ℚ K) 0 : ℝ) = B₃
    intro hle_B3 hB2_nn
    have hextra : 0 ≤ (8200 * d * B₂) * Δ := by positivity
    linarith [show (B₃ + 8200 * d * B₂) * Δ = B₃ * Δ + (8200 * d * B₂) * Δ by ring]
  -- Stage 1: Apply EffectiveSubspaceStatement at (r, R, n) = (3, 4, 0)
  have hgt :
      (singleBound 3 4 (Module.finrank ℚ K) 0 : ℝ) *
        (1 + listHeight (fourTermForms K) + Real.log |(NumberField.discr K : ℝ)| +
          ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
        affineHeight ![z₀, z₁, 1] := by
    rw [listHeight_fourTermForms K, add_zero]
    exact hgt_B3
  clear hgt_B3
  have hz_sub1_ne : z₀ + z₁ - 1 ≠ 0 := sub_ne_zero.mpr hsum1
  have hout0 : ∀ v : NumberField.FinitePlace K, v ∉ T → v z₀ = 1 := by
    intro v hv
    by_contra hne
    exact hv (hT v (Or.inl hne))
  have hout1 : ∀ v : NumberField.FinitePlace K, v ∉ T → v z₁ = 1 := by
    intro v hv
    by_contra hne
    exact hv (hT v (Or.inr (Or.inl hne)))
  have hout2 : ∀ v : NumberField.FinitePlace K, v ∉ T → v (z₀ + z₁ - 1) = 1 := by
    intro v hv
    have h12 : v (1 - z₀ - z₁) = 1 := by
      by_contra hne
      exact hv (hT v (Or.inr (Or.inr hne)))
    rw [show z₀ + z₁ - 1 = -(1 - z₀ - z₁) by ring, map_neg_eq_map]
    exact h12
  have hfin0 : (∏ᶠ v : NumberField.FinitePlace K, v z₀) = ∏ v ∈ T, v z₀ := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    exact hv (hout0 v hnot)
  have hfin1 : (∏ᶠ v : NumberField.FinitePlace K, v z₁) = ∏ v ∈ T, v z₁ := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    exact hv (hout1 v hnot)
  have hfin2 : (∏ᶠ v : NumberField.FinitePlace K, v (z₀ + z₁ - 1)) = ∏ v ∈ T, v (z₀ + z₁ - 1) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    exact hv (hout2 v hnot)
  have hfin_norm :
      (∏ᶠ v : NumberField.FinitePlace K, finiteNorm v ![z₀, z₁, 1]) =
        ∏ v ∈ T, max (max (v z₀) (v z₁)) 1 := by
    have hrew : (fun v : NumberField.FinitePlace K => finiteNorm v ![z₀, z₁, 1]) =
        fun v => max (max (v z₀) (v z₁)) 1 := funext fun v => iSup_triple_one_eq_max v.val z₀ z₁
    rw [hrew]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    exact hv (by simp [hout0 v hnot, hout1 v hnot])
  have hrel_eq :
      relativeLogHeight ![z₀, z₁, 1] =
        (∏ w : NumberField.InfinitePlace K, (max (max (w z₀) (w z₁)) 1) ^ w.mult) *
          ∏ v ∈ T, max (max (v z₀) (v z₁)) 1 := by
    unfold relativeLogHeight
    rw [hfin_norm]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [show infiniteNorm w ![z₀, z₁, 1] = max (max (w z₀) (w z₁)) 1 from
      iSup_triple_one_eq_max w.val z₀ z₁]
  have hrel_pos : 0 < relativeLogHeight ![z₀, z₁, 1] := by
    rw [relativeLogHeight_eq_mulHeight (triple_one_ne_zero z₀ z₁)]
    exact Height.mulHeight_pos ![z₀, z₁, 1]
  let fI := fun w : NumberField.InfinitePlace K => fourTermFrame (w : K → ℝ) z₀ z₁
  let fF := fun v : NumberField.FinitePlace K => fourTermFrame (v : K → ℝ) z₀ z₁
  have hframes : Frames (fourTermForms K) T fI fF :=
    ⟨fun w => linearIndependent_fourTermFrame (w : K → ℝ) z₀ z₁,
     fun v _ => linearIndependent_fourTermFrame (v : K → ℝ) z₀ z₁⟩
  have hmul :
      leftHandSide (fourTermForms K) T fI fF ![z₀, z₁, 1] *
        (relativeLogHeight ![z₀, z₁, 1]) ^ 4 = 1 := by
    unfold leftHandSide
    rw [hrel_eq, mul_pow]
    have harch :
        (∏ w : NumberField.InfinitePlace K,
            ∏ i : Fin 3, (w (fourTermForms K (fI w i) ⬝ᵥ ![z₀, z₁, 1]) /
              infiniteNorm w ![z₀, z₁, 1]) ^ w.mult) *
          (∏ w : NumberField.InfinitePlace K, (max (max (w z₀) (w z₁)) 1) ^ w.mult) ^ 4 =
        ((∏ w : NumberField.InfinitePlace K, w z₀ ^ w.mult) *
            ∏ w : NumberField.InfinitePlace K, w z₁ ^ w.mult) *
          ∏ w : NumberField.InfinitePlace K, w (z₀ + z₁ - 1) ^ w.mult := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hloc := local_fourTermFrame_prod_mul_max_fourth (w : K → ℝ) (map_one w) z₀ z₁
      rw [Fin.prod_univ_three] at hloc ⊢
      rw [show infiniteNorm w ![z₀, z₁, 1] = max (max (w z₀) (w z₁)) 1 from
        iSup_triple_one_eq_max w.val z₀ z₁]
      rw [← mul_pow, ← mul_pow, pow_right_comm (max (max (w z₀) (w z₁)) 1) w.mult 4,
        ← mul_pow, hloc, mul_pow, mul_pow]
    have hnonarch :
        (∏ v ∈ T, ∏ i : Fin 3, v (fourTermForms K (fF v i) ⬝ᵥ ![z₀, z₁, 1]) /
            finiteNorm v ![z₀, z₁, 1]) *
          (∏ v ∈ T, max (max (v z₀) (v z₁)) 1) ^ 4 =
        ((∏ v ∈ T, v z₀) * ∏ v ∈ T, v z₁) * ∏ v ∈ T, v (z₀ + z₁ - 1) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [show finiteNorm v ![z₀, z₁, 1] = max (max (v z₀) (v z₁)) 1 from
        iSup_triple_one_eq_max v.val z₀ z₁,
        local_fourTermFrame_prod_mul_max_fourth (v : K → ℝ) (map_one v) z₀ z₁]
    rw [mul_mul_mul_comm, harch, hnonarch, ← hfin0, ← hfin1, ← hfin2]
    have hp0 := NumberField.prod_abs_eq_one hz0
    have hp1 := NumberField.prod_abs_eq_one hz1
    have hp2 := NumberField.prod_abs_eq_one hz_sub1_ne
    calc
      (((∏ w : NumberField.InfinitePlace K, w z₀ ^ w.mult) *
            ∏ w : NumberField.InfinitePlace K, w z₁ ^ w.mult) *
          ∏ w : NumberField.InfinitePlace K, w (z₀ + z₁ - 1) ^ w.mult) *
        (((∏ᶠ v : NumberField.FinitePlace K, v z₀) *
            ∏ᶠ v : NumberField.FinitePlace K, v z₁) *
          ∏ᶠ v : NumberField.FinitePlace K, v (z₀ + z₁ - 1))
        = ((∏ w : NumberField.InfinitePlace K, w z₀ ^ w.mult) *
            ∏ᶠ v : NumberField.FinitePlace K, v z₀) *
          ((∏ w : NumberField.InfinitePlace K, w z₁ ^ w.mult) *
            ∏ᶠ v : NumberField.FinitePlace K, v z₁) *
          ((∏ w : NumberField.InfinitePlace K, w (z₀ + z₁ - 1) ^ w.mult) *
            ∏ᶠ v : NumberField.FinitePlace K, v (z₀ + z₁ - 1)) := by ring
      _ = 1 * 1 * 1 := by rw [hp0, hp1, hp2]
      _ = 1 := by ring
  have hexp4 :
      (relativeLogHeight ![z₀, z₁, 1]) ^ 4 =
        Real.exp (4 * (Module.finrank ℚ K : ℝ) * affineHeight ![z₀, z₁, 1]) := by
    have hlog :
        (Module.finrank ℚ K : ℝ) * affineHeight ![z₀, z₁, 1] =
          Real.log (relativeLogHeight ![z₀, z₁, 1]) := by
      unfold affineHeight
      exact mul_div_cancel₀ _ (finrank_rat_cast_pos K).ne'
    have h4 : 4 * (Module.finrank ℚ K : ℝ) * affineHeight ![z₀, z₁, 1] =
        Real.log ((relativeLogHeight ![z₀, z₁, 1]) ^ 4) := by
      rw [mul_assoc, hlog, Real.log_pow]
      ring
    rw [h4, Real.exp_log (pow_pos hrel_pos 4)]
  rw [hexp4] at hmul
  have hlhs_eq :
      leftHandSide (fourTermForms K) T fI fF ![z₀, z₁, 1] =
        Real.exp (-((3 : ℝ) + 1 / ((0 : ℕ) + 1 : ℝ)) *
          (Module.finrank ℚ K : ℝ) * affineHeight ![z₀, z₁, 1]) := by
    have hneg :
        -((3 : ℝ) + 1 / ((0 : ℕ) + 1 : ℝ)) * (Module.finrank ℚ K : ℝ) * affineHeight ![z₀, z₁, 1] =
          -(4 * (Module.finrank ℚ K : ℝ) * affineHeight ![z₀, z₁, 1]) := by
      push_cast
      ring
    rw [hneg, Real.exp_neg]
    exact eq_inv_of_mul_eq_one_left hmul
  obtain ⟨y, hy_ne, hy_dot, hy_h⟩ :=
    hSub 3 4 0 K (fourTermForms K) T fI fF (by decide) hframes ![z₀, z₁, 1]
      (triple_one_ne_zero z₀ z₁) hlhs_eq.le hgt
  clear hgt
  have h3_step :
      ∀ {w : K} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (T' : Finset (NumberField.FinitePlace K)),
        (∀ v : NumberField.FinitePlace K, (v w ≠ 1 ∨ v (1 - w) ≠ 1) → v ∈ T') →
        affineHeight ![w, (1 : K)] ≤
          (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) *
            (1 + Real.log |(NumberField.discr K : ℝ)| +
              ∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
    fun hw0 hw1 T' hT' => effectiveSubspace_threeTerm_height_le_of_mem hSub K hw0 hw1 T' hT'
  have hB2_ge : (1000 : ℝ) ≤ (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) := by
    exact_mod_cast singleBound_two_three_ge_1000 (Module.finrank ℚ K) 0
  have hB3_nn : 0 ≤ (singleBound 3 4 (Module.finrank ℚ K) 0 : ℝ) := Nat.cast_nonneg _
  revert h3_step hB2_ge hB3_nn
  generalize (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) = B₂
  generalize (singleBound 3 4 (Module.finrank ℚ K) 0 : ℝ) = B₃
  intro h3_step hB2_ge hB3_nn
  rw [listHeight_fourTermForms K] at hy_h
  have hy_eq : y 0 * z₀ + y 1 * z₁ + y 2 = 0 := by
    have hd : ∑ i : Fin 3, y i * ![z₀, z₁, (1 : K)] i = 0 := hy_dot
    simpa [Fin.sum_univ_three, add_assoc] using hd
  have hy_log_le : Height.logHeight y ≤ 1024 * d := by
    have haff : affineHeight y ≤ 1024 := by
      norm_num at hy_h
      exact hy_h
    rw [affineHeight_eq_logHeight_div hy_ne] at haff
    exact (div_le_iff₀ hd_pos).mp haff
  -- Stage 2: Bounded-height hyperplane elimination via 3-term (r = 2, R = 3) Subspace weak abc
  suffices hsum_h :
      Height.logHeight₁ z₀ + Height.logHeight₁ z₁ ≤
        3074 * d + 2 * d * B₂ * (Δ + 4096 * d) by
    have htrip := (logHeight_triple_one_le_add z₀ z₁).trans hsum_h
    have haff_bound : affineHeight ![z₀, z₁, (1 : K)] ≤ 3074 + 2 * B₂ * (Δ + 4096 * d) := by
      rw [affineHeight_eq_logHeight_div (triple_one_ne_zero z₀ z₁)]
      rw [div_le_iff₀ hd_pos]
      linarith
    have hcollapse : 3074 + 2 * B₂ * (Δ + 4096 * d) ≤ (8200 * d * B₂) * Δ := by
      have hdB2 : 1000 ≤ d * B₂ := by nlinarith
      have h1 : 3074 ≤ 4 * (d * B₂) * Δ := by nlinarith
      have h2 : 2 * B₂ * Δ ≤ 4 * (d * B₂) * Δ := by
        have : B₂ ≤ d * B₂ := le_mul_of_one_le_left (by linarith) hd_ge1
        nlinarith
      have h3 : 2 * (d * B₂) * 4096 ≤ 8192 * (d * B₂) * Δ := by nlinarith
      linarith
    have hB3_Δ : 0 ≤ B₃ * Δ := mul_nonneg hB3_nn (by linarith)
    linarith [show (B₃ + 8200 * d * B₂) * Δ = B₃ * Δ + (8200 * d * B₂) * Δ by ring]
  by_cases hy1 : y 1 = 0
  · -- Subcase 1: y 1 = 0, so z₀ = -y 2 / y 0 has bounded height, w = z₁ / (1 - z₀)
    have hy0_ne : y 0 ≠ 0 := by
      intro hy0
      apply hy_ne
      ext i
      fin_cases i
      · exact hy0
      · exact hy1
      · simpa [hy0, hy1] using hy_eq
    have hz0_eq : z₀ = -y 2 / y 0 := by
      apply eq_div_of_mul_eq hy0_ne
      linear_combination hy_eq - z₁ * hy1
    have hz0_h : Height.logHeight₁ z₀ ≤ 1024 * d := by
      rw [hz0_eq]
      exact (logHeight₁_neg_div_coord_le y 2 0).trans hy_log_le
    have h1z0_ne : 1 - z₀ ≠ 0 := sub_ne_zero.mpr hz0_ne1.symm
    have h1z0_h : Height.logHeight₁ (1 - z₀) ≤ 1025 * d := by
      linarith [logHeight₁_one_sub_le z₀]
    let w : K := z₁ / (1 - z₀)
    have hw0 : w ≠ 0 := div_ne_zero hz1 h1z0_ne
    have h1w_eq : 1 - w = (1 - z₀ - z₁) / (1 - z₀) := by
      dsimp only [w]
      field_simp [h1z0_ne]
    have h1z0z1_ne : 1 - z₀ - z₁ ≠ 0 := by
      intro h0
      exact hsum1 (by linear_combination -h0)
    have hw1 : w ≠ 1 := by
      intro hw
      exact div_ne_zero h1z0z1_ne h1z0_ne (by rw [← h1w_eq, hw, sub_self])
    let T' := T ∪ elemFinSupport (1 - z₀)
    have hT' : ∀ v : NumberField.FinitePlace K, (v w ≠ 1 ∨ v (1 - w) ≠ 1) → v ∈ T' := by
      intro v hv
      by_contra hnot_mem
      have hvT : v ∉ T := fun hm => hnot_mem (Finset.mem_union_left _ hm)
      have hvS : v ∉ elemFinSupport (1 - z₀) := fun hm => hnot_mem (Finset.mem_union_right _ hm)
      have hv_1z0 : v (1 - z₀) = 1 := by
        by_contra hne
        exact hvS (mem_elemFinSupport_of_ne_one h1z0_ne hne)
      have hv_z1 : v z₁ = 1 := hout1 v hvT
      have hv_rem : v (1 - z₀ - z₁) = 1 := by
        by_contra hne
        exact hvT (hT v (Or.inr (Or.inr hne)))
      have hvw : v w = 1 := by dsimp only [w]; rw [map_div₀, hv_z1, hv_1z0, div_one]
      have hv1w : v (1 - w) = 1 := by rw [h1w_eq, map_div₀, hv_rem, hv_1z0, div_one]
      rcases hv with h | h
      · exact h hvw
      · exact h hv1w
    have hw_aff := h3_step hw0 hw1 T' hT'
    rw [affineHeight_pair_one, div_le_iff₀ hd_pos] at hw_aff
    have hT'_sum :
        (∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) + 2050 * d := by
      have h1 := sum_union_log_absNorm_le T (elemFinSupport (1 - z₀))
      have h2 := sum_elemFinSupport_le (1 - z₀)
      linarith
    have hw_h : Height.logHeight₁ w ≤ d * B₂ * (Δ + 2050 * d) := by
      have hsum_le : 1 + Real.log |(NumberField.discr K : ℝ)| +
          (∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ Δ + 2050 * d := by
        dsimp only [Δ]; linarith
      calc
        Height.logHeight₁ w
          ≤ B₂ * (1 + Real.log |(NumberField.discr K : ℝ)| +
              ∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) * d := hw_aff
        _ ≤ B₂ * (Δ + 2050 * d) * d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by linarith)) hd_pos.le
        _ = d * B₂ * (Δ + 2050 * d) := by ring
    have hz1_eq : z₁ = (1 - z₀) * w := by dsimp only [w]; field_simp [h1z0_ne]
    have hz1_h : Height.logHeight₁ z₁ ≤ 1025 * d + Height.logHeight₁ w := by
      rw [hz1_eq]
      linarith [Height.logHeight₁_mul_le (1 - z₀) w]
    have hex1 : 0 ≤ d * B₂ * Δ := mul_nonneg (mul_nonneg hd_pos.le (by linarith)) (by linarith)
    have hex2 : 0 ≤ d * B₂ * d := mul_nonneg (mul_nonneg hd_pos.le (by linarith)) hd_pos.le
    linarith
  · by_cases hy0 : y 0 = 0
    · -- Subcase 2: y 1 ≠ 0 and y 0 = 0, so z₁ = -y 2 / y 1, w = z₀ / (1 - z₁)
      have hz1_eq : z₁ = -y 2 / y 1 := by
        apply eq_div_of_mul_eq hy1
        linear_combination hy_eq - z₀ * hy0
      have hz1_h : Height.logHeight₁ z₁ ≤ 1024 * d := by
        rw [hz1_eq]
        exact (logHeight₁_neg_div_coord_le y 2 1).trans hy_log_le
      have h1z1_ne : 1 - z₁ ≠ 0 := sub_ne_zero.mpr hz1_ne1.symm
      have h1z1_h : Height.logHeight₁ (1 - z₁) ≤ 1025 * d := by
        linarith [logHeight₁_one_sub_le z₁]
      let w : K := z₀ / (1 - z₁)
      have hw0 : w ≠ 0 := div_ne_zero hz0 h1z1_ne
      have h1w_eq : 1 - w = (1 - z₀ - z₁) / (1 - z₁) := by
        dsimp only [w]
        field_simp [h1z1_ne]
        ring
      have h1z0z1_ne : 1 - z₀ - z₁ ≠ 0 := by
        intro h0
        exact hsum1 (by linear_combination -h0)
      have hw1 : w ≠ 1 := by
        intro hw
        exact div_ne_zero h1z0z1_ne h1z1_ne (by rw [← h1w_eq, hw, sub_self])
      let T' := T ∪ elemFinSupport (1 - z₁)
      have hT' : ∀ v : NumberField.FinitePlace K, (v w ≠ 1 ∨ v (1 - w) ≠ 1) → v ∈ T' := by
        intro v hv
        by_contra hnot_mem
        have hvT : v ∉ T := fun hm => hnot_mem (Finset.mem_union_left _ hm)
        have hvS : v ∉ elemFinSupport (1 - z₁) := fun hm => hnot_mem (Finset.mem_union_right _ hm)
        have hv_1z1 : v (1 - z₁) = 1 := by
          by_contra hne
          exact hvS (mem_elemFinSupport_of_ne_one h1z1_ne hne)
        have hv_z0 : v z₀ = 1 := hout0 v hvT
        have hv_rem : v (1 - z₀ - z₁) = 1 := by
          by_contra hne
          exact hvT (hT v (Or.inr (Or.inr hne)))
        have hvw : v w = 1 := by dsimp only [w]; rw [map_div₀, hv_z0, hv_1z1, div_one]
        have hv1w : v (1 - w) = 1 := by rw [h1w_eq, map_div₀, hv_rem, hv_1z1, div_one]
        rcases hv with h | h
        · exact h hvw
        · exact h hv1w
      have hw_aff := h3_step hw0 hw1 T' hT'
      rw [affineHeight_pair_one, div_le_iff₀ hd_pos] at hw_aff
      have hT'_sum :
          (∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
            (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) + 2050 * d := by
        have h1 := sum_union_log_absNorm_le T (elemFinSupport (1 - z₁))
        have h2 := sum_elemFinSupport_le (1 - z₁)
        linarith
      have hw_h : Height.logHeight₁ w ≤ d * B₂ * (Δ + 2050 * d) := by
        have hsum_le : 1 + Real.log |(NumberField.discr K : ℝ)| +
            (∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ Δ + 2050 * d := by
          dsimp only [Δ]; linarith
        calc
          Height.logHeight₁ w
            ≤ B₂ * (1 + Real.log |(NumberField.discr K : ℝ)| +
                ∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) * d := hw_aff
          _ ≤ B₂ * (Δ + 2050 * d) * d :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by linarith)) hd_pos.le
          _ = d * B₂ * (Δ + 2050 * d) := by ring
      have hz0_eq : z₀ = (1 - z₁) * w := by dsimp only [w]; field_simp [h1z1_ne]
      have hz0_h : Height.logHeight₁ z₀ ≤ 1025 * d + Height.logHeight₁ w := by
        rw [hz0_eq]
        linarith [Height.logHeight₁_mul_le (1 - z₁) w]
      have hex1 : 0 ≤ d * B₂ * Δ := mul_nonneg (mul_nonneg hd_pos.le (by linarith)) (by linarith)
      have hex2 : 0 ≤ d * B₂ * d := mul_nonneg (mul_nonneg hd_pos.le (by linarith)) hd_pos.le
      linarith
    · by_cases hy2 : y 2 = 0
      · -- Subcase 3: y 0 ≠ 0, y 1 ≠ 0, y 2 = 0; z₁ = α z₀ with α = -y 0 / y 1, w = (1 + α) z₀ = z₀ + z₁
        let α : K := -y 0 / y 1
        have hα_h : Height.logHeight₁ α ≤ 1024 * d :=
          (logHeight₁_neg_div_coord_le y 0 1).trans hy_log_le
        have hz1_eq : z₁ = α * z₀ := by
          dsimp only [α]
          field_simp [hy1]
          linear_combination hy_eq - hy2
        have h1α_mul : (1 + α) * z₀ = z₀ + z₁ := by rw [hz1_eq]; ring
        have h1α_ne : 1 + α ≠ 0 := by
          intro h0
          apply hsum0
          rw [← h1α_mul, h0, zero_mul]
        have h1α_h : Height.logHeight₁ (1 + α) ≤ 1025 * d := by
          linarith [logHeight₁_one_add_le α]
        let w : K := z₀ + z₁
        have hw0 : w ≠ 0 := hsum0
        have hw1 : w ≠ 1 := hsum1
        let T' := T ∪ elemFinSupport (1 + α)
        have hT' : ∀ v : NumberField.FinitePlace K, (v w ≠ 1 ∨ v (1 - w) ≠ 1) → v ∈ T' := by
          intro v hv
          by_contra hnot_mem
          have hvT : v ∉ T := fun hm => hnot_mem (Finset.mem_union_left _ hm)
          have hvS : v ∉ elemFinSupport (1 + α) := fun hm => hnot_mem (Finset.mem_union_right _ hm)
          have hv_1α : v (1 + α) = 1 := by
            by_contra hne
            exact hvS (mem_elemFinSupport_of_ne_one h1α_ne hne)
          have hv_z0 : v z₀ = 1 := hout0 v hvT
          have hvw : v w = 1 := by
            dsimp only [w]
            rw [← h1α_mul, map_mul, hv_1α, hv_z0, mul_one]
          have hv1w : v (1 - w) = 1 := by
            dsimp only [w]
            rw [show 1 - (z₀ + z₁) = 1 - z₀ - z₁ by ring]
            by_contra hne
            exact hvT (hT v (Or.inr (Or.inr hne)))
          rcases hv with h | h
          · exact h hvw
          · exact h hv1w
        have hw_aff := h3_step hw0 hw1 T' hT'
        rw [affineHeight_pair_one, div_le_iff₀ hd_pos] at hw_aff
        have hT'_sum :
            (∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
              (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) + 2050 * d := by
          have h1 := sum_union_log_absNorm_le T (elemFinSupport (1 + α))
          have h2 := sum_elemFinSupport_le (1 + α)
          linarith
        have hw_h : Height.logHeight₁ w ≤ d * B₂ * (Δ + 2050 * d) := by
          have hsum_le : 1 + Real.log |(NumberField.discr K : ℝ)| +
              (∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ Δ + 2050 * d := by
            dsimp only [Δ]; linarith
          calc
            Height.logHeight₁ w
              ≤ B₂ * (1 + Real.log |(NumberField.discr K : ℝ)| +
                  ∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) * d := hw_aff
            _ ≤ B₂ * (Δ + 2050 * d) * d :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by linarith)) hd_pos.le
            _ = d * B₂ * (Δ + 2050 * d) := by ring
        have hz0_eq : z₀ = w * (1 + α)⁻¹ := by
          dsimp only [w]
          rw [← h1α_mul]
          field_simp [h1α_ne]
        have hz0_h : Height.logHeight₁ z₀ ≤ Height.logHeight₁ w + 1025 * d := by
          rw [hz0_eq]
          have hm := Height.logHeight₁_mul_le w (1 + α)⁻¹
          rw [Height.logHeight₁_inv] at hm
          linarith
        have hz1_h : Height.logHeight₁ z₁ ≤ 1024 * d + Height.logHeight₁ z₀ := by
          rw [hz1_eq]
          linarith [Height.logHeight₁_mul_le α z₀]
        have hex2 : 0 ≤ d * B₂ * d := mul_nonneg (mul_nonneg hd_pos.le (by linarith)) hd_pos.le
        linarith
      · -- Subcase 4: y 0 ≠ 0, y 1 ≠ 0, y 2 ≠ 0; z₁ = α z₀ + β, w = -(α / β) z₀, 1 - w = z₁ / β
        let α : K := -y 0 / y 1
        let β : K := -y 2 / y 1
        have hα_ne : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr hy0) hy1
        have hβ_ne : β ≠ 0 := div_ne_zero (neg_ne_zero.mpr hy2) hy1
        have hα_h : Height.logHeight₁ α ≤ 1024 * d :=
          (logHeight₁_neg_div_coord_le y 0 1).trans hy_log_le
        have hβ_h : Height.logHeight₁ β ≤ 1024 * d :=
          (logHeight₁_neg_div_coord_le y 2 1).trans hy_log_le
        have hz1_eq : z₁ = α * z₀ + β := by
          dsimp only [α, β]
          field_simp [hy1]
          linear_combination hy_eq
        let w : K := -(α / β) * z₀
        have hw0 : w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hα_ne hβ_ne)) hz0
        have h1w_eq : 1 - w = z₁ / β := by
          dsimp only [w]
          rw [hz1_eq]
          field_simp [hβ_ne]
          ring
        have hw1 : w ≠ 1 := by
          intro hw
          exact div_ne_zero hz1 hβ_ne (by rw [← h1w_eq, hw, sub_self])
        let T' := (T ∪ elemFinSupport α) ∪ elemFinSupport β
        have hT' : ∀ v : NumberField.FinitePlace K, (v w ≠ 1 ∨ v (1 - w) ≠ 1) → v ∈ T' := by
          intro v hv
          by_contra hnot_mem
          have hvTα : v ∉ T ∪ elemFinSupport α := fun hm => hnot_mem (Finset.mem_union_left _ hm)
          have hvβ : v ∉ elemFinSupport β := fun hm => hnot_mem (Finset.mem_union_right _ hm)
          have hvT : v ∉ T := fun hm => hvTα (Finset.mem_union_left _ hm)
          have hvα : v ∉ elemFinSupport α := fun hm => hvTα (Finset.mem_union_right _ hm)
          have hv_α1 : v α = 1 := by
            by_contra hne
            exact hvα (mem_elemFinSupport_of_ne_one hα_ne hne)
          have hv_β1 : v β = 1 := by
            by_contra hne
            exact hvβ (mem_elemFinSupport_of_ne_one hβ_ne hne)
          have hv_z0 : v z₀ = 1 := hout0 v hvT
          have hv_z1 : v z₁ = 1 := hout1 v hvT
          have hvw : v w = 1 := by
            dsimp only [w]
            rw [map_mul, map_neg_eq_map, map_div₀, hv_α1, hv_β1, hv_z0, div_one, mul_one]
          have hv1w : v (1 - w) = 1 := by
            rw [h1w_eq, map_div₀, hv_z1, hv_β1, div_one]
          rcases hv with h | h
          · exact h hvw
          · exact h hv1w
        have hw_aff := h3_step hw0 hw1 T' hT'
        rw [affineHeight_pair_one, div_le_iff₀ hd_pos] at hw_aff
        have hT'_sum :
            (∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
              (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) + 4096 * d := by
          have h1 := sum_union_log_absNorm_le (T ∪ elemFinSupport α) (elemFinSupport β)
          have h2 := sum_union_log_absNorm_le T (elemFinSupport α)
          have h3 := sum_elemFinSupport_le α
          have h4 := sum_elemFinSupport_le β
          linarith
        have hw_h : Height.logHeight₁ w ≤ d * B₂ * (Δ + 4096 * d) := by
          have hsum_le : 1 + Real.log |(NumberField.discr K : ℝ)| +
              (∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ Δ + 4096 * d := by
            dsimp only [Δ]; linarith
          calc
            Height.logHeight₁ w
              ≤ B₂ * (1 + Real.log |(NumberField.discr K : ℝ)| +
                  ∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) * d := hw_aff
            _ ≤ B₂ * (Δ + 4096 * d) * d :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by linarith)) hd_pos.le
            _ = d * B₂ * (Δ + 4096 * d) := by ring
        have hz0_eq : z₀ = -(β * α⁻¹) * w := by
          dsimp only [w]
          field_simp [hα_ne, hβ_ne]
        have hz0_h : Height.logHeight₁ z₀ ≤ 2048 * d + Height.logHeight₁ w := by
          rw [hz0_eq]
          have hm1 := Height.logHeight₁_mul_le (-(β * α⁻¹)) w
          rw [Height.logHeight₁_neg] at hm1
          have hm2 := Height.logHeight₁_mul_le β α⁻¹
          rw [Height.logHeight₁_inv] at hm2
          linarith
        have hz1_w : z₁ = β * (1 - w) := by
          rw [h1w_eq]
          field_simp [hβ_ne]
        have hz1_h : Height.logHeight₁ z₁ ≤ 1025 * d + Height.logHeight₁ w := by
          rw [hz1_w]
          have hm1 := Height.logHeight₁_mul_le β (1 - w)
          have hm2 := logHeight₁_one_sub_le w
          dsimp only [d] at *
          linarith
        linarith

/-! ## Section 4: Unconditional Deduction `EffectiveSubspace.Statement → FueterPolyaExplicit.Statement` -/

private lemma log_three_le_two : Real.log 3 ≤ 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have hsq : (2 : ℝ) ^ (2 : ℕ) ≤ (Real.exp 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    linarith
  calc
    Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3
    _ = 2 := Real.log_exp 2

private lemma one_lt_two_mul_log_two' : (1 : ℝ) < 2 * Real.log 2 := by
  have h1 : (2 : ℝ) / 3 ≤ Real.exp (-(1 : ℝ) / 3) := by
    have := Real.add_one_le_exp (-(1 : ℝ) / 3)
    linarith
  have hcube : ((2 : ℝ) / 3) ^ (3 : ℕ) ≤ (Real.exp (-(1 : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 3
  rw [← Real.exp_nat_mul] at hcube
  change ((2 : ℝ) / 3) ^ 3 ≤ Real.exp ((3 : ℝ) * (-(1 : ℝ) / 3)) at hcube
  rw [show (3 : ℝ) * (-(1 : ℝ) / 3) = -1 by ring, Real.exp_neg] at hcube
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt4 : Real.exp 1 < 4 := by
    have h8 : (8 : ℝ) / 27 * Real.exp 1 ≤ 1 := by
      calc
        (8 : ℝ) / 27 * Real.exp 1 = ((2 : ℝ) / 3) ^ 3 * Real.exp 1 := by norm_num
        _ ≤ (Real.exp 1)⁻¹ * Real.exp 1 := mul_le_mul_of_nonneg_right hcube hexp_pos.le
        _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
    linarith
  have hlog : Real.log (Real.exp 1) < Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
    refine Real.log_lt_log hexp_pos ?_
    norm_num
    exact hexp_lt4
  rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog

private lemma logHeight_quad_neg_one_le (a b c : ℚ) :
    Height.logHeight ![a, b, c, (-1 : ℚ)] ≤
      Height.logHeight₁ a + Height.logHeight₁ b + Height.logHeight₁ c := by
  let u : Fin 3 → ℚ := ![-a, -b, 1]
  let v : Fin 2 → ℚ := ![c, -1]
  have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [v]⟩
  let idx : Fin 4 → Fin 3 × Fin 2 := ![(0, 1), (1, 1), (2, 0), (2, 1)]
  have hcomp : (![a, b, c, (-1 : ℚ)] : Fin 4 → ℚ) =
      (fun p : Fin 3 × Fin 2 => u p.1 * v p.2) ∘ idx := by
    ext i
    fin_cases i <;> simp [u, v, idx]
  rw [hcomp]
  have hv_eq : Height.logHeight v = Height.logHeight₁ c := by
    have hv_smul : v = (-1 : ℚ) • ![(-c), (1 : ℚ)] := by
      ext j
      fin_cases j <;> simp [v]
    rw [hv_smul, Height.logHeight_smul_eq_logHeight _ (by norm_num : (-1 : ℚ) ≠ 0),
      ← Height.logHeight₁_eq_logHeight (-c), Height.logHeight₁_neg]
  calc
    Height.logHeight ((fun p : Fin 3 × Fin 2 => u p.1 * v p.2) ∘ idx)
      ≤ Height.logHeight (fun p : Fin 3 × Fin 2 => u p.1 * v p.2) :=
        Height.logHeight_comp_le idx _
    _ = Height.logHeight u + Height.logHeight v :=
        Height.logHeight_fun_mul_eq (triple_one_ne_zero (-a) (-b)) hv_ne
    _ ≤ (Height.logHeight₁ (-a) + Height.logHeight₁ (-b)) + Height.logHeight₁ c := by
        rw [hv_eq]
        linarith [logHeight_triple_one_le_add (-a) (-b)]
    _ = Height.logHeight₁ a + Height.logHeight₁ b + Height.logHeight₁ c := by
        rw [Height.logHeight₁_neg, Height.logHeight₁_neg]

private lemma singleBound_mono_r_R {r₁ R₁ r₂ R₂ d t : ℕ}
    (hr : r₁ ≤ r₂) (hR : R₁ ≤ R₂) :
    singleBound r₁ R₁ d t ≤ singleBound r₂ R₂ d t := by
  rw [singleBound, singleBound]
  have hbase_le : 16 * (r₁ + R₁ + 1) ≤ 16 * (r₂ + R₂ + 1) := by omega
  have hbase_pos : 1 ≤ 16 * (r₂ + R₂ + 1) := by omega
  have hexp_le : 3 * r₁ + 70 ≤ 3 * r₂ + 70 := by omega
  have hpow : (16 * (r₁ + R₁ + 1)) ^ (3 * r₁ + 70) ≤ (16 * (r₂ + R₂ + 1)) ^ (3 * r₂ + 70) :=
    (Nat.pow_le_pow_left hbase_le _).trans (Nat.pow_le_pow_right hbase_pos hexp_le)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hpow)

private lemma singleBound_le_double_exp_of_bounds {r R d t e₁ e₂ e₃ e : ℕ}
    (h1 : 16 * (r + R + 1) ≤ 2 ^ e₁)
    (h2 : 3 * r + 70 ≤ e₂)
    (h3 : (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7 ≤ 2 ^ e₃)
    (he : e₁ * e₂ + e₃ ≤ e) :
    singleBound r R d t ≤ 2 ^ (2 ^ e) := by
  rw [singleBound]
  have hp1 : (16 * (r + R + 1)) ^ (3 * r + 70) ≤ 2 ^ (e₁ * e₂) := by
    calc
      (16 * (r + R + 1)) ^ (3 * r + 70)
        ≤ (2 ^ e₁) ^ (3 * r + 70) := Nat.pow_le_pow_left h1 _
      _ ≤ (2 ^ e₁) ^ e₂ := Nat.pow_le_pow_right Nat.one_le_two_pow h2
      _ = 2 ^ (e₁ * e₂) := (Nat.pow_mul 2 e₁ e₂).symm
  have hmul :
      (16 * (r + R + 1)) ^ (3 * r + 70) *
        ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7) ≤ 2 ^ e := by
    calc
      _ ≤ 2 ^ (e₁ * e₂) * 2 ^ e₃ := Nat.mul_le_mul hp1 h3
      _ = 2 ^ (e₁ * e₂ + e₃) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  exact Nat.pow_le_pow_right (by decide) hmul

private lemma linear_comb_le_double_exp {B₁ B₂ e e' : ℕ}
    (he20 : 20 ≤ e) (he' : e + 1 ≤ e')
    (hB1 : B₁ ≤ 2 ^ (2 ^ e)) (hB2 : B₂ ≤ B₁) :
    8 + 72 * (B₁ + 8200 * B₂) ≤ 2 ^ (2 ^ e') := by
  have hlin : ∀ M : ℕ, 20 ≤ M → 8 + 72 * (2 ^ M + 8200 * 2 ^ M) ≤ 2 ^ (2 * M) := fun M hM => by
    have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have hcomb : 8 + 72 * (2 ^ M + 8200 * 2 ^ M) ≤ 2 ^ 20 * 2 ^ M := by
      have hc1 : 8 + 72 * (2 ^ M + 8200 * 2 ^ M) = 8 + 590472 * 2 ^ M := by ring
      have hc2 : 8 ≤ 8 * 2 ^ M := by
        calc
          8 = 8 * 1 := (mul_one 8).symm
          _ ≤ 8 * 2 ^ M := Nat.mul_le_mul_left 8 h1
      have hc3 : 8 + 590472 * 2 ^ M ≤ (8 + 590472) * 2 ^ M := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right hc2 _
      have hc4 : 8 + 590472 ≤ 2 ^ 20 := by decide
      exact hc1 ▸ (hc3.trans (Nat.mul_le_mul_right _ hc4))
    rw [← Nat.pow_add] at hcomb
    have hexp : 20 + M ≤ 2 * M := by omega
    exact hcomb.trans (Nat.pow_le_pow_right (by decide) hexp)
  have hstep1 : 8 + 72 * (B₁ + 8200 * B₂) ≤ 8 + 72 * (2 ^ (2 ^ e) + 8200 * 2 ^ (2 ^ e)) :=
    Nat.add_le_add_left
      (Nat.mul_le_mul_left 72
        (Nat.add_le_add hB1 (Nat.mul_le_mul_left 8200 (hB2.trans hB1)))) 8
  have hM20 : 20 ≤ 2 ^ e := he20.trans Nat.lt_two_pow_self.le
  have h2M : 2 * 2 ^ e ≤ 2 ^ e' := by
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) he'
  exact hstep1.trans ((hlin (2 ^ e) hM20).trans (Nat.pow_le_pow_right (by decide) h2M))

private lemma rational_threshold_le_double_exp_568 :
    8 + 72 * (singleBound 3 4 1 0 + 8200 * singleBound 2 3 1 0) ≤ 2 ^ (2 ^ 568) :=
  linear_comb_le_double_exp (e := 567) (by decide) (by decide)
    (singleBound_le_double_exp_of_bounds (e₁ := 7) (e₂ := 79) (e₃ := 14)
      (by decide) (by decide) (by decide) (by decide))
    (singleBound_mono_r_R (by decide) (by decide))

private lemma double_exp_lt_iter_three_of_lt {m k z : ℕ}
    (hmk : m < 2 ^ k) (hkz : k ≤ z) :
    2 ^ (2 ^ m) < (fun x : ℕ => 2 ^ x)^[3] z := by
  have h1 : m < 2 ^ z := lt_of_lt_of_le hmk (Nat.pow_le_pow_right (by decide) hkz)
  have h2 : 2 ^ m < 2 ^ (2 ^ z) := Nat.pow_lt_pow_right (by decide) h1
  have h3 : 2 ^ (2 ^ m) < 2 ^ (2 ^ (2 ^ z)) := Nat.pow_lt_pow_right (by decide) h2
  have hiter3 : (fun x : ℕ => 2 ^ x)^[3] z = 2 ^ (2 ^ (2 ^ z)) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rwa [hiter3]

private lemma double_exp_568_lt_iter_three_421 :
    2 ^ (2 ^ 568) < (fun x : ℕ => 2 ^ x)^[3] 421 :=
  double_exp_lt_iter_three_of_lt (k := 10) (by decide) (by decide)

private lemma three_le_double_exp_of_pos {e : ℕ} (he : 1 ≤ e) : 3 ≤ 2 ^ (2 ^ e) :=
  (by decide : 3 ≤ 2 ^ 2).trans
    (Nat.pow_le_pow_right (by decide)
      ((by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) he)))

/-- Helper bounding `Height.logHeight u'` for any 4-tuple `u' : Fin 4 → ℚ` with `∑ i, u' i = 0`,
all six 2-term subsums nonzero, and `v (u' i) = 1` outside `T` whenever `u' i ≠ 0`. -/
private lemma fourTerm_rat_tuple_logHeight_le
    (hSub : EffectiveSubspaceStatement) (u' : Fin 4 → ℚ)
    (hsum : ∑ i : Fin 4, u' i = 0)
    (hsub : ∀ i j : Fin 4, i ≠ j → u' i + u' j ≠ 0)
    (T : Finset (NumberField.FinitePlace ℚ))
    (hunit : ∀ v : NumberField.FinitePlace ℚ, v ∉ T → ∀ i : Fin 4, u' i ≠ 0 → v (u' i) = 1) :
    Height.logHeight u' ≤
      2 + 4 * ((singleBound 3 4 1 0 : ℝ) + 8200 * (singleBound 2 3 1 0 : ℝ)) *
        (1 + ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
  have hfin_rat : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hdiscr_rat : Real.log |(NumberField.discr ℚ : ℝ)| = 0 := by
    rw [NumberField.discr_rat]
    simp
  set S : ℝ := 1 + ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hS_nn : 0 ≤ S := by
    dsimp only [S]
    linarith [sum_log_absNorm_nonneg T]
  have h3_rat :
      ∀ {z : ℚ} (hz0 : z ≠ 0) (hz1 : z ≠ 1),
        (∀ v : NumberField.FinitePlace ℚ, (v z ≠ 1 ∨ v (1 - z) ≠ 1) → v ∈ T) →
        affineHeight ![z, (1 : ℚ)] ≤
          (singleBound 2 3 (Module.finrank ℚ ℚ) 0 : ℝ) *
            (1 + Real.log |(NumberField.discr ℚ : ℝ)| +
              ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
    fun hz0 hz1 hTz => effectiveSubspace_threeTerm_height_le_of_mem hSub ℚ hz0 hz1 T hTz
  have h4_rat :
      ∀ {z₀ z₁ : ℚ} (hz0 : z₀ ≠ 0) (hz1 : z₁ ≠ 0) (hsum1 : z₀ + z₁ ≠ 1)
        (hz0_ne1 : z₀ ≠ 1) (hz1_ne1 : z₁ ≠ 1) (hsum0 : z₀ + z₁ ≠ 0),
        (∀ v : NumberField.FinitePlace ℚ,
          (v z₀ ≠ 1 ∨ v z₁ ≠ 1 ∨ v (1 - z₀ - z₁) ≠ 1) → v ∈ T) →
        affineHeight ![z₀, z₁, (1 : ℚ)] ≤
          ((singleBound 3 4 (Module.finrank ℚ ℚ) 0 : ℝ) +
            8200 * (Module.finrank ℚ ℚ : ℝ) * (singleBound 2 3 (Module.finrank ℚ ℚ) 0 : ℝ)) *
            (1 + Real.log |(NumberField.discr ℚ : ℝ)| +
              ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
    fun hz0 hz1 hsum1 hz0_ne1 hz1_ne1 hsum0 hT4 =>
      effectiveSubspace_implies_numberField_fourTerm_weak_abc
        hSub ℚ hz0 hz1 hsum1 hz0_ne1 hz1_ne1 hsum0 T hT4
  rw [hfin_rat] at h3_rat h4_rat
  have hB2_nn : 0 ≤ (singleBound 2 3 1 0 : ℝ) := Nat.cast_nonneg _
  have hB3_nn : 0 ≤ (singleBound 3 4 1 0 : ℝ) := Nat.cast_nonneg _
  revert h3_rat h4_rat hB2_nn hB3_nn
  generalize (singleBound 2 3 1 0 : ℝ) = B₂
  generalize (singleBound 3 4 1 0 : ℝ) = B₃
  intro h3_rat h4_rat hB2_nn hB3_nn
  -- Helper for 3-term reduction when one coordinate u' k = 0 and the remaining three (a, d, b) sum to 0
  have hthree :
      ∀ (k a d b : Fin 4),
        u' k = 0 → a ≠ b → d ≠ b → a ≠ d → a ≠ k → d ≠ k → b ≠ k →
        u' a + u' d + u' b = 0 →
        ({k, a, d, b} : Finset (Fin 4)) = Finset.univ →
        Height.logHeight u' ≤ 2 + 4 * (B₃ + 8200 * B₂) * S := by
    intro k a d b huk hab hdb had hak hdk hbk hsum3 hcov
    have hua : u' a ≠ 0 := by
      intro h0
      exact hsub a k hak (by rw [h0, huk, add_zero])
    have hud : u' d ≠ 0 := by
      intro h0
      exact hsub d k hdk (by rw [h0, huk, add_zero])
    have hub : u' b ≠ 0 := by
      intro h0
      exact hsub b k hbk (by rw [h0, huk, add_zero])
    have hnb : -u' b ≠ 0 := neg_ne_zero.mpr hub
    let z : ℚ := u' a / (-u' b)
    have hz0 : z ≠ 0 := div_ne_zero hua hnb
    have h1z_eq : 1 - z = u' d / (-u' b) := by
      dsimp only [z]
      field_simp [hnb]
      linear_combination hsum3
    have hz1 : z ≠ 1 := by
      intro hz
      exact div_ne_zero hud hnb (by rw [← h1z_eq, hz, sub_self])
    have hTz : ∀ v : NumberField.FinitePlace ℚ, (v z ≠ 1 ∨ v (1 - z) ≠ 1) → v ∈ T := by
      intro v hv
      by_contra hvT
      have hva := hunit v hvT a hua
      have hvd := hunit v hvT d hud
      have hvb := hunit v hvT b hub
      have hvz : v z = 1 := by
        dsimp only [z]; rw [map_div₀, map_neg_eq_map, hva, hvb, div_one]
      have hv1z : v (1 - z) = 1 := by
        rw [h1z_eq, map_div₀, map_neg_eq_map, hvd, hvb, div_one]
      rcases hv with h | h
      · exact h hvz
      · exact h hv1z
    have haff := h3_rat hz0 hz1 hTz
    rw [affineHeight_pair_one, hfin_rat, hdiscr_rat, Nat.cast_one, div_one, add_zero] at haff
    change Height.logHeight₁ z ≤ B₂ * S at haff
    have h1z_h : Height.logHeight₁ (1 - z) ≤ 1 + Height.logHeight₁ z := by
      have h := logHeight₁_one_sub_le z
      rwa [hfin_rat, Nat.cast_one] at h
    -- Express u' via (-u' b) • ![0, z, 1 - z, -1] composed with an index map
    let idx : Fin 4 → Fin 4 := fun i =>
      if i = k then 0 else if i = a then 1 else if i = d then 2 else 3
    have hu_eq : u' = (-u' b) • (![0, z, 1 - z, (-1 : ℚ)] ∘ idx) := by
      ext i
      have hmem : i ∈ ({k, a, d, b} : Finset (Fin 4)) := by rw [hcov]; exact Finset.mem_univ i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hik | hia | hid | hib
      · rw [hik]; simp [idx, huk]
      · rw [hia]; simp [idx, hak, z, mul_div_cancel₀ _ hnb]
      · rw [hid]; simp [idx, hdk, had.symm, h1z_eq, mul_div_cancel₀ _ hnb]
      · rw [hib]; simp [idx, hbk, hab.symm, hdb.symm]
    rw [hu_eq, Height.logHeight_smul_eq_logHeight _ hnb]
    have hquad := (Height.logHeight_comp_le idx ![0, z, 1 - z, (-1 : ℚ)]).trans
      (logHeight_quad_neg_one_le 0 z (1 - z))
    rw [Height.logHeight₁_zero, zero_add] at hquad
    have hB3S : 0 ≤ B₃ * S := mul_nonneg hB3_nn hS_nn
    have hB2S : 0 ≤ B₂ * S := mul_nonneg hB2_nn hS_nn
    linarith
  by_cases hu0 : u' 0 = 0
  · refine hthree 0 1 2 3 hu0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
    simp only [Fin.sum_univ_four] at hsum
    linarith
  · by_cases hu1 : u' 1 = 0
    · refine hthree 1 0 2 3 hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
      simp only [Fin.sum_univ_four] at hsum
      linarith
    · by_cases hu2 : u' 2 = 0
      · refine hthree 2 0 1 3 hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
        simp only [Fin.sum_univ_four] at hsum
        linarith
      · by_cases hu3 : u' 3 = 0
        · refine hthree 3 0 1 2 hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
          simp only [Fin.sum_univ_four] at hsum
          linarith
        · -- Genuine 4-term case: all four coordinates u' 0, u' 1, u' 2, u' 3 are nonzero!
          have hnb : -u' 3 ≠ 0 := neg_ne_zero.mpr hu3
          let z₀ : ℚ := u' 0 / (-u' 3)
          let z₁ : ℚ := u' 1 / (-u' 3)
          have hz0 : z₀ ≠ 0 := div_ne_zero hu0 hnb
          have hz1 : z₁ ≠ 0 := div_ne_zero hu1 hnb
          have hrem_eq : 1 - z₀ - z₁ = u' 2 / (-u' 3) := by
            dsimp only [z₀, z₁]
            field_simp [hnb]
            simp only [Fin.sum_univ_four] at hsum
            linear_combination hsum
          have hsum1 : z₀ + z₁ ≠ 1 := by
            intro h1
            exact div_ne_zero hu2 hnb (by rw [← hrem_eq]; linear_combination -h1)
          have hz0_ne1 : z₀ ≠ 1 := by
            intro h1
            have : u' 0 = -u' 3 := (div_eq_one_iff_eq hnb).mp h1
            exact hsub 0 3 (by decide) (by linarith)
          have hz1_ne1 : z₁ ≠ 1 := by
            intro h1
            have : u' 1 = -u' 3 := (div_eq_one_iff_eq hnb).mp h1
            exact hsub 1 3 (by decide) (by linarith)
          have hsum0 : z₀ + z₁ ≠ 0 := by
            intro h0
            have : (u' 0 + u' 1) / (-u' 3) = 0 := by
              dsimp only [z₀, z₁] at h0
              rwa [← add_div] at h0
            exact div_ne_zero (hsub 0 1 (by decide)) hnb this
          have hT4 : ∀ v : NumberField.FinitePlace ℚ,
              (v z₀ ≠ 1 ∨ v z₁ ≠ 1 ∨ v (1 - z₀ - z₁) ≠ 1) → v ∈ T := by
            intro v hv
            by_contra hvT
            have hv0 := hunit v hvT 0 hu0
            have hv1 := hunit v hvT 1 hu1
            have hv2 := hunit v hvT 2 hu2
            have hv3 := hunit v hvT 3 hu3
            have hvz0 : v z₀ = 1 := by
              dsimp only [z₀]; rw [map_div₀, map_neg_eq_map, hv0, hv3, div_one]
            have hvz1 : v z₁ = 1 := by
              dsimp only [z₁]; rw [map_div₀, map_neg_eq_map, hv1, hv3, div_one]
            have hvrem : v (1 - z₀ - z₁) = 1 := by
              rw [hrem_eq, map_div₀, map_neg_eq_map, hv2, hv3, div_one]
            rcases hv with h | h | h
            · exact h hvz0
            · exact h hvz1
            · exact h hvrem
          have haff := h4_rat hz0 hz1 hsum1 hz0_ne1 hz1_ne1 hsum0 hT4
          rw [affineHeight_eq_logHeight_div (triple_one_ne_zero z₀ z₁),
            hfin_rat, hdiscr_rat, Nat.cast_one, div_one, add_zero] at haff
          have h1 : 8200 * (1 : ℝ) * B₂ = 8200 * B₂ := by ring
          rw [h1] at haff
          change Height.logHeight ![z₀, z₁, (1 : ℚ)] ≤ (B₃ + 8200 * B₂) * S at haff
          have hz0_le : Height.logHeight₁ z₀ ≤ Height.logHeight ![z₀, z₁, (1 : ℚ)] := by
            rw [Height.logHeight₁_eq_logHeight]
            have hcomp : (![z₀, (1 : ℚ)] : Fin 2 → ℚ) = ![z₀, z₁, (1 : ℚ)] ∘ ![(0 : Fin 3), 2] := by
              ext j; fin_cases j <;> rfl
            rw [hcomp]
            exact Height.logHeight_comp_le ![(0 : Fin 3), 2] ![z₀, z₁, (1 : ℚ)]
          have hz1_le : Height.logHeight₁ z₁ ≤ Height.logHeight ![z₀, z₁, (1 : ℚ)] := by
            have hcomp : (![z₁, (1 : ℚ)] : Fin 2 → ℚ) = ![z₀, z₁, (1 : ℚ)] ∘ ![(1 : Fin 3), 2] := by
              ext j; fin_cases j <;> rfl
            calc
              Height.logHeight₁ z₁ = Height.logHeight (![z₁, (1 : ℚ)] : Fin 2 → ℚ) :=
                Height.logHeight₁_eq_logHeight z₁
              _ = Height.logHeight (![z₀, z₁, (1 : ℚ)] ∘ ![(1 : Fin 3), 2]) :=
                congr_arg Height.logHeight hcomp
              _ ≤ Height.logHeight ![z₀, z₁, (1 : ℚ)] :=
                Height.logHeight_comp_le ![(1 : Fin 3), 2] ![z₀, z₁, (1 : ℚ)]
          have hrem_le : Height.logHeight₁ (1 - z₀ - z₁) ≤ 2 + Height.logHeight₁ z₀ + Height.logHeight₁ z₁ := by
            have ha := Height.logHeight₁_sub_le (1 - z₀) z₁
            have hb := logHeight₁_one_sub_le z₀
            rw [NumberField.totalWeight_eq_finrank] at ha
            rw [hfin_rat, Nat.cast_one] at ha hb
            linarith [log_two_le_one]
          have hu_smul : u' = (-u' 3) • ![z₀, z₁, 1 - z₀ - z₁, (-1 : ℚ)] := by
            ext i
            fin_cases i
            · simp [z₀, mul_div_cancel₀ _ hnb]
            · simp [z₁, mul_div_cancel₀ _ hnb]
            · simp [hrem_eq, mul_div_cancel₀ _ hnb]
            · simp
          rw [hu_smul, Height.logHeight_smul_eq_logHeight _ hnb]
          have hquad := logHeight_quad_neg_one_le z₀ z₁ (1 - z₀ - z₁)
          linarith

/-- **Sharp Double-Exponential Rational Injectivity Bound From `EffectiveSubspace.Statement`**:
Assuming `EffectiveSubspaceStatement`, for every odd `n > 2 ^ (2 ^ 568)`, `(x, y) ↦ x ^ n + 3 * y ^ n`
is injective on `ℚ × ℚ`. -/
theorem effectiveSubspace_implies_injective_above_double_exp
    (hSub : EffectiveSubspaceStatement) :
    ∀ n : ℕ, Odd n → 2 ^ (2 ^ 568) < n →
      Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n := by
  intro n hodd hn p q heq
  by_contra hpq
  have hn3 : 3 ≤ n :=
    (three_le_double_exp_of_pos (e := 568) (by decide)).trans hn.le
  have hn_ne_zero : n ≠ 0 := fun h0 => by rw [h0] at hn3; exact (by decide : ¬ 3 ≤ 0) hn3
  have hthresh : 8 + 72 * (singleBound 3 4 1 0 + 8200 * singleBound 2 3 1 0) ≤ 2 ^ (2 ^ 568) :=
    rational_threshold_le_double_exp_568
  have hrat_bound :
      ∀ (u' : Fin 4 → ℚ),
        ∑ i : Fin 4, u' i = 0 →
        (∀ i j : Fin 4, i ≠ j → u' i + u' j ≠ 0) →
        ∀ (T : Finset (NumberField.FinitePlace ℚ)),
          (∀ v : NumberField.FinitePlace ℚ, v ∉ T → ∀ i : Fin 4, u' i ≠ 0 → v (u' i) = 1) →
          Height.logHeight u' ≤
            2 + 4 * (((singleBound 3 4 1 0 + 8200 * singleBound 2 3 1 0 : ℕ) : ℝ)) *
              (1 + ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
    intro u' hs hsb T hu
    have h := fourTerm_rat_tuple_logHeight_le hSub u' hs hsb T hu
    have hcast :
        ((singleBound 3 4 1 0 : ℝ) + 8200 * (singleBound 2 3 1 0 : ℝ)) =
          ((singleBound 3 4 1 0 + 8200 * singleBound 2 3 1 0 : ℕ) : ℝ) := by
      push_cast; rfl
    rwa [hcast] at h
  revert hn hthresh hrat_bound
  generalize 2 ^ (2 ^ 568) = N_max
  generalize singleBound 3 4 1 0 + 8200 * singleBound 2 3 1 0 = B_tot
  intro hn hthresh hrat_bound
  let c : Fin 4 → ℚ := ![1, 3, -1, -3]
  let x : Fin 4 → ℚ := ![p.1, p.2, q.1, q.2]
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hpq
    ext
    · exact (congr_fun h0 0).trans (congr_fun h0 2).symm
    · exact (congr_fun h0 1).trans (congr_fun h0 3).symm
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, x i₀ ≠ 0 := Function.ne_iff.mp hx_ne
  let y : Fin 4 → ℚ := (x i₀)⁻¹ • x
  have hy_i0 : y i₀ = 1 := inv_mul_cancel₀ hi₀
  set H : ℝ := Height.logHeight x
  have hH_ge : Real.log 2 ≤ H := logHeight_ge_log_two_of_odd_collision hpq hodd heq
  have hH_half : (1 : ℝ) < 2 * H := lt_of_lt_of_le one_lt_two_mul_log_two' (by linarith)
  have hy_h_eq : Height.logHeight y = H :=
    Height.logHeight_smul_eq_logHeight x (inv_ne_zero hi₀)
  have hy_coord_le : ∀ i : Fin 4, Height.logHeight₁ (y i) ≤ H := by
    intro i
    rw [Height.logHeight₁_eq_logHeight, ← hy_h_eq]
    have hcomp : (![y i, (1 : ℚ)] : Fin 2 → ℚ) = y ∘ ![i, i₀] := by
      ext j
      fin_cases j
      · rfl
      · simp [hy_i0]
    rw [hcomp]
    exact Height.logHeight_comp_le ![i, i₀] y
  let u : Fin 4 → ℚ := fun i => c i * x i ^ n
  let u' : Fin 4 → ℚ := fun i => c i * y i ^ n
  have hx_pow_ne : (x i₀) ^ n ≠ 0 := pow_ne_zero n hi₀
  have hu_smul : u = ((x i₀) ^ n) • u' := by
    ext i
    dsimp only [u, u', y, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow]
    have hinv : (x i₀) ^ n * ((x i₀)⁻¹) ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hi₀, one_pow]
    calc
      c i * x i ^ n = c i * ((x i₀ ^ n * (x i₀)⁻¹ ^ n) * x i ^ n) := by rw [hinv, one_mul]
      _ = x i₀ ^ n * (c i * ((x i₀)⁻¹ ^ n * x i ^ n)) := by ring
  have hu'_sum : ∑ i : Fin 4, u' i = 0 := by
    have hu_sum : ∑ i : Fin 4, u i = 0 := by
      simp [Fin.sum_univ_four, u, c, x]
      linarith
    rw [hu_smul] at hu_sum
    dsimp only [Pi.smul_apply, smul_eq_mul] at hu_sum
    rw [← Finset.mul_sum] at hu_sum
    exact (mul_eq_zero.mp hu_sum).resolve_left hx_pow_ne
  have hu'_sub : ∀ i j : Fin 4, i ≠ j → u' i + u' j ≠ 0 := by
    have hsub_u := fourTerm_subsums_ne_zero_of_odd_collision hpq hodd hn3 heq
    intro i j hij h0
    apply hsub_u i j hij
    change u i + u j = 0
    rw [hu_smul]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, h0, mul_zero]
  -- Build T independent of n: elemFinSupport 3 ∪ ⋃ i, elemFinSupport (y i)
  let T : Finset (NumberField.FinitePlace ℚ) :=
    (((elemFinSupport (3 : ℚ) ∪ elemFinSupport (y 0)) ∪ elemFinSupport (y 1)) ∪
      elemFinSupport (y 2)) ∪ elemFinSupport (y 3)
  have hunit : ∀ v : NumberField.FinitePlace ℚ, v ∉ T → ∀ i : Fin 4, u' i ≠ 0 → v (u' i) = 1 := by
    intro v hvT i hui
    have hv3_not : v ∉ elemFinSupport (3 : ℚ) := fun hm =>
      hvT (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hm))))
    have hv3 : v (3 : ℚ) = 1 := by
      by_contra hne
      exact hv3_not (mem_elemFinSupport_of_ne_one (by norm_num) hne)
    have hvc : v (c i) = 1 := by
      fin_cases i <;> simp [c, hv3]
    have hyi_ne : y i ≠ 0 := by
      intro h0
      apply hui
      dsimp only [u']
      rw [h0, zero_pow hn_ne_zero, mul_zero]
    have hvy_not : v ∉ elemFinSupport (y i) := by
      fin_cases i
      · exact fun hm => hvT (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))
      · exact fun hm => hvT (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hm)))
      · exact fun hm => hvT (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      · exact fun hm => hvT (Finset.mem_union_right _ hm)
    have hvy : v (y i) = 1 := by
      by_contra hne
      exact hvy_not (mem_elemFinSupport_of_ne_one hyi_ne hne)
    dsimp only [u']
    rw [map_mul, map_pow, hvc, hvy, one_pow, mul_one]
  have hT_sum :
      (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        2 * Real.log 3 + 8 * H := by
    have u1 := sum_union_log_absNorm_le
      (((elemFinSupport (3 : ℚ) ∪ elemFinSupport (y 0)) ∪ elemFinSupport (y 1)) ∪ elemFinSupport (y 2))
      (elemFinSupport (y 3))
    have u2 := sum_union_log_absNorm_le
      ((elemFinSupport (3 : ℚ) ∪ elemFinSupport (y 0)) ∪ elemFinSupport (y 1))
      (elemFinSupport (y 2))
    have u3 := sum_union_log_absNorm_le
      (elemFinSupport (3 : ℚ) ∪ elemFinSupport (y 0)) (elemFinSupport (y 1))
    have u4 := sum_union_log_absNorm_le (elemFinSupport (3 : ℚ)) (elemFinSupport (y 0))
    have s3 := sum_elemFinSupport_le (3 : ℚ)
    have h3_eq : Height.logHeight₁ (3 : ℚ) = Real.log 3 := by
      simpa using (Rat.logHeight₁_natCast 3)
    rw [h3_eq] at s3
    have sy0 : (∑ v ∈ elemFinSupport (y 0), Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ 2 * H := by
      linarith [sum_elemFinSupport_le (y 0), hy_coord_le 0]
    have sy1 : (∑ v ∈ elemFinSupport (y 1), Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ 2 * H := by
      linarith [sum_elemFinSupport_le (y 1), hy_coord_le 1]
    have sy2 : (∑ v ∈ elemFinSupport (y 2), Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ 2 * H := by
      linarith [sum_elemFinSupport_le (y 2), hy_coord_le 2]
    have sy3 : (∑ v ∈ elemFinSupport (y 3), Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ 2 * H := by
      linarith [sum_elemFinSupport_le (y 3), hy_coord_le 3]
    linarith
  -- Lower bound on Height.logHeight u': n * H ≤ log 3 + Height.logHeight u'
  have hcinv_height : Height.logHeight c⁻¹ ≤ Real.log 3 := by
    let z : Fin 4 → ℤ := ![3, 1, -3, -1]
    have hcinv_eq : c⁻¹ = (3⁻¹ : ℚ) • ((Int.cast : ℤ → ℚ) ∘ z) := by
      ext i
      fin_cases i <;> simp [c, z]
    rw [hcinv_eq, Height.logHeight_smul_eq_logHeight _ (by norm_num : (3⁻¹ : ℚ) ≠ 0)]
    have hgcd : (Finset.univ : Finset (Fin 4)).gcd z = 1 := by decide
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]
    have hsup : (⨆ i : Fin 4, |z i|) = 3 := by
      apply le_antisymm
      · refine ciSup_le fun i => ?_
        fin_cases i <;> norm_num [z]
      · exact Finite.le_ciSup_of_le (0 : Fin 4) (by norm_num [z])
    rw [hsup]
    norm_num
  have hx_pow_eq : x ^ n = c⁻¹ * u := by
    ext i
    have hci : c i ≠ 0 := by fin_cases i <;> simp [c]
    dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.inv_apply, u]
    field_simp [hci]
  have hlhs_h : (n : ℝ) * H ≤ Real.log 3 + Height.logHeight u' := by
    have h1 : (n : ℝ) * H = Height.logHeight (c⁻¹ * u) := by
      rw [← hx_pow_eq, Height.logHeight_pow]
    have h2 : Height.logHeight (c⁻¹ * u) ≤ Height.logHeight c⁻¹ + Height.logHeight u :=
      Height.logHeight_mul_le c⁻¹ u
    have h3 : Height.logHeight u = Height.logHeight u' := by
      rw [hu_smul]
      exact Height.logHeight_smul_eq_logHeight _ hx_pow_ne
    linarith
  -- Upper bound on Height.logHeight u' from hrat_bound
  have hrhs_h := hrat_bound u' hu'_sum hu'_sub T hunit
  have hS_le : 1 + (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ 18 * H := by
    linarith [log_three_le_two]
  have hB_nn : 0 ≤ (B_tot : ℝ) := Nat.cast_nonneg _
  have hnH_le : (n : ℝ) * H ≤ ((8 + 72 * B_tot : ℕ) : ℝ) * H := by
    push_cast
    have hmul : 4 * (B_tot : ℝ) * (1 + ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        4 * (B_tot : ℝ) * (18 * H) :=
      mul_le_mul_of_nonneg_left hS_le (by positivity)
    linarith [log_three_le_two]
  have hH_pos : 0 < H := by linarith
  have hn_le_real : (n : ℝ) ≤ ((8 + 72 * B_tot : ℕ) : ℝ) := le_of_mul_le_mul_right hnH_le hH_pos
  have hn_le_nat : n ≤ 8 + 72 * B_tot := Nat.cast_le.mp hn_le_real
  have hNmax : n ≤ N_max := hn_le_nat.trans hthresh
  exact (not_lt.mpr hNmax) hn

/-- **Unconditional Deduction `EffectiveSubspace.Statement → FueterPolyaExplicit.Statement`**:
Alpöge's `EffectiveSubspaceStatement` unconditionally implies `FueterPolyaExplicitStatement`
(`InjectiveFrom 421`). -/
theorem effectiveSubspace_implies_fueterPolyaExplicit
    (hSub : EffectiveSubspaceStatement) : FueterPolyaExplicitStatement := by
  intro n hodd hn
  have hlt : 2 ^ (2 ^ 568) < n := by
    have h36_gen : ∀ z : ℕ, (fun x : ℕ => 2 ^ x)^[3] z ≤ (fun x : ℕ => 2 ^ x)^[6] z :=
      fun z => by
        have hsplit : (fun x : ℕ => 2 ^ x)^[6] z =
            (fun x : ℕ => 2 ^ x)^[3] ((fun x : ℕ => 2 ^ x)^[3] z) := by
          rw [← Function.iterate_add_apply]
        rw [hsplit]
        exact self_le_iter_two_pow 3 _
    have h36 := h36_gen 421
    exact lt_of_lt_of_le double_exp_568_lt_iter_three_421 (h36.trans hn)
  exact effectiveSubspace_implies_injective_above_double_exp hSub n hodd hlt

/-- **Unconditional End-to-End Deduction of the `RatInjective` Clause of `FueterPolyaConjecture`**:
`EffectiveSubspaceStatement` unconditionally implies
`∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A)`. -/
theorem effectiveSubspace_implies_fueterPolya_ratInjective_clause
    (hSub : EffectiveSubspaceStatement) :
    ∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A) :=
  fueterPolyaExplicit_implies_fueterPolya_ratInjective_clause
    (effectiveSubspace_implies_fueterPolyaExplicit hSub)

end TruthMines.FueterPolyaAndFourTermSubspace
