import TruthMines.NumberFieldSubexponentialAbc.MinkowskiShellAndGenerators

/-!
# Unconditional Variable-`T` Linear Weak `abc` Deduction from Alpöge's `EffectiveSubspace`

In the 41 Lean 4 statement files publicly released by Levent Alpöge on December 7, 2026
(`EffectiveSubspace.lean`), `ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound`
asserts an effective Subspace Theorem over an arbitrary algebraic number field `K` with linear
dependence on `∑_{v ∈ T} log N(v)` in the height threshold `singleBound r R [K : ℚ] n * (...)` and
bounded-height exceptional hyperplanes `affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)`
independent of `T`.

As noted for `K = ℚ` in §10 eq. (23) of the analysis note *Forty-one statements* (`Carbon`'s
observation), because the finite place set `T` enters only through `∑_{v ∈ T} log N(v)`, `T` may be
chosen to depend on the point `x`. Here we formalize Alpöge's `EffectiveSubspace.Statement`
verbatim (with zero weakening of hypotheses, quantifiers, or the explicit constant `singleBound`)
and prove unconditionally in pure-kernel Lean 4 that:

1. **Exact Bridge to Mathlib Heights (`affineHeight_eq_logHeight_div`, `affineHeight_pair_one`)**:
   Alpöge's `relativeLogHeight` coincides identically with `Height.mulHeight` for every nonzero
   tuple `x : Fin n → K`, and `affineHeight ![z, 1] = absoluteLogHeight z` for all `z ∈ K`.
2. **Uniform Number-Field Linear Weak `abc` (`effectiveSubspace_implies_numberField_linear_weak_abc`)**:
   Evaluating `EffectiveSubspaceStatement` at `(r, R, n) = (2, 3, 1)` (`ε = 1 / 2`) on `x = ![z, 1]`
   with the zero-height linear forms `L = (![1, 0], ![0, 1], ![1, -1])` and the variable place set
   `T = abcFinSupport z hz0 hz1`, the global Product Formula on `z` and `z - 1` yields
   `leftHandSide L T fI fF ![z, 1] ≤ 4 ^ [K : ℚ] * exp (-3 * [K : ℚ] * affineHeight ![z, 1])`, while
   any exceptional hyperplane `y ⬝ᵥ ![z, 1] = 0` forces `affineHeight ![z, 1] = affineHeight y ≤ 144`
   (contradicting `singleBound 2 3 [K : ℚ] 1 ≥ 1000`). Consequently, for **every** algebraic number
   field `K` (`[Field K] [NumberField K]`) and **every** `z ∈ K \ {0, 1}`,
   `absoluteLogHeight z ≤ singleBound 2 3 [K : ℚ] 1 * (1 + log |discr K| + [K : ℚ] * logarithmicRadical z)`.
3. **Rational Linear Weak `abc` (`effectiveSubspace_implies_rational_linear_weak_abc`)**:
   Specializing to `K = ℚ` and coprime positive integers `a + b = c` (`z = (a : ℚ) / (c : ℚ)`),
   `EffectiveSubspaceStatement` unconditionally implies
   `Real.log (c : ℝ) ≤ singleBound 2 3 1 1 * (1 + Real.log (∏ p ∈ (a * b * c).primeFactors, p))`.
4. **Base-Field Specialization `leftHandSide` & Threshold Exponent Collapse
   (`baseField_subspace_rational_exponent_collapse`, `baseField_subspace_roth_form_leftHandSide_collapse`)**:
   Because `EffectiveSubspaceStatement` constrains the linear forms `L : Fin R → Fin r → K` to have
   coefficients in the **same** field `K` as `x : Fin r → K` (rather than `K̄`), embedding a reduced
   rational pair `x_K = ![(p : K), (q : K)]` (`gcd(|p|, q) = 1`, `q > 0`) into a degree-`d` extension
   `K = ℚ(α)` (`d = [K : ℚ] ≥ 2`) preserves `affineHeight x_K = log max(|p|, q)` while evaluating
   `rothBaseForms α = (![1, 0], ![0, 1], ![1, -α])` with `T = ∅` and frame `![1, 2]` at a target
   infinite place `w₀` (and `![0, 1]` at `w ≠ w₀`) yields the exact closed-form `leftHandSide`
   `(min(|p|, q) / max(|p|, q)) ^ (d - w₀.mult) * ((q / max(|p|, q)) ^ 2 * w₀(p / q - α)) ^ w₀.mult`,
   so satisfying `hle` at a real place `w₀` (`w₀.mult = 1`) with `c₀ * max(|p|, q) ≤ min(|p|, q)`
   requires `c₀ ^ (d + 1) * w₀(p / q - α) ≤ max(|p|, q) ^ (-d * (2 + 1 / (n + 1)))`.
-/

set_option autoImplicit false

namespace TruthMines.SubspaceMultiCenterPadeBarriers

open scoped Classical Finset BigOperators NumberField Matrix
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: Exact Verbatim Formalization of Alpöge's `EffectiveSubspace.Statement` -/

/-- Archimedean sup-norm `⨆ i, w (x i)` from `EffectiveSubspace.lean`. -/
noncomputable def infiniteNorm {K : Type} [Field K] [NumberField K] {n : ℕ}
    (w : NumberField.InfinitePlace K) (x : Fin n → K) : ℝ :=
  ⨆ i : Fin n, w (x i)

/-- Non-archimedean sup-norm `⨆ i, v (x i)` from `EffectiveSubspace.lean`. -/
noncomputable def finiteNorm {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : NumberField.FinitePlace K) (x : Fin n → K) : ℝ :=
  ⨆ i : Fin n, v (x i)

/-- Multiplicative projective height relative to `K` (named `relativeLogHeight` in
`EffectiveSubspace.lean`). -/
noncomputable def relativeLogHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : ℝ :=
  (∏ w : NumberField.InfinitePlace K, infiniteNorm w x ^ w.mult) *
    ∏ᶠ v : NumberField.FinitePlace K, finiteNorm v x

/-- Absolute logarithmic projective height `log (relativeLogHeight x) / [K : ℚ]` (named
`affineHeight` in `EffectiveSubspace.lean`). -/
noncomputable def affineHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : ℝ :=
  Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

/-- Inhomogeneous logarithmic height of a linear form `l : Fin n → K` (`EffectiveSubspace.lean`). -/
noncomputable def formHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (l : Fin n → K) : ℝ :=
  affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

/-- Maximum form height across a finite family `L : Fin R → Fin n → K` (`EffectiveSubspace.lean`). -/
noncomputable def listHeight {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) : ℝ :=
  ⨆ r : Fin R, formHeight (L r)

/-- Normalized Subspace double product across all infinite places and `v ∈ T`
(`EffectiveSubspace.lean`). -/
noncomputable def leftHandSide {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) (T : Finset (NumberField.FinitePlace K))
    (fI : NumberField.InfinitePlace K → Fin n → Fin R)
    (fF : NumberField.FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : NumberField.InfinitePlace K,
      ∏ i : Fin n, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finiteNorm v x

/-- Local linear-independence frame hypothesis (`EffectiveSubspace.lean`). -/
def Frames {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) (T : Finset (NumberField.FinitePlace K))
    (fI : NumberField.InfinitePlace K → Fin n → Fin R)
    (fF : NumberField.FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧
    ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

/-- Single-exponential height threshold `singleBound` (`EffectiveSubspace.lean`). -/
def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) *
    ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

/-- Verbatim proposition `EffectiveSubspace.Statement` (`exists_hyperplane_of_singleBound`) from
Alpöge's `EffectiveSubspace.lean` (2026-12-07). -/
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

/-! ## Section 2: Exact Bridge to Mathlib `Height.mulHeight` and `absoluteLogHeight` -/

lemma relativeLogHeight_eq_mulHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x :=
  (NumberField.mulHeight_eq hx).symm

lemma affineHeight_eq_logHeight_div {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    affineHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight, relativeLogHeight_eq_mulHeight hx, Height.logHeight_eq_log_mulHeight]

lemma pair_one_ne_zero {K : Type} [Field K] (z : K) : (![z, (1 : K)] : Fin 2 → K) ≠ 0 := by
  refine Function.ne_iff.mpr ⟨1, ?_⟩
  simp

lemma iSup_pair_one_eq_max {K : Type} [Field K] (φ : AbsoluteValue K ℝ) (z : K) :
    (⨆ i : Fin 2, φ (![z, (1 : K)] i)) = max (φ z) 1 := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · simp
    · simp [map_one]
  · refine max_le ?_ ?_
    · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp)
    · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp [map_one])

lemma infiniteNorm_pair_one {K : Type} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) (z : K) :
    infiniteNorm w ![z, 1] = max (w z) 1 :=
  iSup_pair_one_eq_max w.val z

lemma finiteNorm_pair_one {K : Type} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (z : K) :
    finiteNorm v ![z, 1] = max (v z) 1 :=
  iSup_pair_one_eq_max v.val z

lemma relativeLogHeight_pair_one {K : Type} [Field K] [NumberField K] (z : K) :
    relativeLogHeight ![z, 1] = Height.mulHeight₁ z := by
  unfold relativeLogHeight
  rw [NumberField.mulHeight₁_eq z]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [infiniteNorm_pair_one]
  · congr 1
    ext v
    exact finiteNorm_pair_one v z

lemma affineHeight_pair_one {K : Type} [Field K] [NumberField K] (z : K) :
    affineHeight ![z, 1] = absoluteLogHeight z := by
  unfold affineHeight absoluteLogHeight
  rw [relativeLogHeight_pair_one, Height.logHeight₁_eq_log_mulHeight₁]

lemma singleBound_ge_1000 (d n : ℕ) : 1000 ≤ singleBound 2 3 d n := by
  unfold singleBound
  have h1 : 10 ≤ (16 * (2 + 3 + 1)) ^ (3 * 2 + 70) *
      ((d + 1) ^ 7 * (n + 1) ^ 6 * (Nat.log 2 ((d + 1) * (n + 1)) + 1) ^ 7) := by
    have ha : 10 ≤ (16 * (2 + 3 + 1)) ^ (3 * 2 + 70) := by
      calc
        10 ≤ 96 ^ 1 := by norm_num
        _ ≤ 96 ^ 76 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have hb : 1 ≤ (d + 1) ^ 7 * (n + 1) ^ 6 * (Nat.log 2 ((d + 1) * (n + 1)) + 1) ^ 7 := by
      refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_
      · exact pow_pos (Nat.succ_pos d) 7
      · exact pow_pos (Nat.succ_pos n) 6
      · exact pow_pos (Nat.succ_pos _) 7
    exact ha.trans (Nat.le_mul_of_pos_right _ hb)
  calc
    1000 ≤ 2 ^ 10 := by norm_num
    _ ≤ 2 ^ ((16 * (2 + 3 + 1)) ^ (3 * 2 + 70) *
          ((d + 1) ^ 7 * (n + 1) ^ 6 * (Nat.log 2 ((d + 1) * (n + 1)) + 1) ^ 7)) :=
        Nat.pow_le_pow_right (by norm_num) h1

/-! ## Section 3: Exact Product-Formula Identity & All-Number-Field Linear Weak `abc` -/

/-- Zero-height `abc` linear-form triple `(X₀, X₁, X₀ - X₁)` over `K`. -/
def abcForms (K : Type) [Field K] : Fin 3 → Fin 2 → K :=
  ![![1, 0], ![0, 1], ![1, -1]]

lemma abcForms_dot_zero {K : Type} [Field K] (z : K) :
    abcForms K 0 ⬝ᵥ ![z, 1] = z := by
  change ∑ i : Fin 2, abcForms K 0 i * ![z, (1 : K)] i = z
  simp [abcForms, Fin.sum_univ_two]

lemma abcForms_dot_one {K : Type} [Field K] (z : K) :
    abcForms K 1 ⬝ᵥ ![z, 1] = 1 := by
  change ∑ i : Fin 2, abcForms K 1 i * ![z, (1 : K)] i = 1
  simp [abcForms, Fin.sum_univ_two]

lemma abcForms_dot_two {K : Type} [Field K] (z : K) :
    abcForms K 2 ⬝ᵥ ![z, 1] = z - 1 := by
  change ∑ i : Fin 2, abcForms K 2 i * ![z, (1 : K)] i = z - 1
  simp [abcForms, Fin.sum_univ_two]
  ring

private lemma iSup_unit_triple_eq_one {K : Type} [Field K] (φ : AbsoluteValue K ℝ)
    (v : Fin 3 → K) (h0 : v 0 = 1) (hv : ∀ i : Fin 3, v i = 0 ∨ v i = 1 ∨ v i = -1) :
    (⨆ i : Fin 3, φ (v i)) = 1 := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    rcases hv i with h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
  · exact Finite.le_ciSup_of_le (0 : Fin 3) (by simp [h0])

lemma listHeight_abcForms (K : Type) [Field K] [NumberField K] :
    listHeight (abcForms K) = 0 := by
  have hform : ∀ r : Fin 3, formHeight (abcForms K r) = 0 := by
    intro r
    unfold formHeight affineHeight relativeLogHeight
    let vec : Fin 3 → K := Fin.cons (1 : K) (abcForms K r)
    have hv0 : vec 0 = 1 := by simp [vec]
    have hvals : ∀ i : Fin 3, vec i = 0 ∨ vec i = 1 ∨ vec i = -1 := by
      intro i
      fin_cases r <;> fin_cases i <;> simp [vec, abcForms]
    have hinf : ∀ w : NumberField.InfinitePlace K,
        infiniteNorm w (Fin.cons (1 : K) (abcForms K r)) = 1 :=
      fun w => iSup_unit_triple_eq_one w.val _ hv0 hvals
    have hfin : ∀ v : NumberField.FinitePlace K,
        finiteNorm v (Fin.cons (1 : K) (abcForms K r)) = 1 :=
      fun v => iSup_unit_triple_eq_one v.val _ hv0 hvals
    simp [hinf, hfin]
  unfold listHeight
  simp [hform]

/-- Local Subspace frame selector at an arbitrary valuation/norm map `φ : K → ℝ`. -/
noncomputable def abcFrame {K : Type} [Field K] (φ : K → ℝ) (z : K) :
    Fin 2 → Fin 3 :=
  if 1 < φ z then ![1, 2] else ![0, 2]

lemma linearIndependent_abcFrame {K : Type} [Field K] (φ : K → ℝ) (z : K) :
    LinearIndependent K (fun i : Fin 2 => abcForms K (abcFrame φ z i)) := by
  unfold abcFrame
  split_ifs
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    simp [Fin.sum_univ_two, abcForms] at h0 h1
    fin_cases i
    · simpa [h0] using h1
    · exact h0
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    simp [Fin.sum_univ_two, abcForms] at h0 h1
    fin_cases i
    · simpa [h1] using h0
    · exact h1

lemma local_abcFrame_prod_mul_max_cube {K : Type} [Field K] (φ : K → ℝ) (h1 : φ 1 = 1) (z : K) :
    (∏ i : Fin 2, φ (abcForms K (abcFrame φ z i) ⬝ᵥ ![z, 1]) / max (φ z) 1) *
      (max (φ z) 1) ^ 3 = φ z * φ (z - 1) := by
  unfold abcFrame
  split_ifs with h
  · have hmax : max (φ z) 1 = φ z := max_eq_left h.le
    have hpos : (0 : ℝ) < φ z := by linarith
    rw [Fin.prod_univ_two, hmax]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abcForms_dot_one, abcForms_dot_two, h1]
    field_simp [hpos.ne']
  · have hle : φ z ≤ 1 := not_lt.mp h
    have hmax : max (φ z) 1 = 1 := max_eq_right hle
    rw [Fin.prod_univ_two, hmax]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abcForms_dot_zero, abcForms_dot_two]
    ring

lemma leftHandSide_abcForms_eq_of_superset {K : Type} [Field K] [NumberField K]
    {z : K} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (T : Finset (NumberField.FinitePlace K)) (hT_sub : abcFinSupport z hz0 hz1 ⊆ T) :
    leftHandSide (abcForms K) T (fun w => abcFrame (w : K → ℝ) z)
      (fun v => abcFrame (v : K → ℝ) z) ![z, 1] =
      Real.exp (-3 * (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1]) := by
  have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hout_z : ∀ v : NumberField.FinitePlace K, v ∉ T → v z = 1 := by
    intro v hv
    by_contra hne
    exact hv (hT_sub ((mem_abcFinSupport_iff hz0 hz1 v).mpr (Or.inl hne)))
  have hout_z1 : ∀ v : NumberField.FinitePlace K, v ∉ T → v (z - 1) = 1 := by
    intro v hv
    have h1z : v (1 - z) = 1 := by
      by_contra hne
      exact hv (hT_sub ((mem_abcFinSupport_iff hz0 hz1 v).mpr (Or.inr hne)))
    have hneg : z - 1 = -(1 - z) := by ring
    rw [hneg, map_neg_eq_map]
    exact h1z
  have hfin_z : (∏ᶠ v : NumberField.FinitePlace K, v z) = ∏ v ∈ T, v z := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    exact hv (hout_z v hnot)
  have hfin_z1 : (∏ᶠ v : NumberField.FinitePlace K, v (z - 1)) = ∏ v ∈ T, v (z - 1) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    exact hv (hout_z1 v hnot)
  have hfin_norm :
      (∏ᶠ v : NumberField.FinitePlace K, finiteNorm v ![z, 1]) = ∏ v ∈ T, max (v z) 1 := by
    have hrew : (fun v : NumberField.FinitePlace K => finiteNorm v ![z, 1]) =
        fun v => max (v z) 1 := funext fun v => finiteNorm_pair_one v z
    rw [hrew]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    exact hv (by simp [hout_z v hnot])
  have hrel_eq :
      relativeLogHeight ![z, 1] =
        (∏ w : NumberField.InfinitePlace K, (max (w z) 1) ^ w.mult) * ∏ v ∈ T, max (v z) 1 := by
    unfold relativeLogHeight
    rw [hfin_norm]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [infiniteNorm_pair_one]
  have hrel_pos : 0 < relativeLogHeight ![z, 1] := by
    rw [relativeLogHeight_pair_one]
    exact Height.mulHeight₁_pos z
  have hmul :
      leftHandSide (abcForms K) T (fun w => abcFrame (w : K → ℝ) z) (fun v => abcFrame (v : K → ℝ) z) ![z, 1] * (relativeLogHeight ![z, 1]) ^ 3 = 1 := by
    unfold leftHandSide
    rw [hrel_eq, mul_pow]
    have harch :
        (∏ w : NumberField.InfinitePlace K,
            ∏ i : Fin 2, (w (abcForms K (abcFrame (w : K → ℝ) z i) ⬝ᵥ ![z, 1]) /
              infiniteNorm w ![z, 1]) ^ w.mult) *
          (∏ w : NumberField.InfinitePlace K, (max (w z) 1) ^ w.mult) ^ 3 =
        (∏ w : NumberField.InfinitePlace K, w z ^ w.mult) *
          (∏ w : NumberField.InfinitePlace K, w (z - 1) ^ w.mult) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hloc := local_abcFrame_prod_mul_max_cube (w : K → ℝ) (map_one w) z
      rw [Fin.prod_univ_two] at hloc ⊢
      rw [infiniteNorm_pair_one, ← mul_pow, pow_right_comm (max (w z) 1) w.mult 3,
        ← mul_pow, hloc, mul_pow]
    have hnonarch :
        (∏ v ∈ T, ∏ i : Fin 2, v (abcForms K (abcFrame (v : K → ℝ) z i) ⬝ᵥ ![z, 1]) /
            finiteNorm v ![z, 1]) *
          (∏ v ∈ T, max (v z) 1) ^ 3 =
        (∏ v ∈ T, v z) * (∏ v ∈ T, v (z - 1)) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [finiteNorm_pair_one, local_abcFrame_prod_mul_max_cube (v : K → ℝ) (map_one v) z]
    rw [mul_mul_mul_comm, harch, hnonarch, ← hfin_z, ← hfin_z1, mul_mul_mul_comm,
      NumberField.prod_abs_eq_one hz0, NumberField.prod_abs_eq_one hz1_ne, mul_one]
  have hexp_cube :
      (relativeLogHeight ![z, 1]) ^ 3 =
        Real.exp (3 * (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1]) := by
    have hlog :
        (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1] = Real.log (relativeLogHeight ![z, 1]) := by
      unfold affineHeight
      exact mul_div_cancel₀ _ (finrank_rat_cast_pos K).ne'
    have h3log :
        3 * (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1] =
          Real.log ((relativeLogHeight ![z, 1]) ^ 3) := by
      rw [mul_assoc, hlog, Real.log_pow]
      ring
    rw [h3log, Real.exp_log (pow_pos hrel_pos 3)]
  rw [hexp_cube] at hmul
  have hneg3 :
      -3 * (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1] =
        -(3 * (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1]) := by ring
  rw [hneg3, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left hmul

/-- **Unconditional Number-Field Linear Weak `abc` Deduction from `EffectiveSubspaceStatement`**:
Assuming Alpöge's `EffectiveSubspaceStatement` (with zero modification), for every algebraic number
field `K` (`[Field K] [NumberField K]`), every parameter `n : ℕ` (in particular `n = 0`), and every
`z ∈ K \ {0, 1}`,
`absoluteLogHeight z ≤ singleBound 2 3 [K : ℚ] n * (1 + log |discr K| + [K : ℚ] * logarithmicRadical z)`. -/
theorem effectiveSubspace_implies_numberField_linear_weak_abc
    (hSub : EffectiveSubspaceStatement) (n : ℕ)
    (K : Type) [Field K] [NumberField K] {z : K} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    absoluteLogHeight z ≤
      (singleBound 2 3 (Module.finrank ℚ K) n : ℝ) *
        (1 + Real.log |(NumberField.discr K : ℝ)| +
          (Module.finrank ℚ K : ℝ) * logarithmicRadical z) := by
  rw [← affineHeight_pair_one z, finrank_mul_logarithmicRadical_eq hz0 hz1]
  by_contra hnot
  have hgt :
      (singleBound 2 3 (Module.finrank ℚ K) n : ℝ) *
        (1 + listHeight (abcForms K) + Real.log |(NumberField.discr K : ℝ)| +
          ∑ v ∈ abcFinSupport z hz0 hz1,
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
        affineHeight ![z, 1] := by
    rw [listHeight_abcForms K]
    linarith [not_le.mp hnot]
  generalize hT_def : abcFinSupport z hz0 hz1 = T at hgt
  have hT_sub : abcFinSupport z hz0 hz1 ⊆ T := hT_def ▸ Finset.Subset.refl _
  let fI := fun w : NumberField.InfinitePlace K => abcFrame (w : K → ℝ) z
  let fF := fun v : NumberField.FinitePlace K => abcFrame (v : K → ℝ) z
  have hframes : Frames (abcForms K) T fI fF :=
    ⟨fun w => linearIndependent_abcFrame (w : K → ℝ) z,
     fun v _ => linearIndependent_abcFrame (v : K → ℝ) z⟩
  have hle :
      leftHandSide (abcForms K) T fI fF ![z, 1] ≤
        Real.exp (-((2 : ℝ) + 1 / ((n : ℝ) + 1)) *
          (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1]) := by
    rw [leftHandSide_abcForms_eq_of_superset hz0 hz1 T hT_sub]
    refine Real.exp_le_exp.mpr ?_
    have hn_inv : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdh_nn : 0 ≤ (Module.finrank ℚ K : ℝ) * affineHeight ![z, 1] :=
      mul_nonneg (finrank_rat_cast_pos K).le
        (by rw [affineHeight_pair_one]; exact absoluteLogHeight_nonneg z)
    nlinarith
  obtain ⟨y, hy_ne, hy_dot, hy_h⟩ :=
    hSub 2 3 n K (abcForms K) T fI fF (by norm_num) hframes ![z, 1] (pair_one_ne_zero z) hle hgt
  rw [listHeight_abcForms K] at hy_h
  -- From y 0 * z + y 1 = 0 and y ≠ 0, deduce y = (y 0) • ![1, -z] and affineHeight ![z, 1] = affineHeight y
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
    rw [affineHeight_eq_logHeight_div (pair_one_ne_zero z),
      affineHeight_eq_logHeight_div hy_ne]
    congr 1
    rw [hy_smul, Height.logHeight_smul_eq_logHeight _ hy0_ne,
      Height.logHeight_swap 1 (-z), ← Height.logHeight₁_eq_logHeight (-z),
      Height.logHeight₁_neg, Height.logHeight₁_eq_logHeight z]
  norm_num at hy_h
  have haff_le : affineHeight ![z, 1] ≤ 144 := by
    rwa [haff_eq]
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
    exact_mod_cast h1
  have hlog_discr_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| :=
    Real.log_nonneg hdiscr_ge1
  have hsum_nn :
      0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    rw [← hT_def, ← finrank_mul_logarithmicRadical_eq hz0 hz1]
    exact mul_nonneg (finrank_rat_cast_pos K).le (logarithmicRadical_nonneg z)
  have hsb : (1000 : ℝ) ≤ (singleBound 2 3 (Module.finrank ℚ K) n : ℝ) := by
    exact_mod_cast singleBound_ge_1000 (Module.finrank ℚ K) n
  rw [listHeight_abcForms K] at hgt
  have h1000 :
      (1000 : ℝ) ≤
        (singleBound 2 3 (Module.finrank ℚ K) n : ℝ) *
          (1 + 0 + Real.log |(NumberField.discr K : ℝ)| +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
    calc
      (1000 : ℝ) = 1000 * 1 := by ring
      _ ≤ (singleBound 2 3 (Module.finrank ℚ K) n : ℝ) *
            (1 + 0 + Real.log |(NumberField.discr K : ℝ)| +
              ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
          mul_le_mul hsb (by linarith) zero_le_one (by linarith)
  linarith

/-! ## Section 4: Base-Field Rational Embedding Exponent-Collapse Obstruction -/

/-- **Bézout Degree-Invariance of `affineHeight` for Diagonally Embedded Coprime Rationals**:
For every number field `K` (`[Field K] [NumberField K]`) and every coprime pair `(p : ℤ, q : ℕ)`
with `0 < q` and `Nat.Coprime p.natAbs q`, embedding `x_K = ![(p : K), (q : K)]` into `K` preserves
`affineHeight x_K = Real.log (max (p.natAbs : ℝ) (q : ℝ))`, while multiplying the decay exponent
on the right-hand side of `EffectiveSubspaceStatement` by `[K : ℚ]`:
`Real.exp (-(2 + 1 / (n + 1)) * [K : ℚ] * affineHeight x_K) = (max |p| q) ^ (-[K : ℚ] * (2 + 1 / (n + 1)))`. -/
theorem baseField_subspace_rational_exponent_collapse
    (K : Type) [Field K] [NumberField K] (n : ℕ) {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    let x_K : Fin 2 → K := ![(p : K), (q : K)]
    affineHeight x_K = Real.log (max (p.natAbs : ℝ) (q : ℝ)) ∧
      Real.exp (-((2 : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) * affineHeight x_K) =
        (max (p.natAbs : ℝ) (q : ℝ)) ^
          (-((Module.finrank ℚ K : ℝ) * ((2 : ℝ) + 1 / ((n : ℝ) + 1)))) := by
  intro x_K
  have hinf : ∀ w : NumberField.InfinitePlace K,
      infiniteNorm w x_K = max (p.natAbs : ℝ) (q : ℝ) := by
    intro w
    unfold infiniteNorm
    have hp : w (p : K) = (p.natAbs : ℝ) := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq w (p : K), map_intCast, Complex.norm_intCast]
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hq_val : w (q : K) = (q : ℝ) := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq w (q : K), map_natCast, Complex.norm_natCast]
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · simp [x_K, hp]
      · simp [x_K, hq_val]
    · refine max_le ?_ ?_
      · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp [x_K, hp])
      · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp [x_K, hq_val])
  have hfin : ∀ v : NumberField.FinitePlace K, finiteNorm v x_K = 1 := by
    intro v
    have hnat_le : ∀ k : ℕ, v (k : K) ≤ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        exact (NumberField.FinitePlace.add_le v (k : K) 1).trans (max_le ih (by simp))
    have hint_le : ∀ m : ℤ, v (m : K) ≤ 1 := by
      intro m
      rcases Int.natAbs_eq m with hm | hm
      · rw [hm, Int.cast_natCast]
        exact hnat_le m.natAbs
      · rw [hm, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]
        exact hnat_le m.natAbs
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · dsimp only [x_K]; exact hint_le p
      · dsimp only [x_K]; simpa using hint_le (q : ℤ)
    · -- Bézout: p * gcdA + q * gcdB = 1
      have hbez : p * Int.gcdA p (q : ℤ) + (q : ℤ) * Int.gcdB p (q : ℤ) = 1 := by
        have hgcd : Int.gcd p (q : ℤ) = 1 := by
          simpa [Int.gcd] using hcop
        have h1 := Int.gcd_eq_gcd_ab p (q : ℤ)
        rw [hgcd] at h1
        exact_mod_cast h1.symm
      have hbezK :
          ((p : K) * (Int.gcdA p (q : ℤ) : K)) + ((q : K) * (Int.gcdB p (q : ℤ) : K)) = 1 := by
        exact_mod_cast hbez
      have h1_le :
          (1 : ℝ) ≤ max (v ((p : K) * (Int.gcdA p (q : ℤ) : K)))
                        (v ((q : K) * (Int.gcdB p (q : ℤ) : K))) := by
        calc
          (1 : ℝ) = v 1 := (map_one v.val).symm
          _ = v (((p : K) * (Int.gcdA p (q : ℤ) : K)) +
                 ((q : K) * (Int.gcdB p (q : ℤ) : K))) := by rw [hbezK]
          _ ≤ max _ _ := NumberField.FinitePlace.add_le v _ _
      refine h1_le.trans (max_le ?_ ?_)
      · rw [map_mul]
        calc
          v (p : K) * v (Int.gcdA p (q : ℤ) : K)
            ≤ v (p : K) * 1 := mul_le_mul_of_nonneg_left (hint_le _) (AbsoluteValue.nonneg _ _)
          _ = v (p : K) := mul_one _
          _ ≤ finiteNorm v x_K := Finite.le_ciSup_of_le (0 : Fin 2) (by simp [x_K])
      · rw [map_mul]
        calc
          v (q : K) * v (Int.gcdB p (q : ℤ) : K)
            ≤ v (q : K) * 1 := mul_le_mul_of_nonneg_left (hint_le _) (AbsoluteValue.nonneg _ _)
          _ = v (q : K) := mul_one _
          _ ≤ finiteNorm v x_K := Finite.le_ciSup_of_le (1 : Fin 2) (by simp [x_K])
  have hM_pos : 0 < max (p.natAbs : ℝ) (q : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hq) (le_max_right _ _)
  have hrel :
      relativeLogHeight x_K = (max (p.natAbs : ℝ) (q : ℝ)) ^ (Module.finrank ℚ K) := by
    unfold relativeLogHeight
    simp only [hinf, hfin, finprod_one, mul_one]
    rw [Finset.prod_pow_eq_pow_sum, ← NumberField.totalWeight_eq_sum_mult,
      NumberField.totalWeight_eq_finrank]
  have haff : affineHeight x_K = Real.log (max (p.natAbs : ℝ) (q : ℝ)) := by
    unfold affineHeight
    rw [hrel, Real.log_pow, mul_div_cancel_left₀ _ (finrank_rat_cast_pos K).ne']
  refine ⟨haff, ?_⟩
  rw [haff, Real.rpow_def_of_pos hM_pos]
  congr 1
  ring

/-- Linear forms `(X₀, X₁, X₀ - α X₁)` over `K` testing rational approximations `p / q` to `α ∈ K`. -/
def rothBaseForms {K : Type} [Field K] (α : K) : Fin 3 → Fin 2 → K :=
  ![![1, 0], ![0, 1], ![1, -α]]

/-- Frame selector choosing `(X₁, X₀ - α X₁)` at the target infinite place `w₀` and `(X₀, X₁)` at all
other infinite places `w ≠ w₀`. -/
noncomputable def rothBaseFrame {K : Type} [Field K] [NumberField K]
    (w₀ w : NumberField.InfinitePlace K) : Fin 2 → Fin 3 :=
  if w = w₀ then ![1, 2] else ![0, 1]

/-- **Exact `leftHandSide` Identity and `[K : ℚ]`-Scaled Approximation Requirement Under Base Change**:
For any algebraic number field `K`, any `α ∈ K`, any target infinite place `w₀`, and any coprime pair
`(p : ℤ, q : ℕ)` (`0 < q`), evaluating `EffectiveSubspace` at `L = rothBaseForms α`, `T = ∅`, and
`fI = rothBaseFrame w₀` on `x_K = ![(p : K), (q : K)]` satisfies `Frames L ∅ fI (fun _ => ![0, 1])`
and the exact normalized-form product identity
`leftHandSide L ∅ fI (fun _ => ![0, 1]) x_K = (min |p| q / max |p| q) ^ ([K : ℚ] - w₀.mult) * ((q / max |p| q) ^ 2 * w₀(p / q - α)) ^ w₀.mult`.
In particular, when `w₀.mult = 1` and `c₀ * max |p| q ≤ min |p| q` (`0 < c₀`), the `EffectiveSubspace`
hypothesis `leftHandSide ≤ exp (-(2 + 1/(n+1)) * [K : ℚ] * affineHeight x_K)` forces
`c₀ ^ ([K : ℚ] + 1) * w₀((p : K) / (q : K) - α) ≤ (max |p| q) ^ (-[K : ℚ] * (2 + 1 / (n + 1)))`. -/
theorem baseField_subspace_roth_form_leftHandSide_collapse
    (K : Type) [Field K] [NumberField K] (α : K) (w₀ : NumberField.InfinitePlace K)
    (n : ℕ) {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    let x_K : Fin 2 → K := ![(p : K), (q : K)]
    let M : ℝ := max (p.natAbs : ℝ) (q : ℝ)
    let m : ℝ := min (p.natAbs : ℝ) (q : ℝ)
    let fI := rothBaseFrame w₀
    let fF : NumberField.FinitePlace K → Fin 2 → Fin 3 := fun _ => ![0, 1]
    Frames (rothBaseForms α) ∅ fI fF ∧
    leftHandSide (rothBaseForms α) ∅ fI fF x_K =
      (m / M) ^ (Module.finrank ℚ K - w₀.mult) *
        (((q : ℝ) / M) ^ 2 * w₀ ((p : K) / (q : K) - α)) ^ w₀.mult ∧
    (w₀.mult = 1 → ∀ c₀ : ℝ, 0 < c₀ → c₀ * M ≤ m →
      leftHandSide (rothBaseForms α) ∅ fI fF x_K ≤
        Real.exp (-((2 : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) * affineHeight x_K) →
      c₀ ^ (Module.finrank ℚ K + 1) * w₀ ((p : K) / (q : K) - α) ≤
        M ^ (-((Module.finrank ℚ K : ℝ) * ((2 : ℝ) + 1 / ((n : ℝ) + 1))))) := by
  intro x_K M m fI fF
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hM_pos : 0 < M := lt_of_lt_of_le hq_pos (le_max_right _ _)
  have hqK_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hinf : ∀ w : NumberField.InfinitePlace K, infiniteNorm w x_K = M := by
    intro w
    unfold infiniteNorm
    have hp : w (p : K) = (p.natAbs : ℝ) := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq w (p : K), map_intCast, Complex.norm_intCast]
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hq_val : w (q : K) = (q : ℝ) := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq w (q : K), map_natCast, Complex.norm_natCast]
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · simp [x_K, M, hp]
      · simp [x_K, M, hq_val]
    · refine max_le ?_ ?_
      · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp [x_K, hp])
      · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp [x_K, hq_val])
  have hframes : Frames (rothBaseForms α) ∅ fI fF := by
    refine ⟨fun w => ?_, fun _ hv => absurd hv (Finset.notMem_empty _)⟩
    dsimp only [fI, rothBaseFrame]
    split_ifs
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congr_fun hg 0
      have h1 := congr_fun hg 1
      simp [Fin.sum_univ_two, rothBaseForms] at h0 h1
      fin_cases i
      · simpa [h0] using h1
      · exact h0
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congr_fun hg 0
      have h1 := congr_fun hg 1
      simp [Fin.sum_univ_two, rothBaseForms] at h0 h1
      fin_cases i
      · exact h0
      · exact h1
  have hlhs :
      leftHandSide (rothBaseForms α) ∅ fI fF x_K =
        (m / M) ^ (Module.finrank ℚ K - w₀.mult) *
          (((q : ℝ) / M) ^ 2 * w₀ ((p : K) / (q : K) - α)) ^ w₀.mult := by
    unfold leftHandSide
    rw [Finset.prod_empty, mul_one]
    have hdot0 : rothBaseForms α 0 ⬝ᵥ x_K = (p : K) := by
      change ∑ i : Fin 2, rothBaseForms α 0 i * x_K i = (p : K)
      simp [rothBaseForms, x_K, Fin.sum_univ_two]
    have hdot1 : rothBaseForms α 1 ⬝ᵥ x_K = (q : K) := by
      change ∑ i : Fin 2, rothBaseForms α 1 i * x_K i = (q : K)
      simp [rothBaseForms, x_K, Fin.sum_univ_two]
    have hdot2 : rothBaseForms α 2 ⬝ᵥ x_K = (q : K) * ((p : K) / (q : K) - α) := by
      change ∑ i : Fin 2, rothBaseForms α 2 i * x_K i = (q : K) * ((p : K) / (q : K) - α)
      simp [rothBaseForms, x_K, Fin.sum_univ_two]
      field_simp [hqK_ne]
      ring
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀), mul_comm]
    congr 1
    · have hterm : ∀ w ∈ Finset.univ.erase w₀,
          (∏ i : Fin 2, (w (rothBaseForms α (fI w i) ⬝ᵥ x_K) / infiniteNorm w x_K) ^ w.mult) =
            (m / M) ^ w.mult := by
        intro w hw
        have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
        have hp : w (p : K) = (p.natAbs : ℝ) := by
          rw [← NumberField.InfinitePlace.norm_embedding_eq w (p : K), map_intCast, Complex.norm_intCast]
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hq_val : w (q : K) = (q : ℝ) := by
          rw [← NumberField.InfinitePlace.norm_embedding_eq w (q : K), map_natCast, Complex.norm_natCast]
        dsimp only [fI, rothBaseFrame]
        simp only [hne, ↓reduceIte]
        rw [Fin.prod_univ_two, hinf w, ← mul_pow]
        congr 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdot0, hdot1, hp, hq_val]
        have hmm : (p.natAbs : ℝ) * (q : ℝ) = m * M := (min_mul_max _ _).symm
        calc
          (p.natAbs : ℝ) / M * ((q : ℝ) / M) = ((p.natAbs : ℝ) * (q : ℝ)) / (M * M) :=
            div_mul_div_comm _ _ _ _
          _ = (m * M) / (M * M) := by rw [hmm]
          _ = m / M := mul_div_mul_right m M hM_pos.ne'
      rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
      have hsum_all : (∑ w : NumberField.InfinitePlace K, w.mult) = Module.finrank ℚ K := by
        rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]
      have hadd := Finset.add_sum_erase Finset.univ (fun w : NumberField.InfinitePlace K => w.mult)
        (Finset.mem_univ w₀)
      have hsub : (∑ w ∈ Finset.univ.erase w₀, w.mult) = Module.finrank ℚ K - w₀.mult := by omega
      rw [hsub]
    · have hq0 : w₀ (q : K) = (q : ℝ) := by
        rw [← NumberField.InfinitePlace.norm_embedding_eq w₀ (q : K), map_natCast, Complex.norm_natCast]
      dsimp only [fI, rothBaseFrame]
      simp only [↓reduceIte]
      rw [Fin.prod_univ_two, hinf w₀, ← mul_pow]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdot1, hdot2, map_mul, hq0]
      ring
  refine ⟨hframes, hlhs, fun hmult c₀ hc₀ hc_le hle => ?_⟩
  have hrhs := (baseField_subspace_rational_exponent_collapse K n hq hcop).2
  change Real.exp (-((2 : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) * affineHeight x_K) =
    M ^ (-((Module.finrank ℚ K : ℝ) * ((2 : ℝ) + 1 / ((n : ℝ) + 1)))) at hrhs
  rw [hlhs, hmult, pow_one] at hle
  rw [hrhs] at hle
  have hc_div : c₀ ≤ m / M := (le_div_iff₀ hM_pos).mpr hc_le
  have hmq : m ≤ (q : ℝ) := min_le_right _ _
  have hc_q : c₀ ≤ (q : ℝ) / M := hc_div.trans (div_le_div_of_nonneg_right hmq hM_pos.le)
  have hd_ge1 : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt (finrank_rat_pos K)
  have hpow1 : c₀ ^ (Module.finrank ℚ K - 1) ≤ (m / M) ^ (Module.finrank ℚ K - 1) :=
    pow_le_pow_left₀ hc₀.le hc_div _
  have hpow2 : c₀ ^ 2 ≤ ((q : ℝ) / M) ^ 2 := pow_le_pow_left₀ hc₀.le hc_q 2
  have hw_nn : 0 ≤ w₀ ((p : K) / (q : K) - α) := AbsoluteValue.nonneg w₀.val _
  have hprod_le :
      c₀ ^ (Module.finrank ℚ K - 1) * (c₀ ^ 2 * w₀ ((p : K) / (q : K) - α)) ≤
        (m / M) ^ (Module.finrank ℚ K - 1) *
          (((q : ℝ) / M) ^ 2 * w₀ ((p : K) / (q : K) - α)) := by
    refine mul_le_mul hpow1 (mul_le_mul_of_nonneg_right hpow2 hw_nn)
      (mul_nonneg (by positivity) hw_nn)
      (pow_nonneg (div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hM_pos.le) _)
  have hcexp :
      c₀ ^ (Module.finrank ℚ K + 1) * w₀ ((p : K) / (q : K) - α) =
        c₀ ^ (Module.finrank ℚ K - 1) * (c₀ ^ 2 * w₀ ((p : K) / (q : K) - α)) := by
    rw [← mul_assoc, ← pow_add, show Module.finrank ℚ K - 1 + 2 = Module.finrank ℚ K + 1 by omega]
  rw [hcexp]
  exact hprod_le.trans hle

end TruthMines.SubspaceMultiCenterPadeBarriers
